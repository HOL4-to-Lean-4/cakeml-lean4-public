import CakeML.Prelude.TypeDefinition
import CakeML.Semantics.Gram
import CakeML.Prelude.ParserSizes
import CakeML.Semantics.TokenUtils
import CakeML.Compiler.Parsing.LexerImpl
import CakeML.Prelude.Peg
import CakeML.Basis.Pure.BasisCv
noncomputable section
open Classical
namespace pegexec_cml_fo
open HOL gram tokens tokenUtils mlstring location grammar peg

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
abbrev Trees := List mlptree
abbrev Input := List (token × locs)
abbrev Stack := List (Option Trees)
abbrev ErrOpt := Option (locs × string)
abbrev Errors := List (locs × string)
abbrev Reply := pegresult Input Trees string
abbrev Tree (α : Type) := parsetree α MMLnonT locs
/- HOL4: Datatype:
  sem_u =
    SemU_id
  | SemU_bindNT (MMLnonT inf)
End -/
inductive sem_u where
  | SemU_id : sem_u
  | SemU_bindNT : NT → sem_u
  deriving Nonempty
export sem_u (SemU_id SemU_bindNT)
/- HOL4: Definition eval_unary_def:
  (eval_unary SemU_id v = v) ∧
  (eval_unary (SemU_bindNT nt) v =
     [Nd (nt, ptree_list_loc v) v])
End -/
def eval_unary {α : Type} (u : sem_u) (v : List (Tree α)) :=
  match u with
  | SemU_id => v
  | SemU_bindNT n => [Nd (n,ptree_list_loc v) v]
/- HOL4: Datatype:
  sem_b =
    SemB_first
  | SemB_second
  | SemB_append
  | SemB_mklinfix (MMLnonT inf)
  | SemB_foldl_Eapp
  | SemB_foldl_DType
  | SemB_papp_ctor_rpt
  | SemB_ebase_paren_apply
  | SemB_bindNT0 (MMLnonT inf)
End -/
inductive sem_b where
  | SemB_first : sem_b
  | SemB_second : sem_b
  | SemB_append : sem_b
  | SemB_mklinfix : NT → sem_b
  | SemB_foldl_Eapp : sem_b
  | SemB_foldl_DType : sem_b
  | SemB_papp_ctor_rpt : sem_b
  | SemB_ebase_paren_apply : sem_b
  | SemB_bindNT0 : NT → sem_b
  deriving Nonempty
export sem_b (SemB_first SemB_second SemB_append SemB_mklinfix SemB_foldl_Eapp SemB_foldl_DType SemB_papp_ctor_rpt SemB_ebase_paren_apply SemB_bindNT0)
/- HOL4: Definition mkNd_fo_def:
  mkNd_fo nt l = Nd (nt, ptree_list_loc l) l
End -/
def mkNd_fo {α β : Type} (nt : inf β) (l : List (parsetree α β locs)) := Nd (nt,ptree_list_loc l) l
/- HOL4: Definition peg_Ebase_paren_fo_def:
  peg_Ebase_paren_fo l =
    case l of
      [lp; es; rp] => [mkNd_fo (mkNT nEbase) [lp; mkNd_fo (mkNT nEseq) [es]; rp]]
    | [lp; e; sep; es; rp] =>
      (case destLf sep of
         NONE => []
       | SOME t =>
         (case destTOK t of
            NONE => []
          | SOME t =>
            if t = CommaT then
              [
                mkNd_fo (mkNT nEbase) [
                  mkNd_fo (mkNT nEtuple) [lp; mkNd_fo (mkNT nElist2) [e; sep; es]; rp]
                ]
              ]
            else
              [mkNd_fo (mkNT nEbase) [lp; mkNd_fo (mkNT nEseq) [e; sep; es]; rp]]))
    | _ => []
End -/
def peg_Ebase_paren_fo : Trees → Trees
  | [lp,es,rp] => [mkNd_fo (mkNT nEbase) [lp,mkNd_fo (mkNT nEseq) [es],rp]]
  | [lp,e,sep,es,rp] =>
    match (destLf sep).bind tokenUtils.destTOK with
    | none => []
    | some t =>
      if t = CommaT then
        [mkNd_fo (mkNT nEbase) [mkNd_fo (mkNT nEtuple) [lp,mkNd_fo (mkNT nElist2) [e,sep,es],rp]]]
      else [mkNd_fo (mkNT nEbase) [lp,mkNd_fo (mkNT nEseq) [e,sep,es],rp]]
  | _ => []
/- HOL4: Definition mk_linfix_fo_def:
  mk_linfix_fo tgt acc [] = acc ∧
  mk_linfix_fo tgt acc [t] = acc ∧
  mk_linfix_fo tgt acc (opt::t::rest) =
    mk_linfix_fo tgt (mkNd_fo tgt [acc; opt; t]) rest
End -/
def mk_linfix_fo {α β : Type} (tgt : inf β) (acc : parsetree α β locs) :
    List (parsetree α β locs) → parsetree α β locs
  | op::t::xs => mk_linfix_fo tgt (mkNd_fo tgt [acc,op,t]) xs
  | _ => acc
/- HOL4: Definition foldl_Eapp_aux_def:
  foldl_Eapp_aux acc [] = acc ∧
  foldl_Eapp_aux acc (x::xs) =
    foldl_Eapp_aux (mkNd_fo (mkNT nEapp) [acc;x]) xs
End -/
def foldl_Eapp_aux {α : Type} (acc : Tree α) : List (Tree α) → Tree α
  | [] => acc
  | x::xs => foldl_Eapp_aux (mkNd_fo (mkNT nEapp) [acc,x]) xs
/- HOL4: Definition foldl_Eapp_fo_def:
  foldl_Eapp_fo [] = [] ∧
  foldl_Eapp_fo (h::t) =
    [foldl_Eapp_aux (mkNd_fo (mkNT nEapp) [h]) t]
End -/
def foldl_Eapp_fo {α : Type} : List (Tree α) → List (Tree α)
  | [] => []
  | h::t => [foldl_Eapp_aux (mkNd_fo (mkNT nEapp) [h]) t]
/- HOL4: Definition foldl_DType_aux_def:
  foldl_DType_aux acc [] = acc ∧
  foldl_DType_aux acc (x::xs) =
    foldl_DType_aux (mkNd_fo (mkNT nDType) [acc;x]) xs
End -/
def foldl_DType_aux {α : Type} (acc : Tree α) : List (Tree α) → Tree α
  | [] => acc
  | x::xs => foldl_DType_aux (mkNd_fo (mkNT nDType) [acc,x]) xs
/- HOL4: Definition foldl_DType_fo_def:
  foldl_DType_fo [] = [] ∧
  foldl_DType_fo (h::t) =
    [foldl_DType_aux (mkNd_fo (mkNT nDType) [h]) t]
End -/
def foldl_DType_fo {α : Type} : List (Tree α) → List (Tree α)
  | [] => []
  | h::t => [foldl_DType_aux (mkNd_fo (mkNT nDType) [h]) t]
/- HOL4: Definition ptPapply0_fo_def:
  ptPapply0_fo c [] = [] ∧
  ptPapply0_fo c [pb_pt] = [mkNd_fo (mkNT nPapp) [c; pb_pt]] ∧
  ptPapply0_fo c (pb::pbs) = ptPapply0_fo (mkNd_fo (mkNT nPConApp) [c; pb]) pbs
End -/
def ptPapply0_fo {α : Type} (c : Tree α) : List (Tree α) → List (Tree α)
  | [] => []
  | [x] => [mkNd_fo (mkNT nPapp) [c,x]]
  | x::xs => ptPapply0_fo (mkNd_fo (mkNT nPConApp) [c,x]) xs
/- HOL4: Definition ptPapply_fo_def:
  ptPapply_fo [] = [] ∧
  ptPapply_fo [_] = [] ∧
  ptPapply_fo (c::rest) = ptPapply0_fo (mkNd_fo (mkNT nPConApp) [c]) rest
End -/
def ptPapply_fo {α : Type} : List (Tree α) → List (Tree α)
  | c::x::xs => ptPapply0_fo (mkNd_fo (mkNT nPConApp) [c]) (x::xs)
  | _ => []
/- HOL4: Definition eval_papp_ctor_rpt_fo_def:
  eval_papp_ctor_rpt_fo pts =
    if LENGTH pts = 1 then [mkNd_fo (mkNT nPapp) [mkNd_fo (mkNT nPbase) [HD pts]]]
    else if 1 < LENGTH pts then ptPapply_fo pts
    else []
End -/
def eval_papp_ctor_rpt_fo {α : Type} : List (Tree α) → List (Tree α)
  | [x] => [mkNd_fo (mkNT nPapp) [mkNd_fo (mkNT nPbase) [x]]]
  | xs => ptPapply_fo xs
/- HOL4: Definition eval_binary_def:
  (eval_binary SemB_first v2 v1 = v2) ∧
  (eval_binary SemB_second v2 v1 = v1) ∧
  (eval_binary SemB_append v2 v1 = v2 ++ v1) ∧
  (eval_binary (SemB_mklinfix tgt) v2 v1 =
     case v2 of
       [] => []
     | h::_ => [mk_linfix_fo tgt (mkNd_fo tgt [h]) v1]) ∧
  (eval_binary SemB_foldl_Eapp v2 v1 = foldl_Eapp_fo (v2 ++ v1)) ∧
  (eval_binary SemB_foldl_DType v2 v1 = foldl_DType_fo (v2 ++ v1)) ∧
  (eval_binary SemB_papp_ctor_rpt v2 v1 = eval_papp_ctor_rpt_fo (v2 ++ v1)) ∧
  (eval_binary SemB_ebase_paren_apply v2 v1 = peg_Ebase_paren_fo v2) ∧
  (eval_binary (SemB_bindNT0 tgt) v2 v1 = [mkNd_fo tgt (v2 ++ v1)])
End -/
def eval_binary (b : sem_b) (x y : Trees) : Trees :=
  match b with
  | SemB_first => x
  | SemB_second => y
  | SemB_append => x ++ y
  | SemB_mklinfix n => match x with
    | [] => []
    | h::_ => [mk_linfix_fo n (mkNd_fo n [h]) y]
  | SemB_foldl_Eapp => foldl_Eapp_fo (x ++ y)
  | SemB_foldl_DType => foldl_DType_fo (x ++ y)
  | SemB_papp_ctor_rpt => eval_papp_ctor_rpt_fo (x ++ y)
  | SemB_ebase_paren_apply => peg_Ebase_paren_fo x
  | SemB_bindNT0 n => [mkNd_fo n (x ++ y)]
/- HOL4: Definition eval_combine_def:
  eval_combine s =
    case s of
      INL x => x
    | INR y => y
End -/
def eval_combine {α : Type} : Sum α α → α := Sum.elim id id
/- HOL4: Definition eval_fold_def:
  eval_fold  vs = FLAT vs
End -/
def eval_fold {α : Type} (vs : List (List α)) := FLAT vs
/- HOL4: Datatype:
  token_alpha_check =
    TokenAlpha_nonempty
  | TokenAlpha_upper_initial
  | TokenAlpha_lower_initial_not_reserved
End -/
inductive token_alpha_check where
  | TokenAlpha_nonempty : token_alpha_check
  | TokenAlpha_upper_initial : token_alpha_check
  | TokenAlpha_lower_initial_not_reserved : token_alpha_check
  deriving Nonempty
export token_alpha_check (TokenAlpha_nonempty TokenAlpha_upper_initial TokenAlpha_lower_initial_not_reserved)
/- HOL4: Definition eval_token_alpha_check_def:
  (eval_token_alpha_check TokenAlpha_nonempty s ⇔ s ≠ «») ∧
  (eval_token_alpha_check TokenAlpha_upper_initial s ⇔
     if s = «» then F else isUpper (strsub s 0)) ∧
  (eval_token_alpha_check TokenAlpha_lower_initial_not_reserved s ⇔
     if s = «» then F else ¬isUpper (strsub s 0) ∧
     s ≠ «before» ∧
     s <>  «div» ∧
     s <> «mod» /\
     s <> «o»)
End -/
def eval_token_alpha_check (p : token_alpha_check) (s : mlstring) : Prop :=
  match p with
  | TokenAlpha_nonempty => s ≠ mlit ""
  | TokenAlpha_upper_initial => if s = mlit "" then False else isUpper (strsub s 0)
  | TokenAlpha_lower_initial_not_reserved =>
    if s = mlit "" then False else
      ¬ isUpper (strsub s 0) ∧ s ≠ mlit "before" ∧ s ≠ mlit "div" ∧
      s ≠ mlit "mod" ∧ s ≠ mlit "o"
/- HOL4: Datatype:
  token_symbol_check =
    TokenSymbol_nonempty
  | TokenSymbol_valid_mult
  | TokenSymbol_valid_add
  | TokenSymbol_valid_rel
  | TokenSymbol_valid_list
  | TokenSymbol_valid_prefix
End -/
inductive token_symbol_check where
  | TokenSymbol_nonempty : token_symbol_check
  | TokenSymbol_valid_mult : token_symbol_check
  | TokenSymbol_valid_add : token_symbol_check
  | TokenSymbol_valid_rel : token_symbol_check
  | TokenSymbol_valid_list : token_symbol_check
  | TokenSymbol_valid_prefix : token_symbol_check
  deriving Nonempty
export token_symbol_check (TokenSymbol_nonempty TokenSymbol_valid_mult TokenSymbol_valid_add TokenSymbol_valid_rel TokenSymbol_valid_list TokenSymbol_valid_prefix)
/- HOL4: Definition in_set_def:
  in_set (x:'a) [] = F ∧
  in_set x (y::ys) = (x = y ∨ in_set x ys)
End -/
def in_set {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ in_set x ys
/- HOL4: Definition validAddSym_alt_def:
  validAddSym_alt s =
    case s of
    | [] => F
    | c::t =>
        in_set c [#"+"; #"-"; #"\094"] ∨
        (t ≠ [] ∧ c = #"|")
End -/
def validAddSym_alt : string → Prop
  | [] => False
  | c::t => in_set c [chr '+',chr '-',CHR 94] ∨ (t ≠ [] ∧ c = chr '|')
/- HOL4: Definition eval_token_symbol_check_def:
  (eval_token_symbol_check TokenSymbol_nonempty s ⇔ s ≠ «») ∧
  (eval_token_symbol_check TokenSymbol_valid_mult s ⇔ validMultSym (explode s)) ∧
  (eval_token_symbol_check TokenSymbol_valid_add s ⇔ validAddSym_alt (explode s)) ∧
  (eval_token_symbol_check TokenSymbol_valid_rel s ⇔ validRelSym (explode s)) ∧
  (eval_token_symbol_check TokenSymbol_valid_list s ⇔ validListSym (explode s)) ∧
  (eval_token_symbol_check TokenSymbol_valid_prefix s ⇔ validPrefixSym (explode s))
End -/
def eval_token_symbol_check (p : token_symbol_check) (s : mlstring) : Prop :=
  match p with
  | TokenSymbol_nonempty => s ≠ mlit ""
  | TokenSymbol_valid_mult => validMultSym (explode s)
  | TokenSymbol_valid_add => validAddSym_alt (explode s)
  | TokenSymbol_valid_rel => validRelSym (explode s)
  | TokenSymbol_valid_list => validListSym (explode s)
  | TokenSymbol_valid_prefix => validPrefixSym (explode s)
/- HOL4: Datatype:
  token_longid_check =
    TokenLongid_tail_nonempty
  | TokenLongid_tail_nonempty_head_alpha_not_upper
  | TokenLongid_ctor_upper_initial
End -/
inductive token_longid_check where
  | TokenLongid_tail_nonempty : token_longid_check
  | TokenLongid_tail_nonempty_head_alpha_not_upper : token_longid_check
  | TokenLongid_ctor_upper_initial : token_longid_check
  deriving Nonempty
export token_longid_check (TokenLongid_tail_nonempty TokenLongid_tail_nonempty_head_alpha_not_upper TokenLongid_ctor_upper_initial)
/- HOL4: Definition eval_token_longid_check_def:
  (eval_token_longid_check TokenLongid_tail_nonempty (str,s) ⇔ s ≠ «») ∧
  (eval_token_longid_check TokenLongid_tail_nonempty_head_alpha_not_upper (str,s) ⇔
     s ≠ «» ∧ (isAlpha (strsub s 0) ⇒ ¬isUpper (strsub s 0))) ∧
  (eval_token_longid_check TokenLongid_ctor_upper_initial (str,s) ⇔
     s ≠ «» ∧ isAlpha (strsub s 0) ∧ isUpper (strsub s 0))
End -/
def eval_token_longid_check {α : Type} (p : token_longid_check) (x : α × mlstring) : Prop :=
  let s := x.2
  s ≠ mlit "" ∧ match p with
  | TokenLongid_tail_nonempty => True
  | TokenLongid_tail_nonempty_head_alpha_not_upper => isAlpha (strsub s 0) → ¬ isUpper (strsub s 0)
  | TokenLongid_ctor_upper_initial => isAlpha (strsub s 0) ∧ isUpper (strsub s 0)
/- HOL4: Definition eval_token_longid_check_alt_def:
  (eval_token_longid_check_alt TokenLongid_tail_nonempty (str,s) ⇔
     s ≠ «») ∧
  (eval_token_longid_check_alt
     TokenLongid_tail_nonempty_head_alpha_not_upper (str,s) ⇔
     if s = «» then F
     else isAlpha (strsub s 0) ⇒ ¬isUpper (strsub s 0)) ∧
  (eval_token_longid_check_alt TokenLongid_ctor_upper_initial (str,s) ⇔
     if s = «» then F
     else isAlpha (strsub s 0) ∧ isUpper (strsub s 0))
End -/
def eval_token_longid_check_alt {α : Type} (p : token_longid_check) (x : α × mlstring) : Prop :=
  let s := x.2
  match p with
  | TokenLongid_tail_nonempty => s ≠ mlit ""
  | TokenLongid_tail_nonempty_head_alpha_not_upper =>
    if s = mlit "" then False else isAlpha (strsub s 0) → ¬ isUpper (strsub s 0)
  | TokenLongid_ctor_upper_initial =>
    if s = mlit "" then False else isAlpha (strsub s 0) ∧ isUpper (strsub s 0)
/- HOL4: Datatype:
  token_check =
    TokenCheck_always
  | TokenCheck_never
  | TokenCheck_eq token
  | TokenCheck_isInt
  | TokenCheck_isString
  | TokenCheck_isChar
  | TokenCheck_isWord
  | TokenCheck_isFFI
  | TokenCheck_alpha token_alpha_check
  | TokenCheck_symbol token_symbol_check
  | TokenCheck_longid token_longid_check
  | TokenCheck_isTyvarT
  | TokenCheck_isAlphaSym
  | TokenCheck_isLongidT
  | TokenCheck_isLongModidT
  | TokenCheck_opid_longid_nonempty
  | TokenCheck_opid_symbol_nonempty
  | TokenCheck_opid_alpha_nonempty
End -/
inductive token_check where
  | TokenCheck_always : token_check
  | TokenCheck_never : token_check
  | TokenCheck_eq : token → token_check
  | TokenCheck_isInt : token_check
  | TokenCheck_isString : token_check
  | TokenCheck_isChar : token_check
  | TokenCheck_isWord : token_check
  | TokenCheck_isFFI : token_check
  | TokenCheck_alpha : token_alpha_check → token_check
  | TokenCheck_symbol : token_symbol_check → token_check
  | TokenCheck_longid : token_longid_check → token_check
  | TokenCheck_isTyvarT : token_check
  | TokenCheck_isAlphaSym : token_check
  | TokenCheck_isLongidT : token_check
  | TokenCheck_isLongModidT : token_check
  | TokenCheck_opid_longid_nonempty : token_check
  | TokenCheck_opid_symbol_nonempty : token_check
  | TokenCheck_opid_alpha_nonempty : token_check
  deriving Nonempty
export token_check (TokenCheck_always TokenCheck_never TokenCheck_eq TokenCheck_isInt TokenCheck_isString TokenCheck_isChar TokenCheck_isWord TokenCheck_isFFI TokenCheck_alpha TokenCheck_symbol TokenCheck_longid TokenCheck_isTyvarT TokenCheck_isAlphaSym TokenCheck_isLongidT TokenCheck_isLongModidT TokenCheck_opid_longid_nonempty TokenCheck_opid_symbol_nonempty TokenCheck_opid_alpha_nonempty)
/- HOL4: Definition eval_token_check_def:
  eval_token_check token_check (t,l) =
  case token_check of
  | TokenCheck_always => T
  | TokenCheck_never  => F
  | TokenCheck_eq t0 => (t = t0)
  | TokenCheck_isInt => isInt t
  | TokenCheck_isString => isString t
  | TokenCheck_isChar => isCharT t
  | TokenCheck_isWord => isWordT t
  | TokenCheck_isFFI => IS_SOME (destFFIT t)
  | TokenCheck_alpha a =>
      (case destAlphaT t of
       | NONE => F
       | SOME s => eval_token_alpha_check a s)
  | TokenCheck_symbol p =>
      (case destSymbolT t of
       NONE => F
       | SOME s => eval_token_symbol_check p s)
  | TokenCheck_longid p =>
                      ( case destLongidT t of
                          NONE => F
                        | SOME ls => eval_token_longid_check_alt p ls)
  | TokenCheck_isTyvarT => isTyvarT t
  | TokenCheck_isAlphaSym  => isAlphaSym t
  | TokenCheck_isLongidT => isLongidT t
  | TokenCheck_isLongModidT => isLongModidT t
  | TokenCheck_opid_longid_nonempty =>
      (     case destLongidT t of NONE => F | SOME (_,s) =>  s ≠ «»)
  | TokenCheck_opid_symbol_nonempty =>
      (     case destSymbolT t of NONE => F | SOME s => s ≠ «»)
  | TokenCheck_opid_alpha_nonempty =>

     case destAlphaT t of NONE => F | SOME s => s ≠ «»
End -/
def eval_token_check {α : Type} (p : token_check) (x : token × α) : Prop :=
  let t := x.1
  match p with
  | TokenCheck_always => True
  | TokenCheck_never => False
  | TokenCheck_eq t0 => t = t0
  | TokenCheck_isInt => isInt t
  | TokenCheck_isString => isString t
  | TokenCheck_isChar => isCharT t
  | TokenCheck_isWord => isWordT t
  | TokenCheck_isFFI => IS_SOME (destFFIT t)
  | TokenCheck_alpha a => ∃ s, destAlphaT t = some s ∧ eval_token_alpha_check a s
  | TokenCheck_symbol a => ∃ s, destSymbolT t = some s ∧ eval_token_symbol_check a s
  | TokenCheck_longid a => ∃ s, destLongidT t = some s ∧ eval_token_longid_check_alt a s
  | TokenCheck_isTyvarT => isTyvarT t
  | TokenCheck_isAlphaSym => isAlphaSym t
  | TokenCheck_isLongidT => isLongidT t
  | TokenCheck_isLongModidT => isLongModidT t
  | TokenCheck_opid_longid_nonempty => ∃ s, destLongidT t = some s ∧ s.2 ≠ mlit ""
  | TokenCheck_opid_symbol_nonempty => ∃ s, destSymbolT t = some s ∧ s ≠ mlit ""
  | TokenCheck_opid_alpha_nonempty => ∃ s, destAlphaT t = some s ∧ s ≠ mlit ""
/- HOL4: Datatype:
  tok_map =
    TokenMap_mktokLf
  | TokenMap_empty_list
  | TokenMap_bindNT (MMLnonT inf)
End -/
inductive tok_map where
  | TokenMap_mktokLf : tok_map
  | TokenMap_empty_list : tok_map
  | TokenMap_bindNT : NT → tok_map
  deriving Nonempty
export tok_map (TokenMap_mktokLf TokenMap_empty_list TokenMap_bindNT)
/- HOL4: Definition eval_tok_map_def:
  eval_tok_map tm (t,l) = case tm of
                          | TokenMap_mktokLf => [Lf (TOK t, l)]
                          | TokenMap_empty_list =>  ([] : mlptree list)
                          | TokenMap_bindNT nnt => [Nd (nnt, l) [Lf (TOK t, l)]]
End -/
def eval_tok_map (m : tok_map) (p : token × locs) : Trees :=
  let l : Trees := [Lf (TOK p.1,p.2)]
  match m with
  | TokenMap_mktokLf => l
  | TokenMap_empty_list => []
  | TokenMap_bindNT n => [Nd (n,p.2) l]
/- HOL4: Overload EOF_fo[local] = “Locs EOFpt EOFpt” -/
abbrev EOF_fo := Locs EOFpt EOFpt
/- HOL4: Definition merge_err_option_def:
  merge_err_option eo ox =
    case (eo, ox) of
      (NONE, NONE) => NONE
    | (NONE, SOME x) => SOME x
    | (SOME x, NONE) => SOME x
    | (SOME _, SOME y) => SOME y
End -/
def merge_err_option {α : Type} (eo ox : Option α) := ox.orElse fun _ => eo
/- HOL4: Datatype:
  pegsym_fo =
    Empty_fo (mlptree list)
  | Any_fo tok_map
  | Tok_fo token_check tok_map
  | Nt_fo (MMLnonT inf) sem_u
  | Seq_fo pegsym_fo pegsym_fo sem_b
  | Choice_fo pegsym_fo pegsym_fo
  | Rpt_fo pegsym_fo
  | Not_fo pegsym_fo (mlptree list)
  | Error_fo string
End -/
inductive pegsym_fo where
  | Empty_fo : Trees → pegsym_fo
  | Any_fo : tok_map → pegsym_fo
  | Tok_fo : token_check → tok_map → pegsym_fo
  | Nt_fo : NT → sem_u → pegsym_fo
  | Seq_fo : pegsym_fo → pegsym_fo → sem_b → pegsym_fo
  | Choice_fo : pegsym_fo → pegsym_fo → pegsym_fo
  | Rpt_fo : pegsym_fo → pegsym_fo
  | Not_fo : pegsym_fo → Trees → pegsym_fo
  | Error_fo : string → pegsym_fo
  deriving Nonempty
export pegsym_fo (Empty_fo Any_fo Tok_fo Nt_fo Seq_fo Choice_fo Rpt_fo Not_fo Error_fo)
/- HOL4: Datatype:
  kont_fo =
    Ksym_fo pegsym_fo kont_fo kont_fo
  | App1_plain_fo sem_u kont_fo
  | App1_cl_fo kont_fo
  | App1_cr_fo kont_fo
  | App2_fo sem_b kont_fo
  | DropErr_fo kont_fo
  | AddErr_fo location$locs string kont_fo
  | CmpErrs_fo kont_fo
  | CmpEO_fo ((location$locs # string) option) kont_fo
  | ReturnTo_fo ((token # location$locs) list) ((mlptree list) option list) kont_fo
  | RestoreEO_fo ((location$locs # string) option) kont_fo
  | Poplist_fo kont_fo
  | Listsym_fo pegsym_fo kont_fo
  | Done_fo
  | Failed_fo
End -/
inductive kont_fo where
  | Ksym_fo : pegsym_fo → kont_fo → kont_fo → kont_fo
  | App1_plain_fo : sem_u → kont_fo → kont_fo
  | App1_cl_fo : kont_fo → kont_fo
  | App1_cr_fo : kont_fo → kont_fo
  | App2_fo : sem_b → kont_fo → kont_fo
  | DropErr_fo : kont_fo → kont_fo
  | AddErr_fo : locs → string → kont_fo → kont_fo
  | CmpErrs_fo : kont_fo → kont_fo
  | CmpEO_fo : ErrOpt → kont_fo → kont_fo
  | ReturnTo_fo : Input → Stack → kont_fo → kont_fo
  | RestoreEO_fo : ErrOpt → kont_fo → kont_fo
  | Poplist_fo : kont_fo → kont_fo
  | Listsym_fo : pegsym_fo → kont_fo → kont_fo
  | Done_fo : kont_fo
  | Failed_fo : kont_fo
  deriving Nonempty
export kont_fo (Ksym_fo App1_plain_fo App1_cl_fo App1_cr_fo App2_fo DropErr_fo AddErr_fo CmpErrs_fo CmpEO_fo ReturnTo_fo RestoreEO_fo Poplist_fo Listsym_fo Done_fo Failed_fo)
/- HOL4: Datatype:
  evalcase_fo =
    EV_fo pegsym_fo ((token # location$locs) list) ((mlptree list) option list)
          ((location$locs # string) option) ((location$locs # string) list) kont_fo kont_fo
  | AP_fo kont_fo ((token # location$locs) list) ((mlptree list) option list)
          ((location$locs # string) option) ((location$locs # string) list)
  | Result_fo (((token # location$locs) list, mlptree list, string) pegresult)
  | Looped_fo
End -/
inductive evalcase_fo where
  | EV_fo : pegsym_fo → Input → Stack → ErrOpt → Errors → kont_fo → kont_fo → evalcase_fo
  | AP_fo : kont_fo → Input → Stack → ErrOpt → Errors → evalcase_fo
  | Result_fo : Reply → evalcase_fo
  | Looped_fo : evalcase_fo
  deriving Nonempty
export evalcase_fo (EV_fo AP_fo Result_fo Looped_fo)
/- HOL4: Datatype:
  peg_fo =
    <| start : pegsym_fo ;
       anyEOF : string ;
       tokFALSE : string ;
       tokEOF : string ;
       notFAIL : string |>
End -/
structure peg_fo where
  start : pegsym_fo
  anyEOF : string
  tokFALSE : string
  tokEOF : string
  notFAIL : string
  deriving Nonempty
/- HOL4: Definition poplist_aux_def:
  poplist_aux acc (SOME h::t) = poplist_aux (h::acc) t ∧
  poplist_aux acc (NONE::t) = (acc,t) ∧
  poplist_aux acc [] = (acc,[])
End -/
def poplist_aux {α : Type} (acc : List α) : List (Option α) → List α × List (Option α)
  | some h::t => poplist_aux (h::acc) t
  | none::t => (acc,t)
  | [] => (acc,[])
/- HOL4: Definition poplistval_def:
  poplistval l =
    let (values,rest) = poplist_aux [] l in
      SOME (eval_fold values) :: rest
End -/
def poplistval {α : Type} (l : List (Option (List α))) :=
  let (vs,rs) := poplist_aux [] l
  some (eval_fold vs) :: rs
/- HOL4: Definition sloc_pexec_def:
  sloc_pexec (i:(token # location$locs) list) =
    case i of
      [] => EOF_fo
    | (c,l)::t => l
End -/
def sloc_pexec : Input → locs
  | [] => EOF_fo
  | (_,l)::_ => l
/- HOL4: Definition nt_rule_fo_def:
  nt_rule_fo (INL nV) =
    SOME
      (Choice_fo
        (Tok_fo
          (TokenCheck_alpha TokenAlpha_lower_initial_not_reserved)
          (TokenMap_bindNT (INL nV)))
        (Seq_fo
          (Tok_fo
            (TokenCheck_symbol TokenSymbol_valid_prefix)
            TokenMap_mktokLf)
          (Empty_fo [])
          (SemB_bindNT0 (INL nV)))) ∧
  nt_rule_fo (INL nFQV) =
    SOME
      (Choice_fo
        (Nt_fo (INL nV) (SemU_bindNT (INL nFQV)))
        (Tok_fo
          (TokenCheck_longid TokenLongid_tail_nonempty_head_alpha_not_upper)
          (TokenMap_bindNT (INL nFQV)))) ∧
  nt_rule_fo (INL nEliteral) =
    SOME
      (Choice_fo
        (Tok_fo TokenCheck_isInt (TokenMap_bindNT (INL nEliteral)))
        (Choice_fo
          (Tok_fo TokenCheck_isString (TokenMap_bindNT (INL nEliteral)))
          (Choice_fo
            (Tok_fo TokenCheck_isChar (TokenMap_bindNT (INL nEliteral)))
            (Choice_fo
              (Tok_fo TokenCheck_isWord (TokenMap_bindNT (INL nEliteral)))
              (Tok_fo TokenCheck_isFFI (TokenMap_bindNT (INL nEliteral))))))) ∧
  nt_rule_fo (INL nEbase) =
    SOME
      (Choice_fo
        (Nt_fo (INL nEliteral) (SemU_bindNT (INL nEbase)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
            (Seq_fo
              (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
              (Empty_fo [])
              SemB_append)
            (SemB_bindNT0 (INL nEbase)))
          (Choice_fo
            (Seq_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (INL nE) SemU_id)
                  (Choice_fo
                    (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
                    (Choice_fo
                      (Seq_fo
                        (Tok_fo (TokenCheck_eq CommaT) TokenMap_mktokLf)
                        (Seq_fo
                          (Nt_fo (INL nElist1) SemU_id)
                          (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
                          SemB_append)
                        SemB_append)
                      (Seq_fo
                        (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
                        (Seq_fo
                          (Nt_fo (INL nEseq) SemU_id)
                          (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
                          SemB_append)
                        SemB_append)))
                  SemB_append)
                SemB_append)
              (Empty_fo [])
              SemB_ebase_paren_apply)
            (Choice_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq LbrackT) TokenMap_mktokLf)
                (Seq_fo
                  (Choice_fo
                    (Nt_fo (INL nElist1) SemU_id)
                    (Empty_fo []))
                  (Seq_fo
                    (Tok_fo (TokenCheck_eq RbrackT) TokenMap_mktokLf)
                    (Empty_fo [])
                    SemB_append)
                  SemB_append)
                (SemB_bindNT0 (INL nEbase)))
              (Choice_fo
                (Seq_fo
                  (Tok_fo (TokenCheck_eq LetT) TokenMap_mktokLf)
                  (Seq_fo
                    (Nt_fo (INL nLetDecs) SemU_id)
                    (Seq_fo
                      (Tok_fo (TokenCheck_eq InT) TokenMap_mktokLf)
                      (Seq_fo
                        (Nt_fo (INL nEseq) SemU_id)
                        (Seq_fo
                          (Tok_fo (TokenCheck_eq EndT) TokenMap_mktokLf)
                          (Empty_fo [])
                          SemB_append)
                        SemB_append)
                      SemB_append)
                    SemB_append)
                  (SemB_bindNT0 (INL nEbase)))
                (Choice_fo
                  (Nt_fo (INL nFQV) (SemU_bindNT (INL nEbase)))
                  (Choice_fo
                    (Nt_fo (INL nConstructorName) (SemU_bindNT (INL nEbase)))
                    (Seq_fo
                      (Tok_fo (TokenCheck_eq OpT) TokenMap_mktokLf)
                      (Seq_fo
                        (Nt_fo (INL nOpID) SemU_id)
                        (Empty_fo [])
                        SemB_append)
                      (SemB_bindNT0 (INL nEbase)))))))))) ∧
  nt_rule_fo (INL nEapp) =
    SOME
      (Seq_fo
        (Nt_fo (INL nEbase) SemU_id)
        (Rpt_fo (Nt_fo (INL nEbase) SemU_id))
        SemB_foldl_Eapp) ∧
  nt_rule_fo (INL nEmult) =
    SOME
      (Seq_fo
        (Nt_fo (INL nEapp) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Nt_fo (INL nMultOps) SemU_id)
            (Nt_fo (INL nEapp) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (INL nEmult))) ∧
  nt_rule_fo (INL nEadd) =
    SOME
      (Seq_fo
        (Nt_fo (INL nEmult) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Nt_fo (INL nAddOps) SemU_id)
            (Nt_fo (INL nEmult) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (INL nEadd))) ∧
  nt_rule_fo (INL nElistop) =
    SOME
      (Seq_fo
        (Nt_fo (INL nEadd) SemU_id)
        (Choice_fo
          (Seq_fo
            (Nt_fo (INL nListOps) SemU_id)
            (Nt_fo (INL nElistop) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (INL nElistop))) ∧
  nt_rule_fo (INL nErel) =
    SOME
      (Seq_fo
        (Nt_fo (INL nElistop) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Nt_fo (INL nRelOps) SemU_id)
            (Nt_fo (INL nElistop) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (INL nErel))) ∧
  nt_rule_fo (INL nEcomp) =
    SOME
      (Seq_fo
        (Nt_fo (INL nErel) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Nt_fo (INL nCompOps) SemU_id)
            (Nt_fo (INL nErel) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (INL nEcomp))) ∧
  nt_rule_fo (INL nEbefore) =
    SOME
      (Seq_fo
        (Nt_fo (INL nEcomp) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq (AlphaT «before»)) TokenMap_mktokLf)
            (Nt_fo (INL nEcomp) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (INL nEbefore))) ∧
  nt_rule_fo (INL nEtyped) =
    SOME
      (Seq_fo
        (Nt_fo (INL nEbefore) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq ColonT) TokenMap_mktokLf)
            (Nt_fo (INL nType) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (INL nEtyped))) ∧
  nt_rule_fo (INL nElogicAND) =
    SOME
      (Seq_fo
        (Nt_fo (INL nEtyped) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq AndalsoT) TokenMap_mktokLf)
            (Nt_fo (INL nEtyped) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (INL nElogicAND))) ∧
  nt_rule_fo (INL nElogicOR) =
    SOME
      (Seq_fo
        (Nt_fo (INL nElogicAND) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq OrelseT) TokenMap_mktokLf)
            (Nt_fo (INL nElogicAND) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (INL nElogicOR))) ∧
  nt_rule_fo (INL nEhandle) =
    SOME
      (Seq_fo
        (Nt_fo (INL nElogicOR) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq HandleT) TokenMap_mktokLf)
            (Nt_fo (INL nPEs) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (INL nEhandle))) ∧
  nt_rule_fo (INL nE) =
    SOME
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq RaiseT) TokenMap_mktokLf)
          (Seq_fo (Nt_fo (INL nE) SemU_id) (Empty_fo []) SemB_append)
          (SemB_bindNT0 (INL nE)))
        (Choice_fo
          (Nt_fo (INL nEhandle) (SemU_bindNT (INL nE)))
          (Choice_fo
            (Seq_fo
              (Tok_fo (TokenCheck_eq IfT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (INL nE) SemU_id)
                (Seq_fo
                  (Tok_fo (TokenCheck_eq ThenT) TokenMap_mktokLf)
                  (Seq_fo
                    (Nt_fo (INL nE) SemU_id)
                    (Seq_fo
                      (Tok_fo (TokenCheck_eq ElseT) TokenMap_mktokLf)
                      (Seq_fo
                        (Nt_fo (INL nE) SemU_id)
                        (Empty_fo [])
                        SemB_append)
                      SemB_append)
                    SemB_append)
                  SemB_append)
                SemB_append)
              (SemB_bindNT0 (INL nE)))
            (Choice_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq FnT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (INL nPattern) SemU_id)
                  (Seq_fo
                    (Tok_fo (TokenCheck_eq DarrowT) TokenMap_mktokLf)
                    (Seq_fo
                      (Nt_fo (INL nE) SemU_id)
                      (Empty_fo [])
                      SemB_append)
                    SemB_append)
                  SemB_append)
                (SemB_bindNT0 (INL nE)))
              (Seq_fo
                (Tok_fo (TokenCheck_eq CaseT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (INL nE) SemU_id)
                  (Seq_fo
                    (Tok_fo (TokenCheck_eq OfT) TokenMap_mktokLf)
                    (Seq_fo
                      (Nt_fo (INL nPEs) SemU_id)
                      (Empty_fo [])
                      SemB_append)
                    SemB_append)
                  SemB_append)
                (SemB_bindNT0 (INL nE))))))) ∧
  nt_rule_fo (INL nTyvarN) =
    SOME
      (Seq_fo
        (Tok_fo TokenCheck_isTyvarT TokenMap_mktokLf)
        (Empty_fo [])
        (SemB_bindNT0 (INL nTyvarN))) ∧
  nt_rule_fo (INL nElist1) =
    SOME
      (Seq_fo
        (Nt_fo (INL nE) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq CommaT) TokenMap_mktokLf)
            (Nt_fo (INL nElist1) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (INL nElist1))) ∧
  nt_rule_fo (INL nMultOps) =
    SOME
      (Seq_fo
        (Choice_fo
          (Tok_fo
            (TokenCheck_symbol TokenSymbol_valid_mult)
            TokenMap_mktokLf)
          (Choice_fo
            (Tok_fo (TokenCheck_eq StarT) TokenMap_mktokLf)
            (Choice_fo
              (Tok_fo (TokenCheck_eq (AlphaT «mod»)) TokenMap_mktokLf)
              (Tok_fo (TokenCheck_eq (AlphaT «div»)) TokenMap_mktokLf))))
        (Empty_fo [])
        (SemB_bindNT0 (INL nMultOps))) ∧
  nt_rule_fo (INL nAddOps) =
    SOME
      (Seq_fo
        (Tok_fo
          (TokenCheck_symbol TokenSymbol_valid_add)
          TokenMap_mktokLf)
        (Empty_fo [])
        (SemB_bindNT0 (INL nAddOps))) ∧
  nt_rule_fo (INL nRelOps) =
    SOME
      (Seq_fo
        (Choice_fo
          (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
          (Tok_fo
            (TokenCheck_symbol TokenSymbol_valid_rel)
            TokenMap_mktokLf))
        (Empty_fo [])
        (SemB_bindNT0 (INL nRelOps))) ∧
  nt_rule_fo (INL nListOps) =
    SOME
      (Seq_fo
        (Tok_fo
          (TokenCheck_symbol TokenSymbol_valid_list)
          TokenMap_mktokLf)
        (Empty_fo [])
        (SemB_bindNT0 (INL nListOps))) ∧
  nt_rule_fo (INL nCompOps) =
    SOME
      (Seq_fo
        (Choice_fo
          (Tok_fo (TokenCheck_eq (SymbolT «:=»)) TokenMap_mktokLf)
          (Tok_fo (TokenCheck_eq (AlphaT «o»)) TokenMap_mktokLf))
        (Empty_fo [])
        (SemB_bindNT0 (INL nCompOps))) ∧
  nt_rule_fo (INL nOpID) =
    SOME
      (Choice_fo
        (Tok_fo
          TokenCheck_opid_longid_nonempty
          (TokenMap_bindNT (INL nOpID)))
        (Choice_fo
          (Tok_fo
            TokenCheck_opid_symbol_nonempty
            (TokenMap_bindNT (INL nOpID)))
          (Choice_fo
            (Tok_fo
              TokenCheck_opid_alpha_nonempty
              (TokenMap_bindNT (INL nOpID)))
            (Choice_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq StarT) TokenMap_mktokLf)
                (Empty_fo [])
                (SemB_bindNT0 (INL nOpID)))
              (Seq_fo
                (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
                (Empty_fo [])
                (SemB_bindNT0 (INL nOpID))))))) ∧
  nt_rule_fo (INL nEseq) =
    SOME
      (Seq_fo
        (Nt_fo (INL nE) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
            (Nt_fo (INL nEseq) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (INL nEseq))) ∧
  nt_rule_fo (INL nPEs) =
    SOME
      (Seq_fo
        (Nt_fo (INL nPattern) SemU_id)
        (Seq_fo
          (Tok_fo (TokenCheck_eq DarrowT) TokenMap_mktokLf)
          (Seq_fo (Nt_fo (INL nPE) SemU_id) (Empty_fo []) SemB_append)
          SemB_append)
        (SemB_bindNT0 (INL nPEs))) ∧
  nt_rule_fo (INL nPE) =
    SOME
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq IfT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (INL nE) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq ThenT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (INL nE) SemU_id)
                (Seq_fo
                  (Tok_fo (TokenCheck_eq ElseT) TokenMap_mktokLf)
                  (Seq_fo
                    (Nt_fo (INL nPE) SemU_id)
                    (Empty_fo [])
                    SemB_append)
                  SemB_append)
                SemB_append)
              SemB_append)
            SemB_append)
          (SemB_bindNT0 (INL nPE)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq CaseT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (INL nE) SemU_id)
              (Seq_fo
                (Tok_fo (TokenCheck_eq OfT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (INL nPEs) SemU_id)
                  (Empty_fo [])
                  SemB_append)
                SemB_append)
              SemB_append)
            (SemB_bindNT0 (INL nPE)))
          (Choice_fo
            (Seq_fo
              (Tok_fo (TokenCheck_eq FnT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (INL nPattern) SemU_id)
                (Seq_fo
                  (Tok_fo (TokenCheck_eq DarrowT) TokenMap_mktokLf)
                  (Seq_fo
                    (Nt_fo (INL nE) SemU_id)
                    (Empty_fo [])
                    SemB_append)
                  SemB_append)
                SemB_append)
              (SemB_bindNT0 (INL nPE)))
            (Choice_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq RaiseT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (INL nPE) SemU_id)
                  (Empty_fo [])
                  SemB_append)
                (SemB_bindNT0 (INL nPE)))
              (Seq_fo
                (Nt_fo (INL nElogicOR) SemU_id)
                (Seq_fo (Nt_fo (INL nPEsfx) SemU_id) (Empty_fo []) SemB_append)
                (SemB_bindNT0 (INL nPE))))))) ∧
  nt_rule_fo (INL nPEsfx) =
    SOME
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq HandleT) TokenMap_mktokLf)
          (Seq_fo (Nt_fo (INL nPEs) SemU_id) (Empty_fo []) SemB_append)
          (SemB_bindNT0 (INL nPEsfx)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq BarT) TokenMap_mktokLf)
            (Seq_fo (Nt_fo (INL nPEs) SemU_id) (Empty_fo []) SemB_append)
            (SemB_bindNT0 (INL nPEsfx)))
          (Seq_fo (Empty_fo []) (Empty_fo []) (SemB_bindNT0 (INL nPEsfx))))) ∧
  nt_rule_fo (INL nAndFDecls) =
    SOME
      (Seq_fo
        (Nt_fo (INL nFDecl) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq AndT) TokenMap_mktokLf)
            (Nt_fo (INL nFDecl) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (INL nAndFDecls))) ∧
  nt_rule_fo (INL nFDecl) =
    SOME
      (Seq_fo
        (Nt_fo (INL nV) SemU_id)
        (Seq_fo
          (Nt_fo (INL nPbaseList1) SemU_id)
          (Seq_fo
            (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
            (Seq_fo (Nt_fo (INL nE) SemU_id) (Empty_fo []) SemB_append)
            SemB_append)
          SemB_append)
        (SemB_bindNT0 (INL nFDecl))) ∧
  nt_rule_fo (INL nPbaseList1) =
    SOME
      (Seq_fo
        (Nt_fo (INL nPbase) SemU_id)
        (Choice_fo (Nt_fo (INL nPbaseList1) SemU_id) (Empty_fo []))
        (SemB_bindNT0 (INL nPbaseList1))) ∧
  nt_rule_fo (INL nType) =
    SOME
      (Seq_fo
        (Nt_fo (INL nPType) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq ArrowT) TokenMap_mktokLf)
            (Nt_fo (INL nType) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (INL nType))) ∧
  nt_rule_fo (INL nDType) =
    SOME
      (Seq_fo
        (Nt_fo (INL nTbase) SemU_id)
        (Rpt_fo (Nt_fo (INL nTyOp) SemU_id) )
        SemB_foldl_DType) ∧
  nt_rule_fo (INL nTbase) =
    SOME
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (INL nType) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
              (Empty_fo [])
              SemB_append)
            SemB_append)
          (SemB_bindNT0 (INL nTbase)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (INL nTypeList2) SemU_id)
              (Seq_fo
                (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (INL nTyOp) SemU_id)
                  (Empty_fo [])
                  SemB_append)
                SemB_append)
              SemB_append)
            (SemB_bindNT0 (INL nTbase)))
          (Choice_fo
            (Tok_fo TokenCheck_isTyvarT (TokenMap_bindNT (INL nTbase)))
            (Nt_fo (INL nTyOp) (SemU_bindNT (INL nTbase)))))) ∧
  nt_rule_fo (INL nPTbase) =
    SOME
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (INL nType) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
              (Empty_fo [])
              SemB_append)
            SemB_append)
          (SemB_bindNT0 (INL nPTbase)))
        (Choice_fo
          (Tok_fo TokenCheck_isTyvarT (TokenMap_bindNT (INL nPTbase)))
          (Nt_fo (INL nTyOp) (SemU_bindNT (INL nPTbase))))) ∧
  nt_rule_fo (INL nTypeList2) =
    SOME
      (Seq_fo
        (Nt_fo (INL nType) SemU_id)
        (Seq_fo
          (Tok_fo (TokenCheck_eq CommaT) TokenMap_mktokLf)
          (Seq_fo (Nt_fo (INL nTypeList1) SemU_id) (Empty_fo []) SemB_append)
          SemB_append)
        (SemB_bindNT0 (INL nTypeList2))) ∧
  nt_rule_fo (INL nTypeList1) =
    SOME
      (Seq_fo
        (Nt_fo (INL nType) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq CommaT) TokenMap_mktokLf)
            (Nt_fo (INL nTypeList1) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (INL nTypeList1))) ∧
  nt_rule_fo (INL nTbaseList) =
    SOME
      (Seq_fo
        (Choice_fo
          (Seq_fo
            (Nt_fo (INL nPTbase) SemU_id)
            (Seq_fo (Nt_fo (INL nTbaseList) SemU_id) (Empty_fo []) SemB_append)
            SemB_append)
          (Empty_fo []))
        (Empty_fo [])
        (SemB_bindNT0 (INL nTbaseList))) ∧
  nt_rule_fo (INL nTyOp) =
    SOME
      (Seq_fo
        (Choice_fo
          (Nt_fo (INL nUQTyOp) SemU_id)
          (Tok_fo TokenCheck_isLongidT TokenMap_mktokLf))
        (Empty_fo [])
        (SemB_bindNT0 (INL nTyOp))) ∧
  nt_rule_fo (INL nUQTyOp) =
    SOME
      (Seq_fo
        (Tok_fo TokenCheck_isAlphaSym TokenMap_mktokLf)
        (Empty_fo [])
        (SemB_bindNT0 (INL nUQTyOp))) ∧
  nt_rule_fo (INL nPType) =
    SOME
      (Seq_fo
        (Nt_fo (INL nDType) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq StarT) TokenMap_mktokLf)
            (Nt_fo (INL nPType) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (INL nPType))) ∧
  nt_rule_fo (INL nTypeName) =
    SOME
      (Choice_fo
        (Seq_fo
          (Nt_fo (INL nUQTyOp) SemU_id)
          (Empty_fo [])
          (SemB_bindNT0 (INL nTypeName)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (INL nTyVarList) SemU_id)
              (Seq_fo
                (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (INL nUQTyOp) SemU_id)
                  (Empty_fo [])
                  SemB_append)
                SemB_append)
              SemB_append)
            (SemB_bindNT0 (INL nTypeName)))
          (Seq_fo
            (Tok_fo TokenCheck_isTyvarT TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (INL nUQTyOp) SemU_id)
              (Empty_fo [])
              SemB_append)
            (SemB_bindNT0 (INL nTypeName))))) ∧
  nt_rule_fo (INL nTyVarList) =
    SOME
      (Seq_fo
        (Nt_fo (INL nTyvarN) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq CommaT) TokenMap_mktokLf)
            (Nt_fo (INL nTyvarN) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (INL nTyVarList))) ∧
  nt_rule_fo (INL nTypeDec) =
    SOME
      (Seq_fo
        (Tok_fo (TokenCheck_eq DatatypeT) TokenMap_mktokLf)
        (Seq_fo
          (Seq_fo
            (Nt_fo (INL nDtypeDecl) SemU_id)
            (Rpt_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq AndT) TokenMap_mktokLf)
                (Nt_fo (INL nDtypeDecl) SemU_id)
                SemB_append)
              )
            (SemB_mklinfix (INL nDtypeDecls)))
          (Empty_fo [])
          SemB_append)
        (SemB_bindNT0 (INL nTypeDec))) ∧
  nt_rule_fo (INL nDtypeDecl) =
    SOME
      (Seq_fo
        (Nt_fo (INL nTypeName) SemU_id)
        (Seq_fo
          (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (INL nDconstructor) SemU_id)
            (Rpt_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq BarT) TokenMap_mktokLf)
                (Nt_fo (INL nDconstructor) SemU_id)
                SemB_append)
              )
            (SemB_mklinfix (INL nDtypeCons)))
          SemB_append)
        (SemB_bindNT0 (INL nDtypeDecl))) ∧
  nt_rule_fo (INL nDconstructor) =
    SOME
      (Seq_fo
        (Nt_fo (INL nUQConstructorName) SemU_id)
        (Seq_fo (Nt_fo (INL nTbaseList) SemU_id) (Empty_fo []) SemB_append)
        (SemB_bindNT0 (INL nDconstructor))) ∧
  nt_rule_fo (INL nUQConstructorName) =
    SOME
      (Tok_fo
        (TokenCheck_alpha TokenAlpha_upper_initial)
        (TokenMap_bindNT (INL nUQConstructorName))) ∧
  nt_rule_fo (INL nConstructorName) =
    SOME
      (Choice_fo
        (Seq_fo
          (Nt_fo (INL nUQConstructorName) SemU_id)
          (Empty_fo [])
          (SemB_bindNT0 (INL nConstructorName)))
        (Tok_fo
          (TokenCheck_longid TokenLongid_ctor_upper_initial)
          (TokenMap_bindNT (INL nConstructorName)))) ∧
  nt_rule_fo (INL nPbase) =
    SOME
      (Seq_fo
        (Choice_fo
          (Nt_fo (INL nV) SemU_id)
          (Choice_fo
            (Nt_fo (INL nConstructorName) SemU_id)
            (Choice_fo
              (Tok_fo TokenCheck_isInt TokenMap_mktokLf)
              (Choice_fo
                (Tok_fo TokenCheck_isString TokenMap_mktokLf)
                (Choice_fo
                  (Tok_fo TokenCheck_isChar TokenMap_mktokLf)
                  (Choice_fo
                    (Nt_fo (INL nPtuple) SemU_id)
                    (Choice_fo
                      (Tok_fo (TokenCheck_eq UnderbarT) TokenMap_mktokLf)
                      (Choice_fo
                        (Seq_fo
                          (Tok_fo (TokenCheck_eq LbrackT) TokenMap_mktokLf)
                          (Seq_fo
                            (Choice_fo
                              (Nt_fo (INL nPatternList) SemU_id)
                              (Empty_fo []))
                            (Seq_fo
                              (Tok_fo (TokenCheck_eq RbrackT) TokenMap_mktokLf)
                              (Empty_fo [])
                              SemB_append)
                            SemB_append)
                          SemB_append)
                        (Seq_fo
                          (Tok_fo (TokenCheck_eq OpT) TokenMap_mktokLf)
                          (Seq_fo
                            (Nt_fo (INL nOpID) SemU_id)
                            (Empty_fo [])
                            SemB_append)
                          SemB_append)))))))))
        (Empty_fo [])
        (SemB_bindNT0 (INL nPbase))) ∧
  nt_rule_fo (INL nPapp) =
    SOME
      (Choice_fo
        (Seq_fo
          (Nt_fo (INL nConstructorName) SemU_id)
          (Rpt_fo (Nt_fo (INL nPbase) SemU_id) )
          SemB_papp_ctor_rpt)
        (Nt_fo (INL nPbase) (SemU_bindNT (INL nPapp)))) ∧
  nt_rule_fo (INL nPcons) =
    SOME
      (Seq_fo
        (Nt_fo (INL nPapp) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq (SymbolT «::»)) TokenMap_mktokLf)
            (Nt_fo (INL nPcons) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (INL nPcons))) ∧
  nt_rule_fo (INL nPas) =
    SOME
      (Seq_fo
        (Choice_fo
          (Seq_fo
            (Nt_fo (INL nV) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq AsT) TokenMap_mktokLf)
              (Empty_fo [])
              SemB_append)
            SemB_append)
          (Empty_fo []))
        (Seq_fo (Nt_fo (INL nPcons) SemU_id) (Empty_fo []) SemB_append)
        (SemB_bindNT0 (INL nPas))) ∧
  nt_rule_fo (INL nPattern) =
    SOME
      (Seq_fo
        (Nt_fo (INL nPas) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq ColonT) TokenMap_mktokLf)
            (Nt_fo (INL nType) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (INL nPattern))) ∧
  nt_rule_fo (INL nPatternList) =
    SOME
      (Seq_fo
        (Nt_fo (INL nPattern) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq CommaT) TokenMap_mktokLf)
            (Nt_fo (INL nPatternList) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (INL nPatternList))) ∧
  nt_rule_fo (INL nPtuple) =
    SOME
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
          (Seq_fo
            (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
            (Empty_fo [])
            SemB_append)
          (SemB_bindNT0 (INL nPtuple)))
        (Seq_fo
          (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (INL nPatternList) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
              (Empty_fo [])
              SemB_append)
            SemB_append)
          (SemB_bindNT0 (INL nPtuple)))) ∧
  nt_rule_fo (INL nLetDec) =
    SOME
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq ValT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (INL nPattern) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (INL nE) SemU_id)
                (Empty_fo [])
                SemB_append)
              SemB_append)
            SemB_append)
          (SemB_bindNT0 (INL nLetDec)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq FunT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (INL nAndFDecls) SemU_id)
              (Empty_fo [])
              SemB_append)
            (SemB_bindNT0 (INL nLetDec)))
          (Seq_fo
            (Tok_fo (TokenCheck_eq OpenT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (INL nModPath) SemU_id)
              (Empty_fo [])
              SemB_append)
            (SemB_bindNT0 (INL nLetDec))))) ∧
  nt_rule_fo (INL nLetDecs) =
    SOME
      (Choice_fo
        (Seq_fo
          (Nt_fo (INL nLetDec) SemU_id)
          (Seq_fo (Nt_fo (INL nLetDecs) SemU_id) (Empty_fo []) SemB_append)
          (SemB_bindNT0 (INL nLetDecs)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
            (Seq_fo (Nt_fo (INL nLetDecs) SemU_id) (Empty_fo []) SemB_append)
            (SemB_bindNT0 (INL nLetDecs)))
          (Seq_fo (Empty_fo []) (Empty_fo []) (SemB_bindNT0 (INL nLetDecs))))) ∧
  nt_rule_fo (INL nDecl) =
    SOME
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq ValT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (INL nPattern) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (INL nE) SemU_id)
                (Empty_fo [])
                SemB_append)
              SemB_append)
            SemB_append)
          (SemB_bindNT0 (INL nDecl)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq FunT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (INL nAndFDecls) SemU_id)
              (Empty_fo [])
              SemB_append)
            (SemB_bindNT0 (INL nDecl)))
          (Choice_fo
            (Seq_fo
              (Tok_fo (TokenCheck_eq ExceptionT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (INL nDconstructor) SemU_id)
                (Empty_fo [])
                SemB_append)
              (SemB_bindNT0 (INL nDecl)))
            (Choice_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq LocalT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (INL nDecls) SemU_id)
                  (Seq_fo
                    (Tok_fo (TokenCheck_eq InT) TokenMap_mktokLf)
                    (Seq_fo
                      (Nt_fo (INL nDecls) SemU_id)
                      (Seq_fo
                        (Tok_fo (TokenCheck_eq EndT) TokenMap_mktokLf)
                        (Empty_fo [])
                        SemB_append)
                      SemB_append)
                    SemB_append)
                  SemB_append)
                (SemB_bindNT0 (INL nDecl)))
              (Choice_fo
                (Seq_fo
                  (Nt_fo (INL nTypeDec) SemU_id)
                  (Empty_fo [])
                  (SemB_bindNT0 (INL nDecl)))
                (Choice_fo
                  (Seq_fo
                    (Nt_fo (INL nTypeAbbrevDec) SemU_id)
                    (Empty_fo [])
                    (SemB_bindNT0 (INL nDecl)))
                  (Choice_fo
                    (Seq_fo
                      (Tok_fo (TokenCheck_eq OpenT) TokenMap_mktokLf)
                      (Seq_fo
                        (Nt_fo (INL nModPath) SemU_id)
                        (Empty_fo [])
                        SemB_append)
                      (SemB_bindNT0 (INL nDecl)))
                    (Seq_fo
                      (Nt_fo (INL nStructure) SemU_id)
                      (Empty_fo [])
                      (SemB_bindNT0 (INL nDecl)))))))))) ∧
  nt_rule_fo (INL nTypeAbbrevDec) =
    SOME
      (Seq_fo
        (Tok_fo (TokenCheck_eq TypeT) TokenMap_mktokLf)
        (Seq_fo
          (Nt_fo (INL nTypeName) SemU_id)
          (Seq_fo
            (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (INL nType) SemU_id)
              (Empty_fo [])
              SemB_append)
            SemB_append)
          SemB_append)
        (SemB_bindNT0 (INL nTypeAbbrevDec))) ∧
  nt_rule_fo (INL nDecls) =
    SOME
      (Choice_fo
        (Seq_fo
          (Nt_fo (INL nDecl) SemU_id)
          (Seq_fo (Nt_fo (INL nDecls) SemU_id) (Empty_fo []) SemB_append)
          (SemB_bindNT0 (INL nDecls)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
            (Seq_fo (Nt_fo (INL nDecls) SemU_id) (Empty_fo []) SemB_append)
            (SemB_bindNT0 (INL nDecls)))
          (Seq_fo (Empty_fo []) (Empty_fo []) (SemB_bindNT0 (INL nDecls))))) ∧
  nt_rule_fo (INL nOptTypEqn) =
    SOME
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
          (Seq_fo (Nt_fo (INL nType) SemU_id) (Empty_fo []) SemB_append)
          (SemB_bindNT0 (INL nOptTypEqn)))
        (Seq_fo (Empty_fo []) (Empty_fo []) (SemB_bindNT0 (INL nOptTypEqn)))) ∧
  nt_rule_fo (INL nSpecLine) =
    SOME
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq ValT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (INL nV) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq ColonT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (INL nType) SemU_id)
                (Empty_fo [])
                SemB_append)
              SemB_append)
            SemB_append)
          (SemB_bindNT0 (INL nSpecLine)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq TypeT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (INL nTypeName) SemU_id)
              (Seq_fo (Nt_fo (INL nOptTypEqn) SemU_id) (Empty_fo []) SemB_append)
              SemB_append)
            (SemB_bindNT0 (INL nSpecLine)))
          (Choice_fo
            (Seq_fo
              (Tok_fo (TokenCheck_eq ExceptionT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (INL nDconstructor) SemU_id)
                (Empty_fo [])
                SemB_append)
              (SemB_bindNT0 (INL nSpecLine)))
            (Seq_fo
              (Nt_fo (INL nTypeDec) SemU_id)
              (Empty_fo [])
              (SemB_bindNT0 (INL nSpecLine)))))) ∧
  nt_rule_fo (INL nSpecLineList) =
    SOME
      (Choice_fo
        (Seq_fo
          (Nt_fo (INL nSpecLine) SemU_id)
          (Seq_fo (Nt_fo (INL nSpecLineList) SemU_id) (Empty_fo []) SemB_append)
          (SemB_bindNT0 (INL nSpecLineList)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
            (Seq_fo (Nt_fo (INL nSpecLineList) SemU_id) (Empty_fo []) SemB_append)
            (SemB_bindNT0 (INL nSpecLineList)))
          (Seq_fo (Empty_fo []) (Empty_fo []) (SemB_bindNT0 (INL nSpecLineList))))) ∧
  nt_rule_fo (INL nSignatureValue) =
    SOME
      (Seq_fo
        (Tok_fo (TokenCheck_eq SigT) TokenMap_mktokLf)
        (Seq_fo
          (Nt_fo (INL nSpecLineList) SemU_id)
          (Seq_fo
            (Tok_fo (TokenCheck_eq EndT) TokenMap_mktokLf)
            (Empty_fo [])
            SemB_append)
          SemB_append)
        (SemB_bindNT0 (INL nSignatureValue))) ∧
  nt_rule_fo (INL nOptionalSignatureAscription) =
    SOME
      (Seq_fo
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq SealT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (INL nSignatureValue) SemU_id)
              (Empty_fo [])
              SemB_append)
            SemB_append)
          (Empty_fo []))
        (Empty_fo [])
        (SemB_bindNT0 (INL nOptionalSignatureAscription))) ∧
  nt_rule_fo (INL nStructName) =
    SOME
      (Tok_fo
        (TokenCheck_alpha TokenAlpha_nonempty)
        (TokenMap_bindNT (INL nStructName))) ∧
  nt_rule_fo (INL nModPath) =
    SOME
      (Seq_fo
        (Choice_fo
          (Nt_fo (INL nStructName) SemU_id)
          (Tok_fo TokenCheck_isLongModidT TokenMap_mktokLf))
        (Empty_fo [])
        (SemB_bindNT0 (INL nModPath))) ∧
  nt_rule_fo (INL nStructure) =
    SOME
      (Seq_fo
        (Tok_fo (TokenCheck_eq StructureT) TokenMap_mktokLf)
        (Seq_fo
          (Nt_fo (INL nStructName) SemU_id)
          (Seq_fo
            (Nt_fo (INL nOptionalSignatureAscription) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
              (Seq_fo
                (Tok_fo (TokenCheck_eq StructT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (INL nDecls) SemU_id)
                  (Seq_fo
                    (Tok_fo (TokenCheck_eq EndT) TokenMap_mktokLf)
                    (Empty_fo [])
                    SemB_append)
                  SemB_append)
                SemB_append)
              SemB_append)
            SemB_append)
          SemB_append)
        (SemB_bindNT0 (INL nStructure))) ∧
  nt_rule_fo (INL nTopLevelDecs) =
    SOME
      (Choice_fo
        (Seq_fo
          (Seq_fo
            (Nt_fo (INL nE) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
              (Seq_fo (Nt_fo (INL nTopLevelDecs) SemU_id) (Empty_fo []) SemB_append)
              SemB_append)
            SemB_append)
          (Empty_fo [])
          (SemB_bindNT0 (INL nTopLevelDecs)))
        (Choice_fo
          (Seq_fo
            (Nt_fo (INL nDecl) SemU_id)
            (Seq_fo (Nt_fo (INL nNonETopLevelDecs) SemU_id) (Empty_fo []) SemB_append)
            (SemB_bindNT0 (INL nTopLevelDecs)))
          (Choice_fo
            (Seq_fo
              (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
              (Seq_fo (Nt_fo (INL nTopLevelDecs) SemU_id) (Empty_fo []) SemB_append)
              (SemB_bindNT0 (INL nTopLevelDecs)))
            (Seq_fo (Empty_fo []) (Empty_fo []) (SemB_bindNT0 (INL nTopLevelDecs)))))) ∧
  nt_rule_fo (INL nNonETopLevelDecs) =
    SOME
      (Choice_fo
        (Seq_fo
          (Nt_fo (INL nDecl) SemU_id)
          (Seq_fo (Nt_fo (INL nNonETopLevelDecs) SemU_id) (Empty_fo []) SemB_append)
          (SemB_bindNT0 (INL nNonETopLevelDecs)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
            (Seq_fo (Nt_fo (INL nTopLevelDecs) SemU_id) (Empty_fo []) SemB_append)
            (SemB_bindNT0 (INL nNonETopLevelDecs)))
          (Seq_fo (Empty_fo []) (Empty_fo []) (SemB_bindNT0 (INL nNonETopLevelDecs))))) ∧
  nt_rule_fo _ =
    NONE
End -/
def nt_rule_fo {α : Type} : Sum MMLnonT α → Option pegsym_fo
  | (Sum.inl nV) =>
    some
      (Choice_fo
        (Tok_fo
          (TokenCheck_alpha TokenAlpha_lower_initial_not_reserved)
          (TokenMap_bindNT (Sum.inl nV)))
        (Seq_fo
          (Tok_fo
            (TokenCheck_symbol TokenSymbol_valid_prefix)
            TokenMap_mktokLf)
          (Empty_fo [])
          (SemB_bindNT0 (Sum.inl nV))))
  | (Sum.inl nFQV) =>
    some
      (Choice_fo
        (Nt_fo (Sum.inl nV) (SemU_bindNT (Sum.inl nFQV)))
        (Tok_fo
          (TokenCheck_longid TokenLongid_tail_nonempty_head_alpha_not_upper)
          (TokenMap_bindNT (Sum.inl nFQV))))
  | (Sum.inl nEliteral) =>
    some
      (Choice_fo
        (Tok_fo TokenCheck_isInt (TokenMap_bindNT (Sum.inl nEliteral)))
        (Choice_fo
          (Tok_fo TokenCheck_isString (TokenMap_bindNT (Sum.inl nEliteral)))
          (Choice_fo
            (Tok_fo TokenCheck_isChar (TokenMap_bindNT (Sum.inl nEliteral)))
            (Choice_fo
              (Tok_fo TokenCheck_isWord (TokenMap_bindNT (Sum.inl nEliteral)))
              (Tok_fo TokenCheck_isFFI (TokenMap_bindNT (Sum.inl nEliteral)))))))
  | (Sum.inl nEbase) =>
    some
      (Choice_fo
        (Nt_fo (Sum.inl nEliteral) (SemU_bindNT (Sum.inl nEbase)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
            (Seq_fo
              (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
              (Empty_fo [])
              SemB_append)
            (SemB_bindNT0 (Sum.inl nEbase)))
          (Choice_fo
            (Seq_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (Sum.inl nE) SemU_id)
                  (Choice_fo
                    (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
                    (Choice_fo
                      (Seq_fo
                        (Tok_fo (TokenCheck_eq CommaT) TokenMap_mktokLf)
                        (Seq_fo
                          (Nt_fo (Sum.inl nElist1) SemU_id)
                          (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
                          SemB_append)
                        SemB_append)
                      (Seq_fo
                        (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
                        (Seq_fo
                          (Nt_fo (Sum.inl nEseq) SemU_id)
                          (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
                          SemB_append)
                        SemB_append)))
                  SemB_append)
                SemB_append)
              (Empty_fo [])
              SemB_ebase_paren_apply)
            (Choice_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq LbrackT) TokenMap_mktokLf)
                (Seq_fo
                  (Choice_fo
                    (Nt_fo (Sum.inl nElist1) SemU_id)
                    (Empty_fo []))
                  (Seq_fo
                    (Tok_fo (TokenCheck_eq RbrackT) TokenMap_mktokLf)
                    (Empty_fo [])
                    SemB_append)
                  SemB_append)
                (SemB_bindNT0 (Sum.inl nEbase)))
              (Choice_fo
                (Seq_fo
                  (Tok_fo (TokenCheck_eq LetT) TokenMap_mktokLf)
                  (Seq_fo
                    (Nt_fo (Sum.inl nLetDecs) SemU_id)
                    (Seq_fo
                      (Tok_fo (TokenCheck_eq InT) TokenMap_mktokLf)
                      (Seq_fo
                        (Nt_fo (Sum.inl nEseq) SemU_id)
                        (Seq_fo
                          (Tok_fo (TokenCheck_eq EndT) TokenMap_mktokLf)
                          (Empty_fo [])
                          SemB_append)
                        SemB_append)
                      SemB_append)
                    SemB_append)
                  (SemB_bindNT0 (Sum.inl nEbase)))
                (Choice_fo
                  (Nt_fo (Sum.inl nFQV) (SemU_bindNT (Sum.inl nEbase)))
                  (Choice_fo
                    (Nt_fo (Sum.inl nConstructorName) (SemU_bindNT (Sum.inl nEbase)))
                    (Seq_fo
                      (Tok_fo (TokenCheck_eq OpT) TokenMap_mktokLf)
                      (Seq_fo
                        (Nt_fo (Sum.inl nOpID) SemU_id)
                        (Empty_fo [])
                        SemB_append)
                      (SemB_bindNT0 (Sum.inl nEbase))))))))))
  | (Sum.inl nEapp) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nEbase) SemU_id)
        (Rpt_fo (Nt_fo (Sum.inl nEbase) SemU_id))
        SemB_foldl_Eapp)
  | (Sum.inl nEmult) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nEapp) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Nt_fo (Sum.inl nMultOps) SemU_id)
            (Nt_fo (Sum.inl nEapp) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (Sum.inl nEmult)))
  | (Sum.inl nEadd) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nEmult) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Nt_fo (Sum.inl nAddOps) SemU_id)
            (Nt_fo (Sum.inl nEmult) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (Sum.inl nEadd)))
  | (Sum.inl nElistop) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nEadd) SemU_id)
        (Choice_fo
          (Seq_fo
            (Nt_fo (Sum.inl nListOps) SemU_id)
            (Nt_fo (Sum.inl nElistop) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (Sum.inl nElistop)))
  | (Sum.inl nErel) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nElistop) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Nt_fo (Sum.inl nRelOps) SemU_id)
            (Nt_fo (Sum.inl nElistop) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (Sum.inl nErel)))
  | (Sum.inl nEcomp) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nErel) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Nt_fo (Sum.inl nCompOps) SemU_id)
            (Nt_fo (Sum.inl nErel) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (Sum.inl nEcomp)))
  | (Sum.inl nEbefore) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nEcomp) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq (AlphaT (mlit "before"))) TokenMap_mktokLf)
            (Nt_fo (Sum.inl nEcomp) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (Sum.inl nEbefore)))
  | (Sum.inl nEtyped) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nEbefore) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq ColonT) TokenMap_mktokLf)
            (Nt_fo (Sum.inl nType) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (Sum.inl nEtyped)))
  | (Sum.inl nElogicAND) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nEtyped) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq AndalsoT) TokenMap_mktokLf)
            (Nt_fo (Sum.inl nEtyped) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (Sum.inl nElogicAND)))
  | (Sum.inl nElogicOR) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nElogicAND) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq OrelseT) TokenMap_mktokLf)
            (Nt_fo (Sum.inl nElogicAND) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (Sum.inl nElogicOR)))
  | (Sum.inl nEhandle) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nElogicOR) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq HandleT) TokenMap_mktokLf)
            (Nt_fo (Sum.inl nPEs) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (Sum.inl nEhandle)))
  | (Sum.inl nE) =>
    some
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq RaiseT) TokenMap_mktokLf)
          (Seq_fo (Nt_fo (Sum.inl nE) SemU_id) (Empty_fo []) SemB_append)
          (SemB_bindNT0 (Sum.inl nE)))
        (Choice_fo
          (Nt_fo (Sum.inl nEhandle) (SemU_bindNT (Sum.inl nE)))
          (Choice_fo
            (Seq_fo
              (Tok_fo (TokenCheck_eq IfT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (Sum.inl nE) SemU_id)
                (Seq_fo
                  (Tok_fo (TokenCheck_eq ThenT) TokenMap_mktokLf)
                  (Seq_fo
                    (Nt_fo (Sum.inl nE) SemU_id)
                    (Seq_fo
                      (Tok_fo (TokenCheck_eq ElseT) TokenMap_mktokLf)
                      (Seq_fo
                        (Nt_fo (Sum.inl nE) SemU_id)
                        (Empty_fo [])
                        SemB_append)
                      SemB_append)
                    SemB_append)
                  SemB_append)
                SemB_append)
              (SemB_bindNT0 (Sum.inl nE)))
            (Choice_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq FnT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (Sum.inl nPattern) SemU_id)
                  (Seq_fo
                    (Tok_fo (TokenCheck_eq DarrowT) TokenMap_mktokLf)
                    (Seq_fo
                      (Nt_fo (Sum.inl nE) SemU_id)
                      (Empty_fo [])
                      SemB_append)
                    SemB_append)
                  SemB_append)
                (SemB_bindNT0 (Sum.inl nE)))
              (Seq_fo
                (Tok_fo (TokenCheck_eq CaseT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (Sum.inl nE) SemU_id)
                  (Seq_fo
                    (Tok_fo (TokenCheck_eq OfT) TokenMap_mktokLf)
                    (Seq_fo
                      (Nt_fo (Sum.inl nPEs) SemU_id)
                      (Empty_fo [])
                      SemB_append)
                    SemB_append)
                  SemB_append)
                (SemB_bindNT0 (Sum.inl nE)))))))
  | (Sum.inl nTyvarN) =>
    some
      (Seq_fo
        (Tok_fo TokenCheck_isTyvarT TokenMap_mktokLf)
        (Empty_fo [])
        (SemB_bindNT0 (Sum.inl nTyvarN)))
  | (Sum.inl nElist1) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nE) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq CommaT) TokenMap_mktokLf)
            (Nt_fo (Sum.inl nElist1) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (Sum.inl nElist1)))
  | (Sum.inl nMultOps) =>
    some
      (Seq_fo
        (Choice_fo
          (Tok_fo
            (TokenCheck_symbol TokenSymbol_valid_mult)
            TokenMap_mktokLf)
          (Choice_fo
            (Tok_fo (TokenCheck_eq StarT) TokenMap_mktokLf)
            (Choice_fo
              (Tok_fo (TokenCheck_eq (AlphaT (mlit "mod"))) TokenMap_mktokLf)
              (Tok_fo (TokenCheck_eq (AlphaT (mlit "div"))) TokenMap_mktokLf))))
        (Empty_fo [])
        (SemB_bindNT0 (Sum.inl nMultOps)))
  | (Sum.inl nAddOps) =>
    some
      (Seq_fo
        (Tok_fo
          (TokenCheck_symbol TokenSymbol_valid_add)
          TokenMap_mktokLf)
        (Empty_fo [])
        (SemB_bindNT0 (Sum.inl nAddOps)))
  | (Sum.inl nRelOps) =>
    some
      (Seq_fo
        (Choice_fo
          (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
          (Tok_fo
            (TokenCheck_symbol TokenSymbol_valid_rel)
            TokenMap_mktokLf))
        (Empty_fo [])
        (SemB_bindNT0 (Sum.inl nRelOps)))
  | (Sum.inl nListOps) =>
    some
      (Seq_fo
        (Tok_fo
          (TokenCheck_symbol TokenSymbol_valid_list)
          TokenMap_mktokLf)
        (Empty_fo [])
        (SemB_bindNT0 (Sum.inl nListOps)))
  | (Sum.inl nCompOps) =>
    some
      (Seq_fo
        (Choice_fo
          (Tok_fo (TokenCheck_eq (SymbolT (mlit ":="))) TokenMap_mktokLf)
          (Tok_fo (TokenCheck_eq (AlphaT (mlit "o"))) TokenMap_mktokLf))
        (Empty_fo [])
        (SemB_bindNT0 (Sum.inl nCompOps)))
  | (Sum.inl nOpID) =>
    some
      (Choice_fo
        (Tok_fo
          TokenCheck_opid_longid_nonempty
          (TokenMap_bindNT (Sum.inl nOpID)))
        (Choice_fo
          (Tok_fo
            TokenCheck_opid_symbol_nonempty
            (TokenMap_bindNT (Sum.inl nOpID)))
          (Choice_fo
            (Tok_fo
              TokenCheck_opid_alpha_nonempty
              (TokenMap_bindNT (Sum.inl nOpID)))
            (Choice_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq StarT) TokenMap_mktokLf)
                (Empty_fo [])
                (SemB_bindNT0 (Sum.inl nOpID)))
              (Seq_fo
                (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
                (Empty_fo [])
                (SemB_bindNT0 (Sum.inl nOpID)))))))
  | (Sum.inl nEseq) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nE) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
            (Nt_fo (Sum.inl nEseq) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (Sum.inl nEseq)))
  | (Sum.inl nPEs) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nPattern) SemU_id)
        (Seq_fo
          (Tok_fo (TokenCheck_eq DarrowT) TokenMap_mktokLf)
          (Seq_fo (Nt_fo (Sum.inl nPE) SemU_id) (Empty_fo []) SemB_append)
          SemB_append)
        (SemB_bindNT0 (Sum.inl nPEs)))
  | (Sum.inl nPE) =>
    some
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq IfT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (Sum.inl nE) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq ThenT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (Sum.inl nE) SemU_id)
                (Seq_fo
                  (Tok_fo (TokenCheck_eq ElseT) TokenMap_mktokLf)
                  (Seq_fo
                    (Nt_fo (Sum.inl nPE) SemU_id)
                    (Empty_fo [])
                    SemB_append)
                  SemB_append)
                SemB_append)
              SemB_append)
            SemB_append)
          (SemB_bindNT0 (Sum.inl nPE)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq CaseT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (Sum.inl nE) SemU_id)
              (Seq_fo
                (Tok_fo (TokenCheck_eq OfT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (Sum.inl nPEs) SemU_id)
                  (Empty_fo [])
                  SemB_append)
                SemB_append)
              SemB_append)
            (SemB_bindNT0 (Sum.inl nPE)))
          (Choice_fo
            (Seq_fo
              (Tok_fo (TokenCheck_eq FnT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (Sum.inl nPattern) SemU_id)
                (Seq_fo
                  (Tok_fo (TokenCheck_eq DarrowT) TokenMap_mktokLf)
                  (Seq_fo
                    (Nt_fo (Sum.inl nE) SemU_id)
                    (Empty_fo [])
                    SemB_append)
                  SemB_append)
                SemB_append)
              (SemB_bindNT0 (Sum.inl nPE)))
            (Choice_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq RaiseT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (Sum.inl nPE) SemU_id)
                  (Empty_fo [])
                  SemB_append)
                (SemB_bindNT0 (Sum.inl nPE)))
              (Seq_fo
                (Nt_fo (Sum.inl nElogicOR) SemU_id)
                (Seq_fo (Nt_fo (Sum.inl nPEsfx) SemU_id) (Empty_fo []) SemB_append)
                (SemB_bindNT0 (Sum.inl nPE)))))))
  | (Sum.inl nPEsfx) =>
    some
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq HandleT) TokenMap_mktokLf)
          (Seq_fo (Nt_fo (Sum.inl nPEs) SemU_id) (Empty_fo []) SemB_append)
          (SemB_bindNT0 (Sum.inl nPEsfx)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq BarT) TokenMap_mktokLf)
            (Seq_fo (Nt_fo (Sum.inl nPEs) SemU_id) (Empty_fo []) SemB_append)
            (SemB_bindNT0 (Sum.inl nPEsfx)))
          (Seq_fo (Empty_fo []) (Empty_fo []) (SemB_bindNT0 (Sum.inl nPEsfx)))))
  | (Sum.inl nAndFDecls) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nFDecl) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq AndT) TokenMap_mktokLf)
            (Nt_fo (Sum.inl nFDecl) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (Sum.inl nAndFDecls)))
  | (Sum.inl nFDecl) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nV) SemU_id)
        (Seq_fo
          (Nt_fo (Sum.inl nPbaseList1) SemU_id)
          (Seq_fo
            (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
            (Seq_fo (Nt_fo (Sum.inl nE) SemU_id) (Empty_fo []) SemB_append)
            SemB_append)
          SemB_append)
        (SemB_bindNT0 (Sum.inl nFDecl)))
  | (Sum.inl nPbaseList1) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nPbase) SemU_id)
        (Choice_fo (Nt_fo (Sum.inl nPbaseList1) SemU_id) (Empty_fo []))
        (SemB_bindNT0 (Sum.inl nPbaseList1)))
  | (Sum.inl nType) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nPType) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq ArrowT) TokenMap_mktokLf)
            (Nt_fo (Sum.inl nType) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (Sum.inl nType)))
  | (Sum.inl nDType) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nTbase) SemU_id)
        (Rpt_fo (Nt_fo (Sum.inl nTyOp) SemU_id) )
        SemB_foldl_DType)
  | (Sum.inl nTbase) =>
    some
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (Sum.inl nType) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
              (Empty_fo [])
              SemB_append)
            SemB_append)
          (SemB_bindNT0 (Sum.inl nTbase)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (Sum.inl nTypeList2) SemU_id)
              (Seq_fo
                (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (Sum.inl nTyOp) SemU_id)
                  (Empty_fo [])
                  SemB_append)
                SemB_append)
              SemB_append)
            (SemB_bindNT0 (Sum.inl nTbase)))
          (Choice_fo
            (Tok_fo TokenCheck_isTyvarT (TokenMap_bindNT (Sum.inl nTbase)))
            (Nt_fo (Sum.inl nTyOp) (SemU_bindNT (Sum.inl nTbase))))))
  | (Sum.inl nPTbase) =>
    some
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (Sum.inl nType) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
              (Empty_fo [])
              SemB_append)
            SemB_append)
          (SemB_bindNT0 (Sum.inl nPTbase)))
        (Choice_fo
          (Tok_fo TokenCheck_isTyvarT (TokenMap_bindNT (Sum.inl nPTbase)))
          (Nt_fo (Sum.inl nTyOp) (SemU_bindNT (Sum.inl nPTbase)))))
  | (Sum.inl nTypeList2) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nType) SemU_id)
        (Seq_fo
          (Tok_fo (TokenCheck_eq CommaT) TokenMap_mktokLf)
          (Seq_fo (Nt_fo (Sum.inl nTypeList1) SemU_id) (Empty_fo []) SemB_append)
          SemB_append)
        (SemB_bindNT0 (Sum.inl nTypeList2)))
  | (Sum.inl nTypeList1) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nType) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq CommaT) TokenMap_mktokLf)
            (Nt_fo (Sum.inl nTypeList1) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (Sum.inl nTypeList1)))
  | (Sum.inl nTbaseList) =>
    some
      (Seq_fo
        (Choice_fo
          (Seq_fo
            (Nt_fo (Sum.inl nPTbase) SemU_id)
            (Seq_fo (Nt_fo (Sum.inl nTbaseList) SemU_id) (Empty_fo []) SemB_append)
            SemB_append)
          (Empty_fo []))
        (Empty_fo [])
        (SemB_bindNT0 (Sum.inl nTbaseList)))
  | (Sum.inl nTyOp) =>
    some
      (Seq_fo
        (Choice_fo
          (Nt_fo (Sum.inl nUQTyOp) SemU_id)
          (Tok_fo TokenCheck_isLongidT TokenMap_mktokLf))
        (Empty_fo [])
        (SemB_bindNT0 (Sum.inl nTyOp)))
  | (Sum.inl nUQTyOp) =>
    some
      (Seq_fo
        (Tok_fo TokenCheck_isAlphaSym TokenMap_mktokLf)
        (Empty_fo [])
        (SemB_bindNT0 (Sum.inl nUQTyOp)))
  | (Sum.inl nPType) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nDType) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq StarT) TokenMap_mktokLf)
            (Nt_fo (Sum.inl nPType) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (Sum.inl nPType)))
  | (Sum.inl nTypeName) =>
    some
      (Choice_fo
        (Seq_fo
          (Nt_fo (Sum.inl nUQTyOp) SemU_id)
          (Empty_fo [])
          (SemB_bindNT0 (Sum.inl nTypeName)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (Sum.inl nTyVarList) SemU_id)
              (Seq_fo
                (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (Sum.inl nUQTyOp) SemU_id)
                  (Empty_fo [])
                  SemB_append)
                SemB_append)
              SemB_append)
            (SemB_bindNT0 (Sum.inl nTypeName)))
          (Seq_fo
            (Tok_fo TokenCheck_isTyvarT TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (Sum.inl nUQTyOp) SemU_id)
              (Empty_fo [])
              SemB_append)
            (SemB_bindNT0 (Sum.inl nTypeName)))))
  | (Sum.inl nTyVarList) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nTyvarN) SemU_id)
        (Rpt_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq CommaT) TokenMap_mktokLf)
            (Nt_fo (Sum.inl nTyvarN) SemU_id)
            SemB_append)
          )
        (SemB_mklinfix (Sum.inl nTyVarList)))
  | (Sum.inl nTypeDec) =>
    some
      (Seq_fo
        (Tok_fo (TokenCheck_eq DatatypeT) TokenMap_mktokLf)
        (Seq_fo
          (Seq_fo
            (Nt_fo (Sum.inl nDtypeDecl) SemU_id)
            (Rpt_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq AndT) TokenMap_mktokLf)
                (Nt_fo (Sum.inl nDtypeDecl) SemU_id)
                SemB_append)
              )
            (SemB_mklinfix (Sum.inl nDtypeDecls)))
          (Empty_fo [])
          SemB_append)
        (SemB_bindNT0 (Sum.inl nTypeDec)))
  | (Sum.inl nDtypeDecl) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nTypeName) SemU_id)
        (Seq_fo
          (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (Sum.inl nDconstructor) SemU_id)
            (Rpt_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq BarT) TokenMap_mktokLf)
                (Nt_fo (Sum.inl nDconstructor) SemU_id)
                SemB_append)
              )
            (SemB_mklinfix (Sum.inl nDtypeCons)))
          SemB_append)
        (SemB_bindNT0 (Sum.inl nDtypeDecl)))
  | (Sum.inl nDconstructor) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nUQConstructorName) SemU_id)
        (Seq_fo (Nt_fo (Sum.inl nTbaseList) SemU_id) (Empty_fo []) SemB_append)
        (SemB_bindNT0 (Sum.inl nDconstructor)))
  | (Sum.inl nUQConstructorName) =>
    some
      (Tok_fo
        (TokenCheck_alpha TokenAlpha_upper_initial)
        (TokenMap_bindNT (Sum.inl nUQConstructorName)))
  | (Sum.inl nConstructorName) =>
    some
      (Choice_fo
        (Seq_fo
          (Nt_fo (Sum.inl nUQConstructorName) SemU_id)
          (Empty_fo [])
          (SemB_bindNT0 (Sum.inl nConstructorName)))
        (Tok_fo
          (TokenCheck_longid TokenLongid_ctor_upper_initial)
          (TokenMap_bindNT (Sum.inl nConstructorName))))
  | (Sum.inl nPbase) =>
    some
      (Seq_fo
        (Choice_fo
          (Nt_fo (Sum.inl nV) SemU_id)
          (Choice_fo
            (Nt_fo (Sum.inl nConstructorName) SemU_id)
            (Choice_fo
              (Tok_fo TokenCheck_isInt TokenMap_mktokLf)
              (Choice_fo
                (Tok_fo TokenCheck_isString TokenMap_mktokLf)
                (Choice_fo
                  (Tok_fo TokenCheck_isChar TokenMap_mktokLf)
                  (Choice_fo
                    (Nt_fo (Sum.inl nPtuple) SemU_id)
                    (Choice_fo
                      (Tok_fo (TokenCheck_eq UnderbarT) TokenMap_mktokLf)
                      (Choice_fo
                        (Seq_fo
                          (Tok_fo (TokenCheck_eq LbrackT) TokenMap_mktokLf)
                          (Seq_fo
                            (Choice_fo
                              (Nt_fo (Sum.inl nPatternList) SemU_id)
                              (Empty_fo []))
                            (Seq_fo
                              (Tok_fo (TokenCheck_eq RbrackT) TokenMap_mktokLf)
                              (Empty_fo [])
                              SemB_append)
                            SemB_append)
                          SemB_append)
                        (Seq_fo
                          (Tok_fo (TokenCheck_eq OpT) TokenMap_mktokLf)
                          (Seq_fo
                            (Nt_fo (Sum.inl nOpID) SemU_id)
                            (Empty_fo [])
                            SemB_append)
                          SemB_append)))))))))
        (Empty_fo [])
        (SemB_bindNT0 (Sum.inl nPbase)))
  | (Sum.inl nPapp) =>
    some
      (Choice_fo
        (Seq_fo
          (Nt_fo (Sum.inl nConstructorName) SemU_id)
          (Rpt_fo (Nt_fo (Sum.inl nPbase) SemU_id) )
          SemB_papp_ctor_rpt)
        (Nt_fo (Sum.inl nPbase) (SemU_bindNT (Sum.inl nPapp))))
  | (Sum.inl nPcons) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nPapp) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq (SymbolT (mlit "::"))) TokenMap_mktokLf)
            (Nt_fo (Sum.inl nPcons) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (Sum.inl nPcons)))
  | (Sum.inl nPas) =>
    some
      (Seq_fo
        (Choice_fo
          (Seq_fo
            (Nt_fo (Sum.inl nV) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq AsT) TokenMap_mktokLf)
              (Empty_fo [])
              SemB_append)
            SemB_append)
          (Empty_fo []))
        (Seq_fo (Nt_fo (Sum.inl nPcons) SemU_id) (Empty_fo []) SemB_append)
        (SemB_bindNT0 (Sum.inl nPas)))
  | (Sum.inl nPattern) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nPas) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq ColonT) TokenMap_mktokLf)
            (Nt_fo (Sum.inl nType) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (Sum.inl nPattern)))
  | (Sum.inl nPatternList) =>
    some
      (Seq_fo
        (Nt_fo (Sum.inl nPattern) SemU_id)
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq CommaT) TokenMap_mktokLf)
            (Nt_fo (Sum.inl nPatternList) SemU_id)
            SemB_append)
          (Empty_fo []))
        (SemB_bindNT0 (Sum.inl nPatternList)))
  | (Sum.inl nPtuple) =>
    some
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
          (Seq_fo
            (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
            (Empty_fo [])
            SemB_append)
          (SemB_bindNT0 (Sum.inl nPtuple)))
        (Seq_fo
          (Tok_fo (TokenCheck_eq LparT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (Sum.inl nPatternList) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq RparT) TokenMap_mktokLf)
              (Empty_fo [])
              SemB_append)
            SemB_append)
          (SemB_bindNT0 (Sum.inl nPtuple))))
  | (Sum.inl nLetDec) =>
    some
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq ValT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (Sum.inl nPattern) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (Sum.inl nE) SemU_id)
                (Empty_fo [])
                SemB_append)
              SemB_append)
            SemB_append)
          (SemB_bindNT0 (Sum.inl nLetDec)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq FunT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (Sum.inl nAndFDecls) SemU_id)
              (Empty_fo [])
              SemB_append)
            (SemB_bindNT0 (Sum.inl nLetDec)))
          (Seq_fo
            (Tok_fo (TokenCheck_eq OpenT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (Sum.inl nModPath) SemU_id)
              (Empty_fo [])
              SemB_append)
            (SemB_bindNT0 (Sum.inl nLetDec)))))
  | (Sum.inl nLetDecs) =>
    some
      (Choice_fo
        (Seq_fo
          (Nt_fo (Sum.inl nLetDec) SemU_id)
          (Seq_fo (Nt_fo (Sum.inl nLetDecs) SemU_id) (Empty_fo []) SemB_append)
          (SemB_bindNT0 (Sum.inl nLetDecs)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
            (Seq_fo (Nt_fo (Sum.inl nLetDecs) SemU_id) (Empty_fo []) SemB_append)
            (SemB_bindNT0 (Sum.inl nLetDecs)))
          (Seq_fo (Empty_fo []) (Empty_fo []) (SemB_bindNT0 (Sum.inl nLetDecs)))))
  | (Sum.inl nDecl) =>
    some
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq ValT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (Sum.inl nPattern) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (Sum.inl nE) SemU_id)
                (Empty_fo [])
                SemB_append)
              SemB_append)
            SemB_append)
          (SemB_bindNT0 (Sum.inl nDecl)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq FunT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (Sum.inl nAndFDecls) SemU_id)
              (Empty_fo [])
              SemB_append)
            (SemB_bindNT0 (Sum.inl nDecl)))
          (Choice_fo
            (Seq_fo
              (Tok_fo (TokenCheck_eq ExceptionT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (Sum.inl nDconstructor) SemU_id)
                (Empty_fo [])
                SemB_append)
              (SemB_bindNT0 (Sum.inl nDecl)))
            (Choice_fo
              (Seq_fo
                (Tok_fo (TokenCheck_eq LocalT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (Sum.inl nDecls) SemU_id)
                  (Seq_fo
                    (Tok_fo (TokenCheck_eq InT) TokenMap_mktokLf)
                    (Seq_fo
                      (Nt_fo (Sum.inl nDecls) SemU_id)
                      (Seq_fo
                        (Tok_fo (TokenCheck_eq EndT) TokenMap_mktokLf)
                        (Empty_fo [])
                        SemB_append)
                      SemB_append)
                    SemB_append)
                  SemB_append)
                (SemB_bindNT0 (Sum.inl nDecl)))
              (Choice_fo
                (Seq_fo
                  (Nt_fo (Sum.inl nTypeDec) SemU_id)
                  (Empty_fo [])
                  (SemB_bindNT0 (Sum.inl nDecl)))
                (Choice_fo
                  (Seq_fo
                    (Nt_fo (Sum.inl nTypeAbbrevDec) SemU_id)
                    (Empty_fo [])
                    (SemB_bindNT0 (Sum.inl nDecl)))
                  (Choice_fo
                    (Seq_fo
                      (Tok_fo (TokenCheck_eq OpenT) TokenMap_mktokLf)
                      (Seq_fo
                        (Nt_fo (Sum.inl nModPath) SemU_id)
                        (Empty_fo [])
                        SemB_append)
                      (SemB_bindNT0 (Sum.inl nDecl)))
                    (Seq_fo
                      (Nt_fo (Sum.inl nStructure) SemU_id)
                      (Empty_fo [])
                      (SemB_bindNT0 (Sum.inl nDecl))))))))))
  | (Sum.inl nTypeAbbrevDec) =>
    some
      (Seq_fo
        (Tok_fo (TokenCheck_eq TypeT) TokenMap_mktokLf)
        (Seq_fo
          (Nt_fo (Sum.inl nTypeName) SemU_id)
          (Seq_fo
            (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (Sum.inl nType) SemU_id)
              (Empty_fo [])
              SemB_append)
            SemB_append)
          SemB_append)
        (SemB_bindNT0 (Sum.inl nTypeAbbrevDec)))
  | (Sum.inl nDecls) =>
    some
      (Choice_fo
        (Seq_fo
          (Nt_fo (Sum.inl nDecl) SemU_id)
          (Seq_fo (Nt_fo (Sum.inl nDecls) SemU_id) (Empty_fo []) SemB_append)
          (SemB_bindNT0 (Sum.inl nDecls)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
            (Seq_fo (Nt_fo (Sum.inl nDecls) SemU_id) (Empty_fo []) SemB_append)
            (SemB_bindNT0 (Sum.inl nDecls)))
          (Seq_fo (Empty_fo []) (Empty_fo []) (SemB_bindNT0 (Sum.inl nDecls)))))
  | (Sum.inl nOptTypEqn) =>
    some
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
          (Seq_fo (Nt_fo (Sum.inl nType) SemU_id) (Empty_fo []) SemB_append)
          (SemB_bindNT0 (Sum.inl nOptTypEqn)))
        (Seq_fo (Empty_fo []) (Empty_fo []) (SemB_bindNT0 (Sum.inl nOptTypEqn))))
  | (Sum.inl nSpecLine) =>
    some
      (Choice_fo
        (Seq_fo
          (Tok_fo (TokenCheck_eq ValT) TokenMap_mktokLf)
          (Seq_fo
            (Nt_fo (Sum.inl nV) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq ColonT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (Sum.inl nType) SemU_id)
                (Empty_fo [])
                SemB_append)
              SemB_append)
            SemB_append)
          (SemB_bindNT0 (Sum.inl nSpecLine)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq TypeT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (Sum.inl nTypeName) SemU_id)
              (Seq_fo (Nt_fo (Sum.inl nOptTypEqn) SemU_id) (Empty_fo []) SemB_append)
              SemB_append)
            (SemB_bindNT0 (Sum.inl nSpecLine)))
          (Choice_fo
            (Seq_fo
              (Tok_fo (TokenCheck_eq ExceptionT) TokenMap_mktokLf)
              (Seq_fo
                (Nt_fo (Sum.inl nDconstructor) SemU_id)
                (Empty_fo [])
                SemB_append)
              (SemB_bindNT0 (Sum.inl nSpecLine)))
            (Seq_fo
              (Nt_fo (Sum.inl nTypeDec) SemU_id)
              (Empty_fo [])
              (SemB_bindNT0 (Sum.inl nSpecLine))))))
  | (Sum.inl nSpecLineList) =>
    some
      (Choice_fo
        (Seq_fo
          (Nt_fo (Sum.inl nSpecLine) SemU_id)
          (Seq_fo (Nt_fo (Sum.inl nSpecLineList) SemU_id) (Empty_fo []) SemB_append)
          (SemB_bindNT0 (Sum.inl nSpecLineList)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
            (Seq_fo (Nt_fo (Sum.inl nSpecLineList) SemU_id) (Empty_fo []) SemB_append)
            (SemB_bindNT0 (Sum.inl nSpecLineList)))
          (Seq_fo (Empty_fo []) (Empty_fo []) (SemB_bindNT0 (Sum.inl nSpecLineList)))))
  | (Sum.inl nSignatureValue) =>
    some
      (Seq_fo
        (Tok_fo (TokenCheck_eq SigT) TokenMap_mktokLf)
        (Seq_fo
          (Nt_fo (Sum.inl nSpecLineList) SemU_id)
          (Seq_fo
            (Tok_fo (TokenCheck_eq EndT) TokenMap_mktokLf)
            (Empty_fo [])
            SemB_append)
          SemB_append)
        (SemB_bindNT0 (Sum.inl nSignatureValue)))
  | (Sum.inl nOptionalSignatureAscription) =>
    some
      (Seq_fo
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq SealT) TokenMap_mktokLf)
            (Seq_fo
              (Nt_fo (Sum.inl nSignatureValue) SemU_id)
              (Empty_fo [])
              SemB_append)
            SemB_append)
          (Empty_fo []))
        (Empty_fo [])
        (SemB_bindNT0 (Sum.inl nOptionalSignatureAscription)))
  | (Sum.inl nStructName) =>
    some
      (Tok_fo
        (TokenCheck_alpha TokenAlpha_nonempty)
        (TokenMap_bindNT (Sum.inl nStructName)))
  | (Sum.inl nModPath) =>
    some
      (Seq_fo
        (Choice_fo
          (Nt_fo (Sum.inl nStructName) SemU_id)
          (Tok_fo TokenCheck_isLongModidT TokenMap_mktokLf))
        (Empty_fo [])
        (SemB_bindNT0 (Sum.inl nModPath)))
  | (Sum.inl nStructure) =>
    some
      (Seq_fo
        (Tok_fo (TokenCheck_eq StructureT) TokenMap_mktokLf)
        (Seq_fo
          (Nt_fo (Sum.inl nStructName) SemU_id)
          (Seq_fo
            (Nt_fo (Sum.inl nOptionalSignatureAscription) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq EqualsT) TokenMap_mktokLf)
              (Seq_fo
                (Tok_fo (TokenCheck_eq StructT) TokenMap_mktokLf)
                (Seq_fo
                  (Nt_fo (Sum.inl nDecls) SemU_id)
                  (Seq_fo
                    (Tok_fo (TokenCheck_eq EndT) TokenMap_mktokLf)
                    (Empty_fo [])
                    SemB_append)
                  SemB_append)
                SemB_append)
              SemB_append)
            SemB_append)
          SemB_append)
        (SemB_bindNT0 (Sum.inl nStructure)))
  | (Sum.inl nTopLevelDecs) =>
    some
      (Choice_fo
        (Seq_fo
          (Seq_fo
            (Nt_fo (Sum.inl nE) SemU_id)
            (Seq_fo
              (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
              (Seq_fo (Nt_fo (Sum.inl nTopLevelDecs) SemU_id) (Empty_fo []) SemB_append)
              SemB_append)
            SemB_append)
          (Empty_fo [])
          (SemB_bindNT0 (Sum.inl nTopLevelDecs)))
        (Choice_fo
          (Seq_fo
            (Nt_fo (Sum.inl nDecl) SemU_id)
            (Seq_fo (Nt_fo (Sum.inl nNonETopLevelDecs) SemU_id) (Empty_fo []) SemB_append)
            (SemB_bindNT0 (Sum.inl nTopLevelDecs)))
          (Choice_fo
            (Seq_fo
              (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
              (Seq_fo (Nt_fo (Sum.inl nTopLevelDecs) SemU_id) (Empty_fo []) SemB_append)
              (SemB_bindNT0 (Sum.inl nTopLevelDecs)))
            (Seq_fo (Empty_fo []) (Empty_fo []) (SemB_bindNT0 (Sum.inl nTopLevelDecs))))))
  | (Sum.inl nNonETopLevelDecs) =>
    some
      (Choice_fo
        (Seq_fo
          (Nt_fo (Sum.inl nDecl) SemU_id)
          (Seq_fo (Nt_fo (Sum.inl nNonETopLevelDecs) SemU_id) (Empty_fo []) SemB_append)
          (SemB_bindNT0 (Sum.inl nNonETopLevelDecs)))
        (Choice_fo
          (Seq_fo
            (Tok_fo (TokenCheck_eq SemicolonT) TokenMap_mktokLf)
            (Seq_fo (Nt_fo (Sum.inl nTopLevelDecs) SemU_id) (Empty_fo []) SemB_append)
            (SemB_bindNT0 (Sum.inl nNonETopLevelDecs)))
          (Seq_fo (Empty_fo []) (Empty_fo []) (SemB_bindNT0 (Sum.inl nNonETopLevelDecs)))))
  | _ =>
    none
/- HOL4: Definition corestep_fo_body_def:
  corestep_fo_body (anyE:string) (tokF:string) (tokE:string) (notF:string)
                   s =
  case s of
    EV_fo (Empty_fo v) i r eo errs k fk =>
      AP_fo k i (SOME v::r) eo errs
  | EV_fo (Any_fo m) i r eo errs k fk =>
      (case i of
         [] =>
           let err = (EOF_fo,anyE) in
             AP_fo fk i r (merge_err_option eo (SOME err)) (err::errs)
       | h::t =>
           AP_fo k t (SOME (eval_tok_map m h) :: r) eo errs)
  | EV_fo (Tok_fo p m) i r eo errs k fk =>
      (case i of
         [] =>
           let err = (EOF_fo,tokE) in
             AP_fo fk i r (merge_err_option eo (SOME err)) (err::errs)
       | h::t =>
           if eval_token_check p h then
             AP_fo k t (SOME (eval_tok_map m h)::r) eo errs
           else
             let err = (sloc_pexec i,tokF) in
               AP_fo fk i r (merge_err_option eo (SOME err)) (err::errs))
  | EV_fo (Nt_fo n u) i r eo errs k fk =>
      (case nt_rule_fo n of
         SOME sub =>
           EV_fo sub i r eo errs (App1_plain_fo u k) fk
       | NONE => Looped_fo)
  | EV_fo (Seq_fo e1 e2 b) i r eo errs k fk =>
      EV_fo e1 i r eo errs
         (RestoreEO_fo eo
          (Ksym_fo e2
           (App2_fo b k)
           (CmpEO_fo eo (ReturnTo_fo i r fk))))
         fk
  | EV_fo (Choice_fo e1 e2) i r eo errs k fk =>
      EV_fo e1 i r eo errs
         (App1_cl_fo k)
         (ReturnTo_fo i r
          (Ksym_fo e2
           (DropErr_fo (App1_cr_fo k))
           (CmpErrs_fo fk)))
  | EV_fo (Rpt_fo e) i r eo errs k fk =>
      EV_fo e i (NONE::r) eo errs
         (RestoreEO_fo eo (Listsym_fo e k))
       (Poplist_fo k)
  | EV_fo (Not_fo e v) i r eo errs k fk =>
      EV_fo e i r eo errs
         (RestoreEO_fo eo
            (ReturnTo_fo i r (AddErr_fo (sloc_pexec i) notF fk)))
         (RestoreEO_fo eo (ReturnTo_fo i (SOME v::r) (DropErr_fo k)))
  | EV_fo (Error_fo err) i r eo errs k fk =>
      let err = (sloc_pexec i,err) in
        AP_fo fk i r (merge_err_option eo (SOME err)) (err :: errs)
  | AP_fo Done_fo i [] _ _ => Looped_fo
  | AP_fo Done_fo i (NONE :: t) _ _ => Looped_fo
  | AP_fo Done_fo i (SOME rv :: _) eo _ =>
      Result_fo (Success i rv eo)
    | AP_fo Failed_fo i r eo [] =>
      (case eo of
       NONE => Looped_fo
       | SOME (l,e) => Result_fo (Failure l e))
  | AP_fo Failed_fo i r _ ((l,e)::_) => Result_fo (Failure l e)
    | AP_fo (DropErr_fo k) i r eo [] => AP_fo k i r eo []
  | AP_fo (DropErr_fo k) i r eo (_ :: t) => AP_fo k i r eo t
  | AP_fo (AddErr_fo l e k) i r eo errs =>
      AP_fo k i r (merge_err_option eo (SOME (l,e))) ((l,e)::errs)
  | AP_fo (CmpErrs_fo k) i r eo [] => AP_fo k i r eo []
  | AP_fo (CmpErrs_fo k) i r eo [e] => AP_fo k i r eo [e]
  | AP_fo (CmpErrs_fo k) i r eo ((l2,er2)::(l1,er1)::rest) =>
      AP_fo k i r eo ((l2,er2) :: rest)
    | AP_fo (CmpEO_fo eo1 k) i r eo2 [] =>
      AP_fo k i r (merge_err_option eo1 eo2) []
  | AP_fo (CmpEO_fo eo1 k) i r eo2 ((l,err)::rest) =>
      AP_fo k i r (merge_err_option eo1 (SOME (l,err))) ((l,err)::rest)
  | AP_fo (Ksym_fo e k fk) i r eo errs =>
      EV_fo e i r eo errs k fk
  | AP_fo (App1_plain_fo u k) i (SOME v :: r) eo errs =>
      AP_fo k i (SOME (eval_unary u v) :: r) eo errs
  | AP_fo (App1_cl_fo k) i (SOME v :: r) eo errs =>
      AP_fo k i (SOME (eval_combine (INL v)) :: r) eo errs
  | AP_fo (App1_cr_fo k) i (SOME v :: r) eo errs =>
      AP_fo k i (SOME (eval_combine(INR v)) :: r) eo errs
  | AP_fo (App1_plain_fo _ _) _ _ _ _ => Looped_fo
  | AP_fo (App1_cl_fo _) _ _ _ _ => Looped_fo
  | AP_fo (App1_cr_fo _) _ _ _ _ => Looped_fo
  | AP_fo (App2_fo b k) i (SOME v1 :: SOME v2 :: r) eo errs =>
      AP_fo k i (SOME (eval_binary b v2 v1) :: r) eo errs
  | AP_fo (App2_fo _ _) _ _ _ _ => Looped_fo
  | AP_fo (ReturnTo_fo i r k) i' r' eo errs => AP_fo k i r eo errs
  | AP_fo (RestoreEO_fo eo k) i r eo' errs => AP_fo k i r eo errs
  | AP_fo (Listsym_fo e k) i r eo errs =>
      EV_fo e i r eo errs
         (RestoreEO_fo eo (Listsym_fo e k))
         (Poplist_fo k)
    | AP_fo (Poplist_fo k) i r eo [] =>
      AP_fo k i (poplistval r) eo []
  | AP_fo (Poplist_fo k) i r eo (e :: errs) =>
      AP_fo k i (poplistval r) eo errs
  | Result_fo r => Result_fo r
  | Looped_fo => Looped_fo
End -/
def corestep_fo_body (anyE tokF tokE notF : string) : evalcase_fo → evalcase_fo
  | EV_fo (Empty_fo v) i r eo errs k fk => AP_fo k i (some v::r) eo errs
  | EV_fo (Any_fo m) i r eo errs k fk => (match i with | [] => let err := (EOF_fo,anyE); AP_fo fk i r (merge_err_option eo (some err)) (err::errs) | h::t => AP_fo k t (some (eval_tok_map m h) :: r) eo errs)
  | EV_fo (Tok_fo p m) i r eo errs k fk => (match i with | [] => let err := (EOF_fo,tokE); AP_fo fk i r (merge_err_option eo (some err)) (err::errs) | h::t => if eval_token_check p h then AP_fo k t (some (eval_tok_map m h)::r) eo errs else let err := (sloc_pexec i,tokF); AP_fo fk i r (merge_err_option eo (some err)) (err::errs))
  | EV_fo (Nt_fo n u) i r eo errs k fk => (match nt_rule_fo n with | some sub => EV_fo sub i r eo errs (App1_plain_fo u k) fk | none => Looped_fo)
  | EV_fo (Seq_fo e1 e2 b) i r eo errs k fk => EV_fo e1 i r eo errs (RestoreEO_fo eo (Ksym_fo e2 (App2_fo b k) (CmpEO_fo eo (ReturnTo_fo i r fk)))) fk
  | EV_fo (Choice_fo e1 e2) i r eo errs k fk => EV_fo e1 i r eo errs (App1_cl_fo k) (ReturnTo_fo i r (Ksym_fo e2 (DropErr_fo (App1_cr_fo k)) (CmpErrs_fo fk)))
  | EV_fo (Rpt_fo e) i r eo errs k fk => EV_fo e i (none::r) eo errs (RestoreEO_fo eo (Listsym_fo e k)) (Poplist_fo k)
  | EV_fo (Not_fo e v) i r eo errs k fk => EV_fo e i r eo errs (RestoreEO_fo eo (ReturnTo_fo i r (AddErr_fo (sloc_pexec i) notF fk))) (RestoreEO_fo eo (ReturnTo_fo i (some v::r) (DropErr_fo k)))
  | EV_fo (Error_fo err) i r eo errs k fk => let err := (sloc_pexec i,err); AP_fo fk i r (merge_err_option eo (some err)) (err :: errs)
  | AP_fo Done_fo i [] _ _ => Looped_fo
  | AP_fo Done_fo i (none :: t) _ _ => Looped_fo
  | AP_fo Done_fo i (some rv :: _) eo _ => Result_fo (Success i rv eo)
  | AP_fo Failed_fo i r eo [] => (match eo with | none => Looped_fo | some (l,e) => Result_fo (Failure l e))
  | AP_fo Failed_fo i r _ ((l,e)::_) => Result_fo (Failure l e)
  | AP_fo (DropErr_fo k) i r eo [] => AP_fo k i r eo []
  | AP_fo (DropErr_fo k) i r eo (_ :: t) => AP_fo k i r eo t
  | AP_fo (AddErr_fo l e k) i r eo errs => AP_fo k i r (merge_err_option eo (some (l,e))) ((l,e)::errs)
  | AP_fo (CmpErrs_fo k) i r eo [] => AP_fo k i r eo []
  | AP_fo (CmpErrs_fo k) i r eo [e] => AP_fo k i r eo [e]
  | AP_fo (CmpErrs_fo k) i r eo ((l2,er2)::(l1,er1)::rest) => AP_fo k i r eo ((l2,er2) :: rest)
  | AP_fo (CmpEO_fo eo1 k) i r eo2 [] => AP_fo k i r (merge_err_option eo1 eo2) []
  | AP_fo (CmpEO_fo eo1 k) i r eo2 ((l,err)::rest) => AP_fo k i r (merge_err_option eo1 (some (l,err))) ((l,err)::rest)
  | AP_fo (Ksym_fo e k fk) i r eo errs => EV_fo e i r eo errs k fk
  | AP_fo (App1_plain_fo u k) i (some v :: r) eo errs => AP_fo k i (some (eval_unary u v) :: r) eo errs
  | AP_fo (App1_cl_fo k) i (some v :: r) eo errs => AP_fo k i (some (v) :: r) eo errs
  | AP_fo (App1_cr_fo k) i (some v :: r) eo errs => AP_fo k i (some (v) :: r) eo errs
  | AP_fo (App1_plain_fo _ _) _ _ _ _ => Looped_fo
  | AP_fo (App1_cl_fo _) _ _ _ _ => Looped_fo
  | AP_fo (App1_cr_fo _) _ _ _ _ => Looped_fo
  | AP_fo (App2_fo b k) i (some v1 :: some v2 :: r) eo errs => AP_fo k i (some (eval_binary b v2 v1) :: r) eo errs
  | AP_fo (App2_fo _ _) _ _ _ _ => Looped_fo
  | AP_fo (ReturnTo_fo i r k) i' r' eo errs => AP_fo k i r eo errs
  | AP_fo (RestoreEO_fo eo k) i r eo' errs => AP_fo k i r eo errs
  | AP_fo (Listsym_fo e k) i r eo errs => EV_fo e i r eo errs (RestoreEO_fo eo (Listsym_fo e k)) (Poplist_fo k)
  | AP_fo (Poplist_fo k) i r eo [] => AP_fo k i (poplistval r) eo []
  | AP_fo (Poplist_fo k) i r eo (e :: errs) => AP_fo k i (poplistval r) eo errs
  | Result_fo r => Result_fo r
  | Looped_fo => Looped_fo
/- HOL4: Definition run_peg_fo_def:
  run_peg_fo 0 anyE tokF tokE notF st = Looped_fo ∧
  run_peg_fo (SUC n) anyE tokF tokE notF st =
    case st of
      Result_fo r => Result_fo r
    | Looped_fo => Looped_fo
    | st' =>
        run_peg_fo n anyE tokF tokE notF
          (corestep_fo_body anyE tokF tokE notF st')
End -/
def run_peg_fo : Nat → string → string → string → string → evalcase_fo → evalcase_fo
  | 0, _, _, _, _, _ => Looped_fo
  | n+1,a,b,c,d,s =>
    match s with
    | Result_fo r => Result_fo r
    | Looped_fo => Looped_fo
    | st => run_peg_fo n a b c d (corestep_fo_body a b c d st)
/- HOL4: Definition peg_exec_fuel_fo_def:
  peg_exec_fuel_fo fuel e i r eo errs k fk =
    run_peg_fo fuel "Didn't expect an EOF" "Failed to see expected token"  "Failed to see expected token; saw EOF instead" "Not combinator failed"
      (EV_fo e i r eo errs k fk)
End -/
def peg_exec_fuel_fo (fuel : Nat) (e : pegsym_fo) (i : Input) (r : Stack) (eo : ErrOpt)
    (errs : Errors) (k fk : kont_fo) :=
  run_peg_fo fuel (lit "Didn't expect an EOF") (lit "Failed to see expected token")
    (lit "Failed to see expected token; saw EOF instead") (lit "Not combinator failed")
    (EV_fo e i r eo errs k fk)
/- HOL4: Definition peg_exec_core_fuel_def:
  peg_exec_core_fuel fuel i =
  peg_exec_fuel_fo fuel (Nt_fo (INL nTopLevelDecs) SemU_id) i [] NONE [] Done_fo Failed_fo
End -/
def peg_exec_core_fuel (fuel : Nat) (i : Input) :=
  peg_exec_fuel_fo fuel (Nt_fo (mkNT nTopLevelDecs) SemU_id) i [] none [] Done_fo Failed_fo
/- HOL4: Definition map_ptree_loc_def:
  map_ptree_loc [] = [] /\
  map_ptree_loc (x::ts) = ptree_loc x::map_ptree_loc ts
End -/
def map_ptree_loc {α β γ : Type} : List (parsetree α β γ) → List γ
  | [] => []
  | x :: ts => ptree_loc x :: map_ptree_loc ts


/- HOL4: from_mlstring_mlstring_mlstring (implode v0) = cv$Pair (cv$Num 0) (from_list from_char v0) -/
def from_mlstring_mlstring_mlstring : mlstring → cv
  | (implode v0) => cv.Pair (cv.Num 0) (from_list from_char v0)
/- HOL4: to_mlstring_mlstring v = implode (to_list to_char (cv_snd v)) -/
def to_mlstring_mlstring (v : cv) : mlstring :=
  implode (to_list to_char (cv_snd v))

/- HOL4: from_location_location_locn UNKNOWNpt = cv$Num 0 ∧ from_location_location_locn EOFpt = cv$Num 1 ∧
  from_location_location_locn (POSN v0 v1) = cv$Pair (cv$Num v0) (cv$Num v1) -/
def from_location_location_locn : locn → cv
  | UNKNOWNpt => cv.Num 0
  | EOFpt => cv.Num 1
  | (POSN v0 v1) => cv.Pair (cv.Num v0) (cv.Num v1)
/- HOL4: to_location_locn v =
  if v = cv$Num 0 then UNKNOWNpt else if v = cv$Num 1 then EOFpt else POSN (cv$c2n (cv_fst v)) (cv$c2n (cv_snd v)) -/
def to_location_locn (v : cv) : locn :=
  if v = cv.Num 0 then UNKNOWNpt
  else if v = cv.Num 1 then EOFpt
  else POSN (c2n (cv_fst v)) (c2n (cv_snd v))

/- HOL4: from_location_location_locs (Locs v0 v1) = cv$Pair (from_location_location_locn v0) (from_location_location_locn v1) -/
def from_location_location_locs : locs → cv
  | (Locs v0 v1) => cv.Pair (from_location_location_locn v0) (from_location_location_locn v1)
/- HOL4: to_location_locs v = Locs (to_location_locn (cv_fst v)) (to_location_locn (cv_snd v)) -/
def to_location_locs (v : cv) : locs :=
  Locs (to_location_locn (cv_fst v)) (to_location_locn (cv_snd v))

/- HOL4: from_tokens_tokens_path (Mod v0 v1) = cv$Pair (from_mlstring_mlstring_mlstring v0) (from_tokens_tokens_path v1) ∧
  from_tokens_tokens_path End = cv$Num 1 -/
def from_tokens_tokens_path : path → cv
  | (tokens.Mod v0 v1) => cv.Pair (from_mlstring_mlstring_mlstring v0) (from_tokens_tokens_path v1)
  | End => cv.Num 1
/- HOL4: to_tokens_path v =
  if cv_has_shape [NONE] v then Mod (to_mlstring_mlstring (cv_fst v)) (to_tokens_path (cv_snd v)) else End -/
def to_tokens_path (v : cv) : path :=
  if h : cv_has_shape [none] v then Mod (to_mlstring_mlstring (cv_fst v)) (to_tokens_path (cv_snd v))
  else End
termination_by sizeOf v
decreasing_by all_goals cv_smaller

/- HOL4: from_tokens_tokens_token (WhitespaceT v0) = cv$Pair (cv$Num 0) (cv$Num v0) ∧
  from_tokens_tokens_token NewlineT = cv$Num 1 ∧ from_tokens_tokens_token LexErrorT = cv$Num 2 ∧
  from_tokens_tokens_token HashT = cv$Num 3 ∧ from_tokens_tokens_token LparT = cv$Num 4 ∧
  from_tokens_tokens_token RparT = cv$Num 5 ∧ from_tokens_tokens_token StarT = cv$Num 6 ∧
  from_tokens_tokens_token CommaT = cv$Num 7 ∧ from_tokens_tokens_token ArrowT = cv$Num 8 ∧
  from_tokens_tokens_token DotsT = cv$Num 9 ∧ from_tokens_tokens_token ColonT = cv$Num 10 ∧
  from_tokens_tokens_token SealT = cv$Num 11 ∧ from_tokens_tokens_token SemicolonT = cv$Num 12 ∧
  from_tokens_tokens_token EqualsT = cv$Num 13 ∧ from_tokens_tokens_token DarrowT = cv$Num 14 ∧
  from_tokens_tokens_token LbrackT = cv$Num 15 ∧ from_tokens_tokens_token RbrackT = cv$Num 16 ∧
  from_tokens_tokens_token UnderbarT = cv$Num 17 ∧ from_tokens_tokens_token LbraceT = cv$Num 18 ∧
  from_tokens_tokens_token BarT = cv$Num 19 ∧ from_tokens_tokens_token RbraceT = cv$Num 20 ∧
  from_tokens_tokens_token AndT = cv$Num 21 ∧ from_tokens_tokens_token AndalsoT = cv$Num 22 ∧
  from_tokens_tokens_token AsT = cv$Num 23 ∧ from_tokens_tokens_token CaseT = cv$Num 24 ∧
  from_tokens_tokens_token DatatypeT = cv$Num 25 ∧ from_tokens_tokens_token ElseT = cv$Num 26 ∧
  from_tokens_tokens_token EndT = cv$Num 27 ∧ from_tokens_tokens_token EqtypeT = cv$Num 28 ∧
  from_tokens_tokens_token ExceptionT = cv$Num 29 ∧ from_tokens_tokens_token FnT = cv$Num 30 ∧
  from_tokens_tokens_token FunT = cv$Num 31 ∧ from_tokens_tokens_token HandleT = cv$Num 32 ∧
  from_tokens_tokens_token IfT = cv$Num 33 ∧ from_tokens_tokens_token InT = cv$Num 34 ∧
  from_tokens_tokens_token IncludeT = cv$Num 35 ∧ from_tokens_tokens_token LetT = cv$Num 36 ∧
  from_tokens_tokens_token LocalT = cv$Num 37 ∧ from_tokens_tokens_token OfT = cv$Num 38 ∧
  from_tokens_tokens_token OpT = cv$Num 39 ∧ from_tokens_tokens_token OpenT = cv$Num 40 ∧
  from_tokens_tokens_token OrelseT = cv$Num 41 ∧ from_tokens_tokens_token RaiseT = cv$Num 42 ∧
  from_tokens_tokens_token RecT = cv$Num 43 ∧ from_tokens_tokens_token SharingT = cv$Num 44 ∧
  from_tokens_tokens_token SigT = cv$Num 45 ∧ from_tokens_tokens_token SignatureT = cv$Num 46 ∧
  from_tokens_tokens_token StructT = cv$Num 47 ∧ from_tokens_tokens_token StructureT = cv$Num 48 ∧
  from_tokens_tokens_token ThenT = cv$Num 49 ∧ from_tokens_tokens_token TypeT = cv$Num 50 ∧
  from_tokens_tokens_token ValT = cv$Num 51 ∧ from_tokens_tokens_token WhereT = cv$Num 52 ∧
  from_tokens_tokens_token WhileT = cv$Num 53 ∧ from_tokens_tokens_token WithT = cv$Num 54 ∧
  from_tokens_tokens_token WithtypeT = cv$Num 55 ∧
  from_tokens_tokens_token (IntT v0) = cv$Pair (cv$Num 56) (from_int v0) ∧
  from_tokens_tokens_token (HexintT v0) = cv$Pair (cv$Num 57) (from_mlstring_mlstring_mlstring v0) ∧
  from_tokens_tokens_token (WordT v0) = cv$Pair (cv$Num 58) (cv$Num v0) ∧
  from_tokens_tokens_token (RealT v0) = cv$Pair (cv$Num 59) (from_mlstring_mlstring_mlstring v0) ∧
  from_tokens_tokens_token (StringT v0) = cv$Pair (cv$Num 60) (from_mlstring_mlstring_mlstring v0) ∧
  from_tokens_tokens_token (CharT v0) = cv$Pair (cv$Num 61) (from_char v0) ∧
  from_tokens_tokens_token (TyvarT v0) = cv$Pair (cv$Num 62) (from_mlstring_mlstring_mlstring v0) ∧
  from_tokens_tokens_token (AlphaT v0) = cv$Pair (cv$Num 63) (from_mlstring_mlstring_mlstring v0) ∧
  from_tokens_tokens_token (SymbolT v0) = cv$Pair (cv$Num 64) (from_mlstring_mlstring_mlstring v0) ∧
  from_tokens_tokens_token (LongidT v0 v1) =
  cv$Pair (cv$Num 65) (cv$Pair (from_tokens_tokens_path v0) (from_mlstring_mlstring_mlstring v1)) ∧
  from_tokens_tokens_token (FFIT v0) = cv$Pair (cv$Num 66) (from_mlstring_mlstring_mlstring v0) ∧
  from_tokens_tokens_token (REPLIDT v0) = cv$Pair (cv$Num 67) (from_mlstring_mlstring_mlstring v0) -/
def from_tokens_tokens_token : token → cv
  | (WhitespaceT v0) => cv.Pair (cv.Num 0) (cv.Num v0)
  | NewlineT => cv.Num 1
  | LexErrorT => cv.Num 2
  | HashT => cv.Num 3
  | LparT => cv.Num 4
  | RparT => cv.Num 5
  | StarT => cv.Num 6
  | CommaT => cv.Num 7
  | ArrowT => cv.Num 8
  | DotsT => cv.Num 9
  | ColonT => cv.Num 10
  | SealT => cv.Num 11
  | SemicolonT => cv.Num 12
  | EqualsT => cv.Num 13
  | DarrowT => cv.Num 14
  | LbrackT => cv.Num 15
  | RbrackT => cv.Num 16
  | UnderbarT => cv.Num 17
  | LbraceT => cv.Num 18
  | BarT => cv.Num 19
  | RbraceT => cv.Num 20
  | AndT => cv.Num 21
  | AndalsoT => cv.Num 22
  | AsT => cv.Num 23
  | CaseT => cv.Num 24
  | DatatypeT => cv.Num 25
  | ElseT => cv.Num 26
  | EndT => cv.Num 27
  | EqtypeT => cv.Num 28
  | ExceptionT => cv.Num 29
  | FnT => cv.Num 30
  | FunT => cv.Num 31
  | HandleT => cv.Num 32
  | IfT => cv.Num 33
  | InT => cv.Num 34
  | IncludeT => cv.Num 35
  | LetT => cv.Num 36
  | LocalT => cv.Num 37
  | OfT => cv.Num 38
  | OpT => cv.Num 39
  | OpenT => cv.Num 40
  | OrelseT => cv.Num 41
  | RaiseT => cv.Num 42
  | RecT => cv.Num 43
  | SharingT => cv.Num 44
  | SigT => cv.Num 45
  | SignatureT => cv.Num 46
  | StructT => cv.Num 47
  | StructureT => cv.Num 48
  | ThenT => cv.Num 49
  | TypeT => cv.Num 50
  | ValT => cv.Num 51
  | WhereT => cv.Num 52
  | WhileT => cv.Num 53
  | WithT => cv.Num 54
  | WithtypeT => cv.Num 55
  | (IntT v0) => cv.Pair (cv.Num 56) (from_int v0)
  | (HexintT v0) => cv.Pair (cv.Num 57) (from_mlstring_mlstring_mlstring v0)
  | (WordT v0) => cv.Pair (cv.Num 58) (cv.Num v0)
  | (RealT v0) => cv.Pair (cv.Num 59) (from_mlstring_mlstring_mlstring v0)
  | (StringT v0) => cv.Pair (cv.Num 60) (from_mlstring_mlstring_mlstring v0)
  | (CharT v0) => cv.Pair (cv.Num 61) (from_char v0)
  | (TyvarT v0) => cv.Pair (cv.Num 62) (from_mlstring_mlstring_mlstring v0)
  | (AlphaT v0) => cv.Pair (cv.Num 63) (from_mlstring_mlstring_mlstring v0)
  | (SymbolT v0) => cv.Pair (cv.Num 64) (from_mlstring_mlstring_mlstring v0)
  | (LongidT v0 v1) => cv.Pair (cv.Num 65) (cv.Pair (from_tokens_tokens_path v0) (from_mlstring_mlstring_mlstring v1))
  | (FFIT v0) => cv.Pair (cv.Num 66) (from_mlstring_mlstring_mlstring v0)
  | (REPLIDT v0) => cv.Pair (cv.Num 67) (from_mlstring_mlstring_mlstring v0)
/- HOL4: to_tokens_token v =
  if cv_has_shape [SOME 0] v then WhitespaceT (cv$c2n (cv_snd v))
  else if v = cv$Num 1 then NewlineT
  else if v = cv$Num 2 then LexErrorT
  else if v = cv$Num 3 then HashT
  else if v = cv$Num 4 then LparT
  else if v = cv$Num 5 then RparT
  else if v = cv$Num 6 then StarT
  else if v = cv$Num 7 then CommaT
  else if v = cv$Num 8 then ArrowT
  else if v = cv$Num 9 then DotsT
  else if v = cv$Num 10 then ColonT
  else if v = cv$Num 11 then SealT
  else if v = cv$Num 12 then SemicolonT
  else if v = cv$Num 13 then EqualsT
  else if v = cv$Num 14 then DarrowT
  else if v = cv$Num 15 then LbrackT
  else if v = cv$Num 16 then RbrackT
  else if v = cv$Num 17 then UnderbarT
  else if v = cv$Num 18 then LbraceT
  else if v = cv$Num 19 then BarT
  else if v = cv$Num 20 then RbraceT
  else if v = cv$Num 21 then AndT
  else if v = cv$Num 22 then AndalsoT
  else if v = cv$Num 23 then AsT
  else if v = cv$Num 24 then CaseT
  else if v = cv$Num 25 then DatatypeT
  else if v = cv$Num 26 then ElseT
  else if v = cv$Num 27 then EndT
  else if v = cv$Num 28 then EqtypeT
  else if v = cv$Num 29 then ExceptionT
  else if v = cv$Num 30 then FnT
  else if v = cv$Num 31 then FunT
  else if v = cv$Num 32 then HandleT
  else if v = cv$Num 33 then IfT
  else if v = cv$Num 34 then InT
  else if v = cv$Num 35 then IncludeT
  else if v = cv$Num 36 then LetT
  else if v = cv$Num 37 then LocalT
  else if v = cv$Num 38 then OfT
  else if v = cv$Num 39 then OpT
  else if v = cv$Num 40 then OpenT
  else if v = cv$Num 41 then OrelseT
  else if v = cv$Num 42 then RaiseT
  else if v = cv$Num 43 then RecT
  else if v = cv$Num 44 then SharingT
  else if v = cv$Num 45 then SigT
  else if v = cv$Num 46 then SignatureT
  else if v = cv$Num 47 then StructT
  else if v = cv$Num 48 then StructureT
  else if v = cv$Num 49 then ThenT
  else if v = cv$Num 50 then TypeT
  else if v = cv$Num 51 then ValT
  else if v = cv$Num 52 then WhereT
  else if v = cv$Num 53 then WhileT
  else if v = cv$Num 54 then WithT
  else if v = cv$Num 55 then WithtypeT
  else if cv_has_shape [SOME 56] v then IntT (to_int (cv_snd v))
  else if cv_has_shape [SOME 57] v then HexintT (to_mlstring_mlstring (cv_snd v))
  else if cv_has_shape [SOME 58] v then WordT (cv$c2n (cv_snd v))
  else if cv_has_shape [SOME 59] v then RealT (to_mlstring_mlstring (cv_snd v))
  else if cv_has_shape [SOME 60] v then StringT (to_mlstring_mlstring (cv_snd v))
  else if cv_has_shape [SOME 61] v then CharT (to_char (cv_snd v))
  else if cv_has_shape [SOME 62] v then TyvarT (to_mlstring_mlstring (cv_snd v))
  else if cv_has_shape [SOME 63] v then AlphaT (to_mlstring_mlstring (cv_snd v))
  else if cv_has_shape [SOME 64] v then SymbolT (to_mlstring_mlstring (cv_snd v))
  else if cv_has_shape [SOME 65; NONE] v then
    LongidT (to_tokens_path (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 66] v then FFIT (to_mlstring_mlstring (cv_snd v))
  else REPLIDT (to_mlstring_mlstring (cv_snd v)) -/
def to_tokens_token (v : cv) : token :=
  if cv_has_shape [some 0] v then WhitespaceT (c2n (cv_snd v))
  else if v = cv.Num 1 then NewlineT
  else if v = cv.Num 2 then LexErrorT
  else if v = cv.Num 3 then HashT
  else if v = cv.Num 4 then LparT
  else if v = cv.Num 5 then RparT
  else if v = cv.Num 6 then StarT
  else if v = cv.Num 7 then CommaT
  else if v = cv.Num 8 then ArrowT
  else if v = cv.Num 9 then DotsT
  else if v = cv.Num 10 then ColonT
  else if v = cv.Num 11 then SealT
  else if v = cv.Num 12 then SemicolonT
  else if v = cv.Num 13 then EqualsT
  else if v = cv.Num 14 then DarrowT
  else if v = cv.Num 15 then LbrackT
  else if v = cv.Num 16 then RbrackT
  else if v = cv.Num 17 then UnderbarT
  else if v = cv.Num 18 then LbraceT
  else if v = cv.Num 19 then BarT
  else if v = cv.Num 20 then RbraceT
  else if v = cv.Num 21 then AndT
  else if v = cv.Num 22 then AndalsoT
  else if v = cv.Num 23 then AsT
  else if v = cv.Num 24 then CaseT
  else if v = cv.Num 25 then DatatypeT
  else if v = cv.Num 26 then ElseT
  else if v = cv.Num 27 then EndT
  else if v = cv.Num 28 then EqtypeT
  else if v = cv.Num 29 then ExceptionT
  else if v = cv.Num 30 then FnT
  else if v = cv.Num 31 then FunT
  else if v = cv.Num 32 then HandleT
  else if v = cv.Num 33 then IfT
  else if v = cv.Num 34 then InT
  else if v = cv.Num 35 then IncludeT
  else if v = cv.Num 36 then LetT
  else if v = cv.Num 37 then LocalT
  else if v = cv.Num 38 then OfT
  else if v = cv.Num 39 then OpT
  else if v = cv.Num 40 then OpenT
  else if v = cv.Num 41 then OrelseT
  else if v = cv.Num 42 then RaiseT
  else if v = cv.Num 43 then RecT
  else if v = cv.Num 44 then SharingT
  else if v = cv.Num 45 then SigT
  else if v = cv.Num 46 then SignatureT
  else if v = cv.Num 47 then StructT
  else if v = cv.Num 48 then StructureT
  else if v = cv.Num 49 then ThenT
  else if v = cv.Num 50 then TypeT
  else if v = cv.Num 51 then ValT
  else if v = cv.Num 52 then WhereT
  else if v = cv.Num 53 then WhileT
  else if v = cv.Num 54 then WithT
  else if v = cv.Num 55 then WithtypeT
  else if cv_has_shape [some 56] v then IntT (to_int (cv_snd v))
  else if cv_has_shape [some 57] v then HexintT (to_mlstring_mlstring (cv_snd v))
  else if cv_has_shape [some 58] v then WordT (c2n (cv_snd v))
  else if cv_has_shape [some 59] v then RealT (to_mlstring_mlstring (cv_snd v))
  else if cv_has_shape [some 60] v then StringT (to_mlstring_mlstring (cv_snd v))
  else if cv_has_shape [some 61] v then CharT (to_char (cv_snd v))
  else if cv_has_shape [some 62] v then TyvarT (to_mlstring_mlstring (cv_snd v))
  else if cv_has_shape [some 63] v then AlphaT (to_mlstring_mlstring (cv_snd v))
  else if cv_has_shape [some 64] v then SymbolT (to_mlstring_mlstring (cv_snd v))
  else if cv_has_shape [some 65, none] v then LongidT (to_tokens_path (cv_fst (cv_snd v))) (to_mlstring_mlstring (cv_snd (cv_snd v)))
  else if cv_has_shape [some 66] v then FFIT (to_mlstring_mlstring (cv_snd v))
  else REPLIDT (to_mlstring_mlstring (cv_snd v))

/- HOL4: from_gram_gram_MMLnonT nV = cv$Num 0 ∧ from_gram_gram_MMLnonT nUQTyOp = cv$Num 1 ∧
  from_gram_gram_MMLnonT nUQConstructorName = cv$Num 2 ∧ from_gram_gram_MMLnonT nTyvarN = cv$Num 3 ∧
  from_gram_gram_MMLnonT nTypeName = cv$Num 4 ∧ from_gram_gram_MMLnonT nTypeList2 = cv$Num 5 ∧
  from_gram_gram_MMLnonT nTypeList1 = cv$Num 6 ∧ from_gram_gram_MMLnonT nTypeDec = cv$Num 7 ∧
  from_gram_gram_MMLnonT nTypeAbbrevDec = cv$Num 8 ∧ from_gram_gram_MMLnonT nType = cv$Num 9 ∧
  from_gram_gram_MMLnonT nTyVarList = cv$Num 10 ∧ from_gram_gram_MMLnonT nTyOp = cv$Num 11 ∧
  from_gram_gram_MMLnonT nTopLevelDecs = cv$Num 12 ∧ from_gram_gram_MMLnonT nTbaseList = cv$Num 13 ∧
  from_gram_gram_MMLnonT nTbase = cv$Num 14 ∧ from_gram_gram_MMLnonT nStructure = cv$Num 15 ∧
  from_gram_gram_MMLnonT nStructName = cv$Num 16 ∧ from_gram_gram_MMLnonT nSpecLineList = cv$Num 17 ∧
  from_gram_gram_MMLnonT nSpecLine = cv$Num 18 ∧ from_gram_gram_MMLnonT nSignatureValue = cv$Num 19 ∧
  from_gram_gram_MMLnonT nRelOps = cv$Num 20 ∧ from_gram_gram_MMLnonT nPtuple = cv$Num 21 ∧
  from_gram_gram_MMLnonT nPcons = cv$Num 22 ∧ from_gram_gram_MMLnonT nPbaseList1 = cv$Num 23 ∧
  from_gram_gram_MMLnonT nPbase = cv$Num 24 ∧ from_gram_gram_MMLnonT nPatternList = cv$Num 25 ∧
  from_gram_gram_MMLnonT nPattern = cv$Num 26 ∧ from_gram_gram_MMLnonT nPas = cv$Num 27 ∧
  from_gram_gram_MMLnonT nPapp = cv$Num 28 ∧ from_gram_gram_MMLnonT nPType = cv$Num 29 ∧
  from_gram_gram_MMLnonT nPTbase = cv$Num 30 ∧ from_gram_gram_MMLnonT nPEsfx = cv$Num 31 ∧
  from_gram_gram_MMLnonT nPEs = cv$Num 32 ∧ from_gram_gram_MMLnonT nPE = cv$Num 33 ∧
  from_gram_gram_MMLnonT nPConApp = cv$Num 34 ∧ from_gram_gram_MMLnonT nOptionalSignatureAscription = cv$Num 35 ∧
  from_gram_gram_MMLnonT nOptTypEqn = cv$Num 36 ∧ from_gram_gram_MMLnonT nOpID = cv$Num 37 ∧
  from_gram_gram_MMLnonT nNonETopLevelDecs = cv$Num 38 ∧ from_gram_gram_MMLnonT nMultOps = cv$Num 39 ∧
  from_gram_gram_MMLnonT nModPath = cv$Num 40 ∧ from_gram_gram_MMLnonT nListOps = cv$Num 41 ∧
  from_gram_gram_MMLnonT nLetDecs = cv$Num 42 ∧ from_gram_gram_MMLnonT nLetDec = cv$Num 43 ∧
  from_gram_gram_MMLnonT nFQV = cv$Num 44 ∧ from_gram_gram_MMLnonT nFDecl = cv$Num 45 ∧
  from_gram_gram_MMLnonT nEtyped = cv$Num 46 ∧ from_gram_gram_MMLnonT nEtuple = cv$Num 47 ∧
  from_gram_gram_MMLnonT nEseq = cv$Num 48 ∧ from_gram_gram_MMLnonT nErel = cv$Num 49 ∧
  from_gram_gram_MMLnonT nEmult = cv$Num 50 ∧ from_gram_gram_MMLnonT nElogicOR = cv$Num 51 ∧
  from_gram_gram_MMLnonT nElogicAND = cv$Num 52 ∧ from_gram_gram_MMLnonT nEliteral = cv$Num 53 ∧
  from_gram_gram_MMLnonT nElistop = cv$Num 54 ∧ from_gram_gram_MMLnonT nElist2 = cv$Num 55 ∧
  from_gram_gram_MMLnonT nElist1 = cv$Num 56 ∧ from_gram_gram_MMLnonT nEhandle = cv$Num 57 ∧
  from_gram_gram_MMLnonT nEcomp = cv$Num 58 ∧ from_gram_gram_MMLnonT nEbefore = cv$Num 59 ∧
  from_gram_gram_MMLnonT nEbase = cv$Num 60 ∧ from_gram_gram_MMLnonT nEapp = cv$Num 61 ∧
  from_gram_gram_MMLnonT nEadd = cv$Num 62 ∧ from_gram_gram_MMLnonT nE = cv$Num 63 ∧
  from_gram_gram_MMLnonT nDtypeDecls = cv$Num 64 ∧ from_gram_gram_MMLnonT nDtypeDecl = cv$Num 65 ∧
  from_gram_gram_MMLnonT nDtypeCons = cv$Num 66 ∧ from_gram_gram_MMLnonT nDecls = cv$Num 67 ∧
  from_gram_gram_MMLnonT nDecl = cv$Num 68 ∧ from_gram_gram_MMLnonT nDconstructor = cv$Num 69 ∧
  from_gram_gram_MMLnonT nDType = cv$Num 70 ∧ from_gram_gram_MMLnonT nConstructorName = cv$Num 71 ∧
  from_gram_gram_MMLnonT nCompOps = cv$Num 72 ∧ from_gram_gram_MMLnonT nAndFDecls = cv$Num 73 ∧
  from_gram_gram_MMLnonT nAddOps = cv$Num 74 -/
def from_gram_gram_MMLnonT : MMLnonT → cv
  | nV => cv.Num 0
  | nUQTyOp => cv.Num 1
  | nUQConstructorName => cv.Num 2
  | nTyvarN => cv.Num 3
  | nTypeName => cv.Num 4
  | nTypeList2 => cv.Num 5
  | nTypeList1 => cv.Num 6
  | nTypeDec => cv.Num 7
  | nTypeAbbrevDec => cv.Num 8
  | nType => cv.Num 9
  | nTyVarList => cv.Num 10
  | nTyOp => cv.Num 11
  | nTopLevelDecs => cv.Num 12
  | nTbaseList => cv.Num 13
  | nTbase => cv.Num 14
  | nStructure => cv.Num 15
  | nStructName => cv.Num 16
  | nSpecLineList => cv.Num 17
  | nSpecLine => cv.Num 18
  | nSignatureValue => cv.Num 19
  | nRelOps => cv.Num 20
  | nPtuple => cv.Num 21
  | nPcons => cv.Num 22
  | nPbaseList1 => cv.Num 23
  | nPbase => cv.Num 24
  | nPatternList => cv.Num 25
  | nPattern => cv.Num 26
  | nPas => cv.Num 27
  | nPapp => cv.Num 28
  | nPType => cv.Num 29
  | nPTbase => cv.Num 30
  | nPEsfx => cv.Num 31
  | nPEs => cv.Num 32
  | nPE => cv.Num 33
  | nPConApp => cv.Num 34
  | nOptionalSignatureAscription => cv.Num 35
  | nOptTypEqn => cv.Num 36
  | nOpID => cv.Num 37
  | nNonETopLevelDecs => cv.Num 38
  | nMultOps => cv.Num 39
  | nModPath => cv.Num 40
  | nListOps => cv.Num 41
  | nLetDecs => cv.Num 42
  | nLetDec => cv.Num 43
  | nFQV => cv.Num 44
  | nFDecl => cv.Num 45
  | nEtyped => cv.Num 46
  | nEtuple => cv.Num 47
  | nEseq => cv.Num 48
  | nErel => cv.Num 49
  | nEmult => cv.Num 50
  | nElogicOR => cv.Num 51
  | nElogicAND => cv.Num 52
  | nEliteral => cv.Num 53
  | nElistop => cv.Num 54
  | nElist2 => cv.Num 55
  | nElist1 => cv.Num 56
  | nEhandle => cv.Num 57
  | nEcomp => cv.Num 58
  | nEbefore => cv.Num 59
  | nEbase => cv.Num 60
  | nEapp => cv.Num 61
  | nEadd => cv.Num 62
  | nE => cv.Num 63
  | nDtypeDecls => cv.Num 64
  | nDtypeDecl => cv.Num 65
  | nDtypeCons => cv.Num 66
  | nDecls => cv.Num 67
  | nDecl => cv.Num 68
  | nDconstructor => cv.Num 69
  | nDType => cv.Num 70
  | nConstructorName => cv.Num 71
  | nCompOps => cv.Num 72
  | nAndFDecls => cv.Num 73
  | nAddOps => cv.Num 74
/- HOL4: to_gram_MMLnonT v =
  if v = cv$Num 0 then nV
  else if v = cv$Num 1 then nUQTyOp
  else if v = cv$Num 2 then nUQConstructorName
  else if v = cv$Num 3 then nTyvarN
  else if v = cv$Num 4 then nTypeName
  else if v = cv$Num 5 then nTypeList2
  else if v = cv$Num 6 then nTypeList1
  else if v = cv$Num 7 then nTypeDec
  else if v = cv$Num 8 then nTypeAbbrevDec
  else if v = cv$Num 9 then nType
  else if v = cv$Num 10 then nTyVarList
  else if v = cv$Num 11 then nTyOp
  else if v = cv$Num 12 then nTopLevelDecs
  else if v = cv$Num 13 then nTbaseList
  else if v = cv$Num 14 then nTbase
  else if v = cv$Num 15 then nStructure
  else if v = cv$Num 16 then nStructName
  else if v = cv$Num 17 then nSpecLineList
  else if v = cv$Num 18 then nSpecLine
  else if v = cv$Num 19 then nSignatureValue
  else if v = cv$Num 20 then nRelOps
  else if v = cv$Num 21 then nPtuple
  else if v = cv$Num 22 then nPcons
  else if v = cv$Num 23 then nPbaseList1
  else if v = cv$Num 24 then nPbase
  else if v = cv$Num 25 then nPatternList
  else if v = cv$Num 26 then nPattern
  else if v = cv$Num 27 then nPas
  else if v = cv$Num 28 then nPapp
  else if v = cv$Num 29 then nPType
  else if v = cv$Num 30 then nPTbase
  else if v = cv$Num 31 then nPEsfx
  else if v = cv$Num 32 then nPEs
  else if v = cv$Num 33 then nPE
  else if v = cv$Num 34 then nPConApp
  else if v = cv$Num 35 then nOptionalSignatureAscription
  else if v = cv$Num 36 then nOptTypEqn
  else if v = cv$Num 37 then nOpID
  else if v = cv$Num 38 then nNonETopLevelDecs
  else if v = cv$Num 39 then nMultOps
  else if v = cv$Num 40 then nModPath
  else if v = cv$Num 41 then nListOps
  else if v = cv$Num 42 then nLetDecs
  else if v = cv$Num 43 then nLetDec
  else if v = cv$Num 44 then nFQV
  else if v = cv$Num 45 then nFDecl
  else if v = cv$Num 46 then nEtyped
  else if v = cv$Num 47 then nEtuple
  else if v = cv$Num 48 then nEseq
  else if v = cv$Num 49 then nErel
  else if v = cv$Num 50 then nEmult
  else if v = cv$Num 51 then nElogicOR
  else if v = cv$Num 52 then nElogicAND
  else if v = cv$Num 53 then nEliteral
  else if v = cv$Num 54 then nElistop
  else if v = cv$Num 55 then nElist2
  else if v = cv$Num 56 then nElist1
  else if v = cv$Num 57 then nEhandle
  else if v = cv$Num 58 then nEcomp
  else if v = cv$Num 59 then nEbefore
  else if v = cv$Num 60 then nEbase
  else if v = cv$Num 61 then nEapp
  else if v = cv$Num 62 then nEadd
  else if v = cv$Num 63 then nE
  else if v = cv$Num 64 then nDtypeDecls
  else if v = cv$Num 65 then nDtypeDecl
  else if v = cv$Num 66 then nDtypeCons
  else if v = cv$Num 67 then nDecls
  else if v = cv$Num 68 then nDecl
  else if v = cv$Num 69 then nDconstructor
  else if v = cv$Num 70 then nDType
  else if v = cv$Num 71 then nConstructorName
  else if v = cv$Num 72 then nCompOps
  else if v = cv$Num 73 then nAndFDecls
  else nAddOps -/
def to_gram_MMLnonT (v : cv) : MMLnonT :=
  if v = cv.Num 0 then nV
  else if v = cv.Num 1 then nUQTyOp
  else if v = cv.Num 2 then nUQConstructorName
  else if v = cv.Num 3 then nTyvarN
  else if v = cv.Num 4 then nTypeName
  else if v = cv.Num 5 then nTypeList2
  else if v = cv.Num 6 then nTypeList1
  else if v = cv.Num 7 then nTypeDec
  else if v = cv.Num 8 then nTypeAbbrevDec
  else if v = cv.Num 9 then nType
  else if v = cv.Num 10 then nTyVarList
  else if v = cv.Num 11 then nTyOp
  else if v = cv.Num 12 then nTopLevelDecs
  else if v = cv.Num 13 then nTbaseList
  else if v = cv.Num 14 then nTbase
  else if v = cv.Num 15 then nStructure
  else if v = cv.Num 16 then nStructName
  else if v = cv.Num 17 then nSpecLineList
  else if v = cv.Num 18 then nSpecLine
  else if v = cv.Num 19 then nSignatureValue
  else if v = cv.Num 20 then nRelOps
  else if v = cv.Num 21 then nPtuple
  else if v = cv.Num 22 then nPcons
  else if v = cv.Num 23 then nPbaseList1
  else if v = cv.Num 24 then nPbase
  else if v = cv.Num 25 then nPatternList
  else if v = cv.Num 26 then nPattern
  else if v = cv.Num 27 then nPas
  else if v = cv.Num 28 then nPapp
  else if v = cv.Num 29 then nPType
  else if v = cv.Num 30 then nPTbase
  else if v = cv.Num 31 then nPEsfx
  else if v = cv.Num 32 then nPEs
  else if v = cv.Num 33 then nPE
  else if v = cv.Num 34 then nPConApp
  else if v = cv.Num 35 then nOptionalSignatureAscription
  else if v = cv.Num 36 then nOptTypEqn
  else if v = cv.Num 37 then nOpID
  else if v = cv.Num 38 then nNonETopLevelDecs
  else if v = cv.Num 39 then nMultOps
  else if v = cv.Num 40 then nModPath
  else if v = cv.Num 41 then nListOps
  else if v = cv.Num 42 then nLetDecs
  else if v = cv.Num 43 then nLetDec
  else if v = cv.Num 44 then nFQV
  else if v = cv.Num 45 then nFDecl
  else if v = cv.Num 46 then nEtyped
  else if v = cv.Num 47 then nEtuple
  else if v = cv.Num 48 then nEseq
  else if v = cv.Num 49 then nErel
  else if v = cv.Num 50 then nEmult
  else if v = cv.Num 51 then nElogicOR
  else if v = cv.Num 52 then nElogicAND
  else if v = cv.Num 53 then nEliteral
  else if v = cv.Num 54 then nElistop
  else if v = cv.Num 55 then nElist2
  else if v = cv.Num 56 then nElist1
  else if v = cv.Num 57 then nEhandle
  else if v = cv.Num 58 then nEcomp
  else if v = cv.Num 59 then nEbefore
  else if v = cv.Num 60 then nEbase
  else if v = cv.Num 61 then nEapp
  else if v = cv.Num 62 then nEadd
  else if v = cv.Num 63 then nE
  else if v = cv.Num 64 then nDtypeDecls
  else if v = cv.Num 65 then nDtypeDecl
  else if v = cv.Num 66 then nDtypeCons
  else if v = cv.Num 67 then nDecls
  else if v = cv.Num 68 then nDecl
  else if v = cv.Num 69 then nDconstructor
  else if v = cv.Num 70 then nDType
  else if v = cv.Num 71 then nConstructorName
  else if v = cv.Num 72 then nCompOps
  else if v = cv.Num 73 then nAndFDecls
  else nAddOps

/- HOL4: from_grammar_grammar_symbol f0 f1 (TOK v0) = cv$Pair (cv$Num 0) (f0 v0) ∧
  from_grammar_grammar_symbol f0 f1 (NT v0) = cv$Pair (cv$Num 1) (from_sum f1 cv$Num v0) -/
def from_grammar_grammar_symbol {α β : Type} (f0 : α → cv) (f1 : β → cv) : grammar.symbol α β → cv
  | (TOK v0) => cv.Pair (cv.Num 0) (f0 v0)
  | (grammar.NT v0) => cv.Pair (cv.Num 1) (from_sum f1 cv.Num v0)
/- HOL4: to_grammar_symbol t0 t1 v = if cv_has_shape [SOME 0] v then TOK (t0 (cv_snd v)) else NT (to_sum t1 cv$c2n (cv_snd v)) -/
def to_grammar_symbol {α β : Type} [Nonempty α] [Nonempty β] (t0 : cv → α) (t1 : cv → β) (v : cv) : grammar.symbol α β :=
  if cv_has_shape [some 0] v then TOK (t0 (cv_snd v))
  else grammar.NT (to_sum t1 c2n (cv_snd v))

/- HOL4: from_grammar_grammar_parsetree f0 f1 f2 (Lf v0) =
  cv$Pair (cv$Num 0) (from_pair (from_grammar_grammar_symbol f0 f1) f2 v0) ∧
  from_grammar_grammar_parsetree f0 f1 f2 (Nd v0 v1) =
  cv$Pair (cv$Num 1)
    (cv$Pair (from_pair (from_sum f1 cv$Num) f2 v0) (from_list (from_grammar_grammar_parsetree f0 f1 f2) v1)) -/
mutual
def from_grammar_grammar_parsetree {α β γ : Type} (f0 : α → cv) (f1 : β → cv) (f2 : γ → cv) : parsetree α β γ → cv
  | (Lf v0) => cv.Pair (cv.Num 0) (from_pair (from_grammar_grammar_symbol f0 f1) f2 v0)
  | (Nd v0 v1) => cv.Pair (cv.Num 1) (cv.Pair (from_pair (from_sum f1 cv.Num) f2 v0) (from_grammar_grammar_parsetree___1 f0 f1 f2 v1))
def from_grammar_grammar_parsetree___1 {α β γ : Type} (f0 : α → cv) (f1 : β → cv) (f2 : γ → cv) : List (parsetree α β γ) → cv
  | [] => .Num 0
  | x::xs => .Pair (from_grammar_grammar_parsetree f0 f1 f2 x) (from_grammar_grammar_parsetree___1 f0 f1 f2 xs)
end
/- HOL4: ∀x x0 x1 x2. from_grammar_grammar_parsetree___1 x x0 x1 x2 = from_grammar_grammar_parsetree_UNION (INR (x,x0,x1,x2)) -/
def from_grammar_grammar_parsetree_UNION {α β γ : Type} : ((α → cv) × (β → cv) × (γ → cv) × parsetree α β γ) ⊕
    ((α → cv) × (β → cv) × (γ → cv) × List (parsetree α β γ)) → cv
  | .inl (a,b,c,x) => from_grammar_grammar_parsetree a b c x
  | .inr (a,b,c,x) => from_grammar_grammar_parsetree___1 a b c x
/- HOL4: to_grammar_parsetree t0 t1 t2 v =
  if cv_has_shape [SOME 1; NONE] v then
    Nd (to_pair (to_sum t1 cv$c2n) t2 (cv_fst (cv_snd v))) (to_list (to_grammar_parsetree t0 t1 t2) (cv_snd (cv_snd v)))
  else Lf (to_pair (to_grammar_symbol t0 t1) t2 (cv_snd v)) -/
local instance {α β : Type} [Nonempty α] : Nonempty (grammar.symbol α β) := ⟨TOK ARB⟩
mutual
def to_grammar_parsetree {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (t0 : cv → α) (t1 : cv → β) (t2 : cv → γ) (v : cv) : parsetree α β γ :=
  if h : cv_has_shape [some 1, none] v then Nd (to_pair (to_sum t1 c2n) t2 (cv_fst (cv_snd v))) (to_grammar_parsetree___1 t0 t1 t2 (cv_snd (cv_snd v)))
  else Lf (to_pair (to_grammar_symbol t0 t1) t2 (cv_snd v))
termination_by sizeOf v
decreasing_by all_goals cv_smaller
def to_grammar_parsetree___1 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (t0 : cv → α) (t1 : cv → β) (t2 : cv → γ) (v : cv) : List (parsetree α β γ) :=
  match h : v with
  | .Num _ => []
  | .Pair x xs => to_grammar_parsetree t0 t1 t2 x :: to_grammar_parsetree___1 t0 t1 t2 xs
termination_by sizeOf v
decreasing_by all_goals subst v; simp <;> omega
end
/- HOL4: ∀x x0 x1 x2. to_grammar_parsetree___1 x x0 x1 x2 = OUTR (to_grammar_parsetree_UNION (INR (x,x0,x1,x2))) -/
def to_grammar_parsetree_UNION {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] :
    ((cv → α) × (cv → β) × (cv → γ) × cv) ⊕ ((cv → α) × (cv → β) × (cv → γ) × cv) →
    parsetree α β γ ⊕ List (parsetree α β γ)
  | .inl (a,b,c,x) => .inl (to_grammar_parsetree a b c x)
  | .inr (a,b,c,x) => .inr (to_grammar_parsetree___1 a b c x)

/- HOL4: from_peg_peg_pegresult f0 f1 f2 (Success v0 v1 v2) =
  cv$Pair (cv$Num 0) (cv$Pair (f0 v0) (cv$Pair (f1 v1) (from_option (from_pair from_location_location_locs f2) v2))) ∧
  from_peg_peg_pegresult f0 f1 f2 (Failure v0 v1) =
  cv$Pair (cv$Num 1) (cv$Pair (from_location_location_locs v0) (f2 v1)) -/
def from_peg_peg_pegresult {α β γ : Type} (f0 : α → cv) (f1 : β → cv) (f2 : γ → cv) : pegresult α β γ → cv
  | (Success v0 v1 v2) => cv.Pair (cv.Num 0) (cv.Pair (f0 v0) (cv.Pair (f1 v1) (from_option (from_pair from_location_location_locs f2) v2)))
  | (Failure v0 v1) => cv.Pair (cv.Num 1) (cv.Pair (from_location_location_locs v0) (f2 v1))
/- HOL4: to_peg_pegresult t0 t1 t2 v =
  if cv_has_shape [SOME 0; NONE; NONE] v then
    Success (t0 (cv_fst (cv_snd v))) (t1 (cv_fst (cv_snd (cv_snd v))))
      (to_option (to_pair to_location_locs t2) (cv_snd (cv_snd (cv_snd v))))
  else Failure (to_location_locs (cv_fst (cv_snd v))) (t2 (cv_snd (cv_snd v))) -/
def to_peg_pegresult {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (t0 : cv → α) (t1 : cv → β) (t2 : cv → γ) (v : cv) : pegresult α β γ :=
  if cv_has_shape [some 0, none, none] v then Success (t0 (cv_fst (cv_snd v))) (t1 (cv_fst (cv_snd (cv_snd v)))) (to_option (to_pair to_location_locs t2) (cv_snd (cv_snd (cv_snd v))))
  else Failure (to_location_locs (cv_fst (cv_snd v))) (t2 (cv_snd (cv_snd v)))

/- HOL4: from_pegexec_cml_fo_sem_u SemU_id = cv$Num 0 ∧
  from_pegexec_cml_fo_sem_u (SemU_bindNT v0) = cv$Pair (cv$Num 1) (from_sum from_gram_gram_MMLnonT cv$Num v0) -/
def from_pegexec_cml_fo_sem_u : sem_u → cv
  | SemU_id => cv.Num 0
  | (SemU_bindNT v0) => cv.Pair (cv.Num 1) (from_sum from_gram_gram_MMLnonT cv.Num v0)
/- HOL4: to_sem_u v = if v = cv$Num 0 then SemU_id else SemU_bindNT (to_sum to_gram_MMLnonT cv$c2n (cv_snd v)) -/
def to_sem_u (v : cv) : sem_u :=
  if v = cv.Num 0 then SemU_id
  else SemU_bindNT (to_sum to_gram_MMLnonT c2n (cv_snd v))

/- HOL4: from_pegexec_cml_fo_sem_b SemB_first = cv$Num 0 ∧ from_pegexec_cml_fo_sem_b SemB_second = cv$Num 1 ∧
  from_pegexec_cml_fo_sem_b SemB_append = cv$Num 2 ∧
  from_pegexec_cml_fo_sem_b (SemB_mklinfix v0) = cv$Pair (cv$Num 3) (from_sum from_gram_gram_MMLnonT cv$Num v0) ∧
  from_pegexec_cml_fo_sem_b SemB_foldl_Eapp = cv$Num 4 ∧ from_pegexec_cml_fo_sem_b SemB_foldl_DType = cv$Num 5 ∧
  from_pegexec_cml_fo_sem_b SemB_papp_ctor_rpt = cv$Num 6 ∧
  from_pegexec_cml_fo_sem_b SemB_ebase_paren_apply = cv$Num 7 ∧
  from_pegexec_cml_fo_sem_b (SemB_bindNT0 v0) = cv$Pair (cv$Num 8) (from_sum from_gram_gram_MMLnonT cv$Num v0) -/
def from_pegexec_cml_fo_sem_b : sem_b → cv
  | SemB_first => cv.Num 0
  | SemB_second => cv.Num 1
  | SemB_append => cv.Num 2
  | (SemB_mklinfix v0) => cv.Pair (cv.Num 3) (from_sum from_gram_gram_MMLnonT cv.Num v0)
  | SemB_foldl_Eapp => cv.Num 4
  | SemB_foldl_DType => cv.Num 5
  | SemB_papp_ctor_rpt => cv.Num 6
  | SemB_ebase_paren_apply => cv.Num 7
  | (SemB_bindNT0 v0) => cv.Pair (cv.Num 8) (from_sum from_gram_gram_MMLnonT cv.Num v0)
/- HOL4: to_sem_b v =
  if v = cv$Num 0 then SemB_first
  else if v = cv$Num 1 then SemB_second
  else if v = cv$Num 2 then SemB_append
  else if cv_has_shape [SOME 3] v then SemB_mklinfix (to_sum to_gram_MMLnonT cv$c2n (cv_snd v))
  else if v = cv$Num 4 then SemB_foldl_Eapp
  else if v = cv$Num 5 then SemB_foldl_DType
  else if v = cv$Num 6 then SemB_papp_ctor_rpt
  else if v = cv$Num 7 then SemB_ebase_paren_apply
  else SemB_bindNT0 (to_sum to_gram_MMLnonT cv$c2n (cv_snd v)) -/
def to_sem_b (v : cv) : sem_b :=
  if v = cv.Num 0 then SemB_first
  else if v = cv.Num 1 then SemB_second
  else if v = cv.Num 2 then SemB_append
  else if cv_has_shape [some 3] v then SemB_mklinfix (to_sum to_gram_MMLnonT c2n (cv_snd v))
  else if v = cv.Num 4 then SemB_foldl_Eapp
  else if v = cv.Num 5 then SemB_foldl_DType
  else if v = cv.Num 6 then SemB_papp_ctor_rpt
  else if v = cv.Num 7 then SemB_ebase_paren_apply
  else SemB_bindNT0 (to_sum to_gram_MMLnonT c2n (cv_snd v))

/- HOL4: from_pegexec_cml_fo_token_alpha_check TokenAlpha_nonempty = cv$Num 0 ∧
  from_pegexec_cml_fo_token_alpha_check TokenAlpha_upper_initial = cv$Num 1 ∧
  from_pegexec_cml_fo_token_alpha_check TokenAlpha_lower_initial_not_reserved = cv$Num 2 -/
def from_pegexec_cml_fo_token_alpha_check : token_alpha_check → cv
  | TokenAlpha_nonempty => cv.Num 0
  | TokenAlpha_upper_initial => cv.Num 1
  | TokenAlpha_lower_initial_not_reserved => cv.Num 2
/- HOL4: to_token_alpha_check v =
  if v = cv$Num 0 then TokenAlpha_nonempty
  else if v = cv$Num 1 then TokenAlpha_upper_initial
  else TokenAlpha_lower_initial_not_reserved -/
def to_token_alpha_check (v : cv) : token_alpha_check :=
  if v = cv.Num 0 then TokenAlpha_nonempty
  else if v = cv.Num 1 then TokenAlpha_upper_initial
  else TokenAlpha_lower_initial_not_reserved

/- HOL4: from_pegexec_cml_fo_token_symbol_check TokenSymbol_nonempty = cv$Num 0 ∧
  from_pegexec_cml_fo_token_symbol_check TokenSymbol_valid_mult = cv$Num 1 ∧
  from_pegexec_cml_fo_token_symbol_check TokenSymbol_valid_add = cv$Num 2 ∧
  from_pegexec_cml_fo_token_symbol_check TokenSymbol_valid_rel = cv$Num 3 ∧
  from_pegexec_cml_fo_token_symbol_check TokenSymbol_valid_list = cv$Num 4 ∧
  from_pegexec_cml_fo_token_symbol_check TokenSymbol_valid_prefix = cv$Num 5 -/
def from_pegexec_cml_fo_token_symbol_check : token_symbol_check → cv
  | TokenSymbol_nonempty => cv.Num 0
  | TokenSymbol_valid_mult => cv.Num 1
  | TokenSymbol_valid_add => cv.Num 2
  | TokenSymbol_valid_rel => cv.Num 3
  | TokenSymbol_valid_list => cv.Num 4
  | TokenSymbol_valid_prefix => cv.Num 5
/- HOL4: to_token_symbol_check v =
  if v = cv$Num 0 then TokenSymbol_nonempty
  else if v = cv$Num 1 then TokenSymbol_valid_mult
  else if v = cv$Num 2 then TokenSymbol_valid_add
  else if v = cv$Num 3 then TokenSymbol_valid_rel
  else if v = cv$Num 4 then TokenSymbol_valid_list
  else TokenSymbol_valid_prefix -/
def to_token_symbol_check (v : cv) : token_symbol_check :=
  if v = cv.Num 0 then TokenSymbol_nonempty
  else if v = cv.Num 1 then TokenSymbol_valid_mult
  else if v = cv.Num 2 then TokenSymbol_valid_add
  else if v = cv.Num 3 then TokenSymbol_valid_rel
  else if v = cv.Num 4 then TokenSymbol_valid_list
  else TokenSymbol_valid_prefix

/- HOL4: from_pegexec_cml_fo_token_longid_check TokenLongid_tail_nonempty = cv$Num 0 ∧
  from_pegexec_cml_fo_token_longid_check TokenLongid_tail_nonempty_head_alpha_not_upper = cv$Num 1 ∧
  from_pegexec_cml_fo_token_longid_check TokenLongid_ctor_upper_initial = cv$Num 2 -/
def from_pegexec_cml_fo_token_longid_check : token_longid_check → cv
  | TokenLongid_tail_nonempty => cv.Num 0
  | TokenLongid_tail_nonempty_head_alpha_not_upper => cv.Num 1
  | TokenLongid_ctor_upper_initial => cv.Num 2
/- HOL4: to_token_longid_check v =
  if v = cv$Num 0 then TokenLongid_tail_nonempty
  else if v = cv$Num 1 then TokenLongid_tail_nonempty_head_alpha_not_upper
  else TokenLongid_ctor_upper_initial -/
def to_token_longid_check (v : cv) : token_longid_check :=
  if v = cv.Num 0 then TokenLongid_tail_nonempty
  else if v = cv.Num 1 then TokenLongid_tail_nonempty_head_alpha_not_upper
  else TokenLongid_ctor_upper_initial

/- HOL4: from_pegexec_cml_fo_token_check TokenCheck_always = cv$Num 0 ∧
  from_pegexec_cml_fo_token_check TokenCheck_never = cv$Num 1 ∧
  from_pegexec_cml_fo_token_check (TokenCheck_eq v0) = cv$Pair (cv$Num 2) (from_tokens_tokens_token v0) ∧
  from_pegexec_cml_fo_token_check TokenCheck_isInt = cv$Num 3 ∧
  from_pegexec_cml_fo_token_check TokenCheck_isString = cv$Num 4 ∧
  from_pegexec_cml_fo_token_check TokenCheck_isChar = cv$Num 5 ∧
  from_pegexec_cml_fo_token_check TokenCheck_isWord = cv$Num 6 ∧
  from_pegexec_cml_fo_token_check TokenCheck_isFFI = cv$Num 7 ∧
  from_pegexec_cml_fo_token_check (TokenCheck_alpha v0) = cv$Pair (cv$Num 8) (from_pegexec_cml_fo_token_alpha_check v0) ∧
  from_pegexec_cml_fo_token_check (TokenCheck_symbol v0) =
  cv$Pair (cv$Num 9) (from_pegexec_cml_fo_token_symbol_check v0) ∧
  from_pegexec_cml_fo_token_check (TokenCheck_longid v0) =
  cv$Pair (cv$Num 10) (from_pegexec_cml_fo_token_longid_check v0) ∧
  from_pegexec_cml_fo_token_check TokenCheck_isTyvarT = cv$Num 11 ∧
  from_pegexec_cml_fo_token_check TokenCheck_isAlphaSym = cv$Num 12 ∧
  from_pegexec_cml_fo_token_check TokenCheck_isLongidT = cv$Num 13 ∧
  from_pegexec_cml_fo_token_check TokenCheck_isLongModidT = cv$Num 14 ∧
  from_pegexec_cml_fo_token_check TokenCheck_opid_longid_nonempty = cv$Num 15 ∧
  from_pegexec_cml_fo_token_check TokenCheck_opid_symbol_nonempty = cv$Num 16 ∧
  from_pegexec_cml_fo_token_check TokenCheck_opid_alpha_nonempty = cv$Num 17 -/
def from_pegexec_cml_fo_token_check : token_check → cv
  | TokenCheck_always => cv.Num 0
  | TokenCheck_never => cv.Num 1
  | (TokenCheck_eq v0) => cv.Pair (cv.Num 2) (from_tokens_tokens_token v0)
  | TokenCheck_isInt => cv.Num 3
  | TokenCheck_isString => cv.Num 4
  | TokenCheck_isChar => cv.Num 5
  | TokenCheck_isWord => cv.Num 6
  | TokenCheck_isFFI => cv.Num 7
  | (TokenCheck_alpha v0) => cv.Pair (cv.Num 8) (from_pegexec_cml_fo_token_alpha_check v0)
  | (TokenCheck_symbol v0) => cv.Pair (cv.Num 9) (from_pegexec_cml_fo_token_symbol_check v0)
  | (TokenCheck_longid v0) => cv.Pair (cv.Num 10) (from_pegexec_cml_fo_token_longid_check v0)
  | TokenCheck_isTyvarT => cv.Num 11
  | TokenCheck_isAlphaSym => cv.Num 12
  | TokenCheck_isLongidT => cv.Num 13
  | TokenCheck_isLongModidT => cv.Num 14
  | TokenCheck_opid_longid_nonempty => cv.Num 15
  | TokenCheck_opid_symbol_nonempty => cv.Num 16
  | TokenCheck_opid_alpha_nonempty => cv.Num 17
/- HOL4: to_token_check v =
  if v = cv$Num 0 then TokenCheck_always
  else if v = cv$Num 1 then TokenCheck_never
  else if cv_has_shape [SOME 2] v then TokenCheck_eq (to_tokens_token (cv_snd v))
  else if v = cv$Num 3 then TokenCheck_isInt
  else if v = cv$Num 4 then TokenCheck_isString
  else if v = cv$Num 5 then TokenCheck_isChar
  else if v = cv$Num 6 then TokenCheck_isWord
  else if v = cv$Num 7 then TokenCheck_isFFI
  else if cv_has_shape [SOME 8] v then TokenCheck_alpha (to_token_alpha_check (cv_snd v))
  else if cv_has_shape [SOME 9] v then TokenCheck_symbol (to_token_symbol_check (cv_snd v))
  else if cv_has_shape [NONE] v then TokenCheck_longid (to_token_longid_check (cv_snd v))
  else if v = cv$Num 11 then TokenCheck_isTyvarT
  else if v = cv$Num 12 then TokenCheck_isAlphaSym
  else if v = cv$Num 13 then TokenCheck_isLongidT
  else if v = cv$Num 14 then TokenCheck_isLongModidT
  else if v = cv$Num 15 then TokenCheck_opid_longid_nonempty
  else if v = cv$Num 16 then TokenCheck_opid_symbol_nonempty
  else TokenCheck_opid_alpha_nonempty -/
def to_token_check (v : cv) : token_check :=
  if v = cv.Num 0 then TokenCheck_always
  else if v = cv.Num 1 then TokenCheck_never
  else if cv_has_shape [some 2] v then TokenCheck_eq (to_tokens_token (cv_snd v))
  else if v = cv.Num 3 then TokenCheck_isInt
  else if v = cv.Num 4 then TokenCheck_isString
  else if v = cv.Num 5 then TokenCheck_isChar
  else if v = cv.Num 6 then TokenCheck_isWord
  else if v = cv.Num 7 then TokenCheck_isFFI
  else if cv_has_shape [some 8] v then TokenCheck_alpha (to_token_alpha_check (cv_snd v))
  else if cv_has_shape [some 9] v then TokenCheck_symbol (to_token_symbol_check (cv_snd v))
  else if cv_has_shape [none] v then TokenCheck_longid (to_token_longid_check (cv_snd v))
  else if v = cv.Num 11 then TokenCheck_isTyvarT
  else if v = cv.Num 12 then TokenCheck_isAlphaSym
  else if v = cv.Num 13 then TokenCheck_isLongidT
  else if v = cv.Num 14 then TokenCheck_isLongModidT
  else if v = cv.Num 15 then TokenCheck_opid_longid_nonempty
  else if v = cv.Num 16 then TokenCheck_opid_symbol_nonempty
  else TokenCheck_opid_alpha_nonempty

/- HOL4: from_pegexec_cml_fo_tok_map TokenMap_mktokLf = cv$Num 0 ∧ from_pegexec_cml_fo_tok_map TokenMap_empty_list = cv$Num 1 ∧
  from_pegexec_cml_fo_tok_map (TokenMap_bindNT v0) = cv$Pair (cv$Num 2) (from_sum from_gram_gram_MMLnonT cv$Num v0) -/
def from_pegexec_cml_fo_tok_map : tok_map → cv
  | TokenMap_mktokLf => cv.Num 0
  | TokenMap_empty_list => cv.Num 1
  | (TokenMap_bindNT v0) => cv.Pair (cv.Num 2) (from_sum from_gram_gram_MMLnonT cv.Num v0)
/- HOL4: to_tok_map v =
  if v = cv$Num 0 then TokenMap_mktokLf
  else if v = cv$Num 1 then TokenMap_empty_list
  else TokenMap_bindNT (to_sum to_gram_MMLnonT cv$c2n (cv_snd v)) -/
def to_tok_map (v : cv) : tok_map :=
  if v = cv.Num 0 then TokenMap_mktokLf
  else if v = cv.Num 1 then TokenMap_empty_list
  else TokenMap_bindNT (to_sum to_gram_MMLnonT c2n (cv_snd v))

/- HOL4: from_pegexec_cml_fo_pegsym_fo (Empty_fo v0) =
  cv$Pair (cv$Num 0)
    (from_list
       (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs) v0) ∧
  from_pegexec_cml_fo_pegsym_fo (Any_fo v0) = cv$Pair (cv$Num 1) (from_pegexec_cml_fo_tok_map v0) ∧
  from_pegexec_cml_fo_pegsym_fo (Tok_fo v0 v1) =
  cv$Pair (cv$Num 2) (cv$Pair (from_pegexec_cml_fo_token_check v0) (from_pegexec_cml_fo_tok_map v1)) ∧
  from_pegexec_cml_fo_pegsym_fo (Nt_fo v0 v1) =
  cv$Pair (cv$Num 3) (cv$Pair (from_sum from_gram_gram_MMLnonT cv$Num v0) (from_pegexec_cml_fo_sem_u v1)) ∧
  from_pegexec_cml_fo_pegsym_fo (Seq_fo v0 v1 v2) =
  cv$Pair (cv$Num 4)
    (cv$Pair (from_pegexec_cml_fo_pegsym_fo v0)
       (cv$Pair (from_pegexec_cml_fo_pegsym_fo v1) (from_pegexec_cml_fo_sem_b v2))) ∧
  from_pegexec_cml_fo_pegsym_fo (Choice_fo v0 v1) =
  cv$Pair (cv$Num 5) (cv$Pair (from_pegexec_cml_fo_pegsym_fo v0) (from_pegexec_cml_fo_pegsym_fo v1)) ∧
  from_pegexec_cml_fo_pegsym_fo (Rpt_fo v0) = cv$Pair (cv$Num 6) (from_pegexec_cml_fo_pegsym_fo v0) ∧
  from_pegexec_cml_fo_pegsym_fo (Not_fo v0 v1) =
  cv$Pair (cv$Num 7)
    (cv$Pair (from_pegexec_cml_fo_pegsym_fo v0)
       (from_list
          (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs)
          v1)) ∧ from_pegexec_cml_fo_pegsym_fo (Error_fo v0) = cv$Pair (cv$Num 8) (from_list from_char v0) -/
def from_pegexec_cml_fo_pegsym_fo : pegsym_fo → cv
  | (Empty_fo v0) => cv.Pair (cv.Num 0) (from_list (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs) v0)
  | (Any_fo v0) => cv.Pair (cv.Num 1) (from_pegexec_cml_fo_tok_map v0)
  | (Tok_fo v0 v1) => cv.Pair (cv.Num 2) (cv.Pair (from_pegexec_cml_fo_token_check v0) (from_pegexec_cml_fo_tok_map v1))
  | (Nt_fo v0 v1) => cv.Pair (cv.Num 3) (cv.Pair (from_sum from_gram_gram_MMLnonT cv.Num v0) (from_pegexec_cml_fo_sem_u v1))
  | (Seq_fo v0 v1 v2) => cv.Pair (cv.Num 4) (cv.Pair (from_pegexec_cml_fo_pegsym_fo v0) (cv.Pair (from_pegexec_cml_fo_pegsym_fo v1) (from_pegexec_cml_fo_sem_b v2)))
  | (Choice_fo v0 v1) => cv.Pair (cv.Num 5) (cv.Pair (from_pegexec_cml_fo_pegsym_fo v0) (from_pegexec_cml_fo_pegsym_fo v1))
  | (Rpt_fo v0) => cv.Pair (cv.Num 6) (from_pegexec_cml_fo_pegsym_fo v0)
  | (Not_fo v0 v1) => cv.Pair (cv.Num 7) (cv.Pair (from_pegexec_cml_fo_pegsym_fo v0) (from_list (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs) v1))
  | (Error_fo v0) => cv.Pair (cv.Num 8) (from_list from_char v0)
/- HOL4: to_pegsym_fo v =
  if cv_has_shape [SOME 4; NONE; NONE] v then
    Seq_fo (to_pegsym_fo (cv_fst (cv_snd v))) (to_pegsym_fo (cv_fst (cv_snd (cv_snd v))))
      (to_sem_b (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 5; NONE] v then
    Choice_fo (to_pegsym_fo (cv_fst (cv_snd v))) (to_pegsym_fo (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 6] v then Rpt_fo (to_pegsym_fo (cv_snd v))
  else if cv_has_shape [SOME 7; NONE] v then
    Not_fo (to_pegsym_fo (cv_fst (cv_snd v)))
      (to_list (to_grammar_parsetree to_tokens_token to_gram_MMLnonT to_location_locs) (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 0] v then
    Empty_fo (to_list (to_grammar_parsetree to_tokens_token to_gram_MMLnonT to_location_locs) (cv_snd v))
  else if cv_has_shape [SOME 1] v then Any_fo (to_tok_map (cv_snd v))
  else if cv_has_shape [SOME 2; NONE] v then
    Tok_fo (to_token_check (cv_fst (cv_snd v))) (to_tok_map (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 3; NONE] v then
    Nt_fo (to_sum to_gram_MMLnonT cv$c2n (cv_fst (cv_snd v))) (to_sem_u (cv_snd (cv_snd v)))
  else Error_fo (to_list to_char (cv_snd v)) -/
def to_pegsym_fo (v : cv) : pegsym_fo :=
  if h : cv_has_shape [some 4, none, none] v then Seq_fo (to_pegsym_fo (cv_fst (cv_snd v))) (to_pegsym_fo (cv_fst (cv_snd (cv_snd v)))) (to_sem_b (cv_snd (cv_snd (cv_snd v))))
  else if h : cv_has_shape [some 5, none] v then Choice_fo (to_pegsym_fo (cv_fst (cv_snd v))) (to_pegsym_fo (cv_snd (cv_snd v)))
  else if h : cv_has_shape [some 6] v then Rpt_fo (to_pegsym_fo (cv_snd v))
  else if h : cv_has_shape [some 7, none] v then Not_fo (to_pegsym_fo (cv_fst (cv_snd v))) (to_list (to_grammar_parsetree to_tokens_token to_gram_MMLnonT to_location_locs) (cv_snd (cv_snd v)))
  else if h : cv_has_shape [some 0] v then Empty_fo (to_list (to_grammar_parsetree to_tokens_token to_gram_MMLnonT to_location_locs) (cv_snd v))
  else if h : cv_has_shape [some 1] v then Any_fo (to_tok_map (cv_snd v))
  else if h : cv_has_shape [some 2, none] v then Tok_fo (to_token_check (cv_fst (cv_snd v))) (to_tok_map (cv_snd (cv_snd v)))
  else if h : cv_has_shape [some 3, none] v then Nt_fo (to_sum to_gram_MMLnonT c2n (cv_fst (cv_snd v))) (to_sem_u (cv_snd (cv_snd v)))
  else Error_fo (to_list to_char (cv_snd v))
termination_by sizeOf v
decreasing_by all_goals cv_smaller

/- HOL4: from_pegexec_cml_fo_kont_fo (Ksym_fo v0 v1 v2) =
  cv$Pair (cv$Num 0)
    (cv$Pair (from_pegexec_cml_fo_pegsym_fo v0)
       (cv$Pair (from_pegexec_cml_fo_kont_fo v1) (from_pegexec_cml_fo_kont_fo v2))) ∧
  from_pegexec_cml_fo_kont_fo (App1_plain_fo v0 v1) =
  cv$Pair (cv$Num 1) (cv$Pair (from_pegexec_cml_fo_sem_u v0) (from_pegexec_cml_fo_kont_fo v1)) ∧
  from_pegexec_cml_fo_kont_fo (App1_cl_fo v0) = cv$Pair (cv$Num 2) (from_pegexec_cml_fo_kont_fo v0) ∧
  from_pegexec_cml_fo_kont_fo (App1_cr_fo v0) = cv$Pair (cv$Num 3) (from_pegexec_cml_fo_kont_fo v0) ∧
  from_pegexec_cml_fo_kont_fo (App2_fo v0 v1) =
  cv$Pair (cv$Num 4) (cv$Pair (from_pegexec_cml_fo_sem_b v0) (from_pegexec_cml_fo_kont_fo v1)) ∧
  from_pegexec_cml_fo_kont_fo (DropErr_fo v0) = cv$Pair (cv$Num 5) (from_pegexec_cml_fo_kont_fo v0) ∧
  from_pegexec_cml_fo_kont_fo (AddErr_fo v0 v1 v2) =
  cv$Pair (cv$Num 6)
    (cv$Pair (from_location_location_locs v0) (cv$Pair (from_list from_char v1) (from_pegexec_cml_fo_kont_fo v2))) ∧
  from_pegexec_cml_fo_kont_fo (CmpErrs_fo v0) = cv$Pair (cv$Num 7) (from_pegexec_cml_fo_kont_fo v0) ∧
  from_pegexec_cml_fo_kont_fo (CmpEO_fo v0 v1) =
  cv$Pair (cv$Num 8)
    (cv$Pair (from_option (from_pair from_location_location_locs (from_list from_char)) v0)
       (from_pegexec_cml_fo_kont_fo v1)) ∧
  from_pegexec_cml_fo_kont_fo (ReturnTo_fo v0 v1 v2) =
  cv$Pair (cv$Num 9)
    (cv$Pair (from_list (from_pair from_tokens_tokens_token from_location_location_locs) v0)
       (cv$Pair
          (from_list
             (from_option
                (from_list
                   (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT
                      from_location_location_locs))) v1) (from_pegexec_cml_fo_kont_fo v2))) ∧
  from_pegexec_cml_fo_kont_fo (RestoreEO_fo v0 v1) =
  cv$Pair (cv$Num 10)
    (cv$Pair (from_option (from_pair from_location_location_locs (from_list from_char)) v0)
       (from_pegexec_cml_fo_kont_fo v1)) ∧
  from_pegexec_cml_fo_kont_fo (Poplist_fo v0) = cv$Pair (cv$Num 11) (from_pegexec_cml_fo_kont_fo v0) ∧
  from_pegexec_cml_fo_kont_fo (Listsym_fo v0 v1) =
  cv$Pair (cv$Num 12) (cv$Pair (from_pegexec_cml_fo_pegsym_fo v0) (from_pegexec_cml_fo_kont_fo v1)) ∧
  from_pegexec_cml_fo_kont_fo Done_fo = cv$Num 13 ∧ from_pegexec_cml_fo_kont_fo Failed_fo = cv$Num 14 -/
def from_pegexec_cml_fo_kont_fo : kont_fo → cv
  | (Ksym_fo v0 v1 v2) => cv.Pair (cv.Num 0) (cv.Pair (from_pegexec_cml_fo_pegsym_fo v0) (cv.Pair (from_pegexec_cml_fo_kont_fo v1) (from_pegexec_cml_fo_kont_fo v2)))
  | (App1_plain_fo v0 v1) => cv.Pair (cv.Num 1) (cv.Pair (from_pegexec_cml_fo_sem_u v0) (from_pegexec_cml_fo_kont_fo v1))
  | (App1_cl_fo v0) => cv.Pair (cv.Num 2) (from_pegexec_cml_fo_kont_fo v0)
  | (App1_cr_fo v0) => cv.Pair (cv.Num 3) (from_pegexec_cml_fo_kont_fo v0)
  | (App2_fo v0 v1) => cv.Pair (cv.Num 4) (cv.Pair (from_pegexec_cml_fo_sem_b v0) (from_pegexec_cml_fo_kont_fo v1))
  | (DropErr_fo v0) => cv.Pair (cv.Num 5) (from_pegexec_cml_fo_kont_fo v0)
  | (AddErr_fo v0 v1 v2) => cv.Pair (cv.Num 6) (cv.Pair (from_location_location_locs v0) (cv.Pair (from_list from_char v1) (from_pegexec_cml_fo_kont_fo v2)))
  | (CmpErrs_fo v0) => cv.Pair (cv.Num 7) (from_pegexec_cml_fo_kont_fo v0)
  | (CmpEO_fo v0 v1) => cv.Pair (cv.Num 8) (cv.Pair (from_option (from_pair from_location_location_locs (from_list from_char)) v0) (from_pegexec_cml_fo_kont_fo v1))
  | (ReturnTo_fo v0 v1 v2) => cv.Pair (cv.Num 9) (cv.Pair (from_list (from_pair from_tokens_tokens_token from_location_location_locs) v0) (cv.Pair (from_list (from_option (from_list (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs))) v1) (from_pegexec_cml_fo_kont_fo v2)))
  | (RestoreEO_fo v0 v1) => cv.Pair (cv.Num 10) (cv.Pair (from_option (from_pair from_location_location_locs (from_list from_char)) v0) (from_pegexec_cml_fo_kont_fo v1))
  | (Poplist_fo v0) => cv.Pair (cv.Num 11) (from_pegexec_cml_fo_kont_fo v0)
  | (Listsym_fo v0 v1) => cv.Pair (cv.Num 12) (cv.Pair (from_pegexec_cml_fo_pegsym_fo v0) (from_pegexec_cml_fo_kont_fo v1))
  | Done_fo => cv.Num 13
  | Failed_fo => cv.Num 14
/- HOL4: to_kont_fo v =
  if cv_has_shape [SOME 0; NONE; NONE] v then
    Ksym_fo (to_pegsym_fo (cv_fst (cv_snd v))) (to_kont_fo (cv_fst (cv_snd (cv_snd v))))
      (to_kont_fo (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 1; NONE] v then
    App1_plain_fo (to_sem_u (cv_fst (cv_snd v))) (to_kont_fo (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 2] v then App1_cl_fo (to_kont_fo (cv_snd v))
  else if cv_has_shape [SOME 3] v then App1_cr_fo (to_kont_fo (cv_snd v))
  else if cv_has_shape [SOME 4; NONE] v then App2_fo (to_sem_b (cv_fst (cv_snd v))) (to_kont_fo (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 5] v then DropErr_fo (to_kont_fo (cv_snd v))
  else if cv_has_shape [SOME 6; NONE; NONE] v then
    AddErr_fo (to_location_locs (cv_fst (cv_snd v))) (to_list to_char (cv_fst (cv_snd (cv_snd v))))
      (to_kont_fo (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 7] v then CmpErrs_fo (to_kont_fo (cv_snd v))
  else if cv_has_shape [SOME 8; NONE] v then
    CmpEO_fo (to_option (to_pair to_location_locs (to_list to_char)) (cv_fst (cv_snd v)))
      (to_kont_fo (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 9; NONE; NONE] v then
    ReturnTo_fo (to_list (to_pair to_tokens_token to_location_locs) (cv_fst (cv_snd v)))
      (to_list (to_option (to_list (to_grammar_parsetree to_tokens_token to_gram_MMLnonT to_location_locs)))
         (cv_fst (cv_snd (cv_snd v)))) (to_kont_fo (cv_snd (cv_snd (cv_snd v))))
  else if cv_has_shape [SOME 10; NONE] v then
    RestoreEO_fo (to_option (to_pair to_location_locs (to_list to_char)) (cv_fst (cv_snd v)))
      (to_kont_fo (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 11] v then Poplist_fo (to_kont_fo (cv_snd v))
  else if cv_has_shape [NONE; NONE] v then
    Listsym_fo (to_pegsym_fo (cv_fst (cv_snd v))) (to_kont_fo (cv_snd (cv_snd v)))
  else if v = cv$Num 13 then Done_fo
  else Failed_fo -/
def to_kont_fo (v : cv) : kont_fo :=
  if h : cv_has_shape [some 0, none, none] v then Ksym_fo (to_pegsym_fo (cv_fst (cv_snd v))) (to_kont_fo (cv_fst (cv_snd (cv_snd v)))) (to_kont_fo (cv_snd (cv_snd (cv_snd v))))
  else if h : cv_has_shape [some 1, none] v then App1_plain_fo (to_sem_u (cv_fst (cv_snd v))) (to_kont_fo (cv_snd (cv_snd v)))
  else if h : cv_has_shape [some 2] v then App1_cl_fo (to_kont_fo (cv_snd v))
  else if h : cv_has_shape [some 3] v then App1_cr_fo (to_kont_fo (cv_snd v))
  else if h : cv_has_shape [some 4, none] v then App2_fo (to_sem_b (cv_fst (cv_snd v))) (to_kont_fo (cv_snd (cv_snd v)))
  else if h : cv_has_shape [some 5] v then DropErr_fo (to_kont_fo (cv_snd v))
  else if h : cv_has_shape [some 6, none, none] v then AddErr_fo (to_location_locs (cv_fst (cv_snd v))) (to_list to_char (cv_fst (cv_snd (cv_snd v)))) (to_kont_fo (cv_snd (cv_snd (cv_snd v))))
  else if h : cv_has_shape [some 7] v then CmpErrs_fo (to_kont_fo (cv_snd v))
  else if h : cv_has_shape [some 8, none] v then CmpEO_fo (to_option (to_pair to_location_locs (to_list to_char)) (cv_fst (cv_snd v))) (to_kont_fo (cv_snd (cv_snd v)))
  else if h : cv_has_shape [some 9, none, none] v then ReturnTo_fo (to_list (to_pair to_tokens_token to_location_locs) (cv_fst (cv_snd v))) (to_list (to_option (to_list (to_grammar_parsetree to_tokens_token to_gram_MMLnonT to_location_locs))) (cv_fst (cv_snd (cv_snd v)))) (to_kont_fo (cv_snd (cv_snd (cv_snd v))))
  else if h : cv_has_shape [some 10, none] v then RestoreEO_fo (to_option (to_pair to_location_locs (to_list to_char)) (cv_fst (cv_snd v))) (to_kont_fo (cv_snd (cv_snd v)))
  else if h : cv_has_shape [some 11] v then Poplist_fo (to_kont_fo (cv_snd v))
  else if h : cv_has_shape [none, none] v then Listsym_fo (to_pegsym_fo (cv_fst (cv_snd v))) (to_kont_fo (cv_snd (cv_snd v)))
  else if v = cv.Num 13 then Done_fo
  else Failed_fo
termination_by sizeOf v
decreasing_by all_goals cv_smaller

/- HOL4: from_pegexec_cml_fo_evalcase_fo (EV_fo v0 v1 v2 v3 v4 v5 v6) =
  cv$Pair (cv$Num 0)
    (cv$Pair (from_pegexec_cml_fo_pegsym_fo v0)
       (cv$Pair (from_list (from_pair from_tokens_tokens_token from_location_location_locs) v1)
          (cv$Pair
             (from_list
                (from_option
                   (from_list
                      (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT
                         from_location_location_locs))) v2)
             (cv$Pair (from_option (from_pair from_location_location_locs (from_list from_char)) v3)
                (cv$Pair (from_list (from_pair from_location_location_locs (from_list from_char)) v4)
                   (cv$Pair (from_pegexec_cml_fo_kont_fo v5) (from_pegexec_cml_fo_kont_fo v6))))))) ∧
  from_pegexec_cml_fo_evalcase_fo (AP_fo v0 v1 v2 v3 v4) =
  cv$Pair (cv$Num 1)
    (cv$Pair (from_pegexec_cml_fo_kont_fo v0)
       (cv$Pair (from_list (from_pair from_tokens_tokens_token from_location_location_locs) v1)
          (cv$Pair
             (from_list
                (from_option
                   (from_list
                      (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT
                         from_location_location_locs))) v2)
             (cv$Pair (from_option (from_pair from_location_location_locs (from_list from_char)) v3)
                (from_list (from_pair from_location_location_locs (from_list from_char)) v4))))) ∧
  from_pegexec_cml_fo_evalcase_fo (Result_fo v0) =
  cv$Pair (cv$Num 2)
    (from_peg_peg_pegresult (from_list (from_pair from_tokens_tokens_token from_location_location_locs))
       (from_list
          (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs))
       (from_list from_char) v0) ∧ from_pegexec_cml_fo_evalcase_fo Looped_fo = cv$Num 3 -/
def from_pegexec_cml_fo_evalcase_fo : evalcase_fo → cv
  | (EV_fo v0 v1 v2 v3 v4 v5 v6) => cv.Pair (cv.Num 0) (cv.Pair (from_pegexec_cml_fo_pegsym_fo v0) (cv.Pair (from_list (from_pair from_tokens_tokens_token from_location_location_locs) v1) (cv.Pair (from_list (from_option (from_list (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs))) v2) (cv.Pair (from_option (from_pair from_location_location_locs (from_list from_char)) v3) (cv.Pair (from_list (from_pair from_location_location_locs (from_list from_char)) v4) (cv.Pair (from_pegexec_cml_fo_kont_fo v5) (from_pegexec_cml_fo_kont_fo v6)))))))
  | (AP_fo v0 v1 v2 v3 v4) => cv.Pair (cv.Num 1) (cv.Pair (from_pegexec_cml_fo_kont_fo v0) (cv.Pair (from_list (from_pair from_tokens_tokens_token from_location_location_locs) v1) (cv.Pair (from_list (from_option (from_list (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs))) v2) (cv.Pair (from_option (from_pair from_location_location_locs (from_list from_char)) v3) (from_list (from_pair from_location_location_locs (from_list from_char)) v4)))))
  | (Result_fo v0) => cv.Pair (cv.Num 2) (from_peg_peg_pegresult (from_list (from_pair from_tokens_tokens_token from_location_location_locs)) (from_list (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs)) (from_list from_char) v0)
  | Looped_fo => cv.Num 3
/- HOL4: to_evalcase_fo v =
  if cv_has_shape [SOME 0; NONE; NONE; NONE; NONE; NONE; NONE] v then
    EV_fo (to_pegsym_fo (cv_fst (cv_snd v)))
      (to_list (to_pair to_tokens_token to_location_locs) (cv_fst (cv_snd (cv_snd v))))
      (to_list (to_option (to_list (to_grammar_parsetree to_tokens_token to_gram_MMLnonT to_location_locs)))
         (cv_fst (cv_snd (cv_snd (cv_snd v)))))
      (to_option (to_pair to_location_locs (to_list to_char)) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
      (to_list (to_pair to_location_locs (to_list to_char)) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))
      (to_kont_fo (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))
      (to_kont_fo (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))
  else if cv_has_shape [SOME 1; NONE; NONE; NONE; NONE] v then
    AP_fo (to_kont_fo (cv_fst (cv_snd v)))
      (to_list (to_pair to_tokens_token to_location_locs) (cv_fst (cv_snd (cv_snd v))))
      (to_list (to_option (to_list (to_grammar_parsetree to_tokens_token to_gram_MMLnonT to_location_locs)))
         (cv_fst (cv_snd (cv_snd (cv_snd v)))))
      (to_option (to_pair to_location_locs (to_list to_char)) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v))))))
      (to_list (to_pair to_location_locs (to_list to_char)) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
  else if cv_has_shape [NONE] v then
    Result_fo
      (to_peg_pegresult (to_list (to_pair to_tokens_token to_location_locs))
         (to_list (to_grammar_parsetree to_tokens_token to_gram_MMLnonT to_location_locs)) (to_list to_char) (cv_snd v))
  else Looped_fo -/
def to_evalcase_fo (v : cv) : evalcase_fo :=
  if cv_has_shape [some 0, none, none, none, none, none, none] v then EV_fo (to_pegsym_fo (cv_fst (cv_snd v))) (to_list (to_pair to_tokens_token to_location_locs) (cv_fst (cv_snd (cv_snd v)))) (to_list (to_option (to_list (to_grammar_parsetree to_tokens_token to_gram_MMLnonT to_location_locs))) (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_option (to_pair to_location_locs (to_list to_char)) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v)))))) (to_list (to_pair to_location_locs (to_list to_char)) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))) (to_kont_fo (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v)))))))) (to_kont_fo (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))))
  else if cv_has_shape [some 1, none, none, none, none] v then AP_fo (to_kont_fo (cv_fst (cv_snd v))) (to_list (to_pair to_tokens_token to_location_locs) (cv_fst (cv_snd (cv_snd v)))) (to_list (to_option (to_list (to_grammar_parsetree to_tokens_token to_gram_MMLnonT to_location_locs))) (cv_fst (cv_snd (cv_snd (cv_snd v))))) (to_option (to_pair to_location_locs (to_list to_char)) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd v)))))) (to_list (to_pair to_location_locs (to_list to_char)) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd v))))))
  else if cv_has_shape [none] v then Result_fo (to_peg_pegresult (to_list (to_pair to_tokens_token to_location_locs)) (to_list (to_grammar_parsetree to_tokens_token to_gram_MMLnonT to_location_locs)) (to_list to_char) (cv_snd v))
  else Looped_fo


/- HOL4: ∀v. (∃t h. v = h::t) ∧ v ≠ [] ⇒ HD_pre v -/
inductive HD_pre {α : Type} : List α → Prop where
  | intro {v} : (∃ t h, v = h :: t) ∧ v ≠ [] → HD_pre v

/- HOL4: ∀v. (∃t h. v = h::t) ∧ v ≠ [] ⇒ TL_pre v -/
inductive TL_pre {α : Type} : List α → Prop where
  | intro {v} : (∃ t h, v = h :: t) ∧ v ≠ [] → TL_pre v

/- HOL4: ∀v l. (v = 0 ⇒ HD_pre l) ∧ (∀n. v = SUC n ⇒ TL_pre l ∧ EL_pre n (TL l)) ⇒ EL_pre v l -/
inductive EL_pre {α : Type} : Nat → List α → Prop where
  | intro {v l} : (v = 0 → HD_pre l) →
      (∀ n, v = n + 1 → TL_pre l) →
      (∀ n, v = n + 1 → EL_pre n (TL l)) → EL_pre v l

/- HOL4: ∀v n. (∀v0. v = implode v0 ⇒ EL_pre n v0) ⇒ strsub_pre v n -/
inductive strsub_pre : mlstring → Nat → Prop where
  | intro {v n} : (∀ v0, v = implode v0 → EL_pre n v0) → strsub_pre v n

/- HOL4: ∀s n v. (∀n'. v = SUC n' ⇒ strsub_pre s n ∧ ea_pre s (n + 1) n') ⇒ ea_pre s n v -/
inductive ea_pre : mlstring → Nat → Nat → Prop where
  | intro {s n v} : (∀ k, v = k + 1 → strsub_pre s n) →
      (∀ k, v = k + 1 → ea_pre s (n + 1) k) → ea_pre s n v

/- HOL4: ∀s. ea_pre s 0 (strlen s) ⇒ explode_pre s -/
inductive explode_pre : mlstring → Prop where
  | intro {s} : ea_pre s 0 (strlen s) → explode_pre s

/- HOL4: ∀v s.
    (v = TokenAlpha_upper_initial ⇒ s ≠ «» ⇒ strsub_pre s 0) ∧
    (v = TokenAlpha_lower_initial_not_reserved ⇒ s ≠ «» ⇒ strsub_pre s 0) ⇒
    etac_pre v s -/
inductive etac_pre : token_alpha_check → mlstring → Prop where
  | intro {a s} : (a = TokenAlpha_upper_initial → s ≠ mlit "" → strsub_pre s 0) ∧
      (a = TokenAlpha_lower_initial_not_reserved → s ≠ mlit "" → strsub_pre s 0) → etac_pre a s

/- HOL4: ∀v0 v.
    (∀v'.
       v' = (v0,v) ⇒
       ∀v0 v1.
         v' = (v0,v1) ⇒
         (v0 = TokenLongid_tail_nonempty_head_alpha_not_upper ⇒ ∀v0 v1'. v1 = (v0,v1') ⇒ v1' ≠ «» ⇒ strsub_pre v1' 0) ∧
         (v0 = TokenLongid_ctor_upper_initial ⇒ ∀v0 v1'. v1 = (v0,v1') ⇒ v1' ≠ «» ⇒ strsub_pre v1' 0)) ⇒
    etlca_pre v0 v -/
inductive etlca_pre {α : Type} : token_longid_check → α × mlstring → Prop where
  | intro {a x} : (∀ p, p = (a,x) → ∀ t y, p = (t,y) →
      (t = TokenLongid_tail_nonempty_head_alpha_not_upper →
        ∀ path s, y = (path,s) → s ≠ mlit "" → strsub_pre s 0) ∧
      (t = TokenLongid_ctor_upper_initial →
        ∀ path s, y = (path,s) → s ≠ mlit "" → strsub_pre s 0)) → etlca_pre a x

/- HOL4: ∀pts. (LENGTH pts = 1 ⇒ HD_pre pts) ⇒ epcrf_pre pts -/
inductive epcrf_pre {α : Type} : List α → Prop where
  | intro {pts : List α} : (pts.length = 1 → HD_pre pts) → epcrf_pre pts

/- HOL4: ∀cv_v cv_l.
    cv_isPREFIX cv_v cv_l =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair cv_l)
         (cv_if (cv_eq (cv_fst cv_v) (cv_fst cv_l)) (cv_isPREFIX (cv_snd cv_v) (cv_snd cv_l)) (cv$Num 0)) (cv$Num 0))
      (cv$Num 1) -/
def cv_isPREFIX (cv_v cv_l : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    (cv_if (cv_ispair cv_l) (cv_if (cv_eq (cv_fst cv_v) (cv_fst cv_l)) (cv_isPREFIX (cv_snd cv_v) (cv_snd cv_l)) (cv.Num 0)) (cv.Num 0))
  else (cv.Num 1)
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller

/- HOL4: ∀cv_v. cv_LENGTH cv_v = cv_if (cv_ispair cv_v) (cv_add (cv_LENGTH (cv_snd cv_v)) (cv$Num 1)) (cv$Num 0) -/
def cv_LENGTH (cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    (cv_add (cv_LENGTH (cv_snd cv_v)) (cv.Num 1))
  else (cv.Num 0)
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller

/- HOL4: ∀cv_s.
    cv_validRelSym cv_s =
    cv_if (cv_isPREFIX (cv$Pair (cv$Num 60) (cv$Num 0)) cv_s) (cv$Num 1)
      (cv_if (cv_isPREFIX (cv$Pair (cv$Num 62) (cv$Num 0)) cv_s) (cv$Num 1)
         (cv_if (cv_sub (cv$Num 1) (cv_lt (cv_LENGTH cv_s) (cv$Num 2)))
            (cv_if (cv_isPREFIX (cv$Pair (cv$Num 61) (cv$Num 0)) cv_s) (cv$Num 1)
               (cv_isPREFIX (cv$Pair (cv$Num 126) (cv$Num 0)) cv_s)) (cv$Num 0))) -/
def cv_validRelSym (cv_s : cv) : cv :=
  cv_if (cv_isPREFIX (cv.Pair (cv.Num 60) (cv.Num 0)) cv_s) (cv.Num 1) (cv_if (cv_isPREFIX (cv.Pair (cv.Num 62) (cv.Num 0)) cv_s) (cv.Num 1) (cv_if (cv_sub (cv.Num 1) (cv_lt (cv_LENGTH cv_s) (cv.Num 2))) (cv_if (cv_isPREFIX (cv.Pair (cv.Num 61) (cv.Num 0)) cv_s) (cv.Num 1) (cv_isPREFIX (cv.Pair (cv.Num 126) (cv.Num 0)) cv_s)) (cv.Num 0)))

/- HOL4: ∀cv_s.
    cv_validPrefixSym cv_s =
    cv_if (cv_eq cv_s (cv$Pair (cv$Num 126) (cv$Num 0))) (cv$Num 1)
      (cv_if (cv_isPREFIX (cv$Pair (cv$Num 33) (cv$Num 0)) cv_s) (cv$Num 1)
         (cv_isPREFIX (cv$Pair (cv$Num 63) (cv$Num 0)) cv_s)) -/
def cv_validPrefixSym (cv_s : cv) : cv :=
  cv_if (cv_eq cv_s (cv.Pair (cv.Num 126) (cv.Num 0))) (cv.Num 1) (cv_if (cv_isPREFIX (cv.Pair (cv.Num 33) (cv.Num 0)) cv_s) (cv.Num 1) (cv_isPREFIX (cv.Pair (cv.Num 63) (cv.Num 0)) cv_s))

/- HOL4: ∀cv_s.
    cv_validMultSym cv_s =
    cv_if (cv_isPREFIX (cv$Pair (cv$Num 47) (cv$Num 0)) cv_s) (cv$Num 1)
      (cv_if (cv_isPREFIX (cv$Pair (cv$Num 42) (cv$Num 0)) cv_s) (cv$Num 1)
         (cv_if (cv_isPREFIX (cv$Pair (cv$Num 37) (cv$Num 0)) cv_s) (cv$Num 1)
            (cv_isPREFIX (cv$Pair (cv$Num 38) (cv$Num 0)) cv_s))) -/
def cv_validMultSym (cv_s : cv) : cv :=
  cv_if (cv_isPREFIX (cv.Pair (cv.Num 47) (cv.Num 0)) cv_s) (cv.Num 1) (cv_if (cv_isPREFIX (cv.Pair (cv.Num 42) (cv.Num 0)) cv_s) (cv.Num 1) (cv_if (cv_isPREFIX (cv.Pair (cv.Num 37) (cv.Num 0)) cv_s) (cv.Num 1) (cv_isPREFIX (cv.Pair (cv.Num 38) (cv.Num 0)) cv_s)))

/- HOL4: ∀cv_s.
    cv_get_token cv_s =
    cv_if (cv_ispair cv_s)
      (cv_if (cv_ispair (cv_snd cv_s))
         (cv_if (cv_lt (cv_fst cv_s) (cv$Num 97))
            (cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 46) (cv_fst cv_s)))
               (cv_if (cv_eq (cv_fst cv_s) (cv$Num 39)) (cv$Pair (cv$Num 62) (cv$Pair (cv$Num 0) cv_s))
                  (cv_if (cv_eq cv_s (cv$Pair (cv$Num 45) (cv$Pair (cv$Num 62) (cv$Num 0)))) (cv$Num 8)
                     (cv_if (cv_eq cv_s (cv$Pair (cv$Num 46) (cv$Pair (cv$Num 46) (cv$Pair (cv$Num 46) (cv$Num 0)))))
                        (cv$Num 9) (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 0) cv_s)))))
               (cv_if (cv_eq cv_s (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 62) (cv$Num 0)))) (cv$Num 11)
                  (cv_if (cv_eq cv_s (cv$Pair (cv$Num 61) (cv$Pair (cv$Num 62) (cv$Num 0)))) (cv$Num 14)
                     (cv_if
                        (cv_if (cv_sub (cv$Num 1) (cv_lt (cv_fst cv_s) (cv$Num 65)))
                           (cv_sub (cv$Num 1) (cv_lt (cv$Num 90) (cv_fst cv_s))) (cv$Num 0))
                        (cv$Pair (cv$Num 63) (cv$Pair (cv$Num 0) cv_s)) (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 0) cv_s))))))
            (cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 122) (cv_fst cv_s)))
               (cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 105) (cv_fst cv_s)))
                  (cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 101) (cv_fst cv_s)))
                     (cv_if (cv_lt (cv_fst cv_s) (cv$Num 101))
                        (cv_if
                           (cv_eq cv_s (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 100) (cv$Num 0)))))
                           (cv$Num 21)
                           (cv_if
                              (cv_eq cv_s
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 110)
                                       (cv$Pair (cv$Num 100)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 108)
                                                (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 111) (cv$Num 0)))))))))
                              (cv$Num 22)
                              (cv_if (cv_eq cv_s (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 115) (cv$Num 0)))) (cv$Num 23)
                                 (cv_if
                                    (cv_eq cv_s
                                       (cv$Pair (cv$Num 99)
                                          (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                    (cv$Num 24)
                                    (cv_if
                                       (cv_eq cv_s
                                          (cv$Pair (cv$Num 100)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 116)
                                                   (cv$Pair (cv$Num 97)
                                                      (cv$Pair (cv$Num 116)
                                                         (cv$Pair (cv$Num 121)
                                                            (cv$Pair (cv$Num 112) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))
                                       (cv$Num 25) (cv$Pair (cv$Num 63) (cv$Pair (cv$Num 0) cv_s)))))))
                        (cv_if
                           (cv_eq cv_s
                              (cv$Pair (cv$Num 101)
                                 (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                           (cv$Num 26)
                           (cv_if
                              (cv_eq cv_s
                                 (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 100) (cv$Num 0)))))
                              (cv$Num 27)
                              (cv_if
                                 (cv_eq cv_s
                                    (cv$Pair (cv$Num 101)
                                       (cv$Pair (cv$Num 113)
                                          (cv$Pair (cv$Num 116)
                                             (cv$Pair (cv$Num 121)
                                                (cv$Pair (cv$Num 112) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                                 (cv$Num 28)
                                 (cv_if
                                    (cv_eq cv_s
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 120)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 101)
                                                   (cv$Pair (cv$Num 112)
                                                      (cv$Pair (cv$Num 116)
                                                         (cv$Pair (cv$Num 105)
                                                            (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 110) (cv$Num 0)))))))))))
                                    (cv$Num 29) (cv$Pair (cv$Num 63) (cv$Pair (cv$Num 0) cv_s)))))))
                     (cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 104) (cv_fst cv_s)))
                        (cv_if (cv_eq cv_s (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 110) (cv$Num 0)))) (cv$Num 30)
                           (cv_if
                              (cv_eq cv_s
                                 (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 110) (cv$Num 0)))))
                              (cv$Num 31)
                              (cv_if
                                 (cv_eq cv_s
                                    (cv$Pair (cv$Num 104)
                                       (cv$Pair (cv$Num 97)
                                          (cv$Pair (cv$Num 110)
                                             (cv$Pair (cv$Num 100)
                                                (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                                 (cv$Num 32) (cv$Pair (cv$Num 63) (cv$Pair (cv$Num 0) cv_s)))))
                        (cv_if (cv_eq cv_s (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 102) (cv$Num 0)))) (cv$Num 33)
                           (cv_if (cv_eq cv_s (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 110) (cv$Num 0)))) (cv$Num 34)
                              (cv_if
                                 (cv_eq cv_s
                                    (cv$Pair (cv$Num 105)
                                       (cv$Pair (cv$Num 110)
                                          (cv$Pair (cv$Num 99)
                                             (cv$Pair (cv$Num 108)
                                                (cv$Pair (cv$Num 117)
                                                   (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))
                                 (cv$Num 35) (cv$Pair (cv$Num 63) (cv$Pair (cv$Num 0) cv_s)))))))
                  (cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 114) (cv_fst cv_s)))
                     (cv_if (cv_eq (cv_fst cv_s) (cv$Num 108))
                        (cv_if
                           (cv_eq cv_s (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 116) (cv$Num 0)))))
                           (cv$Num 36)
                           (cv_if
                              (cv_eq cv_s
                                 (cv$Pair (cv$Num 108)
                                    (cv$Pair (cv$Num 111)
                                       (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))
                              (cv$Num 37) (cv$Pair (cv$Num 63) (cv$Pair (cv$Num 0) cv_s))))
                        (cv_if (cv_eq (cv_fst cv_s) (cv$Num 111))
                           (cv_if (cv_eq cv_s (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 102) (cv$Num 0)))) (cv$Num 38)
                              (cv_if (cv_eq cv_s (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 112) (cv$Num 0)))) (cv$Num 39)
                                 (cv_if
                                    (cv_eq cv_s
                                       (cv$Pair (cv$Num 111)
                                          (cv$Pair (cv$Num 112) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 110) (cv$Num 0))))))
                                    (cv$Num 40)
                                    (cv_if
                                       (cv_eq cv_s
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 101)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                                       (cv$Num 41) (cv$Pair (cv$Num 63) (cv$Pair (cv$Num 0) cv_s))))))
                           (cv_if
                              (cv_eq cv_s
                                 (cv$Pair (cv$Num 114)
                                    (cv$Pair (cv$Num 97)
                                       (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                              (cv$Num 42)
                              (cv_if
                                 (cv_eq cv_s
                                    (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 99) (cv$Num 0)))))
                                 (cv$Num 43) (cv$Pair (cv$Num 63) (cv$Pair (cv$Num 0) cv_s))))))
                     (cv_if (cv_eq (cv_fst cv_s) (cv$Num 115))
                        (cv_if
                           (cv_eq cv_s
                              (cv$Pair (cv$Num 115)
                                 (cv$Pair (cv$Num 104)
                                    (cv$Pair (cv$Num 97)
                                       (cv$Pair (cv$Num 114)
                                          (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 103) (cv$Num 0)))))))))
                           (cv$Num 44)
                           (cv_if
                              (cv_eq cv_s
                                 (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 103) (cv$Num 0)))))
                              (cv$Num 45)
                              (cv_if
                                 (cv_eq cv_s
                                    (cv$Pair (cv$Num 115)
                                       (cv$Pair (cv$Num 105)
                                          (cv$Pair (cv$Num 103)
                                             (cv$Pair (cv$Num 110)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 117)
                                                         (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))
                                 (cv$Num 46)
                                 (cv_if
                                    (cv_eq cv_s
                                       (cv$Pair (cv$Num 115)
                                          (cv$Pair (cv$Num 116)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 117)
                                                   (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 116) (cv$Num 0))))))))
                                    (cv$Num 47)
                                    (cv_if
                                       (cv_eq cv_s
                                          (cv$Pair (cv$Num 115)
                                             (cv$Pair (cv$Num 116)
                                                (cv$Pair (cv$Num 114)
                                                   (cv$Pair (cv$Num 117)
                                                      (cv$Pair (cv$Num 99)
                                                         (cv$Pair (cv$Num 116)
                                                            (cv$Pair (cv$Num 117)
                                                               (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))
                                       (cv$Num 48) (cv$Pair (cv$Num 63) (cv$Pair (cv$Num 0) cv_s)))))))
                        (cv_if (cv_lt (cv_fst cv_s) (cv$Num 119))
                           (cv_if
                              (cv_eq cv_s
                                 (cv$Pair (cv$Num 116)
                                    (cv$Pair (cv$Num 104) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 110) (cv$Num 0))))))
                              (cv$Num 49)
                              (cv_if
                                 (cv_eq cv_s
                                    (cv$Pair (cv$Num 116)
                                       (cv$Pair (cv$Num 121) (cv$Pair (cv$Num 112) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                 (cv$Num 50)
                                 (cv_if
                                    (cv_eq cv_s
                                       (cv$Pair (cv$Num 118) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))
                                    (cv$Num 51) (cv$Pair (cv$Num 63) (cv$Pair (cv$Num 0) cv_s)))))
                           (cv_if
                              (cv_eq cv_s
                                 (cv$Pair (cv$Num 119)
                                    (cv$Pair (cv$Num 104)
                                       (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                              (cv$Num 52)
                              (cv_if
                                 (cv_eq cv_s
                                    (cv$Pair (cv$Num 119)
                                       (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 104) (cv$Num 0))))))
                                 (cv$Num 54)
                                 (cv_if
                                    (cv_eq cv_s
                                       (cv$Pair (cv$Num 119)
                                          (cv$Pair (cv$Num 105)
                                             (cv$Pair (cv$Num 116)
                                                (cv$Pair (cv$Num 104)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 121)
                                                         (cv$Pair (cv$Num 112) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))
                                    (cv$Num 55) (cv$Pair (cv$Num 63) (cv$Pair (cv$Num 0) cv_s)))))))))
               (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 0) cv_s))))
         (cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 59) (cv_fst cv_s)))
            (cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 41) (cv_fst cv_s)))
               (cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 39) (cv_fst cv_s)))
                  (cv_if (cv_eq (cv_fst cv_s) (cv$Num 35)) (cv$Num 3)
                     (cv_if (cv_eq (cv_fst cv_s) (cv$Num 39)) (cv$Pair (cv$Num 62) (cv$Pair (cv$Num 0) cv_s))
                        (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 0) cv_s))))
                  (cv_if (cv_eq (cv_fst cv_s) (cv$Num 40)) (cv$Num 4)
                     (cv_if (cv_eq (cv_fst cv_s) (cv$Num 41)) (cv$Num 5) (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 0) cv_s)))))
               (cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 44) (cv_fst cv_s)))
                  (cv_if (cv_eq (cv_fst cv_s) (cv$Num 42)) (cv$Num 6)
                     (cv_if (cv_eq (cv_fst cv_s) (cv$Num 44)) (cv$Num 7) (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 0) cv_s))))
                  (cv_if (cv_eq (cv_fst cv_s) (cv$Num 58)) (cv$Num 10)
                     (cv_if (cv_eq (cv_fst cv_s) (cv$Num 59)) (cv$Num 12)
                        (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 0) cv_s))))))
            (cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 93) (cv_fst cv_s)))
               (cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 90) (cv_fst cv_s)))
                  (cv_if
                     (cv_if (cv_sub (cv$Num 1) (cv_lt (cv_fst cv_s) (cv$Num 65)))
                        (cv_sub (cv$Num 1) (cv_lt (cv$Num 90) (cv_fst cv_s))) (cv$Num 0))
                     (cv$Pair (cv$Num 63) (cv$Pair (cv$Num 0) cv_s))
                     (cv_if (cv_eq (cv_fst cv_s) (cv$Num 61)) (cv$Num 13)
                        (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 0) cv_s))))
                  (cv_if (cv_eq (cv_fst cv_s) (cv$Num 91)) (cv$Num 15)
                     (cv_if (cv_eq (cv_fst cv_s) (cv$Num 93)) (cv$Num 16)
                        (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 0) cv_s)))))
               (cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 123) (cv_fst cv_s)))
                  (cv_if (cv_eq (cv_fst cv_s) (cv$Num 95)) (cv$Num 17)
                     (cv_if
                        (cv_if (cv_sub (cv$Num 1) (cv_lt (cv_fst cv_s) (cv$Num 97)))
                           (cv_sub (cv$Num 1) (cv_lt (cv$Num 122) (cv_fst cv_s))) (cv$Num 0))
                        (cv$Pair (cv$Num 63) (cv$Pair (cv$Num 0) cv_s))
                        (cv_if (cv_eq (cv_fst cv_s) (cv$Num 123)) (cv$Num 18)
                           (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 0) cv_s)))))
                  (cv_if (cv_eq (cv_fst cv_s) (cv$Num 124)) (cv$Num 19)
                     (cv_if (cv_eq (cv_fst cv_s) (cv$Num 125)) (cv$Num 20)
                        (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 0) cv_s)))))))) (cv$Num 2) -/
def cv_get_token (cv_s : cv) : cv :=
  cv_if (cv_ispair cv_s) (cv_if (cv_ispair (cv_snd cv_s)) (cv_if (cv_lt (cv_fst cv_s) (cv.Num 97)) (cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 46) (cv_fst cv_s))) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 39)) (cv.Pair (cv.Num 62) (cv.Pair (cv.Num 0) cv_s)) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 45) (cv.Pair (cv.Num 62) (cv.Num 0)))) (cv.Num 8) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 46) (cv.Pair (cv.Num 46) (cv.Pair (cv.Num 46) (cv.Num 0))))) (cv.Num 9) (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 0) cv_s))))) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 62) (cv.Num 0)))) (cv.Num 11) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 61) (cv.Pair (cv.Num 62) (cv.Num 0)))) (cv.Num 14) (cv_if (cv_if (cv_sub (cv.Num 1) (cv_lt (cv_fst cv_s) (cv.Num 65))) (cv_sub (cv.Num 1) (cv_lt (cv.Num 90) (cv_fst cv_s))) (cv.Num 0)) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) cv_s)) (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 0) cv_s)))))) (cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 122) (cv_fst cv_s))) (cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 105) (cv_fst cv_s))) (cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 101) (cv_fst cv_s))) (cv_if (cv_lt (cv_fst cv_s) (cv.Num 101)) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 100) (cv.Num 0))))) (cv.Num 21) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 111) (cv.Num 0))))))))) (cv.Num 22) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 115) (cv.Num 0)))) (cv.Num 23) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))) (cv.Num 24) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 121) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))) (cv.Num 25) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) cv_s))))))) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))) (cv.Num 26) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 100) (cv.Num 0))))) (cv.Num 27) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 113) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 121) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 101) (cv.Num 0)))))))) (cv.Num 28) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 120) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 110) (cv.Num 0))))))))))) (cv.Num 29) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) cv_s))))))) (cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 104) (cv_fst cv_s))) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 110) (cv.Num 0)))) (cv.Num 30) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 110) (cv.Num 0))))) (cv.Num 31) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 104) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Num 0)))))))) (cv.Num 32) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) cv_s))))) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 102) (cv.Num 0)))) (cv.Num 33) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 110) (cv.Num 0)))) (cv.Num 34) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 101) (cv.Num 0))))))))) (cv.Num 35) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) cv_s))))))) (cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 114) (cv_fst cv_s))) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 108)) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 116) (cv.Num 0))))) (cv.Num 36) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0))))))) (cv.Num 37) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) cv_s)))) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 111)) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 102) (cv.Num 0)))) (cv.Num 38) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 112) (cv.Num 0)))) (cv.Num 39) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 110) (cv.Num 0)))))) (cv.Num 40) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))))) (cv.Num 41) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) cv_s)))))) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0))))))) (cv.Num 42) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Num 0))))) (cv.Num 43) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) cv_s)))))) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 115)) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 104) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 103) (cv.Num 0))))))))) (cv.Num 44) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 103) (cv.Num 0))))) (cv.Num 45) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 103) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))) (cv.Num 46) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 116) (cv.Num 0)))))))) (cv.Num 47) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Num 0))))))))))) (cv.Num 48) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) cv_s))))))) (cv_if (cv_lt (cv_fst cv_s) (cv.Num 119)) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 104) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 110) (cv.Num 0)))))) (cv.Num 49) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 121) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 101) (cv.Num 0)))))) (cv.Num 50) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 118) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0))))) (cv.Num 51) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) cv_s))))) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 119) (cv.Pair (cv.Num 104) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Num 0))))))) (cv.Num 52) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 119) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 104) (cv.Num 0)))))) (cv.Num 54) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 119) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 104) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 121) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))) (cv.Num 55) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) cv_s))))))))) (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 0) cv_s)))) (cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 59) (cv_fst cv_s))) (cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 41) (cv_fst cv_s))) (cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 39) (cv_fst cv_s))) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 35)) (cv.Num 3) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 39)) (cv.Pair (cv.Num 62) (cv.Pair (cv.Num 0) cv_s)) (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 0) cv_s)))) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 40)) (cv.Num 4) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 41)) (cv.Num 5) (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 0) cv_s))))) (cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 44) (cv_fst cv_s))) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 42)) (cv.Num 6) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 44)) (cv.Num 7) (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 0) cv_s)))) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 58)) (cv.Num 10) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 59)) (cv.Num 12) (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 0) cv_s)))))) (cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 93) (cv_fst cv_s))) (cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 90) (cv_fst cv_s))) (cv_if (cv_if (cv_sub (cv.Num 1) (cv_lt (cv_fst cv_s) (cv.Num 65))) (cv_sub (cv.Num 1) (cv_lt (cv.Num 90) (cv_fst cv_s))) (cv.Num 0)) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) cv_s)) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 61)) (cv.Num 13) (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 0) cv_s)))) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 91)) (cv.Num 15) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 93)) (cv.Num 16) (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 0) cv_s))))) (cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 123) (cv_fst cv_s))) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 95)) (cv.Num 17) (cv_if (cv_if (cv_sub (cv.Num 1) (cv_lt (cv_fst cv_s) (cv.Num 97))) (cv_sub (cv.Num 1) (cv_lt (cv.Num 122) (cv_fst cv_s))) (cv.Num 0)) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) cv_s)) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 123)) (cv.Num 18) (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 0) cv_s))))) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 124)) (cv.Num 19) (cv_if (cv_eq (cv_fst cv_s) (cv.Num 125)) (cv.Num 20) (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 0) cv_s)))))))) (cv.Num 2)

/- HOL4: ∀cv_v. cv_TL cv_v = cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv$Num 0) -/
def cv_TL (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv.Num 0)

/- HOL4: ∀cv_v. cv_HD cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_HD (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_v cv_l.
    cv_EL cv_v cv_l =
    cv_if (cv_lt (cv$Num 0) cv_v) (let cv0 = cv_sub cv_v (cv$Num 1) in cv_EL cv0 (cv_TL cv_l)) (cv_HD cv_l) -/
def cv_EL (cv_v cv_l : cv) : cv :=
  if h : c2b (cv_lt (cv.Num 0) cv_v) then
    (let cv0 := cv_sub cv_v (cv.Num 1); cv_EL cv0 (cv_TL cv_l))
  else (cv_HD cv_l)
termination_by c2n cv_v
decreasing_by all_goals exact HOL.Aux.cv_pred_lt h

/- HOL4: ∀cv_v cv_n. cv_strsub cv_v cv_n = cv_if (cv_ispair cv_v) (cv_EL cv_n (cv_snd cv_v)) (cv$Num 0) -/
def cv_strsub (cv_v cv_n : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_EL cv_n (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_v cv_s cv_n.
    cv_explode_aux cv_s cv_n cv_v =
    cv_if (cv_lt (cv$Num 0) cv_v)
      (let
         cv0 = cv_sub cv_v (cv$Num 1)
       in
         cv$Pair (cv_strsub cv_s cv_n) (cv_explode_aux cv_s (cv_add cv_n (cv$Num 1)) cv0)) (cv$Num 0) -/
def cv_explode_aux (cv_s cv_n cv_v : cv) : cv :=
  if h : c2b (cv_lt (cv.Num 0) cv_v) then
    (let cv0 := cv_sub cv_v (cv.Num 1); cv.Pair (cv_strsub cv_s cv_n) (cv_explode_aux cv_s (cv_add cv_n (cv.Num 1)) cv0))
  else (cv.Num 0)
termination_by c2n cv_v
decreasing_by all_goals exact HOL.Aux.cv_pred_lt h

/- HOL4: ∀cv_v. cv_strlen cv_v = cv_if (cv_ispair cv_v) (cv_LENGTH (cv_snd cv_v)) (cv$Num 0) -/
def cv_strlen (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_LENGTH (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_s. cv_explode cv_s = cv_explode_aux cv_s (cv$Num 0) (cv_strlen cv_s) -/
def cv_explode (cv_s : cv) : cv :=
  cv_explode_aux cv_s (cv.Num 0) (cv_strlen cv_s)

/- HOL4: ∀cv_s. cv_validModName cv_s = cv_eq (cv_get_token (cv_explode cv_s)) (cv$Pair (cv$Num 63) cv_s) -/
def cv_validModName (cv_s : cv) : cv :=
  cv_eq (cv_get_token (cv_explode cv_s)) (cv.Pair (cv.Num 63) cv_s)

/- HOL4: ∀cv_v.
    cv_validModPath cv_v =
    cv_if (cv_ispair cv_v) (cv_if (cv_validModName (cv_fst cv_v)) (cv_validModPath (cv_snd cv_v)) (cv$Num 0)) (cv$Num 1) -/
def cv_validModPath (cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    (cv_if (cv_validModName (cv_fst cv_v)) (cv_validModPath (cv_snd cv_v)) (cv.Num 0))
  else (cv.Num 1)
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller

/- HOL4: ∀cv_s.
    cv_validListSym cv_s =
    cv_if (cv_isPREFIX (cv$Pair (cv$Num 64) (cv$Num 0)) cv_s) (cv$Num 1)
      (cv_if (cv_isPREFIX (cv$Pair (cv$Num 58) (cv$Num 0)) cv_s)
         (cv_if (cv_sub (cv$Num 1) (cv_lt (cv_LENGTH cv_s) (cv$Num 2)))
            (cv_sub (cv$Num 1) (cv_eq cv_s (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 61) (cv$Num 0))))) (cv$Num 0))
         (cv$Num 0)) -/
def cv_validListSym (cv_s : cv) : cv :=
  cv_if (cv_isPREFIX (cv.Pair (cv.Num 64) (cv.Num 0)) cv_s) (cv.Num 1) (cv_if (cv_isPREFIX (cv.Pair (cv.Num 58) (cv.Num 0)) cv_s) (cv_if (cv_sub (cv.Num 1) (cv_lt (cv_LENGTH cv_s) (cv.Num 2))) (cv_sub (cv.Num 1) (cv_eq cv_s (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 61) (cv.Num 0))))) (cv.Num 0)) (cv.Num 0))

/- HOL4: ∀cv_x cv_v.
    cv_in_set cv_x cv_v =
    cv_if (cv_ispair cv_v) (cv_if (cv_eq cv_x (cv_fst cv_v)) (cv$Num 1) (cv_in_set cv_x (cv_snd cv_v))) (cv$Num 0) -/
def cv_in_set (cv_x cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    (cv_if (cv_eq cv_x (cv_fst cv_v)) (cv.Num 1) (cv_in_set cv_x (cv_snd cv_v)))
  else (cv.Num 0)
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller

/- HOL4: ∀cv_s.
    cv_validAddSym_alt cv_s =
    cv_if (cv_ispair cv_s)
      (cv_if (cv_in_set (cv_fst cv_s) (cv$Pair (cv$Num 43) (cv$Pair (cv$Num 45) (cv$Pair (cv$Num 94) (cv$Num 0)))))
         (cv$Num 1)
         (cv_if (cv_sub (cv$Num 1) (cv_eq (cv_snd cv_s) (cv$Num 0))) (cv_eq (cv_fst cv_s) (cv$Num 124)) (cv$Num 0)))
      (cv$Num 0) -/
def cv_validAddSym_alt (cv_s : cv) : cv :=
  cv_if (cv_ispair cv_s) (cv_if (cv_in_set (cv_fst cv_s) (cv.Pair (cv.Num 43) (cv.Pair (cv.Num 45) (cv.Pair (cv.Num 94) (cv.Num 0))))) (cv.Num 1) (cv_if (cv_sub (cv.Num 1) (cv_eq (cv_snd cv_s) (cv.Num 0))) (cv_eq (cv_fst cv_s) (cv.Num 124)) (cv.Num 0))) (cv.Num 0)

/- HOL4: ∀cv. cv_unknown_loc cv = cv$Pair (cv$Num 0) (cv$Num 0) -/
def cv_unknown_loc (_ : cv) : cv :=
  cv.Pair (cv.Num 0) (cv.Num 0)

/- HOL4: ∀cv_i.
    cv_sloc_pexec cv_i =
    cv_if (cv_ispair cv_i) (cv_if (cv_ispair (cv_fst cv_i)) (cv_snd (cv_fst cv_i)) (cv$Num 0))
      (cv$Pair (cv$Num 1) (cv$Num 1)) -/
def cv_sloc_pexec (cv_i : cv) : cv :=
  cv_if (cv_ispair cv_i) (cv_if (cv_ispair (cv_fst cv_i)) (cv_snd (cv_fst cv_i)) (cv.Num 0)) (cv.Pair (cv.Num 1) (cv.Num 1))

/- HOL4: ∀cv_acc cv_v.
    cv_poplist_aux cv_acc cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v)) (cv_poplist_aux (cv$Pair (cv_snd (cv_fst cv_v)) cv_acc) (cv_snd cv_v))
         (cv$Pair cv_acc (cv_snd cv_v))) (cv$Pair cv_acc (cv$Num 0)) -/
def cv_poplist_aux (cv_acc cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    (cv_if (cv_ispair (cv_fst cv_v)) (cv_poplist_aux (cv.Pair (cv_snd (cv_fst cv_v)) cv_acc) (cv_snd cv_v)) (cv.Pair cv_acc (cv_snd cv_v)))
  else (cv.Pair cv_acc (cv.Num 0))
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller

/- HOL4: ∀cv_v cv_l. cv_APPEND cv_v cv_l = cv_if (cv_ispair cv_v) (cv$Pair (cv_fst cv_v) (cv_APPEND (cv_snd cv_v) cv_l)) cv_l -/
def cv_APPEND (cv_v cv_l : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    (cv.Pair (cv_fst cv_v) (cv_APPEND (cv_snd cv_v) cv_l))
  else cv_l
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller

/- HOL4: ∀cv_v. cv_FLAT cv_v = cv_if (cv_ispair cv_v) (cv_APPEND (cv_fst cv_v) (cv_FLAT (cv_snd cv_v))) (cv$Num 0) -/
def cv_FLAT (cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    (cv_APPEND (cv_fst cv_v) (cv_FLAT (cv_snd cv_v)))
  else (cv.Num 0)
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller

/- HOL4: ∀cv_vs. cv_eval_fold cv_vs = cv_FLAT cv_vs -/
def cv_eval_fold (cv_vs : cv) : cv :=
  cv_FLAT cv_vs

/- HOL4: ∀cv_l.
    cv_poplistval cv_l =
    (let
       cv0 = cv_poplist_aux (cv$Num 0) cv_l
     in
       cv_if (cv_ispair cv0) (cv$Pair (cv$Pair (cv$Num 1) (cv_eval_fold (cv_fst cv0))) (cv_snd cv0)) (cv$Num 0)) -/
def cv_poplistval (cv_l : cv) : cv :=
  (let cv0 := cv_poplist_aux (cv.Num 0) cv_l; cv_if (cv_ispair cv0) (cv.Pair (cv.Pair (cv.Num 1) (cv_eval_fold (cv_fst cv0))) (cv_snd cv0)) (cv.Num 0))

/- HOL4: ∀cv_eo cv_ox.
    cv_merge_err_option cv_eo cv_ox =
    (let
       cv0 = cv$Pair cv_eo cv_ox
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0)) (cv$Pair (cv$Num 1) (cv_snd (cv_snd cv0)))
            (cv_if (cv_ispair (cv_fst cv0)) (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv0))) (cv$Num 0))) (cv$Num 0)) -/
def cv_merge_err_option (cv_eo cv_ox : cv) : cv :=
  (let cv0 := cv.Pair cv_eo cv_ox; cv_if (cv_ispair cv0) (cv_if (cv_ispair (cv_snd cv0)) (cv.Pair (cv.Num 1) (cv_snd (cv_snd cv0))) (cv_if (cv_ispair (cv_fst cv0)) (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv0))) (cv.Num 0))) (cv.Num 0))

/- HOL4: ∀cv_v0 cv_v.
    cv_merge_locs cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_snd cv0)) (cv$Pair (cv_fst (cv_fst cv0)) (cv_snd (cv_snd cv0))) (cv$Num 0)) (cv$Num 0))
         (cv$Num 0)) -/
def cv_merge_locs (cv_v0 cv_v : cv) : cv :=
  (let cv0 := cv.Pair cv_v0 cv_v; cv_if (cv_ispair cv0) (cv_if (cv_ispair (cv_fst cv0)) (cv_if (cv_ispair (cv_snd cv0)) (cv.Pair (cv_fst (cv_fst cv0)) (cv_snd (cv_snd cv0))) (cv.Num 0)) (cv.Num 0)) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_merge_list_locs cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
            (cv_merge_list_locs
               (cv$Pair (cv_fst cv_v) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
            (cv_merge_locs (cv_fst cv_v) (cv_fst (cv_snd cv_v)))) (cv_fst cv_v)) (cv_unknown_loc (cv$Num 0)) -/
def cv_merge_list_locs (cv_v : cv) : cv :=
  match cv_v with
  | .Pair a (.Pair _ (.Pair b c)) => cv_merge_list_locs (.Pair a (.Pair b c))
  | .Pair a (.Pair b (.Num _)) => cv_merge_locs a b
  | .Pair a (.Num _) => a
  | .Num _ => cv_unknown_loc (.Num 0)
termination_by sizeOf cv_v
decreasing_by simp <;> omega

/- HOL4: ∀cv_v.
    cv_ptree_loc cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
      (cv_if (cv_ispair (cv_fst (cv_snd cv_v))) (cv_snd (cv_fst (cv_snd cv_v))) (cv$Num 0))
      (cv_if (cv_ispair cv_v) (cv_if (cv_ispair (cv_snd cv_v)) (cv_snd (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0)) -/
def cv_ptree_loc (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv_if (cv_ispair (cv_fst (cv_snd cv_v))) (cv_snd (cv_fst (cv_snd cv_v))) (cv.Num 0)) (cv_if (cv_ispair cv_v) (cv_if (cv_ispair (cv_snd cv_v)) (cv_snd (cv_snd cv_v)) (cv.Num 0)) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_map_ptree_loc cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_ptree_loc (cv_fst cv_v)) (cv_map_ptree_loc (cv_snd cv_v))) (cv$Num 0) -/
def cv_map_ptree_loc (cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    (cv.Pair (cv_ptree_loc (cv_fst cv_v)) (cv_map_ptree_loc (cv_snd cv_v)))
  else (cv.Num 0)
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller

/- HOL4: ∀cv_l. cv_ptree_list_loc cv_l = cv_merge_list_locs (cv_map_ptree_loc cv_l) -/
def cv_ptree_list_loc (cv_l : cv) : cv :=
  cv_merge_list_locs (cv_map_ptree_loc cv_l)

/- HOL4: ∀cv_nt cv_l. cv_mkNd_fo cv_nt cv_l = cv$Pair (cv$Num 1) (cv$Pair (cv$Pair cv_nt (cv_ptree_list_loc cv_l)) cv_l) -/
def cv_mkNd_fo (cv_nt cv_l : cv) : cv :=
  cv.Pair (cv.Num 1) (cv.Pair (cv.Pair cv_nt (cv_ptree_list_loc cv_l)) cv_l)

/- HOL4: ∀cv_tgt cv_acc cv_v.
    cv_mk_linfix_fo cv_tgt cv_acc cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_mk_linfix_fo cv_tgt
            (cv_mkNd_fo cv_tgt (cv$Pair cv_acc (cv$Pair (cv_fst cv_v) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0)))))
            (cv_snd (cv_snd cv_v))) cv_acc) cv_acc -/
def cv_mk_linfix_fo (cv_tgt cv_acc cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    (cv_if (cv_ispair (cv_snd cv_v)) (cv_mk_linfix_fo cv_tgt (cv_mkNd_fo cv_tgt (cv.Pair cv_acc (cv.Pair (cv_fst cv_v) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0))))) (cv_snd (cv_snd cv_v))) cv_acc)
  else cv_acc
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller

/- HOL4: ∀cv_v.
    cv_destLf cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_ispair cv_v) (cv_if (cv_ispair (cv_snd cv_v)) (cv$Pair (cv$Num 1) (cv_fst (cv_snd cv_v))) (cv$Num 0))
         (cv$Num 0)) -/
def cv_destLf (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_ispair cv_v) (cv_if (cv_ispair (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv_fst (cv_snd cv_v))) (cv.Num 0)) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_destTOK cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 1) (cv_snd cv_v)) (cv$Num 0)) -/
def cv_destTOK (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 1) (cv_snd cv_v)) (cv.Num 0))

/- HOL4: ∀cv_l.
    cv_peg_Ebase_paren_fo cv_l =
    cv_if (cv_ispair cv_l)
      (cv_if (cv_ispair (cv_snd cv_l))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_l)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_l))))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_l)))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_l)))))) (cv$Num 0)
                     (let
                        cv0 = cv_destLf (cv_fst (cv_snd (cv_snd cv_l)))
                      in
                        cv_if (cv_ispair cv0)
                          (let
                             cv1 = cv_destTOK (cv_snd cv0)
                           in
                             cv_if (cv_ispair cv1)
                               (cv_if (cv_eq (cv_snd cv1) (cv$Num 7))
                                  (cv$Pair
                                     (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 60))
                                        (cv$Pair
                                           (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 47))
                                              (cv$Pair (cv_fst cv_l)
                                                 (cv$Pair
                                                    (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 55))
                                                       (cv$Pair (cv_fst (cv_snd cv_l))
                                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_l)))
                                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_l))))
                                                                (cv$Num 0)))))
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_l)))))
                                                       (cv$Num 0))))) (cv$Num 0))) (cv$Num 0))
                                  (cv$Pair
                                     (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 60))
                                        (cv$Pair (cv_fst cv_l)
                                           (cv$Pair
                                              (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 48))
                                                 (cv$Pair (cv_fst (cv_snd cv_l))
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_l)))
                                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_l)))) (cv$Num 0)))))
                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_l))))) (cv$Num 0)))))
                                     (cv$Num 0))) (cv$Num 0)) (cv$Num 0))) (cv$Num 0))
               (cv$Pair
                  (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 60))
                     (cv$Pair (cv_fst cv_l)
                        (cv$Pair
                           (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 48)) (cv$Pair (cv_fst (cv_snd cv_l)) (cv$Num 0)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_l))) (cv$Num 0))))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0))
      (cv$Num 0) -/
def cv_peg_Ebase_paren_fo (cv_l : cv) : cv :=
  cv_if (cv_ispair cv_l) (cv_if (cv_ispair (cv_snd cv_l)) (cv_if (cv_ispair (cv_snd (cv_snd cv_l))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_l)))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_l))))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_l)))))) (cv.Num 0) (let cv0 := cv_destLf (cv_fst (cv_snd (cv_snd cv_l))); cv_if (cv_ispair cv0) (let cv1 := cv_destTOK (cv_snd cv0); cv_if (cv_ispair cv1) (cv_if (cv_eq (cv_snd cv1) (cv.Num 7)) (cv.Pair (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 60)) (cv.Pair (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 47)) (cv.Pair (cv_fst cv_l) (cv.Pair (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 55)) (cv.Pair (cv_fst (cv_snd cv_l)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_l))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_l)))) (cv.Num 0))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_l))))) (cv.Num 0))))) (cv.Num 0))) (cv.Num 0)) (cv.Pair (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 60)) (cv.Pair (cv_fst cv_l) (cv.Pair (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 48)) (cv.Pair (cv_fst (cv_snd cv_l)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_l))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_l)))) (cv.Num 0))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_l))))) (cv.Num 0))))) (cv.Num 0))) (cv.Num 0)) (cv.Num 0))) (cv.Num 0)) (cv.Pair (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 60)) (cv.Pair (cv_fst cv_l) (cv.Pair (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 48)) (cv.Pair (cv_fst (cv_snd cv_l)) (cv.Num 0))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_l))) (cv.Num 0))))) (cv.Num 0))) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_c cv_v.
    cv_ptPapply0_fo cv_c cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_ptPapply0_fo
            (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 34)) (cv$Pair cv_c (cv$Pair (cv_fst cv_v) (cv$Num 0))))
            (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
         (cv$Pair (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 28)) (cv$Pair cv_c (cv$Pair (cv_fst cv_v) (cv$Num 0))))
            (cv$Num 0))) (cv$Num 0) -/
def cv_ptPapply0_fo (cv_c cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    (if h₂ : c2b (cv_ispair (cv_snd cv_v)) then (cv_ptPapply0_fo (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 34)) (cv.Pair cv_c (cv.Pair (cv_fst cv_v) (cv.Num 0)))) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) else (cv.Pair (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 28)) (cv.Pair cv_c (cv.Pair (cv_fst cv_v) (cv.Num 0)))) (cv.Num 0)))
  else (cv.Num 0)
termination_by sizeOf cv_v
decreasing_by exact HOL.Aux.cv_rebuild_lt h h₂

/- HOL4: ∀cv_v.
    cv_ptPapply_fo cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_ptPapply0_fo (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 34)) (cv$Pair (cv_fst cv_v) (cv$Num 0)))
            (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 0) -/
def cv_ptPapply_fo (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_ispair (cv_snd cv_v)) (cv_ptPapply0_fo (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 34)) (cv.Pair (cv_fst cv_v) (cv.Num 0))) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_pts.
    cv_eval_papp_ctor_rpt_fo cv_pts =
    cv_if (cv_eq (cv_LENGTH cv_pts) (cv$Num 1))
      (cv$Pair
         (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 28))
            (cv$Pair (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 24)) (cv$Pair (cv_HD cv_pts) (cv$Num 0))) (cv$Num 0)))
         (cv$Num 0)) (cv_if (cv_lt (cv$Num 1) (cv_LENGTH cv_pts)) (cv_ptPapply_fo cv_pts) (cv$Num 0)) -/
def cv_eval_papp_ctor_rpt_fo (cv_pts : cv) : cv :=
  cv_if (cv_eq (cv_LENGTH cv_pts) (cv.Num 1)) (cv.Pair (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 28)) (cv.Pair (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 24)) (cv.Pair (cv_HD cv_pts) (cv.Num 0))) (cv.Num 0))) (cv.Num 0)) (cv_if (cv_lt (cv.Num 1) (cv_LENGTH cv_pts)) (cv_ptPapply_fo cv_pts) (cv.Num 0))

/- HOL4: ∀cv_acc cv_v.
    cv_foldl_DType_aux cv_acc cv_v =
    cv_if (cv_ispair cv_v)
      (cv_foldl_DType_aux
         (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 70)) (cv$Pair cv_acc (cv$Pair (cv_fst cv_v) (cv$Num 0)))) (cv_snd cv_v))
      cv_acc -/
def cv_foldl_DType_aux (cv_acc cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    (cv_foldl_DType_aux (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 70)) (cv.Pair cv_acc (cv.Pair (cv_fst cv_v) (cv.Num 0)))) (cv_snd cv_v))
  else cv_acc
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller

/- HOL4: ∀cv_v.
    cv_foldl_DType_fo cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair
         (cv_foldl_DType_aux (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 70)) (cv$Pair (cv_fst cv_v) (cv$Num 0)))
            (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0) -/
def cv_foldl_DType_fo (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_foldl_DType_aux (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 70)) (cv.Pair (cv_fst cv_v) (cv.Num 0))) (cv_snd cv_v)) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_acc cv_v.
    cv_foldl_Eapp_aux cv_acc cv_v =
    cv_if (cv_ispair cv_v)
      (cv_foldl_Eapp_aux
         (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 61)) (cv$Pair cv_acc (cv$Pair (cv_fst cv_v) (cv$Num 0)))) (cv_snd cv_v))
      cv_acc -/
def cv_foldl_Eapp_aux (cv_acc cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    (cv_foldl_Eapp_aux (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 61)) (cv.Pair cv_acc (cv.Pair (cv_fst cv_v) (cv.Num 0)))) (cv_snd cv_v))
  else cv_acc
termination_by sizeOf cv_v
decreasing_by all_goals cv_smaller

/- HOL4: ∀cv_v.
    cv_foldl_Eapp_fo cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair
         (cv_foldl_Eapp_aux (cv_mkNd_fo (cv$Pair (cv$Num 0) (cv$Num 61)) (cv$Pair (cv_fst cv_v) (cv$Num 0)))
            (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0) -/
def cv_foldl_Eapp_fo (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_foldl_Eapp_aux (cv_mkNd_fo (cv.Pair (cv.Num 0) (cv.Num 61)) (cv.Pair (cv_fst cv_v) (cv.Num 0))) (cv_snd cv_v)) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_v cv_v2 cv_v1.
    cv_eval_binary cv_v cv_v2 cv_v1 =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Pair (cv_mkNd_fo (cv_snd cv_v) (cv_APPEND cv_v2 cv_v1)) (cv$Num 0))
         (cv_if (cv_ispair cv_v2)
            (cv$Pair
               (cv_mk_linfix_fo (cv_snd cv_v) (cv_mkNd_fo (cv_snd cv_v) (cv$Pair (cv_fst cv_v2) (cv$Num 0))) cv_v1)
               (cv$Num 0)) (cv$Num 0)))
      (cv_if (cv_lt (cv$Num 2) cv_v)
         (cv_if (cv_lt (cv$Num 5) cv_v)
            (cv_if (cv_lt (cv$Num 6) cv_v) (cv_peg_Ebase_paren_fo cv_v2)
               (cv_eval_papp_ctor_rpt_fo (cv_APPEND cv_v2 cv_v1)))
            (cv_if (cv_lt (cv$Num 4) cv_v) (cv_foldl_DType_fo (cv_APPEND cv_v2 cv_v1))
               (cv_foldl_Eapp_fo (cv_APPEND cv_v2 cv_v1))))
         (cv_if (cv_lt (cv$Num 0) cv_v) (cv_if (cv_lt (cv$Num 1) cv_v) (cv_APPEND cv_v2 cv_v1) cv_v1) cv_v2)) -/
def cv_eval_binary (cv_v cv_v2 cv_v1 : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Pair (cv_mkNd_fo (cv_snd cv_v) (cv_APPEND cv_v2 cv_v1)) (cv.Num 0)) (cv_if (cv_ispair cv_v2) (cv.Pair (cv_mk_linfix_fo (cv_snd cv_v) (cv_mkNd_fo (cv_snd cv_v) (cv.Pair (cv_fst cv_v2) (cv.Num 0))) cv_v1) (cv.Num 0)) (cv.Num 0))) (cv_if (cv_lt (cv.Num 2) cv_v) (cv_if (cv_lt (cv.Num 5) cv_v) (cv_if (cv_lt (cv.Num 6) cv_v) (cv_peg_Ebase_paren_fo cv_v2) (cv_eval_papp_ctor_rpt_fo (cv_APPEND cv_v2 cv_v1))) (cv_if (cv_lt (cv.Num 4) cv_v) (cv_foldl_DType_fo (cv_APPEND cv_v2 cv_v1)) (cv_foldl_Eapp_fo (cv_APPEND cv_v2 cv_v1)))) (cv_if (cv_lt (cv.Num 0) cv_v) (cv_if (cv_lt (cv.Num 1) cv_v) (cv_APPEND cv_v2 cv_v1) cv_v1) cv_v2))

/- HOL4: ∀cv_s.
    cv_eval_combine cv_s =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_s)) (cv_snd cv_s) (cv_if (cv_ispair cv_s) (cv_snd cv_s) (cv$Num 0)) -/
def cv_eval_combine (cv_s : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_s)) (cv_snd cv_s) (cv_if (cv_ispair cv_s) (cv_snd cv_s) (cv.Num 0))

/- HOL4: ∀cv_v0 cv_v.
    cv_eval_unary cv_v0 cv_v =
    cv_if (cv_ispair cv_v0)
      (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv_snd cv_v0) (cv_ptree_list_loc cv_v)) cv_v)) (cv$Num 0)) cv_v -/
def cv_eval_unary (cv_v0 cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v0) (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv_snd cv_v0) (cv_ptree_list_loc cv_v)) cv_v)) (cv.Num 0)) cv_v

/- HOL4: ∀cv_v.
    cv_nt_rule_fo cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_ispair cv_v)
         (cv_if (cv_lt (cv$Num 36) (cv_snd cv_v))
            (cv_if (cv_lt (cv$Num 55) (cv_snd cv_v))
               (cv_if (cv_lt (cv$Num 64) (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 69) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 71) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 72) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 73) (cv_snd cv_v))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 9) (cv$Num 2)) (cv$Num 0)))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                          (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 74)))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 45)) (cv$Num 0)))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 6)
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 21)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 45)) (cv$Num 0)))
                                                      (cv$Num 2)))))
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 73))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 64)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 61) (cv$Num 0))))))
                                                (cv$Num 0)))
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 63)
                                                      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 111) (cv$Num 0)))))
                                                (cv$Num 0)))))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 72))))))))
                        (cv_if (cv_lt (cv$Num 70) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2)) (cv$Num 0)))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                             (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 71))))))
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Pair (cv$Num 10) (cv$Num 2))
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 71))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 14)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 6)
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 11)) (cv$Num 0))))
                                       (cv$Num 5)))))))
                     (cv_if (cv_lt (cv$Num 66) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 67) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 68) (cv_snd cv_v))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2)) (cv$Num 0)))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 13)) (cv$Num 0)))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                          (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 69)))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 51)) (cv$Num 0)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 26)) (cv$Num 0)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 13)) (cv$Num 0)))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 63))
                                                                              (cv$Num 0)))
                                                                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                           (cv$Num 2)))) (cv$Num 2)))) (cv$Num 2))))
                                                (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 68))))))
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 31)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 73)) (cv$Num 0)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                      (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 68))))))
                                             (cv$Pair (cv$Num 5)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 29)) (cv$Num 0)))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 69))
                                                                        (cv$Num 0)))
                                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                            (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 68))))))
                                                   (cv$Pair (cv$Num 5)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 37)) (cv$Num 0)))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 67))
                                                                              (cv$Num 0)))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 4)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 2) (cv$Num 34))
                                                                                       (cv$Num 0)))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 67))
                                                                                                (cv$Num 0)))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 4)
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 2)
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 2)
                                                                                                            (cv$Num 27))
                                                                                                         (cv$Num 0)))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Num 0))
                                                                                                      (cv$Num 2))))
                                                                                             (cv$Num 2)))) (cv$Num 2))))
                                                                           (cv$Num 2))))
                                                                  (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 68))))))
                                                         (cv$Pair (cv$Num 5)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 7))
                                                                           (cv$Num 0)))
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                        (cv$Pair (cv$Num 8)
                                                                           (cv$Pair (cv$Num 0) (cv$Num 68))))))
                                                               (cv$Pair (cv$Num 5)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 8))
                                                                                 (cv$Num 0)))
                                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                              (cv$Pair (cv$Num 8)
                                                                                 (cv$Pair (cv$Num 0) (cv$Num 68))))))
                                                                     (cv$Pair (cv$Num 5)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 4)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 2) (cv$Num 40))
                                                                                       (cv$Num 0)))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 40))
                                                                                                (cv$Num 0)))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Num 0)) (cv$Num 2))))
                                                                                    (cv$Pair (cv$Num 8)
                                                                                       (cv$Pair (cv$Num 0) (cv$Num 68))))))
                                                                           (cv$Pair (cv$Num 4)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 0) (cv$Num 15))
                                                                                       (cv$Num 0)))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                                    (cv$Pair (cv$Num 8)
                                                                                       (cv$Pair (cv$Num 0) (cv$Num 68))))))))))))))))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 68)) (cv$Num 0)))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 67)) (cv$Num 0)))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                             (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 67))))))
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 12)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 67)) (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                   (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 67))))))
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                   (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 67))))))))))))
                        (cv_if (cv_lt (cv$Num 65) (cv_snd cv_v)) (cv$Num 0)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 4)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 13)) (cv$Num 0)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 69)) (cv$Num 0)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 6)
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 19))
                                                                        (cv$Num 0)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 69))
                                                                           (cv$Num 0))) (cv$Num 2)))))
                                                         (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 66))))))
                                                (cv$Num 2)))) (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 65))))))))))
                  (cv_if (cv_lt (cv$Num 59) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 61) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 62) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 63) (cv_snd cv_v)) (cv$Num 0)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 42)) (cv$Num 0)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 63)) (cv$Num 0)))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 63))))))
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 57))
                                                   (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 63)))))
                                             (cv$Pair (cv$Num 5)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 33)) (cv$Num 0)))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 63))
                                                                        (cv$Num 0)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 2)
                                                                              (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 49))
                                                                                 (cv$Num 0)))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 4)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 3)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv$Num 63)) (cv$Num 0)))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 4)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 2)
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 2)
                                                                                                      (cv$Num 26))
                                                                                                   (cv$Num 0)))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 4)
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 3)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 0)
                                                                                                               (cv$Num
                                                                                                                  63))
                                                                                                            (cv$Num 0)))
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Num 0))
                                                                                                         (cv$Num 2))))
                                                                                                (cv$Num 2)))) (cv$Num 2))))
                                                                              (cv$Num 2)))) (cv$Num 2))))
                                                            (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 63))))))
                                                   (cv$Pair (cv$Num 5)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 30)) (cv$Num 0)))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 26))
                                                                              (cv$Num 0)))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 4)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 2) (cv$Num 14))
                                                                                       (cv$Num 0)))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 63))
                                                                                                (cv$Num 0)))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Num 0)) (cv$Num 2))))
                                                                                    (cv$Num 2)))) (cv$Num 2))))
                                                                  (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 63))))))
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 24)) (cv$Num 0)))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 63))
                                                                              (cv$Num 0)))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 4)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 2) (cv$Num 38))
                                                                                       (cv$Num 0)))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 32))
                                                                                                (cv$Num 0)))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Num 0)) (cv$Num 2))))
                                                                                    (cv$Num 2)))) (cv$Num 2))))
                                                                  (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 63))))))))))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 50)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 6)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 74)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 50)) (cv$Num 0))) (cv$Num 2)))))
                                       (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 62))))))))
                        (cv_if (cv_lt (cv$Num 60) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 60)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 6)
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 60)) (cv$Num 0))))
                                       (cv$Num 4)))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 53))
                                          (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 60)))))
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 4)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 5)) (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                   (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 60))))))
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 4)) (cv$Num 0)))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 63))
                                                                           (cv$Num 0)))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 5)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 2) (cv$Num 5))
                                                                                    (cv$Num 0)))
                                                                              (cv$Pair (cv$Num 5)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Num 7))
                                                                                                (cv$Num 0)))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 4)
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 3)
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Num 56))
                                                                                                         (cv$Num 0)))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 2)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 2)
                                                                                                               (cv$Num 5))
                                                                                                            (cv$Num 0)))
                                                                                                      (cv$Num 2))))
                                                                                             (cv$Num 2))))
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Num 12))
                                                                                                (cv$Num 0)))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 4)
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 3)
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Num 48))
                                                                                                         (cv$Num 0)))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 2)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 2)
                                                                                                               (cv$Num 5))
                                                                                                            (cv$Num 0)))
                                                                                                      (cv$Num 2))))
                                                                                             (cv$Num 2))))))))
                                                                        (cv$Num 2)))) (cv$Num 2))))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 7))))
                                                (cv$Pair (cv$Num 5)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 15)) (cv$Num 0)))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 5)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 56))
                                                                                 (cv$Num 0)))
                                                                           (cv$Pair (cv$Num 0) (cv$Num 0))))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 4)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 2) (cv$Num 16))
                                                                                    (cv$Num 0)))
                                                                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                                 (cv$Num 2)))) (cv$Num 2))))
                                                               (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 60))))))
                                                      (cv$Pair (cv$Num 5)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 36))
                                                                        (cv$Num 0)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 42))
                                                                                 (cv$Num 0)))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 4)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 2)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Num 34)) (cv$Num 0)))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 4)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 3)
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Num 48))
                                                                                                   (cv$Num 0)))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 4)
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 2)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 2)
                                                                                                               (cv$Num
                                                                                                                  27))
                                                                                                            (cv$Num 0)))
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Num 0))
                                                                                                         (cv$Num 2))))
                                                                                                (cv$Num 2)))) (cv$Num 2))))
                                                                              (cv$Num 2))))
                                                                     (cv$Pair (cv$Num 8)
                                                                        (cv$Pair (cv$Num 0) (cv$Num 60))))))
                                                            (cv$Pair (cv$Num 5)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 44))
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 0) (cv$Num 60)))))
                                                                  (cv$Pair (cv$Num 5)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 71))
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 0) (cv$Num 60)))))
                                                                        (cv$Pair (cv$Num 4)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 2) (cv$Num 39))
                                                                                    (cv$Num 0)))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 4)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 3)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Num 37)) (cv$Num 0)))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                                          (cv$Num 2))))
                                                                                 (cv$Pair (cv$Num 8)
                                                                                    (cv$Pair (cv$Num 0) (cv$Num 60)))))))))))))))))))))))
                     (cv_if (cv_lt (cv$Num 57) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 58) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 58)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 6)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 63)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 98)
                                                                  (cv$Pair (cv$Num 101)
                                                                     (cv$Pair (cv$Num 102)
                                                                        (cv$Pair (cv$Num 111)
                                                                           (cv$Pair (cv$Num 114)
                                                                              (cv$Pair (cv$Num 101) (cv$Num 0))))))))))
                                                      (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 58)) (cv$Num 0))) (cv$Num 2)))))
                                       (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 59)))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 49)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 6)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 72)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 49)) (cv$Num 0))) (cv$Num 2)))))
                                       (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 58))))))))
                        (cv_if (cv_lt (cv$Num 56) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 51)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 32)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 32)) (cv$Num 0)))
                                                      (cv$Num 2)))) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 57)))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 63)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 7)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 56)) (cv$Num 0)))
                                                      (cv$Num 2)))) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 56)))))))))))
               (cv_if (cv_lt (cv$Num 45) (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 50) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 52) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 53) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 54) (cv_snd cv_v)) (cv$Num 0)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 62)) (cv$Num 0)))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 41)) (cv$Num 0)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 54)) (cv$Num 0)))
                                                         (cv$Num 2)))) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                          (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 54))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 53)))))
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 53)))))
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 5)
                                                      (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 53)))))
                                                (cv$Pair (cv$Num 5)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 6)
                                                            (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 53)))))
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 7)
                                                            (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 53)))))))))))))))
                        (cv_if (cv_lt (cv$Num 51) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 46)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 6)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 22)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 46)) (cv$Num 0))) (cv$Num 2)))))
                                       (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 52)))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 52)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 6)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 41)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 52)) (cv$Num 0))) (cv$Num 2)))))
                                       (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 51)))))))))
                     (cv_if (cv_lt (cv$Num 47) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 48) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 49) (cv_snd cv_v))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 61)) (cv$Num 0)))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 6)
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 39)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 61)) (cv$Num 0)))
                                                      (cv$Num 2)))))
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 50)))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 54)) (cv$Num 0)))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 6)
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 20)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 54)) (cv$Num 0)))
                                                      (cv$Num 2)))))
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 49))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 63)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 12)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 48)) (cv$Num 0)))
                                                      (cv$Num 2)))) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 48))))))))
                        (cv_if (cv_lt (cv$Num 46) (cv_snd cv_v)) (cv$Num 0)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 59)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 10)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 9)) (cv$Num 0)))
                                                      (cv$Num 2)))) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 46))))))))))
                  (cv_if (cv_lt (cv$Num 40) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 42) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 43) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 44) (cv_snd cv_v))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 23)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 13)) (cv$Num 0)))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 63))
                                                                        (cv$Num 0)))
                                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                            (cv$Num 2)))) (cv$Num 2))))
                                          (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 45)))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                             (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 44)))))
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Pair (cv$Num 10) (cv$Num 1))
                                             (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 44)))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 51)) (cv$Num 0)))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 26)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 13)) (cv$Num 0)))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 63))
                                                                           (cv$Num 0)))
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                               (cv$Num 2)))) (cv$Num 2))))
                                             (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 43))))))
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 31)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 73)) (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                   (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 43))))))
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 40)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 40)) (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                   (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 43))))))))))))
                        (cv_if (cv_lt (cv$Num 41) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 43)) (cv$Num 0)))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 42)) (cv$Num 0)))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                             (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 42))))))
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 12)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 42)) (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                   (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 42))))))
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                   (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 42)))))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 9) (cv$Num 4)) (cv$Num 0)))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 41)))))))))
                     (cv_if (cv_lt (cv$Num 38) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 39) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 16)) (cv$Num 0)))
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 14) (cv$Num 0)))))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 40)))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 9) (cv$Num 1)) (cv$Num 0)))
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6)) (cv$Num 0)))
                                                (cv$Pair (cv$Num 5)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 63)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 109)
                                                                        (cv$Pair (cv$Num 111)
                                                                           (cv$Pair (cv$Num 100) (cv$Num 0)))))))
                                                            (cv$Num 0)))
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 63)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 100)
                                                                        (cv$Pair (cv$Num 105)
                                                                           (cv$Pair (cv$Num 118) (cv$Num 0)))))))
                                                            (cv$Num 0)))))))))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 39))))))))
                        (cv_if (cv_lt (cv$Num 37) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 68)) (cv$Num 0)))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 38)) (cv$Num 0)))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                             (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 38))))))
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 12)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 12)) (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                   (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 38))))))
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                   (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 38)))))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 37)))))
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 16) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 37)))))
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 17)
                                                      (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 37)))))
                                                (cv$Pair (cv$Num 5)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6)) (cv$Num 0)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                               (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 37))))))
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 13)) (cv$Num 0)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                               (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 37))))))))))))))))))))
            (cv_if (cv_lt (cv$Num 17) (cv_snd cv_v))
               (cv_if (cv_lt (cv$Num 26) (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 31) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 33) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 34) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 35) (cv_snd cv_v))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 13)) (cv$Num 0)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 9)) (cv$Num 0)))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 36))))))
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 36)))))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 11)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 19)) (cv$Num 0)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                      (cv$Num 2)))) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                          (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 35)))))))) (cv$Num 0))
                        (cv_if (cv_lt (cv$Num 32) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 33)) (cv$Num 0)))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 63)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 49)) (cv$Num 0)))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 63))
                                                                           (cv$Num 0)))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 4)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 2) (cv$Num 26))
                                                                                    (cv$Num 0)))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 4)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 3)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Num 33)) (cv$Num 0)))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                                          (cv$Num 2)))) (cv$Num 2))))
                                                                        (cv$Num 2)))) (cv$Num 2)))) (cv$Num 2))))
                                             (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 33))))))
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 24)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 63)) (cv$Num 0)))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 38))
                                                                        (cv$Num 0)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 32))
                                                                                 (cv$Num 0)))
                                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                              (cv$Num 2)))) (cv$Num 2)))) (cv$Num 2))))
                                                   (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 33))))))
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 30)) (cv$Num 0)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 26)) (cv$Num 0)))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 14))
                                                                              (cv$Num 0)))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 4)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 0) (cv$Num 63))
                                                                                       (cv$Num 0)))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                                    (cv$Num 2)))) (cv$Num 2))))
                                                                  (cv$Num 2))))
                                                         (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 33))))))
                                                (cv$Pair (cv$Num 5)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 42)) (cv$Num 0)))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 33))
                                                                           (cv$Num 0)))
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                               (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 33))))))
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 51)) (cv$Num 0)))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 31))
                                                                           (cv$Num 0)))
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                               (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 33)))))))))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 26)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 14)) (cv$Num 0)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 33)) (cv$Num 0)))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2)))) (cv$Num 2))))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 32)))))))))
                     (cv_if (cv_lt (cv$Num 28) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 29) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 30) (cv_snd cv_v))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 32)) (cv$Num 0)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 32)) (cv$Num 0)))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 31))))))
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 19)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 32)) (cv$Num 0)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                      (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 31))))))
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                      (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 31)))))))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 4)) (cv$Num 0)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 9)) (cv$Num 0)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 5)) (cv$Num 0)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                         (cv$Num 2))))
                                                (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 30))))))
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 11)
                                                   (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 30)))))
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 11))
                                                   (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 30)))))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 70)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 29)) (cv$Num 0)))
                                                      (cv$Num 2)))) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 29))))))))
                        (cv_if (cv_lt (cv$Num 27) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 71)) (cv$Num 0)))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 6)
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 24)) (cv$Num 0)))) (cv$Num 6))))
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 24))
                                          (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 28))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 23)) (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                   (cv$Num 2)))) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 22)) (cv$Num 0)))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 27))))))))))
                  (cv_if (cv_lt (cv$Num 21) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 23) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 24) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 25) (cv_snd cv_v))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 27)) (cv$Num 0)))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 10)) (cv$Num 0)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 9)) (cv$Num 0)))
                                                         (cv$Num 2)))) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                          (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 26)))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 26)) (cv$Num 0)))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 7)) (cv$Num 0)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 25)) (cv$Num 0)))
                                                         (cv$Num 2)))) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                          (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 25))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 71)) (cv$Num 0)))
                                                (cv$Pair (cv$Num 5)
                                                   (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Num 0)))
                                                      (cv$Pair (cv$Num 5)
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 4) (cv$Num 0)))
                                                            (cv$Pair (cv$Num 5)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 5) (cv$Num 0)))
                                                                  (cv$Pair (cv$Num 5)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 21))
                                                                              (cv$Num 0)))
                                                                        (cv$Pair (cv$Num 5)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 2) (cv$Num 17))
                                                                                    (cv$Num 0)))
                                                                              (cv$Pair (cv$Num 5)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Num 15))
                                                                                                (cv$Num 0)))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 4)
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 5)
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 3)
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv$Num
                                                                                                                     25))
                                                                                                               (cv$Num 0)))
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Num 0))))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 4)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 2)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        2)
                                                                                                                     (cv$Num
                                                                                                                        16))
                                                                                                                  (cv$Num
                                                                                                                     0)))
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv$Num
                                                                                                                     0))
                                                                                                               (cv$Num 2))))
                                                                                                      (cv$Num 2))))
                                                                                             (cv$Num 2))))
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Num 39))
                                                                                                (cv$Num 0)))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 4)
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 3)
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Num 37))
                                                                                                         (cv$Num 0)))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Num 0))
                                                                                                      (cv$Num 2))))
                                                                                             (cv$Num 2))))))))))))))))))))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 24))))))))
                        (cv_if (cv_lt (cv$Num 22) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 24)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 23)) (cv$Num 0)))
                                             (cv$Pair (cv$Num 0) (cv$Num 0))))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 23)))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 28)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 64)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 58) (cv$Num 0))))))
                                                         (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 22)) (cv$Num 0)))
                                                      (cv$Num 2)))) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 22)))))))))
                     (cv_if (cv_lt (cv$Num 19) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 20) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 4)) (cv$Num 0)))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 5)) (cv$Num 0)))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                             (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 21))))))
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 4)) (cv$Num 0)))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 25)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 5)) (cv$Num 0)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                      (cv$Num 2))))
                                             (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 21)))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 13)) (cv$Num 0)))
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 9) (cv$Num 3)) (cv$Num 0)))))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 20))))))))
                        (cv_if (cv_lt (cv$Num 18) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 45)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 17)) (cv$Num 0)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 27)) (cv$Num 0)))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2)))) (cv$Num 2))))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 19)))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 51)) (cv$Num 0)))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 10)) (cv$Num 0)))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 9))
                                                                           (cv$Num 0)))
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                               (cv$Num 2)))) (cv$Num 2))))
                                             (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 18))))))
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 50)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 4)) (cv$Num 0)))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 36))
                                                                        (cv$Num 0)))
                                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                            (cv$Num 2))))
                                                   (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 18))))))
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 29)) (cv$Num 0)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 69)) (cv$Num 0)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                         (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 18))))))
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 7)) (cv$Num 0)))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                         (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 18)))))))))))))))))
               (cv_if (cv_lt (cv$Num 8) (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 12) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 14) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 15) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 16) (cv_snd cv_v))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 18)) (cv$Num 0)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 17)) (cv$Num 0)))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 17))))))
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 12)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 17)) (cv$Num 0)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                      (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 17))))))
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                      (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 17)))))))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Pair (cv$Num 8) (cv$Num 0))
                                       (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 16)))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 48)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 16)) (cv$Num 0)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 35)) (cv$Num 0)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 13)) (cv$Num 0)))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 47))
                                                                              (cv$Num 0)))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 4)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 0) (cv$Num 67))
                                                                                       (cv$Num 0)))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Num 27))
                                                                                                (cv$Num 0)))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Num 0)) (cv$Num 2))))
                                                                                    (cv$Num 2)))) (cv$Num 2))))
                                                                  (cv$Num 2)))) (cv$Num 2)))) (cv$Num 2))))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 15))))))))
                        (cv_if (cv_lt (cv$Num 13) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 4)) (cv$Num 0)))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 9)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 5)) (cv$Num 0)))
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                      (cv$Num 2))))
                                             (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 14))))))
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 4)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 5)) (cv$Num 0)))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 5)) (cv$Num 0)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 11))
                                                                                 (cv$Num 0)))
                                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                              (cv$Num 2)))) (cv$Num 2)))) (cv$Num 2))))
                                                   (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 14))))))
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 11)
                                                      (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 14)))))
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 11))
                                                      (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 14))))))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 30)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 13)) (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                   (cv$Num 2)))) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 13)))))))))
                     (cv_if (cv_lt (cv$Num 10) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 11) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 63)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 12)) (cv$Num 0)))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 12))
                                                                        (cv$Num 0)))
                                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                            (cv$Num 2)))) (cv$Num 2))))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                             (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 12))))))
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 68)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 38)) (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                   (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 12))))))
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 12)) (cv$Num 0)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 12)) (cv$Num 0)))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                         (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 12))))))
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                         (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 12)))))))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 13) (cv$Num 0)))))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 11))))))))
                        (cv_if (cv_lt (cv$Num 9) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 6)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 7)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3)) (cv$Num 0))) (cv$Num 2)))))
                                       (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 10)))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 29)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 8)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 9)) (cv$Num 0)))
                                                      (cv$Num 2)))) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 9))))))))))
                  (cv_if (cv_lt (cv$Num 3) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 5) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 6) (cv_snd cv_v))
                           (cv_if (cv_lt (cv$Num 7) (cv_snd cv_v))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 50)) (cv$Num 0)))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 4)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 13)) (cv$Num 0)))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 9)) (cv$Num 0)))
                                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                            (cv$Num 2)))) (cv$Num 2))))
                                          (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 8)))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 25)) (cv$Num 0)))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 65)) (cv$Num 0)))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 6)
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 21))
                                                                        (cv$Num 0)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 65))
                                                                           (cv$Num 0))) (cv$Num 2)))))
                                                         (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 64))))))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                          (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 7))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 9)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 7)) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 6)) (cv$Num 0)))
                                                      (cv$Num 2)))) (cv$Pair (cv$Num 0) (cv$Num 0))))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 6))))))))
                        (cv_if (cv_lt (cv$Num 4) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 9)) (cv$Num 0)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 7)) (cv$Num 0)))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 6)) (cv$Num 0)))
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2)))) (cv$Num 2))))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 5)))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                             (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 4))))))
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 4)) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 10)) (cv$Num 0)))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 2)
                                                                     (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 5)) (cv$Num 0)))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                                                                 (cv$Num 0)))
                                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                                              (cv$Num 2)))) (cv$Num 2)))) (cv$Num 2))))
                                                   (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 4))))))
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 0)))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 2))))
                                                   (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 4)))))))))))))
                     (cv_if (cv_lt (cv$Num 1) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 2) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 11) (cv$Num 0)))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 3)))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Pair (cv$Num 8) (cv$Num 1))
                                    (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 2)))))))
                        (cv_if (cv_lt (cv$Num 0) (cv_snd cv_v))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 12) (cv$Num 0)))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                       (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 1)))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Pair (cv$Num 8) (cv$Num 2))
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 0)))))
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 9) (cv$Num 5)) (cv$Num 0)))
                                          (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                             (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Num 0))))))))))))))) (cv$Num 0)) -/
def cv_nt_rule_fo (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 36) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 55) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 64) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 69) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 71) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 72) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 73) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 9) (cv.Num 2)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 74))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 45)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 21)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 45)) (cv.Num 0))) (cv.Num 2))))) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 73)))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 61) (cv.Num 0)))))) (cv.Num 0))) (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 111) (cv.Num 0))))) (cv.Num 0))))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 72)))))))) (cv_if (cv_lt (cv.Num 70) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 2)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 71)))))) (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 10) (cv.Num 2)) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 71)))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 14)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 11)) (cv.Num 0)))) (cv.Num 5))))))) (cv_if (cv_lt (cv.Num 66) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 67) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 68) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 2)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 13)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 69))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 51)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 26)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 13)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 68)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 31)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 73)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 68)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 29)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 69)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 68)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 37)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 67)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 34)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 67)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 27)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 68)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 7)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 68)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 8)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 68)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 40)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 40)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 68)))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 15)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 68)))))))))))))))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 68)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 67)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 67)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 12)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 67)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 67)))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 67)))))))))))) (cv_if (cv_lt (cv.Num 65) (cv_snd cv_v)) (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 4)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 13)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 69)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 19)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 69)) (cv.Num 0))) (cv.Num 2))))) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 66)))))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 65)))))))))) (cv_if (cv_lt (cv.Num 59) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 61) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 62) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 63) (cv_snd cv_v)) (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 42)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 63)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 57)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 63))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 33)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 49)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 26)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 63)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 30)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 26)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 14)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 63)))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 24)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 38)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 32)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 63)))))))))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 50)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 74)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 50)) (cv.Num 0))) (cv.Num 2))))) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 62)))))))) (cv_if (cv_lt (cv.Num 60) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 60)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 60)) (cv.Num 0)))) (cv.Num 4))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 53)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 60))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 4)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 5)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 60)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 4)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 5)) (cv.Num 0))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 7)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 56)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 5)) (cv.Num 0))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 12)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 48)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 5)) (cv.Num 0))) (cv.Num 2)))) (cv.Num 2)))))))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 7)))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 15)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 56)) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 16)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 60)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 36)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 42)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 34)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 48)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 27)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 60)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 44)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 60))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 71)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 60))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 39)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 37)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 60))))))))))))))))))))))) (cv_if (cv_lt (cv.Num 57) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 58) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 58)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 98) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 58)) (cv.Num 0))) (cv.Num 2))))) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 59))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 49)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 72)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 49)) (cv.Num 0))) (cv.Num 2))))) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 58)))))))) (cv_if (cv_lt (cv.Num 56) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 51)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 32)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 32)) (cv.Num 0))) (cv.Num 2)))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 57))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 7)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 56)) (cv.Num 0))) (cv.Num 2)))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 56))))))))))) (cv_if (cv_lt (cv.Num 45) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 50) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 52) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 53) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 54) (cv_snd cv_v)) (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 62)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 41)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 54)) (cv.Num 0))) (cv.Num 2)))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 54)))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 53))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 53))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 53))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 53))))) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 53))))))))))))))) (cv_if (cv_lt (cv.Num 51) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 46)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 22)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 46)) (cv.Num 0))) (cv.Num 2))))) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 52))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 52)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 41)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 52)) (cv.Num 0))) (cv.Num 2))))) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 51))))))))) (cv_if (cv_lt (cv.Num 47) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 48) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 49) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 61)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 39)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 61)) (cv.Num 0))) (cv.Num 2))))) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 50))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 54)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 20)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 54)) (cv.Num 0))) (cv.Num 2))))) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 49)))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 12)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 48)) (cv.Num 0))) (cv.Num 2)))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 48)))))))) (cv_if (cv_lt (cv.Num 46) (cv_snd cv_v)) (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 59)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 10)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 9)) (cv.Num 0))) (cv.Num 2)))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 46)))))))))) (cv_if (cv_lt (cv.Num 40) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 42) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 43) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 44) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 23)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 13)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 45))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 44))))) (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 10) (cv.Num 1)) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 44))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 51)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 26)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 13)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 43)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 31)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 73)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 43)))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 40)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 40)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 43)))))))))))) (cv_if (cv_lt (cv.Num 41) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 43)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 42)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 42)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 12)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 42)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 42)))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 42))))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 9) (cv.Num 4)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 41))))))))) (cv_if (cv_lt (cv.Num 38) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 39) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 16)) (cv.Num 0))) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 14) (cv.Num 0))))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 40))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 9) (cv.Num 1)) (cv.Num 0))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6)) (cv.Num 0))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 100) (cv.Num 0))))))) (cv.Num 0))) (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 63) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Num 0))))))) (cv.Num 0))))))))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 39)))))))) (cv_if (cv_lt (cv.Num 37) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 68)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 38)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 38)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 12)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 12)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 38)))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 38))))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 37))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 16) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 37))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 17) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 37))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 37)))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 13)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 37)))))))))))))))))))) (cv_if (cv_lt (cv.Num 17) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 26) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 31) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 33) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 34) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 35) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 13)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 9)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 36)))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 36))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 11)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 19)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 35)))))))) (cv.Num 0)) (cv_if (cv_lt (cv.Num 32) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 33)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 49)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 26)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 33)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 33)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 24)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 38)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 32)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 33)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 30)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 26)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 14)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 33)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 42)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 33)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 33)))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 51)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 31)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 33))))))))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 26)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 14)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 33)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 32))))))))) (cv_if (cv_lt (cv.Num 28) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 29) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 30) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 32)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 32)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 31)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 19)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 32)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 31)))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 31))))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 4)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 9)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 5)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 30)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 30))))) (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 11)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 30))))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 70)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 29)) (cv.Num 0))) (cv.Num 2)))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 29)))))))) (cv_if (cv_lt (cv.Num 27) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 71)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 24)) (cv.Num 0)))) (cv.Num 6)))) (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 24)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 28)))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 23)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 22)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 27)))))))))) (cv_if (cv_lt (cv.Num 21) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 23) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 24) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 25) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 27)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 10)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 9)) (cv.Num 0))) (cv.Num 2)))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 26))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 26)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 7)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 25)) (cv.Num 0))) (cv.Num 2)))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 25)))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 71)) (cv.Num 0))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Num 0))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv.Num 0))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 5) (cv.Num 0))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 21)) (cv.Num 0))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 17)) (cv.Num 0))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 15)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 25)) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 16)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 39)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 37)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))))))))))))))))))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 24)))))))) (cv_if (cv_lt (cv.Num 22) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 24)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 23)) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 23))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 28)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 58) (cv.Num 0)))))) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 22)) (cv.Num 0))) (cv.Num 2)))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 22))))))))) (cv_if (cv_lt (cv.Num 19) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 20) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 4)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 5)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 21)))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 4)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 25)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 5)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 21))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 13)) (cv.Num 0))) (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 9) (cv.Num 3)) (cv.Num 0))))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 20)))))))) (cv_if (cv_lt (cv.Num 18) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 45)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 17)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 27)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 19))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 51)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 10)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 9)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 18)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 50)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 4)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 36)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 18)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 29)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 69)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 18)))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 7)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 18))))))))))))))))) (cv_if (cv_lt (cv.Num 8) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 12) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 14) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 15) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 16) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 18)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 17)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 17)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 12)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 17)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 17)))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 17))))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 8) (cv.Num 0)) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 16))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 48)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 16)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 35)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 13)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 47)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 67)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 27)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 15)))))))) (cv_if (cv_lt (cv.Num 13) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 4)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 9)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 5)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 14)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 4)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 5)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 5)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 11)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 14)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 14))))) (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 11)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 14)))))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 30)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 13)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 13))))))))) (cv_if (cv_lt (cv.Num 10) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 11) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 63)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 12)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 12)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 12)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 68)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 38)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 12)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 12)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 12)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 12)))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 12))))))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0))) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 13) (cv.Num 0))))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 11)))))))) (cv_if (cv_lt (cv.Num 9) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 3)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 7)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 3)) (cv.Num 0))) (cv.Num 2))))) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 10))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 29)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 8)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 9)) (cv.Num 0))) (cv.Num 2)))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 9)))))))))) (cv_if (cv_lt (cv.Num 3) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 5) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 6) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 7) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 50)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 4)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 13)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 9)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 8))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 25)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 65)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 21)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 65)) (cv.Num 0))) (cv.Num 2))))) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 64)))))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 7)))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 9)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 7)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 6)) (cv.Num 0))) (cv.Num 2)))) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 6)))))))) (cv_if (cv_lt (cv.Num 4) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 9)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 7)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 6)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 5))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 4)))))) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 4)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 10)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 5)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Num 2)))) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 4)))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 2)))) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 4))))))))))))) (cv_if (cv_lt (cv.Num 1) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 2) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 11) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 3))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 8) (cv.Num 1)) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 2))))))) (cv_if (cv_lt (cv.Num 0) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 12) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 1))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 8) (cv.Num 2)) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))))) (cv.Pair (cv.Num 4) (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Pair (cv.Num 9) (cv.Num 5)) (cv.Num 0))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Num 0))))))))))))))) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_destLongidT cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 60) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 63) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 65) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 64) (cv_fst cv_v))
                  (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) (cv$Num 0))) (cv$Num 0))
         (cv$Num 0)) (cv$Num 0) -/
def cv_destLongidT (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 60) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 63) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 65) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_lt (cv.Num 64) (cv_fst cv_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) (cv.Num 0))) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_c.
    cv_isLower cv_c =
    cv_if (cv_sub (cv$Num 1) (cv_lt cv_c (cv$Num 97))) (cv_sub (cv$Num 1) (cv_lt (cv$Num 122) cv_c)) (cv$Num 0) -/
def cv_isLower (cv_c : cv) : cv :=
  cv_if (cv_sub (cv.Num 1) (cv_lt cv_c (cv.Num 97))) (cv_sub (cv.Num 1) (cv_lt (cv.Num 122) cv_c)) (cv.Num 0)

/- HOL4: ∀cv_c.
    cv_isUpper cv_c =
    cv_if (cv_sub (cv$Num 1) (cv_lt cv_c (cv$Num 65))) (cv_sub (cv$Num 1) (cv_lt (cv$Num 90) cv_c)) (cv$Num 0) -/
def cv_isUpper (cv_c : cv) : cv :=
  cv_if (cv_sub (cv.Num 1) (cv_lt cv_c (cv.Num 65))) (cv_sub (cv.Num 1) (cv_lt (cv.Num 90) cv_c)) (cv.Num 0)

/- HOL4: ∀cv_c. cv_isAlpha cv_c = cv_if (cv_isLower cv_c) (cv$Num 1) (cv_isUpper cv_c) -/
def cv_isAlpha (cv_c : cv) : cv :=
  cv_if (cv_isLower cv_c) (cv.Num 1) (cv_isUpper cv_c)

/- HOL4: ∀cv_v0 cv_v.
    cv_eval_token_longid_check_alt cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
            (cv_if (cv_lt (cv$Num 1) (cv_fst cv0))
               (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_eq (cv_snd (cv_snd cv0)) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)
                     (cv_if (cv_isAlpha (cv_strsub (cv_snd (cv_snd cv0)) (cv$Num 0)))
                        (cv_isUpper (cv_strsub (cv_snd (cv_snd cv0)) (cv$Num 0))) (cv$Num 0))) (cv$Num 0))
               (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_eq (cv_snd (cv_snd cv0)) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)
                     (cv_if (cv_isAlpha (cv_strsub (cv_snd (cv_snd cv0)) (cv$Num 0)))
                        (cv_sub (cv$Num 1) (cv_isUpper (cv_strsub (cv_snd (cv_snd cv0)) (cv$Num 0)))) (cv$Num 1)))
                  (cv$Num 0)))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv_sub (cv$Num 1) (cv_eq (cv_snd (cv_snd cv0)) (cv$Pair (cv$Num 0) (cv$Num 0)))) (cv$Num 0))) (cv$Num 0)) -/
def cv_eval_token_longid_check_alt (cv_v0 cv_v : cv) : cv :=
  (let cv0 := cv.Pair cv_v0 cv_v; cv_if (cv_ispair cv0) (cv_if (cv_lt (cv.Num 0) (cv_fst cv0)) (cv_if (cv_lt (cv.Num 1) (cv_fst cv0)) (cv_if (cv_ispair (cv_snd cv0)) (cv_if (cv_eq (cv_snd (cv_snd cv0)) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0) (cv_if (cv_isAlpha (cv_strsub (cv_snd (cv_snd cv0)) (cv.Num 0))) (cv_isUpper (cv_strsub (cv_snd (cv_snd cv0)) (cv.Num 0))) (cv.Num 0))) (cv.Num 0)) (cv_if (cv_ispair (cv_snd cv0)) (cv_if (cv_eq (cv_snd (cv_snd cv0)) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0) (cv_if (cv_isAlpha (cv_strsub (cv_snd (cv_snd cv0)) (cv.Num 0))) (cv_sub (cv.Num 1) (cv_isUpper (cv_strsub (cv_snd (cv_snd cv0)) (cv.Num 0)))) (cv.Num 1))) (cv.Num 0))) (cv_if (cv_ispair (cv_snd cv0)) (cv_sub (cv.Num 1) (cv_eq (cv_snd (cv_snd cv0)) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Num 0))) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_destSymbolT cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 60) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 63) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 65) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 64) (cv_fst cv_v)) (cv$Num 0) (cv$Pair (cv$Num 1) (cv_snd cv_v)))) (cv$Num 0))
         (cv$Num 0)) (cv$Num 0) -/
def cv_destSymbolT (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 60) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 63) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 65) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_lt (cv.Num 64) (cv_fst cv_v)) (cv.Num 0) (cv.Pair (cv.Num 1) (cv_snd cv_v)))) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_v cv_s.
    cv_eval_token_symbol_check cv_v cv_s =
    cv_if (cv_lt (cv$Num 2) cv_v)
      (cv_if (cv_lt (cv$Num 3) cv_v)
         (cv_if (cv_lt (cv$Num 4) cv_v) (cv_validPrefixSym (cv_explode cv_s)) (cv_validListSym (cv_explode cv_s)))
         (cv_validRelSym (cv_explode cv_s)))
      (cv_if (cv_lt (cv$Num 0) cv_v)
         (cv_if (cv_lt (cv$Num 1) cv_v) (cv_validAddSym_alt (cv_explode cv_s)) (cv_validMultSym (cv_explode cv_s)))
         (cv_sub (cv$Num 1) (cv_eq cv_s (cv$Pair (cv$Num 0) (cv$Num 0))))) -/
def cv_eval_token_symbol_check (cv_v cv_s : cv) : cv :=
  cv_if (cv_lt (cv.Num 2) cv_v) (cv_if (cv_lt (cv.Num 3) cv_v) (cv_if (cv_lt (cv.Num 4) cv_v) (cv_validPrefixSym (cv_explode cv_s)) (cv_validListSym (cv_explode cv_s))) (cv_validRelSym (cv_explode cv_s))) (cv_if (cv_lt (cv.Num 0) cv_v) (cv_if (cv_lt (cv.Num 1) cv_v) (cv_validAddSym_alt (cv_explode cv_s)) (cv_validMultSym (cv_explode cv_s))) (cv_sub (cv.Num 1) (cv_eq cv_s (cv.Pair (cv.Num 0) (cv.Num 0)))))

/- HOL4: ∀cv_v.
    cv_destAlphaT cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 60) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 63) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 61) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 62) (cv_fst cv_v)) (cv$Pair (cv$Num 1) (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0)))
         (cv$Num 0)) (cv$Num 0) -/
def cv_destAlphaT (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 60) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 63) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_lt (cv.Num 61) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 62) (cv_fst cv_v)) (cv.Pair (cv.Num 1) (cv_snd cv_v)) (cv.Num 0)) (cv.Num 0))) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_v cv_s.
    cv_eval_token_alpha_check cv_v cv_s =
    cv_if (cv_lt (cv$Num 0) cv_v)
      (cv_if (cv_lt (cv$Num 1) cv_v)
         (cv_if (cv_eq cv_s (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)
            (cv_if (cv_sub (cv$Num 1) (cv_isUpper (cv_strsub cv_s (cv$Num 0))))
               (cv_if
                  (cv_sub (cv$Num 1)
                     (cv_eq cv_s
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 98)
                              (cv$Pair (cv$Num 101)
                                 (cv$Pair (cv$Num 102)
                                    (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Num 0))))))))))
                  (cv_if
                     (cv_sub (cv$Num 1)
                        (cv_eq cv_s
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 118) (cv$Num 0)))))))
                     (cv_if
                        (cv_sub (cv$Num 1)
                           (cv_eq cv_s
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 100) (cv$Num 0)))))))
                        (cv_sub (cv$Num 1) (cv_eq cv_s (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 111) (cv$Num 0)))))
                        (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
         (cv_if (cv_eq cv_s (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0) (cv_isUpper (cv_strsub cv_s (cv$Num 0)))))
      (cv_sub (cv$Num 1) (cv_eq cv_s (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_eval_token_alpha_check (cv_v cv_s : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v) (cv_if (cv_lt (cv.Num 1) cv_v) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0) (cv_if (cv_sub (cv.Num 1) (cv_isUpper (cv_strsub cv_s (cv.Num 0)))) (cv_if (cv_sub (cv.Num 1) (cv_eq cv_s (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 98) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))) (cv_if (cv_sub (cv.Num 1) (cv_eq cv_s (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Num 0))))))) (cv_if (cv_sub (cv.Num 1) (cv_eq cv_s (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 100) (cv.Num 0))))))) (cv_sub (cv.Num 1) (cv_eq cv_s (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 111) (cv.Num 0))))) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)) (cv.Num 0))) (cv_if (cv_eq cv_s (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0) (cv_isUpper (cv_strsub cv_s (cv.Num 0))))) (cv_sub (cv.Num 1) (cv_eq cv_s (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_v.
    cv_isLongModidT cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 60) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 63) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 65) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 64) (cv_fst cv_v))
                  (cv_if (cv_validModPath (cv_fst (cv_snd cv_v))) (cv_validModName (cv_snd (cv_snd cv_v))) (cv$Num 0))
                  (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_isLongModidT (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 60) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 63) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 65) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_lt (cv.Num 64) (cv_fst cv_v)) (cv_if (cv_validModPath (cv_fst (cv_snd cv_v))) (cv_validModName (cv_snd (cv_snd cv_v))) (cv.Num 0)) (cv.Num 0))) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_isLongidT cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 60) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 63) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 65) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 64) (cv_fst cv_v)) (cv$Num 1) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_isLongidT (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 60) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 63) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 65) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_lt (cv.Num 64) (cv_fst cv_v)) (cv.Num 1) (cv.Num 0))) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_isAlphaSym cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 60) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 63) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 65) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 64) (cv_fst cv_v)) (cv$Num 0) (cv$Num 1)))
            (cv_if (cv_lt (cv$Num 61) (cv_fst cv_v)) (cv_if (cv_lt (cv$Num 62) (cv_fst cv_v)) (cv$Num 1) (cv$Num 0))
               (cv$Num 0))) (cv$Num 0)) (cv$Num 0) -/
def cv_isAlphaSym (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 60) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 63) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 65) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_lt (cv.Num 64) (cv_fst cv_v)) (cv.Num 0) (cv.Num 1))) (cv_if (cv_lt (cv.Num 61) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 62) (cv_fst cv_v)) (cv.Num 1) (cv.Num 0)) (cv.Num 0))) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_isTyvarT cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 60) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 63) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 61) (cv_fst cv_v)) (cv_if (cv_lt (cv$Num 62) (cv_fst cv_v)) (cv$Num 0) (cv$Num 1))
               (cv$Num 0))) (cv$Num 0)) (cv$Num 0) -/
def cv_isTyvarT (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 60) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 63) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_lt (cv.Num 61) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 62) (cv_fst cv_v)) (cv.Num 0) (cv.Num 1)) (cv.Num 0))) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_v. cv_IS_SOME cv_v = cv_if (cv_ispair cv_v) (cv$Num 1) (cv$Num 0) -/
def cv_IS_SOME (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Num 1) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_destFFIT cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 60) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 63) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 65) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 66) (cv_fst cv_v)) (cv$Num 0) (cv$Pair (cv$Num 1) (cv_snd cv_v))) (cv$Num 0))
            (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_destFFIT (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 60) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 63) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 65) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 66) (cv_fst cv_v)) (cv.Num 0) (cv.Pair (cv.Num 1) (cv_snd cv_v))) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_isWordT cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 60) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 57) (cv_fst cv_v)) (cv_if (cv_lt (cv$Num 58) (cv_fst cv_v)) (cv$Num 0) (cv$Num 1))
            (cv$Num 0))) (cv$Num 0) -/
def cv_isWordT (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 60) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_lt (cv.Num 57) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 58) (cv_fst cv_v)) (cv.Num 0) (cv.Num 1)) (cv.Num 0))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_isCharT cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 60) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 63) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 61) (cv_fst cv_v)) (cv$Num 0) (cv$Num 1))) (cv$Num 0)) (cv$Num 0) -/
def cv_isCharT (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 60) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 63) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_lt (cv.Num 61) (cv_fst cv_v)) (cv.Num 0) (cv.Num 1))) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_isString cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 60) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 57) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 58) (cv_fst cv_v)) (cv_if (cv_lt (cv$Num 59) (cv_fst cv_v)) (cv$Num 1) (cv$Num 0))
               (cv$Num 0)) (cv$Num 0))) (cv$Num 0) -/
def cv_isString (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 60) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_lt (cv.Num 57) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 58) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 59) (cv_fst cv_v)) (cv.Num 1) (cv.Num 0)) (cv.Num 0)) (cv.Num 0))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_isInt cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 60) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 57) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv_if (cv_lt (cv$Num 56) (cv_fst cv_v)) (cv$Num 0) (cv$Num 1))
               (cv$Num 0)))) (cv$Num 0) -/
def cv_isInt (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv.Num 60) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_lt (cv.Num 57) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 56) (cv_fst cv_v)) (cv.Num 0) (cv.Num 1)) (cv.Num 0)))) (cv.Num 0)

/- HOL4: ∀cv_token_check cv_v.
    cv_eval_token_check cv_token_check cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair cv_token_check)
         (cv_if (cv_lt (cv$Num 8) (cv_fst cv_token_check))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_token_check))
               (let
                  cv0 = cv_destLongidT (cv_fst cv_v)
                in
                  cv_if (cv_ispair cv0) (cv_eval_token_longid_check_alt (cv_snd cv_token_check) (cv_snd cv0)) (cv$Num 0))
               (let
                  cv0 = cv_destSymbolT (cv_fst cv_v)
                in
                  cv_if (cv_ispair cv0) (cv_eval_token_symbol_check (cv_snd cv_token_check) (cv_snd cv0)) (cv$Num 0)))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_token_check))
               (let
                  cv0 = cv_destAlphaT (cv_fst cv_v)
                in
                  cv_if (cv_ispair cv0) (cv_eval_token_alpha_check (cv_snd cv_token_check) (cv_snd cv0)) (cv$Num 0))
               (cv_eq (cv_fst cv_v) (cv_snd cv_token_check))))
         (cv_if (cv_lt (cv$Num 7) cv_token_check)
            (cv_if (cv_lt (cv$Num 13) cv_token_check)
               (cv_if (cv_lt (cv$Num 15) cv_token_check)
                  (cv_if (cv_lt (cv$Num 16) cv_token_check)
                     (let
                        cv0 = cv_destAlphaT (cv_fst cv_v)
                      in
                        cv_if (cv_ispair cv0) (cv_sub (cv$Num 1) (cv_eq (cv_snd cv0) (cv$Pair (cv$Num 0) (cv$Num 0))))
                          (cv$Num 0))
                     (let
                        cv0 = cv_destSymbolT (cv_fst cv_v)
                      in
                        cv_if (cv_ispair cv0) (cv_sub (cv$Num 1) (cv_eq (cv_snd cv0) (cv$Pair (cv$Num 0) (cv$Num 0))))
                          (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 14) cv_token_check)
                     (let
                        cv0 = cv_destLongidT (cv_fst cv_v)
                      in
                        cv_if (cv_ispair cv0)
                          (cv_if (cv_ispair (cv_snd cv0))
                             (cv_sub (cv$Num 1) (cv_eq (cv_snd (cv_snd cv0)) (cv$Pair (cv$Num 0) (cv$Num 0))))
                             (cv$Num 0)) (cv$Num 0)) (cv_isLongModidT (cv_fst cv_v))))
               (cv_if (cv_lt (cv$Num 11) cv_token_check)
                  (cv_if (cv_lt (cv$Num 12) cv_token_check) (cv_isLongidT (cv_fst cv_v)) (cv_isAlphaSym (cv_fst cv_v)))
                  (cv_isTyvarT (cv_fst cv_v))))
            (cv_if (cv_lt (cv$Num 3) cv_token_check)
               (cv_if (cv_lt (cv$Num 5) cv_token_check)
                  (cv_if (cv_lt (cv$Num 6) cv_token_check) (cv_IS_SOME (cv_destFFIT (cv_fst cv_v)))
                     (cv_isWordT (cv_fst cv_v)))
                  (cv_if (cv_lt (cv$Num 4) cv_token_check) (cv_isCharT (cv_fst cv_v)) (cv_isString (cv_fst cv_v))))
               (cv_if (cv_lt (cv$Num 0) cv_token_check)
                  (cv_if (cv_lt (cv$Num 1) cv_token_check) (cv_isInt (cv_fst cv_v)) (cv$Num 0)) (cv$Num 1)))))
      (cv$Num 0) -/
def cv_eval_token_check (cv_token_check cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_ispair cv_token_check) (cv_if (cv_lt (cv.Num 8) (cv_fst cv_token_check)) (cv_if (cv_lt (cv.Num 9) (cv_fst cv_token_check)) (let cv0 := cv_destLongidT (cv_fst cv_v); cv_if (cv_ispair cv0) (cv_eval_token_longid_check_alt (cv_snd cv_token_check) (cv_snd cv0)) (cv.Num 0)) (let cv0 := cv_destSymbolT (cv_fst cv_v); cv_if (cv_ispair cv0) (cv_eval_token_symbol_check (cv_snd cv_token_check) (cv_snd cv0)) (cv.Num 0))) (cv_if (cv_lt (cv.Num 2) (cv_fst cv_token_check)) (let cv0 := cv_destAlphaT (cv_fst cv_v); cv_if (cv_ispair cv0) (cv_eval_token_alpha_check (cv_snd cv_token_check) (cv_snd cv0)) (cv.Num 0)) (cv_eq (cv_fst cv_v) (cv_snd cv_token_check)))) (cv_if (cv_lt (cv.Num 7) cv_token_check) (cv_if (cv_lt (cv.Num 13) cv_token_check) (cv_if (cv_lt (cv.Num 15) cv_token_check) (cv_if (cv_lt (cv.Num 16) cv_token_check) (let cv0 := cv_destAlphaT (cv_fst cv_v); cv_if (cv_ispair cv0) (cv_sub (cv.Num 1) (cv_eq (cv_snd cv0) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Num 0)) (let cv0 := cv_destSymbolT (cv_fst cv_v); cv_if (cv_ispair cv0) (cv_sub (cv.Num 1) (cv_eq (cv_snd cv0) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Num 0))) (cv_if (cv_lt (cv.Num 14) cv_token_check) (let cv0 := cv_destLongidT (cv_fst cv_v); cv_if (cv_ispair cv0) (cv_if (cv_ispair (cv_snd cv0)) (cv_sub (cv.Num 1) (cv_eq (cv_snd (cv_snd cv0)) (cv.Pair (cv.Num 0) (cv.Num 0)))) (cv.Num 0)) (cv.Num 0)) (cv_isLongModidT (cv_fst cv_v)))) (cv_if (cv_lt (cv.Num 11) cv_token_check) (cv_if (cv_lt (cv.Num 12) cv_token_check) (cv_isLongidT (cv_fst cv_v)) (cv_isAlphaSym (cv_fst cv_v))) (cv_isTyvarT (cv_fst cv_v)))) (cv_if (cv_lt (cv.Num 3) cv_token_check) (cv_if (cv_lt (cv.Num 5) cv_token_check) (cv_if (cv_lt (cv.Num 6) cv_token_check) (cv_IS_SOME (cv_destFFIT (cv_fst cv_v))) (cv_isWordT (cv_fst cv_v))) (cv_if (cv_lt (cv.Num 4) cv_token_check) (cv_isCharT (cv_fst cv_v)) (cv_isString (cv_fst cv_v)))) (cv_if (cv_lt (cv.Num 0) cv_token_check) (cv_if (cv_lt (cv.Num 1) cv_token_check) (cv_isInt (cv_fst cv_v)) (cv.Num 0)) (cv.Num 1))))) (cv.Num 0)

/- HOL4: ∀cv_tm cv_v.
    cv_eval_tok_map cv_tm cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair cv_tm)
         (cv$Pair
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv_snd cv_tm) (cv_snd cv_v))
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 0) (cv_fst cv_v)) (cv_snd cv_v))) (cv$Num 0))))
            (cv$Num 0))
         (cv_if (cv_lt (cv$Num 0) cv_tm) (cv$Num 0)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 0) (cv_fst cv_v)) (cv_snd cv_v))) (cv$Num 0))))
      (cv$Num 0) -/
def cv_eval_tok_map (cv_tm cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_if (cv_ispair cv_tm) (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv_snd cv_tm) (cv_snd cv_v)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 0) (cv_fst cv_v)) (cv_snd cv_v))) (cv.Num 0)))) (cv.Num 0)) (cv_if (cv_lt (cv.Num 0) cv_tm) (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 0) (cv_fst cv_v)) (cv_snd cv_v))) (cv.Num 0)))) (cv.Num 0)

/- HOL4: ∀cv_anyE cv_tokF cv_tokE cv_notF cv_s.
    cv_corestep_fo_body cv_anyE cv_tokF cv_tokE cv_notF cv_s =
    cv_if (cv_ispair cv_s)
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_s))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_s)) (cv$Pair (cv$Num 2) (cv_snd cv_s))
            (cv_if (cv_ispair (cv_fst (cv_snd cv_s)))
               (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_fst (cv_snd cv_s))))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_fst (cv_snd cv_s))))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_fst (cv_snd cv_s))))
                        (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_fst (cv_snd cv_s))))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                          (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                                      (cv$Pair (cv$Num 12)
                                                         (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                                                            (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))))))
                                                (cv$Pair (cv$Num 11) (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))))))))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv_snd (cv_fst (cv_snd cv_s)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                       (cv$Pair (cv_poplistval (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                             (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv_snd (cv_fst (cv_snd cv_s)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                       (cv$Pair (cv_poplistval (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv$Num 0))))))))
                        (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_fst (cv_snd cv_s))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                       (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))))
                                 (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))))
                     (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_fst (cv_snd cv_s))))
                        (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_fst (cv_snd cv_s))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))
                              (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                             (cv$Pair
                                                (cv_merge_err_option (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair
                                                         (cv_fst
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                                                         (cv_snd
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))
                                                (cv$Pair
                                                   (cv$Pair
                                                      (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                                                      (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))
                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))))
                                 (cv$Num 0))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                          (cv$Pair
                                             (cv_merge_err_option (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))) (cv$Num 0)))))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                                 (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv_snd (cv_fst (cv_snd cv_s)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                                   (cv$Pair
                                                      (cv$Pair
                                                         (cv_fst
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                                                         (cv_snd
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))
                                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))))
                                    (cv$Num 0))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv_snd (cv_fst (cv_snd cv_s)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))
                                                   (cv$Num 0))))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv_snd (cv_fst (cv_snd cv_s)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv$Num 0))))))))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                    (cv$Pair
                                       (cv_merge_err_option (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                                                (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))))))
                                       (cv$Pair
                                          (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                                             (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv_s))))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv_s))))
                        (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd cv_s))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv_snd (cv_fst (cv_snd cv_s)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                             (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv_snd (cv_fst (cv_snd cv_s)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv$Num 0)))))))
                           (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))
                              (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))
                                 (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))))
                                    (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                                (cv$Pair
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 1)
                                                         (cv_eval_binary (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                                                            (cv_snd
                                                               (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))))
                                                            (cv_snd (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))))
                                                      (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))))
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))) (cv$Num 3))
                                    (cv$Num 3)) (cv$Num 3)) (cv$Num 3)))
                        (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))
                           (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv_snd (cv_fst (cv_snd cv_s)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                       (cv$Pair
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv_eval_combine
                                                   (cv$Pair (cv$Num 1)
                                                      (cv_snd (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))))))
                                             (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                             (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))) (cv$Num 3))
                           (cv$Num 3)))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd cv_s))))
                        (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv_s))))
                           (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))
                              (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv_snd (cv_fst (cv_snd cv_s)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                          (cv$Pair
                                             (cv$Pair
                                                (cv$Pair (cv$Num 1)
                                                   (cv_eval_combine
                                                      (cv$Pair (cv$Num 0)
                                                         (cv_snd (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))))))
                                                (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))) (cv$Num 3))
                              (cv$Num 3))
                           (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))
                              (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                          (cv$Pair
                                             (cv$Pair
                                                (cv$Pair (cv$Num 1)
                                                   (cv_eval_unary (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                                                      (cv_snd (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))))
                                                (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))) (cv$Num 3))
                              (cv$Num 3)))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                       (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))))
                                             (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))))))))))))))
               (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_s)))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))
                     (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                                 (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))) (cv$Num 0))
                     (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))
                        (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                                    (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))) (cv$Num 0))
                        (cv$Num 3)))
                  (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))
                     (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                 (cv$Pair (cv_snd (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))) (cv$Num 3)) (cv$Num 3)))))
         (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv_s))))
            (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_fst (cv_snd cv_s))))
               (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_fst (cv_snd cv_s))))
                  (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_fst (cv_snd cv_s))))
                     (let
                        cv0 = cv$Pair (cv_sloc_pexec (cv_fst (cv_snd (cv_snd cv_s)))) (cv_snd (cv_fst (cv_snd cv_s)))
                      in
                        cv$Pair (cv$Num 1)
                          (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                   (cv$Pair
                                      (cv_merge_err_option (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                         (cv$Pair (cv$Num 1) cv0))
                                      (cv$Pair cv0 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                                         (cv$Pair (cv$Num 6)
                                                            (cv$Pair (cv_sloc_pexec (cv_fst (cv_snd (cv_snd cv_s))))
                                                               (cv$Pair cv_notF
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))))))
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                                      (cv$Pair
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 1) (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))))
                                                            (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))
                                                         (cv$Pair (cv$Num 5)
                                                            (cv_fst
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))))))))))))
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv_snd (cv_fst (cv_snd cv_s)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                           (cv$Pair (cv$Pair (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                             (cv$Pair (cv$Num 12)
                                                (cv$Pair (cv_snd (cv_fst (cv_snd cv_s)))
                                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))
                                       (cv$Pair (cv$Num 11)
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))))))))
               (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd cv_s))))
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 2)
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 5)
                                                            (cv$Pair (cv$Num 3)
                                                               (cv_fst
                                                                  (cv_snd
                                                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))
                                                         (cv$Pair (cv$Num 7)
                                                            (cv_snd
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))))))))))))
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))))
                                                            (cv_fst
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))
                                                      (cv$Pair (cv$Num 8)
                                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                                            (cv$Pair (cv$Num 9)
                                                               (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                                                     (cv_snd
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))))))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))))))))
            (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv_s))))
               (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv_s))))
                  (let
                     cv0 = cv_nt_rule_fo (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                   in
                     cv_if (cv_ispair cv0)
                       (cv$Pair (cv$Num 0)
                          (cv$Pair (cv_snd cv0)
                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))
                                         (cv$Pair
                                            (cv$Pair (cv$Num 1)
                                               (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))
                                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))))))
                       (cv$Num 3))
                  (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_s))))
                     (cv_if
                        (cv_eval_token_check (cv_fst (cv_snd (cv_fst (cv_snd cv_s))))
                           (cv_fst (cv_fst (cv_snd (cv_snd cv_s)))))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                              (cv$Pair (cv_snd (cv_fst (cv_snd (cv_snd cv_s))))
                                 (cv$Pair
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv_eval_tok_map (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))
                                             (cv_fst (cv_fst (cv_snd (cv_snd cv_s))))))
                                       (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                       (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))
                        (let
                           cv0 = cv$Pair (cv_sloc_pexec (cv_fst (cv_snd (cv_snd cv_s)))) cv_tokF
                         in
                           cv$Pair (cv$Num 1)
                             (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                      (cv$Pair
                                         (cv_merge_err_option (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                            (cv$Pair (cv$Num 1) cv0))
                                         (cv$Pair cv0 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))))
                     (let
                        cv0 = cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1)) cv_tokE
                      in
                        cv$Pair (cv$Num 1)
                          (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                   (cv$Pair
                                      (cv_merge_err_option (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                         (cv$Pair (cv$Num 1) cv0))
                                      (cv$Pair cv0 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))))))
               (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd cv_s))))
                  (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_s))))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                           (cv$Pair (cv_snd (cv_fst (cv_snd (cv_snd cv_s))))
                              (cv$Pair
                                 (cv$Pair
                                    (cv$Pair (cv$Num 1)
                                       (cv_eval_tok_map (cv_snd (cv_fst (cv_snd cv_s)))
                                          (cv_fst (cv_fst (cv_snd (cv_snd cv_s))))))
                                    (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))
                     (let
                        cv0 = cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1)) cv_anyE
                      in
                        cv$Pair (cv$Num 1)
                          (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))
                                   (cv$Pair
                                      (cv_merge_err_option (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                         (cv$Pair (cv$Num 1) cv0))
                                      (cv$Pair cv0 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))))
                  (cv_if (cv_ispair (cv_fst (cv_snd cv_s)))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_s)))
                              (cv$Pair
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd cv_s))))
                                    (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))) (cv$Num 0))))))
      (cv$Num 3) -/
def cv_corestep_fo_body (cv_anyE cv_tokF cv_tokE cv_notF cv_s : cv) : cv :=
  cv_if (cv_ispair cv_s) (cv_if (cv_lt (cv.Num 0) (cv_fst cv_s)) (cv_if (cv_lt (cv.Num 1) (cv_fst cv_s)) (cv.Pair (cv.Num 2) (cv_snd cv_s)) (cv_if (cv_ispair (cv_fst (cv_snd cv_s))) (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_fst (cv_snd cv_s)))) (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_fst (cv_snd cv_s)))) (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_fst (cv_snd cv_s)))) (cv_if (cv_lt (cv.Num 11) (cv_fst (cv_fst (cv_snd cv_s)))) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv.Pair (cv.Num 10) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv.Num 12) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))) (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))))))) (cv.Pair (cv.Num 11) (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))))))))))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_fst (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_poplistval (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_fst (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_poplistval (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Num 0)))))))) (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_fst (cv_snd cv_s)))) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))) (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_fst (cv_snd cv_s)))) (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_fst (cv_snd cv_s)))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))) (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_merge_err_option (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))) (cv.Pair (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))) (cv.Num 0)) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_merge_err_option (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Num 0))))))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_fst (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))))) (cv.Num 0)) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_fst (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Num 0)))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_fst (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Num 0)))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_merge_err_option (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))) (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))))))) (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))) (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))))) (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv_s)))) (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv_s)))) (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd cv_s)))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_fst (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_fst (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Num 0))))))) (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))) (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))) (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))) (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv.Pair (cv.Pair (cv.Num 1) (cv_eval_binary (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))) (cv_snd (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))) (cv_snd (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))))) (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))) (cv.Num 3)) (cv.Num 3)) (cv.Num 3)) (cv.Num 3))) (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))) (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_fst (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv.Pair (cv.Pair (cv.Num 1) (cv_eval_combine (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))))) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))) (cv.Num 3)) (cv.Num 3))) (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd cv_s)))) (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv_s)))) (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))) (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_fst (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv.Pair (cv.Pair (cv.Num 1) (cv_eval_combine (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))))))) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))) (cv.Num 3)) (cv.Num 3)) (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))) (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv.Pair (cv.Pair (cv.Num 1) (cv_eval_unary (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))) (cv_snd (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))))) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))) (cv.Num 3)) (cv.Num 3))) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))) (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))))))))))))) (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_s))) (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))) (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))) (cv.Num 0)) (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))) (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))) (cv.Num 0)) (cv.Num 3))) (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))) (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_snd (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))) (cv.Num 3)) (cv.Num 3))))) (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv_s)))) (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_fst (cv_snd cv_s)))) (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_fst (cv_snd cv_s)))) (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_fst (cv_snd cv_s)))) (let cv0 := cv.Pair (cv_sloc_pexec (cv_fst (cv_snd (cv_snd cv_s)))) (cv_snd (cv_fst (cv_snd cv_s))); cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_merge_err_option (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv.Num 1) cv0)) (cv.Pair cv0 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Pair (cv.Pair (cv.Num 10) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv.Num 9) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv.Num 6) (cv.Pair (cv_sloc_pexec (cv_fst (cv_snd (cv_snd cv_s)))) (cv.Pair cv_notF (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))))))) (cv.Pair (cv.Num 10) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv.Num 9) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))) (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv.Num 5) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))))))))))))) (cv.Pair (cv.Num 0) (cv.Pair (cv_snd (cv_fst (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv.Pair (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Pair (cv.Pair (cv.Num 10) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv.Num 12) (cv.Pair (cv_snd (cv_fst (cv_snd cv_s))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))) (cv.Pair (cv.Num 11) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))))))) (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd cv_s)))) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Pair (cv.Pair (cv.Num 2) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))) (cv.Pair (cv.Num 9) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv.Num 0) (cv.Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))) (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))) (cv.Pair (cv.Num 7) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))))))))))))) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Pair (cv.Pair (cv.Num 10) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))) (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_s))))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))) (cv.Pair (cv.Num 8) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv.Num 9) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))))))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))))))) (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv_s)))) (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv_s)))) (let cv0 := cv_nt_rule_fo (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))); cv_if (cv_ispair cv0) (cv.Pair (cv.Num 0) (cv.Pair (cv_snd cv0) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))) (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))))) (cv.Num 3)) (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_s)))) (cv_if (cv_eval_token_check (cv_fst (cv_snd (cv_fst (cv_snd cv_s)))) (cv_fst (cv_fst (cv_snd (cv_snd cv_s))))) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv.Pair (cv_snd (cv_fst (cv_snd (cv_snd cv_s)))) (cv.Pair (cv.Pair (cv.Pair (cv.Num 1) (cv_eval_tok_map (cv_snd (cv_snd (cv_fst (cv_snd cv_s)))) (cv_fst (cv_fst (cv_snd (cv_snd cv_s)))))) (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))) (let cv0 := cv.Pair (cv_sloc_pexec (cv_fst (cv_snd (cv_snd cv_s)))) cv_tokF; cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_merge_err_option (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv.Num 1) cv0)) (cv.Pair cv0 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))))) (let cv0 := cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) cv_tokE; cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_merge_err_option (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv.Num 1) cv0)) (cv.Pair cv0 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s)))))))))))))) (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd cv_s)))) (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_s)))) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv.Pair (cv_snd (cv_fst (cv_snd (cv_snd cv_s)))) (cv.Pair (cv.Pair (cv.Pair (cv.Num 1) (cv_eval_tok_map (cv_snd (cv_fst (cv_snd cv_s))) (cv_fst (cv_fst (cv_snd (cv_snd cv_s)))))) (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))) (let cv0 := cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) cv_anyE; cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_s)))) (cv.Pair (cv_merge_err_option (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv.Num 1) cv0)) (cv.Pair cv0 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))))) (cv_if (cv_ispair (cv_fst (cv_snd cv_s))) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))) (cv.Pair (cv_fst (cv_snd (cv_snd cv_s))) (cv.Pair (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd cv_s)))) (cv_fst (cv_snd (cv_snd (cv_snd cv_s))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_s))))))))))) (cv.Num 0)))))) (cv.Num 3)

/- HOL4: ∀cv_v cv_anyE cv_tokF cv_tokE cv_notF cv_st.
    cv_run_peg_fo cv_v cv_anyE cv_tokF cv_tokE cv_notF cv_st =
    cv_if (cv_lt (cv$Num 0) cv_v)
      (let
         cv0 = cv_sub cv_v (cv$Num 1)
       in
         cv_if (cv_ispair cv_st)
           (cv_if (cv_lt (cv$Num 0) (cv_fst cv_st))
              (cv_if (cv_lt (cv$Num 1) (cv_fst cv_st)) (cv$Pair (cv$Num 2) (cv_snd cv_st))
                 (cv_run_peg_fo cv0 cv_anyE cv_tokF cv_tokE cv_notF
                    (cv_corestep_fo_body cv_anyE cv_tokF cv_tokE cv_notF
                       (cv$Pair (cv$Num 1)
                          (cv$Pair (cv_fst (cv_snd cv_st))
                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_st)))
                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_st))))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_st)))))
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_st)))))))))))))
              (cv_run_peg_fo cv0 cv_anyE cv_tokF cv_tokE cv_notF
                 (cv_corestep_fo_body cv_anyE cv_tokF cv_tokE cv_notF
                    (cv$Pair (cv$Num 0)
                       (cv$Pair (cv_fst (cv_snd cv_st))
                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_st)))
                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_st))))
                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_st)))))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_st))))))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_st)))))))
                                         (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_st)))))))))))))))))
           (cv$Num 3)) (cv$Num 3) -/
def cv_run_peg_fo (cv_v cv_anyE cv_tokF cv_tokE cv_notF cv_st : cv) : cv :=
  if h : c2b (cv_lt (cv.Num 0) cv_v) then
    (let cv0 := cv_sub cv_v (cv.Num 1); cv_if (cv_ispair cv_st) (cv_if (cv_lt (cv.Num 0) (cv_fst cv_st)) (cv_if (cv_lt (cv.Num 1) (cv_fst cv_st)) (cv.Pair (cv.Num 2) (cv_snd cv_st)) (cv_run_peg_fo cv0 cv_anyE cv_tokF cv_tokE cv_notF (cv_corestep_fo_body cv_anyE cv_tokF cv_tokE cv_notF (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_st)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_st))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_st)))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_st))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_st))))))))))))) (cv_run_peg_fo cv0 cv_anyE cv_tokF cv_tokE cv_notF (cv_corestep_fo_body cv_anyE cv_tokF cv_tokE cv_notF (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_st)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_st))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_st)))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_st))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_st)))))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_st))))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_st))))))))))))))))) (cv.Num 3))
  else (cv.Num 3)
termination_by c2n cv_v
decreasing_by all_goals exact HOL.Aux.cv_pred_lt h

/- HOL4: ∀cv_fuel cv_e cv_i cv_r cv_eo cv_errs cv_k cv_fk.
    cv_peg_exec_fuel_fo cv_fuel cv_e cv_i cv_r cv_eo cv_errs cv_k cv_fk =
    cv_run_peg_fo cv_fuel
      (cv$Pair (cv$Num 68)
         (cv$Pair (cv$Num 105)
            (cv$Pair (cv$Num 100)
               (cv$Pair (cv$Num 110)
                  (cv$Pair (cv$Num 39)
                     (cv$Pair (cv$Num 116)
                        (cv$Pair (cv$Num 32)
                           (cv$Pair (cv$Num 101)
                              (cv$Pair (cv$Num 120)
                                 (cv$Pair (cv$Num 112)
                                    (cv$Pair (cv$Num 101)
                                       (cv$Pair (cv$Num 99)
                                          (cv$Pair (cv$Num 116)
                                             (cv$Pair (cv$Num 32)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 110)
                                                      (cv$Pair (cv$Num 32)
                                                         (cv$Pair (cv$Num 69)
                                                            (cv$Pair (cv$Num 79) (cv$Pair (cv$Num 70) (cv$Num 0)))))))))))))))))))))
      (cv$Pair (cv$Num 70)
         (cv$Pair (cv$Num 97)
            (cv$Pair (cv$Num 105)
               (cv$Pair (cv$Num 108)
                  (cv$Pair (cv$Num 101)
                     (cv$Pair (cv$Num 100)
                        (cv$Pair (cv$Num 32)
                           (cv$Pair (cv$Num 116)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 32)
                                    (cv$Pair (cv$Num 115)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 32)
                                                (cv$Pair (cv$Num 101)
                                                   (cv$Pair (cv$Num 120)
                                                      (cv$Pair (cv$Num 112)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 99)
                                                               (cv$Pair (cv$Num 116)
                                                                  (cv$Pair (cv$Num 101)
                                                                     (cv$Pair (cv$Num 100)
                                                                        (cv$Pair (cv$Num 32)
                                                                           (cv$Pair (cv$Num 116)
                                                                              (cv$Pair (cv$Num 111)
                                                                                 (cv$Pair (cv$Num 107)
                                                                                    (cv$Pair (cv$Num 101)
                                                                                       (cv$Pair (cv$Num 110) (cv$Num 0)))))))))))))))))))))))))))))
      (cv$Pair (cv$Num 70)
         (cv$Pair (cv$Num 97)
            (cv$Pair (cv$Num 105)
               (cv$Pair (cv$Num 108)
                  (cv$Pair (cv$Num 101)
                     (cv$Pair (cv$Num 100)
                        (cv$Pair (cv$Num 32)
                           (cv$Pair (cv$Num 116)
                              (cv$Pair (cv$Num 111)
                                 (cv$Pair (cv$Num 32)
                                    (cv$Pair (cv$Num 115)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 32)
                                                (cv$Pair (cv$Num 101)
                                                   (cv$Pair (cv$Num 120)
                                                      (cv$Pair (cv$Num 112)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 99)
                                                               (cv$Pair (cv$Num 116)
                                                                  (cv$Pair (cv$Num 101)
                                                                     (cv$Pair (cv$Num 100)
                                                                        (cv$Pair (cv$Num 32)
                                                                           (cv$Pair (cv$Num 116)
                                                                              (cv$Pair (cv$Num 111)
                                                                                 (cv$Pair (cv$Num 107)
                                                                                    (cv$Pair (cv$Num 101)
                                                                                       (cv$Pair (cv$Num 110)
                                                                                          (cv$Pair (cv$Num 59)
                                                                                             (cv$Pair (cv$Num 32)
                                                                                                (cv$Pair (cv$Num 115)
                                                                                                   (cv$Pair (cv$Num 97)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 119)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 32)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  69)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     79)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        70)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           32)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              105)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 110)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    115)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       116)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          101)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             97)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                100)
                                                                                                                                             (cv$Num
                                                                                                                                                0))))))))))))))))))))))))))))))))))))))))))))))
      (cv$Pair (cv$Num 78)
         (cv$Pair (cv$Num 111)
            (cv$Pair (cv$Num 116)
               (cv$Pair (cv$Num 32)
                  (cv$Pair (cv$Num 99)
                     (cv$Pair (cv$Num 111)
                        (cv$Pair (cv$Num 109)
                           (cv$Pair (cv$Num 98)
                              (cv$Pair (cv$Num 105)
                                 (cv$Pair (cv$Num 110)
                                    (cv$Pair (cv$Num 97)
                                       (cv$Pair (cv$Num 116)
                                          (cv$Pair (cv$Num 111)
                                             (cv$Pair (cv$Num 114)
                                                (cv$Pair (cv$Num 32)
                                                   (cv$Pair (cv$Num 102)
                                                      (cv$Pair (cv$Num 97)
                                                         (cv$Pair (cv$Num 105)
                                                            (cv$Pair (cv$Num 108)
                                                               (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 100) (cv$Num 0))))))))))))))))))))))
      (cv$Pair (cv$Num 0)
         (cv$Pair cv_e (cv$Pair cv_i (cv$Pair cv_r (cv$Pair cv_eo (cv$Pair cv_errs (cv$Pair cv_k cv_fk))))))) -/
def cv_peg_exec_fuel_fo (cv_fuel cv_e cv_i cv_r cv_eo cv_errs cv_k cv_fk : cv) : cv :=
  cv_run_peg_fo cv_fuel (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 39) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 120) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 79) (cv.Pair (cv.Num 70) (cv.Num 0))))))))))))))))))))) (cv.Pair (cv.Num 70) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 120) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 107) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 110) (cv.Num 0))))))))))))))))))))))))))))) (cv.Pair (cv.Num 70) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 120) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 107) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 59) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 119) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 79) (cv.Pair (cv.Num 70) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 100) (cv.Num 0)))))))))))))))))))))))))))))))))))))))))))))) (cv.Pair (cv.Num 78) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 98) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 100) (cv.Num 0)))))))))))))))))))))) (cv.Pair (cv.Num 0) (cv.Pair cv_e (cv.Pair cv_i (cv.Pair cv_r (cv.Pair cv_eo (cv.Pair cv_errs (cv.Pair cv_k cv_fk)))))))

/- HOL4: ∀cv_fuel cv_i.
    cv_peg_exec_core_fuel cv_fuel cv_i =
    cv_peg_exec_fuel_fo cv_fuel (cv$Pair (cv$Num 3) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 12)) (cv$Num 0))) cv_i
      (cv$Num 0) (cv$Num 0) (cv$Num 0) (cv$Num 13) (cv$Num 14) -/
def cv_peg_exec_core_fuel (cv_fuel cv_i : cv) : cv :=
  cv_peg_exec_fuel_fo cv_fuel (cv.Pair (cv.Num 3) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 12)) (cv.Num 0))) cv_i (cv.Num 0) (cv.Num 0) (cv.Num 0) (cv.Num 13) (cv.Num 14)


/- HOL4: (∀v f. sem_u_CASE SemU_id v f = v) ∧ ∀a0 v f. sem_u_CASE (SemU_bindNT a0) v f = f a0 -/
abbrev sem_u_CASE {α : Type} (x : sem_u) :=
  @sem_u.casesOn (fun _ => α) x

/- HOL4: (∀v v0 v1 f v2 v3 v4 v5 f0. sem_b_CASE SemB_first v v0 v1 f v2 v3 v4 v5 f0 = v) ∧
  (∀v v0 v1 f v2 v3 v4 v5 f0. sem_b_CASE SemB_second v v0 v1 f v2 v3 v4 v5 f0 = v0) ∧
  (∀v v0 v1 f v2 v3 v4 v5 f0. sem_b_CASE SemB_append v v0 v1 f v2 v3 v4 v5 f0 = v1) ∧
  (∀a0 v v0 v1 f v2 v3 v4 v5 f0. sem_b_CASE (SemB_mklinfix a0) v v0 v1 f v2 v3 v4 v5 f0 = f a0) ∧
  (∀v v0 v1 f v2 v3 v4 v5 f0. sem_b_CASE SemB_foldl_Eapp v v0 v1 f v2 v3 v4 v5 f0 = v2) ∧
  (∀v v0 v1 f v2 v3 v4 v5 f0. sem_b_CASE SemB_foldl_DType v v0 v1 f v2 v3 v4 v5 f0 = v3) ∧
  (∀v v0 v1 f v2 v3 v4 v5 f0. sem_b_CASE SemB_papp_ctor_rpt v v0 v1 f v2 v3 v4 v5 f0 = v4) ∧
  (∀v v0 v1 f v2 v3 v4 v5 f0. sem_b_CASE SemB_ebase_paren_apply v v0 v1 f v2 v3 v4 v5 f0 = v5) ∧
  ∀a0 v v0 v1 f v2 v3 v4 v5 f0. sem_b_CASE (SemB_bindNT0 a0) v v0 v1 f v2 v3 v4 v5 f0 = f0 a0 -/
abbrev sem_b_CASE {α : Type} (x : sem_b) :=
  @sem_b.casesOn (fun _ => α) x

/- HOL4: ∀x v0 v1 v2.
    (case x of TokenAlpha_nonempty => v0 | TokenAlpha_upper_initial => v1 | TokenAlpha_lower_initial_not_reserved => v2) =
    (λm. if m < 1 then v0 else if m = 1 then v1 else v2) (token_alpha_check2num x) -/
abbrev token_alpha_check_CASE {α : Type} (x : token_alpha_check) :=
  @token_alpha_check.casesOn (fun _ => α) x

/- HOL4: ∀x. token_alpha_check_size x = 0 -/
def token_alpha_check_size : token_alpha_check → Nat
  | _ => 0

/- HOL4: token_alpha_check2num TokenAlpha_nonempty = 0 ∧ token_alpha_check2num TokenAlpha_upper_initial = 1 ∧
  token_alpha_check2num TokenAlpha_lower_initial_not_reserved = 2 -/
def token_alpha_check2num : token_alpha_check → Nat
  | .TokenAlpha_nonempty => 0
  | .TokenAlpha_upper_initial => 1
  | .TokenAlpha_lower_initial_not_reserved => 2

/- HOL4: ∀x v0 v1 v2 v3 v4 v5.
    (case x of
       TokenSymbol_nonempty => v0
     | TokenSymbol_valid_mult => v1
     | TokenSymbol_valid_add => v2
     | TokenSymbol_valid_rel => v3
     | TokenSymbol_valid_list => v4
     | TokenSymbol_valid_prefix => v5) =
    (λm.
       if m < 2 then if m = 0 then v0 else v1 else if m < 3 then v2 else if m < 4 then v3 else if m = 4 then v4 else v5)
      (token_symbol_check2num x) -/
abbrev token_symbol_check_CASE {α : Type} (x : token_symbol_check) :=
  @token_symbol_check.casesOn (fun _ => α) x

/- HOL4: ∀x. token_symbol_check_size x = 0 -/
def token_symbol_check_size : token_symbol_check → Nat
  | _ => 0

/- HOL4: token_symbol_check2num TokenSymbol_nonempty = 0 ∧ token_symbol_check2num TokenSymbol_valid_mult = 1 ∧
  token_symbol_check2num TokenSymbol_valid_add = 2 ∧ token_symbol_check2num TokenSymbol_valid_rel = 3 ∧
  token_symbol_check2num TokenSymbol_valid_list = 4 ∧ token_symbol_check2num TokenSymbol_valid_prefix = 5 -/
def token_symbol_check2num : token_symbol_check → Nat
  | .TokenSymbol_nonempty => 0
  | .TokenSymbol_valid_mult => 1
  | .TokenSymbol_valid_add => 2
  | .TokenSymbol_valid_rel => 3
  | .TokenSymbol_valid_list => 4
  | .TokenSymbol_valid_prefix => 5

/- HOL4: ∀x v0 v1 v2.
    (case x of
       TokenLongid_tail_nonempty => v0
     | TokenLongid_tail_nonempty_head_alpha_not_upper => v1
     | TokenLongid_ctor_upper_initial => v2) =
    (λm. if m < 1 then v0 else if m = 1 then v1 else v2) (token_longid_check2num x) -/
abbrev token_longid_check_CASE {α : Type} (x : token_longid_check) :=
  @token_longid_check.casesOn (fun _ => α) x

/- HOL4: ∀x. token_longid_check_size x = 0 -/
def token_longid_check_size : token_longid_check → Nat
  | _ => 0

/- HOL4: token_longid_check2num TokenLongid_tail_nonempty = 0 ∧
  token_longid_check2num TokenLongid_tail_nonempty_head_alpha_not_upper = 1 ∧
  token_longid_check2num TokenLongid_ctor_upper_initial = 2 -/
def token_longid_check2num : token_longid_check → Nat
  | .TokenLongid_tail_nonempty => 0
  | .TokenLongid_tail_nonempty_head_alpha_not_upper => 1
  | .TokenLongid_ctor_upper_initial => 2

/- HOL4: (∀v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE TokenCheck_always v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = v) ∧
  (∀v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE TokenCheck_never v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = v0) ∧
  (∀a0 v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE (TokenCheck_eq a0) v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = f a0) ∧
  (∀v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE TokenCheck_isInt v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = v1) ∧
  (∀v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE TokenCheck_isString v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = v2) ∧
  (∀v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE TokenCheck_isChar v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = v3) ∧
  (∀v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE TokenCheck_isWord v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = v4) ∧
  (∀v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE TokenCheck_isFFI v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = v5) ∧
  (∀a0 v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE (TokenCheck_alpha a0) v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = f0 a0) ∧
  (∀a0 v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE (TokenCheck_symbol a0) v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = f1 a0) ∧
  (∀a0 v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE (TokenCheck_longid a0) v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = f2 a0) ∧
  (∀v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE TokenCheck_isTyvarT v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = v6) ∧
  (∀v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE TokenCheck_isAlphaSym v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = v7) ∧
  (∀v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE TokenCheck_isLongidT v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = v8) ∧
  (∀v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE TokenCheck_isLongModidT v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = v9) ∧
  (∀v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE TokenCheck_opid_longid_nonempty v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = v10) ∧
  (∀v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
     token_check_CASE TokenCheck_opid_symbol_nonempty v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = v11) ∧
  ∀v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12.
    token_check_CASE TokenCheck_opid_alpha_nonempty v v0 f v1 v2 v3 v4 v5 f0 f1 f2 v6 v7 v8 v9 v10 v11 v12 = v12 -/
abbrev token_check_CASE {α : Type} (x : token_check) :=
  @token_check.casesOn (fun _ => α) x

/- HOL4: (∀v v0 f. tok_map_CASE TokenMap_mktokLf v v0 f = v) ∧ (∀v v0 f. tok_map_CASE TokenMap_empty_list v v0 f = v0) ∧
  ∀a0 v v0 f. tok_map_CASE (TokenMap_bindNT a0) v v0 f = f a0 -/
abbrev tok_map_CASE {α : Type} (x : tok_map) :=
  @tok_map.casesOn (fun _ => α) x

/- HOL4: (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7. pegsym_fo_CASE (Empty_fo a0) f f0 f1 f2 f3 f4 f5 f6 f7 = f a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7. pegsym_fo_CASE (Any_fo a0) f f0 f1 f2 f3 f4 f5 f6 f7 = f0 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7. pegsym_fo_CASE (Tok_fo a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 = f1 a0 a1) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7. pegsym_fo_CASE (Nt_fo a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 = f2 a0 a1) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6 f7. pegsym_fo_CASE (Seq_fo a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 f7 = f3 a0 a1 a2) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7. pegsym_fo_CASE (Choice_fo a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 = f4 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7. pegsym_fo_CASE (Rpt_fo a0) f f0 f1 f2 f3 f4 f5 f6 f7 = f5 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7. pegsym_fo_CASE (Not_fo a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 = f6 a0 a1) ∧
  ∀a0 f f0 f1 f2 f3 f4 f5 f6 f7. pegsym_fo_CASE (Error_fo a0) f f0 f1 f2 f3 f4 f5 f6 f7 = f7 a0 -/
abbrev pegsym_fo_CASE {α : Type} (x : pegsym_fo) :=
  @pegsym_fo.casesOn (fun _ => α) x

/- HOL4: (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0.
     kont_fo_CASE (Ksym_fo a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0 = f a0 a1 a2) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0.
     kont_fo_CASE (App1_plain_fo a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0 = f0 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0.
     kont_fo_CASE (App1_cl_fo a0) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0 = f1 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0.
     kont_fo_CASE (App1_cr_fo a0) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0 = f2 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0.
     kont_fo_CASE (App2_fo a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0 = f3 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0.
     kont_fo_CASE (DropErr_fo a0) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0 = f4 a0) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0.
     kont_fo_CASE (AddErr_fo a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0 = f5 a0 a1 a2) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0.
     kont_fo_CASE (CmpErrs_fo a0) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0 = f6 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0.
     kont_fo_CASE (CmpEO_fo a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0 = f7 a0 a1) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0.
     kont_fo_CASE (ReturnTo_fo a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0 = f8 a0 a1 a2) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0.
     kont_fo_CASE (RestoreEO_fo a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0 = f9 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0.
     kont_fo_CASE (Poplist_fo a0) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0 = f10 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0.
     kont_fo_CASE (Listsym_fo a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0 = f11 a0 a1) ∧
  (∀f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0. kont_fo_CASE Done_fo f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0 = v) ∧
  ∀f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0.
    kont_fo_CASE Failed_fo f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 v v0 = v0 -/
abbrev kont_fo_CASE {α : Type} (x : kont_fo) :=
  @kont_fo.casesOn (fun _ => α) x

/- HOL4: (∀a0 a1 a2 a3 a4 a5 a6 f f0 f1 v. evalcase_fo_CASE (EV_fo a0 a1 a2 a3 a4 a5 a6) f f0 f1 v = f a0 a1 a2 a3 a4 a5 a6) ∧
  (∀a0 a1 a2 a3 a4 f f0 f1 v. evalcase_fo_CASE (AP_fo a0 a1 a2 a3 a4) f f0 f1 v = f0 a0 a1 a2 a3 a4) ∧
  (∀a0 f f0 f1 v. evalcase_fo_CASE (Result_fo a0) f f0 f1 v = f1 a0) ∧
  ∀f f0 f1 v. evalcase_fo_CASE Looped_fo f f0 f1 v = v -/
abbrev evalcase_fo_CASE {α : Type} (x : evalcase_fo) :=
  @evalcase_fo.casesOn (fun _ => α) x

/- HOL4: ∀a0 a1 a2 a3 a4 f. peg_fo_CASE (peg_fo a0 a1 a2 a3 a4) f = f a0 a1 a2 a3 a4 -/
abbrev peg_fo_CASE {α : Type} (x : peg_fo) :=
  @peg_fo.casesOn (fun _ => α) x

/- HOL4: ∀f p l l0 l1 l2. peg_fo p l l0 l1 l2 with start updated_by f = peg_fo (f p) l l0 l1 l2 -/
def peg_fo.start_fupd (g : (pegsym_fo) → (pegsym_fo)) (x : peg_fo) :=
  {x with start := g x.start}

/- HOL4: ∀f p l l0 l1 l2. peg_fo p l l0 l1 l2 with anyEOF updated_by f = peg_fo p (f l) l0 l1 l2 -/
def peg_fo.anyEOF_fupd (g : (string) → (string)) (x : peg_fo) :=
  {x with anyEOF := g x.anyEOF}

/- HOL4: ∀f p l l0 l1 l2. peg_fo p l l0 l1 l2 with tokFALSE updated_by f = peg_fo p l (f l0) l1 l2 -/
def peg_fo.tokFALSE_fupd (g : (string) → (string)) (x : peg_fo) :=
  {x with tokFALSE := g x.tokFALSE}

/- HOL4: ∀f p l l0 l1 l2. peg_fo p l l0 l1 l2 with tokEOF updated_by f = peg_fo p l l0 (f l1) l2 -/
def peg_fo.tokEOF_fupd (g : (string) → (string)) (x : peg_fo) :=
  {x with tokEOF := g x.tokEOF}

/- HOL4: ∀f p l l0 l1 l2. peg_fo p l l0 l1 l2 with notFAIL updated_by f = peg_fo p l l0 l1 (f l2) -/
def peg_fo.notFAIL_fupd (g : (string) → (string)) (x : peg_fo) :=
  {x with notFAIL := g x.notFAIL}

/- HOL4: token_check_size TokenCheck_always = 0 ∧ token_check_size TokenCheck_never = 0 ∧
  (∀a0. token_check_size (TokenCheck_eq a0) = 1 + token_size a0) ∧ token_check_size TokenCheck_isInt = 0 ∧
  token_check_size TokenCheck_isString = 0 ∧ token_check_size TokenCheck_isChar = 0 ∧
  token_check_size TokenCheck_isWord = 0 ∧ token_check_size TokenCheck_isFFI = 0 ∧
  (∀a0. token_check_size (TokenCheck_alpha a0) = 1 + token_alpha_check_size a0) ∧
  (∀a0. token_check_size (TokenCheck_symbol a0) = 1 + token_symbol_check_size a0) ∧
  (∀a0. token_check_size (TokenCheck_longid a0) = 1 + token_longid_check_size a0) ∧
  token_check_size TokenCheck_isTyvarT = 0 ∧ token_check_size TokenCheck_isAlphaSym = 0 ∧
  token_check_size TokenCheck_isLongidT = 0 ∧ token_check_size TokenCheck_isLongModidT = 0 ∧
  token_check_size TokenCheck_opid_longid_nonempty = 0 ∧ token_check_size TokenCheck_opid_symbol_nonempty = 0 ∧
  token_check_size TokenCheck_opid_alpha_nonempty = 0 -/
def token_check_size : token_check → Nat
  | .TokenCheck_always => 0
  | .TokenCheck_never => 0
  | .TokenCheck_eq a0 => 1 + token_size a0
  | .TokenCheck_isInt => 0
  | .TokenCheck_isString => 0
  | .TokenCheck_isChar => 0
  | .TokenCheck_isWord => 0
  | .TokenCheck_isFFI => 0
  | .TokenCheck_alpha a0 => 1 + token_alpha_check_size a0
  | .TokenCheck_symbol a0 => 1 + token_symbol_check_size a0
  | .TokenCheck_longid a0 => 1 + token_longid_check_size a0
  | .TokenCheck_isTyvarT => 0
  | .TokenCheck_isAlphaSym => 0
  | .TokenCheck_isLongidT => 0
  | .TokenCheck_isLongModidT => 0
  | .TokenCheck_opid_longid_nonempty => 0
  | .TokenCheck_opid_symbol_nonempty => 0
  | .TokenCheck_opid_alpha_nonempty => 0

/- HOL4: tok_map_size TokenMap_mktokLf = 0 ∧ tok_map_size TokenMap_empty_list = 0 ∧
  ∀a0. tok_map_size (TokenMap_bindNT a0) = 1 + full_sum_size MMLnonT_size (λx. x) a0 -/
def tok_map_size : tok_map → Nat
  | .TokenMap_mktokLf => 0
  | .TokenMap_empty_list => 0
  | .TokenMap_bindNT a0 => 1 + full_sum_size MMLnonT_size id a0

/- HOL4: sem_u_size SemU_id = 0 ∧ ∀a0. sem_u_size (SemU_bindNT a0) = 1 + full_sum_size MMLnonT_size (λx. x) a0 -/
def sem_u_size : sem_u → Nat
  | .SemU_id => 0
  | .SemU_bindNT a0 => 1 + full_sum_size MMLnonT_size id a0

/- HOL4: sem_b_size SemB_first = 0 ∧ sem_b_size SemB_second = 0 ∧ sem_b_size SemB_append = 0 ∧
  (∀a0. sem_b_size (SemB_mklinfix a0) = 1 + full_sum_size MMLnonT_size (λx. x) a0) ∧ sem_b_size SemB_foldl_Eapp = 0 ∧
  sem_b_size SemB_foldl_DType = 0 ∧ sem_b_size SemB_papp_ctor_rpt = 0 ∧ sem_b_size SemB_ebase_paren_apply = 0 ∧
  ∀a0. sem_b_size (SemB_bindNT0 a0) = 1 + full_sum_size MMLnonT_size (λx. x) a0 -/
def sem_b_size : sem_b → Nat
  | .SemB_first => 0
  | .SemB_second => 0
  | .SemB_append => 0
  | .SemB_mklinfix a0 => 1 + full_sum_size MMLnonT_size id a0
  | .SemB_foldl_Eapp => 0
  | .SemB_foldl_DType => 0
  | .SemB_papp_ctor_rpt => 0
  | .SemB_ebase_paren_apply => 0
  | .SemB_bindNT0 a0 => 1 + full_sum_size MMLnonT_size id a0

/- HOL4: (∀a0. pegsym_fo_size (Empty_fo a0) = 1 + list_size (parsetree_size token_size MMLnonT_size locs_size) a0) ∧
  (∀a0. pegsym_fo_size (Any_fo a0) = 1 + tok_map_size a0) ∧
  (∀a0 a1. pegsym_fo_size (Tok_fo a0 a1) = 1 + (token_check_size a0 + tok_map_size a1)) ∧
  (∀a0 a1. pegsym_fo_size (Nt_fo a0 a1) = 1 + (full_sum_size MMLnonT_size (λx. x) a0 + sem_u_size a1)) ∧
  (∀a0 a1 a2. pegsym_fo_size (Seq_fo a0 a1 a2) = 1 + (pegsym_fo_size a0 + (pegsym_fo_size a1 + sem_b_size a2))) ∧
  (∀a0 a1. pegsym_fo_size (Choice_fo a0 a1) = 1 + (pegsym_fo_size a0 + pegsym_fo_size a1)) ∧
  (∀a0. pegsym_fo_size (Rpt_fo a0) = 1 + pegsym_fo_size a0) ∧
  (∀a0 a1.
     pegsym_fo_size (Not_fo a0 a1) =
     1 + (pegsym_fo_size a0 + list_size (parsetree_size token_size MMLnonT_size locs_size) a1)) ∧
  ∀a0. pegsym_fo_size (Error_fo a0) = 1 + string_size a0 -/
def pegsym_fo_size : pegsym_fo → Nat
  | .Empty_fo a0 => 1 + list_size (parsetree_size token_size MMLnonT_size locs_size) a0
  | .Any_fo a0 => 1 + tok_map_size a0
  | .Tok_fo a0 a1 => 1 + (token_check_size a0 + tok_map_size a1)
  | .Nt_fo a0 a1 => 1 + (full_sum_size MMLnonT_size id a0 + sem_u_size a1)
  | .Seq_fo a0 a1 a2 => 1 + (pegsym_fo_size a0 + (pegsym_fo_size a1 + sem_b_size a2))
  | .Choice_fo a0 a1 => 1 + (pegsym_fo_size a0 + pegsym_fo_size a1)
  | .Rpt_fo a0 => 1 + pegsym_fo_size a0
  | .Not_fo a0 a1 => 1 + (pegsym_fo_size a0 + list_size (parsetree_size token_size MMLnonT_size locs_size) a1)
  | .Error_fo a0 => 1 + string_size a0

/- HOL4: ∀a0 a1 a2 a3 a4.
    peg_fo_size (peg_fo a0 a1 a2 a3 a4) =
    1 + (pegsym_fo_size a0 + (string_size a1 + (string_size a2 + (string_size a3 + string_size a4)))) -/
def peg_fo_size : peg_fo → Nat
  | ⟨a0,a1,a2,a3,a4⟩ => 1 + (pegsym_fo_size a0 + (string_size a1 + (string_size a2 + (string_size a3 + string_size a4))))

/- HOL4: (∀a0 a1 a2. kont_fo_size (Ksym_fo a0 a1 a2) = 1 + (pegsym_fo_size a0 + (kont_fo_size a1 + kont_fo_size a2))) ∧
  (∀a0 a1. kont_fo_size (App1_plain_fo a0 a1) = 1 + (sem_u_size a0 + kont_fo_size a1)) ∧
  (∀a0. kont_fo_size (App1_cl_fo a0) = 1 + kont_fo_size a0) ∧
  (∀a0. kont_fo_size (App1_cr_fo a0) = 1 + kont_fo_size a0) ∧
  (∀a0 a1. kont_fo_size (App2_fo a0 a1) = 1 + (sem_b_size a0 + kont_fo_size a1)) ∧
  (∀a0. kont_fo_size (DropErr_fo a0) = 1 + kont_fo_size a0) ∧
  (∀a0 a1 a2. kont_fo_size (AddErr_fo a0 a1 a2) = 1 + (locs_size a0 + (string_size a1 + kont_fo_size a2))) ∧
  (∀a0. kont_fo_size (CmpErrs_fo a0) = 1 + kont_fo_size a0) ∧
  (∀a0 a1. kont_fo_size (CmpEO_fo a0 a1) = 1 + (option_size (pair_size locs_size string_size) a0 + kont_fo_size a1)) ∧
  (∀a0 a1 a2.
     kont_fo_size (ReturnTo_fo a0 a1 a2) =
     1 +
     (list_size (pair_size token_size locs_size) a0 +
      (list_size (option_size (list_size (parsetree_size token_size MMLnonT_size locs_size))) a1 + kont_fo_size a2))) ∧
  (∀a0 a1. kont_fo_size (RestoreEO_fo a0 a1) = 1 + (option_size (pair_size locs_size string_size) a0 + kont_fo_size a1)) ∧
  (∀a0. kont_fo_size (Poplist_fo a0) = 1 + kont_fo_size a0) ∧
  (∀a0 a1. kont_fo_size (Listsym_fo a0 a1) = 1 + (pegsym_fo_size a0 + kont_fo_size a1)) ∧ kont_fo_size Done_fo = 0 ∧
  kont_fo_size Failed_fo = 0 -/
def kont_fo_size : kont_fo → Nat
  | .Ksym_fo a0 a1 a2 => 1 + (pegsym_fo_size a0 + (kont_fo_size a1 + kont_fo_size a2))
  | .App1_plain_fo a0 a1 => 1 + (sem_u_size a0 + kont_fo_size a1)
  | .App1_cl_fo a0 => 1 + kont_fo_size a0
  | .App1_cr_fo a0 => 1 + kont_fo_size a0
  | .App2_fo a0 a1 => 1 + (sem_b_size a0 + kont_fo_size a1)
  | .DropErr_fo a0 => 1 + kont_fo_size a0
  | .AddErr_fo a0 a1 a2 => 1 + (locs_size a0 + (string_size a1 + kont_fo_size a2))
  | .CmpErrs_fo a0 => 1 + kont_fo_size a0
  | .CmpEO_fo a0 a1 => 1 + (option_size (pair_size locs_size string_size) a0 + kont_fo_size a1)
  | .ReturnTo_fo a0 a1 a2 => 1 + (list_size (pair_size token_size locs_size) a0 + (list_size (option_size (list_size (parsetree_size token_size MMLnonT_size locs_size))) a1 + kont_fo_size a2))
  | .RestoreEO_fo a0 a1 => 1 + (option_size (pair_size locs_size string_size) a0 + kont_fo_size a1)
  | .Poplist_fo a0 => 1 + kont_fo_size a0
  | .Listsym_fo a0 a1 => 1 + (pegsym_fo_size a0 + kont_fo_size a1)
  | .Done_fo => 0
  | .Failed_fo => 0

/- HOL4: (∀a0 a1 a2 a3 a4 a5 a6.
     evalcase_fo_size (EV_fo a0 a1 a2 a3 a4 a5 a6) =
     1 +
     (pegsym_fo_size a0 +
      (list_size (pair_size token_size locs_size) a1 +
       (list_size (option_size (list_size (parsetree_size token_size MMLnonT_size locs_size))) a2 +
        (option_size (pair_size locs_size string_size) a3 +
         (list_size (pair_size locs_size string_size) a4 + (kont_fo_size a5 + kont_fo_size a6))))))) ∧
  (∀a0 a1 a2 a3 a4.
     evalcase_fo_size (AP_fo a0 a1 a2 a3 a4) =
     1 +
     (kont_fo_size a0 +
      (list_size (pair_size token_size locs_size) a1 +
       (list_size (option_size (list_size (parsetree_size token_size MMLnonT_size locs_size))) a2 +
        (option_size (pair_size locs_size string_size) a3 + list_size (pair_size locs_size string_size) a4))))) ∧
  (∀a0.
     evalcase_fo_size (Result_fo a0) =
     1 +
     pegresult_size (list_size (pair_size token_size locs_size))
       (list_size (parsetree_size token_size MMLnonT_size locs_size)) string_size a0) ∧ evalcase_fo_size Looped_fo = 0 -/
def evalcase_fo_size : evalcase_fo → Nat
  | .EV_fo a0 a1 a2 a3 a4 a5 a6 => 1 + (pegsym_fo_size a0 + (list_size (pair_size token_size locs_size) a1 + (list_size (option_size (list_size (parsetree_size token_size MMLnonT_size locs_size))) a2 + (option_size (pair_size locs_size string_size) a3 + (list_size (pair_size locs_size string_size) a4 + (kont_fo_size a5 + kont_fo_size a6))))))
  | .AP_fo a0 a1 a2 a3 a4 => 1 + (kont_fo_size a0 + (list_size (pair_size token_size locs_size) a1 + (list_size (option_size (list_size (parsetree_size token_size MMLnonT_size locs_size))) a2 + (option_size (pair_size locs_size string_size) a3 + list_size (pair_size locs_size string_size) a4))))
  | .Result_fo a0 => 1 + pegresult_size (list_size (pair_size token_size locs_size)) (list_size (parsetree_size token_size MMLnonT_size locs_size)) string_size a0
  | .Looped_fo => 0

/- HOL4: pegexec_cml_fo$num2token_alpha_check beyond the enumerated range -/
opaque num2token_alpha_check_unspec : Nat → token_alpha_check := fun _ => .TokenAlpha_nonempty

/- HOL4: num2token_alpha_check 0 = TokenAlpha_nonempty ∧
  num2token_alpha_check 1 = TokenAlpha_upper_initial ∧
  num2token_alpha_check 2 = TokenAlpha_lower_initial_not_reserved -/
def num2token_alpha_check : Nat → token_alpha_check
  | 0 => .TokenAlpha_nonempty
  | 1 => .TokenAlpha_upper_initial
  | 2 => .TokenAlpha_lower_initial_not_reserved
  | n => num2token_alpha_check_unspec n

/- HOL4: pegexec_cml_fo$num2token_symbol_check beyond the enumerated range -/
opaque num2token_symbol_check_unspec : Nat → token_symbol_check := fun _ => .TokenSymbol_nonempty

/- HOL4: num2token_symbol_check 0 = TokenSymbol_nonempty ∧
  num2token_symbol_check 1 = TokenSymbol_valid_mult ∧
  num2token_symbol_check 2 = TokenSymbol_valid_add ∧
  num2token_symbol_check 3 = TokenSymbol_valid_rel ∧
  num2token_symbol_check 4 = TokenSymbol_valid_list ∧
  num2token_symbol_check 5 = TokenSymbol_valid_prefix -/
def num2token_symbol_check : Nat → token_symbol_check
  | 0 => .TokenSymbol_nonempty
  | 1 => .TokenSymbol_valid_mult
  | 2 => .TokenSymbol_valid_add
  | 3 => .TokenSymbol_valid_rel
  | 4 => .TokenSymbol_valid_list
  | 5 => .TokenSymbol_valid_prefix
  | n => num2token_symbol_check_unspec n

/- HOL4: pegexec_cml_fo$num2token_longid_check beyond the enumerated range -/
opaque num2token_longid_check_unspec : Nat → token_longid_check := fun _ => .TokenLongid_tail_nonempty

/- HOL4: num2token_longid_check 0 = TokenLongid_tail_nonempty ∧
  num2token_longid_check 1 = TokenLongid_tail_nonempty_head_alpha_not_upper ∧
  num2token_longid_check 2 = TokenLongid_ctor_upper_initial -/
def num2token_longid_check : Nat → token_longid_check
  | 0 => .TokenLongid_tail_nonempty
  | 1 => .TokenLongid_tail_nonempty_head_alpha_not_upper
  | 2 => .TokenLongid_ctor_upper_initial
  | n => num2token_longid_check_unspec n

/- HOL4: pegexec_cml_fo$sem_u_CONS representation type -/
private abbrev sem_u_repr :=
  Unit ⊕
  (NT)

/- HOL4: (∀a. sem_u_ABS (sem_u_REP a) = a) ∧ ∀r. (λx. T) r ⇔ sem_u_REP (sem_u_ABS r) = r -/
opaque sem_u_bij : HOL.Aux.DatatypeBijection sem_u_repr sem_u := {
  abs := fun
    | .inl () => .SemU_id
    | .inr x0 => .SemU_bindNT x0
  rep := fun
    | .SemU_id => .inl ()
    | .SemU_bindNT x0 => .inr x0
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨⟩ | x0 <;> rfl
}

/- HOL4: pegexec_cml_fo$sem_u_ABS -/
def sem_u_ABS := (sem_u_bij).abs

/- HOL4: pegexec_cml_fo$sem_u_REP -/
def sem_u_REP := (sem_u_bij).rep

/- HOL4: sem_u_CONS = sem_u_ABS -/
abbrev sem_u_CONS := sem_u_ABS

/- HOL4: pegexec_cml_fo$sem_b_CONS representation type -/
private abbrev sem_b_repr :=
  Unit ⊕
  Unit ⊕
  Unit ⊕
  (NT) ⊕
  Unit ⊕
  Unit ⊕
  Unit ⊕
  Unit ⊕
  (NT)

/- HOL4: (∀a. sem_b_ABS (sem_b_REP a) = a) ∧ ∀r. (λx. T) r ⇔ sem_b_REP (sem_b_ABS r) = r -/
opaque sem_b_bij : HOL.Aux.DatatypeBijection sem_b_repr sem_b := {
  abs := fun
    | .inl () => .SemB_first
    | .inr (.inl ()) => .SemB_second
    | .inr (.inr (.inl ())) => .SemB_append
    | .inr (.inr (.inr (.inl x0))) => .SemB_mklinfix x0
    | .inr (.inr (.inr (.inr (.inl ())))) => .SemB_foldl_Eapp
    | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => .SemB_foldl_DType
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => .SemB_papp_ctor_rpt
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => .SemB_ebase_paren_apply
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x0))))))) => .SemB_bindNT0 x0
  rep := fun
    | .SemB_first => .inl ()
    | .SemB_second => .inr (.inl ())
    | .SemB_append => .inr (.inr (.inl ()))
    | .SemB_mklinfix x0 => .inr (.inr (.inr (.inl x0)))
    | .SemB_foldl_Eapp => .inr (.inr (.inr (.inr (.inl ()))))
    | .SemB_foldl_DType => .inr (.inr (.inr (.inr (.inr (.inl ())))))
    | .SemB_papp_ctor_rpt => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
    | .SemB_ebase_paren_apply => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
    | .SemB_bindNT0 x0 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x0)))))))
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨⟩ | ⟨⟩ | ⟨⟩ | x0 | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | x0 <;> rfl
}

/- HOL4: pegexec_cml_fo$sem_b_ABS -/
def sem_b_ABS := (sem_b_bij).abs

/- HOL4: pegexec_cml_fo$sem_b_REP -/
def sem_b_REP := (sem_b_bij).rep

/- HOL4: sem_b_CONS = sem_b_ABS -/
abbrev sem_b_CONS := sem_b_ABS

/- HOL4: pegexec_cml_fo$token_check_CONS representation type -/
private abbrev token_check_repr :=
  Unit ⊕
  Unit ⊕
  (token) ⊕
  Unit ⊕
  Unit ⊕
  Unit ⊕
  Unit ⊕
  Unit ⊕
  (token_alpha_check) ⊕
  (token_symbol_check) ⊕
  (token_longid_check) ⊕
  Unit ⊕
  Unit ⊕
  Unit ⊕
  Unit ⊕
  Unit ⊕
  Unit ⊕
  Unit

/- HOL4: (∀a. token_check_ABS (token_check_REP a) = a) ∧ ∀r. (λx. T) r ⇔ token_check_REP (token_check_ABS r) = r -/
opaque token_check_bij : HOL.Aux.DatatypeBijection token_check_repr token_check := {
  abs := fun
    | .inl () => .TokenCheck_always
    | .inr (.inl ()) => .TokenCheck_never
    | .inr (.inr (.inl x0)) => .TokenCheck_eq x0
    | .inr (.inr (.inr (.inl ()))) => .TokenCheck_isInt
    | .inr (.inr (.inr (.inr (.inl ())))) => .TokenCheck_isString
    | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => .TokenCheck_isChar
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => .TokenCheck_isWord
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => .TokenCheck_isFFI
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x0)))))))) => .TokenCheck_alpha x0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x0))))))))) => .TokenCheck_symbol x0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x0)))))))))) => .TokenCheck_longid x0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))) => .TokenCheck_isTyvarT
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))) => .TokenCheck_isAlphaSym
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))) => .TokenCheck_isLongidT
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))) => .TokenCheck_isLongModidT
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))) => .TokenCheck_opid_longid_nonempty
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))) => .TokenCheck_opid_symbol_nonempty
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))))))))))) => .TokenCheck_opid_alpha_nonempty
  rep := fun
    | .TokenCheck_always => .inl ()
    | .TokenCheck_never => .inr (.inl ())
    | .TokenCheck_eq x0 => .inr (.inr (.inl x0))
    | .TokenCheck_isInt => .inr (.inr (.inr (.inl ())))
    | .TokenCheck_isString => .inr (.inr (.inr (.inr (.inl ()))))
    | .TokenCheck_isChar => .inr (.inr (.inr (.inr (.inr (.inl ())))))
    | .TokenCheck_isWord => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
    | .TokenCheck_isFFI => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
    | .TokenCheck_alpha x0 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x0))))))))
    | .TokenCheck_symbol x0 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x0)))))))))
    | .TokenCheck_longid x0 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x0))))))))))
    | .TokenCheck_isTyvarT => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))
    | .TokenCheck_isAlphaSym => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))
    | .TokenCheck_isLongidT => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))
    | .TokenCheck_isLongModidT => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))
    | .TokenCheck_opid_longid_nonempty => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))))
    | .TokenCheck_opid_symbol_nonempty => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))))))
    | .TokenCheck_opid_alpha_nonempty => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))))))))))))
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨⟩ | ⟨⟩ | x0 | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | x0 | x0 | x0 | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl
}

/- HOL4: pegexec_cml_fo$token_check_ABS -/
def token_check_ABS := (token_check_bij).abs

/- HOL4: pegexec_cml_fo$token_check_REP -/
def token_check_REP := (token_check_bij).rep

/- HOL4: token_check_CONS = token_check_ABS -/
abbrev token_check_CONS := token_check_ABS

/- HOL4: pegexec_cml_fo$tok_map_CONS representation type -/
private abbrev tok_map_repr :=
  Unit ⊕
  Unit ⊕
  (NT)

/- HOL4: (∀a. tok_map_ABS (tok_map_REP a) = a) ∧ ∀r. (λx. T) r ⇔ tok_map_REP (tok_map_ABS r) = r -/
opaque tok_map_bij : HOL.Aux.DatatypeBijection tok_map_repr tok_map := {
  abs := fun
    | .inl () => .TokenMap_mktokLf
    | .inr (.inl ()) => .TokenMap_empty_list
    | .inr (.inr x0) => .TokenMap_bindNT x0
  rep := fun
    | .TokenMap_mktokLf => .inl ()
    | .TokenMap_empty_list => .inr (.inl ())
    | .TokenMap_bindNT x0 => .inr (.inr x0)
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨⟩ | ⟨⟩ | x0 <;> rfl
}

/- HOL4: pegexec_cml_fo$tok_map_ABS -/
def tok_map_ABS := (tok_map_bij).abs

/- HOL4: pegexec_cml_fo$tok_map_REP -/
def tok_map_REP := (tok_map_bij).rep

/- HOL4: tok_map_CONS = tok_map_ABS -/
abbrev tok_map_CONS := tok_map_ABS

/- HOL4: pegexec_cml_fo$pegsym_fo_CONS representation type -/
private abbrev pegsym_fo_repr :=
  (Trees) ⊕
  (tok_map) ⊕
  (token_check × tok_map) ⊕
  (NT × sem_u) ⊕
  (pegsym_fo × pegsym_fo × sem_b) ⊕
  (pegsym_fo × pegsym_fo) ⊕
  (pegsym_fo) ⊕
  (pegsym_fo × Trees) ⊕
  (string)

/- HOL4: pegexec_cml_fo$pegsym_fo_CONS -/
opaque pegsym_fo_CONS : pegsym_fo_repr → pegsym_fo := fun
    | .inl x0 => .Empty_fo x0
    | .inr (.inl x0) => .Any_fo x0
    | .inr (.inr (.inl (x0, x1))) => .Tok_fo x0 x1
    | .inr (.inr (.inr (.inl (x0, x1)))) => .Nt_fo x0 x1
    | .inr (.inr (.inr (.inr (.inl (x0, x1, x2))))) => .Seq_fo x0 x1 x2
    | .inr (.inr (.inr (.inr (.inr (.inl (x0, x1)))))) => .Choice_fo x0 x1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl x0)))))) => .Rpt_fo x0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1)))))))) => .Not_fo x0 x1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x0))))))) => .Error_fo x0

/- HOL4: pegexec_cml_fo$kont_fo_CONS representation type -/
private abbrev kont_fo_repr :=
  (pegsym_fo × kont_fo × kont_fo) ⊕
  (sem_u × kont_fo) ⊕
  (kont_fo) ⊕
  (kont_fo) ⊕
  (sem_b × kont_fo) ⊕
  (kont_fo) ⊕
  (locs × string × kont_fo) ⊕
  (kont_fo) ⊕
  (ErrOpt × kont_fo) ⊕
  (Input × Stack × kont_fo) ⊕
  (ErrOpt × kont_fo) ⊕
  (kont_fo) ⊕
  (pegsym_fo × kont_fo) ⊕
  Unit ⊕
  Unit

/- HOL4: pegexec_cml_fo$kont_fo_CONS -/
opaque kont_fo_CONS : kont_fo_repr → kont_fo := fun
    | .inl (x0, x1, x2) => .Ksym_fo x0 x1 x2
    | .inr (.inl (x0, x1)) => .App1_plain_fo x0 x1
    | .inr (.inr (.inl x0)) => .App1_cl_fo x0
    | .inr (.inr (.inr (.inl x0))) => .App1_cr_fo x0
    | .inr (.inr (.inr (.inr (.inl (x0, x1))))) => .App2_fo x0 x1
    | .inr (.inr (.inr (.inr (.inr (.inl x0))))) => .DropErr_fo x0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2))))))) => .AddErr_fo x0 x1 x2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x0))))))) => .CmpErrs_fo x0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1))))))))) => .CmpEO_fo x0 x1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2)))))))))) => .ReturnTo_fo x0 x1 x2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1))))))))))) => .RestoreEO_fo x0 x1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x0))))))))))) => .Poplist_fo x0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1))))))))))))) => .Listsym_fo x0 x1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))) => .Done_fo
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))))))))) => .Failed_fo

/- HOL4: pegexec_cml_fo$evalcase_fo_CONS representation type -/
private abbrev evalcase_fo_repr :=
  (pegsym_fo × Input × Stack × ErrOpt × Errors × kont_fo × kont_fo) ⊕
  (kont_fo × Input × Stack × ErrOpt × Errors) ⊕
  (Reply) ⊕
  Unit

/- HOL4: (∀a. evalcase_fo_ABS (evalcase_fo_REP a) = a) ∧ ∀r. (λx. T) r ⇔ evalcase_fo_REP (evalcase_fo_ABS r) = r -/
opaque evalcase_fo_bij : HOL.Aux.DatatypeBijection evalcase_fo_repr evalcase_fo := {
  abs := fun
    | .inl (x0, x1, x2, x3, x4, x5, x6) => .EV_fo x0 x1 x2 x3 x4 x5 x6
    | .inr (.inl (x0, x1, x2, x3, x4)) => .AP_fo x0 x1 x2 x3 x4
    | .inr (.inr (.inl x0)) => .Result_fo x0
    | .inr (.inr (.inr ())) => .Looped_fo
  rep := fun
    | .EV_fo x0 x1 x2 x3 x4 x5 x6 => .inl (x0, x1, x2, x3, x4, x5, x6)
    | .AP_fo x0 x1 x2 x3 x4 => .inr (.inl (x0, x1, x2, x3, x4))
    | .Result_fo x0 => .inr (.inr (.inl x0))
    | .Looped_fo => .inr (.inr (.inr ()))
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨x0, x1, x2, x3, x4, x5, x6⟩ | ⟨x0, x1, x2, x3, x4⟩ | x0 | ⟨⟩ <;> rfl
}

/- HOL4: pegexec_cml_fo$evalcase_fo_ABS -/
def evalcase_fo_ABS := (evalcase_fo_bij).abs

/- HOL4: pegexec_cml_fo$evalcase_fo_REP -/
def evalcase_fo_REP := (evalcase_fo_bij).rep

/- HOL4: evalcase_fo_CONS = evalcase_fo_ABS -/
abbrev evalcase_fo_CONS := evalcase_fo_ABS

/- HOL4: pegexec_cml_fo$peg_fo_CONS representation type -/
private abbrev peg_fo_repr :=
  (pegsym_fo × string × string × string × string)

/- HOL4: (∀a. peg_fo_ABS (peg_fo_REP a) = a) ∧ ∀r. (λx. T) r ⇔ peg_fo_REP (peg_fo_ABS r) = r -/
opaque peg_fo_bij : HOL.Aux.DatatypeBijection peg_fo_repr peg_fo := {
  abs := fun
    | (x0, x1, x2, x3, x4) => .mk x0 x1 x2 x3 x4
  rep := fun
    | .mk x0 x1 x2 x3 x4 => (x0, x1, x2, x3, x4)
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨x0, x1, x2, x3, x4⟩ <;> rfl
}

/- HOL4: pegexec_cml_fo$peg_fo_ABS -/
def peg_fo_ABS := (peg_fo_bij).abs

/- HOL4: pegexec_cml_fo$peg_fo_REP -/
def peg_fo_REP := (peg_fo_bij).rep

/- HOL4: peg_fo_CONS = peg_fo_ABS -/
abbrev peg_fo_CONS := peg_fo_ABS
/- HOL4: MAP ptree_loc l = map_ptree_loc l -/
theorem map_ptree_loc_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] :
    ∀ (l : List (parsetree α β γ)), MAP ptree_loc l = map_ptree_loc l := by
  intro l; induction l <;> simp_all [map_ptree_loc,MAP]

/- HOL4: HD_pre l ⇔ 0 < LENGTH l -/
theorem HD_pre_LENGTH_thm {α : Type} [Nonempty α] :
    ∀ (l : List α), HD_pre l ↔ 0 < LENGTH l := by
  intro l
  constructor
  · rintro ⟨⟨⟨_,_,rfl⟩,_⟩⟩; simp [LENGTH]
  · intro h; cases l <;> constructor <;> simp_all [LENGTH]

/- HOL4: ∀pts. epcrf_pre pts -/
theorem epcrf_pre_theorem {α : Type} [Nonempty α] :
    ∀ (pts : List α), epcrf_pre pts := by
  intro pts; constructor; rw [HD_pre_LENGTH_thm]; simp [LENGTH]; omega

/- HOL4: TL_pre l ⇔ 0 < LENGTH l -/
theorem TL_pre_LENGTH_thm {α : Type} [Nonempty α] :
    ∀ (l : List α), TL_pre l ↔ 0 < LENGTH l := by
  intro l
  constructor
  · rintro ⟨⟨⟨_,_,rfl⟩,_⟩⟩; simp [LENGTH]
  · intro h; cases l <;> constructor <;> simp_all [LENGTH]

/- HOL4: ∀ i l. EL_pre i l ⇔ i < LENGTH l -/
theorem EL_pre_thm {α : Type} [Nonempty α] :
    ∀ i (l : List α), EL_pre i l ↔ i < LENGTH l := by
  intro i
  induction i with
  | zero =>
    intro l; constructor
    · rintro ⟨h,_,_⟩; exact (HD_pre_LENGTH_thm l).mp (h rfl)
    · intro h; exact .intro (fun _ => (HD_pre_LENGTH_thm l).mpr h) (by simp) (by simp)
  | succ i ih =>
    intro l
    constructor
    · rintro ⟨_,ht,hr⟩
      have h := (TL_pre_LENGTH_thm l).mp (ht i rfl)
      have g := (ih _).mp (hr i rfl)
      cases l <;> simp_all [LENGTH,TL]
    · intro h
      apply EL_pre.intro
      · simp
      · intros; rw [TL_pre_LENGTH_thm]; omega
      · intro n he; cases he
        rw [ih]
        cases l <;> simp_all [TL,LENGTH]

/- HOL4: strsub_pre s i ⇔ i < strlen s -/
theorem strsub_pre_thm :
    ∀ s i, strsub_pre s i ↔ i < strlen s := by
  rintro ⟨s⟩ n
  constructor
  · rintro ⟨h⟩; exact (EL_pre_thm n s).mp (h s rfl)
  · intro h; constructor; intro t he; cases he; exact (EL_pre_thm n _).mpr h

/- HOL4: ∀v s. etac_pre v s -/
theorem etac_pre_theorem :
    ∀ v s, etac_pre v s := by
  rintro a ⟨s⟩
  constructor; constructor <;> intro _ h <;> rw [strsub_pre_thm]
  all_goals change implode s ≠ implode [] at h; cases s <;> simp_all [strlen,LENGTH]

/- HOL4: ∀s i j. i+j ≤ strlen s ⇒  ea_pre s i j -/
theorem ea_pre_thm :
    ∀ s i j, i+j ≤ strlen s →  ea_pre s i j := by
  intro s i j
  induction j generalizing i with
  | zero => intro; constructor <;> simp
  | succ j ih =>
    intro h; constructor
    · intros; rw [strsub_pre_thm]; omega
    · intro k hk; cases hk; apply ih; omega

/- HOL4: ∀s . explode_pre s -/
theorem explode_pre_theorem :
    ∀ s, explode_pre s := by
  intro s; exact .intro (ea_pre_thm _ _ _ (by omega))

/- HOL4: ∀ms. ms ≠ «» ⇔ 0 < strlen ms -/
theorem mlstring_nonempty_strlen :
    ∀ ms, ms ≠ (mlit "") ↔ 0 < strlen ms := by
  rintro ⟨l⟩; change implode l ≠ implode [] ↔ 0 < l.length
  cases l <;> simp

/- HOL4: ∀v p. etlca_pre v p -/
theorem etlca_pre_theorem {α : Type} [Nonempty α] :
    ∀ v (p : α × mlstring), etlca_pre v p := by
  intros; constructor; intros; constructor <;> intros <;> rw [strsub_pre_thm,←mlstring_nonempty_strlen] <;> assumption

/- HOL4: from_list f_a (v ++ l) = cv_APPEND (from_list f_a v) (from_list f_a l) -/
theorem cv_APPEND_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ v l, from_list f_a (v ++ l) = cv_APPEND (from_list f_a v) (from_list f_a l) := by
  intro v l; induction v <;> rw [cv_APPEND] <;> simp_all [from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: EL_pre v l ⇒ f_a l❲v❳ = cv_EL (cv$Num v) (from_list f_a l) -/
theorem cv_EL_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ v l, EL_pre v l → f_a (EL v l) = cv_EL (cv.Num v) (from_list f_a l) := by
  intro n
  induction n with
  | zero =>
    intro l h
    rw [EL_pre_thm] at h
    rw [cv_EL]
    cases l <;> simp_all [LENGTH,cv_lt,c2b,cv_HD,cv_if,cv_ispair,from_list,cv_fst,EL,HD]
  | succ n ih =>
    intro l h
    rw [EL_pre_thm] at h
    cases l with
    | nil => simp [LENGTH] at h
    | cons x xs =>
      rw [cv_EL, dif_pos (by simp [cv_lt,c2b])]
      simp [cv_sub,cv_TL,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt,from_list,c2n]
      exact ih xs ((EL_pre_thm _ _).mpr (by simpa [LENGTH] using h))

/- HOL4: from_list f_a (FLAT v) = cv_FLAT (from_list (from_list f_a) v) -/
theorem cv_FLAT_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ v, from_list f_a (FLAT v) = cv_FLAT (from_list (from_list f_a) v) := by
  intro v; induction v <;> rw [cv_FLAT] <;> simp_all [from_list,FLAT,cv_APPEND_thm,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: HD_pre v ⇒ f_a (HD v) = cv_HD (from_list f_a v) -/
theorem cv_HD_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ v, HD_pre v → f_a (HD v) = cv_HD (from_list f_a v) := by
  intro l; rw [HD_pre_LENGTH_thm]; cases l <;> simp [LENGTH,HD,cv_HD,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: b2c (IS_SOME v) = cv_IS_SOME (from_option f_a v) -/
theorem cv_IS_SOME_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ v, b2c (IS_SOME v) = cv_IS_SOME (from_option f_a v) := by
  intro v; cases v <;> simp [b2c,IS_SOME,cv_IS_SOME,from_option,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: cv$Num (LENGTH v) = cv_LENGTH (from_list f_a v) -/
theorem cv_LENGTH_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ v, cv.Num (LENGTH v) = cv_LENGTH (from_list f_a v) := by
  intro v
  induction v with
  | nil => rw [cv_LENGTH]; simp [from_list,cv_ispair,c2b,LENGTH]
  | cons a b ih =>
    rw [cv_LENGTH]
    simp only [from_list,cv_ispair,cv_snd, dif_pos (show c2b (.Num 1) from ⟨0,rfl⟩), ← ih]
    rfl

/- HOL4: TL_pre v ⇒ from_list f_a (TL v) = cv_TL (from_list f_a v) -/
theorem cv_TL_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ v, TL_pre v → from_list f_a (TL v) = cv_TL (from_list f_a v) := by
  intro l; rw [TL_pre_LENGTH_thm]; cases l <;> simp [LENGTH,TL,cv_TL,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

end pegexec_cml_fo
namespace Aux.M8PartD
open HOL gram tokens tokenUtils mlstring location grammar peg pegexec_cml_fo
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-! Encoding lemmas needed by `cv_corestep_fo_body_thm`, which comes first in the file. -/

theorem enc_or (a b : Prop) : cv_if (b2c a) (cv.Num 1) (b2c b) = b2c (a ∨ b) := by
  by_cases h : a <;> simp [h,cv_if,b2c,c2b]

theorem enc_and (a b : Prop) : cv_if (b2c a) (b2c b) (cv.Num 0) = b2c (a ∧ b) := by
  by_cases h : a <;> simp [h,cv_if,b2c,c2b]

theorem enc_not (a : Prop) : cv_sub (cv.Num 1) (b2c a) = b2c (¬a) := by
  by_cases h : a <;> simp [h,b2c,cv_sub,c2n]

theorem enc_ite (p : Prop) (a b : cv) : cv_if (b2c p) a b = if p then a else b := by
  by_cases h : p <;> simp [h,cv_if,b2c,c2b]

theorem enc_lt (m n : Nat) : cv_lt (cv.Num m) (cv.Num n) = b2c (m < n) := by
  by_cases h : m < n <;> simp [cv_lt, b2c, h]

theorem enc_ispair (a b : cv) : cv_ispair (cv.Pair a b) = b2c True := by
  simp [cv_ispair, b2c]

theorem enc_isnum (n : Nat) : cv_ispair (cv.Num n) = b2c False := by
  simp [cv_ispair, b2c]

theorem enc_ge_two (n : Nat) : cv_sub (cv.Num 1) (cv_lt (cv.Num n) (cv.Num 2)) = b2c (2 ≤ n) := by
  rw [enc_lt, enc_not]
  congr 1
  exact propext (by omega)

theorem enc_char_inv : from_to from_char to_char := by
  rintro ⟨⟨n,h⟩⟩
  simp [to_char,from_char,c2n,CHR,ORD,h]

theorem enc_string_inj (x y : HOL.string) :
    (from_list from_char x = from_list from_char y) = (x = y) := by
  have inv (l : HOL.string) : to_list to_char (from_list from_char l) = l := by
    induction l <;> simp_all [from_list,to_list,show ∀ x, to_char (from_char x) = x from enc_char_inv]
  exact propext ⟨fun h => by rw [← inv x,h,inv], congrArg _⟩

theorem enc_string_eq (x y : HOL.string) :
    cv_eq (from_list from_char x) (from_list from_char y) = b2c (x = y) := by
  rw [cv_eq, enc_string_inj]

theorem enc_mlstring_inj (x y : mlstring) :
    (from_mlstring_mlstring_mlstring x = from_mlstring_mlstring_mlstring y) = (x = y) := by
  cases x; cases y; simp [from_mlstring_mlstring_mlstring, enc_string_inj]

theorem enc_mlstring_eq (s t : mlstring) :
    cv_eq (from_mlstring_mlstring_mlstring s) (from_mlstring_mlstring_mlstring t) = b2c (s = t) := by
  rw [cv_eq, enc_mlstring_inj]

/-- Code of a string given by its character numbers. -/
def strc : List Nat → cv
  | [] => .Num 0
  | n :: t => .Pair (.Num n) (strc t)

theorem enc_get_token (s : HOL.string) :
    from_tokens_tokens_token (lexer_fun.get_token s) = cv_get_token (from_list from_char s) := by
  unfold lexer_fun.get_token
  simp only [apply_ite from_tokens_tokens_token, ← enc_string_inj s,
    show from_list from_char (lit "#") = strc [35] from rfl,
    show from_list from_char (lit "(") = strc [40] from rfl,
    show from_list from_char (lit ")") = strc [41] from rfl,
    show from_list from_char (lit "*") = strc [42] from rfl,
    show from_list from_char (lit ",") = strc [44] from rfl,
    show from_list from_char (lit "->") = strc [45,62] from rfl,
    show from_list from_char (lit "...") = strc [46,46,46] from rfl,
    show from_list from_char (lit ":") = strc [58] from rfl,
    show from_list from_char (lit ":>") = strc [58,62] from rfl,
    show from_list from_char (lit ";") = strc [59] from rfl,
    show from_list from_char (lit "=") = strc [61] from rfl,
    show from_list from_char (lit "=>") = strc [61,62] from rfl,
    show from_list from_char (lit "[") = strc [91] from rfl,
    show from_list from_char (lit "]") = strc [93] from rfl,
    show from_list from_char (lit "_") = strc [95] from rfl,
    show from_list from_char (lit "{") = strc [123] from rfl,
    show from_list from_char (lit "}") = strc [125] from rfl,
    show from_list from_char (lit "|") = strc [124] from rfl,
    show from_list from_char (lit "and") = strc [97,110,100] from rfl,
    show from_list from_char (lit "andalso") = strc [97,110,100,97,108,115,111] from rfl,
    show from_list from_char (lit "as") = strc [97,115] from rfl,
    show from_list from_char (lit "case") = strc [99,97,115,101] from rfl,
    show from_list from_char (lit "datatype") = strc [100,97,116,97,116,121,112,101] from rfl,
    show from_list from_char (lit "else") = strc [101,108,115,101] from rfl,
    show from_list from_char (lit "end") = strc [101,110,100] from rfl,
    show from_list from_char (lit "eqtype") = strc [101,113,116,121,112,101] from rfl,
    show from_list from_char (lit "exception") = strc [101,120,99,101,112,116,105,111,110] from rfl,
    show from_list from_char (lit "fn") = strc [102,110] from rfl,
    show from_list from_char (lit "fun") = strc [102,117,110] from rfl,
    show from_list from_char (lit "handle") = strc [104,97,110,100,108,101] from rfl,
    show from_list from_char (lit "if") = strc [105,102] from rfl,
    show from_list from_char (lit "in") = strc [105,110] from rfl,
    show from_list from_char (lit "include") = strc [105,110,99,108,117,100,101] from rfl,
    show from_list from_char (lit "let") = strc [108,101,116] from rfl,
    show from_list from_char (lit "local") = strc [108,111,99,97,108] from rfl,
    show from_list from_char (lit "of") = strc [111,102] from rfl,
    show from_list from_char (lit "op") = strc [111,112] from rfl,
    show from_list from_char (lit "open") = strc [111,112,101,110] from rfl,
    show from_list from_char (lit "orelse") = strc [111,114,101,108,115,101] from rfl,
    show from_list from_char (lit "raise") = strc [114,97,105,115,101] from rfl,
    show from_list from_char (lit "rec") = strc [114,101,99] from rfl,
    show from_list from_char (lit "sharing") = strc [115,104,97,114,105,110,103] from rfl,
    show from_list from_char (lit "sig") = strc [115,105,103] from rfl,
    show from_list from_char (lit "signature") = strc [115,105,103,110,97,116,117,114,101] from rfl,
    show from_list from_char (lit "struct") = strc [115,116,114,117,99,116] from rfl,
    show from_list from_char (lit "structure") = strc [115,116,114,117,99,116,117,114,101] from rfl,
    show from_list from_char (lit "then") = strc [116,104,101,110] from rfl,
    show from_list from_char (lit "type") = strc [116,121,112,101] from rfl,
    show from_list from_char (lit "val") = strc [118,97,108] from rfl,
    show from_list from_char (lit "where") = strc [119,104,101,114,101] from rfl,
    show from_list from_char (lit "with") = strc [119,105,116,104] from rfl,
    show from_list from_char (lit "withtype") = strc [119,105,116,104,116,121,112,101] from rfl]
  rcases s with _ | ⟨⟨⟨n, hn⟩⟩, t⟩
  · simp [from_list, strc, from_tokens_tokens_token, lexer_fun.processIdent, cv_get_token,
      cv_ispair, cv_if, c2b]
  have hq : (HD (⟨⟨n, hn⟩⟩ :: t : HOL.string) = chr '\'') = (n = 39) := by
    apply propext
    constructor
    · intro h; exact congrArg (fun c : HOL.char => c.val.val) (show _ = (⟨⟨39, _⟩⟩ : HOL.char) from h)
    · intro h; subst h; rfl
  have ha : isAlpha (⟨⟨n, hn⟩⟩ : HOL.char) = (97 ≤ n ∧ n ≤ 122 ∨ 65 ≤ n ∧ n ≤ 90) := rfl
  have hp : from_tokens_tokens_token (lexer_fun.processIdent (⟨⟨n, hn⟩⟩ :: t)) =
      if 97 ≤ n ∧ n ≤ 122 ∨ 65 ≤ n ∧ n ≤ 90
        then .Pair (.Num 63) (.Pair (.Num 0) (.Pair (.Num n) (from_list from_char t)))
        else .Pair (.Num 64) (.Pair (.Num 0) (.Pair (.Num n) (from_list from_char t))) := by
    simp only [lexer_fun.processIdent, ha]
    split <;> simp only [from_tokens_tokens_token, from_mlstring_mlstring_mlstring, from_list,
      from_char, ORD]
  simp only [hq, hp]
  simp only [from_tokens_tokens_token, from_mlstring_mlstring_mlstring]
  have hs : from_list from_char (⟨⟨n, hn⟩⟩ :: t) = .Pair (.Num n) (from_list from_char t) := rfl
  simp only [hs]
  clear hq ha hp hs
  unfold cv_get_token
  rcases t with _ | ⟨d, t⟩
  · simp only [from_list, strc, cv_fst, cv_snd, enc_ispair, enc_isnum, enc_lt, cv_eq, enc_not,
      enc_and]
    simp only [enc_ite, cv.Pair.injEq, cv.Num.injEq, reduceCtorEq, and_false, and_true,
      if_true, if_false]
    by_cases h : n = 35 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 44 ∨ n = 58 ∨ n = 59 ∨ n = 61 ∨ n = 91 ∨
      n = 93 ∨ n = 95 ∨ n = 123 ∨ n = 124 ∨ n = 125 ∨ n = 39
    · rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp
    · simp only [not_or] at h
      simp only [h, if_false]
      simp
      repeat' first | rfl | omega | split
  · have hd : from_list from_char (d :: t) = .Pair (from_char d) (from_list from_char t) := rfl
    simp only [hd]
    generalize from_char d = D
    generalize from_list from_char t = T
    simp only [strc, cv_fst, cv_snd, enc_ispair, enc_lt, cv_eq, enc_not, enc_and]
    simp only [enc_ite, cv.Pair.injEq, cv.Num.injEq, reduceCtorEq, and_false, and_true,
      if_true, if_false]
    by_cases h : n = 39 ∨ n = 45 ∨ n = 46 ∨ n = 58 ∨ n = 61 ∨ n = 97 ∨ n = 99 ∨ n = 100 ∨
      n = 101 ∨ n = 102 ∨ n = 104 ∨ n = 105 ∨ n = 108 ∨ n = 111 ∨ n = 114 ∨ n = 115 ∨ n = 116 ∨
      n = 118 ∨ n = 119
    · rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp
      all_goals repeat' first | rfl | split | simp_all
    · simp only [not_or] at h
      simp only [h, false_and, if_false]
      simp
      repeat' first | rfl | omega | split

theorem enc_isAlpha (c : HOL.char) : b2c (isAlpha c) = cv_isAlpha (from_char c) := by
  simp only [isAlpha, cv_isAlpha, isLower, isUpper, cv_isLower, cv_isUpper, from_char, enc_lt,
    enc_not, enc_and, enc_or, Nat.not_lt]

theorem enc_isUpper (c : HOL.char) : b2c (isUpper c) = cv_isUpper (from_char c) := by
  simp only [isUpper, cv_isUpper, from_char, enc_lt, enc_not, enc_and, Nat.not_lt]

theorem enc_strsub (v : mlstring) (n : Nat) (h : strsub_pre v n) :
    from_char (strsub v n) = cv_strsub (from_mlstring_mlstring_mlstring v) (cv.Num n) := by
  obtain ⟨s⟩ := v
  simp [cv_strsub,from_mlstring_mlstring_mlstring,cv_if,cv_ispair,cv_snd,c2b]
  apply cv_EL_thm from_char n s
  cases h with | intro g => exact g s rfl

theorem enc_explode_aux :
    ∀ s n v, ea_pre s n v →
    from_list from_char (explode_aux s n v) = cv_explode_aux (from_mlstring_mlstring_mlstring s) (cv.Num n) (cv.Num v) := by
  intro s n v
  induction v generalizing n with
  | zero => rw [cv_explode_aux]; simp [explode_aux,cv_lt,c2b,from_list]
  | succ v ih =>
    rintro ⟨hs,hr⟩
    rw [cv_explode_aux]
    simp [explode_aux,from_list,enc_strsub _ _ (hs v rfl),ih _ (hr v rfl),cv_lt,c2b,cv_sub,cv_add,c2n]

theorem enc_explode (s : mlstring) :
    from_list from_char (explode s) = cv_explode (from_mlstring_mlstring_mlstring s) := by
  unfold cv_explode explode
  rw [enc_explode_aux _ _ _ (ea_pre_thm _ _ _ (by omega))]
  cases s with
  | implode l =>
    simp [cv_strlen,from_mlstring_mlstring_mlstring,strlen,cv_if,cv_ispair,cv_snd,c2b]
    rw [cv_LENGTH_thm from_char]

theorem enc_validModName (s : mlstring) :
    b2c (validModName s) = cv_validModName (from_mlstring_mlstring_mlstring s) := by
  unfold validModName cv_validModName
  rw [← enc_explode,← enc_get_token]
  cases lexer_fun.get_token (explode s) <;>
    simp [cv_eq,from_tokens_tokens_token,enc_mlstring_inj]

theorem enc_validModPath (p : path) :
    b2c (validModPath p) = cv_validModPath (from_tokens_tokens_path p) := by
  induction p with
  | End => rw [cv_validModPath]; simp [validModPath,from_tokens_tokens_path,cv_ispair,c2b,b2c]
  | Mod s p ih =>
    rw [cv_validModPath]
    simp [validModPath,from_tokens_tokens_path,cv_ispair,cv_fst,cv_snd,c2b,← ih,← enc_validModName,enc_and]

theorem enc_isPREFIX (v l : HOL.string) :
    b2c (isPREFIX v l) = cv_isPREFIX (from_list from_char v) (from_list from_char l) := by
  have he (a b : HOL.char) : from_char a = from_char b ↔ a = b :=
    ⟨fun eq => by rw [← enc_char_inv a,eq,enc_char_inv],congrArg _⟩
  induction v generalizing l with
  | nil => rw [cv_isPREFIX]; simp [isPREFIX,from_list,b2c,c2b,cv_ispair]
  | cons a t ih =>
    cases l <;> rw [cv_isPREFIX]
    all_goals simp [isPREFIX,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_eq,b2c,he,← ih]
    all_goals rename_i b bs; by_cases e : a = b <;> simp [e]

theorem enc_in_set (x : HOL.char) (l : HOL.string) :
    b2c (in_set x l) = cv_in_set (from_char x) (from_list from_char l) := by
  have he (a b : HOL.char) : from_char a = from_char b ↔ a = b :=
    ⟨fun eq => by rw [← enc_char_inv a,eq,enc_char_inv],congrArg _⟩
  induction l with
  | nil => rw [cv_in_set]; simp [in_set,from_list,b2c,c2b,cv_ispair]
  | cons a t ih =>
    rw [cv_in_set]
    all_goals simp [in_set,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_eq,b2c,he,← ih]
    all_goals by_cases e : x = a <;> simp [e]

theorem enc_validAddSym (s : HOL.string) :
    b2c (validAddSym_alt s) = cv_validAddSym_alt (from_list from_char s) := by
  cases s with
  | nil => simp [validAddSym_alt,cv_validAddSym_alt,from_list,cv_if,cv_ispair,b2c,c2b]
  | cons c t =>
    simp only [validAddSym_alt,cv_validAddSym_alt,from_list,cv_ispair,cv_fst,cv_snd]
    rw [show cv.Pair (cv.Num 43) (cv.Pair (cv.Num 45) (cv.Pair (cv.Num 94) (cv.Num 0))) =
      from_list from_char [chr '+',chr '-',CHR 94] by rfl, ← enc_in_set]
    have ec : cv_eq (from_char c) (cv.Num 124) = b2c (c = chr '|') := by
      have inj : Function.Injective from_char := Function.LeftInverse.injective (show Function.LeftInverse to_char from_char from enc_char_inv)
      change cv_eq _ (from_char (chr '|')) = _
      rw [cv_eq,inj.eq_iff]
    rw [ec,show cv_eq (from_list from_char t) (cv.Num 0) = b2c (t = []) from enc_string_eq t [],enc_not,enc_and,enc_or]
    simp [cv_if,c2b]

theorem enc_validListSym (s : HOL.string) :
    b2c (validListSym s) = cv_validListSym (from_list from_char s) := by
  unfold validListSym cv_validListSym
  rw [show cv.Pair (cv.Num 64) (cv.Num 0) = from_list from_char (lit "@") by rfl]
  rw [show cv.Pair (cv.Num 58) (cv.Num 0) = from_list from_char (lit ":") by rfl]
  rw [show cv.Pair (cv.Num 58) (cv.Pair (cv.Num 61) (cv.Num 0)) = from_list from_char (lit ":=") by rfl]
  simp only [← enc_isPREFIX,← cv_LENGTH_thm,enc_string_eq,enc_not,enc_ge_two,enc_or,enc_and,ne_eq]

theorem enc_validMultSym (s : HOL.string) :
    b2c (validMultSym s) = cv_validMultSym (from_list from_char s) := by
  unfold validMultSym cv_validMultSym
  rw [show cv.Pair (cv.Num 47) (cv.Num 0) = from_list from_char (lit "/") by rfl]
  rw [show cv.Pair (cv.Num 42) (cv.Num 0) = from_list from_char (lit "*") by rfl]
  rw [show cv.Pair (cv.Num 37) (cv.Num 0) = from_list from_char (lit "%") by rfl]
  rw [show cv.Pair (cv.Num 38) (cv.Num 0) = from_list from_char (lit "&") by rfl]
  simp only [← enc_isPREFIX,← cv_LENGTH_thm,enc_string_eq,enc_not,enc_ge_two,enc_or,enc_and,ne_eq]

theorem enc_validPrefixSym (s : HOL.string) :
    b2c (validPrefixSym s) = cv_validPrefixSym (from_list from_char s) := by
  unfold validPrefixSym cv_validPrefixSym
  rw [show cv.Pair (cv.Num 126) (cv.Num 0) = from_list from_char (lit "~") by rfl]
  rw [show cv.Pair (cv.Num 33) (cv.Num 0) = from_list from_char (lit "!") by rfl]
  rw [show cv.Pair (cv.Num 63) (cv.Num 0) = from_list from_char (lit "?") by rfl]
  simp only [← enc_isPREFIX,← cv_LENGTH_thm,enc_string_eq,enc_not,enc_ge_two,enc_or,enc_and,ne_eq]

theorem enc_validRelSym (s : HOL.string) :
    b2c (validRelSym s) = cv_validRelSym (from_list from_char s) := by
  unfold validRelSym cv_validRelSym
  rw [show cv.Pair (cv.Num 60) (cv.Num 0) = from_list from_char (lit "<") by rfl]
  rw [show cv.Pair (cv.Num 62) (cv.Num 0) = from_list from_char (lit ">") by rfl]
  rw [show cv.Pair (cv.Num 61) (cv.Num 0) = from_list from_char (lit "=") by rfl]
  rw [show cv.Pair (cv.Num 126) (cv.Num 0) = from_list from_char (lit "~") by rfl]
  simp only [← enc_isPREFIX,← cv_LENGTH_thm,enc_string_eq,enc_not,enc_ge_two,enc_or,enc_and,ne_eq]

theorem enc_symbol_check (p : token_symbol_check) (s : mlstring) :
    b2c (eval_token_symbol_check p s) =
    cv_eval_token_symbol_check (from_pegexec_cml_fo_token_symbol_check p) (from_mlstring_mlstring_mlstring s) := by
  have codeEmpty : cv.Pair (cv.Num 0) (cv.Num 0) = from_mlstring_mlstring_mlstring (mlit "") := rfl
  cases p <;> simp only [eval_token_symbol_check, cv_eval_token_symbol_check,
    from_pegexec_cml_fo_token_symbol_check, ← enc_explode, codeEmpty, enc_mlstring_eq, enc_not, ne_eq,
    ← enc_validAddSym, ← enc_validListSym, ← enc_validMultSym,
    ← enc_validPrefixSym, ← enc_validRelSym] <;> simp [cv_if, cv_lt, c2b]

theorem enc_alpha_check (p : token_alpha_check) (s : mlstring) :
    b2c (eval_token_alpha_check p s) =
    cv_eval_token_alpha_check (from_pegexec_cml_fo_token_alpha_check p) (from_mlstring_mlstring_mlstring s) := by
  have codeEmpty : cv.Pair (cv.Num 0) (cv.Num 0) = from_mlstring_mlstring_mlstring (mlit "") := rfl
  have codebefore : cv.Pair (cv.Num 0) (cv.Pair (cv.Num 98) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Num 0))))))) = from_mlstring_mlstring_mlstring (mlit "before") := rfl
  have codediv : cv.Pair (cv.Num 0) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Num 0)))) = from_mlstring_mlstring_mlstring (mlit "div") := rfl
  have codemod : cv.Pair (cv.Num 0) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 100) (cv.Num 0)))) = from_mlstring_mlstring_mlstring (mlit "mod") := rfl
  have codeo : cv.Pair (cv.Num 0) (cv.Pair (cv.Num 111) (cv.Num 0)) = from_mlstring_mlstring_mlstring (mlit "o") := rfl
  cases p <;> simp only [eval_token_alpha_check,cv_eval_token_alpha_check,from_pegexec_cml_fo_token_alpha_check,
    from_pair,cv_ispair,cv_fst,cv_snd,cv_lt,codeEmpty,codebefore,codediv,codemod,codeo,enc_mlstring_eq]
  all_goals by_cases hs : s = mlit ""
  all_goals try (subst s; simp [cv_if,c2b,b2c,cv_sub,c2n]; done)
  all_goals
    have e := enc_strsub s 0 ((strsub_pre_thm _ _).mpr ((mlstring_nonempty_strlen _).mp hs))
    simp only [← e,← enc_isAlpha,← enc_isUpper,enc_not,enc_and]
    simp [hs,ne_eq,enc_ite,cv_if,b2c,c2b,cv_sub,c2n]
    <;> repeat' first | rfl | split | simp_all [cv_sub,c2n]

theorem enc_longid_check {α : Type} (f_a : α → cv) (p : token_longid_check) (v : α × mlstring) :
    b2c (eval_token_longid_check_alt p v) =
    cv_eval_token_longid_check_alt (from_pegexec_cml_fo_token_longid_check p)
      (from_pair f_a from_mlstring_mlstring_mlstring v) := by
  obtain ⟨x, s⟩ := v
  have codeEmpty : cv.Pair (cv.Num 0) (cv.Num 0) = from_mlstring_mlstring_mlstring (mlit "") := rfl
  cases p <;> simp only [eval_token_longid_check_alt,cv_eval_token_longid_check_alt,from_pegexec_cml_fo_token_longid_check,
    from_pair,cv_ispair,cv_fst,cv_snd,cv_lt,codeEmpty,enc_mlstring_eq]
  all_goals by_cases hs : s = mlit ""
  all_goals try (subst s; simp [cv_if,c2b,b2c,cv_sub,c2n]; done)
  all_goals
    have e := enc_strsub s 0 ((strsub_pre_thm _ _).mpr ((mlstring_nonempty_strlen _).mp hs))
    simp only [← e,← enc_isAlpha,← enc_isUpper,enc_not,enc_and]
    simp [hs,ne_eq,enc_ite,cv_if,b2c,c2b,cv_sub,c2n]
    <;> repeat' first | rfl | split | simp_all [cv_sub,c2n]

theorem enc_token_inj (a b : token) :
    (from_tokens_tokens_token a = from_tokens_tokens_token b) = (a = b) := by
  have pinj : ∀ (x y : path), (from_tokens_tokens_path x = from_tokens_tokens_path y) = (x = y) := by
    intro x
    induction x with
    | End => intro y; cases y <;> simp [from_tokens_tokens_path]
    | Mod s p ih => intro y; cases y <;> simp [from_tokens_tokens_path, ih, enc_mlstring_inj]
  have iinj (x y : Int) : (from_int x = from_int y) = (x = y) := by
    have inv (z : Int) : to_int (from_int z) = z := by
      have hz : if 0 ≤ z then z = (HOL.Num z : Int) else z = -(HOL.Num z : Int) :=
        Classical.epsilon_spec
          (p := fun n : Nat => if 0 ≤ z then z = (n : Int) else z = -(n : Int))
          ⟨z.natAbs, by split <;> omega⟩
      unfold from_int
      by_cases q : 0 ≤ z
      · rw [if_pos q] at hz
        rw [if_neg (by omega)]
        exact hz.symm
      · rw [if_neg q] at hz
        rw [if_pos (by omega)]
        exact hz.symm
    exact propext ⟨fun h => by rw [← inv x, h, inv], congrArg _⟩
  have cinj (x y : HOL.char) : (cv.Num (ORD x) = cv.Num (ORD y)) = (x = y) :=
    propext ⟨fun h => by
      have := congrArg to_char (show from_char x = from_char y from h)
      rwa [show to_char (from_char x) = x from enc_char_inv x,
        show to_char (from_char y) = y from enc_char_inv y] at this, fun h => by rw [h]⟩
  cases a <;> cases b <;>
    simp [from_tokens_tokens_token, enc_mlstring_inj, pinj, iinj, from_char, cinj]

theorem enc_destAlphaT (t : token) :
    from_option from_mlstring_mlstring_mlstring (destAlphaT t) = cv_destAlphaT (from_tokens_tokens_token t) := by
  cases t <;> simp [destAlphaT,cv_destAlphaT,from_tokens_tokens_token,b2c,from_option,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

theorem enc_destSymbolT (t : token) :
    from_option from_mlstring_mlstring_mlstring (destSymbolT t) = cv_destSymbolT (from_tokens_tokens_token t) := by
  cases t <;> simp [destSymbolT,cv_destSymbolT,from_tokens_tokens_token,b2c,from_option,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

theorem enc_destLongidT (t : token) :
    from_option (from_pair from_tokens_tokens_path from_mlstring_mlstring_mlstring) (destLongidT t) =
    cv_destLongidT (from_tokens_tokens_token t) := by
  cases t <;> simp [destLongidT,cv_destLongidT,from_tokens_tokens_token,b2c,from_option,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

theorem enc_isLongModidT (t : token) :
    b2c (isLongModidT t) = cv_isLongModidT (from_tokens_tokens_token t) := by
  cases t <;> simp [isLongModidT,cv_isLongModidT,from_tokens_tokens_token,from_pair,
    cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt,← enc_validModPath,← enc_validModName,b2c]
  rename_i p s
  by_cases hp : validModPath p <;> simp [hp]

theorem enc_token_check {α : Type} (f_a : α → cv) :
    ∀ token_check v, b2c (eval_token_check token_check v) =
    cv_eval_token_check (from_pegexec_cml_fo_token_check token_check) (from_pair from_tokens_tokens_token f_a v) := by
  rintro p ⟨t, x⟩
  have codeEmpty : cv.Pair (cv.Num 0) (cv.Num 0) = from_mlstring_mlstring_mlstring (mlit "") := rfl
  cases p <;> simp only [eval_token_check, cv_eval_token_check, from_pegexec_cml_fo_token_check,
    from_pair, cv_fst, cv_snd, ← enc_isLongModidT, ← enc_destAlphaT, ← enc_destLongidT,
    ← enc_destSymbolT, codeEmpty]
  case TokenCheck_eq t0 => simp [cv_if, cv_ispair, cv_lt, c2b, cv_eq, enc_token_inj]
  case TokenCheck_alpha a =>
    cases h : destAlphaT t <;>
      simp [from_option, cv_if, cv_ispair, cv_lt, cv_snd, c2b, ← enc_alpha_check] <;> simp [b2c]
  case TokenCheck_symbol a =>
    cases h : destSymbolT t <;>
      simp [from_option, cv_if, cv_ispair, cv_lt, cv_snd, c2b, ← enc_symbol_check] <;> simp [b2c]
  case TokenCheck_longid a =>
    cases h : destLongidT t <;>
      simp [from_option, cv_if, cv_ispair, cv_lt, cv_snd, c2b, ← enc_longid_check] <;> simp [b2c]
  case TokenCheck_opid_longid_nonempty =>
    cases h : destLongidT t with
    | none => simp [from_option, cv_if, cv_ispair, cv_lt, cv_snd, c2b, b2c]
    | some q =>
      obtain ⟨q, s⟩ := q
      simp [from_option, from_pair, cv_if, cv_ispair, cv_lt, cv_snd, c2b, enc_mlstring_eq, enc_not]
  case TokenCheck_opid_symbol_nonempty =>
    cases h : destSymbolT t <;>
      simp [from_option, cv_if, cv_ispair, cv_lt, cv_snd, c2b, enc_mlstring_eq, enc_not] <;> simp [b2c]
  case TokenCheck_opid_alpha_nonempty =>
    cases h : destAlphaT t <;>
      simp [from_option, cv_if, cv_ispair, cv_lt, cv_snd, c2b, enc_mlstring_eq, enc_not] <;> simp [b2c]
  case TokenCheck_always => simp [cv_if, cv_ispair, cv_lt, c2b, b2c]
  case TokenCheck_never => simp [cv_if, cv_ispair, cv_lt, c2b, b2c]
  case TokenCheck_isLongModidT => simp [cv_if, cv_ispair, cv_lt, c2b]
  all_goals
    cases t <;> simp [isInt, cv_isInt, isString, cv_isString, isCharT, cv_isCharT, isWordT,
      cv_isWordT, isTyvarT, cv_isTyvarT, isAlphaSym, cv_isAlphaSym, isLongidT, cv_isLongidT,
      destFFIT, cv_destFFIT, IS_SOME, cv_IS_SOME, from_tokens_tokens_token, from_pair, cv_if,
      cv_ispair, cv_lt, cv_fst, cv_snd, c2b, b2c]

theorem enc_map_locs {α β : Type} (fa : α → cv) (fb : β → cv) (l : List (parsetree α β locs)) :
    from_list from_location_location_locs (map_ptree_loc l) =
      cv_map_ptree_loc (from_list (from_grammar_grammar_parsetree fa fb from_location_location_locs) l) := by
  induction l with
  | nil => rw [cv_map_ptree_loc]; simp [map_ptree_loc,from_list,cv_ispair,c2b]
  | cons a l ih =>
    rw [cv_map_ptree_loc]
    simp [map_ptree_loc,from_list,cv_ispair,c2b,cv_fst,cv_snd,ih]
    cases a <;> simp [ptree_loc,cv_ptree_loc,from_grammar_grammar_parsetree,
      from_grammar_grammar_symbol,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

theorem enc_merge_list_locs (l : List locs) :
    from_location_location_locs (merge_list_locs l) =
      cv_merge_list_locs (from_list from_location_location_locs l) := by
  induction l using merge_list_locs.induct with
  | case1 => rw [merge_list_locs,from_list,cv_merge_list_locs]; rfl
  | case2 => rw [merge_list_locs,from_list,from_list,cv_merge_list_locs]
  | case3 a b =>
    rw [merge_list_locs,from_list,from_list,from_list,cv_merge_list_locs]
    cases a; cases b
    simp [cv_merge_locs,merge_locs,from_location_location_locs,from_pair,
      cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]
  | case4 a b t h ih =>
    cases t with
    | nil => contradiction
    | cons c cs =>
      rw [merge_list_locs,from_list,from_list,from_list,cv_merge_list_locs]
      simpa [from_list] using ih
      exact h

theorem enc_mkNd {α β : Type} [Nonempty α] [Nonempty β] (fa : α → cv) (fb : β → cv)
    (nt : inf β) (l : List (parsetree α β locs)) :
    from_grammar_grammar_parsetree fa fb from_location_location_locs (mkNd_fo nt l) =
      cv_mkNd_fo (from_sum fb cv.Num nt)
        (from_list (from_grammar_grammar_parsetree fa fb from_location_location_locs) l) := by
  have aux : from_grammar_grammar_parsetree___1 fa fb from_location_location_locs l =
      from_list (from_grammar_grammar_parsetree fa fb from_location_location_locs) l := by
    induction l <;> simp_all [from_grammar_grammar_parsetree___1,from_list]
  simp [mkNd_fo,cv_mkNd_fo,from_grammar_grammar_parsetree,from_pair,ptree_list_loc,
    cv_ptree_list_loc,map_ptree_loc_thm,enc_merge_list_locs,aux]
  rw [enc_map_locs]

theorem enc_ptPapply0 {α : Type} [Nonempty α] (fa : α → cv) :
    ∀ acc l, from_list (from_grammar_grammar_parsetree fa from_gram_gram_MMLnonT from_location_location_locs)
      (ptPapply0_fo acc l) =
      cv_ptPapply0_fo (from_grammar_grammar_parsetree fa from_gram_gram_MMLnonT from_location_location_locs acc)
        (from_list (from_grammar_grammar_parsetree fa from_gram_gram_MMLnonT from_location_location_locs) l) := by
  intro acc v
  induction v generalizing acc with
  | nil => rw [cv_ptPapply0_fo]; simp [ptPapply0_fo,from_list,cv_ispair,c2b]
  | cons a v ih =>
    cases v <;> rw [cv_ptPapply0_fo]
    all_goals simp [ptPapply0_fo,ih,enc_mkNd,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,from_sum,mkNT,from_gram_gram_MMLnonT]

theorem enc_papp_ctor {α : Type} [Nonempty α] (fa : α → cv) (pts : List (Tree α)) :
    from_list (from_grammar_grammar_parsetree fa from_gram_gram_MMLnonT from_location_location_locs)
      (eval_papp_ctor_rpt_fo pts) =
    cv_eval_papp_ctor_rpt_fo
      (from_list (from_grammar_grammar_parsetree fa from_gram_gram_MMLnonT from_location_location_locs) pts) := by
  letI : Nonempty (Tree α) := ⟨Nd (mkNT nPattern,unknown_loc) []⟩
  unfold cv_eval_papp_ctor_rpt_fo
  rw [← cv_LENGTH_thm (from_grammar_grammar_parsetree fa from_gram_gram_MMLnonT from_location_location_locs) pts]
  rcases pts with _|⟨a,_|⟨b,t⟩⟩ <;>
    simp [eval_papp_ctor_rpt_fo,ptPapply_fo,enc_ptPapply0,enc_mkNd,
      from_list,from_sum,mkNT,from_gram_gram_MMLnonT,LENGTH,cv_lt,
      cv_if,cv_ispair,cv_fst,cv_snd,cv_eq,c2b,b2c,cv_HD,cv_ptPapply_fo]
    <;> omega

theorem enc_foldl_DType {α : Type} [Nonempty α] (f_a : α → cv) (l : List (Tree α)) :
    from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) (foldl_DType_fo l) =
    cv_foldl_DType_fo (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) l) := by
  have aux : ∀ acc v, from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs (foldl_DType_aux acc v) =
      cv_foldl_DType_aux (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs acc)
        (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) := by
    intro acc v
    induction v generalizing acc with
    | nil => rw [cv_foldl_DType_aux]; simp [foldl_DType_aux,from_list,cv_ispair,c2b]
    | cons a v ih =>
      rw [cv_foldl_DType_aux]
      all_goals simp [foldl_DType_aux,ih,enc_mkNd,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,from_sum,mkNT,from_gram_gram_MMLnonT]
  cases l <;>
    simp [foldl_DType_fo,cv_foldl_DType_fo,aux,enc_mkNd,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,from_sum,mkNT,from_gram_gram_MMLnonT]

theorem enc_foldl_Eapp {α : Type} [Nonempty α] (f_a : α → cv) (l : List (Tree α)) :
    from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) (foldl_Eapp_fo l) =
    cv_foldl_Eapp_fo (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) l) := by
  have aux : ∀ acc v, from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs (foldl_Eapp_aux acc v) =
      cv_foldl_Eapp_aux (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs acc)
        (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) := by
    intro acc v
    induction v generalizing acc with
    | nil => rw [cv_foldl_Eapp_aux]; simp [foldl_Eapp_aux,from_list,cv_ispair,c2b]
    | cons a v ih =>
      rw [cv_foldl_Eapp_aux]
      all_goals simp [foldl_Eapp_aux,ih,enc_mkNd,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,from_sum,mkNT,from_gram_gram_MMLnonT]
  cases l <;>
    simp [foldl_Eapp_fo,cv_foldl_Eapp_fo,aux,enc_mkNd,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,from_sum,mkNT,from_gram_gram_MMLnonT]

theorem enc_linfix {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (f_b : β → cv) :
    ∀ tgt acc v, from_grammar_grammar_parsetree f_a f_b from_location_location_locs (mk_linfix_fo tgt acc v) =
    cv_mk_linfix_fo (from_sum f_b cv.Num tgt) (from_grammar_grammar_parsetree f_a f_b from_location_location_locs acc)
      (from_list (from_grammar_grammar_parsetree f_a f_b from_location_location_locs) v) := by
  intro tgt acc v
  induction acc, v using mk_linfix_fo.induct tgt with
  | case1 acc op t xs ih =>
    rw [cv_mk_linfix_fo]
    simp [mk_linfix_fo,ih,enc_mkNd,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b]
  | case2 xs acc h =>
    cases xs with
    | nil => rw [cv_mk_linfix_fo]; simp [mk_linfix_fo,from_list,cv_ispair,c2b]
    | cons a xs =>
      cases xs with
      | nil => rw [cv_mk_linfix_fo]; simp [mk_linfix_fo,from_list,cv_ispair,cv_snd,c2b,cv_if]
      | cons b xs => exact False.elim (h a b xs rfl)

theorem enc_Ebase_paren (l : Trees) :
    from_list (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs)
      (peg_Ebase_paren_fo l) =
    cv_peg_Ebase_paren_fo
      (from_list
         (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs) l) := by
  have eqcomma (t : token) : cv_eq (from_tokens_tokens_token t) (cv.Num 7) = b2c (t = CommaT) := by
    cases t <;> simp [from_tokens_tokens_token,cv_eq,b2c]
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, l⟩⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons.nil =>
    rcases c with ⟨⟨tok | nt, loc⟩⟩ | ⟨nt, children⟩
    · simp only [peg_Ebase_paren_fo,destLf,tokenUtils.destTOK,Option.bind_some]
      by_cases ht : tok = CommaT <;>
        simp [ht,cv_peg_Ebase_paren_fo,enc_mkNd,from_sum,mkNT,from_gram_gram_MMLnonT,
          from_list,cv_destLf,cv_destTOK,from_grammar_grammar_parsetree,from_grammar_grammar_symbol,
          from_pair,from_option,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt,eqcomma,b2c]
    · simp [peg_Ebase_paren_fo,cv_peg_Ebase_paren_fo,destLf,tokenUtils.destTOK,from_list,
        cv_destLf,cv_destTOK,from_grammar_grammar_parsetree,from_grammar_grammar_symbol,
        from_pair,from_option,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]
    · simp [peg_Ebase_paren_fo,cv_peg_Ebase_paren_fo,destLf,from_list,cv_destLf,
        from_grammar_grammar_parsetree,from_pair,from_option,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]
  all_goals
    simp [peg_Ebase_paren_fo,cv_peg_Ebase_paren_fo,enc_mkNd,from_sum,mkNT,
      from_gram_gram_MMLnonT,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b]

theorem enc_binary :
    ∀ v v2 v1, from_list (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs)
      (eval_binary v v2 v1) =
    cv_eval_binary (from_pegexec_cml_fo_sem_b v)
      (from_list
         (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs) v2)
      (from_list
         (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs) v1) := by
  intro b x y
  have ha := cv_APPEND_thm (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs) x y
  cases b
  case SemB_mklinfix n =>
    cases x <;> simp [eval_binary, cv_eval_binary, from_pegexec_cml_fo_sem_b, from_list,
      cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b, enc_linfix, enc_mkNd]
  case SemB_bindNT0 n =>
    simp [eval_binary, cv_eval_binary, from_pegexec_cml_fo_sem_b, from_list, enc_mkNd,
      cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b, ← ha]
  all_goals
    simp [eval_binary, cv_eval_binary, from_pegexec_cml_fo_sem_b,
      cv_if, cv_ispair, cv_lt, c2b, ← ha, enc_foldl_Eapp, enc_foldl_DType,
      enc_papp_ctor, enc_Ebase_paren]

theorem enc_tok_map (tm : tok_map) (v : token × locs) :
    from_list (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs)
      (eval_tok_map tm v) =
    cv_eval_tok_map (from_pegexec_cml_fo_tok_map tm) (from_pair from_tokens_tokens_token from_location_location_locs v) := by
  obtain ⟨t,l⟩ := v
  cases tm <;> simp [eval_tok_map,cv_eval_tok_map,from_pegexec_cml_fo_tok_map,
    from_list,from_pair,from_grammar_grammar_parsetree,from_grammar_grammar_parsetree___1,
    from_grammar_grammar_symbol,cv_if,cv_ispair,c2b,cv_fst,cv_snd,cv_lt]

theorem enc_unary {α : Type} [Nonempty α] (f_a : α → cv) (u : sem_u) (v : List (Tree α)) :
    from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) (eval_unary u v) =
    cv_eval_unary (from_pegexec_cml_fo_sem_u u)
      (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) := by
  cases u with
  | SemU_id => simp [eval_unary,cv_eval_unary,from_pegexec_cml_fo_sem_u,cv_if,cv_ispair,c2b]
  | SemU_bindNT n =>
    change from_list _ [mkNd_fo n v] = _
    simp only [from_list,enc_mkNd,cv_eval_unary,from_pegexec_cml_fo_sem_u]
    simp [cv_mkNd_fo,cv_if,cv_ispair,cv_snd,c2b]

theorem enc_merge_err {α : Type} (f_a : α → cv) (x y : Option α) :
    from_option f_a (merge_err_option x y) = cv_merge_err_option (from_option f_a x) (from_option f_a y) := by
  cases x <;> cases y <;> simp [merge_err_option,cv_merge_err_option,from_option,cv_if,cv_fst,cv_snd,cv_ispair,c2b]

theorem enc_nt_rule (v : NT) :
    from_option from_pegexec_cml_fo_pegsym_fo (nt_rule_fo v) = cv_nt_rule_fo (from_sum from_gram_gram_MMLnonT cv.Num v) := by
  cases v with
  | inl n =>
    cases n <;> simp [nt_rule_fo,cv_nt_rule_fo,from_sum,from_gram_gram_MMLnonT,
      from_option,from_pegexec_cml_fo_pegsym_fo,from_pegexec_cml_fo_sem_u,
      from_pegexec_cml_fo_sem_b,from_pegexec_cml_fo_token_check,
      from_pegexec_cml_fo_token_alpha_check,from_pegexec_cml_fo_token_symbol_check,
      from_pegexec_cml_fo_token_longid_check,from_pegexec_cml_fo_tok_map,
      from_tokens_tokens_token,from_list,cv_if,cv_ispair,cv_fst,cv_snd,cv_lt,c2b]
    all_goals first | rfl | exact ⟨rfl,rfl⟩
  | inr a => simp [nt_rule_fo,cv_nt_rule_fo,from_sum,cv_if,cv_lt,cv_ispair,cv_fst,cv_snd,c2b,from_option]

theorem enc_poplistval {α : Type} [Nonempty α] (f_a : α → cv) (l : List (Option (List α))) :
    from_list (from_option (from_list f_a)) (poplistval l) = cv_poplistval (from_list (from_option (from_list f_a)) l) := by
  have aux : ∀ acc v, from_pair (from_list (from_list f_a)) (from_list (from_option (from_list f_a))) (poplist_aux acc v) =
      cv_poplist_aux (from_list (from_list f_a) acc) (from_list (from_option (from_list f_a)) v) := by
    intro acc v
    induction v generalizing acc with
    | nil => rw [cv_poplist_aux]; simp [poplist_aux,from_pair,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b]
    | cons a v ih =>
      rw [cv_poplist_aux]
      cases a <;> simp [poplist_aux,from_option,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,← ih]
      · rfl
      · simpa [from_list] using ih (_::acc)
  unfold poplistval cv_poplistval
  have h := aux [] l
  cases e : poplist_aux [] l with
  | mk vs rs =>
    rw [e] at h
    simp [from_list,from_pair] at h
    simp [← h,from_option,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,eval_fold,cv_eval_fold,cv_FLAT_thm]

theorem enc_sloc (i : Input) :
    from_location_location_locs (sloc_pexec i) =
    cv_sloc_pexec (from_list (from_pair from_tokens_tokens_token from_location_location_locs) i) := by
  rcases i with (_|⟨⟨t,l⟩,ts⟩)
  · simp [sloc_pexec,EOF_fo,cv_sloc_pexec,from_location_location_locs,from_location_location_locn,from_pair,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b]
  · simp [sloc_pexec,cv_sloc_pexec,from_pair,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b]

theorem enc_corestep :
    ∀ anyE tokF tokE notF s, from_pegexec_cml_fo_evalcase_fo (corestep_fo_body anyE tokF tokE notF s) =
    cv_corestep_fo_body (from_list from_char anyE) (from_list from_char tokF) (from_list from_char tokE)
      (from_list from_char notF) (from_pegexec_cml_fo_evalcase_fo s) := by
  intro anyE tokF tokE notF s
  have eof : from_location_location_locs EOF_fo = cv.Pair (cv.Num 1) (cv.Num 1) := rfl
  have os {β : Type} (f : β → cv) (x : β) : from_option f (some x) = cv.Pair (cv.Num 1) (f x) := rfl
  have on {β : Type} (f : β → cv) : from_option f none = cv.Num 0 := rfl
  have fp {β γ : Type} (f : β → cv) (g : γ → cv) (x : β) (y : γ) :
      from_pair f g (x, y) = cv.Pair (f x) (g y) := rfl
  have me (eo : ErrOpt) (l : locs) (e : HOL.string) :
      from_option (from_pair from_location_location_locs (from_list from_char))
        (merge_err_option eo (some (l, e))) =
      cv_merge_err_option (from_option (from_pair from_location_location_locs (from_list from_char)) eo)
        (cv.Pair (cv.Num 1) (cv.Pair (from_location_location_locs l) (from_list from_char e))) :=
    enc_merge_err _ _ _
  cases s with
  | Result_fo r =>
    simp [corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo, cv_if,
      cv_ispair, cv_lt, cv_fst, cv_snd, c2b]
  | Looped_fo =>
    simp [corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo, cv_if,
      cv_ispair, c2b]
  | EV_fo e i r eo errs k fk =>
    cases e
    case Any_fo m =>
      cases i <;>
        simp [corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo,
          from_pegexec_cml_fo_pegsym_fo, from_list, os, fp, eof, me, enc_tok_map,
          cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b]
    case Tok_fo p m =>
      cases i with
      | nil =>
        simp [corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo,
          from_pegexec_cml_fo_pegsym_fo, from_list, os, fp, eof, me,
          cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b]
      | cons h t =>
        obtain ⟨th, lh⟩ := h
        have hc := enc_token_check from_location_location_locs p (th, lh)
        have hs := enc_sloc ((th, lh) :: t)
        simp only [from_list, fp] at hs hc
        by_cases q : eval_token_check p (th, lh)
        · simp [q, b2c] at hc
          simp [q, corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo,
            from_pegexec_cml_fo_pegsym_fo, from_list, os, fp, enc_tok_map,
            cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b, ← hc]
        · simp [q, b2c] at hc
          simp [q, corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo,
            from_pegexec_cml_fo_pegsym_fo, from_list, os, fp, me,
            cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b, ← hc, ← hs]
    case Nt_fo n u =>
      have hn := enc_nt_rule n
      cases q : nt_rule_fo n <;> simp only [q, from_option] at hn <;>
        simp [q, corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo,
          from_pegexec_cml_fo_pegsym_fo, from_pegexec_cml_fo_kont_fo,
          cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b, ← hn]
    all_goals
      have hs := enc_sloc i
      simp [corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo,
        from_pegexec_cml_fo_pegsym_fo, from_pegexec_cml_fo_kont_fo, from_list, os, on, fp, me,
        cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b, ← hs]
  | AP_fo k i r eo errs =>
    cases k
    case Done_fo =>
      rcases r with _ | ⟨_ | v, r⟩ <;>
        simp [corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo,
          from_pegexec_cml_fo_kont_fo, from_peg_peg_pegresult, from_list, os, on, fp,
          cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b]
    case Failed_fo =>
      rcases errs with _ | ⟨⟨l1, e1⟩, errs⟩ <;> rcases eo with _ | ⟨l, e⟩ <;>
        simp [corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo,
          from_pegexec_cml_fo_kont_fo, from_peg_peg_pegresult, from_list, os, on, fp,
          cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b]
    case App1_plain_fo u k =>
      rcases r with _ | ⟨_ | v, r⟩ <;>
        simp [corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo,
          from_pegexec_cml_fo_kont_fo, from_list, os, on, enc_unary,
          cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b]
    case App1_cl_fo k =>
      rcases r with _ | ⟨_ | v, r⟩ <;>
        simp [corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo,
          from_pegexec_cml_fo_kont_fo, from_list, os, on, cv_eval_combine,
          cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b]
    case App1_cr_fo k =>
      rcases r with _ | ⟨_ | v, r⟩ <;>
        simp [corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo,
          from_pegexec_cml_fo_kont_fo, from_list, os, on, cv_eval_combine,
          cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b]
    case App2_fo b k =>
      rcases r with _ | ⟨_ | v, _ | ⟨_ | w, r⟩⟩ <;>
        simp [corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo,
          from_pegexec_cml_fo_kont_fo, from_list, os, on, enc_binary,
          cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b]
    case Poplist_fo k =>
      have hp := enc_poplistval (from_grammar_grammar_parsetree from_tokens_tokens_token
        from_gram_gram_MMLnonT from_location_location_locs) r
      rcases errs with _ | ⟨⟨l1, e1⟩, errs⟩ <;>
        simp [corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo,
          from_pegexec_cml_fo_kont_fo, from_list, os, on, fp, hp,
          cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b]
    case CmpEO_fo eo1 k =>
      have hm := enc_merge_err (from_pair from_location_location_locs (from_list from_char)) eo1 eo
      rcases errs with _ | ⟨⟨l1, e1⟩, errs⟩ <;>
        simp [corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo,
          from_pegexec_cml_fo_kont_fo, from_list, os, on, fp, hm, me,
          cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b]
    all_goals
      rcases errs with _ | ⟨⟨l1, e1⟩, _ | ⟨⟨l2, e2⟩, errs⟩⟩ <;>
        simp [corestep_fo_body, cv_corestep_fo_body, from_pegexec_cml_fo_evalcase_fo,
          from_pegexec_cml_fo_kont_fo, from_list, os, on, fp, me,
          cv_if, cv_ispair, cv_lt, cv_fst, cv_snd, c2b]

end Aux.M8PartD
namespace pegexec_cml_fo
open HOL gram tokens tokenUtils mlstring location grammar peg
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false

/- HOL4: from_pegexec_cml_fo_evalcase_fo (corestep_fo_body anyE tokF tokE notF s) =
cv_corestep_fo_body (from_list from_char anyE) (from_list from_char tokF) (from_list from_char tokE)
  (from_list from_char notF) (from_pegexec_cml_fo_evalcase_fo s) -/
theorem cv_corestep_fo_body_thm :
    ∀ anyE tokF tokE notF s, from_pegexec_cml_fo_evalcase_fo (corestep_fo_body anyE tokF tokE notF s) =
    cv_corestep_fo_body (from_list from_char anyE) (from_list from_char tokF) (from_list from_char tokE)
      (from_list from_char notF) (from_pegexec_cml_fo_evalcase_fo s) := by
  exact Aux.M8PartD.enc_corestep

/- HOL4: from_option from_mlstring_mlstring_mlstring (destAlphaT v) = cv_destAlphaT (from_tokens_tokens_token v) -/
theorem cv_destAlphaT_thm :
    ∀ v, from_option from_mlstring_mlstring_mlstring (destAlphaT v) = cv_destAlphaT (from_tokens_tokens_token v) := by
  intro v; cases v <;> simp [destAlphaT,cv_destAlphaT,from_tokens_tokens_token,b2c,from_option,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: from_option from_mlstring_mlstring_mlstring (destFFIT v) = cv_destFFIT (from_tokens_tokens_token v) -/
theorem cv_destFFIT_thm :
    ∀ v, from_option from_mlstring_mlstring_mlstring (destFFIT v) = cv_destFFIT (from_tokens_tokens_token v) := by
  intro v; cases v <;> simp [destFFIT,cv_destFFIT,from_tokens_tokens_token,b2c,from_option,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: from_option (from_grammar_grammar_symbol f_a f_b) (destLf v) = cv_destLf (from_grammar_grammar_parsetree f_a f_b f_c v) -/
theorem cv_destLf_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) :
    ∀ v, from_option (from_grammar_grammar_symbol f_a f_b) (destLf v) = cv_destLf (from_grammar_grammar_parsetree f_a f_b f_c v) := by
  intro v; cases v <;> simp [destLf,cv_destLf,from_grammar_grammar_parsetree,from_grammar_grammar_symbol,from_pair,from_option,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: from_option (from_pair from_tokens_tokens_path from_mlstring_mlstring_mlstring) (destLongidT v) =
cv_destLongidT (from_tokens_tokens_token v) -/
theorem cv_destLongidT_thm :
    ∀ v, from_option (from_pair from_tokens_tokens_path from_mlstring_mlstring_mlstring) (destLongidT v) =
    cv_destLongidT (from_tokens_tokens_token v) := by
  intro v; cases v <;> simp [destLongidT,cv_destLongidT,from_tokens_tokens_token,b2c,from_option,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: from_option from_mlstring_mlstring_mlstring (destSymbolT v) = cv_destSymbolT (from_tokens_tokens_token v) -/
theorem cv_destSymbolT_thm :
    ∀ v, from_option from_mlstring_mlstring_mlstring (destSymbolT v) = cv_destSymbolT (from_tokens_tokens_token v) := by
  intro v; cases v <;> simp [destSymbolT,cv_destSymbolT,from_tokens_tokens_token,b2c,from_option,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: from_option f_a (destTOK v) = cv_destTOK (from_grammar_grammar_symbol f_a f_b v) -/
theorem cv_destTOK_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (f_b : β → cv) :
    ∀ v, from_option f_a (tokenUtils.destTOK v) = cv_destTOK (from_grammar_grammar_symbol f_a f_b v) := by
  intro v; cases v <;> simp [tokenUtils.destTOK,cv_destTOK,from_grammar_grammar_parsetree,from_grammar_grammar_symbol,from_pair,from_option,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: from_list (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs)
  (eval_binary v v2 v1) =
cv_eval_binary (from_pegexec_cml_fo_sem_b v)
  (from_list
     (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs) v2)
  (from_list
     (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs) v1) -/
end pegexec_cml_fo
namespace Aux.M8PartD
open HOL gram tokens tokenUtils mlstring location grammar peg pegexec_cml_fo

theorem parse_map_locs {α β : Type} [Nonempty α] [Nonempty β]
    (fa : α → cv) (fb : β → cv) :
    ∀ l, from_list from_location_location_locs (map_ptree_loc l) =
      cv_map_ptree_loc (from_list (from_grammar_grammar_parsetree fa fb from_location_location_locs) l) := by
  intro l
  induction l with
  | nil => rw [cv_map_ptree_loc]; simp [map_ptree_loc,from_list,cv_ispair,c2b]
  | cons a l ih =>
    rw [cv_map_ptree_loc]
    simp [map_ptree_loc,from_list,cv_ispair,c2b,cv_fst,cv_snd,ih]
    cases a <;> simp [ptree_loc,cv_ptree_loc,from_grammar_grammar_parsetree,
      from_grammar_grammar_symbol,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

theorem parse_merge_locs :
    ∀ l, from_location_location_locs (merge_list_locs l) =
      cv_merge_list_locs (from_list from_location_location_locs l) := by
  intro l
  induction l using merge_list_locs.induct with
  | case1 => rw [merge_list_locs,from_list,cv_merge_list_locs]; rfl
  | case2 => rw [merge_list_locs,from_list,from_list,cv_merge_list_locs]
  | case3 a b =>
    rw [merge_list_locs,from_list,from_list,from_list,cv_merge_list_locs]
    cases a; cases b
    simp [cv_merge_locs,merge_locs,from_location_location_locs,from_pair,
      cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]
  | case4 a b t h ih =>
    cases t with
    | nil => contradiction
    | cons c cs =>
      rw [merge_list_locs,from_list,from_list,from_list,cv_merge_list_locs]
      simpa [from_list] using ih
      exact h

theorem parse_node {α β : Type} [Nonempty α] [Nonempty β]
    (fa : α → cv) (fb : β → cv) (nt) (l) :
    from_grammar_grammar_parsetree fa fb from_location_location_locs (mkNd_fo nt l) =
      cv_mkNd_fo (from_sum fb cv.Num nt)
        (from_list (from_grammar_grammar_parsetree fa fb from_location_location_locs) l) := by
  have aux : from_grammar_grammar_parsetree___1 fa fb from_location_location_locs l =
      from_list (from_grammar_grammar_parsetree fa fb from_location_location_locs) l := by
    induction l <;> simp_all [from_grammar_grammar_parsetree___1,from_list]
  simp [mkNd_fo,cv_mkNd_fo,from_grammar_grammar_parsetree,from_pair,ptree_list_loc,
    cv_ptree_list_loc,map_ptree_loc_thm,parse_merge_locs,aux]
  rw [parse_map_locs]

theorem parse_apply0 {α : Type} [Nonempty α] (fa : α → cv) :
    ∀ acc l, from_list (from_grammar_grammar_parsetree fa from_gram_gram_MMLnonT from_location_location_locs)
      (ptPapply0_fo acc l) =
      cv_ptPapply0_fo (from_grammar_grammar_parsetree fa from_gram_gram_MMLnonT from_location_location_locs acc)
        (from_list (from_grammar_grammar_parsetree fa from_gram_gram_MMLnonT from_location_location_locs) l) := by
  intro acc l
  induction acc,l using ptPapply0_fo.induct with
  | case1 acc => rw [cv_ptPapply0_fo]; simp [ptPapply0_fo,from_list,cv_ispair,c2b]
  | case2 acc x =>
    rw [cv_ptPapply0_fo]
    simp [ptPapply0_fo,parse_node,from_list,from_sum,mkNT,from_gram_gram_MMLnonT,
      cv_if,cv_ispair,cv_fst,cv_snd,c2b]
  | case3 acc x xs h ih =>
    rw [cv_ptPapply0_fo]
    cases xs with
    | nil => exact False.elim (h rfl)
    | cons y ys =>
      simp [ptPapply0_fo,parse_node,from_list,from_sum,mkNT,from_gram_gram_MMLnonT,
        cv_if,cv_ispair,cv_fst,cv_snd,c2b] at ih ⊢
      exact ih

theorem parse_apply {α : Type} [Nonempty α] (fa : α → cv) (l) :
    from_list (from_grammar_grammar_parsetree fa from_gram_gram_MMLnonT from_location_location_locs)
      (ptPapply_fo l) =
    cv_ptPapply_fo (from_list (from_grammar_grammar_parsetree fa from_gram_gram_MMLnonT from_location_location_locs) l) := by
  rcases l with _|⟨a,_|⟨b,t⟩⟩ <;>
    simp [ptPapply_fo,cv_ptPapply_fo,parse_apply0,parse_node,from_list,from_sum,mkNT,
      from_gram_gram_MMLnonT,cv_if,cv_ispair,cv_fst,cv_snd,c2b]

end Aux.M8PartD
namespace pegexec_cml_fo
open HOL gram tokens tokenUtils mlstring location grammar peg

theorem cv_eval_binary_thm :
    ∀ v v2 v1, from_list (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs)
      (eval_binary v v2 v1) =
    cv_eval_binary (from_pegexec_cml_fo_sem_b v)
      (from_list
         (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs) v2)
      (from_list
         (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs) v1) := by
  exact Aux.M8PartD.enc_binary

/- HOL4: f_a (eval_combine s) = cv_eval_combine (from_sum f_a f_a s) -/
theorem cv_eval_combine_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ s, f_a (eval_combine s) = cv_eval_combine (from_sum f_a f_a s) := by
  intro s
  cases s <;> simp [eval_combine,cv_eval_combine,from_sum,cv_if,cv_lt,cv_fst,cv_snd,cv_ispair,c2b]

/- HOL4: from_list f_a (eval_fold vs) = cv_eval_fold (from_list (from_list f_a) vs) -/
theorem cv_eval_fold_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ vs, from_list f_a (eval_fold vs) = cv_eval_fold (from_list (from_list f_a) vs) := by
  exact cv_FLAT_thm f_a

/- HOL4: epcrf_pre pts ⇒
from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs)
  (eval_papp_ctor_rpt_fo pts) =
cv_eval_papp_ctor_rpt_fo
  (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) pts) -/
theorem cv_eval_papp_ctor_rpt_fo_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ pts, epcrf_pre pts →
    from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs)
      (eval_papp_ctor_rpt_fo pts) =
    cv_eval_papp_ctor_rpt_fo
      (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) pts) := by
  intro pts _
  letI : Nonempty (Tree α) := ⟨Nd (mkNT nPattern,unknown_loc) []⟩
  unfold cv_eval_papp_ctor_rpt_fo
  rw [← cv_LENGTH_thm (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) pts]
  rcases pts with _|⟨a,_|⟨b,t⟩⟩ <;>
    simp [eval_papp_ctor_rpt_fo,Aux.M8PartD.parse_apply,Aux.M8PartD.parse_node,
      from_list,from_sum,mkNT,from_gram_gram_MMLnonT,LENGTH,cv_lt,
      cv_if,cv_ispair,cv_fst,cv_snd,cv_eq,c2b,b2c,cv_HD,cv_ptPapply_fo]
    <;> omega

/- HOL4: from_list (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs)
  (eval_tok_map tm v) =
cv_eval_tok_map (from_pegexec_cml_fo_tok_map tm) (from_pair from_tokens_tokens_token from_location_location_locs v) -/
theorem cv_eval_tok_map_thm :
    ∀ tm v, from_list (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs)
      (eval_tok_map tm v) =
    cv_eval_tok_map (from_pegexec_cml_fo_tok_map tm) (from_pair from_tokens_tokens_token from_location_location_locs v) := by
  rintro tm ⟨t,l⟩
  cases tm <;> simp [eval_tok_map,cv_eval_tok_map,from_pegexec_cml_fo_tok_map,
    from_list,from_pair,from_grammar_grammar_parsetree,from_grammar_grammar_parsetree___1,
    from_grammar_grammar_symbol,cv_if,cv_ispair,c2b,cv_fst,cv_snd,cv_lt]

/- HOL4: etac_pre v s ⇒
b2c (eval_token_alpha_check v s) =
cv_eval_token_alpha_check (from_pegexec_cml_fo_token_alpha_check v) (from_mlstring_mlstring_mlstring s) -/
end pegexec_cml_fo
namespace Aux.M8PartD
open HOL gram tokens tokenUtils mlstring location grammar peg pegexec_cml_fo
set_option maxHeartbeats 4000000
theorem char_inverse : from_to from_char to_char := by
  rintro ⟨⟨n,h⟩⟩
  simp [to_char,from_char,c2n,CHR,ORD,h]

theorem string_eq (x y : HOL.string) :
    cv_eq (from_list from_char x) (from_list from_char y) = b2c (x = y) := by
  have inv (l : HOL.string) : to_list to_char (from_list from_char l) = l := by
    induction l <;> simp_all [from_list,to_list,show ∀ x, to_char (from_char x) = x from char_inverse]
  have e : from_list from_char x = from_list from_char y ↔ x = y :=
    ⟨fun h => by rw [← inv x,h,inv], congrArg _⟩
  rw [cv_eq,e]

theorem cv_or (a b : Prop) : cv_if (b2c a) (cv.Num 1) (b2c b) = b2c (a ∨ b) := by
  by_cases h : a <;> simp [h,cv_if,b2c,c2b]

theorem cv_and (a b : Prop) : cv_if (b2c a) (b2c b) (cv.Num 0) = b2c (a ∧ b) := by
  by_cases h : a <;> simp [h,cv_if,b2c,c2b]

theorem cv_not (a : Prop) : cv_sub (cv.Num 1) (b2c a) = b2c (¬a) := by
  by_cases h : a <;> simp [h,b2c,cv_sub,c2n]

theorem cv_ge_two (n : Nat) : cv_sub (cv.Num 1) (cv_lt (cv.Num n) (cv.Num 2)) = b2c (2 ≤ n) := by
  by_cases h : n < 2 <;> simp [cv_sub,cv_lt,c2n,b2c,h] <;> split <;> first | rfl | omega

theorem string_code (s t : mlstring) :
    cv_eq (from_mlstring_mlstring_mlstring s) (from_mlstring_mlstring_mlstring t) = b2c (s = t) := by
  cases s; cases t
  simpa [from_mlstring_mlstring_mlstring,cv_eq] using string_eq _ _

theorem short_circuit (p : Prop) (a b : cv) : cv_if (b2c p) a b = if p then a else b := by
  by_cases h : p <;> simp [h,cv_if,b2c,c2b]

theorem cv_isAlpha_thm :
    ∀ c, b2c (isAlpha c) = cv_isAlpha (from_char c) := by
  intro c
  simp [isAlpha,cv_isAlpha,isLower,isUpper,cv_isLower,cv_isUpper,from_char,b2c,cv_if,cv_sub,cv_lt,c2b,c2n]
  repeat' first | rfl | omega | split
  all_goals simp_all

theorem cv_isUpper_thm :
    ∀ c, b2c (isUpper c) = cv_isUpper (from_char c) := by
  intro c
  simp [isUpper,cv_isUpper,from_char,b2c,cv_if,cv_sub,cv_lt,c2b,c2n]
  repeat' first | rfl | omega | split

theorem cv_strsub_thm :
    ∀ v n, strsub_pre v n → from_char (strsub v n) = cv_strsub (from_mlstring_mlstring_mlstring v) (cv.Num n) := by
  rintro ⟨s⟩ n h
  simp [cv_strsub,from_mlstring_mlstring_mlstring,cv_if,cv_ispair,cv_snd,c2b]
  apply cv_EL_thm from_char n s
  cases h with | intro g => exact g s rfl

end Aux.M8PartD
namespace pegexec_cml_fo
open HOL gram tokens tokenUtils mlstring location grammar peg Aux.M8PartD
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false

theorem cv_eval_token_alpha_check_thm :
    ∀ v s, etac_pre v s →
    b2c (eval_token_alpha_check v s) =
    cv_eval_token_alpha_check (from_pegexec_cml_fo_token_alpha_check v) (from_mlstring_mlstring_mlstring s) := by
  intro p s _
  have codeEmpty : cv.Pair (cv.Num 0) (cv.Num 0) = from_mlstring_mlstring_mlstring (mlit "") := rfl
  have codebefore : cv.Pair (cv.Num 0) (cv.Pair (cv.Num 98) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Num 0))))))) = from_mlstring_mlstring_mlstring (mlit "before") := rfl
  have codediv : cv.Pair (cv.Num 0) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Num 0)))) = from_mlstring_mlstring_mlstring (mlit "div") := rfl
  have codemod : cv.Pair (cv.Num 0) (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 100) (cv.Num 0)))) = from_mlstring_mlstring_mlstring (mlit "mod") := rfl
  have codeo : cv.Pair (cv.Num 0) (cv.Pair (cv.Num 111) (cv.Num 0)) = from_mlstring_mlstring_mlstring (mlit "o") := rfl
  cases p <;> simp only [eval_token_alpha_check,cv_eval_token_alpha_check,from_pegexec_cml_fo_token_alpha_check,
    from_pair,cv_ispair,cv_fst,cv_snd,cv_lt,codeEmpty,codebefore,codediv,codemod,codeo,string_code]
  all_goals by_cases hs : s = mlit ""
  all_goals try (subst s; simp [cv_if,c2b,b2c,cv_sub,c2n]; done)
  all_goals
    have e := cv_strsub_thm s 0 ((strsub_pre_thm _ _).mpr ((mlstring_nonempty_strlen _).mp hs))
    simp only [← e,← cv_isAlpha_thm,← cv_isUpper_thm,cv_not,cv_and]
    simp [hs,ne_eq,short_circuit,cv_if,b2c,c2b,cv_sub,c2n]
    <;> repeat' first | rfl | split | simp_all [cv_sub,c2n]

/- HOL4: b2c (eval_token_check token_check v) =
cv_eval_token_check (from_pegexec_cml_fo_token_check token_check) (from_pair from_tokens_tokens_token f_a v) -/
theorem cv_eval_token_check_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ token_check v, b2c (eval_token_check token_check v) =
    cv_eval_token_check (from_pegexec_cml_fo_token_check token_check) (from_pair from_tokens_tokens_token f_a v) := by
  exact enc_token_check f_a

/- HOL4: etlca_pre v0 v ⇒
b2c (eval_token_longid_check_alt v0 v) =
cv_eval_token_longid_check_alt (from_pegexec_cml_fo_token_longid_check v0)
  (from_pair f_a from_mlstring_mlstring_mlstring v) -/
theorem cv_eval_token_longid_check_alt_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ v0 v, etlca_pre v0 v →
    b2c (eval_token_longid_check_alt v0 v) =
    cv_eval_token_longid_check_alt (from_pegexec_cml_fo_token_longid_check v0)
      (from_pair f_a from_mlstring_mlstring_mlstring v) := by
  rintro p ⟨x,s⟩ _
  have codeEmpty : cv.Pair (cv.Num 0) (cv.Num 0) = from_mlstring_mlstring_mlstring (mlit "") := rfl
  cases p <;> simp only [eval_token_longid_check_alt,cv_eval_token_longid_check_alt,from_pegexec_cml_fo_token_longid_check,
    from_pair,cv_ispair,cv_fst,cv_snd,cv_lt,codeEmpty,string_code]
  all_goals by_cases hs : s = mlit ""
  all_goals try (subst s; simp [cv_if,c2b,b2c,cv_sub,c2n]; done)
  all_goals
    have e := cv_strsub_thm s 0 ((strsub_pre_thm _ _).mpr ((mlstring_nonempty_strlen _).mp hs))
    simp only [← e,← cv_isAlpha_thm,← cv_isUpper_thm,cv_not,cv_and]
    simp [hs,ne_eq,short_circuit,cv_if,b2c,c2b,cv_sub,c2n]
    <;> repeat' first | rfl | split | simp_all [cv_sub,c2n]

/- HOL4: b2c (eval_token_symbol_check v s) =
cv_eval_token_symbol_check (from_pegexec_cml_fo_token_symbol_check v) (from_mlstring_mlstring_mlstring s) -/
theorem cv_eval_token_symbol_check_thm :
    ∀ v s, b2c (eval_token_symbol_check v s) =
    cv_eval_token_symbol_check (from_pegexec_cml_fo_token_symbol_check v) (from_mlstring_mlstring_mlstring s) := by
  exact enc_symbol_check

/- HOL4: from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) (eval_unary v0 v) =
cv_eval_unary (from_pegexec_cml_fo_sem_u v0)
  (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) -/
theorem cv_eval_unary_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ v0 v, from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) (eval_unary v0 v) =
    cv_eval_unary (from_pegexec_cml_fo_sem_u v0)
      (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) := by
  intro u v
  cases u with
  | SemU_id => simp [eval_unary,cv_eval_unary,from_pegexec_cml_fo_sem_u,cv_if,cv_ispair,c2b]
  | SemU_bindNT n =>
    change from_list _ [mkNd_fo n v] = _
    simp only [from_list,Aux.M8PartD.parse_node,cv_eval_unary,from_pegexec_cml_fo_sem_u]
    simp [cv_mkNd_fo,cv_if,cv_ispair,cv_snd,c2b]

/- HOL4: ea_pre s n v ⇒
from_list from_char (explode_aux s n v) = cv_explode_aux (from_mlstring_mlstring_mlstring s) (cv$Num n) (cv$Num v) -/
theorem cv_explode_aux_thm :
    ∀ s n v, ea_pre s n v →
    from_list from_char (explode_aux s n v) = cv_explode_aux (from_mlstring_mlstring_mlstring s) (cv.Num n) (cv.Num v) := by
  intro s n v
  induction v generalizing n with
  | zero => rw [cv_explode_aux]; simp [explode_aux,cv_lt,c2b,from_list]
  | succ v ih =>
    rintro ⟨hs,hr⟩
    have sub : from_char (strsub s n) = cv_strsub (from_mlstring_mlstring_mlstring s) (cv.Num n) := by
      cases s with
      | implode l =>
        simp [cv_strsub,from_mlstring_mlstring_mlstring,cv_if,cv_ispair,cv_snd,c2b]
        apply cv_EL_thm from_char n l
        cases hs v rfl with | intro h => exact h l rfl
    rw [cv_explode_aux]
    simp [explode_aux,from_list,sub,ih _ (hr v rfl),cv_lt,c2b,cv_sub,cv_add,c2n]

/- HOL4: explode_pre s ⇒ from_list from_char (explode s) = cv_explode (from_mlstring_mlstring_mlstring s) -/
theorem cv_explode_thm :
    ∀ s, explode_pre s → from_list from_char (explode s) = cv_explode (from_mlstring_mlstring_mlstring s) := by
  intro s h
  unfold cv_explode explode
  rw [cv_explode_aux_thm _ _ _ (ea_pre_thm _ _ _ (by omega))]
  cases s with
  | implode l =>
    simp [cv_strlen,from_mlstring_mlstring_mlstring,strlen,cv_if,cv_ispair,cv_snd,c2b]
    rw [cv_LENGTH_thm from_char]

/- HOL4: from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs (foldl_DType_aux acc v) =
cv_foldl_DType_aux (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs acc)
  (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) -/
end pegexec_cml_fo
namespace Aux.M8PartD
open HOL gram tokens tokenUtils mlstring location grammar peg pegexec_cml_fo

theorem cv_map_ptree_loc_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) :
    ∀ v, from_list f_a (map_ptree_loc v) = cv_map_ptree_loc (from_list (from_grammar_grammar_parsetree f_b f_c f_a) v) := by
  intro l
  induction l with
  | nil => rw [cv_map_ptree_loc]; simp [map_ptree_loc,from_list,cv_ispair,c2b]
  | cons a l ih =>
    rw [cv_map_ptree_loc]
    simp [map_ptree_loc,from_list,cv_ispair,c2b,cv_fst,cv_snd,ih]
    cases a <;> simp [ptree_loc,cv_ptree_loc,from_grammar_grammar_parsetree,from_grammar_grammar_symbol,from_pair,from_option,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

theorem cv_merge_list_locs_thm :
    ∀ v, from_location_location_locs (merge_list_locs v) = cv_merge_list_locs (from_list from_location_location_locs v) := by
  intro l
  induction l using merge_list_locs.induct with
  | case1 => rw [merge_list_locs, from_list, cv_merge_list_locs]; rfl
  | case2 => rw [merge_list_locs, from_list, from_list, cv_merge_list_locs]
  | case3 a b =>
    rw [merge_list_locs,from_list,from_list,from_list,cv_merge_list_locs]
    cases a; cases b
    simp [cv_merge_locs,merge_locs,from_location_location_locs,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]
  | case4 a b t h ih =>
    cases t with
    | nil => contradiction
    | cons c cs =>
      rw [merge_list_locs,from_list,from_list,from_list,cv_merge_list_locs]
      simpa [from_list] using ih
      exact h

theorem cv_mkNd_fo_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (f_b : β → cv) :
    ∀ nt l, from_grammar_grammar_parsetree f_a f_b from_location_location_locs (mkNd_fo nt l) =
    cv_mkNd_fo (from_sum f_b cv.Num nt) (from_list (from_grammar_grammar_parsetree f_a f_b from_location_location_locs) l) := by
  intro nt l
  have aux : from_grammar_grammar_parsetree___1 f_a f_b from_location_location_locs l =
      from_list (from_grammar_grammar_parsetree f_a f_b from_location_location_locs) l := by
    induction l <;> simp_all [from_grammar_grammar_parsetree___1,from_list]
  simp [mkNd_fo,cv_mkNd_fo,from_grammar_grammar_parsetree,from_pair,ptree_list_loc,cv_ptree_list_loc,
    map_ptree_loc_thm,cv_merge_list_locs_thm,aux]
  rw [cv_map_ptree_loc_thm]

end Aux.M8PartD
namespace pegexec_cml_fo
open HOL gram tokens tokenUtils mlstring location grammar peg
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false

theorem cv_foldl_DType_aux_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ acc v, from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs (foldl_DType_aux acc v) =
    cv_foldl_DType_aux (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs acc)
      (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) := by
  intro acc v
  induction v generalizing acc with
  | nil => rw [cv_foldl_DType_aux]; simp [foldl_DType_aux,from_list,cv_ispair,c2b]
  | cons a v ih =>
    rw [cv_foldl_DType_aux]
    all_goals simp [foldl_DType_aux,ih,Aux.M8PartD.cv_mkNd_fo_thm,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,from_sum,mkNT,from_gram_gram_MMLnonT]

/- HOL4: from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) (foldl_DType_fo v) =
cv_foldl_DType_fo (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) -/
theorem cv_foldl_DType_fo_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ v, from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) (foldl_DType_fo v) =
    cv_foldl_DType_fo (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) := by
  intro l; cases l <;>
    simp [foldl_DType_fo,cv_foldl_DType_fo,cv_foldl_DType_aux_thm,Aux.M8PartD.cv_mkNd_fo_thm,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,from_sum,mkNT,from_gram_gram_MMLnonT]

/- HOL4: from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs (foldl_Eapp_aux acc v) =
cv_foldl_Eapp_aux (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs acc)
  (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) -/
theorem cv_foldl_Eapp_aux_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ acc v, from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs (foldl_Eapp_aux acc v) =
    cv_foldl_Eapp_aux (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs acc)
      (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) := by
  intro acc v
  induction v generalizing acc with
  | nil => rw [cv_foldl_Eapp_aux]; simp [foldl_Eapp_aux,from_list,cv_ispair,c2b]
  | cons a v ih =>
    rw [cv_foldl_Eapp_aux]
    all_goals simp [foldl_Eapp_aux,ih,Aux.M8PartD.cv_mkNd_fo_thm,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,from_sum,mkNT,from_gram_gram_MMLnonT]

/- HOL4: from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) (foldl_Eapp_fo v) =
cv_foldl_Eapp_fo (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) -/
theorem cv_foldl_Eapp_fo_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ v, from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) (foldl_Eapp_fo v) =
    cv_foldl_Eapp_fo (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) := by
  intro l; cases l <;>
    simp [foldl_Eapp_fo,cv_foldl_Eapp_fo,cv_foldl_Eapp_aux_thm,Aux.M8PartD.cv_mkNd_fo_thm,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,from_sum,mkNT,from_gram_gram_MMLnonT]

/- HOL4: from_tokens_tokens_token (get_token s) = cv_get_token (from_list from_char s) -/
theorem cv_get_token_thm :
    ∀ s, from_tokens_tokens_token (lexer_fun.get_token s) = cv_get_token (from_list from_char s) := by
  exact Aux.M8PartD.enc_get_token

/- HOL4: from_to f_a t_a ⊢ b2c (in_set x v) = cv_in_set (f_a x) (from_list f_a v) -/
theorem cv_in_set_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) :
    ∀ x v, from_to f_a t_a → b2c (in_set x v) = cv_in_set (f_a x) (from_list f_a v) := by
  intro x l h
  have he (a b : α) : f_a a = f_a b ↔ a = b := ⟨fun eq => by rw [← h a,eq,h],congrArg _⟩
  induction l with
  | nil => rw [cv_in_set]; simp [in_set,from_list,b2c,c2b,cv_ispair]
  | cons a t ih =>
    rw [cv_in_set]
    all_goals simp [in_set,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_eq,b2c,he,← ih]
    all_goals by_cases e : x = a <;> simp [e]

/- HOL4: b2c (isAlphaSym v) = cv_isAlphaSym (from_tokens_tokens_token v) -/
theorem cv_isAlphaSym_thm :
    ∀ v, b2c (isAlphaSym v) = cv_isAlphaSym (from_tokens_tokens_token v) := by
  intro v
  cases v <;> simp [isAlphaSym,cv_isAlphaSym,from_tokens_tokens_token,b2c,cv_if,cv_ispair,cv_fst,c2b,cv_lt]

/- HOL4: b2c (isAlpha c) = cv_isAlpha (from_char c) -/
theorem cv_isAlpha_thm :
    ∀ c, b2c (isAlpha c) = cv_isAlpha (from_char c) := by
  exact Aux.M8PartD.cv_isAlpha_thm

/- HOL4: b2c (isCharT v) = cv_isCharT (from_tokens_tokens_token v) -/
theorem cv_isCharT_thm :
    ∀ v, b2c (isCharT v) = cv_isCharT (from_tokens_tokens_token v) := by
  intro v; cases v <;> simp [isCharT,cv_isCharT,from_tokens_tokens_token,b2c,from_option,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: b2c (isInt v) = cv_isInt (from_tokens_tokens_token v) -/
theorem cv_isInt_thm :
    ∀ v, b2c (isInt v) = cv_isInt (from_tokens_tokens_token v) := by
  intro v; cases v <;> simp [isInt,cv_isInt,from_tokens_tokens_token,b2c,from_option,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: b2c (isLongModidT v) = cv_isLongModidT (from_tokens_tokens_token v) -/
end pegexec_cml_fo
namespace Aux.M8PartD
open HOL gram tokens tokenUtils mlstring location grammar peg pegexec_cml_fo
set_option maxHeartbeats 4000000

theorem cv_validModName_thm :
    ∀ s, b2c (validModName s) = cv_validModName (from_mlstring_mlstring_mlstring s) := by
  intro s
  unfold validModName cv_validModName
  rw [← cv_explode_thm _ (explode_pre_theorem s),← cv_get_token_thm]
  have inj : Function.Injective from_mlstring_mlstring_mlstring := by
    rintro ⟨x⟩ ⟨y⟩ h
    simp [from_mlstring_mlstring_mlstring] at h
    have e := string_eq x y
    simp [cv_eq,h,b2c] at e
    by_cases q : x = y <;> simp_all
  cases lexer_fun.get_token (explode s) <;>
    simp [cv_eq,from_tokens_tokens_token,inj.eq_iff]

theorem cv_validModPath_thm :
    ∀ v, b2c (validModPath v) = cv_validModPath (from_tokens_tokens_path v) := by
  intro p
  induction p with
  | End => rw [cv_validModPath]; simp [validModPath,from_tokens_tokens_path,cv_ispair,c2b,b2c]
  | Mod s p ih =>
    rw [cv_validModPath]
    simp [validModPath,from_tokens_tokens_path,cv_ispair,cv_fst,cv_snd,c2b,← ih,← cv_validModName_thm,cv_and]

end Aux.M8PartD
namespace pegexec_cml_fo
open HOL gram tokens tokenUtils mlstring location grammar peg Aux.M8PartD
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false

theorem cv_isLongModidT_thm :
    ∀ v, b2c (isLongModidT v) = cv_isLongModidT (from_tokens_tokens_token v) := by
  intro t
  cases t <;> simp [isLongModidT,cv_isLongModidT,from_tokens_tokens_token,from_pair,
    cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt,← cv_validModPath_thm,← cv_validModName_thm,b2c]
  rename_i p s
  by_cases hp : validModPath p <;> simp [hp]

/- HOL4: b2c (isLongidT v) = cv_isLongidT (from_tokens_tokens_token v) -/
theorem cv_isLongidT_thm :
    ∀ v, b2c (isLongidT v) = cv_isLongidT (from_tokens_tokens_token v) := by
  intro v; cases v <;> simp [isLongidT,cv_isLongidT,from_tokens_tokens_token,b2c,from_option,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: b2c (isLower c) = cv_isLower (from_char c) -/
theorem cv_isLower_thm :
    ∀ c, b2c (isLower c) = cv_isLower (from_char c) := by
  intro c
  simp [isLower,cv_isLower,from_char,b2c,cv_if,cv_sub,cv_lt,c2b,c2n]
  repeat' first | rfl | omega | split

/- HOL4: from_to f_a t_a ⊢ b2c (v ≼ l) = cv_isPREFIX (from_list f_a v) (from_list f_a l) -/
theorem cv_isPREFIX_thm {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) :
    ∀ v l, from_to f_a t_a → b2c (isPREFIX v l) = cv_isPREFIX (from_list f_a v) (from_list f_a l) := by
  intro x l h
  have he (a b : α) : f_a a = f_a b ↔ a = b := ⟨fun eq => by rw [← h a,eq,h],congrArg _⟩
  induction x generalizing l with
  | nil => rw [cv_isPREFIX]; simp [isPREFIX,from_list,b2c,c2b,cv_ispair]
  | cons a t ih =>
    cases l <;> rw [cv_isPREFIX]
    all_goals simp [isPREFIX,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_eq,b2c,he,← ih]
    all_goals rename_i b bs; by_cases e : a = b <;> simp [e]

/- HOL4: b2c (isString v) = cv_isString (from_tokens_tokens_token v) -/
theorem cv_isString_thm :
    ∀ v, b2c (isString v) = cv_isString (from_tokens_tokens_token v) := by
  intro v; cases v <;> simp [isString,cv_isString,from_tokens_tokens_token,b2c,from_option,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: b2c (isTyvarT v) = cv_isTyvarT (from_tokens_tokens_token v) -/
theorem cv_isTyvarT_thm :
    ∀ v, b2c (isTyvarT v) = cv_isTyvarT (from_tokens_tokens_token v) := by
  intro v; cases v <;> simp [isTyvarT,cv_isTyvarT,from_tokens_tokens_token,b2c,from_option,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: b2c (isUpper c) = cv_isUpper (from_char c) -/
theorem cv_isUpper_thm :
    ∀ c, b2c (isUpper c) = cv_isUpper (from_char c) := by
  exact Aux.M8PartD.cv_isUpper_thm

/- HOL4: b2c (isWordT v) = cv_isWordT (from_tokens_tokens_token v) -/
theorem cv_isWordT_thm :
    ∀ v, b2c (isWordT v) = cv_isWordT (from_tokens_tokens_token v) := by
  intro v; cases v <;> simp [isWordT,cv_isWordT,from_tokens_tokens_token,b2c,from_option,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: from_list f_a (map_ptree_loc v) = cv_map_ptree_loc (from_list (from_grammar_grammar_parsetree f_b f_c f_a) v) -/
theorem cv_map_ptree_loc_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) :
    ∀ v, from_list f_a (map_ptree_loc v) = cv_map_ptree_loc (from_list (from_grammar_grammar_parsetree f_b f_c f_a) v) := by
  exact Aux.M8PartD.cv_map_ptree_loc_thm f_a f_b f_c

/- HOL4: from_option f_a (merge_err_option eo ox) = cv_merge_err_option (from_option f_a eo) (from_option f_a ox) -/
theorem cv_merge_err_option_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ eo ox, from_option f_a (merge_err_option eo ox) = cv_merge_err_option (from_option f_a eo) (from_option f_a ox) := by
  intro x y
  cases x <;> cases y <;> simp [merge_err_option,cv_merge_err_option,from_option,cv_if,cv_fst,cv_snd,cv_ispair,c2b]

/- HOL4: from_location_location_locs (merge_list_locs v) = cv_merge_list_locs (from_list from_location_location_locs v) -/
theorem cv_merge_list_locs_thm :
    ∀ v, from_location_location_locs (merge_list_locs v) = cv_merge_list_locs (from_list from_location_location_locs v) := by
  exact Aux.M8PartD.cv_merge_list_locs_thm

/- HOL4: from_location_location_locs (merge_locs v0 v) =
cv_merge_locs (from_location_location_locs v0) (from_location_location_locs v) -/
theorem cv_merge_locs_thm :
    ∀ v0 v, from_location_location_locs (merge_locs v0 v) =
    cv_merge_locs (from_location_location_locs v0) (from_location_location_locs v) := by
  rintro ⟨a,b⟩ ⟨c,d⟩; simp [cv_merge_locs,merge_locs,from_location_location_locs,from_pair,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: from_grammar_grammar_parsetree f_a f_b from_location_location_locs (mkNd_fo nt l) =
cv_mkNd_fo (from_sum f_b cv$Num nt) (from_list (from_grammar_grammar_parsetree f_a f_b from_location_location_locs) l) -/
theorem cv_mkNd_fo_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (f_b : β → cv) :
    ∀ nt l, from_grammar_grammar_parsetree f_a f_b from_location_location_locs (mkNd_fo nt l) =
    cv_mkNd_fo (from_sum f_b cv.Num nt) (from_list (from_grammar_grammar_parsetree f_a f_b from_location_location_locs) l) := by
  exact Aux.M8PartD.cv_mkNd_fo_thm f_a f_b

/- HOL4: from_grammar_grammar_parsetree f_a f_b from_location_location_locs (mk_linfix_fo tgt acc v) =
cv_mk_linfix_fo (from_sum f_b cv$Num tgt) (from_grammar_grammar_parsetree f_a f_b from_location_location_locs acc)
  (from_list (from_grammar_grammar_parsetree f_a f_b from_location_location_locs) v) -/
theorem cv_mk_linfix_fo_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (f_b : β → cv) :
    ∀ tgt acc v, from_grammar_grammar_parsetree f_a f_b from_location_location_locs (mk_linfix_fo tgt acc v) =
    cv_mk_linfix_fo (from_sum f_b cv.Num tgt) (from_grammar_grammar_parsetree f_a f_b from_location_location_locs acc)
      (from_list (from_grammar_grammar_parsetree f_a f_b from_location_location_locs) v) := by
  intro tgt acc v
  induction acc, v using mk_linfix_fo.induct tgt with
  | case1 acc op t xs ih =>
    rw [cv_mk_linfix_fo]
    simp [mk_linfix_fo,ih,cv_mkNd_fo_thm,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b]
  | case2 xs acc h =>
    cases xs with
    | nil => rw [cv_mk_linfix_fo]; simp [mk_linfix_fo,from_list,cv_ispair,c2b]
    | cons a xs =>
      cases xs with
      | nil => rw [cv_mk_linfix_fo]; simp [mk_linfix_fo,from_list,cv_ispair,cv_snd,c2b,cv_if]
      | cons b xs => exact False.elim (h a b xs rfl)

/- HOL4: from_option from_pegexec_cml_fo_pegsym_fo (nt_rule_fo v) = cv_nt_rule_fo (from_sum from_gram_gram_MMLnonT f_a v) -/
theorem cv_nt_rule_fo_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ v, from_option from_pegexec_cml_fo_pegsym_fo (nt_rule_fo v) = cv_nt_rule_fo (from_sum from_gram_gram_MMLnonT f_a v) := by
  intro v
  cases v with
  | inl n =>
    cases n <;> simp [nt_rule_fo,cv_nt_rule_fo,from_sum,from_gram_gram_MMLnonT,
      from_option,from_pegexec_cml_fo_pegsym_fo,from_pegexec_cml_fo_sem_u,
      from_pegexec_cml_fo_sem_b,from_pegexec_cml_fo_token_check,
      from_pegexec_cml_fo_token_alpha_check,from_pegexec_cml_fo_token_symbol_check,
      from_pegexec_cml_fo_token_longid_check,from_pegexec_cml_fo_tok_map,
      from_tokens_tokens_token,from_list,cv_if,cv_ispair,cv_fst,cv_snd,cv_lt,c2b]
    all_goals first | rfl | exact ⟨rfl,rfl⟩
  | inr a => simp [nt_rule_fo,cv_nt_rule_fo,from_sum,cv_if,cv_lt,cv_ispair,cv_fst,cv_snd,c2b,from_option]

/- HOL4: from_list (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs)
  (peg_Ebase_paren_fo l) =
cv_peg_Ebase_paren_fo
  (from_list
     (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs) l) -/
theorem cv_peg_Ebase_paren_fo_thm :
    ∀ l, from_list (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs)
      (peg_Ebase_paren_fo l) =
    cv_peg_Ebase_paren_fo
      (from_list
         (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs) l) := by
  intro l
  let F := from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs
  induction l using List.rec with
  | nil => simp [peg_Ebase_paren_fo,cv_peg_Ebase_paren_fo,F,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b]
  | cons a l ih =>
    cases l with
    | nil => simp [peg_Ebase_paren_fo,cv_peg_Ebase_paren_fo,F,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b]
    | cons b l =>
      cases l with
      | nil => simp [peg_Ebase_paren_fo,cv_peg_Ebase_paren_fo,F,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b]
      | cons c l =>
        cases l with
        | nil => simp [peg_Ebase_paren_fo,cv_peg_Ebase_paren_fo,F,Aux.M8PartD.parse_node,from_sum,mkNT,
            from_gram_gram_MMLnonT,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b]
        | cons d l =>
          cases l with
          | nil => simp [peg_Ebase_paren_fo,cv_peg_Ebase_paren_fo,F,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b]
          | cons e l =>
            cases l with
            | nil =>
              have eqcomma (t : token) : cv_eq (from_tokens_tokens_token t) (cv.Num 7) = b2c (t = CommaT) := by
                cases t <;> simp [from_tokens_tokens_token,cv_eq,b2c]
              cases c with
              | Nd nt children =>
                simp [peg_Ebase_paren_fo,cv_peg_Ebase_paren_fo,destLf,F,from_list,cv_destLf,
                  from_grammar_grammar_parsetree,from_pair,from_option,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]
              | Lf data =>
                rcases data with ⟨sym,loc⟩
                cases sym with
                | NT nt =>
                  simp [peg_Ebase_paren_fo,cv_peg_Ebase_paren_fo,destLf,tokenUtils.destTOK,F,from_list,
                    cv_destLf,cv_destTOK,from_grammar_grammar_parsetree,from_grammar_grammar_symbol,
                    from_pair,from_option,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]
                | TOK tok =>
                  simp only [peg_Ebase_paren_fo,destLf,tokenUtils.destTOK,Option.bind_some]
                  by_cases ht : tok = CommaT <;>
                    simp [ht,cv_peg_Ebase_paren_fo,F,Aux.M8PartD.parse_node,from_sum,mkNT,from_gram_gram_MMLnonT,
                      from_list,cv_destLf,cv_destTOK,from_grammar_grammar_parsetree,from_grammar_grammar_symbol,
                      from_pair,from_option,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt,eqcomma,b2c]
            | cons f l =>
              simp [peg_Ebase_paren_fo,cv_peg_Ebase_paren_fo,F,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b]

/- HOL4: from_pegexec_cml_fo_evalcase_fo (peg_exec_core_fuel fuel i) =
cv_peg_exec_core_fuel (cv$Num fuel) (from_list (from_pair from_tokens_tokens_token from_location_location_locs) i) -/
end pegexec_cml_fo
namespace Aux.M8PartD
open HOL gram tokens tokenUtils mlstring location grammar peg pegexec_cml_fo
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem run_encoding :
    ∀ v anyE tokF tokE notF st, from_pegexec_cml_fo_evalcase_fo (run_peg_fo v anyE tokF tokE notF st) =
    cv_run_peg_fo (cv.Num v) (from_list from_char anyE) (from_list from_char tokF) (from_list from_char tokE)
      (from_list from_char notF) (from_pegexec_cml_fo_evalcase_fo st) := by
  intro n a b c d st
  induction n generalizing st with
  | zero => rw [cv_run_peg_fo]; simp [run_peg_fo,cv_lt,c2b,from_pegexec_cml_fo_evalcase_fo]
  | succ n ih =>
    rw [cv_run_peg_fo]
    cases st <;> simp only [run_peg_fo,ih,cv_corestep_fo_body_thm] <;>
      simp [from_pegexec_cml_fo_evalcase_fo,
      cv_if,cv_ispair,cv_lt,c2b,cv_sub,c2n,cv_fst,cv_snd]

theorem fuel_encoding :
    ∀ fuel e i r eo errs k fk, from_pegexec_cml_fo_evalcase_fo (peg_exec_fuel_fo fuel e i r eo errs k fk) =
    cv_peg_exec_fuel_fo (cv.Num fuel) (from_pegexec_cml_fo_pegsym_fo e)
      (from_list (from_pair from_tokens_tokens_token from_location_location_locs) i)
      (from_list
         (from_option
            (from_list
               (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs)))
         r) (from_option (from_pair from_location_location_locs (from_list from_char)) eo)
      (from_list (from_pair from_location_location_locs (from_list from_char)) errs) (from_pegexec_cml_fo_kont_fo k)
      (from_pegexec_cml_fo_kont_fo fk) := by
  intro fuel e i r eo errs k fk
  unfold peg_exec_fuel_fo
  rw [run_encoding]
  rfl

end Aux.M8PartD
namespace pegexec_cml_fo
open HOL gram tokens tokenUtils mlstring location grammar peg
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false

theorem cv_peg_exec_core_fuel_thm :
    ∀ fuel i, from_pegexec_cml_fo_evalcase_fo (peg_exec_core_fuel fuel i) =
    cv_peg_exec_core_fuel (cv.Num fuel) (from_list (from_pair from_tokens_tokens_token from_location_location_locs) i) := by
  intro fuel i
  unfold peg_exec_core_fuel
  rw [Aux.M8PartD.fuel_encoding]
  rfl

/- HOL4: from_pegexec_cml_fo_evalcase_fo (peg_exec_fuel_fo fuel e i r eo errs k fk) =
cv_peg_exec_fuel_fo (cv$Num fuel) (from_pegexec_cml_fo_pegsym_fo e)
  (from_list (from_pair from_tokens_tokens_token from_location_location_locs) i)
  (from_list
     (from_option
        (from_list
           (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs)))
     r) (from_option (from_pair from_location_location_locs (from_list from_char)) eo)
  (from_list (from_pair from_location_location_locs (from_list from_char)) errs) (from_pegexec_cml_fo_kont_fo k)
  (from_pegexec_cml_fo_kont_fo fk) -/
theorem cv_peg_exec_fuel_fo_thm :
    ∀ fuel e i r eo errs k fk, from_pegexec_cml_fo_evalcase_fo (peg_exec_fuel_fo fuel e i r eo errs k fk) =
    cv_peg_exec_fuel_fo (cv.Num fuel) (from_pegexec_cml_fo_pegsym_fo e)
      (from_list (from_pair from_tokens_tokens_token from_location_location_locs) i)
      (from_list
         (from_option
            (from_list
               (from_grammar_grammar_parsetree from_tokens_tokens_token from_gram_gram_MMLnonT from_location_location_locs)))
         r) (from_option (from_pair from_location_location_locs (from_list from_char)) eo)
      (from_list (from_pair from_location_location_locs (from_list from_char)) errs) (from_pegexec_cml_fo_kont_fo k)
      (from_pegexec_cml_fo_kont_fo fk) := by
  exact Aux.M8PartD.fuel_encoding

/- HOL4: from_pair (from_list f_a) (from_list (from_option f_a)) (poplist_aux acc v) =
cv_poplist_aux (from_list f_a acc) (from_list (from_option f_a) v) -/
theorem cv_poplist_aux_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ acc v, from_pair (from_list f_a) (from_list (from_option f_a)) (poplist_aux acc v) =
    cv_poplist_aux (from_list f_a acc) (from_list (from_option f_a) v) := by
  intro acc v
  induction v generalizing acc with
  | nil => rw [cv_poplist_aux]; simp [poplist_aux,from_pair,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b]
  | cons a v ih =>
    rw [cv_poplist_aux]
    cases a <;> simp [poplist_aux,from_option,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,← ih]
    · rfl
    · simpa [from_list] using ih (_::acc)

/- HOL4: from_list (from_option (from_list f_a)) (poplistval l) = cv_poplistval (from_list (from_option (from_list f_a)) l) -/
theorem cv_poplistval_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ l, from_list (from_option (from_list f_a)) (poplistval l) = cv_poplistval (from_list (from_option (from_list f_a)) l) := by
  intro l
  unfold poplistval cv_poplistval
  have h := cv_poplist_aux_thm (from_list f_a) [] l
  cases e : poplist_aux [] l with
  | mk vs rs =>
    rw [e] at h
    simp [from_list,from_pair] at h
    simp [← h,from_option,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_eval_fold_thm]

/- HOL4: from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) (ptPapply0_fo c v) =
cv_ptPapply0_fo (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs c)
  (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) -/
theorem cv_ptPapply0_fo_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ c v, from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) (ptPapply0_fo c v) =
    cv_ptPapply0_fo (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs c)
      (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) := by
  intro acc v
  induction v generalizing acc with
  | nil => rw [cv_ptPapply0_fo]; simp [ptPapply0_fo,from_list,cv_ispair,c2b]
  | cons a v ih =>
    cases v <;> rw [cv_ptPapply0_fo]
    all_goals simp [ptPapply0_fo,ih,Aux.M8PartD.cv_mkNd_fo_thm,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,from_sum,mkNT,from_gram_gram_MMLnonT]

/- HOL4: from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) (ptPapply_fo v) =
cv_ptPapply_fo (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) -/
theorem cv_ptPapply_fo_thm {α : Type} [Nonempty α] (f_a : α → cv) :
    ∀ v, from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) (ptPapply_fo v) =
    cv_ptPapply_fo (from_list (from_grammar_grammar_parsetree f_a from_gram_gram_MMLnonT from_location_location_locs) v) := by
  rintro (_|⟨a,_|⟨b,t⟩⟩) <;>
    simp [ptPapply_fo,cv_ptPapply_fo,cv_ptPapply0_fo_thm,Aux.M8PartD.cv_mkNd_fo_thm,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b,from_sum,mkNT,from_gram_gram_MMLnonT]

/- HOL4: from_location_location_locs (ptree_list_loc l) =
cv_ptree_list_loc (from_list (from_grammar_grammar_parsetree f_a f_b from_location_location_locs) l) -/
theorem cv_ptree_list_loc_thm {α β : Type} [Nonempty α] [Nonempty β] (f_a : α → cv) (f_b : β → cv) :
    ∀ l, from_location_location_locs (ptree_list_loc l) =
    cv_ptree_list_loc (from_list (from_grammar_grammar_parsetree f_a f_b from_location_location_locs) l) := by
  intro l
  rw [ptree_list_loc,cv_ptree_list_loc,map_ptree_loc_thm,cv_merge_list_locs_thm,cv_map_ptree_loc_thm]

/- HOL4: f_a (ptree_loc v) = cv_ptree_loc (from_grammar_grammar_parsetree f_b f_c f_a v) -/
theorem cv_ptree_loc_thm {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f_a : α → cv) (f_b : β → cv) (f_c : γ → cv) :
    ∀ v, f_a (ptree_loc v) = cv_ptree_loc (from_grammar_grammar_parsetree f_b f_c f_a v) := by
  intro v; cases v <;> simp [ptree_loc,cv_ptree_loc,from_grammar_grammar_parsetree,from_grammar_grammar_symbol,from_pair,from_option,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]

/- HOL4: from_pegexec_cml_fo_evalcase_fo (run_peg_fo v anyE tokF tokE notF st) =
cv_run_peg_fo (cv$Num v) (from_list from_char anyE) (from_list from_char tokF) (from_list from_char tokE)
  (from_list from_char notF) (from_pegexec_cml_fo_evalcase_fo st) -/
theorem cv_run_peg_fo_thm :
    ∀ v anyE tokF tokE notF st, from_pegexec_cml_fo_evalcase_fo (run_peg_fo v anyE tokF tokE notF st) =
    cv_run_peg_fo (cv.Num v) (from_list from_char anyE) (from_list from_char tokF) (from_list from_char tokE)
      (from_list from_char notF) (from_pegexec_cml_fo_evalcase_fo st) := by
  exact Aux.M8PartD.run_encoding

/- HOL4: from_location_location_locs (sloc_pexec i) =
cv_sloc_pexec (from_list (from_pair from_tokens_tokens_token from_location_location_locs) i) -/
theorem cv_sloc_pexec_thm :
    ∀ i, from_location_location_locs (sloc_pexec i) =
    cv_sloc_pexec (from_list (from_pair from_tokens_tokens_token from_location_location_locs) i) := by
  rintro (_|⟨⟨t,l⟩,ts⟩)
  · simp [sloc_pexec,EOF_fo,cv_sloc_pexec,from_location_location_locs,from_location_location_locn,from_pair,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b]
  · simp [sloc_pexec,cv_sloc_pexec,from_pair,from_list,cv_if,cv_ispair,cv_fst,cv_snd,c2b]

/- HOL4: cv$Num (strlen v) = cv_strlen (from_mlstring_mlstring_mlstring v) -/
theorem cv_strlen_thm :
    ∀ v, cv.Num (strlen v) = cv_strlen (from_mlstring_mlstring_mlstring v) := by
  rintro ⟨s⟩; simp [cv_strlen,from_mlstring_mlstring_mlstring,strlen,cv_if,cv_ispair,cv_fst,cv_snd,c2b,cv_lt,cv_LENGTH_thm]
  exact cv_LENGTH_thm from_char s

/- HOL4: strsub_pre v n ⇒ from_char (strsub v n) = cv_strsub (from_mlstring_mlstring_mlstring v) (cv$Num n) -/
theorem cv_strsub_thm :
    ∀ v n, strsub_pre v n → from_char (strsub v n) = cv_strsub (from_mlstring_mlstring_mlstring v) (cv.Num n) := by
  exact Aux.M8PartD.cv_strsub_thm

/- HOL4: from_location_location_locs unknown_loc = cv_unknown_loc (cv$Num 0) -/
theorem cv_unknown_loc_thm :
    from_location_location_locs unknown_loc = cv_unknown_loc (cv.Num 0) := by
  rfl

/- HOL4: b2c (validAddSym_alt s) = cv_validAddSym_alt (from_list from_char s) -/
end pegexec_cml_fo
namespace Aux.M8PartD
open HOL pegexec_cml_fo


end Aux.M8PartD
namespace pegexec_cml_fo
open HOL gram tokens tokenUtils mlstring location grammar peg Aux.M8PartD

theorem cv_validAddSym_alt_thm :
    ∀ s, b2c (validAddSym_alt s) = cv_validAddSym_alt (from_list from_char s) := by
  intro s
  cases s with
  | nil => simp [validAddSym_alt,cv_validAddSym_alt,from_list,cv_if,cv_ispair,b2c,c2b]
  | cons c t =>
    simp only [validAddSym_alt,cv_validAddSym_alt,from_list,cv_ispair,cv_fst,cv_snd]
    rw [show cv.Pair (cv.Num 43) (cv.Pair (cv.Num 45) (cv.Pair (cv.Num 94) (cv.Num 0))) =
      from_list from_char [chr '+',chr '-',CHR 94] by rfl,
      ← cv_in_set_thm from_char to_char _ _ char_inverse]
    have ec : cv_eq (from_char c) (cv.Num 124) = b2c (c = chr '|') := by
      have inj : Function.Injective from_char := Function.LeftInverse.injective (show Function.LeftInverse to_char from_char from char_inverse)
      change cv_eq _ (from_char (chr '|')) = _
      rw [cv_eq,inj.eq_iff]
    rw [ec,show cv_eq (from_list from_char t) (cv.Num 0) = b2c (t = []) from string_eq t [],cv_not,cv_and,cv_or]
    simp [cv_if,c2b]

/- HOL4: b2c (validListSym s) = cv_validListSym (from_list from_char s) -/
theorem cv_validListSym_thm :
    ∀ s, b2c (validListSym s) = cv_validListSym (from_list from_char s) := by
  intro s
  unfold validListSym cv_validListSym
  rw [show cv.Pair (cv.Num 64) (cv.Num 0) = from_list from_char (lit "@") by rfl]
  rw [show cv.Pair (cv.Num 58) (cv.Num 0) = from_list from_char (lit ":") by rfl]
  rw [show cv.Pair (cv.Num 58) (cv.Pair (cv.Num 61) (cv.Num 0)) = from_list from_char (lit ":=") by rfl]
  simp only [← cv_isPREFIX_thm from_char to_char _ _ char_inverse,← cv_LENGTH_thm,
    string_eq,cv_not,cv_ge_two,cv_or,cv_and,ne_eq]

/- HOL4: b2c (validModName s) = cv_validModName (from_mlstring_mlstring_mlstring s) -/
theorem cv_validModName_thm :
    ∀ s, b2c (validModName s) = cv_validModName (from_mlstring_mlstring_mlstring s) := by
  exact Aux.M8PartD.cv_validModName_thm

/- HOL4: b2c (validModPath v) = cv_validModPath (from_tokens_tokens_path v) -/
theorem cv_validModPath_thm :
    ∀ v, b2c (validModPath v) = cv_validModPath (from_tokens_tokens_path v) := by
  exact Aux.M8PartD.cv_validModPath_thm

/- HOL4: b2c (validMultSym s) = cv_validMultSym (from_list from_char s) -/
theorem cv_validMultSym_thm :
    ∀ s, b2c (validMultSym s) = cv_validMultSym (from_list from_char s) := by
  intro s
  unfold validMultSym cv_validMultSym
  rw [show cv.Pair (cv.Num 47) (cv.Num 0) = from_list from_char (lit "/") by rfl]
  rw [show cv.Pair (cv.Num 42) (cv.Num 0) = from_list from_char (lit "*") by rfl]
  rw [show cv.Pair (cv.Num 37) (cv.Num 0) = from_list from_char (lit "%") by rfl]
  rw [show cv.Pair (cv.Num 38) (cv.Num 0) = from_list from_char (lit "&") by rfl]
  simp only [← cv_isPREFIX_thm from_char to_char _ _ char_inverse,← cv_LENGTH_thm,
    string_eq,cv_not,cv_ge_two,cv_or,cv_and,ne_eq]

/- HOL4: b2c (validPrefixSym s) = cv_validPrefixSym (from_list from_char s) -/
theorem cv_validPrefixSym_thm :
    ∀ s, b2c (validPrefixSym s) = cv_validPrefixSym (from_list from_char s) := by
  intro s
  unfold validPrefixSym cv_validPrefixSym
  rw [show cv.Pair (cv.Num 126) (cv.Num 0) = from_list from_char (lit "~") by rfl]
  rw [show cv.Pair (cv.Num 33) (cv.Num 0) = from_list from_char (lit "!") by rfl]
  rw [show cv.Pair (cv.Num 63) (cv.Num 0) = from_list from_char (lit "?") by rfl]
  simp only [← cv_isPREFIX_thm from_char to_char _ _ char_inverse,← cv_LENGTH_thm,
    string_eq,cv_not,cv_ge_two,cv_or,cv_and,ne_eq]

/- HOL4: b2c (validRelSym s) = cv_validRelSym (from_list from_char s) -/
theorem cv_validRelSym_thm :
    ∀ s, b2c (validRelSym s) = cv_validRelSym (from_list from_char s) := by
  intro s
  unfold validRelSym cv_validRelSym
  rw [show cv.Pair (cv.Num 60) (cv.Num 0) = from_list from_char (lit "<") by rfl]
  rw [show cv.Pair (cv.Num 62) (cv.Num 0) = from_list from_char (lit ">") by rfl]
  rw [show cv.Pair (cv.Num 61) (cv.Num 0) = from_list from_char (lit "=") by rfl]
  rw [show cv.Pair (cv.Num 126) (cv.Num 0) = from_list from_char (lit "~") by rfl]
  simp only [← cv_isPREFIX_thm from_char to_char _ _ char_inverse,← cv_LENGTH_thm,
    string_eq,cv_not,cv_ge_two,cv_or,cv_and,ne_eq]

end pegexec_cml_fo

