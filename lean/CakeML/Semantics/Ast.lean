/-
  Translation of CakeML `semantics/astScript.sml` (milestone 1).
  Everything of HOL4 theory `ast` is in namespace `ast`; constructors are exported into `ast`
  (so `ast.Lit`, `ast.Add`, ...). Some constructor names clash with Lean names when `ast` is opened
  (`Add Sub Mul Div Mod Neg And Or Xor Not Char Equal`): write them with dot notation
  (`.Add`, `.Char c`, ...) or qualified (`ast.Add`).
-/
import CakeML.Semantics.Namespace
import CakeML.Basis.Pure.Mlstring
open Classical

noncomputable section

namespace ast
open HOL mlstring «namespace»

/- HOL4: Datatype:
  lit =
    IntLit int
  | Char char
  | StrLit mlstring
  | Word8 word8
  | Word64 word64
  | Float64 word64 -/
inductive lit where
  | IntLit : Int → lit
  | Char : char → lit
  | StrLit : mlstring → lit
  | Word8 : word8 → lit
  | Word64 : word64 → lit
  | Float64 : word64 → lit
  deriving Inhabited

export lit (IntLit Char StrLit Word8 Word64 Float64)

/- HOL4: Datatype:
  shift = Lsl | Lsr | Asr | Ror -/
inductive shift where
  | Lsl | Lsr | Asr | Ror
  deriving Inhabited, DecidableEq

export shift (Lsl Lsr Asr Ror)

/- HOL4: Datatype:
  div_round = TowardsZero | RoundDown -/
inductive div_round where
  | TowardsZero | RoundDown
  deriving Inhabited, DecidableEq

export div_round (TowardsZero RoundDown)

/- HOL4: Datatype:
  arith = Add | Sub | Mul | Div div_round | Mod div_round | Neg | And | Xor | Or | Not
        | Absolute  (* Abs is reserved for Candle *)
        | Sqrt | FMA | Shift shift -/
inductive arith where
  | Add | Sub | Mul
  | Div : div_round → arith
  | Mod : div_round → arith
  | Neg | And | Xor | Or | Not | Absolute | Sqrt | FMA
  | Shift : shift → arith
  deriving Inhabited

export arith (Add Sub Mul Div Mod Neg And Xor Or Not Absolute Sqrt FMA Shift)

/- HOL4: Type modN = “:mlstring”; Type varN = “:mlstring”; Type conN = ``: mlstring``;
   Type typeN = ``: mlstring``; Type tvarN = ``: mlstring`` -/
abbrev modN := mlstring
abbrev varN := mlstring
abbrev conN := mlstring
abbrev typeN := mlstring
abbrev tvarN := mlstring

/- HOL4: Datatype:
  word_size = W8 | W64 -/
inductive word_size where
  | W8 | W64
  deriving Inhabited, DecidableEq

export word_size (W8 W64)

/- HOL4: Datatype:
  thunk_mode = Evaluated | NotEvaluated -/
inductive thunk_mode where
  | Evaluated | NotEvaluated
  deriving Inhabited, DecidableEq

export thunk_mode (Evaluated NotEvaluated)

/- HOL4: Datatype:
  thunk_op =
    AllocThunk thunk_mode
  | UpdateThunk thunk_mode
  | ForceThunk -/
inductive thunk_op where
  | AllocThunk : thunk_mode → thunk_op
  | UpdateThunk : thunk_mode → thunk_op
  | ForceThunk : thunk_op
  deriving Inhabited

export thunk_op (AllocThunk UpdateThunk ForceThunk)

/- HOL4: Datatype:
  opb = Lt | Gt | Leq | Geq -/
inductive opb where
  | Lt | Gt | Leq | Geq
  deriving Inhabited, DecidableEq

export opb (Lt Gt Leq Geq)

/- HOL4: Datatype:
  test = Equal | Compare opb | AltCompare opb -/
inductive test where
  | Equal : test
  | Compare : opb → test
  | AltCompare : opb → test
  deriving Inhabited

export test (Equal Compare AltCompare)

/- HOL4: Datatype:
  prim_type = BoolT
            | IntT
            | CharT
            | StrT
            | WordT word_size
            | Float64T -/
inductive prim_type where
  | BoolT | IntT | CharT | StrT
  | WordT : word_size → prim_type
  | Float64T : prim_type
  deriving Inhabited

export prim_type (BoolT IntT CharT StrT WordT Float64T)

/- HOL4: Datatype:
  op =
    Arith arith prim_type | UnsafeIndexArith arith | UnsafeIndexTest test | FromTo prim_type prim_type
  | Equality | PolyCompare | PtrEq | Test test prim_type | Opapp | Opassign | Opref | Opderef
  | Aw8alloc | Aw8sub | Aw8length | Aw8ScanEq | Aw8ScanNeq | Aw8update | Aw8subBit | Aw8updateBit
  | CopyStrStr | CopyStrAw8 | CopyAw8Str | CopyAw8Aw8 | CopyVecVec | CopyVecArr | CopyArrVec | CopyArrArr
  | XorAw8Str_unsafe | Implode | Explode | Strsub | Strlen | StrScanEq | StrScanNeq | Strcat
  | VfromList | Vsub | Vlength | Aalloc | AallocEmpty | AallocFixed | Asub | Alength | Aupdate
  | Strsub_unsafe | Vsub_unsafe | Asub_unsafe | Aupdate_unsafe | Aw8sub_unsafe | Aw8update_unsafe
  | Aw8subBit_unsafe | Aw8updateBit_unsafe | ThunkOp thunk_op | ListAppend | ConfigGC | FFI mlstring
  | Eval | Env_id
  (comments of the source omitted) -/
inductive op where
  | Arith : arith → prim_type → op
  | UnsafeIndexArith : arith → op
  | UnsafeIndexTest : test → op
  | FromTo : prim_type → prim_type → op
  | Equality | PolyCompare | PtrEq
  | Test : test → prim_type → op
  | Opapp | Opassign | Opref | Opderef
  | Aw8alloc | Aw8sub | Aw8length | Aw8ScanEq | Aw8ScanNeq | Aw8update | Aw8subBit | Aw8updateBit
  | CopyStrStr | CopyStrAw8 | CopyAw8Str | CopyAw8Aw8
  | CopyVecVec | CopyVecArr | CopyArrVec | CopyArrArr
  | XorAw8Str_unsafe
  | Implode | Explode | Strsub | Strlen | StrScanEq | StrScanNeq | Strcat
  | VfromList | Vsub | Vlength
  | Aalloc | AallocEmpty | AallocFixed | Asub | Alength | Aupdate
  | Strsub_unsafe | Vsub_unsafe | Asub_unsafe | Aupdate_unsafe | Aw8sub_unsafe | Aw8update_unsafe
  | Aw8subBit_unsafe | Aw8updateBit_unsafe
  | ThunkOp : thunk_op → op
  | ListAppend | ConfigGC
  | FFI : mlstring → op
  | Eval | Env_id
  deriving Inhabited

export op (Arith UnsafeIndexArith UnsafeIndexTest FromTo Equality PolyCompare PtrEq Test Opapp Opassign
  Opref Opderef Aw8alloc Aw8sub Aw8length Aw8ScanEq Aw8ScanNeq Aw8update Aw8subBit Aw8updateBit
  CopyStrStr CopyStrAw8 CopyAw8Str CopyAw8Aw8 CopyVecVec CopyVecArr CopyArrVec CopyArrArr
  XorAw8Str_unsafe Implode Explode Strsub Strlen StrScanEq StrScanNeq Strcat VfromList Vsub Vlength
  Aalloc AallocEmpty AallocFixed Asub Alength Aupdate Strsub_unsafe Vsub_unsafe Asub_unsafe
  Aupdate_unsafe Aw8sub_unsafe Aw8update_unsafe Aw8subBit_unsafe Aw8updateBit_unsafe ThunkOp
  ListAppend ConfigGC FFI Eval Env_id)

/- HOL4: Datatype:
 ast_t =
    Atvar tvarN
  | Atfun ast_t ast_t
  | Attup (ast_t list)
  | Atapp (ast_t list) ((modN, typeN) id) -/
inductive ast_t where
  | Atvar : tvarN → ast_t
  | Atfun : ast_t → ast_t → ast_t
  | Attup : List ast_t → ast_t
  | Atapp : List ast_t → id modN typeN → ast_t

export ast_t (Atvar Atfun Attup Atapp)

instance : Inhabited ast_t := ⟨Attup []⟩

/- HOL4: Datatype:
 pat =
    Pany
  | Pvar varN
  | Plit lit
  | Pcon (((modN, conN) id) option) (pat list)
  | Pref pat
  | Pas pat varN
  | Ptannot pat ast_t -/
inductive pat where
  | Pany : pat
  | Pvar : varN → pat
  | Plit : lit → pat
  | Pcon : Option (id modN conN) → List pat → pat
  | Pref : pat → pat
  | Pas : pat → varN → pat
  | Ptannot : pat → ast_t → pat

export pat (Pany Pvar Plit Pcon Pref Pas Ptannot)

instance : Inhabited pat := ⟨Pany⟩

/- HOL4: Datatype:
  lop = Andalso | Orelse -/
inductive lop where
  | Andalso | Orelse
  deriving Inhabited, DecidableEq

export lop (Andalso Orelse)

/- HOL4: Datatype:
  locs = NoLocs | Locs (int # int) (int # int) -/
inductive locs where
  | NoLocs : locs
  | Locs : Int × Int → Int × Int → locs
  deriving Inhabited

export locs (NoLocs Locs)

/- HOL4: Datatype:
  shape_assert =
    AnyA
  | PrimA prim_type
  | ConsA ((modN, conN) id)
  | TupleA (shape_assert list)
  | ListA shape_assert -/
inductive shape_assert where
  | AnyA : shape_assert
  | PrimA : prim_type → shape_assert
  | ConsA : id modN conN → shape_assert
  | TupleA : List shape_assert → shape_assert
  | ListA : shape_assert → shape_assert

export shape_assert (AnyA PrimA ConsA TupleA ListA)

instance : Inhabited shape_assert := ⟨AnyA⟩

/- HOL4: Datatype:
 exp =
    Raise exp
  | Handle exp ((pat # exp) list)
  | Lit lit
  | Con (((modN, conN)id)option) (exp list)
  | Ident ((modN, varN) id)
  | Fun varN exp
  | App op (exp list)
  | Log lop exp exp
  | If exp exp exp
  | Mat exp ((pat # exp) list)
  | Let (varN option) exp exp
  | Letrec ((varN # varN # exp) list) exp
  | Tannot exp ast_t
  | Lannot exp locs
  | Open (modN list) exp
  | Assert exp shape_assert
  (comments of the source omitted) -/
inductive exp where
  | Raise : exp → exp
  | Handle : exp → List (pat × exp) → exp
  | Lit : lit → exp
  | Con : Option (id modN conN) → List exp → exp
  | Ident : id modN varN → exp
  | Fun : varN → exp → exp
  | App : op → List exp → exp
  | Log : lop → exp → exp → exp
  | If : exp → exp → exp → exp
  | Mat : exp → List (pat × exp) → exp
  | Let : Option varN → exp → exp → exp
  | Letrec : List (varN × varN × exp) → exp → exp
  | Tannot : exp → ast_t → exp
  | Lannot : exp → locs → exp
  | Open : List modN → exp → exp
  | Assert : exp → shape_assert → exp

export exp (Raise Handle Lit Con Ident Fun App Log If Mat Let Letrec Tannot Lannot Open Assert)

instance : Inhabited exp := ⟨Con none []⟩

/- HOL4: Overload Var = “Ident” -/
abbrev Var : id modN varN → exp := Ident

/- HOL4: Type type_def = ``: ( tvarN list # typeN # (conN # ast_t list) list) list`` -/
abbrev type_def := List (List tvarN × typeN × List (conN × List ast_t))

/- HOL4: Datatype:
 dec =
    Dlet locs pat exp
  | Dletrec locs ((varN # varN # exp) list)
  | Dtype locs type_def
  | Dtabbrev locs (tvarN list) typeN ast_t
  | Dexn locs conN (ast_t list)
  | Dmod modN (dec list)
  | Dlocal (dec list) (dec list)
  | Denv tvarN
  | Dopen locs (modN list)
  (comments of the source omitted) -/
inductive dec where
  | Dlet : locs → pat → exp → dec
  | Dletrec : locs → List (varN × varN × exp) → dec
  | Dtype : locs → type_def → dec
  | Dtabbrev : locs → List tvarN → typeN → ast_t → dec
  | Dexn : locs → conN → List ast_t → dec
  | Dmod : modN → List dec → dec
  | Dlocal : List dec → List dec → dec
  | Denv : tvarN → dec
  | Dopen : locs → List modN → dec

export dec (Dlet Dletrec Dtype Dtabbrev Dexn Dmod Dlocal Denv Dopen)

instance : Inhabited dec := ⟨Dlocal [] []⟩

/- HOL4: Definition dopen_free_dec_def:
  (dopen_free_dec (Dlet locs p e) = T) /\
  (dopen_free_dec (Dletrec locs funs) = T) /\
  (dopen_free_dec (Dtype locs tdefs) = T) /\
  (dopen_free_dec (Dtabbrev locs tvs tn t) = T) /\
  (dopen_free_dec (Dexn locs cn ts) = T) /\
  (dopen_free_dec (Denv n) = T) /\
  (dopen_free_dec (Dopen locs path) = F) /\
  (dopen_free_dec (Dmod mn ds) = EVERY dopen_free_dec ds) /\
  (dopen_free_dec (Dlocal lds ds) =
     (EVERY dopen_free_dec lds /\ EVERY dopen_free_dec ds)) -/
def dopen_free_dec : dec → Prop
  | Dlet _ _ _ => True
  | Dletrec _ _ => True
  | Dtype _ _ => True
  | Dtabbrev _ _ _ _ => True
  | Dexn _ _ _ => True
  | Denv _ => True
  | Dopen _ _ => False
  | Dmod _ ds => EVERY dopen_free_dec ds
  | Dlocal lds ds => EVERY dopen_free_dec lds ∧ EVERY dopen_free_dec ds
decreasing_by hol_decr

/- HOL4: Definition pat_bindings_def:
  pat_bindings Pany = [] ∧
  pat_bindings (Pvar n) = [n] ∧
  pat_bindings (Plit l) = [] ∧
  pat_bindings (Pcon v0 ps) = pats_bindings ps ∧
  pat_bindings (Pref p) = pat_bindings p ∧
  pat_bindings (Pas p i) = pat_bindings p ++ [i] ∧
  pat_bindings (Ptannot p v1) = pat_bindings p ∧
  pats_bindings [] = [] ∧
  pats_bindings (p::ps) = pats_bindings ps ++ pat_bindings p -/
mutual
def pat_bindings : pat → List varN
  | Pany => []
  | Pvar n => [n]
  | Plit _ => []
  | Pcon _ ps => pats_bindings ps
  | Pref p => pat_bindings p
  | Pas p i => pat_bindings p ++ [i]
  | Ptannot p _ => pat_bindings p
def pats_bindings : List pat → List varN
  | [] => []
  | p :: ps => pats_bindings ps ++ pat_bindings p
end

/- HOL4: Definition every_exp_def[simp]:
  (every_exp p (Raise e) ⇔ p (Raise e) ∧ every_exp p e) ∧
  (every_exp p (Handle e pes) ⇔ p (Handle e pes) ∧ every_exp p e ∧ EVERY (λ(pat,e). every_exp p e) pes) ∧
  (every_exp p (ast$Lit l) ⇔ p (ast$Lit l)) ∧
  (every_exp p (Con cn es) ⇔ p (Con cn es) ∧ EVERY (every_exp p) es) ∧
  (every_exp p (Ident v) ⇔ p (Ident v)) ∧
  (every_exp p (Fun x e) ⇔ p (Fun x e) ∧ every_exp p e) ∧
  (every_exp p (App op es) ⇔ p (App op es) ∧ EVERY (every_exp p) es) ∧
  (every_exp p (Log lop e1 e2) ⇔ p (Log lop e1 e2) ∧ every_exp p e1 ∧ every_exp p e2) ∧
  (every_exp p (If e1 e2 e3) ⇔ p (If e1 e2 e3) ∧ every_exp p e1 ∧ every_exp p e2 ∧ every_exp p e3) ∧
  (every_exp p (Mat e pes) ⇔ p (Mat e pes) ∧ every_exp p e ∧ EVERY (λ(pat,e). every_exp p e) pes) ∧
  (every_exp p (Let x e1 e2) ⇔ p (Let x e1 e2) ∧ every_exp p e1 ∧ every_exp p e2) ∧
  (every_exp p (Tannot e a) ⇔ p (Tannot e a) ∧ every_exp p e) ∧
  (every_exp p (Lannot e a) ⇔ p (Lannot e a) ∧ every_exp p e) ∧
  (every_exp p (Letrec funs e) ⇔ p (Letrec funs e) ∧ every_exp p e ∧ EVERY (λ(n,v,e). every_exp p e) funs) ∧
  (every_exp p (Open path e) ⇔ p (Open path e) ∧ every_exp p e) ∧
  (every_exp p (Assert e sa) ⇔ p (Assert e sa) ∧ every_exp p e)
  (the paired lambdas λ(pat,e). .. and λ(n,v,e). .. are written with projections) -/
def every_exp (p : exp → Prop) : exp → Prop
  | Raise e => p (Raise e) ∧ every_exp p e
  | Handle e pes => p (Handle e pes) ∧ every_exp p e ∧ EVERY (fun pe => every_exp p pe.2) pes
  | Lit l => p (Lit l)
  | Con cn es => p (Con cn es) ∧ EVERY (every_exp p) es
  | Ident v => p (Ident v)
  | Fun x e => p (Fun x e) ∧ every_exp p e
  | App o es => p (App o es) ∧ EVERY (every_exp p) es
  | Log l e1 e2 => p (Log l e1 e2) ∧ every_exp p e1 ∧ every_exp p e2
  | If e1 e2 e3 => p (If e1 e2 e3) ∧ every_exp p e1 ∧ every_exp p e2 ∧ every_exp p e3
  | Mat e pes => p (Mat e pes) ∧ every_exp p e ∧ EVERY (fun pe => every_exp p pe.2) pes
  | Let x e1 e2 => p (Let x e1 e2) ∧ every_exp p e1 ∧ every_exp p e2
  | Tannot e a => p (Tannot e a) ∧ every_exp p e
  | Lannot e a => p (Lannot e a) ∧ every_exp p e
  | Letrec funs e => p (Letrec funs e) ∧ every_exp p e ∧ EVERY (fun f => every_exp p f.2.2) funs
  | Open path e => p (Open path e) ∧ every_exp p e
  | Assert e sa => p (Assert e sa) ∧ every_exp p e
decreasing_by hol_decr

/- HOL4: Definition Seqs_def:
  Seqs [] = Con NONE [] ∧
  Seqs (x::xs) = Let NONE x (Seqs xs) -/
def Seqs : List exp → exp
  | [] => Con none []
  | x :: xs => Let none x (Seqs xs)

/- HOL4: Definition Apps_def:
  Apps f [] = f ∧
  Apps f (x::xs) = Apps (App Opapp [f; x]) xs -/
def Apps : exp → List exp → exp
  | f, [] => f
  | f, x :: xs => Apps (App Opapp [f, x]) xs

/- HOL4: Definition Funs_def:
  Funs [] e = e ∧
  Funs (x::xs) e = Fun x (Funs xs e) -/
def Funs : List varN → exp → exp
  | [], e => e
  | x :: xs, e => Fun x (Funs xs e)

end ast

end
