/-
  Translation of CakeML `semantics/tokensScript.sml` (milestone 1).
  Everything of HOL4 theory `tokens` is in namespace `tokens`; constructors are exported.
-/
import CakeML.Basis.Pure.Mlstring
open Classical

noncomputable section

namespace tokens
open HOL mlstring

/- HOL4: Datatype:
  path = Mod mlstring path | End -/
inductive path where
  | Mod : mlstring → path → path
  | End : path
  deriving Inhabited

export path (Mod End)

/- HOL4: Datatype:
  token =
    WhitespaceT num | NewlineT | LexErrorT
  | HashT | LparT | RparT | StarT | CommaT | ArrowT | DotsT | ColonT | SealT
  | SemicolonT | EqualsT | DarrowT | LbrackT | RbrackT | UnderbarT | LbraceT
  | BarT | RbraceT | AndT | AndalsoT | AsT | CaseT | DatatypeT
  | ElseT | EndT | EqtypeT | ExceptionT | FnT | FunT | HandleT | IfT
  | InT | IncludeT | LetT | LocalT | OfT | OpT
  | OpenT | OrelseT | RaiseT | RecT | SharingT | SigT | SignatureT | StructT
  | StructureT | ThenT | TypeT | ValT | WhereT | WhileT | WithT | WithtypeT
  | IntT int
  | HexintT mlstring
  | WordT num
  | RealT mlstring
  | StringT mlstring
  | CharT char
  | TyvarT mlstring
  | AlphaT mlstring
  | SymbolT mlstring
  | LongidT path mlstring
  | FFIT mlstring
  | REPLIDT mlstring -/
inductive token where
  | WhitespaceT : Nat → token
  | NewlineT | LexErrorT
  | HashT | LparT | RparT | StarT | CommaT | ArrowT | DotsT | ColonT | SealT
  | SemicolonT | EqualsT | DarrowT | LbrackT | RbrackT | UnderbarT | LbraceT
  | BarT | RbraceT | AndT | AndalsoT | AsT | CaseT | DatatypeT
  | ElseT | EndT | EqtypeT | ExceptionT | FnT | FunT | HandleT | IfT
  | InT | IncludeT | LetT | LocalT | OfT | OpT
  | OpenT | OrelseT | RaiseT | RecT | SharingT | SigT | SignatureT | StructT
  | StructureT | ThenT | TypeT | ValT | WhereT | WhileT | WithT | WithtypeT
  | IntT : Int → token
  | HexintT : mlstring → token
  | WordT : Nat → token
  | RealT : mlstring → token
  | StringT : mlstring → token
  | CharT : char → token
  | TyvarT : mlstring → token
  | AlphaT : mlstring → token
  | SymbolT : mlstring → token
  | LongidT : path → mlstring → token
  | FFIT : mlstring → token
  | REPLIDT : mlstring → token
  deriving Inhabited

export token (WhitespaceT NewlineT LexErrorT HashT LparT RparT StarT CommaT ArrowT DotsT ColonT SealT
  SemicolonT EqualsT DarrowT LbrackT RbrackT UnderbarT LbraceT BarT RbraceT AndT AndalsoT AsT CaseT
  DatatypeT ElseT EndT EqtypeT ExceptionT FnT FunT HandleT IfT InT IncludeT LetT LocalT OfT OpT
  OpenT OrelseT RaiseT RecT SharingT SigT SignatureT StructT StructureT ThenT TypeT ValT WhereT
  WhileT WithT WithtypeT IntT HexintT WordT RealT StringT CharT TyvarT AlphaT SymbolT LongidT FFIT
  REPLIDT)

end tokens

end
