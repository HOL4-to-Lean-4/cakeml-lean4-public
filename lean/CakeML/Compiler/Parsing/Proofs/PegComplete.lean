import CakeML.Compiler.Parsing.Proofs.PegSound
import CakeML.Compiler.Parsing.Proofs.CmlNTProps
import CakeML.Prelude.RichList
import CakeML.Aux.M3PartD.Peg
import CakeML.Aux.M3PartD.Applications

noncomputable section
open Classical

namespace pegComplete
open HOL tokens mlstring gram gramProps peg cmlPEG grammar location NTproperties

private abbrev FailureAt (n : gram.NT) (i : List (token × locs)) (t : token) (l : locs) (p : locs × HOL.string) :=
  peg_eval cmlPEG.cmlPEG ((t, l) :: i, .nt n HOL.I) (.Failure p.1 p.2)

private def firstSetFailure (n : gram.NT) (t : token) : Prop :=
  ¬ firstSet cmlG [grammar.NT n] t ∧ ¬ peg0 cmlPEG.cmlPEG (.nt n HOL.I) ∧ Gexprs cmlPEG.cmlPEG (.nt n HOL.I)

/- HOL4: ∀N i0 t l.
  t ∉ firstSet cmlG [NT N] ∧ ¬peg0 cmlPEG (nt N I) ∧ nt N I ∈ Gexprs cmlPEG ⇒
  peg_eval cmlPEG ((t,l)::i0,nt N I) (Failure (fFAIL1 N i0 t l) (fFAIL2 N i0 t l)) -/
opaque fFAIL_pick (n : gram.NT) (i : List (token × locs)) (t : token) (l : locs) :
    { p : locs × HOL.string // firstSetFailure n t → (∃ q, FailureAt n i t l q) → FailureAt n i t l p } := by
  by_cases h : firstSetFailure n t ∧ ∃ q, FailureAt n i t l q
  · exact ⟨Classical.choose h.2, fun _ _ => Classical.choose_spec h.2⟩
  · exact ⟨default, fun hg he => False.elim (h ⟨hg, he⟩)⟩

/- HOL4: Failure (fFAIL1 N i0 t l) (fFAIL2 N i0 t l) -/
def fFAIL1 (n : gram.NT) (i : List (token × locs)) (t : token) (l : locs) := (fFAIL_pick n i t l).val.1

/- HOL4: Failure (fFAIL1 N i0 t l) (fFAIL2 N i0 t l) -/
def fFAIL2 (n : gram.NT) (i : List (token × locs)) (t : token) (l : locs) := (fFAIL_pick n i t l).val.2

/- HOL4: sym2peg (TOK tk) = tokeq tk ∧
  sym2peg (NT N) = nt N I -/
def sym2peg : symbol token β → pegsym token β (List mlptree) ε
  | .TOK tk => tokeq tk
  | .NT n => .nt n HOL.I

/- HOL4: (left_insert1 pt (Lf (tk, l)) = Lf (tk, merge_locs (ptree_loc pt) l)) ∧
  (left_insert1 pt (Nd (n,l0) subs) =
     case subs of
         [] => Nd (n, merge_locs (ptree_loc pt) l0) [pt]
       | [x] => mkNd n [mkNd n [pt]; x]
       | x::xs => mkNd n (left_insert1 pt x :: xs)) -/
def left_insert1 (pt : parsetree α β locs) : parsetree α β locs → parsetree α β locs
  | .Lf (tk, l) => .Lf (tk, merge_locs (ptree_loc pt) l)
  | .Nd (n, l) [] => .Nd (n, merge_locs (ptree_loc pt) l) [pt]
  | .Nd (n, _) [x] => mkNd n [mkNd n [pt], x]
  | .Nd (n, _) (x :: y :: ys) => mkNd n (left_insert1 pt x :: y :: ys)

/- HOL4: leftLoc (Locs l1 _) = l1 -/
def leftLoc : locs → locn
  | .Locs l _ => l

/- HOL4: rightLoc (Locs _ l2) = l2 -/
def rightLoc : locs → locn
  | .Locs _ l => l

/- HOL4: leftmost (Lf s) = Lf s ∧
  leftmost (Nd (n,l) args) =
    if args ≠ [] ∧ n = mkNT nTbase then HD args
    else
      case args of
          [] => Nd (n,l) args
        | h::_ => leftmost h -/
def leftmost : parsetree α MMLnonT γ → parsetree α MMLnonT γ
  | .Lf s => .Lf s
  | .Nd p [] => .Nd p []
  | .Nd (n, _) (h :: _) => if n = mkNT nTbase then h else leftmost h

/- HOL4: (left_insert2 pt (Lf (tk, l)) = Lf (tk, merge_locs (ptree_loc pt) l)) ∧
  (left_insert2 pt (Nd (n, l0) subs) =
     case subs of
         [] => Nd(n,merge_locs (ptree_loc pt) l0) [pt]
       | [Nd _  [tyop]] => mkNd n [mkNd n [pt]; tyop]
       | x::ys => mkNd n (left_insert2 pt x :: ys)) -/
def left_insert2 (pt : parsetree α β locs) : parsetree α β locs → parsetree α β locs
  | .Lf (tk, l) => .Lf (tk, merge_locs (ptree_loc pt) l)
  | .Nd (n, l) [] => .Nd (n, merge_locs (ptree_loc pt) l) [pt]
  | .Nd (n, _) [.Nd _ [tyop]] => mkNd n [mkNd n [pt], tyop]
  | .Nd (n, _) (x :: xs) => mkNd n (left_insert2 pt x :: xs)

/- HOL4: (left_insert (Lf (tk,l)) p sep c = Lf (tk,merge_locs (ptree_loc c) l)) ∧
  (left_insert (Nd (n,l) subs) p sep c =
     if n <> p then Nd (n,merge_locs (ptree_loc c) l) subs
     else
       case subs of
           [c0] => mkNd p [mkNd p [c]; sep; c0]
         | [p'; s'; c'] => mkNd p [left_insert p' p sep c; s'; c']
         | _ => Nd (n, merge_locs (ptree_loc c) l) subs) -/
def left_insert (pt : parsetree α β locs) (p : grammar.inf β) (sep c : parsetree α β locs) : parsetree α β locs :=
  match pt with
  | .Lf (tk, l) => .Lf (tk, merge_locs (ptree_loc c) l)
  | .Nd (n, l) subs =>
    if n ≠ p then .Nd (n, merge_locs (ptree_loc c) l) subs else
      match subs with
      | [c0] => mkNd p [mkNd p [c], sep, c0]
      | [p', s', c'] => mkNd p [left_insert p' p sep c, s', c']
      | _ => .Nd (n, merge_locs (ptree_loc c) l) subs

/- HOL4: nestoppers =
     UNIV DIFF ({AndalsoT; ArrowT; BarT; ColonT; HandleT; OrelseT;
                 AlphaT «before»} ∪
                firstSet cmlG [NN nMultOps] ∪
                firstSet cmlG [NN nRelOps] ∪
                firstSet cmlG [NN nListOps] ∪
                firstSet cmlG [NN nAddOps] ∪
                firstSet cmlG [NN nCompOps] ∪
                firstSet cmlG [NN nEbase] ∪ firstSet cmlG [NN nTyOp]) -/
def nestoppers : set token :=
  DIFF UNIV (UNION (LIST_TO_SET [AndalsoT, ArrowT, BarT, ColonT, HandleT, OrelseT, AlphaT (mlit "before")]) (UNION (firstSet cmlG [NN nMultOps]) (UNION (firstSet cmlG [NN nRelOps]) (UNION (firstSet cmlG [NN nListOps]) (UNION (firstSet cmlG [NN nAddOps]) (UNION (firstSet cmlG [NN nCompOps]) (UNION (firstSet cmlG [NN nEbase]) (firstSet cmlG [NN nTyOp]))))))))

/- HOL4: (stoppers nAndFDecls = nestoppers DELETE AndT) ∧
  (stoppers nDconstructor =
     UNIV DIFF ({StarT; OfT; ArrowT; LparT} ∪ firstSet cmlG [NN nTyOp] ∪
                {TyvarT s | T})) ∧
  (stoppers nDecl =
     nestoppers DIFF ({BarT; StarT; AndT; OfT} ∪ {TyvarT s | T})) ∧
  (stoppers nDecls =
     nestoppers DIFF
     ({BarT; StarT; AndT; SemicolonT; FunT; ValT; DatatypeT; OfT; ExceptionT;
       TypeT; LocalT; OpenT; StructureT} ∪ {TyvarT s | T})) ∧
  (stoppers nDType = UNIV DIFF firstSet cmlG [NN nTyOp]) ∧
  (stoppers nDtypeCons =
     UNIV DIFF ({ArrowT; BarT; StarT; OfT; LparT} ∪ firstSet cmlG [NN nTyOp] ∪
                {TyvarT s | T})) ∧
  (stoppers nDtypeDecl =
     UNIV DIFF ({ArrowT; BarT; StarT; OfT; LparT} ∪ firstSet cmlG [NN nTyOp] ∪
                {TyvarT s | T})) ∧
  (stoppers nDtypeDecls =
     UNIV DIFF ({AndT; ArrowT; BarT; StarT; OfT; LparT} ∪ {TyvarT s | T} ∪
                firstSet cmlG [NN nTyOp])) ∧
  (stoppers nE = nestoppers) ∧
  (stoppers nEadd =
     UNIV DIFF (firstSet cmlG [NN nMultOps] ∪
                firstSet cmlG [NN nAddOps] ∪
                firstSet cmlG [NN nEbase])) ∧
  (stoppers nEapp = UNIV DIFF firstSet cmlG [NN nEbase]) ∧
  (stoppers nEbefore =
     UNIV DIFF ({AlphaT «before»} ∪
                firstSet cmlG [NN nCompOps] ∪
                firstSet cmlG [NN nRelOps] ∪
                firstSet cmlG [NN nListOps] ∪
                firstSet cmlG [NN nMultOps] ∪
                firstSet cmlG [NN nAddOps] ∪
                firstSet cmlG [NN nEbase])) ∧
  (stoppers nEcomp =
     UNIV DIFF (firstSet cmlG [NN nCompOps] ∪
                firstSet cmlG [NN nRelOps] ∪
                firstSet cmlG [NN nListOps] ∪
                firstSet cmlG [NN nMultOps] ∪
                firstSet cmlG [NN nAddOps] ∪
                firstSet cmlG [NN nEbase])) ∧
  (stoppers nEhandle = nestoppers) ∧
  (stoppers nElist1 = nestoppers DELETE CommaT) ∧
  (stoppers nElist2 = nestoppers DELETE CommaT) ∧
  (stoppers nElistop = UNIV DIFF (firstSet cmlG [NN nMultOps] ∪
                                  firstSet cmlG [NN nAddOps] ∪
                                  firstSet cmlG [NN nListOps] ∪
                                  firstSet cmlG [NN nEbase])) ∧
  (stoppers nElogicAND =
     UNIV DIFF ({AndalsoT; ColonT; ArrowT; AlphaT «before»} ∪
                firstSet cmlG [NN nCompOps] ∪
                firstSet cmlG [NN nRelOps] ∪
                firstSet cmlG [NN nListOps] ∪
                firstSet cmlG [NN nMultOps] ∪
                firstSet cmlG [NN nAddOps] ∪
                firstSet cmlG [NN nEbase]∪ firstSet cmlG [NN nTyOp])) ∧
  (stoppers nElogicOR =
     UNIV DIFF ({AndalsoT; ColonT; ArrowT; OrelseT; AlphaT «before»} ∪
                firstSet cmlG [NN nCompOps] ∪
                firstSet cmlG [NN nRelOps] ∪
                firstSet cmlG [NN nListOps] ∪
                firstSet cmlG [NN nMultOps] ∪
                firstSet cmlG [NN nAddOps] ∪
                firstSet cmlG [NN nEbase] ∪ firstSet cmlG [NN nTyOp])) ∧
  (stoppers nEmult =
     UNIV DIFF (firstSet cmlG [NN nEbase] ∪
                firstSet cmlG [NN nMultOps])) ∧
  (stoppers nErel =
     UNIV DIFF (firstSet cmlG [NN nRelOps] ∪
                firstSet cmlG [NN nListOps] ∪
                firstSet cmlG [NN nMultOps] ∪
                firstSet cmlG [NN nAddOps] ∪
                firstSet cmlG [NN nEbase])) ∧
  (stoppers nEseq = nestoppers DELETE SemicolonT) ∧
  (stoppers nEtyped =
     UNIV DIFF ({ColonT; ArrowT; AlphaT «before»} ∪
                firstSet cmlG [NN nCompOps] ∪
                firstSet cmlG [NN nListOps] ∪
                firstSet cmlG [NN nRelOps] ∪
                firstSet cmlG [NN nMultOps] ∪
                firstSet cmlG [NN nAddOps] ∪
                firstSet cmlG [NN nEbase] ∪ firstSet cmlG [NN nTyOp])) ∧
  (stoppers nFDecl = nestoppers) ∧
  (stoppers nLetDec = nestoppers DELETE AndT) ∧
  (stoppers nLetDecs = nestoppers DIFF {AndT; FunT; ValT; OpenT; SemicolonT}) ∧
  (stoppers nNonETopLevelDecs = ∅) ∧
  (stoppers nOptTypEqn =
     UNIV DIFF ({ArrowT; StarT; EqualsT} ∪ firstSet cmlG [NN nTyOp])) ∧
  (stoppers nPcons =
     UNIV DIFF ({LparT; UnderbarT; LbrackT; SymbolT «::»; OpT} ∪
                { IntT i | T } ∪ { StringT s | T } ∪ { CharT c | T } ∪
                firstSet cmlG [NN nV] ∪ firstSet cmlG [NN nConstructorName])) ∧
  (stoppers nPas =
     UNIV DIFF ({LparT; UnderbarT; LbrackT; SymbolT «::»; AsT; OpT} ∪
                { IntT i | T } ∪ { StringT s | T} ∪ { CharT c | T} ∪
                firstSet cmlG [NN nV] ∪ firstSet cmlG [NN nConstructorName])) ∧
  (stoppers nPConApp =
     UNIV DIFF ({LparT; UnderbarT; LbrackT; OpT} ∪ { IntT i | T } ∪
                { StringT s | T } ∪ { CharT c | T } ∪
                firstSet cmlG [NN nV] ∪ firstSet cmlG [NN nConstructorName])) ∧
  (stoppers nPapp =
     UNIV DIFF ({LparT; UnderbarT; LbrackT; OpT} ∪ { IntT i | T } ∪
                { StringT s | T } ∪ { CharT c | T } ∪
                firstSet cmlG [NN nV] ∪ firstSet cmlG [NN nConstructorName])) ∧
  (stoppers nPattern =
     UNIV DIFF ({LparT; UnderbarT; LbrackT; ColonT; ArrowT; StarT; AsT; OpT} ∪
                { AlphaT s | T } ∪ { SymbolT s | T } ∪ { LongidT s1 s2 | T } ∪
                { IntT i | T } ∪ { StringT s | T } ∪ { CharT c | T } ∪
                firstSet cmlG [NN nV] ∪ firstSet cmlG [NN nConstructorName])) ∧
  (stoppers nPatternList =
     UNIV DIFF ({CommaT; LparT; UnderbarT; LbrackT; ColonT; ArrowT; StarT; AsT;
                 OpT} ∪
                { AlphaT s | T } ∪ { SymbolT s | T } ∪ { LongidT s1 s2 | T } ∪
                {IntT i | T} ∪ { StringT s | T } ∪ { CharT c | T } ∪
                firstSet cmlG [NN nV] ∪ firstSet cmlG [NN nConstructorName])) ∧
  (stoppers nPbaseList1 = UNIV DIFF firstSet cmlG [NN nPbase]) ∧
  (stoppers nPE = nestoppers) ∧
  (stoppers nPEs = nestoppers) ∧
  (stoppers nPEsfx = nestoppers) ∧
  (stoppers nPType = UNIV DIFF ({StarT} ∪ firstSet cmlG [NN nTyOp])) ∧
  (stoppers nSpecLine =
     UNIV DIFF ({ArrowT; AndT; BarT; StarT; OfT; EqualsT; LparT} ∪
                firstSet cmlG [NN nTyOp] ∪ {TyvarT s | T})) ∧
  (stoppers nSpecLineList =
     UNIV DIFF ({ValT; DatatypeT; TypeT; ExceptionT; SemicolonT;
                 ArrowT; AndT; BarT; StarT; OfT; EqualsT; LparT} ∪
                firstSet cmlG [NN nTyOp] ∪ {TyvarT s | T})) ∧
  (stoppers nTbaseList =
     UNIV DIFF ({LparT} ∪ firstSet cmlG [NN nTyOp] ∪ {TyvarT s | T})) ∧
  (stoppers nTopLevelDecs = ∅) ∧
  (stoppers nType = UNIV DIFF ({ArrowT; StarT} ∪ firstSet cmlG [NN nTyOp])) ∧
  (stoppers nTypeAbbrevDec =
     UNIV DIFF ({ArrowT; StarT} ∪ firstSet cmlG [NN nTyOp])) ∧
  (stoppers nTypeDec =
     UNIV DIFF ({AndT; ArrowT; StarT; BarT; OfT; LparT} ∪ {TyvarT s | T} ∪
                firstSet cmlG [NN nTyOp])) ∧
  (stoppers nTypeList1 =
     UNIV DIFF ({CommaT; ArrowT; StarT} ∪ firstSet cmlG [NN nTyOp])) ∧
  (stoppers nTypeList2 =
     UNIV DIFF ({CommaT; ArrowT; StarT} ∪ firstSet cmlG [NN nTyOp])) ∧
  (stoppers nTyVarList = {RparT}) ∧
  (stoppers nOptionalSignatureAscription = UNIV DELETE SealT) ∧
  (stoppers _ = UNIV) -/
def stoppers : MMLnonT → set token
  | .nAndFDecls => DELETE nestoppers AndT
  | .nDconstructor => DIFF UNIV (UNION (LIST_TO_SET [StarT, OfT, ArrowT, LparT]) (UNION (firstSet cmlG [NN nTyOp]) ((fun tk => ∃ s, tk = TyvarT s))))
  | .nDecl => DIFF nestoppers (UNION (LIST_TO_SET [BarT, StarT, AndT, OfT]) ((fun tk => ∃ s, tk = TyvarT s)))
  | .nDecls => DIFF nestoppers (UNION (LIST_TO_SET [BarT, StarT, AndT, SemicolonT, FunT, ValT, DatatypeT, OfT, ExceptionT, TypeT, LocalT, OpenT, StructureT]) ((fun tk => ∃ s, tk = TyvarT s)))
  | .nDType => DIFF UNIV (firstSet cmlG [NN nTyOp])
  | .nDtypeCons => DIFF UNIV (UNION (LIST_TO_SET [ArrowT, BarT, StarT, OfT, LparT]) (UNION (firstSet cmlG [NN nTyOp]) ((fun tk => ∃ s, tk = TyvarT s))))
  | .nDtypeDecl => DIFF UNIV (UNION (LIST_TO_SET [ArrowT, BarT, StarT, OfT, LparT]) (UNION (firstSet cmlG [NN nTyOp]) ((fun tk => ∃ s, tk = TyvarT s))))
  | .nDtypeDecls => DIFF UNIV (UNION (LIST_TO_SET [AndT, ArrowT, BarT, StarT, OfT, LparT]) (UNION ((fun tk => ∃ s, tk = TyvarT s)) (firstSet cmlG [NN nTyOp])))
  | .nE => nestoppers
  | .nEadd => DIFF UNIV (UNION (firstSet cmlG [NN nMultOps]) (UNION (firstSet cmlG [NN nAddOps]) (firstSet cmlG [NN nEbase])))
  | .nEapp => DIFF UNIV (firstSet cmlG [NN nEbase])
  | .nEbefore => DIFF UNIV (UNION (LIST_TO_SET [AlphaT (mlit "before")]) (UNION (firstSet cmlG [NN nCompOps]) (UNION (firstSet cmlG [NN nRelOps]) (UNION (firstSet cmlG [NN nListOps]) (UNION (firstSet cmlG [NN nMultOps]) (UNION (firstSet cmlG [NN nAddOps]) (firstSet cmlG [NN nEbase])))))))
  | .nEcomp => DIFF UNIV (UNION (firstSet cmlG [NN nCompOps]) (UNION (firstSet cmlG [NN nRelOps]) (UNION (firstSet cmlG [NN nListOps]) (UNION (firstSet cmlG [NN nMultOps]) (UNION (firstSet cmlG [NN nAddOps]) (firstSet cmlG [NN nEbase]))))))
  | .nEhandle => nestoppers
  | .nElist1 => DELETE nestoppers CommaT
  | .nElist2 => DELETE nestoppers CommaT
  | .nElistop => DIFF UNIV (UNION (firstSet cmlG [NN nMultOps]) (UNION (firstSet cmlG [NN nAddOps]) (UNION (firstSet cmlG [NN nListOps]) (firstSet cmlG [NN nEbase]))))
  | .nElogicAND => DIFF UNIV (UNION (LIST_TO_SET [AndalsoT, ColonT, ArrowT, AlphaT (mlit "before")]) (UNION (firstSet cmlG [NN nCompOps]) (UNION (firstSet cmlG [NN nRelOps]) (UNION (firstSet cmlG [NN nListOps]) (UNION (firstSet cmlG [NN nMultOps]) (UNION (firstSet cmlG [NN nAddOps]) (UNION (firstSet cmlG [NN nEbase]) (firstSet cmlG [NN nTyOp]))))))))
  | .nElogicOR => DIFF UNIV (UNION (LIST_TO_SET [AndalsoT, ColonT, ArrowT, OrelseT, AlphaT (mlit "before")]) (UNION (firstSet cmlG [NN nCompOps]) (UNION (firstSet cmlG [NN nRelOps]) (UNION (firstSet cmlG [NN nListOps]) (UNION (firstSet cmlG [NN nMultOps]) (UNION (firstSet cmlG [NN nAddOps]) (UNION (firstSet cmlG [NN nEbase]) (firstSet cmlG [NN nTyOp]))))))))
  | .nEmult => DIFF UNIV (UNION (firstSet cmlG [NN nEbase]) (firstSet cmlG [NN nMultOps]))
  | .nErel => DIFF UNIV (UNION (firstSet cmlG [NN nRelOps]) (UNION (firstSet cmlG [NN nListOps]) (UNION (firstSet cmlG [NN nMultOps]) (UNION (firstSet cmlG [NN nAddOps]) (firstSet cmlG [NN nEbase])))))
  | .nEseq => DELETE nestoppers SemicolonT
  | .nEtyped => DIFF UNIV (UNION (LIST_TO_SET [ColonT, ArrowT, AlphaT (mlit "before")]) (UNION (firstSet cmlG [NN nCompOps]) (UNION (firstSet cmlG [NN nListOps]) (UNION (firstSet cmlG [NN nRelOps]) (UNION (firstSet cmlG [NN nMultOps]) (UNION (firstSet cmlG [NN nAddOps]) (UNION (firstSet cmlG [NN nEbase]) (firstSet cmlG [NN nTyOp]))))))))
  | .nFDecl => nestoppers
  | .nLetDec => DELETE nestoppers AndT
  | .nLetDecs => DIFF nestoppers (LIST_TO_SET [AndT, FunT, ValT, OpenT, SemicolonT])
  | .nNonETopLevelDecs => EMPTY
  | .nOptTypEqn => DIFF UNIV (UNION (LIST_TO_SET [ArrowT, StarT, EqualsT]) (firstSet cmlG [NN nTyOp]))
  | .nPcons => DIFF UNIV (UNION (LIST_TO_SET [LparT, UnderbarT, LbrackT, SymbolT (mlit "::"), OpT]) (UNION ((fun tk => ∃ i, tk = IntT i)) (UNION ((fun tk => ∃ s, tk = StringT s)) (UNION ((fun tk => ∃ c, tk = CharT c)) (UNION (firstSet cmlG [NN nV]) (firstSet cmlG [NN nConstructorName]))))))
  | .nPas => DIFF UNIV (UNION (LIST_TO_SET [LparT, UnderbarT, LbrackT, SymbolT (mlit "::"), AsT, OpT]) (UNION ((fun tk => ∃ i, tk = IntT i)) (UNION ((fun tk => ∃ s, tk = StringT s)) (UNION ((fun tk => ∃ c, tk = CharT c)) (UNION (firstSet cmlG [NN nV]) (firstSet cmlG [NN nConstructorName]))))))
  | .nPConApp => DIFF UNIV (UNION (LIST_TO_SET [LparT, UnderbarT, LbrackT, OpT]) (UNION ((fun tk => ∃ i, tk = IntT i)) (UNION ((fun tk => ∃ s, tk = StringT s)) (UNION ((fun tk => ∃ c, tk = CharT c)) (UNION (firstSet cmlG [NN nV]) (firstSet cmlG [NN nConstructorName]))))))
  | .nPapp => DIFF UNIV (UNION (LIST_TO_SET [LparT, UnderbarT, LbrackT, OpT]) (UNION ((fun tk => ∃ i, tk = IntT i)) (UNION ((fun tk => ∃ s, tk = StringT s)) (UNION ((fun tk => ∃ c, tk = CharT c)) (UNION (firstSet cmlG [NN nV]) (firstSet cmlG [NN nConstructorName]))))))
  | .nPattern => DIFF UNIV (UNION (LIST_TO_SET [LparT, UnderbarT, LbrackT, ColonT, ArrowT, StarT, AsT, OpT]) (UNION ((fun tk => ∃ s, tk = AlphaT s)) (UNION ((fun tk => ∃ s, tk = SymbolT s)) (UNION ((fun tk => ∃ s1 s2, tk = LongidT s1 s2)) (UNION ((fun tk => ∃ i, tk = IntT i)) (UNION ((fun tk => ∃ s, tk = StringT s)) (UNION ((fun tk => ∃ c, tk = CharT c)) (UNION (firstSet cmlG [NN nV]) (firstSet cmlG [NN nConstructorName])))))))))
  | .nPatternList => DIFF UNIV (UNION (LIST_TO_SET [CommaT, LparT, UnderbarT, LbrackT, ColonT, ArrowT, StarT, AsT, OpT]) (UNION ((fun tk => ∃ s, tk = AlphaT s)) (UNION ((fun tk => ∃ s, tk = SymbolT s)) (UNION ((fun tk => ∃ s1 s2, tk = LongidT s1 s2)) (UNION ((fun tk => ∃ i, tk = IntT i)) (UNION ((fun tk => ∃ s, tk = StringT s)) (UNION ((fun tk => ∃ c, tk = CharT c)) (UNION (firstSet cmlG [NN nV]) (firstSet cmlG [NN nConstructorName])))))))))
  | .nPbaseList1 => DIFF UNIV (firstSet cmlG [NN nPbase])
  | .nPE => nestoppers
  | .nPEs => nestoppers
  | .nPEsfx => nestoppers
  | .nPType => DIFF UNIV (UNION (LIST_TO_SET [StarT]) (firstSet cmlG [NN nTyOp]))
  | .nSpecLine => DIFF UNIV (UNION (LIST_TO_SET [ArrowT, AndT, BarT, StarT, OfT, EqualsT, LparT]) (UNION (firstSet cmlG [NN nTyOp]) ((fun tk => ∃ s, tk = TyvarT s))))
  | .nSpecLineList => DIFF UNIV (UNION (LIST_TO_SET [ValT, DatatypeT, TypeT, ExceptionT, SemicolonT, ArrowT, AndT, BarT, StarT, OfT, EqualsT, LparT]) (UNION (firstSet cmlG [NN nTyOp]) ((fun tk => ∃ s, tk = TyvarT s))))
  | .nTbaseList => DIFF UNIV (UNION (LIST_TO_SET [LparT]) (UNION (firstSet cmlG [NN nTyOp]) ((fun tk => ∃ s, tk = TyvarT s))))
  | .nTopLevelDecs => EMPTY
  | .nType => DIFF UNIV (UNION (LIST_TO_SET [ArrowT, StarT]) (firstSet cmlG [NN nTyOp]))
  | .nTypeAbbrevDec => DIFF UNIV (UNION (LIST_TO_SET [ArrowT, StarT]) (firstSet cmlG [NN nTyOp]))
  | .nTypeDec => DIFF UNIV (UNION (LIST_TO_SET [AndT, ArrowT, StarT, BarT, OfT, LparT]) (UNION ((fun tk => ∃ s, tk = TyvarT s)) (firstSet cmlG [NN nTyOp])))
  | .nTypeList1 => DIFF UNIV (UNION (LIST_TO_SET [CommaT, ArrowT, StarT]) (firstSet cmlG [NN nTyOp]))
  | .nTypeList2 => DIFF UNIV (UNION (LIST_TO_SET [CommaT, ArrowT, StarT]) (firstSet cmlG [NN nTyOp]))
  | .nTyVarList => LIST_TO_SET [RparT]
  | .nOptionalSignatureAscription => DELETE UNIV SealT
  | _ => UNIV

/- HOL4: RANK = λn. NT_rank (mkNT n) -/
abbrev RANK (n : MMLnonT) := NT_rank (mkNT n)

/- HOL4: (option_CASE optv n sf = v) ⇔
     optv = NONE ∧ n = v ∨ ∃v0. optv = SOME v0 ∧ sf v0 = v -/
theorem option_case_eq {α β : Type} (optv : Option α) (n v : β) (sf : α → β) :
    (match optv with | none => n | some a => sf a) = v ↔
        optv = none ∧ n = v ∨ ∃ v0, optv = some v0 ∧ sf v0 = v := by cases optv <;> simp

/- HOL4: MAP f l = h::t <=> ∃h0 t0. l = h0::t0 ∧ f h0 = h ∧ MAP f t0 = t -/
theorem MAP_EQ_CONS {α β : Type} (f : α → β) :
    ∀ l h t, MAP f l = h :: t ↔ ∃ h0 t0, l = h0 :: t0 ∧ f h0 = h ∧ MAP f t0 = t := by intro l; cases l <;> simp [MAP] <;> grind

/- HOL4: ∀x. peg_eval G (i0, seql (h::t) f) x ⇔
        ∃r. peg_eval G (i0, h) r ∧
            ((∃fl fe. r = Failure fl fe ∧ x = r) ∨
             (∃i1 rh eo1 r2.
                r = Success i1 rh eo1 ∧
                peg_eval G (i1, seql t I) r2 ∧
                ((∃fl fe. r2 = Failure fl fe ∧ x = r2) ∨
                 ∃i rt eopt2.
                   r2 = Success i rt eopt2 ∧
                   x = Success i (f (rh ++ rt)) eopt2))) -/
theorem seql_cons {α β γ ε : Type} (G : peg.peg α β (List γ) ε) :
    ∀ i0 h t f, ∀ x, peg_eval G (i0, seql (h :: t) f) x ↔
            ∃ r, peg_eval G (i0, h) r ∧
                ((∃ fl fe, r = Failure fl fe ∧ x = r) ∨
                 (∃ i1 rh eo1 r2,
                    r = Success i1 rh eo1 ∧
                    peg_eval G (i1, seql t HOL.I) r2 ∧
                    ((∃ fl fe, r2 = Failure fl fe ∧ x = r2) ∨
                     ∃ i rt eopt2,
                       r2 = Success i rt eopt2 ∧
                       x = Success i (f (rh ++ rt)) eopt2))) := by 
  intro i h t f x
  rw [pegSound.peg_eval_seql_CONS]
  constructor
  · rintro (⟨l,e,hr,rfl⟩ | ⟨v,j,l,e,o,h1,h2,rfl⟩ | ⟨v,j,k,w,o,u,h1,h2,rfl⟩)
    · exact ⟨_,hr,Or.inl ⟨l,e,rfl,rfl⟩⟩
    · exact ⟨_,h1,Or.inr ⟨j,v,o,_,rfl,h2,Or.inl ⟨l,e,rfl,rfl⟩⟩⟩
    · exact ⟨_,h1,Or.inr ⟨j,v,o,_,rfl,h2,Or.inr ⟨k,w,u,rfl,rfl⟩⟩⟩
  · rintro ⟨r,hr,(⟨l,e,rfl,rfl⟩ | ⟨j,v,o,r2,rfl,h2,hh⟩)⟩
    · exact Or.inl ⟨_,_,hr,rfl⟩
    · rcases hh with ⟨l,e,rfl,rfl⟩ | ⟨k,w,u,rfl,rfl⟩
      · exact Or.inr (Or.inl ⟨_,_,_,_,_,hr,h2,rfl⟩)
      · exact Or.inr (Or.inr ⟨_,_,_,_,_,_,hr,h2,rfl⟩)

/- HOL4: peg_eval G (i0, seql (h::t) f) (Success i r eo) ⇔
  ∃i1 rh rt eo1.
    peg_eval G (i0, h) (Success i1 rh eo1) ∧
    peg_eval G (i1, seql t I) (Success i rt eo) ∧
    r = f (rh ++ rt) -/
theorem seql_cons_SOME {α β γ ε : Type} (G : peg.peg α β (List γ) ε) :
    ∀ i0 h t f i r eo, peg_eval G (i0, seql (h :: t) f) (Success i r eo) ↔
      ∃ i1 rh rt eo1,
        peg_eval G (i0, h) (Success i1 rh eo1) ∧
        peg_eval G (i1, seql t HOL.I) (Success i rt eo) ∧
        r = f (rh ++ rt) := by 
  intros
  rw [pegSound.peg_eval_seql_CONS]
  simp only [reduceCtorEq, and_false, exists_false, false_or, pegresult.Success.injEq]
  grind

/- HOL4: peg_eval G (i0, cmlPEG$choicel (h::t)) x ⇔
    ∃r. peg_eval G (i0, h) r ∧
        ((∃i ptl eo. r = Success i ptl eo ∧ x = r) ∨
         (∃res2 fl1 fe1 i ptl eopt fl2 fe2.
            r = Failure fl1 fe1 ∧
            peg_eval G (i0,choicel t) res2 ∧
            (res2 = Success i ptl eopt ∧
             x = Success i ptl (optmax MAXerr (SOME (fl1,fe1)) eopt) ∨
             res2 = Failure fl2 fe2 ∧
             x = UNCURRY Failure (MAXerr (fl1, fe1) (fl2,fe2))))) -/
theorem choicel_cons {α β γ ε : Type} (G : peg.peg α β (List γ) ε) :
    ∀ i0 h t x, peg_eval G (i0, choicel (h :: t)) x ↔
        ∃ r, peg_eval G (i0, h) r ∧
            ((∃ i ptl eo, r = Success i ptl eo ∧ x = r) ∨
             (∃ res2 fl1 fe1 i ptl eopt fl2 fe2,
                r = Failure fl1 fe1 ∧
                peg_eval G (i0,choicel t) res2 ∧
                (res2 = Success i ptl eopt ∧
                 x = Success i ptl (optmax MAXerr (some (fl1,fe1)) eopt) ∨
                 res2 = Failure fl2 fe2 ∧
                 x = UNCURRY Failure (MAXerr (fl1, fe1) (fl2,fe2))))) := by 
  intro i h t x
  change peg_eval G (i, pegSound.choicel (h :: t)) x ↔ _
  rw [pegSound.peg_eval_choicel_CONS]
  constructor
  · rintro (⟨j,v,o,h1,rfl⟩ | ⟨r,l,e,j,v,o,k,d,h1,h2,h3⟩)
    · exact ⟨_,h1,Or.inl ⟨j,v,o,rfl,rfl⟩⟩
    · exact ⟨_,h1,Or.inr ⟨r,l,e,j,v,o,k,d,rfl,h2,h3⟩⟩
  · rintro ⟨_,h1,(⟨j,v,o,rfl,rfl⟩ | ⟨r,l,e,j,v,o,k,d,rfl,h2,h3⟩)⟩
    · exact Or.inl ⟨_,_,_,h1,rfl⟩
    · exact Or.inr ⟨_,_,_,_,_,_,_,_,h1,h2,h3⟩

/- HOL4: peg_eval G (i0, cmlPEG$choicel (h::t))
           (Failure fl fe : ((α#locs)list,γ list,δ)pegresult) ⇔
    ∃fl1 fe1 fl2 fe2.
      peg_eval G (i0, h) (Failure fl1 fe1) ∧
      peg_eval G (i0, choicel t) (Failure fl2 fe2) ∧
      Failure fl fe : ((α#locs)list,γ list,δ)pegresult =
      UNCURRY Failure (MAXerr (fl1,fe1) (fl2,fe2)) -/
theorem choicel_cons_NONE {α β γ ε : Type} (G : peg.peg α β (List γ) ε) :
    ∀ i0 h t fl fe, peg_eval G (i0, choicel (h :: t))
               ((Failure fl fe : pegresult (List (α × locs)) (List γ) ε)) ↔
        ∃ fl1 fe1 fl2 fe2,
          peg_eval G (i0, h) (Failure fl1 fe1) ∧
          peg_eval G (i0, choicel t) (Failure fl2 fe2) ∧
          (Failure fl fe : pegresult (List (α × locs)) (List γ) ε) =
          UNCURRY Failure (MAXerr (fl1,fe1) (fl2,fe2)) := by 
  intro i h t fl fe
  change peg_eval G (i, pegSound.choicel (h :: t)) _ ↔ _
  rw [pegSound.peg_eval_choicel_CONS]
  constructor
  · rintro (⟨_,_,_,_,he⟩ | ⟨r,l,e,j,v,o,k,d,h1,h2,hh⟩)
    · cases he
    · rcases hh with ⟨_,hf⟩ | ⟨rfl,hf⟩
      · cases hf
      · exact ⟨l,e,k,d,h1,h2,hf⟩
  · rintro ⟨l,e,k,d,h1,h2,hf⟩
    exact Or.inr ⟨_,l,e,[],[],none,k,d,h1,h2,Or.inr ⟨rfl,hf⟩⟩

/- HOL4: peg_eval G (h::t, tok P f) (Failure fl fe) ⇔
    ∃tk l. h = (tk,l) ∧ fl = l ∧ fe = G.tokFALSE ∧ ¬P tk -/
theorem peg_eval_tok_CONS_NONE {α β γ ε : Type} (G : peg.peg α β γ ε) :
    ∀ h t P f fl fe, peg_eval G (h :: t, tok P f) (Failure fl fe) ↔
        ∃ tk l, h = (tk,l) ∧ fl = l ∧ fe = G.tokFALSE ∧ ¬ P tk := by 
  rintro ⟨tk,l⟩ t P f fl fe
  constructor
  · intro h; cases h; exact ⟨_,_,rfl,rfl,rfl,by assumption⟩
  · rintro ⟨_,_,he,rfl,rfl,h⟩; cases he; exact .tok_failureF h

/- HOL4: peg_eval G (i0,tok P f) r ⇔
  (∃p_1 p_2 t. i0 = (p_1,p_2)::t ∧ r = Success t (f (p_1,p_2)) NONE ∧ P p_1) ∨
  (∃p_1 p_2 t. i0 = (p_1,p_2)::t ∧ r = Failure p_2 G.tokFALSE ∧ ¬P p_1) ∨
  i0 = [] ∧ r = Failure (Locs EOFpt EOFpt) G.tokEOF -/
theorem peg_eval_tok {α β γ ε : Type} (G : peg.peg α β γ ε) :
    ∀ i0 P f r, peg_eval G (i0,tok P f) r ↔
      (∃ p_1 p_2 t, i0 = (p_1,p_2)::t ∧ r = Success t (f (p_1,p_2)) none ∧ P p_1) ∨
      (∃ p_1 p_2 t, i0 = (p_1,p_2)::t ∧ r = Failure p_2 G.tokFALSE ∧ ¬ P p_1) ∨
      i0 = [] ∧ r = Failure (Locs EOFpt EOFpt) G.tokEOF := by 
  intro i P f r
  constructor
  · intro h
    cases h with
    | tok_success hp => exact Or.inl ⟨_,_,_,rfl,rfl,hp⟩
    | tok_failureF hp => exact Or.inr (Or.inl ⟨_,_,_,rfl,rfl,hp⟩)
    | tok_failureEOF => exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · rintro (⟨_,_,_,rfl,rfl,h⟩ | ⟨_,_,_,rfl,rfl,h⟩ | ⟨rfl,rfl⟩)
    · exact .tok_success h
    · exact .tok_failureF h
    · exact .tok_failureEOF

/- HOL4: peg_eval G ([], tok P f) r ⇔ r = Failure (Locs EOFpt EOFpt) G.tokEOF -/
theorem peg_eval_tok_NIL {α β γ ε : Type} (G : peg.peg α β γ ε) :
    ∀ P f r, peg_eval G ([], tok P f) r ↔ r = Failure (Locs EOFpt EOFpt) G.tokEOF := by intros; rw [peg_eval_tok]; simp

/- HOL4: peg_eval G (i, tokSymP P) (Failure fl fe) ⇔
    (∀l tk t. i = (tk, l)::t ⇒
              (∀s. tk = SymbolT s ⇒ ¬P s ∧ fl = l ∧ fe = G.tokFALSE) ∧
              ((∀s. tk ≠ SymbolT s) ⇒ fl = l ∧ fe = G.tokFALSE)) ∧
    (i = [] ⇒ fl = Locs EOFpt EOFpt ∧ fe = G.tokEOF) -/
theorem peg_eval_tokSymP_NONE {β ε : Type} (G : peg.peg token β (List mlptree) ε) :
    ∀ i P fl fe, peg_eval G (i, tokSymP P) (Failure fl fe) ↔
        (∀ l tk t, i = (tk, l)::t →
                  (∀ s, tk = SymbolT s → ¬ P s ∧ fl = l ∧ fe = G.tokFALSE) ∧
                  ((∀ s, tk ≠ SymbolT s) → fl = l ∧ fe = G.tokFALSE)) ∧
        (i = [] → fl = Locs EOFpt EOFpt ∧ fe = G.tokEOF) := by 
  intro i P fl fe
  unfold tokSymP
  rw [peg_eval_tok]
  cases i with
  | nil => simp
  | cons hd tl =>
    obtain ⟨tk,l⟩ := hd
    simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false,
      false_or, false_and, or_false, false_implies, and_true, pegresult.Failure.injEq,
      tokenUtils.destSymbolT_EQ_SOME]
    by_cases hs : ∃ s, tk = SymbolT s
    · obtain ⟨s,rfl⟩ := hs
      simp [and_assoc,and_comm,and_left_comm]
      grind
    · simp_all [not_exists]
      grind

/- HOL4: ~p \/ q ⇔ p ⇒ q -/
theorem disjImpI (p q : Prop) :
    (¬ p ∨ q) ↔ (p → q) := by exact cmlNTProps.disjImpI p q

/- HOL4: (ptree_head pt = TOK tk) ⇔ (?l. pt = Lf (TOK tk,l)) -/
theorem ptree_head_eq_tok0 {α β γ : Type} (pt : parsetree α β γ) :
    ∀ tk, (ptree_head pt = TOK tk) ↔ (∃ l, pt = Lf (TOK tk,l)) := by intro tk; cases pt with
  | Lf p => cases p; simp [ptree_head]
  | Nd p ts => cases p; simp [ptree_head]

/- HOL4: (ptree_head pt = TOK tk ⇔ ∃l. pt = Lf (TOK tk,l)) ∧ (TOK tk = ptree_head pt ⇔ ∃l. pt = Lf (TOK tk,l)) -/
theorem ptree_head_eq_tok {α β γ : Type} (pt : parsetree α β γ) :
    ∀ tk, (ptree_head pt = TOK tk ↔ ∃ l, pt = Lf (TOK tk,l)) ∧ (TOK tk = ptree_head pt ↔ ∃ l, pt = Lf (TOK tk,l)) := by intro tk; exact ⟨ptree_head_eq_tok0 _ _,eq_comm.trans (ptree_head_eq_tok0 _ _)⟩

/- HOL4: ∀ll h t.
     FLAT ll = h::t ⇔
     ∃p t0 s. ll = p ++ [h::t0] ++ s ∧
              EVERY ((=) []) p ∧ FLAT (t0::s) = t -/
theorem FLAT_EQ_CONS {α : Type} :
    ∀ (ll : List (List α)) h t,
         FLAT ll = h :: t ↔
         ∃ p t0 s, ll = p ++ [h :: t0] ++ s ∧
                  EVERY (fun xs => [] = xs) p ∧ FLAT (t0 :: s) = t := by 
  intro ll h t
  constructor
  · induction ll with
    | nil => simp [FLAT]
    | cons x xs ih =>
      cases x with
      | nil =>
        intro he
        obtain ⟨p,u,s,rfl,hp,hu⟩ := ih (by simpa [FLAT] using he)
        exact ⟨[] :: p,u,s,rfl,⟨rfl,hp⟩,hu⟩
      | cons a u =>
        simp only [FLAT, List.cons_append, List.cons.injEq]
        rintro ⟨rfl,rfl⟩
        exact ⟨[],u,xs,rfl,True.intro,rfl⟩
  · rintro ⟨p,u,s,rfl,hp,rfl⟩
    induction p with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨rfl,hp⟩ := hp
      exact ih hp

/- HOL4: ∀pt t l rest.
     real_fringe pt = (TOK t, l) :: rest ∧ valid_lptree G pt ⇒
     t ∈ firstSet G [ptree_head pt] -/
theorem rfirstSet_nonempty_fringe {α β : Type} (G : grammar.grammar α β) :
    ∀ pt t l rest,
         real_fringe pt = (TOK t, l) :: rest ∧ valid_lptree G pt →
         t ∈ firstSet G [ptree_head pt] := by exact Aux.M3PartD.fringe_first G

/- HOL4: ∀N i0 t l.
      t ∉ firstSet cmlG [NT N] ∧ ¬peg0 cmlPEG (nt N I) ∧
      nt N I ∈ Gexprs cmlPEG ⇒
      ∃fl fe.
        peg_eval cmlPEG ((t,l)::i0, nt N I) (Failure fl fe) -/
theorem peg_respects_firstSets :
    ∀ N i0 t l,
          t ∉ firstSet cmlG [grammar.NT N] ∧ ¬ peg0 cmlPEG.cmlPEG (nt N HOL.I) ∧
          nt N HOL.I ∈ Gexprs cmlPEG.cmlPEG →
          ∃ fl fe,
            peg_eval cmlPEG.cmlPEG ((t,l)::i0, nt N HOL.I) (Failure fl fe) := by 
  rintro N i0 t l ⟨outside,hn,hs⟩
  obtain ⟨r,hr⟩ := Aux.M3PartD.eval_total _ PEG_wellformed _ hs ((t,l)::i0)
  cases r with
  | Failure => exact ⟨_,_,hr⟩
  | Success i v eo =>
    obtain ⟨pt,_,hh,hv,hf⟩ := pegSound.peg_sound _ _ _ _ _ hr
    have len := pegSound.not_peg0_LENGTH_decreases _ _ _ _ _ _ hn hr
    exfalso
    apply outside
    cases he : real_fringe pt with
    | nil =>
      rw [he] at hf
      have hx := congrArg List.length hf
      simp [MAP,LENGTH] at hx len
      omega
    | cons p ps =>
      rw [he] at hf
      have ht := (List.cons.inj hf).1
      rw [← ht] at he
      exact hh ▸ rfirstSet_nonempty_fringe _ _ t l _ ⟨he,hv⟩

/- HOL4: t ∉ firstSet cmlG [NT N] ∧ ¬peg0 cmlPEG (nt N I) ∧ nt N I ∈ Gexprs cmlPEG ⇒
  ∀sr'. peg_eval cmlPEG ((t,l)::i0,nt N I) sr' ⇔ sr' = Failure (fFAIL1 N i0 t l) (fFAIL2 N i0 t l) -/
theorem peg_respects_firstSets_rwt :
    t ∉ firstSet cmlG [grammar.NT N] ∧ ¬ peg0 cmlPEG.cmlPEG (nt N HOL.I) ∧ nt N HOL.I ∈ Gexprs cmlPEG.cmlPEG →
      ∀ sr', peg_eval cmlPEG.cmlPEG ((t,l)::i0,nt N HOL.I) sr' ↔ sr' = Failure (fFAIL1 N i0 t l) (fFAIL2 N i0 t l) := by 
  intro h sr
  obtain ⟨fl,fe,hf⟩ := peg_respects_firstSets N i0 t l h
  have hp := (fFAIL_pick N i0 t l).property h ⟨(fl,fe),hf⟩
  exact ⟨Aux.M3PartD.peg_unique hp sr,fun he => he ▸ hp⟩

/- HOL4: peg_eval cmlPEG ([], nt N I) (Success i r eo) ⇒
  nullableNT cmlG N ∧ i = [] -/
theorem peg_eval_NIL_NT :
    peg_eval cmlPEG.cmlPEG ([], nt N HOL.I) (Success i r eo) →
      nullableNT cmlG N ∧ i = [] := by 
  intro h
  obtain ⟨pt,_,hh,hv,hf⟩ := pegSound.peg_sound _ _ _ _ _ h
  have he := congrArg List.length hf
  simp [MAP] at he
  constructor
  · apply Classical.byContradiction
    intro hn
    have hp := pegSound.rfringe_length_not_nullable _ _ hn pt hh hv
    change 0 < (real_fringe pt).length at hp
    omega
  · exact List.length_eq_zero_iff.mp (by omega)

/- HOL4: ¬nullableNT cmlG N ⇒ peg_eval cmlPEG (i0, nt N I) (Success i r eo) ⇒
  ∃ht l t. i0 = (ht,l)::t ∧ LENGTH i ≤ LENGTH t -/
theorem not_nullable_input_CONS :
    ¬ nullableNT cmlG N → peg_eval cmlPEG.cmlPEG (i0, nt N HOL.I) (Success i r eo) →
      ∃ ht l t, i0 = (ht,l)::t ∧ LENGTH i ≤ LENGTH t := by 
  intro hn h
  obtain ⟨pt,_,hh,hv,hf⟩ := pegSound.peg_sound _ _ _ _ _ h
  have hp := pegSound.rfringe_length_not_nullable _ _ hn pt hh hv
  have he := congrArg List.length hf
  simp only [List.length_map, List.length_append, MAP] at he
  cases i0 with
  | nil => simp_all [LENGTH]
  | cons hd tl =>
    obtain ⟨tk,l⟩ := hd
    refine ⟨tk,l,tl,rfl,?_⟩
    simp [LENGTH] at *
    omega

/- HOL4: ¬nullableNT cmlG N ⇒
  peg_eval cmlPEG (i0, seql (nt N I :: rest) f) (Success i r eo) ⇒
  ∃ht l t. i0 = (ht,l)::t ∧ LENGTH i ≤ LENGTH t -/
theorem not_nullable_seql_input_CONS :
    ¬ nullableNT cmlG N →
      peg_eval cmlPEG.cmlPEG (i0, seql (nt N HOL.I :: rest) f) (Success i r eo) →
      ∃ ht l t, i0 = (ht,l)::t ∧ LENGTH i ≤ LENGTH t := by 
  intro hn h
  obtain ⟨i1,_,_,_,h1,h2,_⟩ := (seql_cons_SOME _ _ _ _ _ _ _ _).mp h
  obtain ⟨tk,l,tl,he,hl⟩ := not_nullable_input_CONS hn h1
  exact ⟨tk,l,tl,he,Nat.le_trans (pegSound.length_no_greater _ _ _ _ _ _ h2) hl⟩

/- HOL4: ¬peg0 G sym ∧ sym ∈ Gexprs G ∧ wfG G ⇒
   ∃fl fe. peg_eval G ([], sym) (Failure fl fe) -/
theorem not_peg0_peg_eval_NIL_NONE {α β γ ε : Type} (G : peg.peg α β γ ε) :
    ∀ sym, ¬ peg0 G sym ∧ sym ∈ Gexprs G ∧ wfG G →
       ∃ fl fe, peg_eval G ([], sym) (Failure fl fe) := by 
  intro sym ⟨hn,hs,hw⟩
  have total {e} (wf : wfpeg G e) : ∃ r, peg_eval G ([],e) r := by
    induction wf with
    | nt hl _ ih => obtain ⟨r,hr⟩ := ih; exact ⟨_,.nt hl hr⟩
    | empty => exact ⟨_,.empty⟩
    | any => exact ⟨_,.any_failure⟩
    | tok => exact ⟨_,.tok_failureEOF⟩
    | error => exact ⟨_,.error⟩
    | not _ ih =>
      obtain ⟨r,h⟩ := ih
      cases r with
      | Success => exact ⟨_,.not_failure h True.intro⟩
      | Failure => exact ⟨_,.not_success h True.intro⟩
    | seq _ _ ia ib =>
      obtain ⟨r,ha⟩ := ia
      cases r with
      | Failure => exact ⟨_,.seq_fail1 ha⟩
      | Success i v eo =>
        have hl := pegSound.length_no_greater _ _ _ _ _ _ ha
        have hi : i = [] := List.length_eq_zero_iff.mp (by simpa [LENGTH] using hl)
        subst i
        have hz : peg0 G _ := Classical.byContradiction (fun h => Nat.not_lt_zero _ (pegSound.not_peg0_LENGTH_decreases _ _ _ _ _ _ h ha))
        obtain ⟨r,hb⟩ := ib hz
        cases r with
        | Failure => exact ⟨_,.seq_fail2 ha hb⟩
        | Success => exact ⟨_,.seq_success ha hb⟩
    | choice _ _ ia ib =>
      obtain ⟨r,ha⟩ := ia
      cases r with
      | Success => exact ⟨_,.choice_success1 ha⟩
      | Failure =>
        obtain ⟨r,hb⟩ := ib
        cases r with
        | Failure => exact ⟨_,.choice_fail ha hb⟩
        | Success => exact ⟨_,.choice_success2 ha hb⟩
    | rpt _ hn ih =>
      obtain ⟨r,h⟩ := ih
      cases r with
      | Success => exact False.elim (Nat.not_lt_zero _ (pegSound.not_peg0_LENGTH_decreases _ _ _ _ _ _ hn h))
      | Failure => exact ⟨_,.rpt (.nil h)⟩
  obtain ⟨r,h⟩ := total (hw sym hs)
  cases r with
  | Failure => exact ⟨_,_,h⟩
  | Success => exact False.elim (Nat.not_lt_zero _ (pegSound.not_peg0_LENGTH_decreases _ _ _ _ _ _ hn h))

/- HOL4: ([x] = case a of [] => [] | h::t => f h t) ⇔
    (a ≠ [] ∧ [x] = f (HD a) (TL a)) -/
theorem list_case_lemma {α β : Type} [Nonempty α] (a : List α) (x : β) (f : α → List α → List β) :
    ([x] = (match a with | [] => [] | h :: t => f h t)) ↔
        a ≠ [] ∧ [x] = f (HD a) (TL a) := by cases a <;> simp [HD, TL]

/- HOL4: left_insert1 pt (FOLDL (λa b. mkNd (mkNT P) [a; b]) acc arg) =
    FOLDL (λa b. mkNd (mkNT P) [a; b]) (left_insert1 pt acc) arg -/
theorem left_insert1_FOLDL {α : Type} (pt : parsetree α MMLnonT locs) :
    ∀ P acc arg, left_insert1 pt (FOLDL (fun a b => mkNd (mkNT P) [a, b]) acc arg) =
        FOLDL (fun a b => mkNd (mkNT P) [a, b]) (left_insert1 pt acc) arg := by 
  intro P acc xs
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    change left_insert1 pt (FOLDL _ (mkNd (mkNT P) [acc,x]) xs) = FOLDL _ (mkNd (mkNT P) [left_insert1 pt acc,x]) xs
    rw [ih]
    simp [mkNd,left_insert1]

/- HOL4: ptree_loc (mkNd n subs) = ptree_list_loc subs -/
theorem ptree_loc_mkNd {α β : Type} (subs : List (parsetree α β locs)) :
    ∀ n, ptree_loc (mkNd n subs) = ptree_list_loc subs := by intro; rfl

/- HOL4: ∀h. merge_list_locs (h::t) = merge_locs h (LAST (h::t)) -/
theorem merge_list_locs_HDLAST :
    ∀ h, merge_list_locs (h :: t) = merge_locs h (LAST (h :: t)) := by 
  intro h
  induction t with
  | nil => cases h; simp [merge_list_locs,merge_locs,LAST]
  | cons a t ih =>
    cases t with
    | nil => simp [merge_list_locs,LAST]
    | cons b bs => simpa only [merge_list_locs, LAST] using ih

/- HOL4: ∀subpt pt.
      valid_locs pt ⇒
        ptree_loc (left_insert1 subpt pt) =
        merge_locs (ptree_loc subpt) (ptree_loc pt) -/
theorem ptree_loc_left_insert1 {α β : Type} :
    ∀ (subpt : parsetree α β locs) pt,
          valid_locs pt →
            ptree_loc (left_insert1 subpt pt) =
            merge_locs (ptree_loc subpt) (ptree_loc pt) := by
  intro subpt pt
  fun_induction left_insert1 subpt pt with
  | case1 => intro _; rfl
  | case2 => intro _; rfl
  | case3 n l x =>
    intro hv
    rw [valid_locs] at hv
    change merge_list_locs [merge_list_locs [ptree_loc subpt],ptree_loc x] = merge_locs _ l
    rw [hv.1]
    simp [merge_list_locs,MAP]
  | case4 n l x y ys ih =>
    intro hv
    rw [valid_locs] at hv
    change merge_list_locs (ptree_loc (left_insert1 subpt x) :: ptree_loc y :: MAP ptree_loc ys) = merge_locs _ l
    rw [hv.1,ih (hv.2 _ (by simp))]
    simp [merge_list_locs_HDLAST,MAP,LAST,merge_locs]

/- HOL4: merge_locs l1 l2 = Locs (leftLoc l1) (rightLoc l2) -/
theorem merge_locs_LR :
    merge_locs l1 l2 = Locs (leftLoc l1) (rightLoc l2) := by cases l1; cases l2; rfl

/- HOL4: leftLoc (merge_locs l1 l2) = leftLoc l1 -/
theorem leftLoc_merge_locs :
    leftLoc (merge_locs l1 l2) = leftLoc l1 := by cases l1; cases l2; rfl

/- HOL4: rightLoc (merge_locs l1 l2) = rightLoc l2 -/
theorem rightLoc_merge_locs :
    rightLoc (merge_locs l1 l2) = rightLoc l2 := by cases l1; cases l2; rfl

/- HOL4: ∀pt bpt pf bf.
      valid_lptree cmlG pt ∧ ptree_head pt = NN nEapp ∧
      real_fringe pt = MAP (TK ## I) pf ∧
      valid_lptree cmlG bpt ∧ ptree_head bpt = NN nEbase ∧
      real_fringe bpt = MAP (TK ## I) bf ⇒
      ∃pt' bpt'.
        valid_lptree cmlG pt' ∧ valid_lptree cmlG bpt' ∧
        leftLoc (ptree_loc bpt') = leftLoc (ptree_loc pt) ∧
        rightLoc (ptree_loc pt') = rightLoc (ptree_loc bpt) ∧
        ptree_head pt' = NN nEapp ∧ ptree_head bpt' = NN nEbase ∧
        real_fringe bpt' ++ real_fringe pt' = MAP (TK ## I) (pf ++ bf) ∧
        mkNd (mkNT nEapp) [pt; bpt] = left_insert1 bpt' pt' -/
theorem eapp_reassociated :
    ∀ pt bpt pf bf,
          valid_lptree cmlG pt ∧ ptree_head pt = NN nEapp ∧
          real_fringe pt = MAP (PAIR_MAP TK HOL.I) pf ∧
          valid_lptree cmlG bpt ∧ ptree_head bpt = NN nEbase ∧
          real_fringe bpt = MAP (PAIR_MAP TK HOL.I) bf →
          ∃ pt' bpt',
            valid_lptree cmlG pt' ∧ valid_lptree cmlG bpt' ∧
            leftLoc (ptree_loc bpt') = leftLoc (ptree_loc pt) ∧
            rightLoc (ptree_loc pt') = rightLoc (ptree_loc bpt) ∧
            ptree_head pt' = NN nEapp ∧ ptree_head bpt' = NN nEbase ∧
            real_fringe bpt' ++ real_fringe pt' = MAP (PAIR_MAP TK HOL.I) (pf ++ bf) ∧
            mkNd (mkNT nEapp) [pt, bpt] = left_insert1 bpt' pt' := by 
  let typed (n : MMLnonT) (pt : mlptree) := valid_lptree cmlG pt ∧ ptree_head pt = NN n
  let node (xs : List mlptree) := mkNd (mkNT nEapp) xs
  have rule (xs : List mlptree) : FAPPLY cmlG.rules (mkNT nEapp) (MAP ptree_head xs) ↔
      MAP ptree_head xs = [NN nEapp,NN nEbase] ∨ MAP ptree_head xs = [NN nEbase] := by
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp [LIST_TO_SET]
  have one {a} (h : typed nEbase a) : typed nEapp (node [a]) :=
    ⟨(pegSound.valid_lptree_mkNd _ _ _).2 ⟨Aux.M3PartD.in_grammar _,(rule _).2 (Or.inr (by simp [MAP,h.2])),
      by
        intro p hp
        have eq : p = a := by simpa [MEM] using hp
        exact eq.symm ▸ h.1⟩,rfl⟩
  have two {a b} (h : typed nEapp a) (k : typed nEbase b) : typed nEapp (node [a,b]) :=
    ⟨(pegSound.valid_lptree_mkNd _ _ _).2 ⟨Aux.M3PartD.in_grammar _,(rule _).2 (Or.inl (by simp [MAP,h.2,k.2])),
      by intro p hp; simp [MEM] at hp; rcases hp with rfl | rfl <;> first | exact h.1 | exact k.1⟩,rfl⟩
  have rotate (sz : Nat) (p b : mlptree) (hs : sizeOf p = sz) (hp : typed nEapp p) (hb : typed nEbase b)
      (tokens : ∀ q ∈ real_fringe p, isTOK q.1) :
      ∃ p' b', typed nEapp p' ∧ typed nEbase b' ∧
        leftLoc (ptree_loc b') = leftLoc (ptree_loc p) ∧
        rightLoc (ptree_loc p') = rightLoc (ptree_loc b) ∧
        real_fringe b' ++ real_fringe p' = real_fringe p ++ real_fringe b ∧
        node [p,b] = left_insert1 b' p' := by
    induction sz using Nat.strongRecOn generalizing p b with
    | ind sz ih =>
      cases p with
      | Lf q =>
        obtain ⟨sym,l⟩ := q
        have h := tokens (sym,l) (by simp [real_fringe])
        have eq : sym = NN nEapp := hp.2
        cases eq; exact False.elim h
      | Nd pair xs =>
        obtain ⟨nt,l⟩ := pair
        have eq : nt = mkNT nEapp := symbol.NT.inj hp.2
        subst nt
        have vl := hp.1.1
        rw [valid_locs] at vl
        have vp := hp.1.2
        rw [valid_ptree] at vp
        obtain ⟨_,hr,hvs⟩ := vp
        have cases' := (rule xs).1 hr
        have shape : (∃ x, xs = [x] ∧ ptree_head x = NN nEbase) ∨
            ∃ x y, xs = [x,y] ∧ ptree_head x = NN nEapp ∧ ptree_head y = NN nEbase := by
          cases xs with
          | nil => simp [MAP] at cases'
          | cons x xs =>
            cases xs with
            | nil => simp_all [MAP]
            | cons y xs => cases xs <;> simp [MAP] at cases' ⊢ <;> grind
        rcases shape with ⟨x,rfl,hx⟩ | ⟨x,y,rfl,hx,hy⟩
        · have tx : typed nEbase x := ⟨⟨vl.2 x (by simp),hvs x (by simp)⟩,hx⟩
          have hl := vl.1
          subst l
          exact ⟨node [b],x,one hb,tx,by simp [ptree_loc,MAP,merge_list_locs],
            by simp [node,mkNd,ptree_loc,ptree_list_loc,MAP,merge_list_locs],
            by simp [node,mkNd,real_fringe,FLAT,MAP],by simp [node,mkNd,left_insert1,ptree_list_loc]⟩
        · have tx : typed nEapp x := ⟨⟨vl.2 x (by simp),hvs x (by simp)⟩,hx⟩
          have ty : typed nEbase y := ⟨⟨vl.2 y (by simp),hvs y (by simp)⟩,hy⟩
          obtain ⟨p',b',tp,tb,hl,_,hf,he⟩ := ih (sizeOf x) (by subst sz; simp_wf; omega) x y rfl tx ty
            (fun q h => tokens q (by simp [real_fringe,FLAT,MAP,h]))
          have hl0 := vl.1
          subst l
          refine ⟨node [p',b],b',two tp hb,tb,?_,?_,?_,?_⟩
          · simpa [ptree_loc,merge_list_locs,merge_locs,leftLoc,MAP] using hl
          · simp [node,mkNd,ptree_loc,ptree_list_loc,merge_list_locs,merge_locs,rightLoc,MAP]
          · simpa [node,mkNd,real_fringe,FLAT,MAP,List.append_assoc] using congrArg (· ++ real_fringe b) hf
          · change node [node [x,y],b] = node [left_insert1 b' p',b]
            rw [he]
  rintro p b pf bf ⟨vp,hp,fp,vb,hb,fb⟩
  obtain ⟨p',b',tp,tb,hl,hr,hf,he⟩ := rotate _ p b rfl ⟨vp,hp⟩ ⟨vb,hb⟩ (by
    intro q hq
    rw [fp] at hq
    obtain ⟨⟨tk,l⟩,_,rfl⟩ := List.mem_map.mp hq
    trivial)
  exact ⟨p',b',tp.1,tb.1,hl,hr,tp.2,tb.2,by simpa [fp,fb,MAP] using hf,he⟩

/- HOL4: ∀bpt dpt.
     valid_locs dpt ⇒
       ptree_loc (left_insert2 bpt dpt) =
       merge_locs (ptree_loc bpt) (ptree_loc dpt) -/
theorem ptree_loc_left_insert2 {α β : Type} :
    ∀ (bpt : parsetree α β locs) dpt,
         valid_locs dpt →
           ptree_loc (left_insert2 bpt dpt) =
           merge_locs (ptree_loc bpt) (ptree_loc dpt) := by
  intro subpt pt
  fun_induction left_insert2 subpt pt with
  | case1 => intro _; rfl
  | case2 => intro _; rfl
  | case3 n l pair child =>
    obtain ⟨m,v⟩ := pair
    intro hv
    rw [valid_locs] at hv
    have hv' := hv.2 (Nd (m,v) [child]) (by simp)
    rw [valid_locs] at hv'
    change merge_list_locs [merge_list_locs [ptree_loc subpt],ptree_loc child] = merge_locs _ l
    rw [hv.1]
    simp [MAP,merge_list_locs,ptree_loc,hv'.1]
  | case4 n l x xs hn ih =>
    intro hv
    rw [valid_locs] at hv
    change merge_list_locs (ptree_loc (left_insert2 subpt x) :: MAP ptree_loc xs) = merge_locs _ l
    rw [hv.1,ih (hv.2 _ (by simp))]
    cases xs <;> simp [MAP,merge_list_locs_HDLAST,LAST,merge_locs]

/- HOL4: left_insert2 pt (FOLDL (λa b. mkNd (mkNT P) [a; b]) acc arg) =
    FOLDL (λa b. mkNd (mkNT P) [a; b]) (left_insert2 pt acc) arg -/
theorem left_insert2_FOLDL {α : Type} (pt : parsetree α MMLnonT locs) :
    ∀ P acc arg, left_insert2 pt (FOLDL (fun a b => mkNd (mkNT P) [a, b]) acc arg) =
        FOLDL (fun a b => mkNd (mkNT P) [a, b]) (left_insert2 pt acc) arg := by 
  intro P acc xs
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    change left_insert2 pt (FOLDL _ (mkNd (mkNT P) [acc,x]) xs) = FOLDL _ (mkNd (mkNT P) [left_insert2 pt acc,x]) xs
    rw [ih]
    simp [mkNd,left_insert2]

/- HOL4: ∀pt bpt pf bf.
      valid_lptree cmlG pt ∧ ptree_head pt = NN nDType ∧
      real_fringe pt = MAP (TK ## I) pf ∧
      valid_lptree cmlG bpt ∧ ptree_head bpt = NN nTyOp ∧
      real_fringe bpt = MAP (TK ## I) bf ⇒
      ∃pt' bpt'.
        valid_lptree cmlG pt' ∧ valid_lptree cmlG bpt' ∧
        valid_lptree cmlG (leftmost pt') ∧
        ptree_head (leftmost pt') = NN nTyOp ∧
        ptree_head pt' = NN nDType ∧ ptree_head bpt' = NN nTbase ∧
        real_fringe bpt' ++ real_fringe pt' = MAP (TK ## I) (pf ++ bf) ∧
        leftLoc (ptree_loc bpt') = leftLoc (ptree_loc pt) ∧
        rightLoc (ptree_loc pt') = rightLoc (ptree_loc bpt) ∧
        mkNd (mkNT nDType) [pt; bpt] = left_insert2 bpt' pt' -/
theorem dtype_reassociated :
    ∀ pt bpt pf bf,
          valid_lptree cmlG pt ∧ ptree_head pt = NN nDType ∧
          real_fringe pt = MAP (PAIR_MAP TK HOL.I) pf ∧
          valid_lptree cmlG bpt ∧ ptree_head bpt = NN nTyOp ∧
          real_fringe bpt = MAP (PAIR_MAP TK HOL.I) bf →
          ∃ pt' bpt',
            valid_lptree cmlG pt' ∧ valid_lptree cmlG bpt' ∧
            valid_lptree cmlG (leftmost pt') ∧
            ptree_head (leftmost pt') = NN nTyOp ∧
            ptree_head pt' = NN nDType ∧ ptree_head bpt' = NN nTbase ∧
            real_fringe bpt' ++ real_fringe pt' = MAP (PAIR_MAP TK HOL.I) (pf ++ bf) ∧
            leftLoc (ptree_loc bpt') = leftLoc (ptree_loc pt) ∧
            rightLoc (ptree_loc pt') = rightLoc (ptree_loc bpt) ∧
            mkNd (mkNT nDType) [pt, bpt] = left_insert2 bpt' pt' := by 
  let typed (n : MMLnonT) (pt : mlptree) := valid_lptree cmlG pt ∧ ptree_head pt = NN n
  let node (xs : List mlptree) := mkNd (mkNT nDType) xs
  have rule (xs : List mlptree) : FAPPLY cmlG.rules (mkNT nDType) (MAP ptree_head xs) ↔
      MAP ptree_head xs = [NN nDType,NN nTyOp] ∨ MAP ptree_head xs = [NN nTbase] := by
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp [LIST_TO_SET]
  have one {a} (h : typed nTbase a) : typed nDType (node [a]) :=
    ⟨(pegSound.valid_lptree_mkNd _ _ _).2 ⟨Aux.M3PartD.in_grammar _,(rule _).2 (Or.inr (by simp [MAP,h.2])),
      by
        intro p hp
        have eq : p = a := by simpa [MEM] using hp
        exact eq.symm ▸ h.1⟩,rfl⟩
  let base (p : mlptree) := mkNd (mkNT nTbase) [p]
  have makeBase {p} (h : typed nTyOp p) : typed nTbase (base p) := by
    refine ⟨(pegSound.valid_lptree_mkNd _ _ _).2 ⟨Aux.M3PartD.in_grammar _,?_,?_⟩,rfl⟩
    · rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact Or.inl (Or.inl (Or.inr (by simp [LIST_TO_SET,MAP,h.2])))
    · intro x hx
      have eq : x = p := by simpa [MEM] using hx
      exact eq.symm ▸ h.1
  have two {a b} (h : typed nDType a) (k : typed nTyOp b) : typed nDType (node [a,b]) :=
    ⟨(pegSound.valid_lptree_mkNd _ _ _).2 ⟨Aux.M3PartD.in_grammar _,(rule _).2 (Or.inl (by simp [MAP,h.2,k.2])),
      by intro p hp; simp [MEM] at hp; rcases hp with rfl | rfl <;> first | exact h.1 | exact k.1⟩,rfl⟩
  have rotate (sz : Nat) (p b : mlptree) (hs : sizeOf p = sz) (hp : typed nDType p) (hb : typed nTyOp b)
      (tokens : ∀ q ∈ real_fringe p, isTOK q.1) :
      ∃ p' b', typed nDType p' ∧ typed nTbase b' ∧ typed nTyOp (leftmost p') ∧
        leftLoc (ptree_loc b') = leftLoc (ptree_loc p) ∧
        rightLoc (ptree_loc p') = rightLoc (ptree_loc b) ∧
        real_fringe b' ++ real_fringe p' = real_fringe p ++ real_fringe b ∧
        node [p,b] = left_insert2 b' p' := by
    induction sz using Nat.strongRecOn generalizing p b with
    | ind sz ih =>
      cases p with
      | Lf q =>
        obtain ⟨sym,l⟩ := q
        have h := tokens (sym,l) (by simp [real_fringe])
        have eq : sym = NN nDType := hp.2
        cases eq; exact False.elim h
      | Nd pair xs =>
        obtain ⟨nt,l⟩ := pair
        have eq : nt = mkNT nDType := symbol.NT.inj hp.2
        subst nt
        have vl := hp.1.1
        rw [valid_locs] at vl
        have vp := hp.1.2
        rw [valid_ptree] at vp
        obtain ⟨_,hr,hvs⟩ := vp
        have cases' := (rule xs).1 hr
        have shape : (∃ x, xs = [x] ∧ ptree_head x = NN nTbase) ∨
            ∃ x y, xs = [x,y] ∧ ptree_head x = NN nDType ∧ ptree_head y = NN nTyOp := by
          cases xs with
          | nil => simp [MAP] at cases'
          | cons x xs =>
            cases xs with
            | nil => simp_all [MAP]
            | cons y xs => cases xs <;> simp [MAP] at cases' ⊢ <;> grind
        rcases shape with ⟨x,rfl,hx⟩ | ⟨x,y,rfl,hx,hy⟩
        · have tx : typed nTbase x := ⟨⟨vl.2 x (by simp),hvs x (by simp)⟩,hx⟩
          have hl := vl.1
          subst l
          exact ⟨node [base b],x,one (makeBase hb),tx,by simpa [node,base,mkNd,leftmost,mkNT,HD] using hb,by simp [ptree_loc,MAP,merge_list_locs],
            by simp [node,base,mkNd,ptree_loc,ptree_list_loc,MAP,merge_list_locs],
            by simp [node,base,mkNd,real_fringe,FLAT,MAP],by simp [node,base,mkNd,left_insert2,ptree_list_loc]⟩
        · have tx : typed nDType x := ⟨⟨vl.2 x (by simp),hvs x (by simp)⟩,hx⟩
          have ty : typed nTyOp y := ⟨⟨vl.2 y (by simp),hvs y (by simp)⟩,hy⟩
          obtain ⟨p',b',tp,tb,lm,hl,_,hf,he⟩ := ih (sizeOf x) (by subst sz; simp_wf; omega) x y rfl tx ty
            (fun q h => tokens q (by simp [real_fringe,FLAT,MAP,h]))
          have hl0 := vl.1
          subst l
          refine ⟨node [p',b],b',two tp hb,tb,by simpa [node,mkNd,leftmost,mkNT] using lm,?_,?_,?_,?_⟩
          · simpa [ptree_loc,merge_list_locs,merge_locs,leftLoc,MAP] using hl
          · simp [node,base,mkNd,ptree_loc,ptree_list_loc,merge_list_locs,merge_locs,rightLoc,MAP]
          · simpa [node,mkNd,real_fringe,FLAT,MAP,List.append_assoc] using congrArg (· ++ real_fringe b) hf
          · have unfoldInsert : left_insert2 b' (node [p',b]) = node [left_insert2 b' p',b] := by simp [node,mkNd,left_insert2]
            rw [unfoldInsert,← he]
            rfl
  rintro p b pf bf ⟨vp,hp,fp,vb,hb,fb⟩
  obtain ⟨p',b',tp,tb,lm,hl,hr,hf,he⟩ := rotate _ p b rfl ⟨vp,hp⟩ ⟨vb,hb⟩ (by
    intro q hq
    rw [fp] at hq
    obtain ⟨⟨tk,l⟩,_,rfl⟩ := List.mem_map.mp hq
    trivial)
  exact ⟨p',b',tp.1,tb.1,lm.1,lm.2,tp.2,tb.2,by simpa [fp,fb,MAP] using hf,hl,hr,he⟩

/- HOL4: (left_insert (mkNd n [c0]) n sep c = mkNd n [mkNd n [c]; sep; c0]) ∧
   (left_insert (mkNd n [p'; s'; c']) n sep c =
      mkNd n [left_insert p' n sep c; s'; c']) -/
theorem left_insert_mkNd {α β : Type} (c : parsetree α β locs) :
    ∀ n c0 sep p' s' c', (left_insert (mkNd n [c0]) n sep c = mkNd n [mkNd n [c], sep, c0]) ∧
       (left_insert (mkNd n [p', s', c']) n sep c =
          mkNd n [left_insert p' n sep c, s', c']) := by intros; simp [left_insert, mkNd]

/- HOL4: ∀bpt n sep c.
     valid_locs bpt ⇒
       ptree_loc (left_insert bpt n sep c) =
       merge_locs (ptree_loc c) (ptree_loc bpt) -/
theorem ptree_loc_left_insert {α β : Type} :
    ∀ (bpt : parsetree α β locs) n sep c,
         valid_locs bpt →
           ptree_loc (left_insert bpt n sep c) =
           merge_locs (ptree_loc c) (ptree_loc bpt) := by 
  intro pt n sep c
  fun_induction left_insert pt n sep c <;> intro hv <;>
    simp_all only [left_insert, ↓reduceIte,mkNd,ptree_loc,ptree_list_loc] <;> try rfl
  all_goals try rw [valid_locs] at hv
  all_goals try rw [hv.1]
  all_goals simp_all [MAP,merge_list_locs,merge_locs]
  all_goals first | rfl | (rename_i ih; have hp := congrArg (fun p : locs => p.1) ih; exact hp)

/- HOL4: ∀G P SEP C ppt spt cpt pf sf cf.
      G.rules ' P = {[NT P; SEP; C]; [C]} ⇒
      valid_lptree G ppt ∧ ptree_head ppt = NT P ∧
        real_fringe ppt = MAP (TOK ## I) pf ∧
      valid_lptree G spt ∧ ptree_head spt = SEP ∧
        real_fringe spt = MAP (TOK ## I) sf ∧
      valid_lptree G cpt ∧ ptree_head cpt = C ∧
        real_fringe cpt = MAP (TOK ## I) cf ⇒
      ∃cpt' spt' ppt'.
        valid_lptree G ppt' ∧ ptree_head ppt' = NT P ∧
        valid_lptree G spt' ∧ ptree_head spt' = SEP ∧
        valid_lptree G cpt' ∧ ptree_head cpt' = C ∧
        real_fringe cpt' ++ real_fringe spt' ++ real_fringe ppt' =
          MAP (TOK ## I) (pf ++ sf ++ cf) ∧
        leftLoc (ptree_loc cpt') = leftLoc (ptree_loc ppt) ∧
        rightLoc (ptree_loc ppt') = rightLoc (ptree_loc cpt) ∧
        mkNd P [ppt; spt; cpt] = left_insert ppt' P spt' cpt' -/
theorem lassoc_reassociated {α β : Type} :
    ∀ (G : grammar.grammar α β) P SEP child ppt spt cpt pf sf cf,
          FAPPLY G.rules P = (LIST_TO_SET [[grammar.NT P, SEP, child], [child]]) →
          valid_lptree G ppt ∧ ptree_head ppt = grammar.NT P ∧
            real_fringe ppt = MAP (PAIR_MAP TOK HOL.I) pf ∧
          valid_lptree G spt ∧ ptree_head spt = SEP ∧
            real_fringe spt = MAP (PAIR_MAP TOK HOL.I) sf ∧
          valid_lptree G cpt ∧ ptree_head cpt = child ∧
            real_fringe cpt = MAP (PAIR_MAP TOK HOL.I) cf →
          ∃ cpt' spt' ppt',
            valid_lptree G ppt' ∧ ptree_head ppt' = grammar.NT P ∧
            valid_lptree G spt' ∧ ptree_head spt' = SEP ∧
            valid_lptree G cpt' ∧ ptree_head cpt' = child ∧
            real_fringe cpt' ++ real_fringe spt' ++ real_fringe ppt' =
              MAP (PAIR_MAP TOK HOL.I) (pf ++ sf ++ cf) ∧
            leftLoc (ptree_loc cpt') = leftLoc (ptree_loc ppt) ∧
            rightLoc (ptree_loc ppt') = rightLoc (ptree_loc cpt) ∧
            mkNd P [ppt, spt, cpt] = left_insert ppt' P spt' cpt' := by 
  intro G P SEP C ppt spt cpt pf sf cf rules
  rintro ⟨vp,hp,fp,vs,hs,fs,vc,hc,fc⟩
  have hd : FDOM G.rules P := by
    cases ppt with
    | Lf q =>
      obtain ⟨s,l⟩ := q
      have hm : (s,l) ∈ MAP (PAIR_MAP TOK HOL.I) pf := fp ▸ (by simp [real_fringe])
      obtain ⟨⟨tk,loc⟩,_,he⟩ := List.mem_map.mp hm
      cases he
      cases hp
    | Nd q xs =>
      obtain ⟨n,l⟩ := q
      cases symbol.NT.inj hp
      have hv := vp.2
      rw [valid_ptree] at hv
      exact hv.1
  let typed (sym : symbol α β) (pt : parsetree α β locs) := valid_lptree G pt ∧ ptree_head pt = sym
  let node (xs : List (parsetree α β locs)) := mkNd P xs
  have rule (xs : List (parsetree α β locs)) : FAPPLY G.rules P (MAP ptree_head xs) ↔
      MAP ptree_head xs = [grammar.NT P,SEP,C] ∨ MAP ptree_head xs = [C] := by
    rw [rules]; simp [LIST_TO_SET]
  have one {a} (h : typed C a) : typed (grammar.NT P) (node [a]) :=
    ⟨(pegSound.valid_lptree_mkNd _ _ _).2 ⟨hd,(rule _).2 (Or.inr (by simp [MAP,h.2])),
      by
        intro p hp
        have eq : p = a := by simpa [MEM] using hp
        exact eq.symm ▸ h.1⟩,rfl⟩
  have two {a m b} (h : typed (grammar.NT P) a) (hm : typed SEP m) (k : typed C b) : typed (grammar.NT P) (node [a,m,b]) :=
    ⟨(pegSound.valid_lptree_mkNd _ _ _).2 ⟨hd,(rule _).2 (Or.inl (by simp [MAP,h.2,hm.2,k.2])),
      by intro p hp; simp [MEM] at hp; rcases hp with rfl | rfl | rfl <;> first | exact h.1 | exact hm.1 | exact k.1⟩,rfl⟩
  have rotate (sz : Nat) (p m b : (parsetree α β locs)) (hs : sizeOf p = sz) (hp : typed (grammar.NT P) p) (hm : typed SEP m) (hb : typed C b)
      (tokens : ∀ q ∈ real_fringe p, isTOK q.1) :
      ∃ p' m' b', typed (grammar.NT P) p' ∧ typed SEP m' ∧ typed C b' ∧
        leftLoc (ptree_loc b') = leftLoc (ptree_loc p) ∧
        rightLoc (ptree_loc p') = rightLoc (ptree_loc b) ∧
        real_fringe b' ++ real_fringe m' ++ real_fringe p' = real_fringe p ++ real_fringe m ++ real_fringe b ∧
        node [p,m,b] = left_insert p' P m' b' := by
    induction sz using Nat.strongRecOn generalizing p m b with
    | ind sz ih =>
      cases p with
      | Lf q =>
        obtain ⟨sym,l⟩ := q
        have h := tokens (sym,l) (by simp [real_fringe])
        have eq : sym = grammar.NT P := hp.2
        cases eq; exact False.elim h
      | Nd pair xs =>
        obtain ⟨nt,l⟩ := pair
        have eq : nt = P := symbol.NT.inj hp.2
        subst nt
        have vl := hp.1.1
        rw [valid_locs] at vl
        have vp := hp.1.2
        rw [valid_ptree] at vp
        obtain ⟨_,hr,hvs⟩ := vp
        have cases' := (rule xs).1 hr
        have shape : (∃ x, xs = [x] ∧ ptree_head x = C) ∨
            ∃ x z y, xs = [x,z,y] ∧ ptree_head x = grammar.NT P ∧ ptree_head z = SEP ∧ ptree_head y = C := by
          cases xs with
          | nil => simp [MAP] at cases'
          | cons x xs =>
            cases xs with
            | nil => simp_all [MAP]
            | cons z xs =>
              cases xs with
              | nil => simp [MAP] at cases'
              | cons y xs => cases xs <;> simp [MAP] at cases' ⊢ <;> grind
        rcases shape with ⟨x,rfl,hx⟩ | ⟨x,z,y,rfl,hx,hz,hy⟩
        · have tx : typed C x := ⟨⟨vl.2 x (by simp),hvs x (by simp)⟩,hx⟩
          have hl := vl.1
          subst l
          exact ⟨node [b],m,x,one hb,hm,tx,by simp [ptree_loc,MAP,merge_list_locs],
            by simp [node,mkNd,ptree_loc,ptree_list_loc,MAP,merge_list_locs],
            by simp [node,mkNd,real_fringe,FLAT,MAP],by simp [node,mkNd,left_insert,ptree_list_loc]⟩
        · have tx : typed (grammar.NT P) x := ⟨⟨vl.2 x (by simp),hvs x (by simp)⟩,hx⟩
          have ty : typed C y := ⟨⟨vl.2 y (by simp),hvs y (by simp)⟩,hy⟩
          have tz : typed SEP z := ⟨⟨vl.2 z (by simp),hvs z (by simp)⟩,hz⟩
          obtain ⟨p',m',b',tp,tm,tb,hl,_,hf,he⟩ := ih (sizeOf x) (by subst sz; simp_wf; omega) x z y rfl tx tz ty
            (fun q h => tokens q (by simp [real_fringe,FLAT,MAP,h]))
          have hl0 := vl.1
          subst l
          refine ⟨node [p',m,b],m',b',two tp hm hb,tm,tb,?_,?_,?_,?_⟩
          · simpa [ptree_loc,merge_list_locs,merge_locs,leftLoc,MAP] using hl
          · simp [node,mkNd,ptree_loc,ptree_list_loc,merge_list_locs,merge_locs,rightLoc,MAP]
          · simpa [node,mkNd,real_fringe,FLAT,MAP,List.append_assoc] using congrArg (· ++ real_fringe m ++ real_fringe b) hf
          · rw [(left_insert_mkNd _ _ b _ p' m b).2,← he]
            rfl
  obtain ⟨p',m',b',tp,tm,tb,hl,hr,hf,he⟩ := rotate _ ppt spt cpt rfl ⟨vp,hp⟩ ⟨vs,hs⟩ ⟨vc,hc⟩ (by
    intro q hq
    rw [fp] at hq
    obtain ⟨⟨tk,l⟩,_,rfl⟩ := List.mem_map.mp hq
    trivial)
  exact ⟨b',m',p',tp.1,tp.2,tm.1,tm.2,tb.1,tb.2,by simpa [fp,fs,fc,MAP] using hf,hl,hr,he⟩

/- HOL4: left_insert (mk_linfix N acc arg) N s c =
    mk_linfix N (left_insert acc N s c) arg -/
theorem left_insert_mk_linfix {α β : Type} (acc : parsetree α β locs) :
    ∀ N arg s c, left_insert (mk_linfix N acc arg) N s c =
        mk_linfix N (left_insert acc N s c) arg := by 
  intro n arg s c
  fun_induction mk_linfix n acc arg with
  | case1 => rfl
  | case2 => rfl
  | case3 acc op t rest ih =>
    simp only [mk_linfix,ih]
    congr 1
    simp [mkNd,left_insert]

/- HOL4: p \/ x ≠ y ⇔ (x = y ⇒ p) -/
theorem elim_disjineq {α : Type} (p : Prop) (x y : α) :
    p ∨ x ≠ y ↔ (x = y → p) := by by_cases h : x = y <;> simp [h]

/- HOL4: (!x. P x ⇔ (x = y)) ==> P y -/
theorem elim_det {α : Type} (P : α → Prop) (y : α) :
    (∀ x, P x ↔ (x = y)) → P y := by intro h; exact (h y).2 rfl

/- HOL4: peg_eval G (i0, seql syms f) (Failure fl fe) ⇒
    ∀f' r. peg_eval G (i0, seql syms f') r ⇔ r = (Failure fl fe) -/
theorem peg_seql_NONE_det {α β γ ε : Type} (G : peg.peg α β (List γ) ε) :
    ∀ i0 syms f fl fe, peg_eval G (i0, seql syms f) (Failure fl fe) →
        ∀ f' r, peg_eval G (i0, seql syms f') r ↔ r = (Failure fl fe) := by 
  intro i syms f fl fe h f' r
  have hf : peg_eval G (i,seql syms f') (Failure fl fe) := by
    cases h with
    | seq_fail1 hp => exact .seq_fail1 hp
    | seq_fail2 _ hp => cases hp
  exact ⟨Aux.M3PartD.peg_unique hf r,fun he => he ▸ hf⟩

/- HOL4: t ∉ firstSet cmlG [NT N] ∧ ¬peg0 cmlPEG (nt N I) ∧ nt N I ∈ Gexprs cmlPEG ⇒
  ¬peg_eval cmlPEG ((t,l)::i0, nt N I) (Success i r e0) -/
theorem firstSet_respect_peg_eval_not_success :
    t ∉ firstSet cmlG [grammar.NT N] ∧ ¬ peg0 cmlPEG.cmlPEG (nt N HOL.I) ∧ nt N HOL.I ∈ Gexprs cmlPEG.cmlPEG →
      ¬ peg_eval cmlPEG.cmlPEG ((t,l)::i0, nt N HOL.I) (Success i r e0) := by intro h he; cases (peg_respects_firstSets_rwt h _).1 he

/- HOL4: ¬peg_eval cmlPEG ((RaiseT,loc)::i0, nt (mkNT nElogicOR) I) (Success i r eo) ∧
   ¬peg_eval cmlPEG ((FnT,loc)::i0, nt (mkNT nElogicOR) I) (Success i r eo) ∧
   ¬peg_eval cmlPEG ((CaseT,loc)::i0, nt (mkNT nElogicOR) I) (Success i r eo) ∧
   ¬peg_eval cmlPEG ((IfT,loc)::i0, nt (mkNT nElogicOR) I) (Success i r eo) -/
theorem eOR_wrongtok (loc : locs) :
    ¬ peg_eval cmlPEG.cmlPEG ((RaiseT,loc)::i0, nt (mkNT nElogicOR) HOL.I) (Success i r eo) ∧
       ¬ peg_eval cmlPEG.cmlPEG ((FnT,loc)::i0, nt (mkNT nElogicOR) HOL.I) (Success i r eo) ∧
       ¬ peg_eval cmlPEG.cmlPEG ((CaseT,loc)::i0, nt (mkNT nElogicOR) HOL.I) (Success i r eo) ∧
       ¬ peg_eval cmlPEG.cmlPEG ((IfT,loc)::i0, nt (mkNT nElogicOR) HOL.I) (Success i r eo) := by 
  have bad (t : token) (hm : ¬ firstSet cmlG [NN nElogicOR] t)
      (h : peg_eval cmlPEG.cmlPEG ((t,loc)::i0,nt (mkNT nElogicOR) HOL.I) (Success i r eo)) : False := by
    obtain ⟨pt,_,hh,hv,hf⟩ := pegSound.peg_sound _ _ _ _ _ h
    have len := pegSound.rfringe_length_not_nullable _ _ Aux.M3PartD.nonnullable_nElogicOR pt hh hv
    apply hm
    cases he : real_fringe pt with
    | nil => simp [he,LENGTH] at len
    | cons p ps =>
      rw [he] at hf
      have ht := (List.cons.inj hf).1
      rw [← ht] at he
      have claim := rfirstSet_nonempty_fringe _ _ t loc _ ⟨he,hv⟩
      rw [hh] at claim
      exact claim
  repeat' apply And.intro
  all_goals apply bad
  all_goals simp [Aux.M3PartD.starts_nElogicOR,Aux.M3PartD.starts_nEbase,
    Aux.M3PartD.starts_nConstructorName,Aux.M3PartD.starts_nFQV,Aux.M3PartD.starts_nEliteral,
    Aux.M3PartD.starts_nV,UNION,LIST_TO_SET]

/- HOL4: peg_eval G (i0, seq e1 (empty []) f) r =
  ∃r0. peg_eval G (i0, e1) r0 ∧
       ((∃fl fe. r0 = Failure fl fe ∧ r = r0) ∨
        (∃i r00 eo. r0 = Success i r00 eo ∧ r = Success i (f r00 []) NONE)) -/
theorem peg_eval_seqempty {α β γ ε : Type} (G : peg.peg α β (List γ) ε) :
    ∀ i0 e1 f r, peg_eval G (i0, peg.seq e1 (peg.empty []) f) r ↔
      ∃ r0, peg_eval G (i0, e1) r0 ∧
           ((∃ fl fe, r0 = Failure fl fe ∧ r = r0) ∨
            (∃ i r00 eo, r0 = Success i r00 eo ∧ r = Success i (f r00 []) none)) := by 
  intro i a f r
  constructor
  · intro h
    cases h with
    | seq_fail1 hp => exact ⟨_,hp,Or.inl ⟨_,_,rfl,rfl⟩⟩
    | seq_fail2 hp hq => cases hq
    | seq_success hp hq => cases hq; exact ⟨_,hp,Or.inr ⟨_,_,_,rfl,rfl⟩⟩
  · rintro ⟨_,hp,(⟨l,e,rfl,rfl⟩ | ⟨j,v,o,rfl,rfl⟩)⟩
    · exact .seq_fail1 hp
    · exact .seq_success hp .empty

/- HOL4: peg_eval G (i0, nt N f) r ⇔
    ∃r0. r = resultmap f r0 ∧ N ∈ FDOM G.rules ∧ peg_eval G (i0, G.rules ' N) r0 -/
theorem peg_eval_NT {α β γ ε : Type} (G : peg.peg α β γ ε) :
    ∀ i0 N f r, peg_eval G (i0, nt N f) r ↔
        ∃ r0, r = resultmap f r0 ∧ N ∈ FDOM G.rules ∧ peg_eval G (i0, @FAPPLY _ _ ⟨G.start⟩ G.rules N) r0 := by 
  intro i n f r
  constructor
  · intro h
    cases h with
    | nt hl hp =>
      change G.rules.look n = _ at hl
      exact ⟨_,rfl,by change (G.rules.look n).isSome = true; simp [hl],by simpa [FAPPLY,hl] using hp⟩
  · rintro ⟨r,rfl,hd,hp⟩
    cases hl : G.rules.look n with
    | none => simp [FDOM, Membership.mem,hl] at hd
    | some e => exact .nt hl (by simpa [FAPPLY,hl] using hp)

/- HOL4: left_insert1 pt1 (mkNd (mkNT nEapp) [pt2]) =
   mkNd (mkNT nEapp) [mkNd (mkNT nEapp) [pt1]; pt2] -/
theorem left_insert1_mkNd {α : Type} (pt1 pt2 : parsetree α MMLnonT locs) :
    left_insert1 pt1 (mkNd (mkNT nEapp) [pt2]) =
       mkNd (mkNT nEapp) [mkNd (mkNT nEapp) [pt1], pt2] := by simp [mkNd,left_insert1]

/- HOL4: (∀pt' pfx' sfx' N.
       LENGTH pfx' < LENGTH master ∧ valid_lptree cmlG pt' ∧
       mkNT N ∈ FDOM cmlPEG.rules ∧
       ptree_head pt' = NN N ∧ real_fringe pt' = MAP (TK ## I) pfx' ∧
       (sfx' ≠ [] ⇒ FST (HD sfx') ∈ stoppers N) ⇒
       ∃eo.
         peg_eval cmlPEG (pfx' ++ sfx', nt(mkNT N)I) (Success sfx' [pt'] eo)) ∧
    (∀pt' sfx'.
       valid_lptree cmlG pt' ∧ ptree_head pt' = NN nEbase ∧
       real_fringe pt' = MAP (TK ## I) master ∧
       (sfx' ≠ [] ⇒ FST (HD sfx') ∈ stoppers nEbase) ⇒
       ∃eo.
       peg_eval cmlPEG (master ++ sfx', nt (mkNT nEbase) I)
                (Success sfx' [pt'] eo))
    ⇒
     ∀pfx apt sfx.
       IS_SUFFIX master pfx ∧ valid_lptree cmlG apt ∧
       ptree_head apt = NN nEapp ∧ real_fringe apt = MAP (TK ## I) pfx ∧
       (sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers nEapp) ⇒
       ∃eo.
         peg_eval cmlPEG (pfx ++ sfx, nt (mkNT nEapp) I) (Success sfx [apt] eo) -/
theorem eapp_complete :
    (∀ pt' pfx' sfx' N,
           LENGTH pfx' < LENGTH master ∧ valid_lptree cmlG pt' ∧
           mkNT N ∈ FDOM cmlPEG.cmlPEG.rules ∧
           ptree_head pt' = NN N ∧ real_fringe pt' = MAP (PAIR_MAP TK HOL.I) pfx' ∧
           (sfx' ≠ [] → Prod.fst (HD sfx') ∈ stoppers N) →
           ∃ eo,
             peg_eval cmlPEG.cmlPEG (pfx' ++ sfx', nt (mkNT N) HOL.I) (Success sfx' [pt'] eo)) ∧
        (∀ pt' sfx',
           valid_lptree cmlG pt' ∧ ptree_head pt' = NN nEbase ∧
           real_fringe pt' = MAP (PAIR_MAP TK HOL.I) master ∧
           (sfx' ≠ [] → Prod.fst (HD sfx') ∈ stoppers nEbase) →
           ∃ eo,
           peg_eval cmlPEG.cmlPEG (master ++ sfx', nt (mkNT nEbase) HOL.I)
                    (Success sfx' [pt'] eo))
        →
         ∀ pfx apt sfx,
           IS_SUFFIX master pfx ∧ valid_lptree cmlG apt ∧
           ptree_head apt = NN nEapp ∧ real_fringe apt = MAP (PAIR_MAP TK HOL.I) pfx ∧
           (sfx ≠ [] → Prod.fst (HD sfx) ∈ stoppers nEapp) →
           ∃ eo,
             peg_eval cmlPEG.cmlPEG (pfx ++ sfx, nt (mkNT nEapp) HOL.I) (Success sfx [apt] eo) := by 
  rintro ⟨small,full⟩ pf pt sf ⟨part,valid,head,fr,stop⟩
  have bound : pf.length < master.length ∨ pf = master := by
    obtain ⟨q,rfl⟩ := part
    cases q <;> simp <;> omega
  have na : ¬ nullableNT cmlG (mkNT nEbase) := Aux.M3PartD.nonnullable_nEbase
  obtain ⟨fl,fe,fail⟩ := Aux.M3PartD.fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.1 na sf (by
    rintro tk l tl rfl
    have h := (stop (by simp)).2
    exact h)
  obtain ⟨c,i,args,eo,err,hc,ha,hfold⟩ := Aux.M3PartD.parse_application_spine nEapp nEbase nEbase master
    (by intro xs h; rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h; simpa [LIST_TO_SET,or_comm] using h)
    Aux.M3PartD.nonnullable_nEapp na
    (by
      rintro p xs tail (h | rfl) v hp ff
      · exact small p xs tail nEbase ⟨h,v,FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.1,hp,ff,fun _ => True.intro⟩
      · exact full p tail ⟨v,hp,ff,fun _ => True.intro⟩)
    (by intro p xs tail h v hp ff; exact small p xs tail nEbase ⟨h,v,FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.1,hp,ff,fun _ => True.intro⟩)
    pt pf sf bound valid head fr fl fe fail
  exact Aux.M3PartD.finish_application FDOM_cmlPEG_nts.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc ha hfold

/- HOL4: peg_eval cmlPEG ((t,l) :: rest, nt N I) (Success sfx res eo) ∧
   nt N I ∈ Gexprs cmlPEG ∧ ¬peg0 cmlPEG (nt N I) ⇒
   t ∈ firstSet cmlG [NT N] -/
theorem peg_respects_firstSets' :
    peg_eval cmlPEG.cmlPEG ((t,l) :: rest, nt N HOL.I) (Success sfx res eo) ∧
       nt N HOL.I ∈ Gexprs cmlPEG.cmlPEG ∧ ¬ peg0 cmlPEG.cmlPEG (nt N HOL.I) →
       t ∈ firstSet cmlG [grammar.NT N] := by rintro ⟨he,hg,hp⟩; exact Classical.byContradiction (fun hn => firstSet_respect_peg_eval_not_success ⟨hn,hp,hg⟩ he)

/- HOL4: peg_eval cmlPEG (i0, nt (mkNT nUQConstructorName) I) (Success i r eo) ⇒
   peg_eval cmlPEG (i0 ++ sfx, nt (mkNT nUQConstructorName) I)
     (Success (i ++ sfx) r eo) -/
theorem nUQConstructorName_input_monotone :
    peg_eval cmlPEG.cmlPEG (i0, nt (mkNT nUQConstructorName) HOL.I) (Success i r eo) →
       peg_eval cmlPEG.cmlPEG (i0 ++ sfx, nt (mkNT nUQConstructorName) HOL.I)
         (Success (i ++ sfx) r eo) := by 
  intro h
  cases i0 with
  | cons hd tl => exact Aux.M3PartD.stable_nUQConstructorName hd tl _ sfx h
  | nil => exact False.elim (Aux.M3PartD.nonnullable_nUQConstructorName (peg_eval_NIL_NT h).1)

/- HOL4: peg_eval cmlPEG (i0, nt (mkNT nConstructorName) I) (Success i r eo) ⇒
   peg_eval cmlPEG (i0 ++ sfx, nt (mkNT nConstructorName) I)
     (Success (i ++ sfx) r eo) -/
theorem nConstructorName_input_monotone :
    peg_eval cmlPEG.cmlPEG (i0, nt (mkNT nConstructorName) HOL.I) (Success i r eo) →
       peg_eval cmlPEG.cmlPEG (i0 ++ sfx, nt (mkNT nConstructorName) HOL.I)
         (Success (i ++ sfx) r eo) := by 
  intro h
  cases i0 with
  | cons hd tl => exact Aux.M3PartD.stable_nConstructorName hd tl _ sfx h
  | nil => exact False.elim (Aux.M3PartD.nonnullable_nConstructorName (peg_eval_NIL_NT h).1)

/- HOL4: peg_eval cmlPEG (i0,nt (mkNT n) I) (Failure fl fe) ⇔
  mkNT n ∈ FDOM cmlPEG.rules ∧ peg_eval cmlPEG (i0,cmlPEG.rules⟨mkNT n⟩) (Failure fl fe) -/
theorem peg_eval_NT_NONE :
    peg_eval cmlPEG.cmlPEG (i0,nt (mkNT n) HOL.I) (Failure fl fe) ↔
      mkNT n ∈ FDOM cmlPEG.cmlPEG.rules ∧ peg_eval cmlPEG.cmlPEG (i0,FAPPLY cmlPEG.cmlPEG.rules (mkNT n)) (Failure fl fe) := by 
  rw [peg_eval_NT]
  constructor
  · rintro ⟨r,he,hd,hp⟩
    cases r <;> cases he
    exact ⟨hd,hp⟩
  · rintro ⟨hd,hp⟩; exact ⟨_,rfl,hd,hp⟩

/- HOL4: peg_eval cmlPEG ((tk,l) :: i, nt (mkNT nConstructorName) I) (Failure fl fe) ⇒
   [HOL4 proof text removed]
            ((tk,l) :: (i ++ sfx), nt (mkNT nConstructorName) I)
            (Failure fl fe) -/
theorem nConstructorName_NONE_input_monotone :
    peg_eval cmlPEG.cmlPEG ((tk,l) :: i, nt (mkNT nConstructorName) HOL.I) (Failure fl fe) →
       peg_eval cmlPEG.cmlPEG
                ((tk,l) :: (i ++ sfx), nt (mkNT nConstructorName) HOL.I)
                (Failure fl fe) := by exact fun h => Aux.M3PartD.stable_nConstructorName _ _ _ sfx h

/- HOL4: peg_eval cmlPEG (i0, nt (mkNT nV) I) (Success i r eo) ⇒
   peg_eval cmlPEG (i0 ++ sfx, nt (mkNT nV) I) (Success (i ++ sfx) r eo) -/
theorem nV_input_monotone :
    peg_eval cmlPEG.cmlPEG (i0, nt (mkNT nV) HOL.I) (Success i r eo) →
       peg_eval cmlPEG.cmlPEG (i0 ++ sfx, nt (mkNT nV) HOL.I) (Success (i ++ sfx) r eo) := by 
  intro h
  cases i0 with
  | cons hd tl => exact Aux.M3PartD.stable_nV hd tl _ sfx h
  | nil => exact False.elim (Aux.M3PartD.nonnullable_nV (peg_eval_NIL_NT h).1)

/- HOL4: peg_eval cmlPEG ((tk,l)::i0, nt (mkNT nV) I) (Failure fl fe) ⇒
   peg_eval cmlPEG ((tk,l)::(i0 ++ sfx), nt (mkNT nV) I) (Failure fl fe) -/
theorem nV_NONE_input_monotone :
    peg_eval cmlPEG.cmlPEG ((tk,l)::i0, nt (mkNT nV) HOL.I) (Failure fl fe) →
       peg_eval cmlPEG.cmlPEG ((tk,l)::(i0 ++ sfx), nt (mkNT nV) HOL.I) (Failure fl fe) := by exact fun h => Aux.M3PartD.stable_nV _ _ _ sfx h

/- HOL4: peg_eval cmlPEG (i0, nt (mkNT nOpID) I) (Success i r eo) ⇒
   peg_eval cmlPEG (i0 ++ sfx, nt (mkNT nOpID) I) (Success (i ++ sfx) r eo) -/
theorem nOpID_input_monotone :
    peg_eval cmlPEG.cmlPEG (i0, nt (mkNT nOpID) HOL.I) (Success i r eo) →
       peg_eval cmlPEG.cmlPEG (i0 ++ sfx, nt (mkNT nOpID) HOL.I) (Success (i ++ sfx) r eo) := by 
  intro h
  cases i0 with
  | cons hd tl => exact Aux.M3PartD.stable_nOpID hd tl _ sfx h
  | nil => 
    obtain ⟨r,hr,_,hp⟩ := (peg_eval_NT _ _ _ _ _).1 h
    rw [cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hp
    cases r with
    | Failure => cases hr
    | Success =>
      exfalso
      clear h hr
      repeat first
        | contradiction
        | cases ‹peg_eval _ _ (Success _ _ _)›
        | cases ‹peg_eval _ (_, pegsym.empty _) _›

/- HOL4: peg_eval cmlPEG (i0, nt (mkNT nUQTyOp) I) (Success i r eo) ⇒
   peg_eval cmlPEG (i0 ++ sfx, nt (mkNT nUQTyOp) I) (Success (i++sfx) r eo) -/
theorem nUQTyOp_input_monotone :
    peg_eval cmlPEG.cmlPEG (i0, nt (mkNT nUQTyOp) HOL.I) (Success i r eo) →
       peg_eval cmlPEG.cmlPEG (i0 ++ sfx, nt (mkNT nUQTyOp) HOL.I) (Success (i ++ sfx) r eo) := by 
  intro h
  cases i0 with
  | cons hd tl => exact Aux.M3PartD.stable_nUQTyOp hd tl _ sfx h
  | nil => exact False.elim ((Aux.M3PartD.nonnullable_of_missing EndT (by simp [Aux.M3PartD.starts_nUQTyOp, UNION])) (peg_eval_NIL_NT h).1)

/- HOL4: peg_eval cmlPEG (i0,nt (mkNT nUQTyOp) I) (Success i r eo) ⇒
  ∀sr'. peg_eval cmlPEG (i0 ++ sfx,nt (mkNT nUQTyOp) I) sr' ⇔ sr' = Success (i ++ sfx) r eo -/
theorem nUQTyOp_input_monotone' :
    peg_eval cmlPEG.cmlPEG (i0,nt (mkNT nUQTyOp) HOL.I) (Success i r eo) →
      ∀ sr', peg_eval cmlPEG.cmlPEG (i0 ++ sfx,nt (mkNT nUQTyOp) HOL.I) sr' ↔ sr' = Success (i ++ sfx) r eo := by 
  intro h r'
  have hp := nUQTyOp_input_monotone (sfx := sfx) h
  exact ⟨Aux.M3PartD.peg_unique hp r',fun he => he ▸ hp⟩

/- HOL4: peg_eval cmlPEG (i0, nt (mkNT nTyOp) I) (Success i r eo) ⇒
   peg_eval cmlPEG (i0 ++ sfx, nt (mkNT nTyOp) I) (Success (i++sfx) r eo) -/
theorem nTyOp_input_monotone :
    peg_eval cmlPEG.cmlPEG (i0, nt (mkNT nTyOp) HOL.I) (Success i r eo) →
       peg_eval cmlPEG.cmlPEG (i0 ++ sfx, nt (mkNT nTyOp) HOL.I) (Success (i ++ sfx) r eo) := by 
  intro h
  cases i0 with
  | cons hd tl => exact Aux.M3PartD.stable_nTyOp hd tl _ sfx h
  | nil => exact False.elim ((Aux.M3PartD.nonnullable_of_missing EndT (by simp [Aux.M3PartD.starts_nTyOp, UNION])) (peg_eval_NIL_NT h).1)

/- HOL4: peg_eval cmlPEG (i0,nt (mkNT nTyOp) I) (Success i r eo) ⇒
  ∀sr'. peg_eval cmlPEG (i0 ++ sfx,nt (mkNT nTyOp) I) sr' ⇔ sr' = Success (i ++ sfx) r eo -/
theorem nTyOp_input_monotone' :
    peg_eval cmlPEG.cmlPEG (i0,nt (mkNT nTyOp) HOL.I) (Success i r eo) →
      ∀ sr', peg_eval cmlPEG.cmlPEG (i0 ++ sfx,nt (mkNT nTyOp) HOL.I) sr' ↔ sr' = Success (i ++ sfx) r eo := by 
  intro h r'
  have hp := nTyOp_input_monotone (sfx := sfx) h
  exact ⟨Aux.M3PartD.peg_unique hp r',fun he => he ▸ hp⟩

/- HOL4: ∀pts res i0 i sfx.
    peg_eval_list cmlPEG (i0, nt (mkNT nTyOp) I) (i, pts, res) ∧
    (i = [] ∧ sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers nDType) ⇒
    ∃res'.
      peg_eval_list cmlPEG (i0 ++ sfx, nt (mkNT nTyOp) I) (i ++ sfx, pts, res') -/
theorem nTyOplist_input_monotone :
    ∀ pts res i0 i sfx,
        peg_eval_list cmlPEG.cmlPEG (i0, nt (mkNT nTyOp) HOL.I) (i, pts, res) ∧
        (i = [] ∧ sfx ≠ [] → Prod.fst (HD sfx) ∈ stoppers nDType) →
        ∃ res',
          peg_eval_list cmlPEG.cmlPEG (i0 ++ sfx, nt (mkNT nTyOp) HOL.I) (i ++ sfx, pts, res') := by 
  intro pts
  induction pts with
  | nil =>
    rintro res i0 i sfx ⟨he,stop⟩
    cases he with
    | nil hf =>
      cases i0 with
      | cons hd tl => exact ⟨_,.nil (Aux.M3PartD.stable_nTyOp hd tl _ sfx hf)⟩
      | nil =>
        obtain ⟨fl,fe,h⟩ := Aux.M3PartD.fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (Aux.M3PartD.nonnullable_of_missing EndT (by simp [Aux.M3PartD.starts_nTyOp,UNION])) sfx (by
            rintro t l tl rfl
            have h := stop ⟨rfl,by simp⟩
            exact h.2)
        exact ⟨_,.nil h⟩
  | cons x xs ih =>
    rintro res i0 i sfx ⟨he,hs⟩
    cases he with
    | cons h1 h2 =>
      obtain ⟨err,ht⟩ := ih _ _ _ sfx ⟨h2,hs⟩
      exact ⟨err,.cons (nTyOp_input_monotone h1) ht⟩

/- HOL4: peg_eval cmlPEG ((LparT, loc)::i0, nt (mkNT nTyOp) I) (Success i r eo) ⇔ F -/
theorem peg_eval_TyOp_LparT (loc : locs) :
    peg_eval cmlPEG.cmlPEG ((LparT, loc)::i0, nt (mkNT nTyOp) HOL.I) (Success i r eo) ↔ False := by exact iff_false_intro (pegSound.peg_eval_nTyOp_wrongtok (LparT,loc) _ _ _ _ _ rfl)

end pegComplete

namespace Aux.M3PartD
open HOL tokens gram peg cmlPEG grammar location pegComplete

abbrev TypeSym := pegsym token MMLnonT (List mlptree) HOL.string
abbrev Input := List (token × locs)
abbrev Runs (x : TypeSym) (i : Input) (r : pegresult Input (List mlptree) HOL.string) :=
  peg_eval cmlPEG.cmlPEG (i,x) r

def headOK (p : token → Prop) (i : Input) := ∀ t l tl, i = (t,l)::tl → p t

def stopAt (n : MMLnonT) (i sf : Input) :=
  headOK (stoppers n) i ∧ headOK (stoppers n) (i ++ sf)

theorem stop_imp {a b i sf} (h : stopAt a i sf) (incl : ∀ t, stoppers a t → stoppers b t) :
    stopAt b i sf :=
  ⟨fun t l tl e => incl t (h.1 t l tl e),fun t l tl e => incl t (h.2 t l tl e)⟩

theorem stop_cons {n t l i sf} (h : stoppers n t) : stopAt n ((t,l)::i) sf := by
  constructor <;> rintro _ _ _ e <;> cases e <;> exact h

theorem nt_rule_run {n} {expr : TypeSym} (hd : FDOM cmlPEG.cmlPEG.rules (mkNT n))
    (he : @FAPPLY _ _ ⟨cmlPEG.cmlPEG.start⟩ cmlPEG.cmlPEG.rules (mkNT n) = expr) :
    Runs (pnt n) i r ↔ Runs expr i r := by
  rw [Runs,pnt,peg_eval_NT]
  constructor
  · rintro ⟨res,eq,_,hp⟩
    cases res <;> cases eq <;> exact he ▸ hp
  · intro hp
    exact ⟨r,by cases r <;> rfl,hd,he ▸ hp⟩

theorem seq_cons_ok {a : TypeSym} {as f i j v o} :
    Runs (seql (a::as) f) i (Success j v o) ↔ ∃ mid x y ex,
      Runs a i (Success mid x ex) ∧ Runs (seql as I) mid (Success j y o) ∧ v = f (x++y) := by
  rw [Runs,pegSound.peg_eval_seql_CONS]
  constructor
  · rintro (⟨_,_,_,bad⟩ | ⟨_,_,_,_,_,_,_,bad⟩ | ⟨x,mid,j',y,ex,ey,ha,hb,eq⟩)
    · contradiction
    · contradiction
    · cases eq; exact ⟨_,_,_,_,ha,hb,rfl⟩
  · rintro ⟨mid,x,y,ex,ha,hb,rfl⟩
    exact Or.inr (Or.inr ⟨_,_,_,_,_,_,ha,hb,rfl⟩)

theorem seq_nil_ok {f i j v o} : Runs (seql [] f) i (Success j v o) ↔ j=i ∧ v=f [] ∧ o=none := by
  rw [Runs,pegSound.peg_eval_seql_NIL]; simp

theorem tok_ok {tk i j v o} : Runs (tokeq tk) i (Success j v o) ↔
    ∃ l, i=(tk,l)::j ∧ v=mktokLf (tk,l) ∧ o=none := by
  constructor
  · intro hr
    cases hr with
    | @tok_success hd tl p f eq =>
      obtain ⟨k,l⟩ := hd
      change tk = k at eq
      subst k
      exact ⟨l,rfl,rfl,rfl⟩
  · rintro ⟨l,rfl,rfl,rfl⟩; exact .tok_success rfl

theorem seq2_ok {a b : TypeSym} {f i j v o} :
    Runs (seql [a,b] f) i (Success j v o) ↔ ∃ m x y ox oy,
      Runs a i (Success m x ox) ∧ Runs b m (Success j y oy) ∧ v = f (x++y) ∧ o=none := by
  simp only [seq_cons_ok,seq_nil_ok,I,List.append_nil]
  grind

theorem seq3_ok {a b c : TypeSym} {f i j v o} :
    Runs (seql [a,b,c] f) i (Success j v o) ↔ ∃ m k x y z ox oy oz,
      Runs a i (Success m x ox) ∧ Runs b m (Success k y oy) ∧ Runs c k (Success j z oz) ∧
      v = f (x++y++z) ∧ o=none := by
  simp only [seq_cons_ok,seq_nil_ok,I,List.append_nil,List.append_assoc]
  grind

theorem seq4_ok {a b c d : TypeSym} {f i j v o} :
    Runs (seql [a,b,c,d] f) i (Success j v o) ↔ ∃ m k q x y z w ox oy oz ow,
      Runs a i (Success m x ox) ∧ Runs b m (Success k y oy) ∧ Runs c k (Success q z oz) ∧
      Runs d q (Success j w ow) ∧ v = f (x++y++z++w) ∧ o=none := by
  simp only [seq_cons_ok,seq_nil_ok,I,List.append_nil,List.append_assoc]
  grind

abbrev Replay (n : MMLnonT) (i sf : Input) := ∀ {j v o}, stopAt n j sf →
  Runs (pnt n) i (Success j v o) → Runs (pnt n) (i++sf) (Success (j++sf) v o)

theorem replay_separator {n base rhs sep f i sf}
    (rule : ∀ i r, Runs (pnt n) i r ↔ Runs (seql [pnt base,«try» (seql [tokeq sep,pnt rhs] I)] f) i r)
    (first : Replay base i sf) (next : ∀ k : Input, k.length < i.length → Replay rhs k sf)
    (sepOk : stoppers base sep) (basestop : ∀ t, stoppers n t → stoppers base t)
    (rhsstop : ∀ t, stoppers n t → stoppers rhs t) (nosep : ¬ stoppers n sep) : Replay n i sf := by
  intro j v o stops run
  obtain ⟨mid,x,y,ox,oy,ha,hb,rfl,rfl⟩ := seq2_ok.mp ((rule _ _).1 run)
  apply (rule _ _).2
  apply seq2_ok.mpr
  rcases (pegSound.peg_eval_try _ _ _ _).1 hb with ⟨fl,fe,fail,eq⟩ | ⟨k,r,e,parsed,eq⟩
  · cases eq
    have block := stops.2
    have failed : ∃ fl fe, Runs (seql [tokeq sep,pnt rhs] I) (j++sf) (Failure fl fe) := by
      cases he : j ++ sf with
      | nil => exact ⟨_,_,.seq_fail1 (.seq_fail1 .tok_failureEOF)⟩
      | cons hd tl =>
        obtain ⟨t,l⟩ := hd
        exact ⟨_,_,.seq_fail1 (.seq_fail1 (.tok_failureF (fun eq => nosep (eq ▸ block t l tl he))))⟩
    obtain ⟨fl',fe',fail'⟩ := failed
    exact ⟨_,x,[],_,_,first (stop_imp stops basestop) ha,.choice_success2 fail' (.choice_success1 .empty),rfl,rfl⟩
  · cases eq
    obtain ⟨m,a,b,oa,ob,tk,tail,rfl,rfl⟩ := seq2_ok.mp parsed
    obtain ⟨loc,rfl,rfl,rfl⟩ := tok_ok.mp tk
    have sz := pegSound.length_no_greater _ _ _ _ _ _ ha
    have bound : m.length < i.length := by simpa [LENGTH] using sz
    have ext := next m bound (stop_imp stops rhsstop) tail
    exact ⟨_,x,_,_,_,first (stop_cons sepOk) ha,.choice_success1
      (seq2_ok.mpr ⟨_,_,_,_,_,tok_ok.mpr ⟨loc,rfl,rfl,rfl⟩,ext,rfl,rfl⟩),rfl,rfl⟩
theorem rule_nTypeList2 {i r} : Runs (pnt nTypeList2) i r ↔ Runs
    (seql [pnt nType, tokeq CommaT, pnt nTypeList1] (bindNT nTypeList2)) i r :=
  nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.1

theorem rule_nTypeList1 {i r} : Runs (pnt nTypeList1) i r ↔ Runs
    (seql [pnt nType, «try» (seql [tokeq CommaT, pnt nTypeList1] I)]
        (bindNT nTypeList1)) i r :=
  nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.1

theorem rule_nType {i r} : Runs (pnt nType) i r ↔ Runs
    (seql [pnt nPType, «try» (seql [tokeq ArrowT, pnt nType] I)] (bindNT nType)) i r :=
  nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.1

theorem rule_nPType {i r} : Runs (pnt nPType) i r ↔ Runs
    (seql [pnt nDType, «try» (seql [tokeq StarT, pnt nPType] I)] (bindNT nPType)) i r :=
  nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem rule_nDType {i r} : Runs (pnt nDType) i r ↔ Runs
    (seql [pnt nTbase, peg.rpt (pnt nTyOp) FLAT]
        (fun subs =>
          (match subs with
          | [] => []
          | h :: t =>
            [FOLDL (fun a b => mkNd (mkNT nDType) [a, b]) (mkNd (mkNT nDType) [h]) t]))) i r :=
  nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem rule_nTbase {i r} : Runs (pnt nTbase) i r ↔ Runs
    (choicel
        [seql [tokeq LparT, pnt nType, tokeq RparT] (bindNT nTbase),
          seql [tokeq LparT, pnt nTypeList2, tokeq RparT, pnt nTyOp]
            (bindNT nTbase),
          peg.tok tokenUtils.isTyvarT (bindNT nTbase ∘ mktokLf),
          pegf (pnt nTyOp) (bindNT nTbase)]) i r :=
  nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem choice_ok {a : TypeSym} {as i j v o} : Runs (choicel (a::as)) i (Success j v o) ↔
    Runs a i (Success j v o) ∨ ∃ l e eo, Runs a i (Failure l e) ∧
    Runs (choicel as) i (Success j v eo) ∧ o = optmax MAXerr (some (l,e)) eo := by
  constructor
  · intro h
    cases h with
    | choice_success1 h => exact Or.inl h
    | choice_success2 h k => exact Or.inr ⟨_,_,_,h,k,rfl⟩
  · rintro (h | ⟨_,_,_,h,k,rfl⟩)
    · exact .choice_success1 h
    · exact .choice_success2 h k

theorem first_tok_fail {a t l tl xs f} (h : a ≠ t) : Runs
    (seql (tokeq a :: xs) f) ((t,l)::tl) (Failure l cmlPEG.cmlPEG.tokFALSE) :=
  .seq_fail1 (.seq_fail1 (.tok_failureF h))

theorem replay_tbase {i sf : Input}
    (recT : ∀ k : Input, k.length < i.length → Replay nType k sf)
    (recL : ∀ k : Input, k.length < i.length → Replay nTypeList2 k sf) : Replay nTbase i sf := by
  intro j v o _ run
  cases i with
  | nil =>
    exact False.elim ((nonnullable_of_missing EndT (by simp [starts_nTbase,starts_nTyOp,UNION,LIST_TO_SET]))
      (peg_eval_NIL_NT run).1)
  | cons hd tail =>
    obtain ⟨tk,loc⟩ := hd
    apply rule_nTbase.mpr
    rcases choice_ok.mp (rule_nTbase.mp run) with one | ⟨l,e,eo,f1,rest,rfl⟩
    · obtain ⟨m,k,x,y,z,ox,oy,oz,lp,ty,rp,rfl,rfl⟩ := seq3_ok.mp one
      obtain ⟨ll,eq,rfl,rfl⟩ := tok_ok.mp lp
      cases eq
      obtain ⟨rl,rfl,rfl,rfl⟩ := tok_ok.mp rp
      exact .choice_success1 (seq3_ok.mpr ⟨_,_,_,_,_,_,_,_,tok_ok.mpr ⟨_,rfl,rfl,rfl⟩,
        recT _ (by simp) (stop_cons (by simp [stoppers,DIFF,UNIV,UNION,LIST_TO_SET,starts_nTyOp])) ty,
        tok_ok.mpr ⟨rl,rfl,rfl,rfl⟩,rfl,rfl⟩)
    · rcases choice_ok.mp rest with two | ⟨l2,e2,eo2,f2,last,rfl⟩
      · obtain ⟨m,k,q,x,y,z,w,ox,oy,oz,ow,lp,ls,rp,op,rfl,rfl⟩ := seq4_ok.mp two
        obtain ⟨ll,eq,rfl,rfl⟩ := tok_ok.mp lp
        cases eq
        obtain ⟨rl,rfl,rfl,rfl⟩ := tok_ok.mp rp
        obtain ⟨k2,k3,_,_,_,_,_,_,t,c,_,_,_⟩ := seq3_ok.mp (rule_nTypeList2.mp ls)
        obtain ⟨cl,rfl,_,_⟩ := tok_ok.mp c
        have failAt {a b ll cl v o} (h : Runs (pnt nType) a (Success ((CommaT,cl)::b) v o)) :
            Runs (seql [tokeq LparT,pnt nType,tokeq RparT] (bindNT nTbase)) ((LparT,ll)::a)
              (Failure cl cmlPEG.cmlPEG.tokFALSE) :=
          .seq_fail1 (.seq_fail2 (.tok_success rfl) (.seq_fail2 h (.seq_fail1 (.tok_failureF (by intro eq; cases eq)))))
        cases peg_unique (failAt t) _ f1
        exact .choice_success2 (failAt (recT _ (by simp)
          (stop_cons (by simp [stoppers,DIFF,UNIV,UNION,LIST_TO_SET,starts_nTyOp])) t)) (.choice_success1
          (seq4_ok.mpr ⟨_,_,_,_,_,_,_,_,_,_,_,tok_ok.mpr ⟨_,rfl,rfl,rfl⟩,
            recL _ (by simp) (stop_cons (by simp [stoppers,DIFF,UNIV,UNION,LIST_TO_SET,starts_nTyOp])) ls,
            tok_ok.mpr ⟨rl,rfl,rfl,rfl⟩,nTyOp_input_monotone op,rfl,rfl⟩))
      · have ne : LparT ≠ tk := by
          rintro rfl
          rcases choice_ok.mp last with ht | ⟨_,_,_,_,hh,_⟩
          · cases ht with | tok_success h => contradiction
          · rcases choice_ok.mp hh with hh | ⟨_,_,_,_,he,_⟩
            · cases hh with
              | seq_success h _ => exact (peg_eval_TyOp_LparT loc).mp h
            · cases (pegSound.peg_eval_choicel_NIL _ _ _).mp he
        cases peg_unique (first_tok_fail ne) _ f1
        cases peg_unique (first_tok_fail ne) _ f2
        exact .choice_success2 (first_tok_fail ne) (.choice_success2 (first_tok_fail ne)
          (stable_choice stable_tok (stable_choice (stable_map stable_nTyOp) stable_end) _ _ _ sf last))

theorem replay_dtype {i sf : Input} (base : Replay nTbase i sf) : Replay nDType i sf := by
  intro j v o stops run
  obtain ⟨mid,x,y,ox,oy,ha,hb,rfl,rfl⟩ := seq2_ok.mp (rule_nDType.mp run)
  cases hb with
  | rpt ops =>
    obtain ⟨err,ext⟩ := nTyOplist_input_monotone _ _ _ _ sf ⟨ops,by
      rintro ⟨rfl,hs⟩
      cases sf with
      | nil => contradiction
      | cons hd tl => exact stops.2 hd.1 hd.2 tl rfl⟩
    exact rule_nDType.mpr (seq2_ok.mpr ⟨_,_,_,_,_,base
      ⟨fun _ _ _ _ => True.intro,fun _ _ _ _ => True.intro⟩ ha,.rpt ext,rfl,rfl⟩)

theorem replay_typelist2 {i sf : Input} (first : Replay nType i sf)
    (next : ∀ k : Input, k.length < i.length → Replay nTypeList1 k sf) : Replay nTypeList2 i sf := by
  intro j v o stops run
  obtain ⟨m,k,x,y,z,ox,oy,oz,ty,c,ls,rfl,rfl⟩ := seq3_ok.mp (rule_nTypeList2.mp run)
  obtain ⟨l,rfl,rfl,rfl⟩ := tok_ok.mp c
  have bound : k.length < i.length := by
    simpa [LENGTH] using pegSound.length_no_greater _ _ _ _ _ _ ty
  exact rule_nTypeList2.mpr (seq3_ok.mpr ⟨_,_,_,_,_,_,_,_,
    first (stop_cons (by simp [stoppers,DIFF,UNIV,UNION,LIST_TO_SET,starts_nTyOp])) ty,
    tok_ok.mpr ⟨l,rfl,rfl,rfl⟩,next _ bound stops ls,rfl,rfl⟩)

theorem replay_types (sf : Input) (size : Nat) : ∀ i : Input, i.length = size →
    Replay nTypeList2 i sf ∧ Replay nTypeList1 i sf ∧ Replay nType i sf ∧
    Replay nPType i sf ∧ Replay nDType i sf ∧ Replay nTbase i sf := by
  induction size using Nat.strongRecOn with
  | ind size smaller =>
    rintro i rfl
    have prev := fun (k : Input) (h : k.length < i.length) => smaller k.length h k rfl
    have base : Replay nTbase i sf := replay_tbase (fun k h => (prev k h).2.2.1) (fun k h => (prev k h).1)
    have dtype : Replay nDType i sf := replay_dtype base
    have prod : Replay nPType i sf := by
      apply replay_separator (fun _ _ => rule_nPType) dtype (fun k h => (prev k h).2.2.2.1)
      all_goals simp [stoppers,DIFF,UNIV,UNION,LIST_TO_SET,starts_nTyOp] <;> grind
    have ty : Replay nType i sf := by
      apply replay_separator (fun _ _ => rule_nType) prod (fun k h => (prev k h).2.2.1)
      all_goals simp [stoppers,DIFF,UNIV,UNION,LIST_TO_SET,starts_nTyOp] <;> grind
    have list1 : Replay nTypeList1 i sf := by
      apply replay_separator (fun _ _ => rule_nTypeList1) ty (fun k h => (prev k h).2.1)
      all_goals simp [stoppers,DIFF,UNIV,UNION,LIST_TO_SET,starts_nTyOp] <;> grind
    exact ⟨replay_typelist2 ty (fun k h => (prev k h).2.1),list1,ty,prod,dtype,base⟩

theorem stop_of_heads {n i sf} (here : i ≠ [] → Prod.fst (HD i) ∈ stoppers n)
    (there : i = [] ∧ sf ≠ [] → Prod.fst (HD sf) ∈ stoppers n) : stopAt n i sf := by
  constructor
  · rintro t l tl rfl; exact here (by simp)
  · cases i with
    | nil => rintro t l tl h; cases h; exact there ⟨rfl,by simp⟩
    | cons hd tl =>
      rintro t l tl' h
      cases h
      exact here (by simp)

end Aux.M3PartD

namespace pegComplete
open HOL tokens mlstring gram gramProps peg cmlPEG grammar location NTproperties

/- HOL4: ∀N i0 i r sfx eo.
     N ∈ {nTypeList2; nTypeList1; nType; nPType; nDType; nTbase} ∧
     (i ≠ [] ⇒ FST (HD i) ∈ stoppers N) ∧
     (i = [] ∧ sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers N) ∧
     peg_eval cmlPEG (i0, nt (mkNT N) I) (Success i r eo) ⇒
     peg_eval cmlPEG (i0 ++ sfx, nt (mkNT N) I) (Success (i ++ sfx) r eo) -/
theorem Type_input_monotone :
    ∀ N i0 i r sfx eo,
         N ∈ (LIST_TO_SET [nTypeList2, nTypeList1, nType, nPType, nDType, nTbase]) ∧
         (i ≠ [] → Prod.fst (HD i) ∈ stoppers N) ∧
         (i = [] ∧ sfx ≠ [] → Prod.fst (HD sfx) ∈ stoppers N) ∧
         peg_eval cmlPEG.cmlPEG (i0, nt (mkNT N) HOL.I) (Success i r eo) →
         peg_eval cmlPEG.cmlPEG (i0 ++ sfx, nt (mkNT N) HOL.I) (Success (i ++ sfx) r eo) := by
  rintro n i0 i r sf eo ⟨mem,h1,h2,run⟩
  have stop := Aux.M3PartD.stop_of_heads h1 h2
  have all := Aux.M3PartD.replay_types sf i0.length i0 rfl
  change n ∈ [nTypeList2, nTypeList1, nType, nPType, nDType, nTbase] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact all.1 stop run
    | exact all.2.1 stop run
    | exact all.2.2.1 stop run
    | exact all.2.2.2.1 stop run
    | exact all.2.2.2.2.1 stop run
    | exact all.2.2.2.2.2 stop run

/- HOL4: peg_eval cmlPEG (i, nt (mkNT nV) I) (Success j r eo) ∧
  [HOL4 proof text removed]
  ∃r1 eo1.
    peg_eval cmlPEG (i, nt (mkNT nPcons) I) (Success j r1 eo1) -/
theorem Pattern_nV_nCons :
    peg_eval cmlPEG.cmlPEG (i, nt (mkNT nV) HOL.I) (Success j r eo) ∧
      (j ≠ [] → Prod.fst (HD j) ∈ stoppers nPcons) →
      ∃ r1 eo1,
        peg_eval cmlPEG.cmlPEG (i, nt (mkNT nPcons) HOL.I) (Success j r1 eo1) := by 
  rintro ⟨hv,stop⟩
  have starts {n t l tl rest vs err} (nn : ¬ nullableNT cmlG (mkNT n))
      (h : peg_eval cmlPEG.cmlPEG ((t,l)::tl,nt (mkNT n) HOL.I) (Success rest vs err)) :
      t ∈ firstSet cmlG [NN n] := by
    obtain ⟨pt,_,hh,valid,fr⟩ := pegSound.peg_sound _ _ _ _ _ h
    have pos := pegSound.rfringe_length_not_nullable _ _ nn pt hh valid
    cases he : real_fringe pt with
    | nil => simp [he,LENGTH] at pos
    | cons hd tl =>
      rw [he] at fr
      rw [← (List.cons.inj fr).1] at he
      have mem := rfirstSet_nonempty_fringe _ _ t l _ ⟨he,valid⟩
      rw [hh] at mem
      exact mem
  have failC : ∃ fl fe, peg_eval cmlPEG.cmlPEG (i,pnt nConstructorName) (Failure fl fe) := by
    obtain ⟨res,he⟩ := Aux.M3PartD.eval_total _ PEG_wellformed _ NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i
    cases res with
    | Failure => exact ⟨_,_,he⟩
    | Success =>
      exfalso
      cases i with
      | nil => exact Aux.M3PartD.nonnullable_nV (peg_eval_NIL_NT hv).1
      | cons hd tl =>
        obtain ⟨tk,loc⟩ := hd
        exact cmlNTProps.firstSets_nV_nConstructorName tk ⟨starts Aux.M3PartD.nonnullable_nConstructorName he, starts Aux.M3PartD.nonnullable_nV hv⟩
  obtain ⟨fl,fe,hc⟩ := failC
  have wrap {n i j v o expr} (dom : mkNT n ∈ FDOM cmlPEG.cmlPEG.rules)
      (rule : @FAPPLY _ _ ⟨cmlPEG.cmlPEG.start⟩ cmlPEG.cmlPEG.rules (mkNT n) = expr)
      (h : peg_eval cmlPEG.cmlPEG (i,expr) (Success j v o)) :
      peg_eval cmlPEG.cmlPEG (i,pnt n) (Success j v o) :=
    (peg_eval_NT _ _ _ _ _).2 ⟨_,rfl,dom,rule ▸ h⟩
  obtain ⟨v,o,hb⟩ : ∃ v o, peg_eval cmlPEG.cmlPEG (i,pnt nPbase) (Success j v o) := by
    exact ⟨_,_,wrap FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (.seq_success (.choice_success1 hv) .empty)⟩
  obtain ⟨v,o,ha⟩ : ∃ v o, peg_eval cmlPEG.cmlPEG (i,pnt nPapp) (Success j v o) := by
    exact ⟨_,_,wrap FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (.choice_success2 (.seq_fail1 (.seq_fail1 hc)) (.choice_success1 (.seq_success hb .empty)))⟩
  have ht : ∃ l e, peg_eval cmlPEG.cmlPEG (j,tokeq (SymbolT (mlit "::"))) (Failure l e) := by
    cases j with
    | nil => exact ⟨_,_,.tok_failureEOF⟩
    | cons hd tl =>
      obtain ⟨t,l⟩ := hd
      refine ⟨_,_,.tok_failureF ?_⟩
      intro he
      have bad := stop (by simp)
      change SymbolT (mlit "::") = t at he
      subst t
      exact bad.2 (Or.inl (by simp [LIST_TO_SET,HD]))
  obtain ⟨l,e,ht⟩ := ht
  exact ⟨_,_,wrap FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (.seq_success (.seq_success ha (.seq_success
    (.choice_success2 (.seq_fail1 (.seq_fail1 ht)) (.choice_success1 .empty)) .empty)) .empty)⟩

end pegComplete

namespace Aux.M3PartD
open HOL tokens gram peg cmlPEG grammar location pegComplete NTproperties mlstring

theorem rule_nPtuple {i r} : Runs (pnt nPtuple) i r ↔ Runs
    (choicel
        [seql [tokeq LparT, tokeq RparT] (bindNT nPtuple),
          seql [tokeq LparT, pnt nPatternList, tokeq RparT] (bindNT nPtuple)]) i r :=
  nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem rule_nPbase {i r} : Runs (pnt nPbase) i r ↔ Runs
    (pegf
        (choicel
          [pnt nV, pnt nConstructorName, peg.tok tokenUtils.isInt mktokLf,
            peg.tok tokenUtils.isString mktokLf, peg.tok tokenUtils.isCharT mktokLf, pnt nPtuple,
            tokeq UnderbarT,
            seql [tokeq LbrackT, cmlPEG.«try» (pnt nPatternList), tokeq RbrackT] I,
            seql [tokeq OpT, pnt nOpID] I])
        (bindNT nPbase)) i r :=
  nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem rule_nPapp {i r} : Runs (pnt nPapp) i r ↔ Runs
    (choicel
        [seql [pnt nConstructorName, peg.rpt (pnt nPbase) FLAT]
            (fun pts =>
              (if LENGTH pts = 1 then bindNT nPapp (bindNT nPbase pts)
              else
                (match pts with
                | [] => []
                | [c] => []
                | c :: v6 :: v7 => ptPapply pts))),
          pegf (pnt nPbase) (bindNT nPapp)]) i r :=
  nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem rule_nPcons {i r} : Runs (pnt nPcons) i r ↔ Runs
    (seql [pnt nPapp, cmlPEG.«try» (seql [tokeq (SymbolT (mlstring.mlit "::")), pnt nPcons] I)]
        (bindNT nPcons)) i r :=
  nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem rule_nPas {i r} : Runs (pnt nPas) i r ↔ Runs
    (seql [cmlPEG.«try» (seql [pnt nV, tokeq AsT] I), pnt nPcons] (bindNT nPas)) i r :=
  nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem rule_nPattern {i r} : Runs (pnt nPattern) i r ↔ Runs
    (seql [pnt nPas, cmlPEG.«try» (seql [tokeq ColonT, pnt nType] I)] (bindNT nPattern)) i r :=
  nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem rule_nPatternList {i r} : Runs (pnt nPatternList) i r ↔ Runs
    (seql [pnt nPattern, cmlPEG.«try» (seql [tokeq CommaT, pnt nPatternList] I)]
        (bindNT nPatternList)) i r :=
  nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

abbrev SymReplay (a : TypeSym) (i sf : Input) := ∀ {j v o},
  Runs a i (Success j v o) → Runs a (i ++ sf) (Success (j ++ sf) v o)

theorem choice_stable_head {a as hd tl sf} (h : stable cmlPEG.cmlPEG a)
    (tail : SymReplay (choicel as) (hd::tl) sf) : SymReplay (choicel (a::as)) (hd::tl) sf := by
  intro j v o run
  rcases choice_ok.mp run with one | ⟨l,e,oe,fail,t,rfl⟩
  · exact .choice_success1 (h _ _ _ sf one)
  · exact .choice_success2 (h _ _ _ sf fail) (tail t)

theorem stop_any_base {i sf} : stopAt nPbase i sf :=
  ⟨fun _ _ _ _ => True.intro,fun _ _ _ _ => True.intro⟩

theorem replay_tuple {i sf : Input}
    (sm : ∀ k : Input, k.length < i.length → Replay nPatternList k sf) : SymReplay (pnt nPtuple) i sf := by
  intro j v o run
  apply rule_nPtuple.mpr
  rcases choice_ok.mp (rule_nPtuple.mp run) with a | ⟨l,e,oe,fail,t,rfl⟩
  · obtain ⟨m,x,y,ox,oy,lp,rp,rfl,rfl⟩ := seq2_ok.mp a
    obtain ⟨l,rfl,rfl,rfl⟩ := tok_ok.mp lp
    obtain ⟨r,rfl,rfl,rfl⟩ := tok_ok.mp rp
    exact .choice_success1 (seq2_ok.mpr ⟨_,_,_,_,_,.tok_success rfl,.tok_success rfl,rfl,rfl⟩)
  · rcases choice_ok.mp t with a | ⟨_,_,_,_,bad,_⟩
    · obtain ⟨m,k,x,y,z,ox,oy,oz,lp,ls,rp,rfl,rfl⟩ := seq3_ok.mp a
      obtain ⟨l0,rfl,rfl,rfl⟩ := tok_ok.mp lp
      obtain ⟨r,rfl,rfl,rfl⟩ := tok_ok.mp rp
      have le := pegSound.length_no_greater _ _ _ _ _ _ ls
      cases m with
      | nil => simp [LENGTH] at le
      | cons hd tl =>
        have ne : RparT ≠ hd.1 := by
          intro eq
          exact pegSound.peg_TF _ _ _ _ _ ⟨_,_,_,seq2_ok.mpr ⟨_,_,_,_,_,.tok_success rfl,.tok_success eq,rfl,rfl⟩⟩ fail
        have failed {tail : Input} : Runs (seql [tokeq LparT,tokeq RparT] (bindNT nPtuple))
            ((LparT,l0)::hd::tail) (Failure hd.2 cmlPEG.cmlPEG.tokFALSE) :=
          .seq_fail1 (.seq_fail2 (.tok_success rfl) (.seq_fail1 (.tok_failureF ne)))
        cases peg_unique failed _ fail
        exact .choice_success2 failed (.choice_success1 (seq3_ok.mpr
          ⟨_,_,_,_,_,_,_,_,.tok_success rfl,sm _ (by simp) (stop_cons (by
            simp [stoppers,DIFF,UNIV,UNION,LIST_TO_SET,starts_nV,starts_nConstructorName])) ls,
           .tok_success rfl,rfl,rfl⟩))
    · cases (pegSound.peg_eval_choicel_NIL _ _ _).mp bad

theorem tuple_fail_other {tk l tl sf fl fe} (ne : LparT ≠ tk)
    (h : Runs (pnt nPtuple) ((tk,l)::tl) (Failure fl fe)) :
    Runs (pnt nPtuple) ((tk,l)::(tl++sf)) (Failure fl fe) := by
  have failed {tail : Input} : Runs (pnt nPtuple) ((tk,l)::tail) (Failure _ _) :=
    rule_nPtuple.mpr (.choice_fail (first_tok_fail ne)
      (.choice_fail (first_tok_fail ne) (.not_failure .empty True.intro)))
  cases peg_unique (failed (tail := tl)) _ h
  exact failed

theorem pattern_list_fails_close {l tl} :
    ∃ fl fe, Runs (pnt nPatternList) ((RbrackT,l)::tl) (Failure fl fe) := by
  apply fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · apply nonnullable_of_missing EndT
    simp [starts_nPatternList,starts_nPattern,starts_nPas,starts_nPcons,starts_nPapp,starts_nPbase,starts_nV,starts_nConstructorName,UNION,LIST_TO_SET]
  · rintro t l' tl' h
    cases h
    simp [starts_nPatternList,starts_nPattern,starts_nPas,starts_nPcons,starts_nPapp,starts_nPbase,starts_nV,starts_nConstructorName,UNION,LIST_TO_SET]

theorem replay_bracket {i sf : Input}
    (sm : ∀ k : Input, k.length < i.length → Replay nPatternList k sf) :
    SymReplay (seql [tokeq LbrackT,«try» (pnt nPatternList),tokeq RbrackT] I) i sf := by
  intro j v o run
  obtain ⟨m,k,x,y,z,ox,oy,oz,lp,ls,rp,rfl,rfl⟩ := seq3_ok.mp run
  obtain ⟨l,rfl,rfl,rfl⟩ := tok_ok.mp lp
  obtain ⟨r,rfl,rfl,rfl⟩ := tok_ok.mp rp
  apply seq3_ok.mpr
  rcases (pegSound.peg_eval_try _ _ _ _).1 ls with ⟨fl,fe,_,eq⟩ | ⟨_,_,_,ok,eq⟩
  · cases eq
    obtain ⟨_,_,hf⟩ := pattern_list_fails_close (l := r) (tl := j++sf)
    exact ⟨_,_,_,_,_,_,_,_,.tok_success rfl,.choice_success2 hf (.choice_success1 .empty),.tok_success rfl,rfl,rfl⟩
  · cases eq
    exact ⟨_,_,_,_,_,_,_,_,.tok_success rfl,.choice_success1 (sm _ (by simp)
      (stop_cons (by simp [stoppers,DIFF,UNIV,UNION,LIST_TO_SET,starts_nV,starts_nConstructorName])) ok),.tok_success rfl,rfl,rfl⟩

theorem seql_starts {t k l tl as f j v o}
    (h : Runs (seql (tokeq t :: as) f) ((k,l)::tl) (Success j v o)) : t = k := by
  obtain ⟨_,_,_,_,ht,_,_⟩ := seq_cons_ok.mp h
  obtain ⟨_,eq,_,_⟩ := tok_ok.mp ht
  cases eq
  rfl

theorem replay_pbase {i sf : Input} (tuple : SymReplay (pnt nPtuple) i sf)
    (sm : ∀ k : Input, k.length < i.length → Replay nPatternList k sf) : Replay nPbase i sf := by
  intro j v o _ hr
  cases i with
  | nil => exact False.elim (nonnullable_nPbase (peg_eval_NIL_NT hr).1)
  | cons hd tl =>
    obtain ⟨tk,l⟩ := hd
    apply rule_nPbase.mpr
    cases rule_nPbase.mp hr with
    | seq_success ch emp =>
      cases emp
      refine peg_eval.seq_success (choice_stable_head stable_nV
        (choice_stable_head stable_nConstructorName (choice_stable_head stable_tok
        (choice_stable_head stable_tok (choice_stable_head stable_tok ?_)))) ch) .empty
      · intro jj vv oo run
        rcases choice_ok.mp run with pt | ⟨fl,fe,oe,ft,next,rfl⟩
        · exact .choice_success1 (tuple pt)
        · rcases choice_ok.mp next with under | ⟨_,_,_,fu,rest,rfl⟩
          · obtain ⟨_,eq,_,_⟩ := tok_ok.mp under
            cases eq
            exact .choice_success2 (tuple_fail_other (by intro eq; cases eq) ft)
              (.choice_success1 (stable_tok _ _ _ sf under))
          · rcases choice_ok.mp rest with br | ⟨_,_,_,fb,last,rfl⟩
            · cases seql_starts br
              exact .choice_success2 (tuple_fail_other (by intro eq; cases eq) ft)
                (.choice_success2 (stable_tok _ _ _ sf fu) (.choice_success1 (replay_bracket sm br)))
            · rcases choice_ok.mp last with op | ⟨_,_,_,_,bad,_⟩
              · obtain ⟨m,x,y,ox,oy,ht,ho,rfl,rfl⟩ := seq2_ok.mp op
                obtain ⟨_,eq,rfl,rfl⟩ := tok_ok.mp ht
                cases eq
                cases peg_unique (first_tok_fail (show LbrackT ≠ OpT from fun h => nomatch h)) _ fb
                exact .choice_success2 (tuple_fail_other (by intro eq; cases eq) ft)
                  (.choice_success2 (stable_tok _ _ _ sf fu) (.choice_success2 (first_tok_fail (by intro eq; cases eq))
                    (.choice_success1 (seq2_ok.mpr ⟨_,_,_,_,_,.tok_success rfl,nOpID_input_monotone ho,rfl,rfl⟩))))
              · cases (pegSound.peg_eval_choicel_NIL _ _ _).mp bad

abbrev ListReplay (i sf : Input) := ∀ {j vs er}, headOK (fun tk => ¬ firstSet cmlG [NN nPbase] tk) (j++sf) →
  peg_eval_list cmlPEG.cmlPEG (i,pnt nPbase) (j,vs,er) →
  ∃ er', peg_eval_list cmlPEG.cmlPEG (i++sf,pnt nPbase) (j++sf,vs,er')

theorem list_replay_step {i sf : Input} (base : Replay nPbase i sf)
    (sm : ∀ k : Input, k.length < i.length → ListReplay k sf) : ListReplay i sf := by
  intro j vs er out hr
  cases hr with
  | nil =>
    obtain ⟨_,_,hf⟩ := fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 nonnullable_nPbase _ out
    exact ⟨_,.nil hf⟩
  | cons h1 h2 =>
    obtain ⟨_,_,_,rfl,le⟩ := not_nullable_input_CONS nonnullable_nPbase h1
    obtain ⟨e,he⟩ := sm _ (by simpa [LENGTH] using Nat.lt_succ_of_le le) out h2
    exact ⟨e,.cons (base stop_any_base h1) he⟩

theorem replay_papp {i sf : Input} (base : Replay nPbase i sf)
    (sm : ∀ k : Input, k.length < i.length → ListReplay k sf) : Replay nPapp i sf := by
  intro j v o stops run
  apply rule_nPapp.mpr
  rcases choice_ok.mp (rule_nPapp.mp run) with a | ⟨fl,fe,oe,fail,t,rfl⟩
  · obtain ⟨m,x,y,ox,oy,cn,ls,rfl,rfl⟩ := seq2_ok.mp a
    cases ls with
    | rpt hr =>
      obtain ⟨_,_,_,rfl,le⟩ := not_nullable_input_CONS nonnullable_nConstructorName cn
      obtain ⟨_,he⟩ := sm _ (by simpa [LENGTH] using Nat.lt_succ_of_le le) (by
        rintro tk l tl eq
        have st := (stops.2 tk l tl eq).2
        simpa [starts_nPbase,stoppers,UNION,LIST_TO_SET,or_assoc,or_left_comm,or_comm] using st) hr
      exact .choice_success1 (seq2_ok.mpr ⟨_,_,_,_,_,nConstructorName_input_monotone cn,.rpt he,rfl,rfl⟩)
  · rcases choice_ok.mp t with hb | ⟨_,_,_,_,bad,_⟩
    · cases hb with
      | seq_success h1 h2 =>
        cases h2
        obtain ⟨tk,l,tl,rfl,_⟩ := not_nullable_input_CONS nonnullable_nPbase h1
        cases fail with
        | seq_fail1 f =>
          cases f with
          | seq_fail1 fc =>
            exact .choice_success2 (.seq_fail1 (.seq_fail1 (nConstructorName_NONE_input_monotone fc)))
              (.choice_success1 (.seq_success (base stop_any_base h1) .empty))
          | seq_fail2 _ ff =>
            cases ff with
            | seq_fail1 fr => cases fr
            | seq_fail2 _ ff => cases ff
        | seq_fail2 _ ff => cases ff
    · cases (pegSound.peg_eval_choicel_NIL _ _ _).mp bad

theorem replay_pas {i sf : Input} (cons : Replay nPcons i sf)
    (sm : ∀ k : Input, k.length < i.length → Replay nPcons k sf) : Replay nPas i sf := by
  intro j v o stops run
  obtain ⟨m,x,y,ox,oy,pre,pc,rfl,rfl⟩ := seq2_ok.mp (rule_nPas.mp run)
  have endCons : stopAt nPcons j sf := stop_imp stops (by
    simp [stoppers,DIFF,UNIV,UNION,LIST_TO_SET] <;> grind)
  apply rule_nPas.mpr
  apply seq2_ok.mpr
  rcases (pegSound.peg_eval_try _ _ _ _).1 pre with ⟨fl,fe,failed,eq⟩ | ⟨_,_,_,ok,eq⟩
  · cases eq
    have nonempty : i ≠ [] := by
      intro eq
      subst i
      exact (nonnullable_of_missing EndT (by
        simp [starts_nPcons,starts_nPapp,starts_nPbase,starts_nV,starts_nConstructorName,UNION,LIST_TO_SET])) (peg_eval_NIL_NT pc).1
    obtain ⟨res,hv⟩ := eval_total _ PEG_wellformed _ NTS_in_PEG_exprs.1 i
    have failure : ∃ fl fe, Runs (seql [pnt nV,tokeq AsT] I) (i++sf) (Failure fl fe) := by
      cases res with
      | Failure l e =>
        cases i with
        | nil => contradiction
        | cons hd tl => exact ⟨_,_,.seq_fail1 (.seq_fail1 (stable_nV hd tl _ sf hv))⟩
      | Success k value eo =>
        have noAs : ∀ l tl, k ++ sf ≠ (AsT,l)::tl := by
          intro l tl eq
          cases k with
          | nil =>
            obtain ⟨_,_,p⟩ := Pattern_nV_nCons ⟨hv,by simp⟩
            cases peg_unique p _ pc
            have hs := (stops.2 _ _ _ eq).2
            exact hs (Or.inl (by simp [LIST_TO_SET]))
          | cons hd tail =>
            cases eq
            exact pegSound.peg_TF _ _ _ _ _ ⟨_,_,_,seq2_ok.mpr
              ⟨_,_,_,_,_,hv,.tok_success rfl,rfl,rfl⟩⟩ failed
        have tokFail : ∃ l e, Runs (tokeq AsT) (k++sf) (Failure l e) := by
          cases eq : k++sf with
          | nil => exact ⟨_,_,.tok_failureEOF⟩
          | cons hd tl =>
            obtain ⟨tk,l⟩ := hd
            exact ⟨_,_,.tok_failureF (by rintro rfl; exact noAs _ _ eq)⟩
        obtain ⟨_,_,hf⟩ := tokFail
        exact ⟨_,_,.seq_fail1 (.seq_fail2 (nV_input_monotone hv) (.seq_fail1 hf))⟩
    obtain ⟨_,_,hf⟩ := failure
    exact ⟨_,_,_,_,_,.choice_success2 hf (.choice_success1 .empty),cons endCons pc,rfl,rfl⟩
  · cases eq
    obtain ⟨k,a,b,oa,ob,hv,ht,rfl,rfl⟩ := seq2_ok.mp ok
    obtain ⟨l,rfl,rfl,rfl⟩ := tok_ok.mp ht
    have lt : m.length < i.length := by simpa [LENGTH] using pegSound.length_no_greater _ _ _ _ _ _ hv
    exact ⟨_,_,_,_,_,.choice_success1 (seq2_ok.mpr ⟨_,_,_,_,_,nV_input_monotone hv,.tok_success rfl,rfl,rfl⟩),
      sm _ lt endCons pc,rfl,rfl⟩

theorem replay_patterns (sf : Input) (size : Nat) : ∀ i : Input, i.length = size →
    Replay nPbase i sf ∧ Replay nPtuple i sf ∧ Replay nPattern i sf ∧ Replay nPapp i sf ∧
    Replay nPatternList i sf ∧ Replay nPas i sf ∧ Replay nPcons i sf ∧ ListReplay i sf := by
  induction size using Nat.strongRecOn with
  | ind size smaller =>
    rintro i rfl
    have prev := fun (k : Input) (h : k.length < i.length) => smaller k.length h k rfl
    have tuple : SymReplay (pnt nPtuple) i sf := replay_tuple (fun k h => (prev k h).2.2.2.2.1)
    have base : Replay nPbase i sf := replay_pbase tuple (fun k h => (prev k h).2.2.2.2.1)
    have app : Replay nPapp i sf := replay_papp base (fun k h => (prev k h).2.2.2.2.2.2.2)
    have pc : Replay nPcons i sf := by
      have noCons : ¬ validPrefixSym (explode (mlit "::")) := by
        rw [mlit,explode_implode,validPrefixSym]
        change ¬ (_ = _ ∨ (_ = _ ∧ True) ∨ (_ = _ ∧ True))
        decide
      apply replay_separator (fun _ _ => rule_nPcons) app (fun k h => (prev k h).2.2.2.2.2.2.1)
      all_goals simp [stoppers,DIFF,UNIV,UNION,LIST_TO_SET,starts_nV,starts_nConstructorName,noCons] <;> grind
    have pas : Replay nPas i sf := replay_pas pc (fun k h => (prev k h).2.2.2.2.2.2.1)
    have pat : Replay nPattern i sf := by
      apply replay_separator (fun _ _ => rule_nPattern) pas (fun k _ => (replay_types sf k.length k rfl).2.2.1)
      all_goals simp [stoppers,DIFF,UNIV,UNION,LIST_TO_SET,starts_nV,starts_nConstructorName,starts_nTyOp] <;> grind
    have pl : Replay nPatternList i sf := by
      apply replay_separator (fun _ _ => rule_nPatternList) pat (fun k h => (prev k h).2.2.2.2.1)
      all_goals simp [stoppers,DIFF,UNIV,UNION,LIST_TO_SET,starts_nV,starts_nConstructorName] <;> grind
    exact ⟨base,fun _ => tuple,pat,app,pl,pas,pc,list_replay_step base (fun k h => (prev k h).2.2.2.2.2.2.2)⟩

end Aux.M3PartD

namespace pegComplete
open HOL tokens mlstring gram gramProps peg cmlPEG grammar location NTproperties

/- HOL4: ∀N i0 rlist b i r l sfx eo res.
    (N ∈ {nPbase; nPtuple; nPattern; nPapp; nPatternList; nPas; nPcons; nV} ∧ ¬b ∧
     (i ≠ [] ⇒ FST (HD i) ∈ stoppers N) ∧
     (i = [] ∧ sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers N) ∧
     peg_eval cmlPEG (i0, nt (mkNT N) I) (Success i r eo) ⇒
     peg_eval cmlPEG (i0 ++ sfx, nt (mkNT N) I) (Success (i ++ sfx) r eo)) ∧
    (N = nPbase ∧ b ∧
     (i ≠ [] ⇒ FST (HD i) ∉ firstSet cmlG [NN nPbase]) ∧
     (i = [] ∧ sfx ≠ [] ⇒ FST (HD sfx) ∉ firstSet cmlG [NN nPbase]) ∧
     peg_eval_list cmlPEG (i0, nt (mkNT N) I) (i, rlist, l, res) ⇒
     ∃res'.
       peg_eval_list cmlPEG (i0 ++ sfx, nt (mkNT N) I) (i ++ sfx, rlist, res')) -/
theorem Pattern_input_monotone0 :
    ∀ N i0 rlist b i r l sfx eo res,
        (N ∈ (LIST_TO_SET [nPbase, nPtuple, nPattern, nPapp, nPatternList, nPas, nPcons, nV]) ∧ ¬ b ∧
         (i ≠ [] → Prod.fst (HD i) ∈ stoppers N) ∧
         (i = [] ∧ sfx ≠ [] → Prod.fst (HD sfx) ∈ stoppers N) ∧
         peg_eval cmlPEG.cmlPEG (i0, nt (mkNT N) HOL.I) (Success i r eo) →
         peg_eval cmlPEG.cmlPEG (i0 ++ sfx, nt (mkNT N) HOL.I) (Success (i ++ sfx) r eo)) ∧
        (N = nPbase ∧ b ∧
         (i ≠ [] → Prod.fst (HD i) ∉ firstSet cmlG [NN nPbase]) ∧
         (i = [] ∧ sfx ≠ [] → Prod.fst (HD sfx) ∉ firstSet cmlG [NN nPbase]) ∧
         peg_eval_list cmlPEG.cmlPEG (i0, nt (mkNT N) HOL.I) (i, rlist, l, res) →
         ∃ res',
           peg_eval_list cmlPEG.cmlPEG (i0 ++ sfx, nt (mkNT N) HOL.I) (i ++ sfx, rlist, res')) := by
  intro n i0 vs b i r l sf o er
  have all := Aux.M3PartD.replay_patterns sf i0.length i0 rfl
  constructor
  · rintro ⟨mem,_,here,there,hr⟩
    have stop := Aux.M3PartD.stop_of_heads here there
    change n ∈ [nPbase, nPtuple, nPattern, nPapp, nPatternList, nPas, nPcons, nV] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact all.1 stop hr
      | exact all.2.1 stop hr
      | exact all.2.2.1 stop hr
      | exact all.2.2.2.1 stop hr
      | exact all.2.2.2.2.1 stop hr
      | exact all.2.2.2.2.2.1 stop hr
      | exact all.2.2.2.2.2.2.1 stop hr
      | exact nV_input_monotone hr
  · rintro ⟨rfl,_,here,there,hr⟩
    apply all.2.2.2.2.2.2.2 _ hr
    cases i with
    | nil => rintro tk l tl eq; cases eq; exact there ⟨rfl,by simp⟩
    | cons hd tl => rintro tk l tl' eq; cases eq; exact here (by simp)

/- HOL4: (∀N i0 i r sfx eo.
     N ∈ {nPbase; nPtuple; nPattern; nPapp; nPatternList; nPas; nPcons; nV} ∧ (i ≠ [] ⇒ FST (HD i) ∈ stoppers N) ∧
     (i = [] ∧ sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers N) ∧ peg_eval cmlPEG (i0,nt (mkNT N) I) (Success i r eo) ⇒
     peg_eval cmlPEG (i0 ++ sfx,nt (mkNT N) I) (Success (i ++ sfx) r eo)) ∧
  ∀i0 rlist i l sfx res.
    (i ≠ [] ⇒ FST (HD i) ∉ firstSet cmlG [NN nPbase]) ∧ (i = [] ∧ sfx ≠ [] ⇒ FST (HD sfx) ∉ firstSet cmlG [NN nPbase]) ∧
    peg_eval_list cmlPEG (i0,nt (mkNT nPbase) I) (i,rlist,l,res) ⇒
    ∃res'. peg_eval_list cmlPEG (i0 ++ sfx,nt (mkNT nPbase) I) (i ++ sfx,rlist,res') -/
theorem Pattern_input_monotone :
    (∀ N i0 i r sfx eo,
         N ∈ (LIST_TO_SET [nPbase, nPtuple, nPattern, nPapp, nPatternList, nPas, nPcons, nV]) ∧ (i ≠ [] → Prod.fst (HD i) ∈ stoppers N) ∧
         (i = [] ∧ sfx ≠ [] → Prod.fst (HD sfx) ∈ stoppers N) ∧ peg_eval cmlPEG.cmlPEG (i0,nt (mkNT N) HOL.I) (Success i r eo) →
         peg_eval cmlPEG.cmlPEG (i0 ++ sfx,nt (mkNT N) HOL.I) (Success (i ++ sfx) r eo)) ∧
      ∀ i0 rlist i l sfx res,
        (i ≠ [] → Prod.fst (HD i) ∉ firstSet cmlG [NN nPbase]) ∧ (i = [] ∧ sfx ≠ [] → Prod.fst (HD sfx) ∉ firstSet cmlG [NN nPbase]) ∧
        peg_eval_list cmlPEG.cmlPEG (i0,nt (mkNT nPbase) HOL.I) (i,rlist,l,res) →
        ∃ res', peg_eval_list cmlPEG.cmlPEG (i0 ++ sfx,nt (mkNT nPbase) HOL.I) (i ++ sfx,rlist,res') := by 
  constructor
  · rintro N i0 i r sfx eo ⟨hn,hi,hf,he⟩
    exact (Pattern_input_monotone0 N i0 [] False i r default sfx eo []).1 ⟨hn,not_false,hi,hf,he⟩
  · rintro i0 rs i l sfx res ⟨hi,hf,he⟩
    exact (Pattern_input_monotone0 nPbase i0 rs True i [] l sfx none res).2 ⟨rfl,trivial,hi,hf,he⟩

/- HOL4: ∀results pfx sfx sfx' result e eo.
    peg_eval_list cmlPEG (pfx, nt (mkNT nPbase) I) ([], results, e) ∧
    peg_eval cmlPEG (sfx, nt (mkNT nPbase) I) (Success sfx' result eo) ∧
    (sfx' ≠ [] ⇒ FST (HD sfx') ∉ firstSet cmlG [NN nPbase]) ⇒
    ∃e'. peg_eval_list cmlPEG (pfx ++ sfx, nt (mkNT nPbase) I)
                       (sfx', results ++ [result], e') -/
theorem extend_Pbase_list :
    ∀ results pfx sfx sfx' result e eo,
        peg_eval_list cmlPEG.cmlPEG (pfx, nt (mkNT nPbase) HOL.I) ([], results, e) ∧
        peg_eval cmlPEG.cmlPEG (sfx, nt (mkNT nPbase) HOL.I) (Success sfx' result eo) ∧
        (sfx' ≠ [] → Prod.fst (HD sfx') ∉ firstSet cmlG [NN nPbase]) →
        ∃ e', peg_eval_list cmlPEG.cmlPEG (pfx ++ sfx, nt (mkNT nPbase) HOL.I)
                           (sfx', results ++ [result], e') := by 
  intro results
  induction results with
  | nil =>
    rintro pfx sfx sfx' result e eo ⟨hp,he,hout⟩
    cases hp with
    | nil =>
      obtain ⟨fl,fe,hf⟩ := Aux.M3PartD.fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        Aux.M3PartD.nonnullable_nPbase sfx' (by rintro t l tl rfl; exact hout (by simp))
      exact ⟨_,.cons he (.nil hf)⟩
  | cons x xs ih =>
    rintro pfx sfx sfx' result e eo ⟨hp,he,hout⟩
    cases hp with
    | cons h1 h2 =>
      obtain ⟨err,ht⟩ := ih _ _ _ _ _ _ ⟨h2,he,hout⟩
      have hx := Pattern_input_monotone.1 nPbase _ _ _ sfx _ ⟨by change nPbase ∈ [_ ,_,_,_,_,_,_,_]; simp,
        fun _ => True.intro, fun _ => True.intro,h1⟩
      exact ⟨_,.cons hx ht⟩

/- HOL4: (∀pt' pfx' N sfx'.
     LENGTH pfx' < LENGTH master ∧ valid_lptree cmlG pt' ∧
     mkNT N ∈ FDOM cmlPEG.rules ∧ ptree_head pt' = NN N ∧
     real_fringe pt' = MAP (TK ## I) pfx' ∧
     (sfx' ≠ [] ⇒ FST (HD sfx') ∈ stoppers N) ⇒
     ∃eo.
       peg_eval cmlPEG (pfx' ++ sfx', nt (mkNT N) I) (Success sfx' [pt'] eo)) ∧
  (∀pt' sfx'.
     valid_lptree cmlG pt' ∧ ptree_head pt' = NN nConstructorName ∧
     real_fringe pt' = MAP (TK ## I) master ⇒
     ∃eo.
       peg_eval cmlPEG (master ++ sfx', nt (mkNT nConstructorName) I)
                (Success sfx' [pt'] eo)) ⇒
  ∀pfx accpt sfx.
    pfx <<= master ∧
    valid_lptree cmlG accpt ∧ ptree_head accpt = NN nPConApp ∧
    real_fringe accpt = MAP (TK ## I) pfx ∧
    (sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers nPConApp) ⇒
    ∃cpt i bpts eo e.
       [HOL4 proof text removed]
                (pfx ++ sfx, nt (mkNT nConstructorName) I)
                (Success i [cpt] eo) ∧
       peg_eval_list cmlPEG (i, nt (mkNT nPbase) I) (sfx, bpts, e) ∧
       accpt =
       FOLDL (λpcpt bpt. bindNT0 nPConApp [pcpt; bpt])
             (mkNd (mkNT nPConApp) [cpt]) (FLAT bpts) -/
theorem papp_complete :
    (∀ pt' pfx' N sfx',
         LENGTH pfx' < LENGTH master ∧ valid_lptree cmlG pt' ∧
         mkNT N ∈ FDOM cmlPEG.cmlPEG.rules ∧ ptree_head pt' = NN N ∧
         real_fringe pt' = MAP (PAIR_MAP TK HOL.I) pfx' ∧
         (sfx' ≠ [] → Prod.fst (HD sfx') ∈ stoppers N) →
         ∃ eo,
           peg_eval cmlPEG.cmlPEG (pfx' ++ sfx', nt (mkNT N) HOL.I) (Success sfx' [pt'] eo)) ∧
      (∀ pt' sfx',
         valid_lptree cmlG pt' ∧ ptree_head pt' = NN nConstructorName ∧
         real_fringe pt' = MAP (PAIR_MAP TK HOL.I) master →
         ∃ eo,
           peg_eval cmlPEG.cmlPEG (master ++ sfx', nt (mkNT nConstructorName) HOL.I)
                    (Success sfx' [pt'] eo)) →
      ∀ pfx accpt sfx,
        isPREFIX pfx master ∧
        valid_lptree cmlG accpt ∧ ptree_head accpt = NN nPConApp ∧
        real_fringe accpt = MAP (PAIR_MAP TK HOL.I) pfx ∧
        (sfx ≠ [] → Prod.fst (HD sfx) ∈ stoppers nPConApp) →
        ∃ cpt i bpts eo e,
           peg_eval cmlPEG.cmlPEG
                    (pfx ++ sfx, nt (mkNT nConstructorName) HOL.I)
                    (Success i [cpt] eo) ∧
           peg_eval_list cmlPEG.cmlPEG (i, nt (mkNT nPbase) HOL.I) (sfx, bpts, e) ∧
           accpt =
           FOLDL (fun pcpt bpt => bindNT0 nPConApp [pcpt, bpt])
                 (mkNd (mkNT nPConApp) [cpt]) (FLAT bpts) := by 
  rintro ⟨small,full⟩ pf pt sf ⟨part,valid,head,fr,stop⟩
  have bound : pf.length < master.length ∨ pf = master := by
    have split {xs ys : List (token × locs)} (h : isPREFIX xs ys) : ∃ zs, ys = xs ++ zs := by
      induction xs generalizing ys with
      | nil => exact ⟨ys,rfl⟩
      | cons a xs ih =>
        cases ys with
        | nil => cases h
        | cons b ys =>
          obtain ⟨rfl,h⟩ := h
          obtain ⟨zs,rfl⟩ := ih h
          exact ⟨zs,rfl⟩
    obtain ⟨q,rfl⟩ := split part
    cases q <;> simp <;> omega
  have na : ¬ nullableNT cmlG (mkNT nPbase) := Aux.M3PartD.nonnullable_nPbase
  obtain ⟨fl,fe,fail⟩ := Aux.M3PartD.fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 na sf (by
    rintro tk l tl rfl
    have h := (stop (by simp)).2
    change ¬ firstSet cmlG [NN nPbase] tk
    rw [Aux.M3PartD.starts_nPbase]
    change ¬ (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _) at h
    simp only [UNION]
    simp only [HD] at h
    grind only)
  obtain ⟨c,i,args,eo,err,hc,ha,hfold⟩ := Aux.M3PartD.parse_application_spine nPConApp nConstructorName nPbase master
    (by intro xs h; rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h; simpa [LIST_TO_SET,or_comm] using h)
    Aux.M3PartD.nonnullable_nPConApp na
    (by
      rintro p xs tail (h | rfl) v hp ff
      · exact small p xs nConstructorName tail ⟨h,v,FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hp,ff,fun _ => True.intro⟩
      · exact full p tail ⟨v,hp,ff⟩)
    (by intro p xs tail h v hp ff; exact small p xs nPbase tail ⟨h,v,FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hp,ff,fun _ => True.intro⟩)
    pt pf sf bound valid head fr fl fe fail
  exact ⟨c,i,args,eo,err,hc,ha,hfold.symm⟩

/- HOL4: leftmost (mkNd (mkNT nDType) (c::cs)) = leftmost c -/
theorem leftmost_mkNd_DType {α : Type} (c : parsetree α MMLnonT locs) :
    ∀ cs, leftmost (mkNd (mkNT nDType) (c :: cs)) = leftmost c := by intro; simp [leftmost,mkNd,mkNT]

/- HOL4: leftmost (mkNd (mkNT nTbase) (x::xs)) = x -/
theorem leftmost_mkNd_Tbase {α : Type} (x : parsetree α MMLnonT locs) :
    ∀ xs, leftmost (mkNd (mkNT nTbase) (x :: xs)) = x := by intro; simp [leftmost,mkNd]

/- HOL4: leftmost (FOLDL (λa b. mkNd (mkNT nDType) [a;b]) acc args) =
    leftmost acc -/
theorem leftmost_FOLDL {α : Type} (acc : parsetree α MMLnonT locs) :
    ∀ args, leftmost (FOLDL (fun a b => mkNd (mkNT nDType) [a,b]) acc args) =
        leftmost acc := by intro args; induction args generalizing acc with
  | nil => rfl
  | cons x xs ih => exact (ih _).trans (leftmost_mkNd_DType acc _)

/- HOL4: left_insert2 bpt (mkNd (mkNT nDType) [mkNd n [sub]]) =
   mkNd (mkNT nDType) [mkNd (mkNT nDType) [bpt]; sub] -/
theorem left_insert2_mkNd {α : Type} (bpt sub : parsetree α MMLnonT locs) :
    ∀ n, left_insert2 bpt (mkNd (mkNT nDType) [mkNd n [sub]]) =
       mkNd (mkNT nDType) [mkNd (mkNT nDType) [bpt], sub] := by intro; simp [left_insert2,mkNd]

/- HOL4: (∀pt' pfx' sfx' N.
     LENGTH pfx' < LENGTH master ∧ valid_lptree cmlG pt' ∧
     mkNT N ∈ FDOM cmlPEG.rules ∧
     ptree_head pt' = NN N ∧ real_fringe pt' = MAP (TK ## I) pfx' ∧
     (sfx' ≠ [] ⇒ FST (HD sfx') ∈ stoppers N) ⇒
     ∃eo.
       peg_eval cmlPEG (pfx' ++ sfx', nt (mkNT N) I) (Success sfx' [pt'] eo)) ∧
  (∀pt' sfx'.
     valid_lptree cmlG pt' ∧ ptree_head pt' = NN nTbase ∧
     real_fringe pt' = MAP (TK ## I) master ∧
     (sfx' ≠ [] ⇒ FST (HD sfx') ∈ stoppers nEbase) ⇒
     ∃eo.
       peg_eval cmlPEG (master ++ sfx',nt (mkNT nTbase) I)
                (Success sfx' [pt'] eo))
  ⇒
  ∀pfx apt sfx.
    IS_SUFFIX master pfx ∧ valid_lptree cmlG apt ∧
    ptree_head apt = NN nDType ∧ real_fringe apt = MAP (TK ## I) pfx ∧
    (sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers nDType) ⇒
    ∃eo.
      peg_eval cmlPEG (pfx ++ sfx, nt (mkNT nDType) I) (Success sfx [apt] eo) -/
theorem dtype_complete :
    (∀ pt' pfx' sfx' N,
         LENGTH pfx' < LENGTH master ∧ valid_lptree cmlG pt' ∧
         mkNT N ∈ FDOM cmlPEG.cmlPEG.rules ∧
         ptree_head pt' = NN N ∧ real_fringe pt' = MAP (PAIR_MAP TK HOL.I) pfx' ∧
         (sfx' ≠ [] → Prod.fst (HD sfx') ∈ stoppers N) →
         ∃ eo,
           peg_eval cmlPEG.cmlPEG (pfx' ++ sfx', nt (mkNT N) HOL.I) (Success sfx' [pt'] eo)) ∧
      (∀ pt' sfx',
         valid_lptree cmlG pt' ∧ ptree_head pt' = NN nTbase ∧
         real_fringe pt' = MAP (PAIR_MAP TK HOL.I) master ∧
         (sfx' ≠ [] → Prod.fst (HD sfx') ∈ stoppers nEbase) →
         ∃ eo,
           peg_eval cmlPEG.cmlPEG (master ++ sfx',nt (mkNT nTbase) HOL.I)
                    (Success sfx' [pt'] eo))
      →
      ∀ pfx apt sfx,
        IS_SUFFIX master pfx ∧ valid_lptree cmlG apt ∧
        ptree_head apt = NN nDType ∧ real_fringe apt = MAP (PAIR_MAP TK HOL.I) pfx ∧
        (sfx ≠ [] → Prod.fst (HD sfx) ∈ stoppers nDType) →
        ∃ eo,
          peg_eval cmlPEG.cmlPEG (pfx ++ sfx, nt (mkNT nDType) HOL.I) (Success sfx [apt] eo) := by 
  rintro ⟨small,full⟩ pf pt sf ⟨part,valid,head,fr,stop⟩
  have bound : pf.length < master.length ∨ pf = master := by
    obtain ⟨q,rfl⟩ := part
    cases q <;> simp <;> omega
  have na : ¬ nullableNT cmlG (mkNT nTyOp) := (Aux.M3PartD.nonnullable_of_missing EndT (by simp [Aux.M3PartD.starts_nTyOp,UNION]))
  obtain ⟨fl,fe,fail⟩ := Aux.M3PartD.fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 na sf (by
    rintro tk l tl rfl
    have h := (stop (by simp)).2
    exact h)
  obtain ⟨c,i,args,eo,err,hc,ha,hfold⟩ := Aux.M3PartD.parse_application_spine nDType nTbase nTyOp master
    (by intro xs h; rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h; simpa [LIST_TO_SET,or_comm] using h)
    (Aux.M3PartD.nonnullable_of_missing EndT (by simp [Aux.M3PartD.starts_nDType,Aux.M3PartD.starts_nTbase,Aux.M3PartD.starts_nTyOp,UNION,LIST_TO_SET,NN])) na
    (by
      rintro p xs tail (h | rfl) v hp ff
      · exact small p xs tail nTbase ⟨h,v,FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hp,ff,fun _ => True.intro⟩
      · exact full p tail ⟨v,hp,ff,fun _ => True.intro⟩)
    (by intro p xs tail h v hp ff; exact small p xs tail nTyOp ⟨h,v,FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hp,ff,fun _ => True.intro⟩)
    pt pf sf bound valid head fr fl fe fail
  exact Aux.M3PartD.finish_application FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc ha hfold

/- HOL4: (∀n. SEP = NT n ⇒
       ∃nn. n = mkNT nn ∧ nt (mkNT nn) I ∈ Gexprs cmlPEG ∧
            stoppers nn = UNIV) ∧
  (∀n. C = NT n ⇒ ∃nn. n = mkNT nn) ∧
  (∀t. t ∈ firstSet cmlG [SEP] ⇒ t ∉ stoppers P) ∧
  (∀n. C = NT (mkNT n) ⇒
       (∀t. t ∈ firstSet cmlG [SEP] ⇒ t ∈ stoppers n) ∧
       (∀t. t ∈ stoppers P ⇒ t ∈ stoppers n)) ∧
  ¬peg0 cmlPEG (sym2peg C) ∧ ¬nullable cmlG [C] ∧
  ¬peg0 cmlPEG (sym2peg SEP) ∧ ¬nullable cmlG [SEP] ∧
  cmlG.rules ' (mkNT P) = { [NT (mkNT P); SEP; C] ; [C] } ∧
  (∀pt pfx0 sfx.
     LENGTH pfx0 < LENGTH master ∧
     (∀n. ptree_head pt = NT (mkNT n) ∧ sfx ≠ [] ⇒
          FST (HD sfx) ∈ stoppers n) ∧
     valid_lptree cmlG pt ∧ ptree_head pt ∈ {SEP; C} ∧
     real_fringe pt = MAP (TOK ## I) pfx0 ⇒
     ∃eo.
       peg_eval cmlPEG (pfx0 ++ sfx, sym2peg (ptree_head pt))
                (Success sfx [pt] eo)) ∧
  (∀pt sfx.
     valid_lptree cmlG pt ∧ ptree_head pt = C ∧
     (∀n. C = NT (mkNT n) ∧ sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers n) ∧
     real_fringe pt = MAP (TOK ## I) master ⇒
     ∃eo.
       peg_eval cmlPEG (master ++ sfx, sym2peg C) (Success sfx [pt] eo))
 ⇒
 ∀pfx pt sfx.
   IS_SUFFIX master pfx ∧
   valid_lptree cmlG pt ∧ ptree_head pt = NT (mkNT P) ∧
   (sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers P) ∧
   real_fringe pt = MAP (TOK ## I) pfx
  ⇒
  ∃eo.
    peg_eval cmlPEG (pfx ++ sfx,
                     peg_linfix (mkNT P) (sym2peg C) (sym2peg SEP))
             (Success sfx [pt] eo) -/
theorem peg_linfix_complete (C SEP : grammar.symbol token MMLnonT) (P : MMLnonT) :
    (∀ n, SEP = grammar.NT n →
           ∃ nn, n = mkNT nn ∧ nt (mkNT nn) HOL.I ∈ Gexprs cmlPEG.cmlPEG ∧
                stoppers nn = UNIV) ∧
      (∀ n, C = grammar.NT n → ∃ nn, n = mkNT nn) ∧
      (∀ t, t ∈ firstSet cmlG [SEP] → t ∉ stoppers P) ∧
      (∀ n, C = grammar.NT (mkNT n) →
           (∀ t, t ∈ firstSet cmlG [SEP] → t ∈ stoppers n) ∧
           (∀ t, t ∈ stoppers P → t ∈ stoppers n)) ∧
      ¬ peg0 cmlPEG.cmlPEG (sym2peg C) ∧ ¬ nullable cmlG [C] ∧
      ¬ peg0 cmlPEG.cmlPEG (sym2peg SEP) ∧ ¬ nullable cmlG [SEP] ∧
      FAPPLY cmlG.rules (mkNT P) = (LIST_TO_SET [[grammar.NT (mkNT P), SEP, C] , [C]]) ∧
      (∀ pt pfx0 sfx,
         LENGTH pfx0 < LENGTH master ∧
         (∀ n, ptree_head pt = grammar.NT (mkNT n) ∧ sfx ≠ [] →
              Prod.fst (HD sfx) ∈ stoppers n) ∧
         valid_lptree cmlG pt ∧ ptree_head pt ∈ (LIST_TO_SET [SEP, C]) ∧
         real_fringe pt = MAP (PAIR_MAP TOK HOL.I) pfx0 →
         ∃ eo,
           peg_eval cmlPEG.cmlPEG (pfx0 ++ sfx, sym2peg (ptree_head pt))
                    (Success sfx [pt] eo)) ∧
      (∀ pt sfx,
         valid_lptree cmlG pt ∧ ptree_head pt = C ∧
         (∀ n, C = grammar.NT (mkNT n) ∧ sfx ≠ [] → Prod.fst (HD sfx) ∈ stoppers n) ∧
         real_fringe pt = MAP (PAIR_MAP TOK HOL.I) master →
         ∃ eo,
           peg_eval cmlPEG.cmlPEG (master ++ sfx, sym2peg C) (Success sfx [pt] eo))
     →
     ∀ pfx pt sfx,
       IS_SUFFIX master pfx ∧
       valid_lptree cmlG pt ∧ ptree_head pt = grammar.NT (mkNT P) ∧
       (sfx ≠ [] → Prod.fst (HD sfx) ∈ stoppers P) ∧
       real_fringe pt = MAP (PAIR_MAP TOK HOL.I) pfx
      →
      ∃ eo,
        peg_eval cmlPEG.cmlPEG (pfx ++ sfx,
                         peg_linfix (mkNT P) (sym2peg C) (sym2peg SEP))
                 (Success sfx [pt] eo) := by 
  rintro ⟨sepNT,_,sepStop,childStop,_,nc,nz,ns,rule,short,full⟩ pf pt sf ⟨part,valid,head,stop,fr⟩
  have bound : pf.length < master.length ∨ pf = master := by
    obtain ⟨q,rfl⟩ := part
    cases q <;> simp <;> omega
  have fail : ∃ fl fe, peg_eval cmlPEG.cmlPEG (sf,sym2peg SEP) (Failure fl fe) := by
    cases SEP with
    | TOK tk =>
      cases sf with
      | nil => exact ⟨_,_,.tok_failureEOF⟩
      | cons hd tl =>
        obtain ⟨a,l⟩ := hd
        refine ⟨_,_,.tok_failureF ?_⟩
        intro he
        change tk = a at he
        subst a
        exact sepStop tk ((Aux.M3PartD.first_tok _ _ _).2 rfl) (stop (by simp))
    | NT n =>
      obtain ⟨N,rfl,ge,_⟩ := sepNT n rfl
      cases sf with
      | nil => exact not_peg0_peg_eval_NIL_NONE _ _ ⟨nz,ge,PEG_wellformed⟩
      | cons hd tl =>
        obtain ⟨tk,l⟩ := hd
        exact peg_respects_firstSets _ _ _ _ ⟨fun h => sepStop tk h (stop (by simp)),nz,ge⟩
  obtain ⟨fl,fe,hfail⟩ := fail
  let pair : pegsym token MMLnonT (List mlptree) HOL.string := pegsym.seq (sym2peg SEP) (sym2peg C) (· ++ ·)
  let boundary (suffix : List (token × locs)) := ∀ n, C = grammar.NT (mkNT n) → suffix ≠ [] →
    (HD suffix).1 ∈ stoppers n
  have go (sz : Nat) (p : mlptree) (size : sizeOf p = sz) (tokens suffix : List (token × locs))
      (bd : tokens.length < master.length ∨ tokens = master) (ends : boundary suffix)
      (v : valid_lptree cmlG p) (hd : ptree_head p = NN P)
      (f : real_fringe p = MAP (PAIR_MAP TOK HOL.I) tokens) (tail err)
      (rest : peg_eval_list cmlPEG.cmlPEG (suffix,pair) (sf,tail,err)) :
      ∃ c i args eo, peg_eval cmlPEG.cmlPEG (tokens ++ suffix,sym2peg C) (Success i [c] eo) ∧
        peg_eval_list cmlPEG.cmlPEG (i,pair) (sf,args,err) ∧
        mk_linfix (mkNT P) (mkNd (mkNT P) [c]) (FLAT args) = mk_linfix (mkNT P) p (FLAT tail) := by
    induction sz using Nat.strongRecOn generalizing p tokens suffix tail with
    | ind sz ih =>
      cases p with
      | Lf q =>
        obtain ⟨sym,l⟩ := q
        have mem : (sym,l) ∈ MAP (PAIR_MAP TOK HOL.I) tokens := f ▸ (by simp [real_fringe])
        obtain ⟨⟨t,loc⟩,_,eq⟩ := List.mem_map.mp mem
        have hsym : TOK t = sym := congrArg Prod.fst eq
        exact False.elim (by have hn : sym = NN P := hd; rw [hn] at hsym; cases hsym)
      | Nd pr xs =>
        obtain ⟨nt,l⟩ := pr
        have eq : nt = mkNT P := symbol.NT.inj hd
        subst nt
        have vl := v.1
        rw [valid_locs] at vl
        have vp := v.2
        rw [valid_ptree] at vp
        obtain ⟨_,hr,hvs⟩ := vp
        change FAPPLY cmlG.rules (mkNT P) (MAP ptree_head xs) at hr
        rw [rule] at hr
        have shape : (∃ x, xs = [x] ∧ ptree_head x = C) ∨
            ∃ x y z, xs = [x,y,z] ∧ ptree_head x = NN P ∧ ptree_head y = SEP ∧ ptree_head z = C := by
          change MAP ptree_head xs ∈ [_,_] at hr
          cases xs with
          | nil => simp [MAP] at hr
          | cons x xs =>
            cases xs with
            | nil => simp_all [MAP]
            | cons y xs =>
              cases xs with
              | nil => simp [MAP] at hr
              | cons z xs => cases xs <;> simp [MAP] at hr ⊢ <;> grind
        rcases shape with ⟨x,rfl,hx⟩ | ⟨x,y,z,rfl,hx,hy,hz⟩
        · have vx : valid_lptree cmlG x := ⟨vl.2 x (by simp),hvs x (by simp)⟩
          have fx : real_fringe x = MAP (PAIR_MAP TOK HOL.I) tokens := by simpa [real_fringe,FLAT,MAP] using f
          have ex : ∃ o, peg_eval cmlPEG.cmlPEG (tokens ++ suffix,sym2peg C) (Success suffix [x] o) := by
            rcases bd with lt | rfl
            · rw [← hx]
              exact short x tokens suffix ⟨lt,fun n h => ends n (hx.symm.trans h.1) h.2,vx,by change ptree_head x ∈ [SEP,C]; simp [hx],fx⟩
            · exact full x suffix ⟨vx,hx,fun n h => ends n h.1 h.2,fx⟩
          obtain ⟨o,he⟩ := ex
          have hl := vl.1
          subst l
          exact ⟨x,suffix,tail,o,he,rest,rfl⟩
        · have vx : valid_lptree cmlG x := ⟨vl.2 x (by simp),hvs x (by simp)⟩
          have vy : valid_lptree cmlG y := ⟨vl.2 y (by simp),hvs y (by simp)⟩
          have vz : valid_lptree cmlG z := ⟨vl.2 z (by simp),hvs z (by simp)⟩
          let k := (real_fringe x).length
          let m := (real_fringe y).length
          let pre := tokens.take k
          let afterX := tokens.drop k
          let sep := afterX.take m
          let last := afterX.drop m
          have fj : real_fringe x ++ (real_fringe y ++ real_fringe z) = MAP (PAIR_MAP TOK HOL.I) tokens := by
            simpa [real_fringe,FLAT,MAP,List.append_assoc] using f
          have fx : real_fringe x = MAP (PAIR_MAP TOK HOL.I) pre := by
            simpa [k,pre,MAP,← List.map_take] using congrArg (List.take k) fj
          have fyz : real_fringe y ++ real_fringe z = MAP (PAIR_MAP TOK HOL.I) afterX := by
            simpa [k,afterX,MAP,← List.map_drop] using congrArg (List.drop k) fj
          have fy : real_fringe y = MAP (PAIR_MAP TOK HOL.I) sep := by
            simpa [sep,m,MAP,← List.map_take] using congrArg (List.take m) fyz
          have fz : real_fringe z = MAP (PAIR_MAP TOK HOL.I) last := by
            simpa [last,m,MAP,← List.map_drop] using congrArg (List.drop m) fyz
          have decomp : pre ++ (sep ++ last) = tokens := by simp only [pre,sep,last,afterX,List.take_append_drop]
          have ly := pegSound.rfringe_length_not_nullable _ _ ns y hy vy
          have lz := pegSound.rfringe_length_not_nullable _ _ nc z hz vz
          rw [fy] at ly
          rw [fz] at lz
          simp only [MAP,LENGTH,List.length_map] at ly lz
          have lens := congrArg List.length decomp
          simp only [List.length_append] at lens
          have le : tokens.length ≤ master.length := by rcases bd with h | rfl <;> omega
          have se : ∃ o, peg_eval cmlPEG.cmlPEG (sep ++ (last ++ suffix),sym2peg SEP) (Success (last ++ suffix) [y] o) := by
            rw [← hy]
            apply short
            refine ⟨by change sep.length < master.length; omega,?_,vy,by change ptree_head y ∈ [SEP,C]; simp [hy],fy⟩
            intro n h
            obtain ⟨n',hn,_,hs⟩ := sepNT _ (hy.symm.trans h.1)
            have en : n = n' := by simpa [mkNT] using hn
            subst n'
            rw [hs]
            trivial
          have ce : ∃ o, peg_eval cmlPEG.cmlPEG (last ++ suffix,sym2peg C) (Success suffix [z] o) := by
            rw [← hz]
            exact short z last suffix ⟨by change last.length < master.length; omega,fun n h => ends n (hz.symm.trans h.1) h.2,vz,by change ptree_head z ∈ [SEP,C]; simp [hz],fz⟩
          have ends' : boundary (sep ++ (last ++ suffix)) := by
            intro n hn _
            cases hsep : sep with
            | nil => simp [hsep] at ly
            | cons p ps =>
              obtain ⟨tk,loc⟩ := p
              have hfr : real_fringe y = (TOK tk,loc) :: MAP (PAIR_MAP TOK HOL.I) ps := by simpa [hsep,MAP,PAIR_MAP,HOL.I] using fy
              have hfirst := rfirstSet_nonempty_fringe _ _ _ _ _ ⟨hfr,vy⟩
              rw [hy] at hfirst
              exact (childStop n hn).1 tk hfirst
          obtain ⟨o1,e1⟩ := se
          obtain ⟨o2,e2⟩ := ce
          obtain ⟨c,i,args,eo,hc,ha,hfold⟩ := ih (sizeOf x) (by subst sz; simp_wf; omega) x rfl
            pre (sep ++ (last ++ suffix)) (Or.inl (by omega)) ends' vx hx fx ([y,z]::tail) (.cons (.seq_success e1 e2) rest)
          have hl := vl.1
          subst l
          refine ⟨c,i,args,eo,?_,ha,hfold⟩
          simpa only [← List.append_assoc,show pre ++ sep ++ last = tokens by simpa [List.append_assoc] using decomp] using hc
  obtain ⟨c,i,args,eo,hc,ha,hf⟩ := go _ pt rfl pf sf bound (fun n hn h => (childStop n hn).2 _ (stop h))
    valid head fr [] _ (.nil (.seq_fail1 hfail))
  change mk_linfix (mkNT P) (mkNd (mkNT P) [c]) (FLAT args) = pt at hf
  rw [← hf]
  exact ⟨_,.seq_success hc (.rpt ha)⟩

/- HOL4: (x,y) = (f ## g) p ⇔ ∃x0 y0. p = (x0,y0) ∧ x = f x0 ∧ y = g y0 -/
theorem pmap_EQ {α β γ δ : Type} (f : α → γ) (g : β → δ) :
    ∀ x y p, (x,y) = (PAIR_MAP f g) p ↔ ∃ x0 y0, p = (x0,y0) ∧ x = f x0 ∧ y = g y0 := by rintro x y ⟨a,b⟩; simp [PAIR_MAP]; grind

/- HOL4: ∀l a pt.
     ptPapply0 a (l ++ [pt]) =
     [bindNT0 nPapp [FOLDL (λpcpt bpt. bindNT0 nPConApp [pcpt; bpt]) a l;
                     pt]] -/
theorem ptPapply0_FOLDL {α : Type} :
    ∀ l (a : parsetree α MMLnonT locs) pt,
         ptPapply0 a (l ++ [pt]) =
         [bindNT0 nPapp [FOLDL (fun pcpt bpt => bindNT0 nPConApp [pcpt, bpt]) a l,
                         pt]] := by 
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons x xs ih =>
    intro a pt
    cases xs with
    | nil => rfl
    | cons y ys => exact ih _ _

/- HOL4: FST p = x ⇔ ∃y. p = (x,y) -/
theorem FST_EQ {α β : Type} (p : α × β) :
    ∀ x, Prod.fst p = x ↔ ∃ y, p = (x,y) := by cases p; simp

/- HOL4: FST p ≠ x ⇔ ∃x0 y. p = (x0,y) ∧ x0 ≠ x -/
theorem FST_NEQ {α β : Type} (p : α × β) :
    ∀ x, Prod.fst p ≠ x ↔ ∃ x0 y, p = (x0,y) ∧ x0 ≠ x := by cases p; simp

/- HOL4: (∀y. p ≠ (x,y)) ⇔ ∃x0 y. p = (x0,y) ∧ x0 ≠ x -/
theorem ALL_FST_NEQ {α β : Type} (p : α × β) :
    ∀ x, (∀ y, p ≠ (x,y)) ↔ ∃ x0 y, p = (x0,y) ∧ x0 ≠ x := by cases p; simp

/- HOL4: FST p ∈ s ⇔ ∃tk l. p = (tk,l) ∧ tk ∈ s -/
theorem FST_IN {α β : Type} (p : α × β) (s : set α) :
    Prod.fst p ∈ s ↔ ∃ tk l, p = (tk,l) ∧ tk ∈ s := by cases p; simp

/- HOL4: FST p ∉ s ⇔ ∃tk l. p = (tk,l) ∧ tk ∉ s -/
theorem FST_NOTIN {α β : Type} (p : α × β) (s : set α) :
    Prod.fst p ∉ s ↔ ∃ tk l, p = (tk,l) ∧ tk ∉ s := by cases p; simp

end pegComplete

namespace Aux.M3PartD
set_option linter.unusedSimpArgs false
open HOL tokens gram peg cmlPEG grammar location pegComplete gramProps mlstring tokenUtils NTproperties

abbrev ParsesTree (n : MMLnonT) (pt : mlptree) (pf sf : Input) :=
  ∃ eo, Runs (pnt n) (pf ++ sf) (Success sf [pt] eo)

theorem valid_node_of_fringe {n pt pf} (v : valid_lptree cmlG pt)
    (h : ptree_head pt = NN n) (f : real_fringe pt = MAP (PAIR_MAP TK I) (pf : Input)) :
    ∃ cs, pt = mkNd (mkNT n) cs ∧ FAPPLY cmlG.rules (mkNT n) (cs.map ptree_head) ∧
      (∀ c ∈ cs, valid_lptree cmlG c) := by
  cases pt with
  | Lf pair =>
    obtain ⟨sym,l⟩ := pair
    cases pf with
    | nil => simp [real_fringe,MAP] at f
    | cons p ps =>
      rw [real_fringe] at f
      have eq := (List.cons.inj f).1
      have hs : sym = TK p.1 := congrArg Prod.fst eq
      change sym = NN n at h
      rw [hs] at h
      cases h
  | Nd pair cs =>
    obtain ⟨nt,l⟩ := pair
    have eq := symbol.NT.inj h
    subst nt
    obtain ⟨vl,vp⟩ := v
    rw [valid_locs] at vl
    rw [valid_ptree] at vp
    exact ⟨cs,by rw [vl.1]; rfl,vp.2.1,fun c hc => ⟨vl.2 c hc,vp.2.2 c hc⟩⟩

theorem single_token_complete {n : MMLnonT}
    (rule : ∀ rhs, FAPPLY cmlG.rules (mkNT n) rhs → ∃ t, rhs = [TK t] ∧
      ∀ (l : locs) (sf : Input), ∃ eo, Runs (pnt n) ((t,l)::sf)
        (Success sf (bindNT n (mktokLf (t,l))) eo))
    {pt pf sf} (v : valid_lptree cmlG pt) (h : ptree_head pt = NN n)
    (f : real_fringe pt = MAP (PAIR_MAP TK I) pf) : ParsesTree n pt pf sf := by
  obtain ⟨cs,rfl,hr,_⟩ := valid_node_of_fringe v h f
  obtain ⟨t,hs,run⟩ := rule _ hr
  obtain ⟨c,cs,rfl,hc,ht⟩ := (MAP_EQ_CONS ptree_head _ _ _).mp hs
  obtain ⟨l,rfl⟩ := (ptree_head_eq_tok0 _ _).mp hc
  have hn : cs = [] := List.map_eq_nil_iff.mp ht
  subst cs
  cases pf with
  | nil => simp [mkNd,real_fringe,MAP,FLAT] at f
  | cons p ps =>
    obtain ⟨k,m⟩ := p
    simp [mkNd,real_fringe,MAP,FLAT,PAIR_MAP,I,TK] at f
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := f
    exact run _ _


theorem map_one {e : TypeSym} {sf i v f} (ok : ∃ o, Runs e i (Success sf v o)) :
    ∃ o, Runs (pegf e f) i (Success sf (f v) o) := by
  obtain ⟨o,h⟩ := ok
  exact ⟨_,.seq_success h .empty⟩

theorem choose_first {e : TypeSym} {es sf i v} (ok : ∃ o, Runs e i (Success sf v o)) :
    ∃ o, Runs (choicel (e::es)) i (Success sf v o) := by
  obtain ⟨o,h⟩ := ok
  exact ⟨_,.choice_success1 h⟩

theorem choose_later {e : TypeSym} {es sf i v} (bad : ∃ l err, Runs e i (Failure l err))
    (ok : ∃ o, Runs (choicel es) i (Success sf v o)) :
    ∃ o, Runs (choicel (e::es)) i (Success sf v o) := by
  obtain ⟨l,err,fail⟩ := bad
  obtain ⟨o,h⟩ := ok
  exact ⟨_,.choice_success2 fail h⟩

theorem token_one {p : token → Prop} {f : token × locs → List mlptree} {t l sf} (h : p t) :
    ∃ o, Runs (.tok p f) ((t,l)::sf) (Success sf (f (t,l)) o) :=
  ⟨_,.tok_success h⟩

theorem token_miss {p : token → Prop} {f : token × locs → List mlptree} {t l sf} (h : ¬ p t) :
    ∃ a b, Runs (.tok p f) ((t,l)::sf) (Failure a b) :=
  ⟨_,_,.tok_failureF h⟩

theorem map_miss {e : TypeSym} {f i} (bad : ∃ l err, Runs e i (Failure l err)) :
    ∃ l err, Runs (pegf e f) i (Failure l err) := by
  obtain ⟨l,err,h⟩ := bad
  exact ⟨_,_,.seq_fail1 h⟩

local macro "token_guard" : tactic => `(tactic|
  solve
  | trivial
  | intro heq
    have contra : (109 : Nat) = 100 := congrArg (fun s => ORD (strsub s 0)) (token.AlphaT.inj heq)
    contradiction
  | decide
  | simp_all [destAlphaT,destSymbolT,destLongidT,isTyvarT,isAlphaSym,isInt,isString,isCharT,
      isWordT,destFFIT,IS_SOME,OPTION_BIND,OPTION_GUARD,Function.comp_def,LIST_TO_SET]
  | dsimp at *; simp_all [destAlphaT,destSymbolT,destLongidT,isTyvarT,isAlphaSym,isInt,isString,isCharT,
      isWordT,destFFIT,IS_SOME,OPTION_BIND,OPTION_GUARD,Function.comp_def,LIST_TO_SET,HOL.IN,Membership.mem]
  | grind)

local syntax "token_branch" : tactic
local macro_rules | `(tactic| token_branch) => `(tactic|
  solve
  | apply token_one; token_guard
  | apply map_one; token_branch
  | apply choose_first; token_branch
  | apply choose_later
    · first | apply token_miss; token_guard | apply map_miss; apply token_miss; token_guard
    · token_branch)

theorem complete_nTyvarN {pt pf sf} (v : valid_lptree cmlG pt) (h : ptree_head pt = NN nTyvarN)
    (f : real_fringe pt = MAP (PAIR_MAP TK I) pf) : ParsesTree nTyvarN pt pf sf := by
  apply single_token_complete (n := nTyvarN) _ v h f
  intro rhs hr
  rw [cmlG_applied.2.2.2.1] at hr
  try simp only [UNION,INSERT,EMPTY,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with ⟨a,rfl⟩
  all_goals
    refine ⟨_,rfl,?_⟩
    intro l sf
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.1
      cmlpeg_rules_applied.2.2.2.1]
    token_branch

theorem complete_nUQTyOp {pt pf sf} (v : valid_lptree cmlG pt) (h : ptree_head pt = NN nUQTyOp)
    (f : real_fringe pt = MAP (PAIR_MAP TK I) pf) : ParsesTree nUQTyOp pt pf sf := by
  apply single_token_complete (n := nUQTyOp) _ v h f
  intro rhs hr
  rw [cmlG_applied.2.1] at hr
  try simp only [UNION,INSERT,EMPTY,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with (⟨a,rfl⟩ | ⟨a,rfl⟩)
  all_goals
    refine ⟨_,rfl,?_⟩
    intro l sf
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.1]
    token_branch

theorem complete_nUQConstructorName {pt pf sf} (v : valid_lptree cmlG pt) (h : ptree_head pt = NN nUQConstructorName)
    (f : real_fringe pt = MAP (PAIR_MAP TK I) pf) : ParsesTree nUQConstructorName pt pf sf := by
  apply single_token_complete (n := nUQConstructorName) _ v h f
  intro rhs hr
  rw [cmlG_applied.2.2.1] at hr
  try simp only [UNION,INSERT,EMPTY,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with ⟨a,rfl,ha⟩
  all_goals
    refine ⟨_,rfl,?_⟩
    intro l sf
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.1]
    token_branch

theorem complete_nStructName {pt pf sf} (v : valid_lptree cmlG pt) (h : ptree_head pt = NN nStructName)
    (f : real_fringe pt = MAP (PAIR_MAP TK I) pf) : ParsesTree nStructName pt pf sf := by
  apply single_token_complete (n := nStructName) _ v h f
  intro rhs hr
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  try simp only [UNION,INSERT,EMPTY,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with ⟨a,rfl,ha⟩
  all_goals
    refine ⟨_,rfl,?_⟩
    intro l sf
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    token_branch

theorem complete_nV {pt pf sf} (v : valid_lptree cmlG pt) (h : ptree_head pt = NN nV)
    (f : real_fringe pt = MAP (PAIR_MAP TK I) pf) : ParsesTree nV pt pf sf := by
  apply single_token_complete (n := nV) _ v h f
  intro rhs hr
  rw [cmlG_applied.1] at hr
  try simp only [UNION,INSERT,EMPTY,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with (⟨a,rfl,ha⟩ | ⟨a,rfl,ha⟩)
  all_goals
    refine ⟨_,rfl,?_⟩
    intro l sf
    simp only [nt_rule_run FDOM_cmlPEG_nts.1
      cmlpeg_rules_applied.1]
    token_branch

theorem complete_nCompOps {pt pf sf} (v : valid_lptree cmlG pt) (h : ptree_head pt = NN nCompOps)
    (f : real_fringe pt = MAP (PAIR_MAP TK I) pf) : ParsesTree nCompOps pt pf sf := by
  apply single_token_complete (n := nCompOps) _ v h f
  intro rhs hr
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  try simp only [UNION,INSERT,EMPTY,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with (rfl | rfl)
  all_goals
    refine ⟨_,rfl,?_⟩
    intro l sf
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    token_branch

theorem complete_nRelOps {pt pf sf} (v : valid_lptree cmlG pt) (h : ptree_head pt = NN nRelOps)
    (f : real_fringe pt = MAP (PAIR_MAP TK I) pf) : ParsesTree nRelOps pt pf sf := by
  apply single_token_complete (n := nRelOps) _ v h f
  intro rhs hr
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  try simp only [UNION,INSERT,EMPTY,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with (⟨a,rfl,ha⟩ | rfl)
  all_goals
    refine ⟨_,rfl,?_⟩
    intro l sf
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    token_branch

theorem complete_nListOps {pt pf sf} (v : valid_lptree cmlG pt) (h : ptree_head pt = NN nListOps)
    (f : real_fringe pt = MAP (PAIR_MAP TK I) pf) : ParsesTree nListOps pt pf sf := by
  apply single_token_complete (n := nListOps) _ v h f
  intro rhs hr
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  try simp only [UNION,INSERT,EMPTY,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with ⟨a,rfl,ha⟩
  all_goals
    refine ⟨_,rfl,?_⟩
    intro l sf
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    token_branch

theorem complete_nAddOps {pt pf sf} (v : valid_lptree cmlG pt) (h : ptree_head pt = NN nAddOps)
    (f : real_fringe pt = MAP (PAIR_MAP TK I) pf) : ParsesTree nAddOps pt pf sf := by
  apply single_token_complete (n := nAddOps) _ v h f
  intro rhs hr
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hr
  try simp only [UNION,INSERT,EMPTY,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with ⟨a,rfl,ha⟩
  all_goals
    refine ⟨_,rfl,?_⟩
    intro l sf
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    token_branch

theorem complete_nMultOps {pt pf sf} (v : valid_lptree cmlG pt) (h : ptree_head pt = NN nMultOps)
    (f : real_fringe pt = MAP (PAIR_MAP TK I) pf) : ParsesTree nMultOps pt pf sf := by
  apply single_token_complete (n := nMultOps) _ v h f
  intro rhs hr
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  try simp only [UNION,INSERT,EMPTY,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with (rfl | rfl | rfl | ⟨a,rfl,ha⟩)
  all_goals
    refine ⟨_,rfl,?_⟩
    intro l sf
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    token_branch

theorem complete_nEliteral {pt pf sf} (v : valid_lptree cmlG pt) (h : ptree_head pt = NN nEliteral)
    (f : real_fringe pt = MAP (PAIR_MAP TK I) pf) : ParsesTree nEliteral pt pf sf := by
  apply single_token_complete (n := nEliteral) _ v h f
  intro rhs hr
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  try simp only [UNION,INSERT,EMPTY,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with ((((⟨a,rfl⟩ | ⟨a,rfl⟩) | ⟨a,rfl⟩) | ⟨a,rfl⟩) | ⟨a,rfl⟩)
  all_goals
    refine ⟨_,rfl,?_⟩
    intro l sf
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    token_branch

theorem complete_nOpID {pt pf sf} (v : valid_lptree cmlG pt) (h : ptree_head pt = NN nOpID)
    (f : real_fringe pt = MAP (PAIR_MAP TK I) pf) : ParsesTree nOpID pt pf sf := by
  apply single_token_complete (n := nOpID) _ v h f
  intro rhs hr
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,EMPTY,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with ((((⟨p,a,rfl,ha⟩ | ⟨a,rfl,ha⟩) | ⟨a,rfl,ha⟩) | rfl) | rfl)
  all_goals
    refine ⟨_,rfl,?_⟩
    intro l sf
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    token_branch


structure Constituent (sym : symbol token MMLnonT) where
  tree : mlptree
  word : Input
  valid : valid_lptree cmlG tree
  head : ptree_head tree = sym
  fringe : real_fringe tree = MAP (PAIR_MAP TK I) word

theorem Constituent.terminal (c : Constituent (TK t)) :
    ∃ l, c.word = [(t,l)] ∧ c.tree = Lf (TK t,l) := by
  obtain ⟨l,hl⟩ := (ptree_head_eq_tok0 _ _).mp c.head
  have hf := c.fringe
  rw [hl,real_fringe] at hf
  cases hw : c.word with
  | nil => simp [hw,MAP] at hf
  | cons a as =>
    obtain ⟨k,m⟩ := a
    simp [hw,MAP,PAIR_MAP,I,TK] at hf
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hf
    exact ⟨_,rfl,hl⟩

theorem Constituent.starts (c : Constituent sym) : headOK (firstSet cmlG [sym]) c.word := by
  rintro t l tl h
  simpa only [← c.head] using fringe_first cmlG c.tree t l (MAP (PAIR_MAP TK I) tl)
    ⟨by rw [c.fringe,h]; rfl,c.valid⟩

inductive Children : List (symbol token MMLnonT) → List mlptree → Input → Prop where
  | nil : Children [] [] []
  | cons (c : Constituent sym) : Children syms cs rest →
      Children (sym :: syms) (c.tree :: cs) (c.word ++ rest)

theorem children_of_fringe {cs : List mlptree} {pf : Input} (vs : ∀ c ∈ cs, valid_lptree cmlG c)
    (f : FLAT (MAP real_fringe cs) = MAP (PAIR_MAP TK I) pf) : Children (cs.map ptree_head) cs pf := by
  induction cs generalizing pf with
  | nil =>
    have eq : pf = [] := List.map_eq_nil_iff.mp f.symm
    subst pf
    exact .nil
  | cons c cs ih =>
    let k := (real_fringe c).length
    change real_fringe c ++ FLAT (MAP real_fringe cs) = MAP (PAIR_MAP TK I) pf at f
    have a := congrArg (List.take k) f
    have b := congrArg (List.drop k) f
    simp [k,MAP,← List.map_take] at a
    simp [k,MAP,← List.map_drop] at b
    let piece : Constituent (ptree_head c) := ⟨c,pf.take k,vs c (by simp),rfl,a⟩
    simpa only [piece,k,List.take_append_drop] using Children.cons piece
      (ih (fun p hp => vs p (by simp [hp])) b)

abbrev CompleteWord (n : MMLnonT) (pf : Input) := ∀ (c : Constituent (NN n)), c.word = pf →
    ∀ sf, headOK (stoppers n) sf → ParsesTree n c.tree pf sf

theorem child_production (c : Constituent (NN n)) :
    ∃ cs, c.tree = bindNT0 n cs ∧
      ∃ rhs, FAPPLY cmlG.rules (mkNT n) rhs ∧ Children rhs cs c.word := by
  obtain ⟨cs,eq,hr,hv⟩ := valid_node_of_fringe c.valid c.head c.fringe
  exact ⟨_,eq,_,hr,children_of_fringe hv (by simpa only [eq,mkNd,real_fringe] using c.fringe)⟩


theorem Children.parts1 {s1 cs pf} (h : Children [s1] cs pf) :
    ∃ (c1 : Constituent s1), cs = [c1.tree] ∧
      pf = c1.word := by
  cases h with | cons c1 h => cases h; exact ⟨c1,rfl,by simp [List.append_assoc]⟩

theorem Children.parts2 {s1 s2 cs pf} (h : Children [s1,s2] cs pf) :
    ∃ (c1 : Constituent s1) (c2 : Constituent s2), cs = [c1.tree,c2.tree] ∧
      pf = c1.word ++ c2.word := by
  cases h with | cons c1 h => 
    cases h with | cons c2 h => cases h; exact ⟨c1,c2,rfl,by simp [List.append_assoc]⟩

theorem Children.parts3 {s1 s2 s3 cs pf} (h : Children [s1,s2,s3] cs pf) :
    ∃ (c1 : Constituent s1) (c2 : Constituent s2) (c3 : Constituent s3), cs = [c1.tree,c2.tree,c3.tree] ∧
      pf = c1.word ++ c2.word ++ c3.word := by
  cases h with | cons c1 h => 
    cases h with | cons c2 h => 
      cases h with | cons c3 h => cases h; exact ⟨c1,c2,c3,rfl,by simp [List.append_assoc]⟩

theorem Children.parts4 {s1 s2 s3 s4 cs pf} (h : Children [s1,s2,s3,s4] cs pf) :
    ∃ (c1 : Constituent s1) (c2 : Constituent s2) (c3 : Constituent s3) (c4 : Constituent s4), cs = [c1.tree,c2.tree,c3.tree,c4.tree] ∧
      pf = c1.word ++ c2.word ++ c3.word ++ c4.word := by
  cases h with | cons c1 h => 
    cases h with | cons c2 h => 
      cases h with | cons c3 h => 
        cases h with | cons c4 h => cases h; exact ⟨c1,c2,c3,c4,rfl,by simp [List.append_assoc]⟩

theorem complete_name {n sub : MMLnonT}
    (runSub : ∀ (c : Constituent (NN sub)) sf, ParsesTree sub c.tree c.word sf)
    (wrap : ∀ i sf v, (∃ o, Runs (pnt sub) i (Success sf v o)) →
      ∃ o, Runs (pnt n) i (Success sf (bindNT n v) o))
    (rule : ∀ rhs, FAPPLY cmlG.rules (mkNT n) rhs → rhs = [NN sub] ∨ ∃ t, rhs = [TK t] ∧
      ∀ (l : locs) (sf : Input), ∃ eo, Runs (pnt n) ((t,l)::sf) (Success sf (bindNT n (mktokLf (t,l))) eo))
    (c : Constituent (NN n)) (sf : Input) : ParsesTree n c.tree c.word sf := by
  obtain ⟨cs,tree,rhs,hr,parts⟩ := child_production c
  rcases rule rhs hr with rfl | ⟨tk,rfl,single⟩
  · obtain ⟨a,rfl,word⟩ := parts.parts1
    rw [tree,word]
    exact wrap _ _ _ (runSub a sf)
  · obtain ⟨a,rfl,word⟩ := parts.parts1
    obtain ⟨l,wa,ta⟩ := a.terminal
    rw [tree,word,wa,ta]
    exact single _ _

theorem complete_nTyOp (c : Constituent (NN nTyOp)) (sf : Input) : ParsesTree nTyOp c.tree c.word sf := by
  apply complete_name (sub := nUQTyOp) _ _ _ c sf
  · intro a tail
    exact complete_nUQTyOp a.valid a.head a.fringe
  · intro i rest v ok
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.1]
    exact map_one (choose_first ok)
  · intro rhs h
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.1] at h
    rcases h with h | ⟨p,s,rfl,_⟩
    · exact Or.inl (by simpa [LIST_TO_SET] using h)
    refine Or.inr ⟨_,rfl,?_⟩
    intro l tail
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.1]
    apply map_one
    apply choose_later
    · apply fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact nonnullable_of_missing EndT (by simp [starts_nUQTyOp,UNION,LIST_TO_SET])
      · rintro t loc tl eq; cases eq
        simp [starts_nUQTyOp,UNION,LIST_TO_SET]
    · apply choose_first
      apply token_one
      simp_all [isLongidT,isLongModidT,peg_longV,destLongidT,OPTION_BIND,OPTION_GUARD] <;> grind

theorem complete_nModPath (c : Constituent (NN nModPath)) (sf : Input) : ParsesTree nModPath c.tree c.word sf := by
  apply complete_name (sub := nStructName) _ _ _ c sf
  · intro a tail
    exact complete_nStructName a.valid a.head a.fringe
  · intro i rest v ok
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact map_one (choose_first ok)
  · intro rhs h
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    rcases h with h | ⟨p,s,rfl,ha⟩
    · exact Or.inl (by simpa [LIST_TO_SET] using h)
    refine Or.inr ⟨_,rfl,?_⟩
    intro l tail
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    apply map_one
    apply choose_later
    · apply fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact nonnullable_of_missing EndT (by simp [starts_nStructName,UNION,LIST_TO_SET])
      · rintro t loc tl eq; cases eq
        simp [starts_nStructName,UNION,LIST_TO_SET]
    · apply choose_first
      apply token_one
      simp_all [isLongidT,isLongModidT,peg_longV,destLongidT,OPTION_BIND,OPTION_GUARD] <;> grind

theorem complete_nFQV (c : Constituent (NN nFQV)) (sf : Input) : ParsesTree nFQV c.tree c.word sf := by
  apply complete_name (sub := nV) _ _ _ c sf
  · intro a tail
    exact complete_nV a.valid a.head a.fringe
  · intro i rest v ok
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact choose_first (map_one ok)
  · intro rhs h
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    rcases h with h | ⟨p,s,rfl,ha⟩
    · exact Or.inl (by simpa [LIST_TO_SET] using h)
    refine Or.inr ⟨_,rfl,?_⟩
    intro l tail
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    apply choose_later
    · apply map_miss
      apply fails_outside NTS_in_PEG_exprs.1
      · exact nonnullable_of_missing EndT (by simp [starts_nV,UNION,LIST_TO_SET])
      · rintro t loc tl eq; cases eq
        simp [starts_nV,UNION,LIST_TO_SET]
    · apply choose_first
      apply token_one
      simp_all [isLongidT,isLongModidT,peg_longV,destLongidT,OPTION_BIND,OPTION_GUARD] <;> grind

theorem complete_nConstructorName (c : Constituent (NN nConstructorName)) (sf : Input) : ParsesTree nConstructorName c.tree c.word sf := by
  apply complete_name (sub := nUQConstructorName) _ _ _ c sf
  · intro a tail
    exact complete_nUQConstructorName a.valid a.head a.fringe
  · intro i rest v ok
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact choose_first (map_one ok)
  · intro rhs h
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    rcases h with h | ⟨p,s,rfl,ha⟩
    · exact Or.inl (by simpa [LIST_TO_SET] using h)
    refine Or.inr ⟨_,rfl,?_⟩
    intro l tail
    simp only [nt_rule_run FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    apply choose_later
    · apply map_miss
      apply fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact nonnullable_of_missing EndT (by simp [starts_nUQConstructorName,UNION,LIST_TO_SET])
      · rintro t loc tl eq; cases eq
        simp [starts_nUQConstructorName,UNION,LIST_TO_SET]
    · apply choose_first
      apply token_one
      simp_all [isLongidT,isLongModidT,peg_longV,destLongidT,OPTION_BIND,OPTION_GUARD] <;> grind


abbrev SmallerOrEqual (n : MMLnonT) (master : Input) :=
  ∀ pf : Input, (pf.length < master.length ∨ pf = master) → CompleteWord n pf

theorem optional_separator_complete {n base rhs : MMLnonT} {sep : token} {master : Input}
    (rules : ∀ xs, FAPPLY cmlG.rules (mkNT n) xs →
      xs = [NN base] ∨ xs = [NN base,TK sep,NN rhs])
    (parser : ∀ i r, Runs (pnt n) i r ↔
      Runs (seql [pnt base,«try» (seql [tokeq sep,pnt rhs] I)] (bindNT n)) i r)
    (baseOK : SmallerOrEqual base master)
    (rhsOK : ∀ pf : Input, pf.length < master.length → CompleteWord rhs pf)
    (before : stoppers base sep) (afterBase : ∀ t, stoppers n t → stoppers base t)
    (afterRhs : ∀ t, stoppers n t → stoppers rhs t) (stopSep : ¬ stoppers n sep) :
    CompleteWord n master := by
  rintro c rfl sf stop
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rcases rules r hr with rfl | rfl
  · obtain ⟨a,rfl,word⟩ := parts.parts1
    obtain ⟨oa,ha⟩ := baseOK a.word (Or.inr word.symm) a rfl sf (fun t l tl e => afterBase t (stop t l tl e))
    have miss : ∃ l err, Runs (seql [tokeq sep,pnt rhs] I) sf (Failure l err) := by
      cases sf with
      | nil => exact ⟨_,_,.seq_fail1 (.seq_fail1 .tok_failureEOF)⟩
      | cons hd tl =>
        obtain ⟨t,l⟩ := hd
        exact ⟨_,_,first_tok_fail (fun eq => stopSep (eq ▸ stop t l tl rfl))⟩
    obtain ⟨fl,fe,fail⟩ := miss
    rw [tree,word]
    exact ⟨_,(parser _ _).2 (seq2_ok.mpr ⟨_,_,[],_,_,ha,
      .choice_success2 fail (.choice_success1 .empty),rfl,rfl⟩)⟩
  · obtain ⟨a,k,b,rfl,word⟩ := parts.parts3
    obtain ⟨l,wk,tk⟩ := k.terminal
    rw [wk] at word
    have ltA : a.word.length < c.word.length := by rw [word]; simp <;> omega
    have ltB : b.word.length < c.word.length := by rw [word]; simp <;> omega
    obtain ⟨oa,ha⟩ := baseOK _ (Or.inl ltA) a rfl ((sep,l)::(b.word ++ sf))
      (fun _ _ _ e => by cases e; exact before)
    obtain ⟨ob,hb⟩ := rhsOK _ ltB b rfl sf (fun t l tl e => afterRhs t (stop t l tl e))
    rw [tree,word,tk]
    refine ⟨_,(parser _ _).2 (seq2_ok.mpr ⟨_,[a.tree],_,oa,_,?_,.choice_success1
      (seq2_ok.mpr ⟨_,_,_,_,_,tok_ok.mpr ⟨l,rfl,rfl,rfl⟩,hb,rfl,rfl⟩),rfl,rfl⟩)⟩
    simpa [List.append_assoc] using ha

theorem typelist2_complete {master : Input} (ty : ∀ pf : Input, pf.length < master.length → CompleteWord nType pf)
    (tail : ∀ pf : Input, pf.length < master.length → CompleteWord nTypeList1 pf) : CompleteWord nTypeList2 master := by
  rintro c rfl sf stop
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.1] at hr
  obtain rfl : r = [NN nType,TK CommaT,NN nTypeList1] := by simpa [LIST_TO_SET] using hr
  obtain ⟨a,k,b,rfl,word⟩ := parts.parts3
  obtain ⟨l,wk,tk⟩ := k.terminal
  rw [wk] at word
  have ltA : a.word.length < c.word.length := by rw [word]; simp <;> omega
  have ltB : b.word.length < c.word.length := by rw [word]; simp <;> omega
  obtain ⟨oa,ha⟩ := ty _ ltA a rfl ((CommaT,l)::(b.word++sf))
    (by rintro t loc tl h; cases h; simp [stoppers,DIFF,UNIV,UNION,LIST_TO_SET,starts_nTyOp])
  obtain ⟨ob,hb⟩ := tail _ ltB b rfl sf stop
  rw [tree,word,tk]
  refine ⟨_,rule_nTypeList2.mpr (seq3_ok.mpr ⟨_,_,[a.tree],_,_,oa,_,_,?_,tok_ok.mpr ⟨l,rfl,rfl,rfl⟩,hb,rfl,rfl⟩)⟩
  simpa [List.append_assoc] using ha


theorem Constituent.word_nonempty (c : Constituent (NN n)) (hn : ¬ nullableNT cmlG (mkNT n)) : c.word ≠ [] := by
  have pos := pegSound.rfringe_length_not_nullable _ _ hn c.tree c.head c.valid
  intro h
  simp [c.fringe,h,LENGTH,MAP] at pos

local macro "type_boundary" : tactic => `(tactic|
  (simp [stoppers,DIFF,UNIV,UNION,LIST_TO_SET,starts_nTyOp] <;> grind))

theorem tbase_complete {pf : Input}
    (ty : ∀ w : Input, w.length < pf.length → CompleteWord nType w)
    (ls : ∀ w : Input, w.length < pf.length → CompleteWord nTypeList2 w) : CompleteWord nTbase pf := by
  rintro c rfl sf _
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with (((⟨s,rfl⟩ | rfl) | rfl) | rfl)
  · obtain ⟨a,rfl,word⟩ := parts.parts1
    obtain ⟨l,wa,ta⟩ := a.terminal
    rw [tree,word,wa,ta]
    exact ⟨_,rule_nTbase.mpr (.choice_success2 (first_tok_fail (by intro e; cases e))
      (.choice_success2 (first_tok_fail (by intro e; cases e)) (.choice_success1 (.tok_success trivial))))⟩
  · obtain ⟨a,rfl,word⟩ := parts.parts1
    obtain ⟨o,run⟩ := complete_nTyOp a sf
    have hn := a.word_nonempty (nonnullable_of_missing EndT (by simp [starts_nTyOp,UNION]))
    cases wa : a.word with
    | nil => contradiction
    | cons hd tail =>
      obtain ⟨t,l⟩ := hd
      have h := a.starts t l tail wa
      rw [starts_nTyOp] at h
      have ne : LparT ≠ t := by rcases h with ((⟨s,rfl⟩ | ⟨s,rfl⟩) | ⟨p,s,rfl⟩) <;> intro e <;> cases e
      have nv : ¬ isTyvarT t := by rcases h with ((⟨s,rfl⟩ | ⟨s,rfl⟩) | ⟨p,s,rfl⟩) <;> simp [isTyvarT]
      rw [wa] at run
      rw [tree,word,wa]
      exact ⟨_,rule_nTbase.mpr (.choice_success2 (first_tok_fail ne) (.choice_success2 (first_tok_fail ne)
        (.choice_success2 (.tok_failureF nv) (.choice_success1 (.seq_success run .empty)))))⟩
  · obtain ⟨lp,a,rp,b,rfl,word⟩ := parts.parts4
    obtain ⟨ll,wl,tl⟩ := lp.terminal
    obtain ⟨rl,wr,tr⟩ := rp.terminal
    rw [wl,wr] at word
    obtain ⟨o,run⟩ := ls a.word (by rw [word]; simp <;> omega) a rfl ((RparT,rl)::(b.word ++ sf))
      (by rintro t l tail eq; cases eq; type_boundary)
    obtain ⟨ob,rb⟩ := complete_nTyOp b sf
    obtain ⟨m,k,x,y,z,ox,oy,oz,tyRun,comma,last,eq⟩ := seq3_ok.mp (rule_nTypeList2.mp run)
    obtain ⟨cl,rfl,_,_⟩ := tok_ok.mp comma
    rw [tree,word,tl,tr]
    simp only [ParsesTree,List.append_assoc,List.cons_append,List.nil_append]
    exact ⟨_,rule_nTbase.mpr (.choice_success2
      (.seq_fail1 (.seq_fail2 (.tok_success rfl) (.seq_fail2 tyRun (.seq_fail1 (.tok_failureF (by intro e; cases e))))))
      (.choice_success1 (seq4_ok.mpr ⟨_,_,_,_,_,_,_,_,_,_,_,tok_ok.mpr ⟨ll,rfl,rfl,rfl⟩,run,
        tok_ok.mpr ⟨rl,rfl,rfl,rfl⟩,rb,rfl,rfl⟩)))⟩
  · obtain ⟨lp,a,rp,rfl,word⟩ := parts.parts3
    obtain ⟨ll,wl,tl⟩ := lp.terminal
    obtain ⟨rl,wr,tr⟩ := rp.terminal
    rw [wl,wr] at word
    obtain ⟨o,run⟩ := ty a.word (by rw [word]; simp <;> omega) a rfl ((RparT,rl)::sf)
      (by rintro t l tail eq; cases eq; type_boundary)
    rw [tree,word,tl,tr]
    simp only [ParsesTree,List.append_assoc,List.cons_append,List.nil_append]
    exact ⟨_,rule_nTbase.mpr (.choice_success1 (seq3_ok.mpr ⟨_,_,_,_,_,_,_,_,tok_ok.mpr ⟨ll,rfl,rfl,rfl⟩,
      run,tok_ok.mpr ⟨rl,rfl,rfl,rfl⟩,rfl,rfl⟩))⟩


theorem dtype_word_complete {master : Input} (base : SmallerOrEqual nTbase master) : CompleteWord nDType master := by
  rintro c rfl sf stop
  have na : ¬ nullableNT cmlG (mkNT nTyOp) := nonnullable_of_missing EndT (by simp [starts_nTyOp,UNION])
  obtain ⟨fl,fe,fail⟩ := fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 na sf
    (fun t l tl eq => (stop t l tl eq).2)
  obtain ⟨root,i,args,eo,err,hc,ha,hfold⟩ := parse_application_spine nDType nTbase nTyOp c.word
    (by intro xs h; rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
        simpa [LIST_TO_SET,or_comm] using h)
    (nonnullable_of_missing EndT (by simp [starts_nDType,starts_nTbase,starts_nTyOp,UNION,LIST_TO_SET,NN])) na
    (fun pt w tail bd v h f => base w bd ⟨pt,w,v,h,f⟩ rfl tail (fun _ _ _ _ => trivial))
    (fun pt w tail _ v h f => complete_nTyOp ⟨pt,w,v,h,f⟩ tail)
    c.tree c.word sf (Or.inr rfl) c.valid c.head c.fringe fl fe fail
  exact finish_application FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc ha hfold

theorem type_words_complete (sz : Nat) : ∀ w : Input, w.length = sz →
    CompleteWord nTbase w ∧ CompleteWord nDType w ∧ CompleteWord nPType w ∧
    CompleteWord nType w ∧ CompleteWord nTypeList1 w ∧ CompleteWord nTypeList2 w := by
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
    rintro w rfl
    have small := fun (p : Input) (lt : p.length < w.length) => ih _ lt p rfl
    have lift {n} (prev : ∀ p : Input, p.length < w.length → CompleteWord n p) (same : CompleteWord n w) :
        SmallerOrEqual n w := by rintro p (lt|rfl); exact prev p lt; exact same
    have base := tbase_complete (fun p lt => (small p lt).2.2.2.1) (fun p lt => (small p lt).2.2.2.2.2)
    have dtype := dtype_word_complete (lift (fun p lt => (small p lt).1) base)
    have prod : CompleteWord nPType w := by
      apply optional_separator_complete (base := nDType) (rhs := nPType) (sep := StarT) ?_
        (fun _ _ => rule_nPType) (lift (fun p lt => (small p lt).2.1) dtype) (fun p lt => (small p lt).2.2.1) ?_ ?_ ?_ ?_
      · intro xs h
        rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
        simpa [LIST_TO_SET,or_comm] using h
      all_goals type_boundary
    have ty : CompleteWord nType w := by
      apply optional_separator_complete (base := nPType) (rhs := nType) (sep := ArrowT) ?_
        (fun _ _ => rule_nType) (lift (fun p lt => (small p lt).2.2.1) prod) (fun p lt => (small p lt).2.2.2.1) ?_ ?_ ?_ ?_
      · intro xs h
        rw [cmlG_applied.2.2.2.2.2.2.2.2.2.1] at h
        simpa [LIST_TO_SET] using h
      all_goals type_boundary
    have ls : CompleteWord nTypeList1 w := by
      apply optional_separator_complete (base := nType) (rhs := nTypeList1) (sep := CommaT) ?_
        (fun _ _ => rule_nTypeList1) (lift (fun p lt => (small p lt).2.2.2.1) ty) (fun p lt => (small p lt).2.2.2.2.1) ?_ ?_ ?_ ?_
      · intro xs h
        rw [cmlG_applied.2.2.2.2.2.2.1] at h
        simpa [LIST_TO_SET] using h
      all_goals type_boundary
    exact ⟨base,dtype,prod,ty,ls,typelist2_complete (fun p lt => (small p lt).2.2.2.1)
      (fun p lt => (small p lt).2.2.2.2.1)⟩

end Aux.M3PartD

namespace pegComplete
open HOL tokens mlstring gram gramProps peg cmlPEG grammar location NTproperties

end pegComplete

namespace Aux.M3PartD
open HOL tokens gram peg cmlPEG grammar location pegComplete gramProps mlstring tokenUtils NTproperties
set_option linter.unusedSimpArgs false

abbrev Parsed (e : TypeSym) (i j : Input) (v : List mlptree) := ∃ o, Runs e i (Success j v o)
abbrev Failed (e : TypeSym) (i : Input) := ∃ l err, Runs e i (Failure l err)

theorem sequence_head {e es f i m j a b} (h : Parsed e i m a) (tail : Parsed (seql es I) m j b) :
    Parsed (seql (e::es) f) i j (f (a ++ b)) := by
  obtain ⟨oa,ha⟩ := h
  obtain ⟨ob,hb⟩ := tail
  exact ⟨ob,seq_cons_ok.mpr ⟨_,_,_,_,ha,hb,rfl⟩⟩

theorem sequence_end {f i} : Parsed (seql [] f) i i (f []) :=
  ⟨none,seq_nil_ok.mpr ⟨rfl,rfl,rfl⟩⟩

theorem sequence_miss {e es f i} (bad : Failed e i) : Failed (seql (e::es) f) i := by
  obtain ⟨l,err,h⟩ := bad
  exact ⟨_,_,.seq_fail1 (.seq_fail1 h)⟩

theorem token_miss_on {t i} (outside : headOK (fun k => k ≠ t) i) : Failed (tokeq t) i := by
  cases i with
  | nil => exact ⟨_,_,.tok_failureEOF⟩
  | cons a tl =>
    obtain ⟨k,l⟩ := a
    exact token_miss (Ne.symm (outside k l tl rfl))

theorem skip_optional {e i} (bad : Failed e i) : Parsed («try» e) i i [] :=
  choose_later bad (choose_first ⟨_,.empty⟩)

theorem take_optional {e i j v} (ok : Parsed e i j v) : Parsed («try» e) i j v :=
  choose_first ok

theorem headOK_cons_of {P : token → Prop} {t l tl} (h : P t) : headOK P ((t,l)::tl) :=
  fun _ _ _ eq => by cases eq; exact h

theorem headOK_of_constituent {P : token → Prop} {n} (c : Constituent (NN n)) {rest}
    (first : ∀ t, firstSet cmlG [NN n] t → P t) (empty : c.word = [] → headOK P rest) :
    headOK P (c.word ++ rest) := by
  cases hw : c.word with
  | nil => exact empty hw
  | cons a tl =>
    obtain ⟨t,l⟩ := a
    exact headOK_cons_of (first t (c.starts t l tl hw))

theorem headOK_weaken {P Q : token → Prop} {i} (h : headOK P i) (imp : ∀ t, P t → Q t) : headOK Q i :=
  fun t l tl eq => imp t (h t l tl eq)

theorem terminal_parse (c : Constituent (TK t)) (sf : Input) :
    Parsed (tokeq t) (c.word ++ sf) sf [c.tree] := by
  obtain ⟨l,w,h⟩ := c.terminal
  rw [w,h]
  exact ⟨_,.tok_success rfl⟩

theorem eval_node {n : MMLnonT} {rhs : TypeSym}
    (hd : FDOM cmlPEG.cmlPEG.rules (mkNT n))
    (he : @FAPPLY _ _ ⟨cmlPEG.cmlPEG.start⟩ cmlPEG.cmlPEG.rules (mkNT n) = rhs)
    {i j v} (run : Parsed rhs i j v) : Parsed (pnt n) i j v := by
  obtain ⟨o,h⟩ := run
  exact ⟨o,(nt_rule_run hd he).mpr h⟩


theorem infix_word {parent base : MMLnonT} {sep : symbol token MMLnonT} {master : Input}
    (rules : ∀ xs, FAPPLY cmlG.rules (mkNT parent) xs →
      xs = [NN base] ∨ xs = [NN parent,sep,NN base])
    (child : ∀ (a : Constituent (NN base)), a.word.length ≤ master.length → ∀ sf,
      headOK (stoppers base) sf → Parsed (pnt base) (a.word ++ sf) sf [a.tree])
    (separator : ∀ (a : Constituent sep) sf, Parsed (sym2peg sep) (a.word ++ sf) sf [a.tree])
    (separatorStop : ∀ (a : Constituent sep) sf, headOK (stoppers base) (a.word ++ sf))
    (lastStop : ∀ t, stoppers parent t → stoppers base t)
    (finish : ∀ sf, headOK (stoppers parent) sf → Failed (sym2peg sep) sf)
    (c : Constituent (NN parent)) (hw : c.word = master) (sf : Input) (hs : headOK (stoppers parent) sf) :
    Parsed (peg_linfix (mkNT parent) (pnt base) (sym2peg sep)) (master ++ sf) sf [c.tree] := by
  let pair : TypeSym := .seq (sym2peg sep) (pnt base) (· ++ ·)
  have spine (sz : Nat) (a : Constituent (NN parent)) (ht : sizeOf a.tree = sz)
      (bound : a.word.length ≤ master.length) (rest : Input) (stop : headOK (stoppers base) rest)
      (tail err) (repeatRun : peg_eval_list cmlPEG.cmlPEG (rest,pair) (sf,tail,err)) :
      ∃ first mid args eo, Runs (pnt base) (a.word ++ rest) (Success mid [first] eo) ∧
        peg_eval_list cmlPEG.cmlPEG (mid,pair) (sf,args,err) ∧
        mk_linfix (mkNT parent) (bindNT0 parent [first]) (FLAT args) =
        mk_linfix (mkNT parent) a.tree (FLAT tail) := by
    induction sz using Nat.strongRecOn generalizing a rest tail with
    | ind sz ih =>
      obtain ⟨cs,tree,r,hr,parts⟩ := child_production a
      rcases rules r hr with rfl | rfl
      · obtain ⟨b,rfl,word⟩ := parts.parts1
        rw [word] at bound ⊢
        obtain ⟨o,ok⟩ := child b bound rest stop
        exact ⟨_,_,_,_,ok,repeatRun,by rw [tree]⟩
      · obtain ⟨l,k,b,rfl,word⟩ := parts.parts3
        rw [word,List.length_append,List.length_append] at bound
        obtain ⟨ok,rk⟩ := separator k (b.word ++ rest)
        obtain ⟨ob,rb⟩ := child b (by omega) rest stop
        have rank : sizeOf l.tree < sz := by rw [← ht,tree]; simp [bindNT0,mkNd]; omega
        obtain ⟨first,mid,args,eo,run,rep,eq⟩ := ih _ rank l rfl (by omega) (k.word ++ (b.word ++ rest))
          (separatorStop k _) ([k.tree,b.tree]::tail) (.cons (.seq_success rk rb) repeatRun)
        exact ⟨_,_,_,_,by simpa only [word,List.append_assoc] using run,rep,by simpa only [tree] using eq⟩
  obtain ⟨fl,fe,bad⟩ := finish sf hs
  obtain ⟨first,mid,args,eo,run,rep,eq⟩ := spine _ c rfl (by simp [hw]) sf
    (headOK_weaken hs lastStop) [] _ (.nil (.seq_fail1 bad))
  rw [hw] at run
  change mk_linfix (mkNT parent) (bindNT0 parent [first]) (FLAT args) = c.tree at eq
  rw [← eq]
  exact ⟨_,.seq_success run (.rpt rep)⟩

theorem complete_nTyVarList (c : Constituent (NN nTyVarList)) (sf) (hs : headOK (stoppers nTyVarList) sf) :
    ParsesTree nTyVarList c.tree c.word sf := by
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.1
  apply infix_word (sep := TK CommaT) (base := nTyvarN) ?_ ?_ ?_ ?_ ?_ ?_ c rfl sf hs
  · intro xs h
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.1] at h
    simpa [LIST_TO_SET] using h
  · intro a _ rest _
    exact complete_nTyvarN a.valid a.head a.fringe
  · exact terminal_parse
  · exact fun _ _ _ _ _ _ => True.intro
  · exact fun _ _ => True.intro
  · intro rest stop
    apply token_miss_on
    refine headOK_weaken stop ?_
    simp [stoppers,LIST_TO_SET]


abbrev Earlier (n : MMLnonT) (word : Input) :=
  ∀ {m : MMLnonT} (a : Constituent (NN m)),
    (a.word.length < word.length ∨ a.word.length = word.length ∧ RANK m < RANK n) →
    ∀ sf, headOK (stoppers m) sf → ParsesTree m a.tree a.word sf

abbrev UnderInduction (n : MMLnonT) := ∀ (c : Constituent (NN n)), Earlier n c.word →
  ∀ sf, headOK (stoppers n) sf → ParsesTree n c.tree c.word sf

theorem headOK_terminal {P : token → Prop} (c : Constituent (TK t)) (sf : Input) (ok : P t) :
    headOK P (c.word ++ sf) := by
  obtain ⟨l,w,_⟩ := c.terminal
  rw [w]
  exact headOK_cons_of ok

theorem terminal_guard {t} (c : Constituent (TK t)) (sf : Input) (p : token → Prop) (f : List mlptree → List mlptree)
    (ok : p t) : Parsed (.tok p (f ∘ mktokLf)) (c.word ++ sf) sf (f [c.tree]) := by
  obtain ⟨l,w,h⟩ := c.terminal
  rw [w,h]
  exact ⟨_,.tok_success ok⟩

theorem terminal_raw {t} (c : Constituent (TK t)) (sf : Input) (p : token → Prop)
    (ok : p t) : Parsed (.tok p mktokLf) (c.word ++ sf) sf [c.tree] :=
  terminal_guard c sf p I ok

theorem guard_miss {p : token → Prop} {f : token × locs → List mlptree} {i}
    (outside : headOK (fun k => ¬ p k) i) : Failed (.tok p f) i := by
  cases i with
  | nil => exact ⟨_,_,.tok_failureEOF⟩
  | cons a tl => exact token_miss (outside a.1 a.2 tl rfl)


theorem terminal_word_nonempty (c : Constituent (TK t)) : c.word ≠ [] := by
  obtain ⟨l,w,_⟩ := c.terminal
  simp [w]

theorem terminal_pos (c : Constituent (TK t)) : 0 < c.word.length := List.length_pos_iff.mpr (terminal_word_nonempty c)

theorem cons_not_prefix : ¬ validPrefixSym (explode (mlit "::")) := by
  rw [mlit,explode_implode,validPrefixSym]
  change ¬ (_ = _ ∨ (_ = _ ∧ True) ∨ (_ = _ ∧ True))
  decide

local macro "child_decreases " word:Lean.Parser.Tactic.rwRule : tactic => `(tactic|
  (rw [$word]
   first
   | exact Or.inr ⟨rfl,by decide⟩
   | apply Or.inl; simp only [List.length_append]; omega
   | simp only [List.length_append,RANK,mkNT,NT_rank]; omega))

local macro "grammar_boundary" : tactic => `(tactic|
  first
  | solve | trivial | simp [stoppers,UNIV,DELETE,DIFF,UNION,LIST_TO_SET,INSERT,EMPTY,nestoppers] <;> grind only
  | solve
    | simp [stoppers,UNIV,DELETE,DIFF,UNION,LIST_TO_SET,INSERT,EMPTY,nestoppers,
      starts_nTyvarN,
      starts_nStructName,
      starts_nUQTyOp,
      starts_nTyOp,
      starts_nPTbase,
      starts_nTbaseList,
      starts_nTyVarList,
      starts_nModPath,
      starts_nLetDec,
      starts_nLetDecs,
      starts_nTypeDec,
      starts_nTypeAbbrevDec,
      starts_nStructure,
      starts_nDecl,
      starts_nDecls,
      starts_nMultOps,
      starts_nRelOps,
      starts_nAddOps,
      starts_nCompOps,
      starts_nListOps,
      starts_nSpecLine,
      starts_nSpecLineList,
      starts_nV,
      starts_nFQV,
      starts_nUQConstructorName,
      starts_nConstructorName,
      starts_nEtuple,
      starts_nEliteral,
      starts_nEbase,
      starts_nEapp,
      starts_nEmult,
      starts_nEadd,
      starts_nElistop,
      starts_nErel,
      starts_nEcomp,
      starts_nEbefore,
      starts_nEtyped,
      starts_nElogicAND,
      starts_nElogicOR,
      starts_nEhandle,
      starts_nE,
      starts_nTopLevelDecs,
      starts_nNonETopLevelDecs,
      starts_nEseq,
      starts_nElist1,
      starts_nElist2,
      starts_nPtuple,
      starts_nPbase,
      starts_nPConApp,
      starts_nPapp,
      starts_nPcons,
      starts_nPas,
      starts_nPattern,
      starts_nPatternList,
      starts_nPbaseList1,
      starts_nPEsfx,
      starts_nTbase,
      starts_nDType,cons_not_prefix,first_nil,isInt,isString,isCharT,isWordT,isTyvarT,isAlphaSym,IS_SOME,destFFIT]
      <;> grind only [validSym_incompatibility])

local macro "grammar_nonnullable" : tactic => `(tactic|
  (apply nonnullable_of_missing EndT; grammar_boundary))


theorem sequence_miss_after {e e' es f i m v} (ok : Parsed e i m v) (miss : Failed e' m) :
    Failed (seql (e::e'::es) f) i := by
  obtain ⟨o,ha⟩ := ok
  obtain ⟨l,err,hb⟩ := miss
  exact ⟨_,_,.seq_fail1 (.seq_fail2 ha (.seq_fail1 hb))⟩

theorem Children.parts0 {cs pf} (h : Children [] cs pf) : cs = [] ∧ pf = [] := by cases h; exact ⟨rfl,rfl⟩


theorem Children.parts5 {s1 s2 s3 s4 s5 cs pf} (h : Children [s1,s2,s3,s4,s5] cs pf) :
    ∃ (c1 : Constituent s1) (c2 : Constituent s2) (c3 : Constituent s3) (c4 : Constituent s4) (c5 : Constituent s5), cs = [c1.tree,c2.tree,c3.tree,c4.tree,c5.tree] ∧
      pf = c1.word ++ c2.word ++ c3.word ++ c4.word ++ c5.word := by
  cases h with | cons c1 h => cases h with | cons c2 h => cases h with | cons c3 h => cases h with | cons c4 h => cases h with | cons c5 h => cases h; exact ⟨c1,c2,c3,c4,c5,rfl,by simp [List.append_assoc]⟩

theorem Children.parts6 {s1 s2 s3 s4 s5 s6 cs pf} (h : Children [s1,s2,s3,s4,s5,s6] cs pf) :
    ∃ (c1 : Constituent s1) (c2 : Constituent s2) (c3 : Constituent s3) (c4 : Constituent s4) (c5 : Constituent s5) (c6 : Constituent s6), cs = [c1.tree,c2.tree,c3.tree,c4.tree,c5.tree,c6.tree] ∧
      pf = c1.word ++ c2.word ++ c3.word ++ c4.word ++ c5.word ++ c6.word := by
  cases h with | cons c1 h => cases h with | cons c2 h => cases h with | cons c3 h => cases h with | cons c4 h => cases h with | cons c5 h => cases h with | cons c6 h => cases h; exact ⟨c1,c2,c3,c4,c5,c6,rfl,by simp [List.append_assoc]⟩

theorem Children.parts7 {s1 s2 s3 s4 s5 s6 s7 cs pf} (h : Children [s1,s2,s3,s4,s5,s6,s7] cs pf) :
    ∃ (c1 : Constituent s1) (c2 : Constituent s2) (c3 : Constituent s3) (c4 : Constituent s4) (c5 : Constituent s5) (c6 : Constituent s6) (c7 : Constituent s7), cs = [c1.tree,c2.tree,c3.tree,c4.tree,c5.tree,c6.tree,c7.tree] ∧
      pf = c1.word ++ c2.word ++ c3.word ++ c4.word ++ c5.word ++ c6.word ++ c7.word := by
  cases h with | cons c1 h => cases h with | cons c2 h => cases h with | cons c3 h => cases h with | cons c4 h => cases h with | cons c5 h => cases h with | cons c6 h => cases h with | cons c7 h => cases h; exact ⟨c1,c2,c3,c4,c5,c6,c7,rfl,by simp [List.append_assoc]⟩


theorem keyword_facts :
    ¬ isUpper (strsub (mlit "before") 0) ∧
    mlit "before" ≠ mlit "o" ∧
    mlit "before" ≠ mlit "div" ∧
    mlit "before" ≠ mlit "mod" ∧
    ¬ isUpper (strsub (mlit "o") 0) ∧
    mlit "o" ≠ mlit "before" ∧
    mlit "o" ≠ mlit "div" ∧
    mlit "o" ≠ mlit "mod" ∧
    ¬ isUpper (strsub (mlit "div") 0) ∧
    mlit "div" ≠ mlit "before" ∧
    mlit "div" ≠ mlit "o" ∧
    mlit "div" ≠ mlit "mod" ∧
    ¬ isUpper (strsub (mlit "mod") 0) ∧
    mlit "mod" ≠ mlit "before" ∧
    mlit "mod" ≠ mlit "o" ∧
    mlit "mod" ≠ mlit "div" := by
  repeat' apply And.intro
  all_goals first
    | change ¬ (65 ≤ _ ∧ _ ≤ 90); decide
    | intro h; have bad := congrArg (fun s => ORD (strsub s 0)) h; contradiction

theorem assign_ops : ¬ validPrefixSym (explode (mlit ":=")) ∧ ¬ validMultSym (explode (mlit ":=")) ∧
    ¬ validAddSym (explode (mlit ":=")) ∧ ¬ validRelSym (explode (mlit ":=")) ∧ ¬ validListSym (explode (mlit ":=")) := by
  rw [mlit,explode_implode]
  change ¬ validPrefixSym [CHR 58,CHR 61] ∧ ¬ validMultSym [CHR 58,CHR 61] ∧ ¬ validAddSym [CHR 58,CHR 61] ∧
    ¬ validRelSym [CHR 58,CHR 61] ∧ ¬ validListSym [CHR 58,CHR 61]
  simp only [validPrefixSym,validMultSym,validAddSym,validRelSym,validListSym,show lit ":=" = [CHR 58,CHR 61] from rfl,
    show lit "~" = [CHR 126] from rfl,
    show lit "!" = [CHR 33] from rfl,
    show lit "?" = [CHR 63] from rfl,
    show lit "/" = [CHR 47] from rfl,
    show lit "*" = [CHR 42] from rfl,
    show lit "%" = [CHR 37] from rfl,
    show lit "&" = [CHR 38] from rfl,
    show lit "" = [] from rfl,
    show lit "<" = [CHR 60] from rfl,
    show lit ">" = [CHR 62] from rfl,
    show lit "=" = [CHR 61] from rfl,
    show lit "@" = [CHR 64] from rfl,
    show lit ":" = [CHR 58] from rfl,isPREFIX,HD,LENGTH,IN,INSERT,EMPTY]
  decide

theorem boundary_nListOps : ∀ t, firstSet cmlG [NN nListOps] t → stoppers nEadd t := by
  intro t h
  rw [starts_nListOps] at h
  try simp only [UNION,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ⟨s,rfl,h⟩
  all_goals try have incompat := validSym_incompatibility (explode s)
  all_goals have assign := assign_ops
  all_goals simp [stoppers,DIFF,UNIV,UNION,INSERT,LIST_TO_SET,starts_nMultOps,starts_nRelOps,starts_nListOps,starts_nAddOps,
    starts_nEbase,starts_nFQV,starts_nV,starts_nEliteral,starts_nConstructorName]
  all_goals try grind only
  all_goals have keywords := keyword_facts
  all_goals grind only

theorem boundary_nRelOps : ∀ t, firstSet cmlG [NN nRelOps] t → stoppers nElistop t := by
  intro t h
  rw [starts_nRelOps] at h
  try simp only [INSERT,UNION,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | ⟨s,rfl,h⟩
  all_goals try have incompat := validSym_incompatibility (explode s)
  all_goals have assign := assign_ops
  all_goals simp [stoppers,DIFF,UNIV,UNION,INSERT,LIST_TO_SET,starts_nMultOps,starts_nRelOps,starts_nListOps,starts_nAddOps,
    starts_nEbase,starts_nFQV,starts_nV,starts_nEliteral,starts_nConstructorName]
  all_goals try grind only
  all_goals have keywords := keyword_facts
  all_goals grind only

theorem boundary_nAddOps : ∀ t, firstSet cmlG [NN nAddOps] t → stoppers nEmult t := by
  intro t h
  rw [starts_nAddOps] at h
  try simp only [UNION,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ⟨s,rfl,h⟩
  all_goals try have incompat := validSym_incompatibility (explode s)
  all_goals have assign := assign_ops
  all_goals simp [stoppers,DIFF,UNIV,UNION,INSERT,LIST_TO_SET,starts_nMultOps,starts_nRelOps,starts_nListOps,starts_nAddOps,
    starts_nEbase,starts_nFQV,starts_nV,starts_nEliteral,starts_nConstructorName]
  all_goals try grind only
  all_goals have keywords := keyword_facts
  all_goals grind only

theorem boundary_nMultOps : ∀ t, firstSet cmlG [NN nMultOps] t → stoppers nEapp t := by
  intro t h
  rw [starts_nMultOps] at h
  try simp only [UNION,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ((rfl | rfl | rfl) | ⟨s,rfl,h⟩)
  all_goals try have incompat := validSym_incompatibility (explode s)
  all_goals have assign := assign_ops
  all_goals simp [stoppers,DIFF,UNIV,UNION,INSERT,LIST_TO_SET,starts_nMultOps,starts_nRelOps,starts_nListOps,starts_nAddOps,
    starts_nEbase,starts_nFQV,starts_nV,starts_nEliteral,starts_nConstructorName]
  all_goals try grind only
  all_goals have keywords := keyword_facts
  all_goals grind only

theorem boundary_nCompOps : ∀ t, firstSet cmlG [NN nCompOps] t → stoppers nErel t := by
  intro t h
  rw [starts_nCompOps] at h
  try simp only [UNION,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl | rfl)
  all_goals try have incompat := validSym_incompatibility (explode s)
  all_goals have assign := assign_ops
  all_goals simp [stoppers,DIFF,UNIV,UNION,INSERT,LIST_TO_SET,starts_nMultOps,starts_nRelOps,starts_nListOps,starts_nAddOps,
    starts_nEbase,starts_nFQV,starts_nV,starts_nEliteral,starts_nConstructorName]
  all_goals try grind only
  all_goals have keywords := keyword_facts
  all_goals grind only

theorem step_nTypeAbbrevDec : UnderInduction nTypeAbbrevDec := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl
  · obtain ⟨a1,a2,a3,a4,rfl,word⟩ := parts.parts4
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have run1 := ih (m := nTypeName) a2 (by child_decreases word) (a3.word ++ (a4.word ++ sf)) (headOK_terminal a3 _ (by grammar_boundary))
    have run3 := (type_words_complete _ _ rfl).2.2.2.1 a4 rfl sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) (sequence_head run3 sequence_end))))

theorem step_nOptionalSignatureAscription : UnderInduction nOptionalSignatureAscription := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := ih (m := nSignatureValue) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (map_one (take_optional (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end))))
  · obtain ⟨rfl,word⟩ := parts.parts0
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (map_one (skip_optional (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary))))))

theorem step_nTbaseList : UnderInduction nTbaseList := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl
  · obtain ⟨rfl,word⟩ := parts.parts0
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (map_one (skip_optional (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_weaken stop (by grammar_boundary))))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := List.length_pos_iff.mpr (a1.word_nonempty (by grammar_nonnullable))
    have run0 := ih (m := nPTbase) a1 (by child_decreases word) (a2.word ++ sf) (headOK_of_constituent a2 (by grammar_boundary) (fun _ => (headOK_weaken stop (by grammar_boundary))))
    have run1 := ih (m := nTbaseList) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (map_one (take_optional (sequence_head run0 (sequence_head run1 sequence_end))))

theorem step_nDconstructor : UnderInduction nDconstructor := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := List.length_pos_iff.mpr (a1.word_nonempty (by grammar_nonnullable))
    have run0 := complete_nUQConstructorName (sf := (a2.word ++ sf)) a1.valid a1.head a1.fringe
    have run1 := ih (m := nTbaseList) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head run1 sequence_end))

theorem step_nTypeName : UnderInduction nTypeName := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl | ⟨x,rfl⟩
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := complete_nUQTyOp (sf := sf) a1.valid a1.head a1.fringe
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_first (map_one run0))
  · obtain ⟨a1,a2,a3,a4,rfl,word⟩ := parts.parts4
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have run1 := complete_nTyVarList a2 (a3.word ++ (a4.word ++ sf)) (headOK_terminal a3 _ (by grammar_boundary))
    have run3 := complete_nUQTyOp (sf := sf) a4.valid a4.head a4.fringe
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (map_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) (sequence_head run3 sequence_end))))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := complete_nUQTyOp (sf := sf) a2.valid a2.head a2.fringe
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (map_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_raw a1 _ _ trivial) (sequence_head run1 sequence_end)))))

theorem step_nPTbase : UnderInduction nPTbase := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with ((⟨x,rfl⟩ | rfl) | rfl)
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (terminal_guard a1 _ _ _ trivial)))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := complete_nTyOp a1 sf
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (guard_miss (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn)))) (choose_first (map_one run0))))
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have run1 := (type_words_complete _ _ rfl).2.2.2.1 a2 rfl (a3.word ++ sf) (headOK_terminal a3 _ (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) sequence_end))))

theorem step_nSignatureValue : UnderInduction nSignatureValue := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have run1 := ih (m := nSpecLineList) a2 (by child_decreases word) (a3.word ++ sf) (headOK_terminal a3 _ (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) sequence_end)))

theorem step_nStructure : UnderInduction nStructure := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl
  · obtain ⟨a1,a2,a3,a4,a5,a6,a7,rfl,word⟩ := parts.parts7
    have pos0 := terminal_pos a1
    have pos3 := terminal_pos a4
    have pos4 := terminal_pos a5
    have pos6 := terminal_pos a7
    have run1 := complete_nStructName (sf := (a3.word ++ (a4.word ++ (a5.word ++ (a6.word ++ (a7.word ++ sf)))))) a2.valid a2.head a2.fringe
    have run2 := ih (m := nOptionalSignatureAscription) a3 (by child_decreases word) (a4.word ++ (a5.word ++ (a6.word ++ (a7.word ++ sf)))) (headOK_terminal a4 _ (by grammar_boundary))
    have run5 := ih (m := nDecls) a6 (by child_decreases word) (a7.word ++ sf) (headOK_terminal a7 _ (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head run2 (sequence_head (terminal_parse a4 _) (sequence_head (terminal_parse a5 _) (sequence_head run5 (sequence_head (terminal_parse a7 _) sequence_end)))))))

theorem step_nOptTypEqn : UnderInduction nOptTypEqn := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := (type_words_complete _ _ rfl).2.2.2.1 a2 rfl sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end)))
  · obtain ⟨rfl,word⟩ := parts.parts0
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary)))) (choose_first (map_one ⟨_,.empty⟩)))

theorem step_nSpecLineList : UnderInduction nSpecLineList := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := List.length_pos_iff.mpr (a1.word_nonempty (by grammar_nonnullable))
    have run0 := ih (m := nSpecLine) a1 (by child_decreases word) (a2.word ++ sf) (headOK_of_constituent a2 (by grammar_boundary) (fun _ => (headOK_weaken stop (by grammar_boundary))))
    have run1 := ih (m := nSpecLineList) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_first (sequence_head run0 (sequence_head run1 sequence_end)))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := ih (m := nSpecLineList) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end))))
  · obtain ⟨rfl,word⟩ := parts.parts0
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_weaken stop (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary)))) (choose_first (map_one ⟨_,.empty⟩))))

theorem step_nSpecLine : UnderInduction nSpecLine := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · obtain ⟨a1,a2,a3,a4,rfl,word⟩ := parts.parts4
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have run1 := complete_nV (sf := (a3.word ++ (a4.word ++ sf))) a2.valid a2.head a2.fringe
    have run3 := (type_words_complete _ _ rfl).2.2.2.1 a4 rfl sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) (sequence_head run3 sequence_end)))))
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos0 := terminal_pos a1
    have run1 := ih (m := nTypeName) a2 (by child_decreases word) (a3.word ++ sf) (headOK_of_constituent a3 (by grammar_boundary) (fun _ => (headOK_weaken stop (by grammar_boundary))))
    have run2 := ih (m := nOptTypEqn) a3 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head run2 sequence_end)))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := ih (m := nDconstructor) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end)))))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := ih (m := nTypeDec) a1 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_first (map_one run0)))))

theorem step_nDecls : UnderInduction nDecls := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := List.length_pos_iff.mpr (a1.word_nonempty (by grammar_nonnullable))
    have run0 := ih (m := nDecl) a1 (by child_decreases word) (a2.word ++ sf) (headOK_of_constituent a2 (by grammar_boundary) (fun _ => (headOK_weaken stop (by grammar_boundary))))
    have run1 := ih (m := nDecls) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_first (sequence_head run0 (sequence_head run1 sequence_end)))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := ih (m := nDecls) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end))))
  · obtain ⟨rfl,word⟩ := parts.parts0
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_weaken stop (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary)))) (choose_first (map_one ⟨_,.empty⟩))))

theorem step_nLetDecs : UnderInduction nLetDecs := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := List.length_pos_iff.mpr (a1.word_nonempty (by grammar_nonnullable))
    have run0 := ih (m := nLetDec) a1 (by child_decreases word) (a2.word ++ sf) (headOK_of_constituent a2 (by grammar_boundary) (fun _ => (headOK_weaken stop (by grammar_boundary))))
    have run1 := ih (m := nLetDecs) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_first (sequence_head run0 (sequence_head run1 sequence_end)))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := ih (m := nLetDecs) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end))))
  · obtain ⟨rfl,word⟩ := parts.parts0
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_weaken stop (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary)))) (choose_first (map_one ⟨_,.empty⟩))))

theorem step_nNonETopLevelDecs : UnderInduction nNonETopLevelDecs := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := List.length_pos_iff.mpr (a1.word_nonempty (by grammar_nonnullable))
    have run0 := ih (m := nDecl) a1 (by child_decreases word) (a2.word ++ sf) (headOK_of_constituent a2 (by grammar_boundary) (fun _ => (headOK_weaken stop (by grammar_boundary))))
    have run1 := ih (m := nNonETopLevelDecs) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_first (sequence_head run0 (sequence_head run1 sequence_end)))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := ih (m := nTopLevelDecs) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end))))
  · obtain ⟨rfl,word⟩ := parts.parts0
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_weaken stop (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary)))) (choose_first (map_one ⟨_,.empty⟩))))

theorem step_nTopLevelDecs : UnderInduction nTopLevelDecs := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos1 := terminal_pos a2
    have run0 := ih (m := nE) a1 (by child_decreases word) (a2.word ++ (a3.word ++ sf)) (headOK_terminal a2 _ (by grammar_boundary))
    have run2 := ih (m := nTopLevelDecs) a3 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_first (sequence_head run0 (sequence_head (terminal_parse a2 _) (sequence_head run2 sequence_end))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := List.length_pos_iff.mpr (a1.word_nonempty (by grammar_nonnullable))
    have run0 := ih (m := nDecl) a1 (by child_decreases word) (a2.word ++ sf) (headOK_of_constituent a2 (by grammar_boundary) (fun _ => (headOK_weaken stop (by grammar_boundary))))
    have run1 := ih (m := nNonETopLevelDecs) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_first (sequence_head run0 (sequence_head run1 sequence_end))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := ih (m := nTopLevelDecs) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end)))))
  · obtain ⟨rfl,word⟩ := parts.parts0
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_weaken stop (by grammar_boundary)))) (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_weaken stop (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary)))) (choose_first (map_one ⟨_,.empty⟩)))))

theorem step_nLetDec : UnderInduction nLetDec := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨a1,a2,a3,a4,rfl,word⟩ := parts.parts4
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have run1 := ih (m := nPattern) a2 (by child_decreases word) (a3.word ++ (a4.word ++ sf)) (headOK_terminal a3 _ (by grammar_boundary))
    have run3 := ih (m := nE) a4 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) (sequence_head run3 sequence_end)))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := ih (m := nAndFDecls) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := complete_nModPath a2 sf
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end)))))

theorem step_nDecl : UnderInduction nDecl := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨a1,a2,a3,a4,rfl,word⟩ := parts.parts4
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have run1 := ih (m := nPattern) a2 (by child_decreases word) (a3.word ++ (a4.word ++ sf)) (headOK_terminal a3 _ (by grammar_boundary))
    have run3 := ih (m := nE) a4 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) (sequence_head run3 sequence_end)))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := ih (m := nAndFDecls) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end))))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := ih (m := nTypeDec) a1 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_first (sequence_head run0 sequence_end))))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := ih (m := nDconstructor) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end)))))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := ih (m := nTypeAbbrevDec) a1 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_first (sequence_head run0 sequence_end)))))))
  · obtain ⟨a1,a2,a3,a4,a5,rfl,word⟩ := parts.parts5
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have pos4 := terminal_pos a5
    have run1 := ih (m := nDecls) a2 (by child_decreases word) (a3.word ++ (a4.word ++ (a5.word ++ sf))) (headOK_terminal a3 _ (by grammar_boundary))
    have run3 := ih (m := nDecls) a4 (by child_decreases word) (a5.word ++ sf) (headOK_terminal a5 _ (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) (sequence_head run3 (sequence_head (terminal_parse a5 _) sequence_end)))))))))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := ih (m := nStructure) a1 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_first (sequence_head run0 sequence_end)))))))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := complete_nModPath a2 sf
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end)))))))))

theorem step_nPEsfx : UnderInduction nPEsfx := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨rfl,word⟩ := parts.parts0
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary)))) (choose_first (map_one ⟨_,.empty⟩))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := ih (m := nPEs) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end)))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := ih (m := nPEs) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end))))

theorem step_nPEs : UnderInduction nPEs := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos1 := terminal_pos a2
    have run0 := ih (m := nPattern) a1 (by child_decreases word) (a2.word ++ (a3.word ++ sf)) (headOK_terminal a2 _ (by grammar_boundary))
    have run2 := ih (m := nPE) a3 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (terminal_parse a2 _) (sequence_head run2 sequence_end)))

theorem step_nPE : UnderInduction nPE := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨a1,a2,a3,a4,rfl,word⟩ := parts.parts4
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have run1 := ih (m := nE) a2 (by child_decreases word) (a3.word ++ (a4.word ++ sf)) (headOK_terminal a3 _ (by grammar_boundary))
    have run3 := ih (m := nPEs) a4 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) (sequence_head run3 sequence_end))))))
  · obtain ⟨a1,a2,a3,a4,a5,a6,rfl,word⟩ := parts.parts6
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have pos4 := terminal_pos a5
    have run1 := ih (m := nE) a2 (by child_decreases word) (a3.word ++ (a4.word ++ (a5.word ++ (a6.word ++ sf)))) (headOK_terminal a3 _ (by grammar_boundary))
    have run3 := ih (m := nE) a4 (by child_decreases word) (a5.word ++ (a6.word ++ sf)) (headOK_terminal a5 _ (by grammar_boundary))
    have run5 := ih (m := nPE) a6 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) (sequence_head run3 (sequence_head (terminal_parse a5 _) (sequence_head run5 sequence_end)))))))
  · obtain ⟨a1,a2,a3,a4,rfl,word⟩ := parts.parts4
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have run1 := ih (m := nPattern) a2 (by child_decreases word) (a3.word ++ (a4.word ++ sf)) (headOK_terminal a3 _ (by grammar_boundary))
    have run3 := ih (m := nE) a4 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) (sequence_head run3 sequence_end)))))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := ih (m := nPE) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end))))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := List.length_pos_iff.mpr (a1.word_nonempty (by grammar_nonnullable))
    have run0 := ih (m := nElogicOR) a1 (by child_decreases word) (a2.word ++ sf) (headOK_of_constituent a2 (by grammar_boundary) (fun _ => (headOK_weaken stop (by grammar_boundary))))
    have run1 := ih (m := nPEsfx) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_first (sequence_head run0 (sequence_head run1 sequence_end)))))))

theorem step_nE : UnderInduction nE := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨a1,a2,a3,a4,a5,a6,rfl,word⟩ := parts.parts6
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have pos4 := terminal_pos a5
    have run1 := ih (m := nE) a2 (by child_decreases word) (a3.word ++ (a4.word ++ (a5.word ++ (a6.word ++ sf)))) (headOK_terminal a3 _ (by grammar_boundary))
    have run3 := ih (m := nE) a4 (by child_decreases word) (a5.word ++ (a6.word ++ sf)) (headOK_terminal a5 _ (by grammar_boundary))
    have run5 := ih (m := nE) a6 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (map_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) (sequence_head run3 (sequence_head (terminal_parse a5 _) (sequence_head run5 sequence_end)))))))))
  · obtain ⟨a1,a2,a3,a4,rfl,word⟩ := parts.parts4
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have run1 := ih (m := nE) a2 (by child_decreases word) (a3.word ++ (a4.word ++ sf)) (headOK_terminal a3 _ (by grammar_boundary))
    have run3 := ih (m := nPEs) a4 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (map_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) (sequence_head run3 sequence_end)))))))))
  · obtain ⟨a1,a2,a3,a4,rfl,word⟩ := parts.parts4
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have run1 := ih (m := nPattern) a2 (by child_decreases word) (a3.word ++ (a4.word ++ sf)) (headOK_terminal a3 _ (by grammar_boundary))
    have run3 := ih (m := nE) a4 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (map_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) (sequence_head run3 sequence_end))))))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := ih (m := nE) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end)))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := ih (m := nEhandle) a1 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_first (map_one run0)))

theorem step_nEhandle : UnderInduction nEhandle := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := ih (m := nElogicOR) a1 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (skip_optional (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary))))) sequence_end))
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos1 := terminal_pos a2
    have run0 := ih (m := nElogicOR) a1 (by child_decreases word) (a2.word ++ (a3.word ++ sf)) (headOK_terminal a2 _ (by grammar_boundary))
    have run2 := ih (m := nPEs) a3 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (take_optional (sequence_head (terminal_parse a2 _) (sequence_head run2 sequence_end))) sequence_end))

theorem step_nEtyped : UnderInduction nEtyped := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := ih (m := nEbefore) a1 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (skip_optional (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary))))) sequence_end))
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos1 := terminal_pos a2
    have run0 := ih (m := nEbefore) a1 (by child_decreases word) (a2.word ++ (a3.word ++ sf)) (headOK_terminal a2 _ (by grammar_boundary))
    have run2 := (type_words_complete _ _ rfl).2.2.2.1 a3 rfl sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (take_optional (sequence_head (terminal_parse a2 _) (sequence_head run2 sequence_end))) sequence_end))

theorem step_nEseq : UnderInduction nEseq := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos1 := terminal_pos a2
    have run0 := ih (m := nE) a1 (by child_decreases word) (a2.word ++ (a3.word ++ sf)) (headOK_terminal a2 _ (by grammar_boundary))
    have run2 := ih (m := nEseq) a3 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (take_optional (sequence_head (terminal_parse a2 _) (sequence_head run2 sequence_end))) sequence_end))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := ih (m := nE) a1 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (skip_optional (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary))))) sequence_end))

theorem step_nElist1 : UnderInduction nElist1 := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := ih (m := nE) a1 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (skip_optional (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary))))) sequence_end))
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos1 := terminal_pos a2
    have run0 := ih (m := nE) a1 (by child_decreases word) (a2.word ++ (a3.word ++ sf)) (headOK_terminal a2 _ (by grammar_boundary))
    have run2 := ih (m := nElist1) a3 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (take_optional (sequence_head (terminal_parse a2 _) (sequence_head run2 sequence_end))) sequence_end))

theorem step_nElistop : UnderInduction nElistop := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos0 := List.length_pos_iff.mpr (a1.word_nonempty (by grammar_nonnullable))
    have pos1 := List.length_pos_iff.mpr (a2.word_nonempty (by grammar_nonnullable))
    have pos2 := List.length_pos_iff.mpr (a3.word_nonempty (by grammar_nonnullable))
    have run0 := ih (m := nEadd) a1 (by child_decreases word) (a2.word ++ (a3.word ++ sf)) (headOK_of_constituent a2 boundary_nListOps (fun hn => False.elim (a2.word_nonempty (by grammar_nonnullable) hn)))
    have run1 := complete_nListOps (sf := (a3.word ++ sf)) a2.valid a2.head a2.fringe
    have run2 := ih (m := nElistop) a3 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (take_optional (sequence_head run1 (sequence_head run2 sequence_end))) sequence_end))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := ih (m := nEadd) a1 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (skip_optional (sequence_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_weaken stop (by grammar_boundary))))) sequence_end))

theorem step_nPbaseList1 : UnderInduction nPbaseList1 := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := ih (m := nPbase) a1 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (skip_optional (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_weaken stop (by grammar_boundary)))) sequence_end))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := List.length_pos_iff.mpr (a1.word_nonempty (by grammar_nonnullable))
    have pos1 := List.length_pos_iff.mpr (a2.word_nonempty (by grammar_nonnullable))
    have run0 := ih (m := nPbase) a1 (by child_decreases word) (a2.word ++ sf) (headOK_of_constituent a2 (by grammar_boundary) (fun hn => False.elim (a2.word_nonempty (by grammar_nonnullable) hn)))
    have run1 := ih (m := nPbaseList1) a2 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (take_optional run1) sequence_end))

theorem step_nFDecl : UnderInduction nFDecl := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl
  · obtain ⟨a1,a2,a3,a4,rfl,word⟩ := parts.parts4
    have pos2 := terminal_pos a3
    have run0 := complete_nV (sf := (a2.word ++ (a3.word ++ (a4.word ++ sf)))) a1.valid a1.head a1.fringe
    have run1 := ih (m := nPbaseList1) a2 (by child_decreases word) (a3.word ++ (a4.word ++ sf)) (headOK_terminal a3 _ (by grammar_boundary))
    have run3 := ih (m := nE) a4 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head run1 (sequence_head (skip_optional (sequence_miss (token_miss_on (headOK_terminal a3 _ (by grammar_boundary))))) (sequence_head (terminal_parse a3 _) (sequence_head run3 sequence_end)))))
  · obtain ⟨a1,a2,a3,a4,a5,a6,rfl,word⟩ := parts.parts6
    have pos2 := terminal_pos a3
    have pos4 := terminal_pos a5
    have run0 := complete_nV (sf := (a2.word ++ (a3.word ++ (a4.word ++ (a5.word ++ (a6.word ++ sf)))))) a1.valid a1.head a1.fringe
    have run1 := ih (m := nPbaseList1) a2 (by child_decreases word) (a3.word ++ (a4.word ++ (a5.word ++ (a6.word ++ sf)))) (headOK_terminal a3 _ (by grammar_boundary))
    have run3 := (type_words_complete _ _ rfl).2.2.2.1 a4 rfl (a5.word ++ (a6.word ++ sf)) (headOK_terminal a5 _ (by grammar_boundary))
    have run5 := ih (m := nE) a6 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head run1 (sequence_head (take_optional (sequence_head (terminal_parse a3 _) (sequence_head run3 sequence_end))) (sequence_head (terminal_parse a5 _) (sequence_head run5 sequence_end)))))

theorem step_nPatternList : UnderInduction nPatternList := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := ih (m := nPattern) a1 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (skip_optional (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary))))) sequence_end))
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos1 := terminal_pos a2
    have run0 := ih (m := nPattern) a1 (by child_decreases word) (a2.word ++ (a3.word ++ sf)) (headOK_terminal a2 _ (by grammar_boundary))
    have run2 := ih (m := nPatternList) a3 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (take_optional (sequence_head (terminal_parse a2 _) (sequence_head run2 sequence_end))) sequence_end))

theorem step_nPattern : UnderInduction nPattern := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := ih (m := nPas) a1 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (skip_optional (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary))))) sequence_end))
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos1 := terminal_pos a2
    have run0 := ih (m := nPas) a1 (by child_decreases word) (a2.word ++ (a3.word ++ sf)) (headOK_terminal a2 _ (by grammar_boundary))
    have run2 := (type_words_complete _ _ rfl).2.2.2.1 a3 rfl sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (take_optional (sequence_head (terminal_parse a2 _) (sequence_head run2 sequence_end))) sequence_end))

theorem step_nPcons : UnderInduction nPcons := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos1 := terminal_pos a2
    have run0 := ih (m := nPapp) a1 (by child_decreases word) (a2.word ++ (a3.word ++ sf)) (headOK_terminal a2 _ (by grammar_boundary))
    have run2 := ih (m := nPcons) a3 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (take_optional (sequence_head (terminal_parse a2 _) (sequence_head run2 sequence_end))) sequence_end))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := ih (m := nPapp) a1 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (sequence_head run0 (sequence_head (skip_optional (sequence_miss (token_miss_on (headOK_weaken stop (by grammar_boundary))))) sequence_end))

theorem step_nPtuple : UnderInduction nPtuple := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_first (sequence_head (terminal_parse a1 _) (sequence_head (terminal_parse a2 _) sequence_end)))
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have run1 := ih (m := nPatternList) a2 (by child_decreases word) (a3.word ++ sf) (headOK_terminal a3 _ (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (choose_later (sequence_miss_after (terminal_parse a1 _) (token_miss_on (headOK_of_constituent a2 (by grammar_boundary) (fun hn => False.elim (a2.word_nonempty (by grammar_nonnullable) hn))))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) sequence_end)))))


theorem step_nEmult : UnderInduction nEmult := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply infix_word (sep := NN nMultOps) (base := nEapp) ?_ ?_ ?_ ?_ ?_ ?_ c rfl sf stop
  · intro xs h
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    simpa [LIST_TO_SET,or_comm] using h
  · intro a le
    apply ih a
    exact (Nat.lt_or_eq_of_le le).imp_right (fun eq => ⟨eq,by decide⟩)
  · intro a tail
    exact complete_nMultOps a.valid a.head a.fringe
  · intro a tail
    refine headOK_of_constituent a ?_ (fun hn => False.elim (a.word_nonempty (by grammar_nonnullable) hn))
    exact boundary_nMultOps
  · grammar_boundary
  · intro rest ends
    apply fails_outside NTS_in_PEG_exprs.2.2.2.2.2.1 (by grammar_nonnullable)
    exact headOK_weaken ends (by grammar_boundary)

theorem step_nEadd : UnderInduction nEadd := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply infix_word (sep := NN nAddOps) (base := nEmult) ?_ ?_ ?_ ?_ ?_ ?_ c rfl sf stop
  · intro xs h
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    simpa [LIST_TO_SET,or_comm] using h
  · intro a le
    apply ih a
    exact (Nat.lt_or_eq_of_le le).imp_right (fun eq => ⟨eq,by decide⟩)
  · intro a tail
    exact complete_nAddOps a.valid a.head a.fringe
  · intro a tail
    refine headOK_of_constituent a ?_ (fun hn => False.elim (a.word_nonempty (by grammar_nonnullable) hn))
    exact boundary_nAddOps
  · grammar_boundary
  · intro rest ends
    apply fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.1 (by grammar_nonnullable)
    exact headOK_weaken ends (by grammar_boundary)

theorem step_nErel : UnderInduction nErel := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply infix_word (sep := NN nRelOps) (base := nElistop) ?_ ?_ ?_ ?_ ?_ ?_ c rfl sf stop
  · intro xs h
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    simpa [LIST_TO_SET,or_comm] using h
  · intro a le
    apply ih a
    exact (Nat.lt_or_eq_of_le le).imp_right (fun eq => ⟨eq,by decide⟩)
  · intro a tail
    exact complete_nRelOps a.valid a.head a.fringe
  · intro a tail
    refine headOK_of_constituent a ?_ (fun hn => False.elim (a.word_nonempty (by grammar_nonnullable) hn))
    exact boundary_nRelOps
  · grammar_boundary
  · intro rest ends
    apply fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.1 (by grammar_nonnullable)
    exact headOK_weaken ends (by grammar_boundary)

theorem step_nEcomp : UnderInduction nEcomp := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply infix_word (sep := NN nCompOps) (base := nErel) ?_ ?_ ?_ ?_ ?_ ?_ c rfl sf stop
  · intro xs h
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    simpa [LIST_TO_SET,or_comm] using h
  · intro a le
    apply ih a
    exact (Nat.lt_or_eq_of_le le).imp_right (fun eq => ⟨eq,by decide⟩)
  · intro a tail
    exact complete_nCompOps a.valid a.head a.fringe
  · intro a tail
    refine headOK_of_constituent a ?_ (fun hn => False.elim (a.word_nonempty (by grammar_nonnullable) hn))
    exact boundary_nCompOps
  · grammar_boundary
  · intro rest ends
    apply fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable)
    exact headOK_weaken ends (by grammar_boundary)

theorem step_nEbefore : UnderInduction nEbefore := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply infix_word (sep := TK (AlphaT (mlit "before"))) (base := nEcomp) ?_ ?_ ?_ ?_ ?_ ?_ c rfl sf stop
  · intro xs h
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    simpa [LIST_TO_SET,or_comm] using h
  · intro a le
    apply ih a
    exact (Nat.lt_or_eq_of_le le).imp_right (fun eq => ⟨eq,by decide⟩)
  · exact terminal_parse
  · intro a tail
    exact headOK_terminal a tail (by
      simp [stoppers,DIFF,UNIV,UNION,INSERT,LIST_TO_SET,starts_nMultOps,starts_nRelOps,starts_nListOps,starts_nAddOps,
        starts_nCompOps,starts_nEbase,starts_nFQV,starts_nV,starts_nEliteral,starts_nConstructorName]
      have keywords := keyword_facts
      grind only)
  · grammar_boundary
  · intro rest ends
    apply token_miss_on
    exact headOK_weaken ends (by grammar_boundary)

theorem step_nElogicAND : UnderInduction nElogicAND := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply infix_word (sep := TK AndalsoT) (base := nEtyped) ?_ ?_ ?_ ?_ ?_ ?_ c rfl sf stop
  · intro xs h
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    simpa [LIST_TO_SET,or_comm] using h
  · intro a le
    apply ih a
    exact (Nat.lt_or_eq_of_le le).imp_right (fun eq => ⟨eq,by decide⟩)
  · exact terminal_parse
  · intro a tail
    exact headOK_terminal a tail (by grammar_boundary)
  · grammar_boundary
  · intro rest ends
    apply token_miss_on
    exact headOK_weaken ends (by grammar_boundary)

theorem step_nElogicOR : UnderInduction nElogicOR := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply infix_word (sep := TK OrelseT) (base := nElogicAND) ?_ ?_ ?_ ?_ ?_ ?_ c rfl sf stop
  · intro xs h
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    simpa [LIST_TO_SET,or_comm] using h
  · intro a le
    apply ih a
    exact (Nat.lt_or_eq_of_le le).imp_right (fun eq => ⟨eq,by decide⟩)
  · exact terminal_parse
  · intro a tail
    exact headOK_terminal a tail (by grammar_boundary)
  · grammar_boundary
  · intro rest ends
    apply token_miss_on
    exact headOK_weaken ends (by grammar_boundary)

theorem step_nAndFDecls : UnderInduction nAndFDecls := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply infix_word (sep := TK AndT) (base := nFDecl) ?_ ?_ ?_ ?_ ?_ ?_ c rfl sf stop
  · intro xs h
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    simpa [LIST_TO_SET,or_comm] using h
  · intro a le
    apply ih a
    exact (Nat.lt_or_eq_of_le le).imp_right (fun eq => ⟨eq,by decide⟩)
  · exact terminal_parse
  · intro a tail
    exact headOK_terminal a tail (by grammar_boundary)
  · grammar_boundary
  · intro rest ends
    apply token_miss_on
    exact headOK_weaken ends (by grammar_boundary)

theorem inline_nDtypeCons (c : Constituent (NN nDtypeCons))
    (child : ∀ a : Constituent (NN nDconstructor), a.word.length ≤ c.word.length →
      ∀ sf, headOK (stoppers nDconstructor) sf → ParsesTree nDconstructor a.tree a.word sf)
    (sf : Input) (stop : headOK (stoppers nDtypeCons) sf) :
    Parsed (peg_linfix (mkNT nDtypeCons) (pnt nDconstructor) (tokeq BarT)) (c.word ++ sf) sf [c.tree] := by
  apply infix_word (sep := TK BarT) (base := nDconstructor) ?_ child ?_ ?_ ?_ ?_ c rfl sf stop
  · intro xs h
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    simpa [LIST_TO_SET,or_comm] using h
  · exact terminal_parse
  · intro a tail
    exact headOK_terminal a tail (by grammar_boundary)
  · grammar_boundary
  · intro rest ends
    apply token_miss_on
    exact headOK_weaken ends (by grammar_boundary)

theorem inline_nDtypeDecls (c : Constituent (NN nDtypeDecls))
    (child : ∀ a : Constituent (NN nDtypeDecl), a.word.length ≤ c.word.length →
      ∀ sf, headOK (stoppers nDtypeDecl) sf → ParsesTree nDtypeDecl a.tree a.word sf)
    (sf : Input) (stop : headOK (stoppers nDtypeDecls) sf) :
    Parsed (peg_linfix (mkNT nDtypeDecls) (pnt nDtypeDecl) (tokeq AndT)) (c.word ++ sf) sf [c.tree] := by
  apply infix_word (sep := TK AndT) (base := nDtypeDecl) ?_ child ?_ ?_ ?_ ?_ c rfl sf stop
  · intro xs h
    rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    simpa [LIST_TO_SET,or_comm] using h
  · exact terminal_parse
  · intro a tail
    exact headOK_terminal a tail (by grammar_boundary)
  · grammar_boundary
  · intro rest ends
    apply token_miss_on
    exact headOK_weaken ends (by grammar_boundary)

theorem step_nDtypeDecl : UnderInduction nDtypeDecl := by
  intro c ih sf stop
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  obtain rfl : r = [NN nTypeName,TK EqualsT,NN nDtypeCons] := by simpa [LIST_TO_SET] using hr
  obtain ⟨a,eq,b,rfl,word⟩ := parts.parts3
  have pos := terminal_pos eq
  have run := ih a (by apply Or.inl; rw [word]; simp only [List.length_append]; omega) (eq.word ++ (b.word ++ sf))
    (fun _ _ _ _ => True.intro)
  have sub := inline_nDtypeCons b (fun d le => ih d (by apply Or.inl; rw [word]; simp only [List.length_append]; omega))
    sf (headOK_weaken stop (by grammar_boundary))
  rw [tree,word]
  simp only [ParsesTree,List.append_assoc]
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact sequence_head run (sequence_head (terminal_parse eq _) (sequence_head sub sequence_end))

theorem step_nTypeDec : UnderInduction nTypeDec := by
  intro c ih sf stop
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.1] at hr
  obtain rfl : r = [TK DatatypeT,NN nDtypeDecls] := by simpa [LIST_TO_SET] using hr
  obtain ⟨a,b,rfl,word⟩ := parts.parts2
  have pos := terminal_pos a
  have sub := inline_nDtypeDecls b (fun d le => ih d (by apply Or.inl; rw [word]; simp only [List.length_append]; omega))
    sf (headOK_weaken stop (by grammar_boundary))
  rw [tree,word]
  simp only [ParsesTree,List.append_assoc]
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.1
  obtain ⟨o,ok⟩ := terminal_parse a (b.word ++ sf)
  obtain ⟨e,h⟩ := sub
  exact ⟨_,.seq_success ok h⟩

theorem step_nPbase : UnderInduction nPbase := by
  intro c ih sf stop
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl | (((((((⟨x,rfl⟩ | ⟨x,rfl⟩) | ⟨x,rfl⟩) | rfl) | rfl) | rfl) | rfl) | rfl)
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := complete_nV (sf := sf) a1.valid a1.head a1.fringe
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (map_one (choose_first run0))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := complete_nConstructorName a1 sf
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (map_one (choose_later (fails_outside NTS_in_PEG_exprs.1 (by grammar_nonnullable) _ (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn)))) (choose_first run0)))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (map_one (choose_later (fails_outside NTS_in_PEG_exprs.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_first (terminal_raw a1 _ _ trivial)))))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (map_one (choose_later (fails_outside NTS_in_PEG_exprs.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (guard_miss (headOK_terminal a1 _ (by grammar_boundary))) (choose_first (terminal_raw a1 _ _ trivial))))))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (map_one (choose_later (fails_outside NTS_in_PEG_exprs.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (guard_miss (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (guard_miss (headOK_terminal a1 _ (by grammar_boundary))) (choose_first (terminal_raw a1 _ _ trivial)))))))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := ih (m := nPtuple) a1 (by child_decreases word) sf (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (map_one (choose_later (fails_outside NTS_in_PEG_exprs.1 (by grammar_nonnullable) _ (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn)))) (choose_later (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn)))) (choose_later (guard_miss (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn)))) (choose_later (guard_miss (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn)))) (choose_later (guard_miss (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn)))) (choose_first run0)))))))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (map_one (choose_later (fails_outside NTS_in_PEG_exprs.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (guard_miss (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (guard_miss (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (guard_miss (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_first (terminal_parse a1 _)))))))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (map_one (choose_later (fails_outside NTS_in_PEG_exprs.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (guard_miss (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (guard_miss (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (guard_miss (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (token_miss_on (headOK_terminal a1 _ (by grammar_boundary))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head (skip_optional (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a2 _ (by grammar_boundary)))) (sequence_head (terminal_parse a2 _) sequence_end))))))))))))
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have run1 := ih (m := nPatternList) a2 (by child_decreases word) (a3.word ++ sf) (headOK_terminal a3 _ (by grammar_boundary))
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (map_one (choose_later (fails_outside NTS_in_PEG_exprs.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (guard_miss (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (guard_miss (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (guard_miss (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (token_miss_on (headOK_terminal a1 _ (by grammar_boundary))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head (take_optional run1) (sequence_head (terminal_parse a3 _) sequence_end))))))))))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := complete_nOpID (sf := sf) a2.valid a2.head a2.fringe
    rw [tree,word]
    try simp only [List.append_assoc,List.nil_append]
    exact (map_one (choose_later (fails_outside NTS_in_PEG_exprs.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (guard_miss (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (guard_miss (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (guard_miss (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (token_miss_on (headOK_terminal a1 _ (by grammar_boundary))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end))))))))))))

theorem step_nEapp : UnderInduction nEapp := by
  intro c ih sf stop
  obtain ⟨fl,fe,fail⟩ := fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.1 nonnullable_nEbase sf
    (fun t l tl eq => (stop t l tl eq).2)
  obtain ⟨root,i,args,eo,err,hc,ha,hfold⟩ := parse_application_spine nEapp nEbase nEbase c.word
    (by intro xs h; rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
        simpa [LIST_TO_SET,or_comm] using h) nonnullable_nEapp nonnullable_nEbase
    (fun pt w tail bd v h f => ih (m := nEbase) ⟨pt,w,v,h,f⟩
      (bd.imp_right (fun eq => ⟨congrArg List.length eq,by decide⟩)) tail (fun _ _ _ _ => trivial))
    (fun pt w tail lt v h f => ih (m := nEbase) ⟨pt,w,v,h,f⟩ (Or.inl lt) tail (fun _ _ _ _ => trivial))
    c.tree c.word sf (Or.inr rfl) c.valid c.head c.fringe fl fe fail
  exact finish_application FDOM_cmlPEG_nts.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc ha hfold

theorem step_nPas : UnderInduction nPas := by
  intro c ih sf stop
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  change r ∈ [_,_] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · obtain ⟨a,k,b,rfl,word⟩ := parts.parts3
    have pos := terminal_pos k
    have va := complete_nV (sf := k.word ++ (b.word ++ sf)) a.valid a.head a.fringe
    have pc := ih b (by apply Or.inl; rw [word]; simp only [List.length_append]; omega) sf
      (headOK_weaken stop (by grammar_boundary))
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,rule_nPas]
    exact sequence_head (take_optional (sequence_head va (sequence_head (terminal_parse k _) sequence_end)))
      (sequence_head pc sequence_end)
  · obtain ⟨a,rfl,word⟩ := parts.parts1
    have pc := ih a (Or.inr ⟨congrArg List.length word.symm,by decide⟩) sf
      (headOK_weaken stop (by grammar_boundary))
    obtain ⟨res,hv⟩ := eval_total _ PEG_wellformed _ NTS_in_PEG_exprs.1 (a.word ++ sf)
    have bad : Failed (seql [pnt nV,tokeq AsT] I) (a.word ++ sf) := by
      cases res with
      | Failure l e => exact sequence_miss ⟨l,e,hv⟩
      | Success j v o =>
        apply sequence_miss_after ⟨o,hv⟩
        apply token_miss_on
        rintro t l tail eq rfl
        obtain ⟨v',o',hp⟩ := Pattern_nV_nCons ⟨hv,by rw [eq]; intro _; change stoppers nPcons AsT; grammar_boundary⟩
        obtain ⟨op,hc⟩ := pc
        cases peg_unique hp _ hc
        exact (show ¬ stoppers nPas AsT by grammar_boundary) (stop _ _ _ eq)
    rw [tree,word]
    simp only [ParsesTree,rule_nPas]
    exact sequence_head (skip_optional bad) (sequence_head pc sequence_end)

/-- These five context-free productions are inlined by the PEG. -/
def HasRule : MMLnonT → Prop
  | .nPConApp | .nEtuple | .nElist2 | .nDtypeDecls | .nDtypeCons => False
  | _ => True

theorem hasRule_of_mem {n : MMLnonT} (h : mkNT n ∈ FDOM cmlPEG.cmlPEG.rules) : HasRule n := by
  change FDOM cmlPEG.cmlPEG.rules (mkNT n) at h
  rw [FDOM_cmlPEG] at h
  cases n <;> first | exact True.intro | simp [LIST_TO_SET, mkNT] at h

abbrev EarlierRule (n : MMLnonT) (word : Input) :=
  ∀ {m : MMLnonT}, HasRule m → ∀ (a : Constituent (NN m)),
    (a.word.length < word.length ∨ a.word.length = word.length ∧ RANK m < RANK n) →
    ∀ sf, headOK (stoppers m) sf → ParsesTree m a.tree a.word sf

abbrev RuleStep (n : MMLnonT) := ∀ (c : Constituent (NN n)), EarlierRule n c.word →
  ∀ sf, headOK (stoppers n) sf → ParsesTree n c.tree c.word sf

open Lean Meta Elab Tactic in
/-- Specialize a grammar step to defined PEG rules. Each concrete recursive call
    supplies the membership proof by reduction of `HasRule`. -/
local elab "restrict_step " step:ident : tactic => withMainContext do
  let decl ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo step)
  let some proof := decl.value? | throwError "expected a grammar step with a proof"
  let goal ← getMainGoal
  let (c, goal) ← goal.intro1
  let (ih, goal) ← goal.intro1
  goal.withContext do
    let specialized := (mkApp proof (mkFVar c)).headBeta
    let .lam _ hypothesis body _ := specialized | throwError "expected an induction hypothesis"
    withLocalDeclD `earlier hypothesis fun earlier => do
      let body := (body.instantiate1 earlier).replace fun e => do
        let .app f m := e | none
        guard (f == earlier)
        return mkApp2 (mkFVar ih) m (mkConst ``True.intro)
      if body.containsFVar earlier.fvarId! then
        throwError "the step passes its induction hypothesis without a nonterminal"
      goal.assign body
      replaceMainGoal []

theorem pbase_of_constructor_run {i j r o} (ctor : Runs (pnt nConstructorName) i (Success j r o)) :
    Parsed (pnt nPbase) i j (bindNT nPbase r) := by
  have miss : Failed (pnt nV) i := by
    apply fails_outside NTS_in_PEG_exprs.1 nonnullable_nV
    rintro t loc tl rfl v
    obtain ⟨pt,_,head,valid,fr⟩ := pegSound.peg_sound _ _ _ _ _ ctor
    have len := pegSound.rfringe_length_not_nullable _ _ nonnullable_nConstructorName pt head valid
    cases he : real_fringe pt with
    | nil => simp [he,LENGTH] at len
    | cons hd xs =>
      rw [he] at fr
      rw [← (List.cons.inj fr).1] at he
      have st := fringe_first cmlG pt t loc xs ⟨he,valid⟩
      rw [head] at st
      exact cmlNTProps.firstSets_nV_nConstructorName t ⟨st,v⟩
  obtain ⟨l,e,h⟩ := miss
  exact ⟨_,rule_nPbase.mpr (.seq_success (.choice_success2 h (.choice_success1 ctor)) .empty)⟩

theorem ruleStep_nPapp : RuleStep nPapp := by
  intro c ih sf stop
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  change r ∈ [_,_] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  have ends : headOK (fun t => ¬ firstSet cmlG [NN nPbase] t) sf :=
    headOK_weaken stop (by grammar_boundary)
  rcases hr with rfl | rfl
  · obtain ⟨a,b,rfl,word⟩ := parts.parts2
    have pa := List.length_pos_iff.mpr (a.word_nonempty nonnullable_nPConApp)
    have pb := List.length_pos_iff.mpr (b.word_nonempty nonnullable_nPbase)
    have endBase := ih (m := nPbase) True.intro b (by child_decreases word) sf (fun _ _ _ _ => True.intro)
    have pre (xs : Input) : isPREFIX xs xs := by induction xs <;> simp_all [isPREFIX]
    obtain ⟨ctor,i,args,eo,err,hc,ha,fold⟩ := papp_complete (master := a.word)
      ⟨fun pt w n tail ⟨lt,v,dom,hd,f,s⟩ => ih (m := n) (hasRule_of_mem dom) ⟨pt,w,v,hd,f⟩
        (Or.inl (by change w.length < c.word.length; rw [word,List.length_append]; change w.length < a.word.length at lt; omega)) tail
        (by rintro t l tl rfl; exact s (by simp)),
       fun pt tail ⟨v,hd,f⟩ => complete_nConstructorName ⟨pt,a.word,v,hd,f⟩ tail⟩
      a.word a.tree [] ⟨pre _,a.valid,a.head,a.fringe,by simp⟩
    obtain ⟨ob,hb⟩ := endBase
    obtain ⟨err',ha'⟩ := extend_Pbase_list args i (b.word ++ sf) sf [b.tree] err ob
      ⟨ha,hb,by cases sf with
               | nil => simp
               | cons x xs => exact fun _ => ends x.1 x.2 xs rfl⟩
    simp only [List.append_nil] at hc
    have ctorRun := nConstructorName_input_monotone (sfx := b.word ++ sf) hc
    have action (xs : List mlptree) :
        ptPapply (ctor :: (xs ++ [b.tree])) =
          [bindNT0 nPapp [FOLDL (fun p q => bindNT0 nPConApp [p,q]) (bindNT0 nPConApp [ctor]) xs,b.tree]] := by
      have h := ptPapply0_FOLDL xs (bindNT0 nPConApp [ctor]) b.tree
      cases xs <;> exact h
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,rule_nPapp]
    apply choose_first
    refine ⟨_,seq2_ok.mpr ⟨_,_,_,_,_,ctorRun,.rpt ha',?_,rfl⟩⟩
    have flat_more (xs : List (List mlptree)) : FLAT (xs ++ [[b.tree]]) = FLAT xs ++ [b.tree] := by
      induction xs with
      | nil => rfl
      | cons x xs it => simp [FLAT,it,List.append_assoc]
    rw [flat_more,fold]
    have he := action (FLAT args)
    cases hx : FLAT args <;> simp [hx,LENGTH] at he ⊢ <;> exact he.symm
  · obtain ⟨a,rfl,word⟩ := parts.parts1
    have base := ih (m := nPbase) True.intro a (Or.inr ⟨congrArg List.length word.symm,by decide⟩) sf (fun _ _ _ _ => True.intro)
    rw [tree,word]
    simp only [ParsesTree,rule_nPapp]
    obtain ⟨res,hc⟩ := eval_total _ PEG_wellformed _ NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (a.word ++ sf)
    cases res with
    | Failure l e => exact choose_later (sequence_miss ⟨l,e,hc⟩) (choose_first (map_one base))
    | Success j v o =>
      obtain ⟨ctor,rfl,_,_,_⟩ := pegSound.peg_sound _ _ _ _ _ hc
      obtain ⟨op,hp⟩ := pbase_of_constructor_run hc
      obtain ⟨ob,hb⟩ := base
      have same := peg_unique hp _ hb
      obtain ⟨hj,ht,_⟩ := pegresult.Success.inj same
      subst j
      have treeEq : bindNT0 nPbase [ctor] = a.tree := (List.cons.inj ht).1.symm
      obtain ⟨fl,fe,bad⟩ := fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 nonnullable_nPbase sf ends
      apply choose_first
      exact ⟨_,seq2_ok.mpr ⟨_,_,_,_,_,hc,.rpt (.nil bad),by rw [← treeEq]; rfl,rfl⟩⟩

local macro "unfold_ebase_rule" : tactic => `(tactic|
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

local macro "base_head " a:ident : term => `(by
  first
  | exact headOK_terminal $a _ (by grammar_boundary)
  | exact headOK_of_constituent $a (by grammar_boundary)
      (fun h => False.elim (Constituent.word_nonempty $a (by grammar_nonnullable) h)))

local macro "skip_base_token " a:ident : tactic => `(tactic|
  apply choose_later (sequence_miss (token_miss_on (base_head $a))))

local macro "skip_base_nonterminal " ge:term " on " a:ident : tactic => `(tactic|
  apply choose_later (map_miss (fails_outside $ge (by grammar_nonnullable) _ (base_head $a))))

theorem rule_ebase_after_lparen {v sf rest} (lp : Constituent (TK LparT)) (a : Constituent (NN nE))
    (run : Parsed peg_EbaseParen (lp.word ++ (a.word ++ rest)) sf v) :
    Parsed (pnt nEbase) (lp.word ++ (a.word ++ rest)) sf v := by
  unfold_ebase_rule
  apply choose_later
  · exact map_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 nonnullable_nEliteral _
      (headOK_terminal lp _ (by grammar_boundary)))
  apply choose_later
  · exact sequence_miss_after (terminal_parse lp _) (token_miss_on
      (headOK_of_constituent a (by intro t h eq; subst t; revert h; grammar_boundary) (fun hn => False.elim (a.word_nonempty nonnullable_nE hn))))
  exact choose_first run

theorem rule_ebase_sequence (c : Constituent (NN nEbase)) (ih : EarlierRule nEbase c.word) (sf : Input)
    (lp : Constituent (TK LparT)) (es : Constituent (NN nEseq)) (rp : Constituent (TK RparT))
    (word : c.word = lp.word ++ es.word ++ rp.word) (tree : c.tree = bindNT0 nEbase [lp.tree,es.tree,rp.tree]) :
    ParsesTree nEbase c.tree c.word sf := by
  obtain ⟨cs,ts,r,hr,parts⟩ := child_production es
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  change r ∈ [_,_] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  have pos := terminal_pos lp
  rcases hr with rfl | rfl
  · obtain ⟨a,k,b,rfl,ws⟩ := parts.parts3
    rw [ws] at word
    have ra := ih (m := nE) True.intro a (by child_decreases word) (k.word ++ (b.word ++ (rp.word ++ sf)))
      (headOK_terminal k _ (by grammar_boundary))
    have rb := ih (m := nEseq) True.intro b (by child_decreases word) (rp.word ++ sf) (headOK_terminal rp _ (by grammar_boundary))
    have finish := choose_later (token_miss_on (t := RparT) (headOK_terminal k _ (by grammar_boundary)))
      (choose_later (sequence_miss (es := [pnt nElist1,tokeq RparT]) (f := I)
        (token_miss_on (t := CommaT) (headOK_terminal k _ (by grammar_boundary))))
        (choose_first (es := []) (sequence_head (f := I) (terminal_parse k _)
          (sequence_head rb (sequence_head (terminal_parse rp sf) sequence_end)))))
    rw [tree,ts,word]
    simp only [ParsesTree,List.append_assoc]
    apply rule_ebase_after_lparen lp a
    have run := sequence_head (f := peg_EbaseParenFn) (terminal_parse lp _)
      (sequence_head ra (sequence_head finish sequence_end))
    obtain ⟨l,wk,tk⟩ := k.terminal
    simpa [tk,peg_EbaseParenFn,mktokLf,tokenUtils.destLf,tokenUtils.destTOK,TK,I] using run
  · obtain ⟨a,rfl,ws⟩ := parts.parts1
    rw [ws] at word
    have ra := ih (m := nE) True.intro a (by child_decreases word) (rp.word ++ sf) (headOK_terminal rp _ (by grammar_boundary))
    rw [tree,ts,word]
    simp only [ParsesTree,List.append_assoc]
    apply rule_ebase_after_lparen lp a
    exact sequence_head (terminal_parse lp _) (sequence_head ra (sequence_head (choose_first (terminal_parse rp sf)) sequence_end))

theorem rule_ebase_tuple (c : Constituent (NN nEbase)) (ih : EarlierRule nEbase c.word) (sf : Input)
    (tuple : Constituent (NN nEtuple)) (word : c.word = tuple.word) (tree : c.tree = bindNT0 nEbase [tuple.tree]) :
    ParsesTree nEbase c.tree c.word sf := by
  obtain ⟨cs,tt,r,hr,parts⟩ := child_production tuple
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  obtain rfl : r = [TK LparT,NN nElist2,TK RparT] := by simpa [LIST_TO_SET] using hr
  obtain ⟨lp,ls,rp,rfl,wt⟩ := parts.parts3
  obtain ⟨cs,ts,r,hr,parts⟩ := child_production ls
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  obtain rfl : r = [NN nE,TK CommaT,NN nElist1] := by simpa [LIST_TO_SET] using hr
  obtain ⟨a,k,b,rfl,ws⟩ := parts.parts3
  rw [wt,ws] at word
  have pos := terminal_pos lp
  have ra := ih (m := nE) True.intro a (by child_decreases word) (k.word ++ (b.word ++ (rp.word ++ sf))) (headOK_terminal k _ (by grammar_boundary))
  have rb := ih (m := nElist1) True.intro b (by child_decreases word) (rp.word ++ sf) (headOK_terminal rp _ (by grammar_boundary))
  rw [tree,tt,ts,word]
  simp only [ParsesTree,List.append_assoc]
  apply rule_ebase_after_lparen lp a
  have finish := choose_later (token_miss_on (t := RparT) (headOK_terminal k _ (by grammar_boundary)))
    (choose_first (es := [seql [tokeq SemicolonT,pnt nEseq,tokeq RparT] I])
      (sequence_head (f := I) (terminal_parse k _) (sequence_head rb (sequence_head (terminal_parse rp sf) sequence_end))))
  have run := sequence_head (f := peg_EbaseParenFn) (terminal_parse lp _)
    (sequence_head ra (sequence_head finish sequence_end))
  obtain ⟨l,wk,tk⟩ := k.terminal
  simpa [tk,peg_EbaseParenFn,tokenUtils.destLf,tokenUtils.destTOK,TK,I] using run

theorem ruleStep_nEbase : RuleStep nEbase := by
  intro c ih sf stop
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨lp,a,rp,rfl,word⟩ := parts.parts3
    exact rule_ebase_sequence c ih sf lp a rp word tree
  · obtain ⟨t,rfl,word⟩ := parts.parts1
    exact rule_ebase_tuple c ih sf t word tree
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    unfold_ebase_rule
    skip_base_nonterminal NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 on a1
    exact choose_first (sequence_head (terminal_parse a1 _) (sequence_head (terminal_parse a2 _) sequence_end))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := complete_nFQV a1 sf
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    unfold_ebase_rule
    skip_base_nonterminal NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 on a1
    iterate 4 skip_base_token a1
    exact choose_first (map_one run0)
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := complete_nConstructorName a1 sf
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    unfold_ebase_rule
    skip_base_nonterminal NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 on a1
    iterate 4 skip_base_token a1
    skip_base_nonterminal NTS_in_PEG_exprs.2.2.1 on a1
    exact choose_first (map_one run0)
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := complete_nEliteral (sf := sf) a1.valid a1.head a1.fringe
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    unfold_ebase_rule
    exact choose_first (map_one run0)
  · obtain ⟨a1,a2,a3,a4,a5,rfl,word⟩ := parts.parts5
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have pos4 := terminal_pos a5
    have run1 := ih (m := nLetDecs) True.intro a2 (by child_decreases word) (a3.word ++ (a4.word ++ (a5.word ++ sf))) (headOK_terminal a3 _ (by grammar_boundary))
    have run3 := ih (m := nEseq) True.intro a4 (by child_decreases word) (a5.word ++ sf) (headOK_terminal a5 _ (by grammar_boundary))
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    unfold_ebase_rule
    skip_base_nonterminal NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 on a1
    iterate 3 skip_base_token a1
    exact choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) (sequence_head run3 (sequence_head (terminal_parse a5 _) sequence_end)))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    unfold_ebase_rule
    skip_base_nonterminal NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 on a1
    iterate 2 skip_base_token a1
    exact choose_first (sequence_head (terminal_parse a1 _) (sequence_head (skip_optional (fails_outside NTS_in_PEG_exprs.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a2 _ (by grammar_boundary)))) (sequence_head (terminal_parse a2 _) sequence_end)))
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have run1 := ih (m := nElist1) True.intro a2 (by child_decreases word) (a3.word ++ sf) (headOK_terminal a3 _ (by grammar_boundary))
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    unfold_ebase_rule
    skip_base_nonterminal NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 on a1
    iterate 2 skip_base_token a1
    exact choose_first (sequence_head (terminal_parse a1 _) (sequence_head (take_optional run1) (sequence_head (terminal_parse a3 _) sequence_end)))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := complete_nOpID (sf := sf) a2.valid a2.head a2.fringe
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    unfold_ebase_rule
    skip_base_nonterminal NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 on a1
    iterate 4 skip_base_token a1
    skip_base_nonterminal NTS_in_PEG_exprs.2.2.1 on a1
    skip_base_nonterminal NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 on a1
    exact choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end))

set_option maxHeartbeats 4000000 in
theorem defined_rule_step (n : MMLnonT) (h : HasRule n) : RuleStep n := by
  cases n with
  | nV => exact fun c _ sf _ => complete_nV (sf := sf) c.valid c.head c.fringe
  | nUQTyOp => exact fun c _ sf _ => complete_nUQTyOp (sf := sf) c.valid c.head c.fringe
  | nUQConstructorName => exact fun c _ sf _ => complete_nUQConstructorName (sf := sf) c.valid c.head c.fringe
  | nTyvarN => exact fun c _ sf _ => complete_nTyvarN (sf := sf) c.valid c.head c.fringe
  | nTypeName => restrict_step step_nTypeName
  | nTypeList2 => exact fun c _ => (type_words_complete _ c.word rfl).2.2.2.2.2 c rfl
  | nTypeList1 => exact fun c _ => (type_words_complete _ c.word rfl).2.2.2.2.1 c rfl
  | nTypeDec => restrict_step step_nTypeDec
  | nTypeAbbrevDec => restrict_step step_nTypeAbbrevDec
  | nType => exact fun c _ => (type_words_complete _ c.word rfl).2.2.2.1 c rfl
  | nTyVarList => exact fun c _ => complete_nTyVarList c
  | nTyOp => exact fun c _ sf _ => complete_nTyOp c sf
  | nTopLevelDecs => restrict_step step_nTopLevelDecs
  | nTbaseList => restrict_step step_nTbaseList
  | nTbase => exact fun c _ => (type_words_complete _ c.word rfl).1 c rfl
  | nStructure => restrict_step step_nStructure
  | nStructName => exact fun c _ sf _ => complete_nStructName (sf := sf) c.valid c.head c.fringe
  | nSpecLineList => restrict_step step_nSpecLineList
  | nSpecLine => restrict_step step_nSpecLine
  | nSignatureValue => restrict_step step_nSignatureValue
  | nRelOps => exact fun c _ sf _ => complete_nRelOps (sf := sf) c.valid c.head c.fringe
  | nPtuple => restrict_step step_nPtuple
  | nPcons => restrict_step step_nPcons
  | nPbaseList1 => restrict_step step_nPbaseList1
  | nPbase => restrict_step step_nPbase
  | nPatternList => restrict_step step_nPatternList
  | nPattern => restrict_step step_nPattern
  | nPas => restrict_step step_nPas
  | nPapp => exact ruleStep_nPapp
  | nPType => exact fun c _ => (type_words_complete _ c.word rfl).2.2.1 c rfl
  | nPTbase => restrict_step step_nPTbase
  | nPEsfx => restrict_step step_nPEsfx
  | nPEs => restrict_step step_nPEs
  | nPE => restrict_step step_nPE
  | nPConApp => exact h.elim
  | nOptionalSignatureAscription => restrict_step step_nOptionalSignatureAscription
  | nOptTypEqn => restrict_step step_nOptTypEqn
  | nOpID => exact fun c _ sf _ => complete_nOpID (sf := sf) c.valid c.head c.fringe
  | nNonETopLevelDecs => restrict_step step_nNonETopLevelDecs
  | nMultOps => exact fun c _ sf _ => complete_nMultOps (sf := sf) c.valid c.head c.fringe
  | nModPath => exact fun c _ sf _ => complete_nModPath c sf
  | nListOps => exact fun c _ sf _ => complete_nListOps (sf := sf) c.valid c.head c.fringe
  | nLetDecs => restrict_step step_nLetDecs
  | nLetDec => restrict_step step_nLetDec
  | nFQV => exact fun c _ sf _ => complete_nFQV c sf
  | nFDecl => restrict_step step_nFDecl
  | nEtyped => restrict_step step_nEtyped
  | nEtuple => exact h.elim
  | nEseq => restrict_step step_nEseq
  | nErel => restrict_step step_nErel
  | nEmult => restrict_step step_nEmult
  | nElogicOR => restrict_step step_nElogicOR
  | nElogicAND => restrict_step step_nElogicAND
  | nEliteral => exact fun c _ sf _ => complete_nEliteral (sf := sf) c.valid c.head c.fringe
  | nElistop => restrict_step step_nElistop
  | nElist2 => exact h.elim
  | nElist1 => restrict_step step_nElist1
  | nEhandle => restrict_step step_nEhandle
  | nEcomp => restrict_step step_nEcomp
  | nEbefore => restrict_step step_nEbefore
  | nEbase => exact ruleStep_nEbase
  | nEapp => restrict_step step_nEapp
  | nEadd => restrict_step step_nEadd
  | nE => restrict_step step_nE
  | nDtypeDecls => exact h.elim
  | nDtypeDecl => restrict_step step_nDtypeDecl
  | nDtypeCons => exact h.elim
  | nDecls => restrict_step step_nDecls
  | nDecl => restrict_step step_nDecl
  | nDconstructor => restrict_step step_nDconstructor
  | nDType => exact fun c _ => (type_words_complete _ c.word rfl).2.1 c rfl
  | nConstructorName => exact fun c _ sf _ => complete_nConstructorName c sf
  | nCompOps => exact fun c _ sf _ => complete_nCompOps (sf := sf) c.valid c.head c.fringe
  | nAndFDecls => restrict_step step_nAndFDecls
  | nAddOps => exact fun c _ sf _ => complete_nAddOps (sf := sf) c.valid c.head c.fringe

theorem parse_defined_rule (n : MMLnonT) (h : HasRule n) (c : Constituent (NN n)) :
    ∀ sf, headOK (stoppers n) sf → ParsesTree n c.tree c.word sf := by
  apply defined_rule_step n h c
  intro m hm a smaller
  exact parse_defined_rule m hm a
termination_by (c.word.length, RANK n)
decreasing_by
  rcases smaller with lt | ⟨eq, lt⟩
  · exact Prod.Lex.left _ _ lt
  · rw [eq]
    exact Prod.Lex.right _ lt

end Aux.M3PartD

namespace pegComplete
open HOL tokens mlstring gram gramProps peg cmlPEG grammar location NTproperties

/- HOL4: ∀pt N pfx sfx.
    valid_lptree cmlG pt ∧ ptree_head pt = NT (mkNT N) ∧
    mkNT N ∈ FDOM cmlPEG.rules ∧
    (sfx ≠ [] ⇒ FST (HD sfx) ∈ stoppers N) ∧
    real_fringe pt = MAP (TOK ## I) pfx
    ⇒
    ∃eo.
      peg_eval cmlPEG (pfx ++ sfx, nt (mkNT N) I) (Success sfx [pt] eo) -/
theorem completeness :
    ∀ pt N pfx sfx,
        valid_lptree cmlG pt ∧ ptree_head pt = grammar.NT (mkNT N) ∧
        mkNT N ∈ FDOM cmlPEG.cmlPEG.rules ∧
        (sfx ≠ [] → Prod.fst (HD sfx) ∈ stoppers N) ∧
        real_fringe pt = MAP (PAIR_MAP TOK HOL.I) pfx
        →
        ∃ eo,
          peg_eval cmlPEG.cmlPEG (pfx ++ sfx, nt (mkNT N) HOL.I) (Success sfx [pt] eo) := by
  rintro pt n pf sf ⟨valid, head, dom, stop, fringe⟩
  exact Aux.M3PartD.parse_defined_rule n (Aux.M3PartD.hasRule_of_mem dom)
    ⟨pt, pf, valid, head, fringe⟩ sf (by rintro t l tl rfl; exact stop (by simp))

/- HOL4: valid_lptree cmlG pt1 ∧ ptree_head pt1 = NT (mkNT N) ∧
   valid_lptree cmlG pt2 ∧ ptree_head pt2 = NT (mkNT N) ∧
   mkNT N ∈ FDOM cmlPEG.rules ∧
   real_fringe pt2 = real_fringe pt1 ∧
   (∀s. s ∈ set (ptree_fringe pt1) ⇒ ∃t. s = TOK t) ⇒
     pt1 = pt2 -/
theorem cmlG_unambiguous :
    valid_lptree cmlG pt1 ∧ ptree_head pt1 = grammar.NT (mkNT N) ∧
       valid_lptree cmlG pt2 ∧ ptree_head pt2 = grammar.NT (mkNT N) ∧
       mkNT N ∈ FDOM cmlPEG.cmlPEG.rules ∧ 
       real_fringe pt2 = real_fringe pt1 ∧
       (∀ s, s ∈ LIST_TO_SET (ptree_fringe pt1) → ∃ t, s = TOK t) →
         pt1 = pt2 := by 
  rintro ⟨hv1,hh1,hv2,hh2,hd,he,ht⟩
  have flatten (pt : mlptree) : (real_fringe pt).map Prod.fst = ptree_fringe pt := by
    induction pt using parsetree.rec (motive_2 := fun ts : List mlptree =>
      (FLAT (MAP real_fringe ts)).map Prod.fst = FLAT (MAP ptree_fringe ts)) with
    | Lf p => cases p; simp [real_fringe,ptree_fringe]
    | Nd p ts ih => simpa only [real_fringe,ptree_fringe] using ih
    | nil => rfl
    | cons t ts ih it => simp [MAP,FLAT,ih,it]
  have lift (xs : List (symbol token MMLnonT × locs))
      (h : ∀ s ∈ xs.map Prod.fst, ∃ t, s = TOK t) : ∃ pfx, xs = MAP (PAIR_MAP TOK HOL.I) pfx := by
    induction xs with
    | nil => exact ⟨[],rfl⟩
    | cons p ps ih =>
      obtain ⟨s,l⟩ := p
      obtain ⟨t,rfl⟩ := h s (by simp)
      obtain ⟨tail,hh⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      exact ⟨(t,l)::tail,congrArg ((TOK t,l) :: ·) hh⟩
  obtain ⟨pfx,hp⟩ := lift (real_fringe pt1) (fun s hs => ht s (by simpa [flatten,LIST_TO_SET] using hs))
  obtain ⟨eo1,h1⟩ := completeness pt1 N pfx [] ⟨hv1,hh1,hd,by simp,hp⟩
  obtain ⟨eo2,h2⟩ := completeness pt2 N pfx [] ⟨hv2,hh2,hd,by simp,he.trans hp⟩
  have hu := Aux.M3PartD.peg_unique h2 _ h1
  simpa using (pegresult.Success.inj hu).2.1

end pegComplete
