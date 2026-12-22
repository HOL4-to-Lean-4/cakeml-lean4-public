import CakeML.Prelude.PegExec
import CakeML.Aux.M3PartA.PegWellformed
import CakeML.Aux.M3PartA.PegTotal
import CakeML.Aux.M3PartA.PegExpressions
import CakeML.Semantics.Gram
import CakeML.Semantics.TokenUtils

noncomputable section
open Classical

namespace cmlPEG
open HOL gram tokens tokenUtils mlstring location grammar peg

private abbrev Trees (α β : Type) := List (parsetree α β locs)
private abbrev TokenPEG (β ε : Type) := pegsym token β (List mlptree) ε

/- HOL4: sumID (INL x) = x ∧
  sumID (INR y) = y -/
def sumID : Sum α α → α
  | .inl x | .inr x => x

/- HOL4: mktokLf t = [Lf (TK (FST t), SND t)] -/
def mktokLf (t : token × α) : List (parsetree token MMLnonT α) := [Lf (TK t.1, t.2)]

/- HOL4: mkNd ntnm l = Nd (ntnm, ptree_list_loc l) l -/
def mkNd (ntnm : inf β) (l : Trees α β) := Nd (ntnm, ptree_list_loc l) l

/- HOL4: bindNT0 ntnm l = Nd (mkNT ntnm, ptree_list_loc l) l -/
def bindNT0 (ntnm : MMLnonT) (l : Trees α MMLnonT) := mkNd (mkNT ntnm) l

/- HOL4: bindNT ntnm l = [bindNT0 ntnm l] -/
def bindNT (ntnm : MMLnonT) (l : Trees α MMLnonT) := [bindNT0 ntnm l]

/- HOL4: mk_linfix tgt acc [] = acc ∧
  mk_linfix tgt acc [t] = acc ∧
  mk_linfix tgt acc (opt::t::rest) =
   mk_linfix tgt (mkNd tgt [acc; opt; t]) rest -/
def mk_linfix (tgt : inf β) (acc : parsetree α β locs) : Trees α β → parsetree α β locs
  | [] | [_] => acc
  | op :: t :: rest => mk_linfix tgt (mkNd tgt [acc, op, t]) rest

/- HOL4: mk_rinfix tgt [] = mkNd tgt [] ∧
  mk_rinfix tgt [t] = mkNd tgt [t] ∧
  mk_rinfix tgt (t::opt::rest) = mkNd tgt [t; opt; mk_rinfix tgt rest] -/
def mk_rinfix (tgt : inf β) : Trees α β → parsetree α β locs
  | [] => mkNd tgt []
  | [t] => mkNd tgt [t]
  | t :: op :: rest => mkNd tgt [t, op, mk_rinfix tgt rest]

/- HOL4: peg_linfix tgtnt rptsym opsym =
    seq rptsym (rpt (seq opsym rptsym (++)) FLAT)
        (λa b. case a of
                   [] => []
                  | h::_ => [mk_linfix tgtnt (mkNd tgtnt [h]) b]) -/
def peg_linfix (tgt : inf β) (rptsym opsym : pegsym τ ν (Trees α β) ε) :=
  pegsym.seq rptsym (.rpt (.seq opsym rptsym (· ++ ·)) FLAT) (fun a b =>
    match a with
    | [] => []
    | h :: _ => [mk_linfix tgt (mkNd tgt [h]) b])

/- HOL4: choicel [] = not (empty []) [] ∧
  choicel (h::t) = choice h (choicel t) sumID -/
def choicel : List (pegsym α β (List γ) ε) → pegsym α β (List γ) ε
  | [] => .not (.empty []) []
  | h :: t => .choice h (choicel t) sumID

/- HOL4: pegf sym f = seq sym (empty []) (λl1 l2. f l1) -/
def pegf (sym : pegsym α β (List γ) ε) (f : List γ → List γ) : pegsym α β (List γ) ε :=
  .seq sym (.empty []) (fun l _ => f l)

/- HOL4: seql l f = pegf (FOLDR (\p acc. seq p acc (++)) (empty []) l) f -/
def seql (l : List (pegsym α β (List γ) ε)) (f : List γ → List γ) :=
  pegf (l.foldr (fun p acc => .seq p acc (· ++ ·)) (.empty [])) f

/- HOL4: try sym = choicel [sym; empty []] -/
def «try» (sym : pegsym α β (List γ) ε) := choicel [sym, .empty []]

/- HOL4: tokeq t = tok ((=) t) mktokLf -/
def tokeq (t : token) : TokenPEG β ε := .tok (t = ·) mktokLf

/- HOL4: tokSymP P =
    tok (λt. (do s <- destSymbolT t; assert (P s) od) = SOME ()) mktokLf -/
def tokSymP (P : mlstring → Prop) : TokenPEG β ε :=
  .tok (fun t => ∃ s, destSymbolT t = some s ∧ P s) mktokLf

/- HOL4: pnt ntsym = nt (mkNT ntsym) I -/
def pnt (ntsym : MMLnonT) : pegsym α MMLnonT γ ε := .nt (mkNT ntsym) HOL.I

/- HOL4: peg_UQConstructorName =
    tok (λt. do s <- destAlphaT t ;
                assert (s ≠ «» ∧ isUpper (strsub s 0))
             od = SOME ())
        (bindNT nUQConstructorName o mktokLf) -/
def peg_UQConstructorName : TokenPEG β ε :=
  .tok (fun t => ∃ s, destAlphaT t = some s ∧ s ≠ mlit "" ∧ isUpper (strsub s 0))
    (bindNT nUQConstructorName ∘ mktokLf)

/- HOL4: peg_TypeDec =
    seq (tokeq DatatypeT)
        (peg_linfix (mkNT nDtypeDecls) (pnt nDtypeDecl)
                    (tokeq AndT))
        (λl1 l2. bindNT nTypeDec (l1 ++ l2)) -/
def peg_TypeDec : TokenPEG MMLnonT ε :=
  .seq (tokeq DatatypeT) (peg_linfix (mkNT nDtypeDecls) (pnt nDtypeDecl) (tokeq AndT))
    (fun a b => bindNT nTypeDec (a ++ b))

/- HOL4: peg_V =
   choicel [tok (λt.
                  do s <- destAlphaT t;
                     assert(s ∉ {«before»; «div»; «mod»; «o»} ∧
                            s ≠ «» ∧ ¬isUpper (strsub s 0))
                  od = SOME ())
                (bindNT nV o mktokLf);
            pegf (tokSymP (validPrefixSym ∘ explode)) (bindNT nV)] -/
def peg_V : TokenPEG β ε :=
  choicel [.tok (fun t => ∃ s, destAlphaT t = some s ∧ s ∉ [mlit "before", mlit "div", mlit "mod", mlit "o"] ∧
      s ≠ mlit "" ∧ ¬ isUpper (strsub s 0)) (bindNT nV ∘ mktokLf),
    pegf (tokSymP (validPrefixSym ∘ explode)) (bindNT nV)]

/- HOL4: peg_longV = tok (λt. do
                        (str,s) <- destLongidT t;
                        assert(s <> «» ∧ (isAlpha (strsub s 0) ⇒ ¬isUpper (strsub s 0)))
                       od = SOME ())
                  (bindNT nFQV o mktokLf) -/
def peg_longV : TokenPEG β ε :=
  .tok (fun t => ∃ path s, destLongidT t = some (path, s) ∧ s ≠ mlit "" ∧
    (isAlpha (strsub s 0) → ¬ isUpper (strsub s 0))) (bindNT nFQV ∘ mktokLf)

/- HOL4: peg_EbaseParenFn l =
    case l of
      [lp; es; rp] => [mkNd (mkNT nEbase) [lp; mkNd (mkNT nEseq) [es]; rp]]
    | [lp; e; sep; es; rp] =>
      (case destLf sep of
         NONE => []
       | SOME t =>
         (case destTOK t of
            NONE => []
          | SOME t =>
            if t = CommaT then
              [
                mkNd (mkNT nEbase) [
                  mkNd (mkNT nEtuple) [lp; mkNd (mkNT nElist2) [e; sep; es]; rp]
                ]
              ]
            else
              [
                mkNd (mkNT nEbase) [lp; mkNd (mkNT nEseq) [e; sep; es]; rp]
              ]))
    | _ => [] -/
def peg_EbaseParenFn : List mlptree → List mlptree
  | [lp, es, rp] => [mkNd (mkNT nEbase) [lp, mkNd (mkNT nEseq) [es], rp]]
  | [lp, e, sep, es, rp] =>
    match (tokenUtils.destLf sep).bind tokenUtils.destTOK with
    | none => []
    | some t =>
      if t = CommaT then
        [mkNd (mkNT nEbase) [mkNd (mkNT nEtuple) [lp, mkNd (mkNT nElist2) [e, sep, es], rp]]]
      else [mkNd (mkNT nEbase) [lp, mkNd (mkNT nEseq) [e, sep, es], rp]]
  | _ => []

/- HOL4: peg_EbaseParen =
    seql [tokeq LparT; pnt nE;
          choicel [tokeq RparT;
                   seql [tokeq CommaT; pnt nElist1; tokeq RparT] I;
                   seql [tokeq SemicolonT; pnt nEseq; tokeq RparT] I]]
         peg_EbaseParenFn -/
def peg_EbaseParen : TokenPEG MMLnonT ε :=
  seql [tokeq LparT, pnt nE, choicel [tokeq RparT,
    seql [tokeq CommaT, pnt nElist1, tokeq RparT] HOL.I,
    seql [tokeq SemicolonT, pnt nEseq, tokeq RparT] HOL.I]] peg_EbaseParenFn

/- HOL4: peg_StructName =
    tok (λt. do s <- destAlphaT t ;
                assert (s ≠ «»)
             od = SOME ())
        (bindNT nStructName o mktokLf) -/
def peg_StructName : TokenPEG β ε :=
  .tok (fun t => ∃ s, destAlphaT t = some s ∧ s ≠ mlit "") (bindNT nStructName ∘ mktokLf)

/- HOL4: ptPapply0 c [] = []  ∧
  ptPapply0 c [pb_pt] = bindNT nPapp [c; pb_pt] ∧
  ptPapply0 c (pb::pbs) = ptPapply0 (bindNT0 nPConApp [c;pb]) pbs -/
def ptPapply0 (c : parsetree α MMLnonT locs) : Trees α MMLnonT → Trees α MMLnonT
  | [] => []
  | [pb] => bindNT nPapp [c, pb]
  | pb :: next :: rest => ptPapply0 (bindNT0 nPConApp [c, pb]) (next :: rest)

/- HOL4: ptPapply [] = []  ∧
  ptPapply [_] = []  ∧
  ptPapply (c::rest) = ptPapply0 (bindNT0 nPConApp [c]) rest -/
def ptPapply : Trees α MMLnonT → Trees α MMLnonT
  | [] | [_] => []
  | c :: p :: rest => ptPapply0 (bindNT0 nPConApp [c]) (p :: rest)

/- HOL4: cmlPEG = <|
    anyEOF := "Didn't expect an EOF";
    tokFALSE := "Failed to see expected token";
    tokEOF := "Failed to see expected token; saw EOF instead";
    notFAIL := "Not combinator failed";
    start := pnt nTopLevelDecs;
    rules := FEMPTY |++
             [(mkNT nV, peg_V);
              (mkNT nTyvarN, pegf (tok isTyvarT mktokLf) (bindNT nTyvarN));
              (mkNT nFQV, choicel [pegf (pnt nV) (bindNT nFQV); peg_longV]);
              (mkNT nEapp,
               seql [pnt nEbase; rpt (pnt nEbase) FLAT]
                    (λl.
                       case l of
                         [] => []
                       | h::t => [FOLDL (λa b. mkNd (mkNT nEapp) [a;b])
                                        (mkNd (mkNT nEapp) [h]) t]));
              (mkNT nElist1,
               seql [pnt nE; try (seql [tokeq CommaT; pnt nElist1] I)]
                    (bindNT nElist1));
              (mkNT nMultOps,
               pegf (
                 choicel (
                   tokSymP (validMultSym ∘ explode) ::
                   MAP tokeq [StarT; AlphaT «mod»; AlphaT «div»]
                 )
               ) (bindNT nMultOps));
              (mkNT nAddOps, pegf (tokSymP (validAddSym ∘ explode)) (bindNT nAddOps));
              (mkNT nRelOps,
               pegf (choicel [tokeq EqualsT; tokSymP (validRelSym ∘ explode)])
                    (bindNT nRelOps));
              (mkNT nListOps, pegf (tokSymP (validListSym ∘ explode)) (bindNT nListOps));
              (mkNT nCompOps, pegf (choicel [tokeq (SymbolT «:=»);
                                             tokeq (AlphaT «o»)])
                                   (bindNT nCompOps));
              (mkNT nOpID,
               choicel [tok (λt. do
                                   (str,s) <- destLongidT t;
                                   assert(s ≠ «»)
                                 od = SOME ()) (bindNT nOpID o mktokLf);
                        tok (λt. do
                                   s <- destSymbolT t;
                                   assert (s ≠ «»)
                                 od = SOME ()) (bindNT nOpID o mktokLf);
                        tok (λt. do
                                   s <- destAlphaT t;
                                   assert (s ≠ «»)
                                 od = SOME ()) (bindNT nOpID o mktokLf);
                        pegf (tokeq StarT) (bindNT nOpID);
                        pegf (tokeq EqualsT) (bindNT nOpID);
              ]);
              (mkNT nEliteral,
               choicel [tok isInt (bindNT nEliteral o mktokLf);
                        tok isString (bindNT nEliteral o mktokLf);
                        tok isCharT (bindNT nEliteral o mktokLf);
                        tok isWordT (bindNT nEliteral o mktokLf);
                        tok (IS_SOME o destFFIT) (bindNT nEliteral o mktokLf)]);
              (mkNT nEbase,
               choicel [pegf (pnt nEliteral) (bindNT nEbase);
                        seql [tokeq LparT; tokeq RparT] (bindNT nEbase);
                        peg_EbaseParen;
                        seql [tokeq LbrackT; try (pnt nElist1); tokeq RbrackT]
                             (bindNT nEbase);
                        seql [tokeq LetT; pnt nLetDecs; tokeq InT; pnt nEseq;
                              tokeq EndT] (bindNT nEbase);
                        pegf (pnt nFQV) (bindNT nEbase);
                        pegf (pnt nConstructorName) (bindNT nEbase);
                        seql [tokeq OpT; pnt nOpID] (bindNT nEbase);
              ]);
              (mkNT nEseq,
               seql [pnt nE; try (seql [tokeq SemicolonT; pnt nEseq] I)]
                    (bindNT nEseq));
              (mkNT nEmult,
               peg_linfix (mkNT nEmult) (pnt nEapp) (pnt nMultOps));
              (mkNT nEadd, peg_linfix (mkNT nEadd) (pnt nEmult) (pnt nAddOps));
              (mkNT nElistop,
               seql [pnt nEadd; try (seql [pnt nListOps; pnt nElistop] I)]
                    (bindNT nElistop));
              (mkNT nErel, peg_linfix (mkNT nErel) (pnt nElistop) (pnt nRelOps));
              (mkNT nEcomp, peg_linfix (mkNT nEcomp) (pnt nErel)
                                       (pnt nCompOps));
              (mkNT nEbefore, peg_linfix (mkNT nEbefore) (pnt nEcomp)
                                         (tokeq (AlphaT «before»)));
              (mkNT nEtyped, seql [pnt nEbefore;
                                   try (seql [tokeq ColonT; pnt nType] I)]
                                  (bindNT nEtyped));
              (mkNT nElogicAND,
               peg_linfix (mkNT nElogicAND) (pnt nEtyped)
                          (tokeq AndalsoT));
              (mkNT nElogicOR,
               peg_linfix (mkNT nElogicOR) (pnt nElogicAND)
                          (tokeq OrelseT));
              (mkNT nEhandle,
               seql [pnt nElogicOR;
                     try (seql [tokeq HandleT; pnt nPEs] I)]
                    (bindNT nEhandle)
              );
              (mkNT nE,
               choicel [seql [tokeq RaiseT; pnt nE] (bindNT nE);
                        pegf (pnt nEhandle) (bindNT nE);
                        seql [tokeq IfT; pnt nE; tokeq ThenT; pnt nE;
                              tokeq ElseT; pnt nE]
                             (bindNT nE);
                        seql [tokeq FnT; pnt nPattern; tokeq DarrowT; pnt nE]
                             (bindNT nE);
                        seql [tokeq CaseT; pnt nE; tokeq OfT; pnt nPEs]
                             (bindNT nE)]);
              (mkNT nPEs,
               seql [pnt nPattern; tokeq DarrowT; pnt nPE] (bindNT nPEs));
              (mkNT nPE,
               choicel [seql [tokeq IfT; pnt nE; tokeq ThenT; pnt nE;
                              tokeq ElseT; pnt nPE]
                             (bindNT nPE);
                        seql [tokeq CaseT; pnt nE; tokeq OfT; pnt nPEs]
                             (bindNT nPE);
                        seql [tokeq FnT; pnt nPattern; tokeq DarrowT; pnt nE]
                             (bindNT nPE);
                        seql [tokeq RaiseT; pnt nPE] (bindNT nPE);
                        seql [pnt nElogicOR; pnt nPEsfx] (bindNT nPE)]);
              (mkNT nPEsfx,
               choicel [seql [tokeq HandleT; pnt nPEs] (bindNT nPEsfx);
                        seql [tokeq BarT; pnt nPEs] (bindNT nPEsfx);
                        pegf (empty []) (bindNT nPEsfx)]);
              (mkNT nAndFDecls,
               peg_linfix (mkNT nAndFDecls) (pnt nFDecl) (tokeq AndT));
              (mkNT nFDecl,
               seql [pnt nV; pnt nPbaseList1;
                     try (seql [tokeq ColonT; pnt nType] I); tokeq EqualsT; pnt nE]
                    (bindNT nFDecl));
              (mkNT nPbaseList1,
               seql [pnt nPbase; try (pnt nPbaseList1)]
                    (bindNT nPbaseList1));
              (mkNT nType,
               seql [pnt nPType; try (seql [tokeq ArrowT; pnt nType] I)]
                    (bindNT nType));
              (mkNT nDType,
               seql [pnt nTbase; rpt (pnt nTyOp) FLAT]
                    (λsubs.
                       case subs of
                           [] => []
                         | h::t => [FOLDL (λa b. mkNd (mkNT nDType) [a; b])
                                          (mkNd (mkNT nDType) [h]) t]));
              (mkNT nTbase,
               choicel [
                 seql [tokeq LparT; pnt nType; tokeq RparT] (bindNT nTbase);
                 seql [tokeq LparT; pnt nTypeList2; tokeq RparT; pnt nTyOp]
                      (bindNT nTbase);
                 tok isTyvarT (bindNT nTbase o mktokLf);
                 pegf (pnt nTyOp) (bindNT nTbase)
               ]);
              (mkNT nPTbase,
               choicel [
                 seql [tokeq LparT; pnt nType; tokeq RparT] (bindNT nPTbase);
                 tok isTyvarT (bindNT nPTbase o mktokLf);
                 pegf (pnt nTyOp) (bindNT nPTbase)
               ]);
              (mkNT nTypeList2,
               seql [pnt nType; tokeq CommaT; pnt nTypeList1]
                    (bindNT nTypeList2));
              (mkNT nTypeList1,
               seql [pnt nType; try (seql [tokeq CommaT; pnt nTypeList1] I)]
                    (bindNT nTypeList1));
              (mkNT nTbaseList,
               pegf (try (seql [pnt nPTbase; pnt nTbaseList] I))
                    (bindNT nTbaseList));
              (mkNT nTyOp,
               pegf (choicel [pnt nUQTyOp; tok isLongidT mktokLf])
                    (bindNT nTyOp));
              (mkNT nUQTyOp,
               pegf (tok isAlphaSym mktokLf) (bindNT nUQTyOp));
              (mkNT nPType,
               seql [pnt nDType; try (seql [tokeq StarT; pnt nPType] I)]
                    (bindNT nPType));
              (mkNT nTypeName,
               choicel [pegf (pnt nUQTyOp) (bindNT nTypeName);
                        seql [tokeq LparT; pnt nTyVarList;
                              tokeq RparT; pnt nUQTyOp] (bindNT nTypeName);
                        seql [tok isTyvarT mktokLf; pnt nUQTyOp]
                             (bindNT nTypeName)
                       ]);
              (mkNT nTyVarList,
               peg_linfix (mkNT nTyVarList) (pnt nTyvarN) (tokeq CommaT));
              (mkNT nTypeDec, peg_TypeDec);
              (mkNT nDtypeDecl,
               seql [pnt nTypeName;
                     tokeq EqualsT;
                     peg_linfix (mkNT nDtypeCons) (pnt nDconstructor) (tokeq BarT)]
                    (bindNT nDtypeDecl));
              (mkNT nDconstructor,
               seql [pnt nUQConstructorName; pnt nTbaseList]
                    (bindNT nDconstructor));
              (mkNT nUQConstructorName, peg_UQConstructorName);
              (mkNT nConstructorName,
               choicel [
                 pegf (pnt nUQConstructorName) (bindNT nConstructorName);
                 tok (λt. do
                            (str,s) <- destLongidT t;
                            assert(s <> «» ∧
                                   isAlpha (strsub s 0) ∧
                                   isUpper (strsub s 0))
                          od = SOME ())
                     (bindNT nConstructorName o mktokLf)]);
              (mkNT nPbase,
               pegf
                 (choicel [pnt nV; pnt nConstructorName; tok isInt mktokLf;
                           tok isString mktokLf; tok isCharT mktokLf;
                           pnt nPtuple; tokeq UnderbarT;
                           seql [tokeq LbrackT; try (pnt nPatternList);
                                 tokeq RbrackT] I;
                           seql [tokeq OpT; pnt nOpID] I])
                 (bindNT nPbase));
              (mkNT nPapp,
               choicel [seql [pnt nConstructorName; rpt (pnt nPbase) FLAT]
                         (λpts. if LENGTH pts = 1 then
                                   bindNT nPapp (bindNT nPbase pts)
                                 else
                                   case pts of
                                       [] =>  []
                                     | [c] =>  []
                                     | _ => ptPapply pts
                         );
                        pegf (pnt nPbase) (bindNT nPapp)
              ]);
              (mkNT nPcons,
               seql [pnt nPapp;
                     try (seql [tokeq (SymbolT «::»); pnt nPcons] I)]
                    (bindNT nPcons));
              (mkNT nPas,
               seql [try (seql [pnt nV; tokeq AsT] I);
                     pnt nPcons]
                    (bindNT nPas));
              (mkNT nPattern,
               seql [pnt nPas; try (seql [tokeq ColonT; pnt nType] I)]
                    (bindNT nPattern));
              (mkNT nPatternList,
               seql [pnt nPattern;
                     try (seql [tokeq CommaT; pnt nPatternList] I)]
                    (bindNT nPatternList));
              (mkNT nPtuple,
               choicel [seql [tokeq LparT; tokeq RparT] (bindNT nPtuple);
                        seql [tokeq LparT; pnt nPatternList; tokeq RparT]
                             (bindNT nPtuple)]);
              (mkNT nLetDec,
               choicel [seql [tokeq ValT; pnt nPattern; tokeq EqualsT; pnt nE]
                             (bindNT nLetDec);
                        seql [tokeq FunT; pnt nAndFDecls] (bindNT nLetDec);
                        seql [tokeq OpenT; pnt nModPath]
                             (bindNT nLetDec)]);
              (mkNT nLetDecs,
               choicel [seql [pnt nLetDec; pnt nLetDecs] (bindNT nLetDecs);
                        seql [tokeq SemicolonT; pnt nLetDecs] (bindNT nLetDecs);
                        pegf (empty []) (bindNT nLetDecs)]);
              (mkNT nDecl,
               choicel [
                 seql [tokeq ValT; pnt nPattern; tokeq EqualsT; pnt nE]
                      (bindNT nDecl);
                 seql [tokeq FunT; pnt nAndFDecls] (bindNT nDecl);
                 seql [tokeq ExceptionT; pnt nDconstructor] (bindNT nDecl);
                 seql [tokeq LocalT; pnt nDecls; tokeq InT; pnt nDecls;
                       tokeq EndT] (bindNT nDecl);
                 seql [pnt nTypeDec] (bindNT nDecl);
                 seql [pnt nTypeAbbrevDec] (bindNT nDecl);
                 seql [tokeq OpenT; pnt nModPath]
                      (bindNT nDecl);
                 seql [pnt nStructure] (bindNT nDecl);
               ]);
              (mkNT nTypeAbbrevDec,
               seql [tokeq TypeT; pnt nTypeName; tokeq EqualsT; pnt nType]
                    (bindNT nTypeAbbrevDec));
              (mkNT nDecls,
               choicel [seql [pnt nDecl; pnt nDecls] (bindNT nDecls);
                        seql [tokeq SemicolonT; pnt nDecls] (bindNT nDecls);
                        pegf (empty []) (bindNT nDecls)]);
              (mkNT nOptTypEqn,
               choicel [seql [tokeq EqualsT; pnt nType] (bindNT nOptTypEqn);
                        pegf (empty []) (bindNT nOptTypEqn)]);
              (mkNT nSpecLine,
               choicel [seql [tokeq ValT; pnt nV; tokeq ColonT; pnt nType]
                             (bindNT nSpecLine);
                        seql [tokeq TypeT; pnt nTypeName; pnt nOptTypEqn]
                             (bindNT nSpecLine);
                        seql [tokeq ExceptionT; pnt nDconstructor] (bindNT nSpecLine);
                        pegf (pnt nTypeDec) (bindNT nSpecLine)]);
              (mkNT nSpecLineList,
               choicel [seql [pnt nSpecLine; pnt nSpecLineList]
                             (bindNT nSpecLineList);
                        seql [tokeq SemicolonT; pnt nSpecLineList]
                             (bindNT nSpecLineList);
                        pegf (empty []) (bindNT nSpecLineList)]);
              (mkNT nSignatureValue,
               seql [tokeq SigT; pnt nSpecLineList; tokeq EndT]
                    (bindNT nSignatureValue));
              (mkNT nOptionalSignatureAscription,
               pegf (try (seql [tokeq SealT; pnt nSignatureValue] I))
                    (bindNT nOptionalSignatureAscription));
              (mkNT nStructName, peg_StructName);
              (mkNT nModPath,
               pegf (choicel [pnt nStructName; tok isLongModidT mktokLf])
                    (bindNT nModPath));
              (mkNT nStructure,
               seql [tokeq StructureT; pnt nStructName; pnt nOptionalSignatureAscription;
                     tokeq EqualsT; tokeq StructT; pnt nDecls; tokeq EndT]
                    (bindNT nStructure));
              (mkNT nTopLevelDecs,
               choicel [
                 seql [pnt nE; tokeq SemicolonT; pnt nTopLevelDecs]
                      (bindNT nTopLevelDecs);
                 seql [pnt nDecl; pnt nNonETopLevelDecs]
                      (bindNT nTopLevelDecs);
                 seql [tokeq SemicolonT; pnt nTopLevelDecs]
                      (bindNT nTopLevelDecs);
                 pegf (empty []) (bindNT nTopLevelDecs)]);
              (mkNT nNonETopLevelDecs,
               choicel [
                 seql [pnt nDecl; pnt nNonETopLevelDecs]
                      (bindNT nNonETopLevelDecs);
                 seql [tokeq SemicolonT; pnt nTopLevelDecs]
                      (bindNT nNonETopLevelDecs);
                 pegf (empty []) (bindNT nNonETopLevelDecs)]);
             ] |> -/
set_option maxRecDepth 8192 in
def cmlPEG : peg.peg token MMLnonT (List mlptree) HOL.string :=
  { anyEOF := lit "Didn't expect an EOF"
    tokFALSE := lit "Failed to see expected token"
    tokEOF := lit "Failed to see expected token; saw EOF instead"
    notFAIL := lit "Not combinator failed"
    start := pnt nTopLevelDecs
    rules := FUPDATE_LIST FEMPTY [
      (mkNT nV, peg_V),
      (mkNT nTyvarN, pegf (pegsym.tok isTyvarT mktokLf) (bindNT nTyvarN)),
      (mkNT nFQV, choicel [pegf (pnt nV) (bindNT nFQV), peg_longV]),
      (mkNT nEapp,
        seql [pnt nEbase, pegsym.rpt (pnt nEbase) FLAT]
             (fun l => match l with
          | [] => []
          | h :: t => [FOLDL (fun a b => mkNd (mkNT nEapp) [a, b]) (mkNd (mkNT nEapp) [h]) t])),
      (mkNT nElist1,
        seql [pnt nE, «try» (seql [tokeq CommaT, pnt nElist1] HOL.I)]
             (bindNT nElist1)),
      (mkNT nMultOps,
        pegf (
          choicel (
            tokSymP (validMultSym ∘ explode) ::
            MAP tokeq [StarT, AlphaT (mlit "mod"), AlphaT (mlit "div")]
          )
        ) (bindNT nMultOps)),
      (mkNT nAddOps, pegf (tokSymP (validAddSym ∘ explode)) (bindNT nAddOps)),
      (mkNT nRelOps,
        pegf (choicel [tokeq EqualsT, tokSymP (validRelSym ∘ explode)])
             (bindNT nRelOps)),
      (mkNT nListOps, pegf (tokSymP (validListSym ∘ explode)) (bindNT nListOps)),
      (mkNT nCompOps, pegf (choicel [tokeq (SymbolT (mlit ":=")),
                                      tokeq (AlphaT (mlit "o"))])
                            (bindNT nCompOps)),
      (mkNT nOpID,
        choicel [pegsym.tok (fun t => ∃ path s, destLongidT t = some (path, s) ∧ s ≠ mlit "") (bindNT nOpID ∘ mktokLf),
                 pegsym.tok (fun t => ∃ s, destSymbolT t = some s ∧ s ≠ mlit "") (bindNT nOpID ∘ mktokLf),
                 pegsym.tok (fun t => ∃ s, destAlphaT t = some s ∧ s ≠ mlit "") (bindNT nOpID ∘ mktokLf),
                 pegf (tokeq StarT) (bindNT nOpID),
                 pegf (tokeq EqualsT) (bindNT nOpID)]),
      (mkNT nEliteral,
        choicel [pegsym.tok isInt (bindNT nEliteral ∘ mktokLf),
                 pegsym.tok isString (bindNT nEliteral ∘ mktokLf),
                 pegsym.tok isCharT (bindNT nEliteral ∘ mktokLf),
                 pegsym.tok isWordT (bindNT nEliteral ∘ mktokLf),
                 pegsym.tok (IS_SOME ∘ destFFIT) (bindNT nEliteral ∘ mktokLf)]),
      (mkNT nEbase,
        choicel [pegf (pnt nEliteral) (bindNT nEbase),
                 seql [tokeq LparT, tokeq RparT] (bindNT nEbase),
                 peg_EbaseParen,
                 seql [tokeq LbrackT, «try» (pnt nElist1), tokeq RbrackT]
                      (bindNT nEbase),
                 seql [tokeq LetT, pnt nLetDecs, tokeq InT, pnt nEseq,
                       tokeq EndT] (bindNT nEbase),
                 pegf (pnt nFQV) (bindNT nEbase),
                 pegf (pnt nConstructorName) (bindNT nEbase),
                 seql [tokeq OpT, pnt nOpID] (bindNT nEbase)]),
      (mkNT nEseq,
        seql [pnt nE, «try» (seql [tokeq SemicolonT, pnt nEseq] HOL.I)]
             (bindNT nEseq)),
      (mkNT nEmult,
        peg_linfix (mkNT nEmult) (pnt nEapp) (pnt nMultOps)),
      (mkNT nEadd, peg_linfix (mkNT nEadd) (pnt nEmult) (pnt nAddOps)),
      (mkNT nElistop,
        seql [pnt nEadd, «try» (seql [pnt nListOps, pnt nElistop] HOL.I)]
             (bindNT nElistop)),
      (mkNT nErel, peg_linfix (mkNT nErel) (pnt nElistop) (pnt nRelOps)),
      (mkNT nEcomp, peg_linfix (mkNT nEcomp) (pnt nErel)
                                (pnt nCompOps)),
      (mkNT nEbefore, peg_linfix (mkNT nEbefore) (pnt nEcomp)
                                  (tokeq (AlphaT (mlit "before")))),
      (mkNT nEtyped, seql [pnt nEbefore,
                            «try» (seql [tokeq ColonT, pnt nType] HOL.I)]
                           (bindNT nEtyped)),
      (mkNT nElogicAND,
        peg_linfix (mkNT nElogicAND) (pnt nEtyped)
                   (tokeq AndalsoT)),
      (mkNT nElogicOR,
        peg_linfix (mkNT nElogicOR) (pnt nElogicAND)
                   (tokeq OrelseT)),
      (mkNT nEhandle,
        seql [pnt nElogicOR,
              «try» (seql [tokeq HandleT, pnt nPEs] HOL.I)]
             (bindNT nEhandle)
       ),
      (mkNT nE,
        choicel [seql [tokeq RaiseT, pnt nE] (bindNT nE),
                 pegf (pnt nEhandle) (bindNT nE),
                 seql [tokeq IfT, pnt nE, tokeq ThenT, pnt nE,
                       tokeq ElseT, pnt nE]
                      (bindNT nE),
                 seql [tokeq FnT, pnt nPattern, tokeq DarrowT, pnt nE]
                      (bindNT nE),
                 seql [tokeq CaseT, pnt nE, tokeq OfT, pnt nPEs]
                      (bindNT nE)]),
      (mkNT nPEs,
        seql [pnt nPattern, tokeq DarrowT, pnt nPE] (bindNT nPEs)),
      (mkNT nPE,
        choicel [seql [tokeq IfT, pnt nE, tokeq ThenT, pnt nE,
                       tokeq ElseT, pnt nPE]
                      (bindNT nPE),
                 seql [tokeq CaseT, pnt nE, tokeq OfT, pnt nPEs]
                      (bindNT nPE),
                 seql [tokeq FnT, pnt nPattern, tokeq DarrowT, pnt nE]
                      (bindNT nPE),
                 seql [tokeq RaiseT, pnt nPE] (bindNT nPE),
                 seql [pnt nElogicOR, pnt nPEsfx] (bindNT nPE)]),
      (mkNT nPEsfx,
        choicel [seql [tokeq HandleT, pnt nPEs] (bindNT nPEsfx),
                 seql [tokeq BarT, pnt nPEs] (bindNT nPEsfx),
                 pegf (pegsym.empty []) (bindNT nPEsfx)]),
      (mkNT nAndFDecls,
        peg_linfix (mkNT nAndFDecls) (pnt nFDecl) (tokeq AndT)),
      (mkNT nFDecl,
        seql [pnt nV, pnt nPbaseList1,
              «try» (seql [tokeq ColonT, pnt nType] HOL.I), tokeq EqualsT, pnt nE]
             (bindNT nFDecl)),
      (mkNT nPbaseList1,
        seql [pnt nPbase, «try» (pnt nPbaseList1)]
             (bindNT nPbaseList1)),
      (mkNT nType,
        seql [pnt nPType, «try» (seql [tokeq ArrowT, pnt nType] HOL.I)]
             (bindNT nType)),
      (mkNT nDType,
        seql [pnt nTbase, pegsym.rpt (pnt nTyOp) FLAT]
             (fun l => match l with
          | [] => []
          | h :: t => [FOLDL (fun a b => mkNd (mkNT nDType) [a, b]) (mkNd (mkNT nDType) [h]) t])),
      (mkNT nTbase,
        choicel [
          seql [tokeq LparT, pnt nType, tokeq RparT] (bindNT nTbase),
          seql [tokeq LparT, pnt nTypeList2, tokeq RparT, pnt nTyOp]
               (bindNT nTbase),
          pegsym.tok isTyvarT (bindNT nTbase ∘ mktokLf),
          pegf (pnt nTyOp) (bindNT nTbase)
        ]),
      (mkNT nPTbase,
        choicel [
          seql [tokeq LparT, pnt nType, tokeq RparT] (bindNT nPTbase),
          pegsym.tok isTyvarT (bindNT nPTbase ∘ mktokLf),
          pegf (pnt nTyOp) (bindNT nPTbase)
        ]),
      (mkNT nTypeList2,
        seql [pnt nType, tokeq CommaT, pnt nTypeList1]
             (bindNT nTypeList2)),
      (mkNT nTypeList1,
        seql [pnt nType, «try» (seql [tokeq CommaT, pnt nTypeList1] HOL.I)]
             (bindNT nTypeList1)),
      (mkNT nTbaseList,
        pegf («try» (seql [pnt nPTbase, pnt nTbaseList] HOL.I))
             (bindNT nTbaseList)),
      (mkNT nTyOp,
        pegf (choicel [pnt nUQTyOp, pegsym.tok isLongidT mktokLf])
             (bindNT nTyOp)),
      (mkNT nUQTyOp,
        pegf (pegsym.tok isAlphaSym mktokLf) (bindNT nUQTyOp)),
      (mkNT nPType,
        seql [pnt nDType, «try» (seql [tokeq StarT, pnt nPType] HOL.I)]
             (bindNT nPType)),
      (mkNT nTypeName,
        choicel [pegf (pnt nUQTyOp) (bindNT nTypeName),
                 seql [tokeq LparT, pnt nTyVarList,
                       tokeq RparT, pnt nUQTyOp] (bindNT nTypeName),
                 seql [pegsym.tok isTyvarT mktokLf, pnt nUQTyOp]
                      (bindNT nTypeName)
                ]),
      (mkNT nTyVarList,
        peg_linfix (mkNT nTyVarList) (pnt nTyvarN) (tokeq CommaT)),
      (mkNT nTypeDec, peg_TypeDec),
      (mkNT nDtypeDecl,
        seql [pnt nTypeName,
              tokeq EqualsT,
              peg_linfix (mkNT nDtypeCons) (pnt nDconstructor) (tokeq BarT)]
             (bindNT nDtypeDecl)),
      (mkNT nDconstructor,
        seql [pnt nUQConstructorName, pnt nTbaseList]
             (bindNT nDconstructor)),
      (mkNT nUQConstructorName, peg_UQConstructorName),
      (mkNT nConstructorName,
        choicel [
          pegf (pnt nUQConstructorName) (bindNT nConstructorName),
          pegsym.tok (fun t => ∃ path s, destLongidT t = some (path, s) ∧ s ≠ mlit "" ∧ isAlpha (strsub s 0) ∧ isUpper (strsub s 0))
              (bindNT nConstructorName ∘ mktokLf)]),
      (mkNT nPbase,
        pegf
          (choicel [pnt nV, pnt nConstructorName, pegsym.tok isInt mktokLf,
                    pegsym.tok isString mktokLf, pegsym.tok isCharT mktokLf,
                    pnt nPtuple, tokeq UnderbarT,
                    seql [tokeq LbrackT, «try» (pnt nPatternList),
                          tokeq RbrackT] HOL.I,
                    seql [tokeq OpT, pnt nOpID] HOL.I])
          (bindNT nPbase)),
      (mkNT nPapp,
        choicel [seql [pnt nConstructorName, pegsym.rpt (pnt nPbase) FLAT]
                  (fun pts => if pts.length = 1 then bindNT nPapp (bindNT nPbase pts) else ptPapply pts
                  ),
                 pegf (pnt nPbase) (bindNT nPapp)
       ]),
      (mkNT nPcons,
        seql [pnt nPapp,
              «try» (seql [tokeq (SymbolT (mlit "::")), pnt nPcons] HOL.I)]
             (bindNT nPcons)),
      (mkNT nPas,
        seql [«try» (seql [pnt nV, tokeq AsT] HOL.I),
              pnt nPcons]
             (bindNT nPas)),
      (mkNT nPattern,
        seql [pnt nPas, «try» (seql [tokeq ColonT, pnt nType] HOL.I)]
             (bindNT nPattern)),
      (mkNT nPatternList,
        seql [pnt nPattern,
              «try» (seql [tokeq CommaT, pnt nPatternList] HOL.I)]
             (bindNT nPatternList)),
      (mkNT nPtuple,
        choicel [seql [tokeq LparT, tokeq RparT] (bindNT nPtuple),
                 seql [tokeq LparT, pnt nPatternList, tokeq RparT]
                      (bindNT nPtuple)]),
      (mkNT nLetDec,
        choicel [seql [tokeq ValT, pnt nPattern, tokeq EqualsT, pnt nE]
                      (bindNT nLetDec),
                 seql [tokeq FunT, pnt nAndFDecls] (bindNT nLetDec),
                 seql [tokeq OpenT, pnt nModPath]
                      (bindNT nLetDec)]),
      (mkNT nLetDecs,
        choicel [seql [pnt nLetDec, pnt nLetDecs] (bindNT nLetDecs),
                 seql [tokeq SemicolonT, pnt nLetDecs] (bindNT nLetDecs),
                 pegf (pegsym.empty []) (bindNT nLetDecs)]),
      (mkNT nDecl,
        choicel [
          seql [tokeq ValT, pnt nPattern, tokeq EqualsT, pnt nE]
               (bindNT nDecl),
          seql [tokeq FunT, pnt nAndFDecls] (bindNT nDecl),
          seql [tokeq ExceptionT, pnt nDconstructor] (bindNT nDecl),
          seql [tokeq LocalT, pnt nDecls, tokeq InT, pnt nDecls,
                tokeq EndT] (bindNT nDecl),
          seql [pnt nTypeDec] (bindNT nDecl),
          seql [pnt nTypeAbbrevDec] (bindNT nDecl),
          seql [tokeq OpenT, pnt nModPath]
               (bindNT nDecl),
          seql [pnt nStructure] (bindNT nDecl)]),
      (mkNT nTypeAbbrevDec,
        seql [tokeq TypeT, pnt nTypeName, tokeq EqualsT, pnt nType]
             (bindNT nTypeAbbrevDec)),
      (mkNT nDecls,
        choicel [seql [pnt nDecl, pnt nDecls] (bindNT nDecls),
                 seql [tokeq SemicolonT, pnt nDecls] (bindNT nDecls),
                 pegf (pegsym.empty []) (bindNT nDecls)]),
      (mkNT nOptTypEqn,
        choicel [seql [tokeq EqualsT, pnt nType] (bindNT nOptTypEqn),
                 pegf (pegsym.empty []) (bindNT nOptTypEqn)]),
      (mkNT nSpecLine,
        choicel [seql [tokeq ValT, pnt nV, tokeq ColonT, pnt nType]
                      (bindNT nSpecLine),
                 seql [tokeq TypeT, pnt nTypeName, pnt nOptTypEqn]
                      (bindNT nSpecLine),
                 seql [tokeq ExceptionT, pnt nDconstructor] (bindNT nSpecLine),
                 pegf (pnt nTypeDec) (bindNT nSpecLine)]),
      (mkNT nSpecLineList,
        choicel [seql [pnt nSpecLine, pnt nSpecLineList]
                      (bindNT nSpecLineList),
                 seql [tokeq SemicolonT, pnt nSpecLineList]
                      (bindNT nSpecLineList),
                 pegf (pegsym.empty []) (bindNT nSpecLineList)]),
      (mkNT nSignatureValue,
        seql [tokeq SigT, pnt nSpecLineList, tokeq EndT]
             (bindNT nSignatureValue)),
      (mkNT nOptionalSignatureAscription,
        pegf («try» (seql [tokeq SealT, pnt nSignatureValue] HOL.I))
             (bindNT nOptionalSignatureAscription)),
      (mkNT nStructName, peg_StructName),
      (mkNT nModPath,
        pegf (choicel [pnt nStructName, pegsym.tok isLongModidT mktokLf])
             (bindNT nModPath)),
      (mkNT nStructure,
        seql [tokeq StructureT, pnt nStructName, pnt nOptionalSignatureAscription,
              tokeq EqualsT, tokeq StructT, pnt nDecls, tokeq EndT]
             (bindNT nStructure)),
      (mkNT nTopLevelDecs,
        choicel [
          seql [pnt nE, tokeq SemicolonT, pnt nTopLevelDecs]
               (bindNT nTopLevelDecs),
          seql [pnt nDecl, pnt nNonETopLevelDecs]
               (bindNT nTopLevelDecs),
          seql [tokeq SemicolonT, pnt nTopLevelDecs]
               (bindNT nTopLevelDecs),
          pegf (pegsym.empty []) (bindNT nTopLevelDecs)]),
      (mkNT nNonETopLevelDecs,
        choicel [
          seql [pnt nDecl, pnt nNonETopLevelDecs]
               (bindNT nNonETopLevelDecs),
          seql [tokeq SemicolonT, pnt nTopLevelDecs]
               (bindNT nNonETopLevelDecs),
          pegf (pegsym.empty []) (bindNT nNonETopLevelDecs)])] }

/- HOL4: cmlPEG.rules⟨mkNT nV⟩ = peg_V ∧ cmlPEG.rules⟨mkNT nUQTyOp⟩ = pegf (tok isAlphaSym mktokLf) (bindNT nUQTyOp) ∧
  cmlPEG.rules⟨mkNT nUQConstructorName⟩ = peg_UQConstructorName ∧
  cmlPEG.rules⟨mkNT nTyvarN⟩ = pegf (tok isTyvarT mktokLf) (bindNT nTyvarN) ∧
  cmlPEG.rules⟨mkNT nTypeName⟩ =
  choicel
    [pegf (pnt nUQTyOp) (bindNT nTypeName);
     seql [tokeq LparT; pnt nTyVarList; tokeq RparT; pnt nUQTyOp] (bindNT nTypeName);
     seql [tok isTyvarT mktokLf; pnt nUQTyOp] (bindNT nTypeName)] ∧
  cmlPEG.rules⟨mkNT nTypeList2⟩ = seql [pnt nType; tokeq CommaT; pnt nTypeList1] (bindNT nTypeList2) ∧
  cmlPEG.rules⟨mkNT nTypeList1⟩ = seql [pnt nType; try (seql [tokeq CommaT; pnt nTypeList1] I)] (bindNT nTypeList1) ∧
  cmlPEG.rules⟨mkNT nTypeDec⟩ = peg_TypeDec ∧
  cmlPEG.rules⟨mkNT nTypeAbbrevDec⟩ =
  seql [tokeq TypeT; pnt nTypeName; tokeq EqualsT; pnt nType] (bindNT nTypeAbbrevDec) ∧
  cmlPEG.rules⟨mkNT nType⟩ = seql [pnt nPType; try (seql [tokeq ArrowT; pnt nType] I)] (bindNT nType) ∧
  cmlPEG.rules⟨mkNT nTyVarList⟩ = peg_linfix (mkNT nTyVarList) (pnt nTyvarN) (tokeq CommaT) ∧
  cmlPEG.rules⟨mkNT nTyOp⟩ = pegf (choicel [pnt nUQTyOp; tok isLongidT mktokLf]) (bindNT nTyOp) ∧
  cmlPEG.rules⟨mkNT nTopLevelDecs⟩ =
  choicel
    [seql [pnt nE; tokeq SemicolonT; pnt nTopLevelDecs] (bindNT nTopLevelDecs);
     seql [pnt nDecl; pnt nNonETopLevelDecs] (bindNT nTopLevelDecs);
     seql [tokeq SemicolonT; pnt nTopLevelDecs] (bindNT nTopLevelDecs); pegf (empty []) (bindNT nTopLevelDecs)] ∧
  cmlPEG.rules⟨mkNT nTbaseList⟩ = pegf (try (seql [pnt nPTbase; pnt nTbaseList] I)) (bindNT nTbaseList) ∧
  cmlPEG.rules⟨mkNT nTbase⟩ =
  choicel
    [seql [tokeq LparT; pnt nType; tokeq RparT] (bindNT nTbase);
     seql [tokeq LparT; pnt nTypeList2; tokeq RparT; pnt nTyOp] (bindNT nTbase); tok isTyvarT (bindNT nTbase ∘ mktokLf);
     pegf (pnt nTyOp) (bindNT nTbase)] ∧
  cmlPEG.rules⟨mkNT nStructure⟩ =
  seql
    [tokeq StructureT; pnt nStructName; pnt nOptionalSignatureAscription; tokeq EqualsT; tokeq StructT; pnt nDecls;
     tokeq EndT] (bindNT nStructure) ∧ cmlPEG.rules⟨mkNT nStructName⟩ = peg_StructName ∧
  cmlPEG.rules⟨mkNT nSpecLineList⟩ =
  choicel
    [seql [pnt nSpecLine; pnt nSpecLineList] (bindNT nSpecLineList);
     seql [tokeq SemicolonT; pnt nSpecLineList] (bindNT nSpecLineList); pegf (empty []) (bindNT nSpecLineList)] ∧
  cmlPEG.rules⟨mkNT nSpecLine⟩ =
  choicel
    [seql [tokeq ValT; pnt nV; tokeq ColonT; pnt nType] (bindNT nSpecLine);
     seql [tokeq TypeT; pnt nTypeName; pnt nOptTypEqn] (bindNT nSpecLine);
     seql [tokeq ExceptionT; pnt nDconstructor] (bindNT nSpecLine); pegf (pnt nTypeDec) (bindNT nSpecLine)] ∧
  cmlPEG.rules⟨mkNT nSignatureValue⟩ = seql [tokeq SigT; pnt nSpecLineList; tokeq EndT] (bindNT nSignatureValue) ∧
  cmlPEG.rules⟨mkNT nRelOps⟩ = pegf (choicel [tokeq EqualsT; tokSymP (validRelSym ∘ explode)]) (bindNT nRelOps) ∧
  cmlPEG.rules⟨mkNT nPtuple⟩ =
  choicel
    [seql [tokeq LparT; tokeq RparT] (bindNT nPtuple);
     seql [tokeq LparT; pnt nPatternList; tokeq RparT] (bindNT nPtuple)] ∧
  cmlPEG.rules⟨mkNT nPcons⟩ = seql [pnt nPapp; try (seql [tokeq (SymbolT «::»); pnt nPcons] I)] (bindNT nPcons) ∧
  cmlPEG.rules⟨mkNT nPbaseList1⟩ = seql [pnt nPbase; try (pnt nPbaseList1)] (bindNT nPbaseList1) ∧
  cmlPEG.rules⟨mkNT nPbase⟩ =
  pegf
    (choicel
       [pnt nV; pnt nConstructorName; tok isInt mktokLf; tok isString mktokLf; tok isCharT mktokLf; pnt nPtuple;
        tokeq UnderbarT; seql [tokeq LbrackT; try (pnt nPatternList); tokeq RbrackT] I; seql [tokeq OpT; pnt nOpID] I])
    (bindNT nPbase) ∧
  cmlPEG.rules⟨mkNT nPatternList⟩ =
  seql [pnt nPattern; try (seql [tokeq CommaT; pnt nPatternList] I)] (bindNT nPatternList) ∧
  cmlPEG.rules⟨mkNT nPattern⟩ = seql [pnt nPas; try (seql [tokeq ColonT; pnt nType] I)] (bindNT nPattern) ∧
  cmlPEG.rules⟨mkNT nPas⟩ = seql [try (seql [pnt nV; tokeq AsT] I); pnt nPcons] (bindNT nPas) ∧
  cmlPEG.rules⟨mkNT nPapp⟩ =
  choicel
    [seql [pnt nConstructorName; rpt (pnt nPbase) FLAT]
       (λpts.
          if LENGTH pts = 1 then bindNT nPapp (bindNT nPbase pts)
          else case pts of [] => [] | [c] => [] | c::v6::v7 => ptPapply pts); pegf (pnt nPbase) (bindNT nPapp)] ∧
  cmlPEG.rules⟨mkNT nPType⟩ = seql [pnt nDType; try (seql [tokeq StarT; pnt nPType] I)] (bindNT nPType) ∧
  cmlPEG.rules⟨mkNT nPTbase⟩ =
  choicel
    [seql [tokeq LparT; pnt nType; tokeq RparT] (bindNT nPTbase); tok isTyvarT (bindNT nPTbase ∘ mktokLf);
     pegf (pnt nTyOp) (bindNT nPTbase)] ∧
  cmlPEG.rules⟨mkNT nPEsfx⟩ =
  choicel
    [seql [tokeq HandleT; pnt nPEs] (bindNT nPEsfx); seql [tokeq BarT; pnt nPEs] (bindNT nPEsfx);
     pegf (empty []) (bindNT nPEsfx)] ∧
  cmlPEG.rules⟨mkNT nPEs⟩ = seql [pnt nPattern; tokeq DarrowT; pnt nPE] (bindNT nPEs) ∧
  cmlPEG.rules⟨mkNT nPE⟩ =
  choicel
    [seql [tokeq IfT; pnt nE; tokeq ThenT; pnt nE; tokeq ElseT; pnt nPE] (bindNT nPE);
     seql [tokeq CaseT; pnt nE; tokeq OfT; pnt nPEs] (bindNT nPE);
     seql [tokeq FnT; pnt nPattern; tokeq DarrowT; pnt nE] (bindNT nPE); seql [tokeq RaiseT; pnt nPE] (bindNT nPE);
     seql [pnt nElogicOR; pnt nPEsfx] (bindNT nPE)] ∧ cmlPEG.rules⟨mkNT nPConApp⟩ = FEMPTY⟨mkNT nPConApp⟩ ∧
  cmlPEG.rules⟨mkNT nOptionalSignatureAscription⟩ =
  pegf (try (seql [tokeq SealT; pnt nSignatureValue] I)) (bindNT nOptionalSignatureAscription) ∧
  cmlPEG.rules⟨mkNT nOptTypEqn⟩ =
  choicel [seql [tokeq EqualsT; pnt nType] (bindNT nOptTypEqn); pegf (empty []) (bindNT nOptTypEqn)] ∧
  cmlPEG.rules⟨mkNT nOpID⟩ =
  choicel
    [tok (λt. do (str,s) <- destLongidT t; assert (s ≠ «») od = SOME ()) (bindNT nOpID ∘ mktokLf);
     tok (λt. do s <- destSymbolT t; assert (s ≠ «») od = SOME ()) (bindNT nOpID ∘ mktokLf);
     tok (λt. do s <- destAlphaT t; assert (s ≠ «») od = SOME ()) (bindNT nOpID ∘ mktokLf);
     pegf (tokeq StarT) (bindNT nOpID); pegf (tokeq EqualsT) (bindNT nOpID)] ∧
  cmlPEG.rules⟨mkNT nNonETopLevelDecs⟩ =
  choicel
    [seql [pnt nDecl; pnt nNonETopLevelDecs] (bindNT nNonETopLevelDecs);
     seql [tokeq SemicolonT; pnt nTopLevelDecs] (bindNT nNonETopLevelDecs); pegf (empty []) (bindNT nNonETopLevelDecs)] ∧
  cmlPEG.rules⟨mkNT nMultOps⟩ =
  pegf (choicel (tokSymP (validMultSym ∘ explode)::MAP tokeq [StarT; AlphaT «mod»; AlphaT «div»])) (bindNT nMultOps) ∧
  cmlPEG.rules⟨mkNT nModPath⟩ = pegf (choicel [pnt nStructName; tok isLongModidT mktokLf]) (bindNT nModPath) ∧
  cmlPEG.rules⟨mkNT nListOps⟩ = pegf (tokSymP (validListSym ∘ explode)) (bindNT nListOps) ∧
  cmlPEG.rules⟨mkNT nLetDecs⟩ =
  choicel
    [seql [pnt nLetDec; pnt nLetDecs] (bindNT nLetDecs); seql [tokeq SemicolonT; pnt nLetDecs] (bindNT nLetDecs);
     pegf (empty []) (bindNT nLetDecs)] ∧
  cmlPEG.rules⟨mkNT nLetDec⟩ =
  choicel
    [seql [tokeq ValT; pnt nPattern; tokeq EqualsT; pnt nE] (bindNT nLetDec);
     seql [tokeq FunT; pnt nAndFDecls] (bindNT nLetDec); seql [tokeq OpenT; pnt nModPath] (bindNT nLetDec)] ∧
  cmlPEG.rules⟨mkNT nFQV⟩ = choicel [pegf (pnt nV) (bindNT nFQV); peg_longV] ∧
  cmlPEG.rules⟨mkNT nFDecl⟩ =
  seql [pnt nV; pnt nPbaseList1; try (seql [tokeq ColonT; pnt nType] I); tokeq EqualsT; pnt nE] (bindNT nFDecl) ∧
  cmlPEG.rules⟨mkNT nEtyped⟩ = seql [pnt nEbefore; try (seql [tokeq ColonT; pnt nType] I)] (bindNT nEtyped) ∧
  cmlPEG.rules⟨mkNT nEtuple⟩ = FEMPTY⟨mkNT nEtuple⟩ ∧
  cmlPEG.rules⟨mkNT nEseq⟩ = seql [pnt nE; try (seql [tokeq SemicolonT; pnt nEseq] I)] (bindNT nEseq) ∧
  cmlPEG.rules⟨mkNT nErel⟩ = peg_linfix (mkNT nErel) (pnt nElistop) (pnt nRelOps) ∧
  cmlPEG.rules⟨mkNT nEmult⟩ = peg_linfix (mkNT nEmult) (pnt nEapp) (pnt nMultOps) ∧
  cmlPEG.rules⟨mkNT nElogicOR⟩ = peg_linfix (mkNT nElogicOR) (pnt nElogicAND) (tokeq OrelseT) ∧
  cmlPEG.rules⟨mkNT nElogicAND⟩ = peg_linfix (mkNT nElogicAND) (pnt nEtyped) (tokeq AndalsoT) ∧
  cmlPEG.rules⟨mkNT nEliteral⟩ =
  choicel
    [tok isInt (bindNT nEliteral ∘ mktokLf); tok isString (bindNT nEliteral ∘ mktokLf);
     tok isCharT (bindNT nEliteral ∘ mktokLf); tok isWordT (bindNT nEliteral ∘ mktokLf);
     tok (IS_SOME ∘ destFFIT) (bindNT nEliteral ∘ mktokLf)] ∧
  cmlPEG.rules⟨mkNT nElistop⟩ = seql [pnt nEadd; try (seql [pnt nListOps; pnt nElistop] I)] (bindNT nElistop) ∧
  cmlPEG.rules⟨mkNT nElist2⟩ = FEMPTY⟨mkNT nElist2⟩ ∧
  cmlPEG.rules⟨mkNT nElist1⟩ = seql [pnt nE; try (seql [tokeq CommaT; pnt nElist1] I)] (bindNT nElist1) ∧
  cmlPEG.rules⟨mkNT nEhandle⟩ = seql [pnt nElogicOR; try (seql [tokeq HandleT; pnt nPEs] I)] (bindNT nEhandle) ∧
  cmlPEG.rules⟨mkNT nEcomp⟩ = peg_linfix (mkNT nEcomp) (pnt nErel) (pnt nCompOps) ∧
  cmlPEG.rules⟨mkNT nEbefore⟩ = peg_linfix (mkNT nEbefore) (pnt nEcomp) (tokeq (AlphaT «before»)) ∧
  cmlPEG.rules⟨mkNT nEbase⟩ =
  choicel
    [pegf (pnt nEliteral) (bindNT nEbase); seql [tokeq LparT; tokeq RparT] (bindNT nEbase); peg_EbaseParen;
     seql [tokeq LbrackT; try (pnt nElist1); tokeq RbrackT] (bindNT nEbase);
     seql [tokeq LetT; pnt nLetDecs; tokeq InT; pnt nEseq; tokeq EndT] (bindNT nEbase); pegf (pnt nFQV) (bindNT nEbase);
     pegf (pnt nConstructorName) (bindNT nEbase); seql [tokeq OpT; pnt nOpID] (bindNT nEbase)] ∧
  cmlPEG.rules⟨mkNT nEapp⟩ =
  seql [pnt nEbase; rpt (pnt nEbase) FLAT]
    (λl. case l of [] => [] | h::t => [FOLDL (λa b. mkNd (mkNT nEapp) [a; b]) (mkNd (mkNT nEapp) [h]) t]) ∧
  cmlPEG.rules⟨mkNT nEadd⟩ = peg_linfix (mkNT nEadd) (pnt nEmult) (pnt nAddOps) ∧
  cmlPEG.rules⟨mkNT nE⟩ =
  choicel
    [seql [tokeq RaiseT; pnt nE] (bindNT nE); pegf (pnt nEhandle) (bindNT nE);
     seql [tokeq IfT; pnt nE; tokeq ThenT; pnt nE; tokeq ElseT; pnt nE] (bindNT nE);
     seql [tokeq FnT; pnt nPattern; tokeq DarrowT; pnt nE] (bindNT nE);
     seql [tokeq CaseT; pnt nE; tokeq OfT; pnt nPEs] (bindNT nE)] ∧
  cmlPEG.rules⟨mkNT nDtypeDecls⟩ = FEMPTY⟨mkNT nDtypeDecls⟩ ∧
  cmlPEG.rules⟨mkNT nDtypeDecl⟩ =
  seql [pnt nTypeName; tokeq EqualsT; peg_linfix (mkNT nDtypeCons) (pnt nDconstructor) (tokeq BarT)] (bindNT nDtypeDecl) ∧
  cmlPEG.rules⟨mkNT nDtypeCons⟩ = FEMPTY⟨mkNT nDtypeCons⟩ ∧
  cmlPEG.rules⟨mkNT nDecls⟩ =
  choicel
    [seql [pnt nDecl; pnt nDecls] (bindNT nDecls); seql [tokeq SemicolonT; pnt nDecls] (bindNT nDecls);
     pegf (empty []) (bindNT nDecls)] ∧
  cmlPEG.rules⟨mkNT nDecl⟩ =
  choicel
    [seql [tokeq ValT; pnt nPattern; tokeq EqualsT; pnt nE] (bindNT nDecl);
     seql [tokeq FunT; pnt nAndFDecls] (bindNT nDecl); seql [tokeq ExceptionT; pnt nDconstructor] (bindNT nDecl);
     seql [tokeq LocalT; pnt nDecls; tokeq InT; pnt nDecls; tokeq EndT] (bindNT nDecl);
     seql [pnt nTypeDec] (bindNT nDecl); seql [pnt nTypeAbbrevDec] (bindNT nDecl);
     seql [tokeq OpenT; pnt nModPath] (bindNT nDecl); seql [pnt nStructure] (bindNT nDecl)] ∧
  cmlPEG.rules⟨mkNT nDconstructor⟩ = seql [pnt nUQConstructorName; pnt nTbaseList] (bindNT nDconstructor) ∧
  cmlPEG.rules⟨mkNT nDType⟩ =
  seql [pnt nTbase; rpt (pnt nTyOp) FLAT]
    (λsubs. case subs of [] => [] | h::t => [FOLDL (λa b. mkNd (mkNT nDType) [a; b]) (mkNd (mkNT nDType) [h]) t]) ∧
  cmlPEG.rules⟨mkNT nConstructorName⟩ =
  choicel
    [pegf (pnt nUQConstructorName) (bindNT nConstructorName);
     tok (λt. do (str,s) <- destLongidT t; assert (s ≠ «» ∧ isAlpha (strsub s 0) ∧ isUpper (strsub s 0)) od = SOME ())
       (bindNT nConstructorName ∘ mktokLf)] ∧
  cmlPEG.rules⟨mkNT nCompOps⟩ = pegf (choicel [tokeq (SymbolT «:=»); tokeq (AlphaT «o»)]) (bindNT nCompOps) ∧
  cmlPEG.rules⟨mkNT nAndFDecls⟩ = peg_linfix (mkNT nAndFDecls) (pnt nFDecl) (tokeq AndT) ∧
  cmlPEG.rules⟨mkNT nAddOps⟩ = pegf (tokSymP (validAddSym ∘ explode)) (bindNT nAddOps) -/
theorem cmlpeg_rules_applied :
    FAPPLY cmlPEG.rules (gram.mkNT gram.nV) = peg_V ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nUQTyOp) =
      pegf (peg.tok tokenUtils.isAlphaSym mktokLf) (bindNT gram.nUQTyOp) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nUQConstructorName) = peg_UQConstructorName ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nTyvarN) =
      pegf (peg.tok tokenUtils.isTyvarT mktokLf) (bindNT gram.nTyvarN) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nTypeName) =
      choicel
        [pegf (pnt gram.nUQTyOp) (bindNT gram.nTypeName),
          seql [tokeq tokens.LparT, pnt gram.nTyVarList, tokeq tokens.RparT, pnt gram.nUQTyOp]
            (bindNT gram.nTypeName),
          seql [peg.tok tokenUtils.isTyvarT mktokLf, pnt gram.nUQTyOp] (bindNT gram.nTypeName)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nTypeList2) =
      seql [pnt gram.nType, tokeq tokens.CommaT, pnt gram.nTypeList1] (bindNT gram.nTypeList2) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nTypeList1) =
      seql [pnt gram.nType, cmlPEG.«try» (seql [tokeq tokens.CommaT, pnt gram.nTypeList1] I)]
        (bindNT gram.nTypeList1) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nTypeDec) = peg_TypeDec ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nTypeAbbrevDec) =
      seql [tokeq tokens.TypeT, pnt gram.nTypeName, tokeq tokens.EqualsT, pnt gram.nType]
        (bindNT gram.nTypeAbbrevDec) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nType) =
      seql [pnt gram.nPType, cmlPEG.«try» (seql [tokeq tokens.ArrowT, pnt gram.nType] I)] (bindNT gram.nType) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nTyVarList) =
      peg_linfix (gram.mkNT gram.nTyVarList) (pnt gram.nTyvarN) (tokeq tokens.CommaT) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nTyOp) =
      pegf (choicel [pnt gram.nUQTyOp, peg.tok tokenUtils.isLongidT mktokLf]) (bindNT gram.nTyOp) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nTopLevelDecs) =
      choicel
        [seql [pnt gram.nE, tokeq tokens.SemicolonT, pnt gram.nTopLevelDecs] (bindNT gram.nTopLevelDecs),
          seql [pnt gram.nDecl, pnt gram.nNonETopLevelDecs] (bindNT gram.nTopLevelDecs),
          seql [tokeq tokens.SemicolonT, pnt gram.nTopLevelDecs] (bindNT gram.nTopLevelDecs),
          pegf (peg.pegsym.empty []) (bindNT gram.nTopLevelDecs)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nTbaseList) =
      pegf (cmlPEG.«try» (seql [pnt gram.nPTbase, pnt gram.nTbaseList] I)) (bindNT gram.nTbaseList) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nTbase) =
      choicel
        [seql [tokeq tokens.LparT, pnt gram.nType, tokeq tokens.RparT] (bindNT gram.nTbase),
          seql [tokeq tokens.LparT, pnt gram.nTypeList2, tokeq tokens.RparT, pnt gram.nTyOp]
            (bindNT gram.nTbase),
          peg.tok tokenUtils.isTyvarT (bindNT gram.nTbase ∘ mktokLf),
          pegf (pnt gram.nTyOp) (bindNT gram.nTbase)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nStructure) =
      seql
        [tokeq tokens.StructureT, pnt gram.nStructName, pnt gram.nOptionalSignatureAscription,
          tokeq tokens.EqualsT, tokeq tokens.StructT, pnt gram.nDecls, tokeq tokens.EndT]
        (bindNT gram.nStructure) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nStructName) = peg_StructName ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nSpecLineList) =
      choicel
        [seql [pnt gram.nSpecLine, pnt gram.nSpecLineList] (bindNT gram.nSpecLineList),
          seql [tokeq tokens.SemicolonT, pnt gram.nSpecLineList] (bindNT gram.nSpecLineList),
          pegf (peg.pegsym.empty []) (bindNT gram.nSpecLineList)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nSpecLine) =
      choicel
        [seql [tokeq tokens.ValT, pnt gram.nV, tokeq tokens.ColonT, pnt gram.nType] (bindNT gram.nSpecLine),
          seql [tokeq tokens.TypeT, pnt gram.nTypeName, pnt gram.nOptTypEqn] (bindNT gram.nSpecLine),
          seql [tokeq tokens.ExceptionT, pnt gram.nDconstructor] (bindNT gram.nSpecLine),
          pegf (pnt gram.nTypeDec) (bindNT gram.nSpecLine)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nSignatureValue) =
      seql [tokeq tokens.SigT, pnt gram.nSpecLineList, tokeq tokens.EndT] (bindNT gram.nSignatureValue) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nRelOps) =
      pegf (choicel [tokeq tokens.EqualsT, tokSymP (gram.validRelSym ∘ mlstring.explode)]) (bindNT gram.nRelOps) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nPtuple) =
      choicel
        [seql [tokeq tokens.LparT, tokeq tokens.RparT] (bindNT gram.nPtuple),
          seql [tokeq tokens.LparT, pnt gram.nPatternList, tokeq tokens.RparT] (bindNT gram.nPtuple)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nPcons) =
      seql [pnt gram.nPapp, cmlPEG.«try» (seql [tokeq (tokens.SymbolT (mlstring.mlit "::")), pnt gram.nPcons] I)]
        (bindNT gram.nPcons) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nPbaseList1) =
      seql [pnt gram.nPbase, cmlPEG.«try» (pnt gram.nPbaseList1)] (bindNT gram.nPbaseList1) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nPbase) =
      pegf
        (choicel
          [pnt gram.nV, pnt gram.nConstructorName, peg.tok tokenUtils.isInt mktokLf,
            peg.tok tokenUtils.isString mktokLf, peg.tok tokenUtils.isCharT mktokLf, pnt gram.nPtuple,
            tokeq tokens.UnderbarT,
            seql [tokeq tokens.LbrackT, cmlPEG.«try» (pnt gram.nPatternList), tokeq tokens.RbrackT] I,
            seql [tokeq tokens.OpT, pnt gram.nOpID] I])
        (bindNT gram.nPbase) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nPatternList) =
      seql [pnt gram.nPattern, cmlPEG.«try» (seql [tokeq tokens.CommaT, pnt gram.nPatternList] I)]
        (bindNT gram.nPatternList) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nPattern) =
      seql [pnt gram.nPas, cmlPEG.«try» (seql [tokeq tokens.ColonT, pnt gram.nType] I)] (bindNT gram.nPattern) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nPas) =
      seql [cmlPEG.«try» (seql [pnt gram.nV, tokeq tokens.AsT] I), pnt gram.nPcons] (bindNT gram.nPas) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nPapp) =
      choicel
        [seql [pnt gram.nConstructorName, peg.rpt (pnt gram.nPbase) FLAT]
            (fun pts =>
              (if LENGTH pts = 1 then bindNT gram.nPapp (bindNT gram.nPbase pts)
              else
                (match pts with
                | [] => []
                | [c] => []
                | c :: v6 :: v7 => ptPapply pts))),
          pegf (pnt gram.nPbase) (bindNT gram.nPapp)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nPType) =
      seql [pnt gram.nDType, cmlPEG.«try» (seql [tokeq tokens.StarT, pnt gram.nPType] I)] (bindNT gram.nPType) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nPTbase) =
      choicel
        [seql [tokeq tokens.LparT, pnt gram.nType, tokeq tokens.RparT] (bindNT gram.nPTbase),
          peg.tok tokenUtils.isTyvarT (bindNT gram.nPTbase ∘ mktokLf),
          pegf (pnt gram.nTyOp) (bindNT gram.nPTbase)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nPEsfx) =
      choicel
        [seql [tokeq tokens.HandleT, pnt gram.nPEs] (bindNT gram.nPEsfx),
          seql [tokeq tokens.BarT, pnt gram.nPEs] (bindNT gram.nPEsfx),
          pegf (peg.pegsym.empty []) (bindNT gram.nPEsfx)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nPEs) =
      seql [pnt gram.nPattern, tokeq tokens.DarrowT, pnt gram.nPE] (bindNT gram.nPEs) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nPE) =
      choicel
        [seql [tokeq tokens.IfT, pnt gram.nE, tokeq tokens.ThenT, pnt gram.nE, tokeq tokens.ElseT, pnt gram.nPE]
            (bindNT gram.nPE),
          seql [tokeq tokens.CaseT, pnt gram.nE, tokeq tokens.OfT, pnt gram.nPEs] (bindNT gram.nPE),
          seql [tokeq tokens.FnT, pnt gram.nPattern, tokeq tokens.DarrowT, pnt gram.nE] (bindNT gram.nPE),
          seql [tokeq tokens.RaiseT, pnt gram.nPE] (bindNT gram.nPE),
          seql [pnt gram.nElogicOR, pnt gram.nPEsfx] (bindNT gram.nPE)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nPConApp) = FAPPLY FEMPTY (gram.mkNT gram.nPConApp) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nOptionalSignatureAscription) =
      pegf (cmlPEG.«try» (seql [tokeq tokens.SealT, pnt gram.nSignatureValue] I))
        (bindNT gram.nOptionalSignatureAscription) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nOptTypEqn) =
      choicel
        [seql [tokeq tokens.EqualsT, pnt gram.nType] (bindNT gram.nOptTypEqn),
          pegf (peg.pegsym.empty []) (bindNT gram.nOptTypEqn)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nOpID) =
      choicel
        [peg.tok
            (fun t =>
              OPTION_BIND (tokenUtils.destLongidT t)
                  (fun
                    | ⟨str, s⟩ => HOL.OPTION_GUARD (s ≠ (mlstring.mlit ""))) =
                some ())
            (bindNT gram.nOpID ∘ mktokLf),
          peg.tok
            (fun t =>
              OPTION_BIND (tokenUtils.destSymbolT t) (fun s => HOL.OPTION_GUARD (s ≠ (mlstring.mlit ""))) =
                some ())
            (bindNT gram.nOpID ∘ mktokLf),
          peg.tok
            (fun t =>
              OPTION_BIND (tokenUtils.destAlphaT t) (fun s => HOL.OPTION_GUARD (s ≠ (mlstring.mlit ""))) =
                some ())
            (bindNT gram.nOpID ∘ mktokLf),
          pegf (tokeq tokens.StarT) (bindNT gram.nOpID), pegf (tokeq tokens.EqualsT) (bindNT gram.nOpID)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nNonETopLevelDecs) =
      choicel
        [seql [pnt gram.nDecl, pnt gram.nNonETopLevelDecs] (bindNT gram.nNonETopLevelDecs),
          seql [tokeq tokens.SemicolonT, pnt gram.nTopLevelDecs] (bindNT gram.nNonETopLevelDecs),
          pegf (peg.pegsym.empty []) (bindNT gram.nNonETopLevelDecs)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nMultOps) =
      pegf
        (choicel
          (tokSymP (gram.validMultSym ∘ mlstring.explode) ::
            MAP tokeq [tokens.StarT, tokens.AlphaT (mlstring.mlit "mod"), tokens.AlphaT (mlstring.mlit "div")]))
        (bindNT gram.nMultOps) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nModPath) =
      pegf (choicel [pnt gram.nStructName, peg.tok gram.isLongModidT mktokLf]) (bindNT gram.nModPath) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nListOps) =
      pegf (tokSymP (gram.validListSym ∘ mlstring.explode)) (bindNT gram.nListOps) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nLetDecs) =
      choicel
        [seql [pnt gram.nLetDec, pnt gram.nLetDecs] (bindNT gram.nLetDecs),
          seql [tokeq tokens.SemicolonT, pnt gram.nLetDecs] (bindNT gram.nLetDecs),
          pegf (peg.pegsym.empty []) (bindNT gram.nLetDecs)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nLetDec) =
      choicel
        [seql [tokeq tokens.ValT, pnt gram.nPattern, tokeq tokens.EqualsT, pnt gram.nE] (bindNT gram.nLetDec),
          seql [tokeq tokens.FunT, pnt gram.nAndFDecls] (bindNT gram.nLetDec),
          seql [tokeq tokens.OpenT, pnt gram.nModPath] (bindNT gram.nLetDec)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nFQV) = choicel [pegf (pnt gram.nV) (bindNT gram.nFQV), peg_longV] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nFDecl) =
      seql
        [pnt gram.nV, pnt gram.nPbaseList1, cmlPEG.«try» (seql [tokeq tokens.ColonT, pnt gram.nType] I),
          tokeq tokens.EqualsT, pnt gram.nE]
        (bindNT gram.nFDecl) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nEtyped) =
      seql [pnt gram.nEbefore, cmlPEG.«try» (seql [tokeq tokens.ColonT, pnt gram.nType] I)] (bindNT gram.nEtyped) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nEtuple) = FAPPLY FEMPTY (gram.mkNT gram.nEtuple) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nEseq) =
      seql [pnt gram.nE, cmlPEG.«try» (seql [tokeq tokens.SemicolonT, pnt gram.nEseq] I)] (bindNT gram.nEseq) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nErel) =
      peg_linfix (gram.mkNT gram.nErel) (pnt gram.nElistop) (pnt gram.nRelOps) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nEmult) =
      peg_linfix (gram.mkNT gram.nEmult) (pnt gram.nEapp) (pnt gram.nMultOps) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nElogicOR) =
      peg_linfix (gram.mkNT gram.nElogicOR) (pnt gram.nElogicAND) (tokeq tokens.OrelseT) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nElogicAND) =
      peg_linfix (gram.mkNT gram.nElogicAND) (pnt gram.nEtyped) (tokeq tokens.AndalsoT) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nEliteral) =
      choicel
        [peg.tok tokenUtils.isInt (bindNT gram.nEliteral ∘ mktokLf),
          peg.tok tokenUtils.isString (bindNT gram.nEliteral ∘ mktokLf),
          peg.tok tokenUtils.isCharT (bindNT gram.nEliteral ∘ mktokLf),
          peg.tok tokenUtils.isWordT (bindNT gram.nEliteral ∘ mktokLf),
          peg.tok (IS_SOME ∘ tokenUtils.destFFIT) (bindNT gram.nEliteral ∘ mktokLf)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nElistop) =
      seql [pnt gram.nEadd, cmlPEG.«try» (seql [pnt gram.nListOps, pnt gram.nElistop] I)] (bindNT gram.nElistop) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nElist2) = FAPPLY FEMPTY (gram.mkNT gram.nElist2) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nElist1) =
      seql [pnt gram.nE, cmlPEG.«try» (seql [tokeq tokens.CommaT, pnt gram.nElist1] I)] (bindNT gram.nElist1) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nEhandle) =
      seql [pnt gram.nElogicOR, cmlPEG.«try» (seql [tokeq tokens.HandleT, pnt gram.nPEs] I)]
        (bindNT gram.nEhandle) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nEcomp) =
      peg_linfix (gram.mkNT gram.nEcomp) (pnt gram.nErel) (pnt gram.nCompOps) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nEbefore) =
      peg_linfix (gram.mkNT gram.nEbefore) (pnt gram.nEcomp) (tokeq (tokens.AlphaT (mlstring.mlit "before"))) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nEbase) =
      choicel
        [pegf (pnt gram.nEliteral) (bindNT gram.nEbase),
          seql [tokeq tokens.LparT, tokeq tokens.RparT] (bindNT gram.nEbase), peg_EbaseParen,
          seql [tokeq tokens.LbrackT, cmlPEG.«try» (pnt gram.nElist1), tokeq tokens.RbrackT] (bindNT gram.nEbase),
          seql [tokeq tokens.LetT, pnt gram.nLetDecs, tokeq tokens.InT, pnt gram.nEseq, tokeq tokens.EndT]
            (bindNT gram.nEbase),
          pegf (pnt gram.nFQV) (bindNT gram.nEbase), pegf (pnt gram.nConstructorName) (bindNT gram.nEbase),
          seql [tokeq tokens.OpT, pnt gram.nOpID] (bindNT gram.nEbase)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nEapp) =
      seql [pnt gram.nEbase, peg.rpt (pnt gram.nEbase) FLAT]
        (fun l =>
          (match l with
          | [] => []
          | h :: t =>
            [FOLDL (fun a b => mkNd (gram.mkNT gram.nEapp) [a, b]) (mkNd (gram.mkNT gram.nEapp) [h]) t])) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nEadd) =
      peg_linfix (gram.mkNT gram.nEadd) (pnt gram.nEmult) (pnt gram.nAddOps) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nE) =
      choicel
        [seql [tokeq tokens.RaiseT, pnt gram.nE] (bindNT gram.nE), pegf (pnt gram.nEhandle) (bindNT gram.nE),
          seql [tokeq tokens.IfT, pnt gram.nE, tokeq tokens.ThenT, pnt gram.nE, tokeq tokens.ElseT, pnt gram.nE]
            (bindNT gram.nE),
          seql [tokeq tokens.FnT, pnt gram.nPattern, tokeq tokens.DarrowT, pnt gram.nE] (bindNT gram.nE),
          seql [tokeq tokens.CaseT, pnt gram.nE, tokeq tokens.OfT, pnt gram.nPEs] (bindNT gram.nE)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nDtypeDecls) = FAPPLY FEMPTY (gram.mkNT gram.nDtypeDecls) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nDtypeDecl) =
      seql
        [pnt gram.nTypeName, tokeq tokens.EqualsT,
          peg_linfix (gram.mkNT gram.nDtypeCons) (pnt gram.nDconstructor) (tokeq tokens.BarT)]
        (bindNT gram.nDtypeDecl) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nDtypeCons) = FAPPLY FEMPTY (gram.mkNT gram.nDtypeCons) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nDecls) =
      choicel
        [seql [pnt gram.nDecl, pnt gram.nDecls] (bindNT gram.nDecls),
          seql [tokeq tokens.SemicolonT, pnt gram.nDecls] (bindNT gram.nDecls),
          pegf (peg.pegsym.empty []) (bindNT gram.nDecls)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nDecl) =
      choicel
        [seql [tokeq tokens.ValT, pnt gram.nPattern, tokeq tokens.EqualsT, pnt gram.nE] (bindNT gram.nDecl),
          seql [tokeq tokens.FunT, pnt gram.nAndFDecls] (bindNT gram.nDecl),
          seql [tokeq tokens.ExceptionT, pnt gram.nDconstructor] (bindNT gram.nDecl),
          seql [tokeq tokens.LocalT, pnt gram.nDecls, tokeq tokens.InT, pnt gram.nDecls, tokeq tokens.EndT]
            (bindNT gram.nDecl),
          seql [pnt gram.nTypeDec] (bindNT gram.nDecl), seql [pnt gram.nTypeAbbrevDec] (bindNT gram.nDecl),
          seql [tokeq tokens.OpenT, pnt gram.nModPath] (bindNT gram.nDecl),
          seql [pnt gram.nStructure] (bindNT gram.nDecl)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nDconstructor) =
      seql [pnt gram.nUQConstructorName, pnt gram.nTbaseList] (bindNT gram.nDconstructor) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nDType) =
      seql [pnt gram.nTbase, peg.rpt (pnt gram.nTyOp) FLAT]
        (fun subs =>
          (match subs with
          | [] => []
          | h :: t =>
            [FOLDL (fun a b => mkNd (gram.mkNT gram.nDType) [a, b]) (mkNd (gram.mkNT gram.nDType) [h]) t])) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nConstructorName) =
      choicel
        [pegf (pnt gram.nUQConstructorName) (bindNT gram.nConstructorName),
          peg.tok
            (fun t =>
              OPTION_BIND (tokenUtils.destLongidT t)
                  (fun
                    | ⟨str, s⟩ =>
                      HOL.OPTION_GUARD
                        (s ≠ (mlstring.mlit "") ∧
                          isAlpha (mlstring.strsub s 0) ∧ isUpper (mlstring.strsub s 0))) =
                some ())
            (bindNT gram.nConstructorName ∘ mktokLf)] ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nCompOps) =
      pegf (choicel [tokeq (tokens.SymbolT (mlstring.mlit ":=")), tokeq (tokens.AlphaT (mlstring.mlit "o"))])
        (bindNT gram.nCompOps) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nAndFDecls) =
      peg_linfix (gram.mkNT gram.nAndFDecls) (pnt gram.nFDecl) (tokeq tokens.AndT) ∧
    FAPPLY cmlPEG.rules (gram.mkNT gram.nAddOps) =
      pegf (tokSymP (gram.validAddSym ∘ mlstring.explode)) (bindNT gram.nAddOps) := by
  have pa : (fun pts : List mlptree => if LENGTH pts = 1 then bindNT nPapp (bindNT nPbase pts) else
        (match pts with | [] => [] | [_] => [] | _ :: _ :: _ => ptPapply pts)) =
      (fun pts => if pts.length = 1 then bindNT nPapp (bindNT nPbase pts) else ptPapply pts) := by
    funext pts
    cases pts with
    | nil => rfl
    | cons a l => cases l <;> rfl
  repeat' apply And.intro
  all_goals first
    | apply Aux.M3PartA.updated_value; rfl
    | apply Aux.M3PartA.absent_value; rfl
    | rw [pa]; exact Aux.M3PartA.updated_value (by rfl)
    | simp only [Aux.M3PartA.bind_guard, Prod.exists]; exact Aux.M3PartA.updated_value (by rfl)
    | apply Eq.trans (Aux.M3PartA.updated_value (v := choicel [
          seql [pnt nConstructorName, peg.rpt (pnt nPbase) FLAT]
            (fun pts => if pts.length = 1 then bindNT nPapp (bindNT nPbase pts) else ptPapply pts),
          pegf (pnt nPbase) (bindNT nPapp)]) (by rfl))
      apply congrArg (fun f => choicel [seql [pnt nConstructorName, peg.rpt (pnt nPbase) FLAT] f,
        pegf (pnt nPbase) (bindNT nPapp)])
      funext pts
      cases pts with
      | nil => rfl
      | cons a l => cases l <;> rfl

/- HOL4: FDOM cmlPEG.rules =
  {mkNT nNonETopLevelDecs; mkNT nTopLevelDecs; mkNT nStructure; mkNT nModPath; mkNT nStructName;
   mkNT nOptionalSignatureAscription; mkNT nSignatureValue; mkNT nSpecLineList; mkNT nSpecLine; mkNT nOptTypEqn;
   mkNT nDecls; mkNT nTypeAbbrevDec; mkNT nDecl; mkNT nLetDecs; mkNT nLetDec; mkNT nPtuple; mkNT nPatternList;
   mkNT nPattern; mkNT nPas; mkNT nPcons; mkNT nPapp; mkNT nPbase; mkNT nConstructorName; mkNT nUQConstructorName;
   mkNT nDconstructor; mkNT nDtypeDecl; mkNT nTypeDec; mkNT nTyVarList; mkNT nTypeName; mkNT nPType; mkNT nUQTyOp;
   mkNT nTyOp; mkNT nTbaseList; mkNT nTypeList1; mkNT nTypeList2; mkNT nPTbase; mkNT nTbase; mkNT nDType; mkNT nType;
   mkNT nPbaseList1; mkNT nFDecl; mkNT nAndFDecls; mkNT nPEsfx; mkNT nPE; mkNT nPEs; mkNT nE; mkNT nEhandle;
   mkNT nElogicOR; mkNT nElogicAND; mkNT nEtyped; mkNT nEbefore; mkNT nEcomp; mkNT nErel; mkNT nElistop; mkNT nEadd;
   mkNT nEmult; mkNT nEseq; mkNT nEbase; mkNT nEliteral; mkNT nOpID; mkNT nCompOps; mkNT nListOps; mkNT nRelOps;
   mkNT nAddOps; mkNT nMultOps; mkNT nElist1; mkNT nEapp; mkNT nFQV; mkNT nTyvarN; mkNT nV} -/
theorem FDOM_cmlPEG :
    FDOM cmlPEG.rules =
      LIST_TO_SET
        [gram.mkNT gram.nNonETopLevelDecs, gram.mkNT gram.nTopLevelDecs, gram.mkNT gram.nStructure,
          gram.mkNT gram.nModPath, gram.mkNT gram.nStructName, gram.mkNT gram.nOptionalSignatureAscription,
          gram.mkNT gram.nSignatureValue, gram.mkNT gram.nSpecLineList, gram.mkNT gram.nSpecLine,
          gram.mkNT gram.nOptTypEqn, gram.mkNT gram.nDecls, gram.mkNT gram.nTypeAbbrevDec, gram.mkNT gram.nDecl,
          gram.mkNT gram.nLetDecs, gram.mkNT gram.nLetDec, gram.mkNT gram.nPtuple, gram.mkNT gram.nPatternList,
          gram.mkNT gram.nPattern, gram.mkNT gram.nPas, gram.mkNT gram.nPcons, gram.mkNT gram.nPapp,
          gram.mkNT gram.nPbase, gram.mkNT gram.nConstructorName, gram.mkNT gram.nUQConstructorName,
          gram.mkNT gram.nDconstructor, gram.mkNT gram.nDtypeDecl, gram.mkNT gram.nTypeDec,
          gram.mkNT gram.nTyVarList, gram.mkNT gram.nTypeName, gram.mkNT gram.nPType, gram.mkNT gram.nUQTyOp,
          gram.mkNT gram.nTyOp, gram.mkNT gram.nTbaseList, gram.mkNT gram.nTypeList1, gram.mkNT gram.nTypeList2,
          gram.mkNT gram.nPTbase, gram.mkNT gram.nTbase, gram.mkNT gram.nDType, gram.mkNT gram.nType,
          gram.mkNT gram.nPbaseList1, gram.mkNT gram.nFDecl, gram.mkNT gram.nAndFDecls, gram.mkNT gram.nPEsfx,
          gram.mkNT gram.nPE, gram.mkNT gram.nPEs, gram.mkNT gram.nE, gram.mkNT gram.nEhandle,
          gram.mkNT gram.nElogicOR, gram.mkNT gram.nElogicAND, gram.mkNT gram.nEtyped, gram.mkNT gram.nEbefore,
          gram.mkNT gram.nEcomp, gram.mkNT gram.nErel, gram.mkNT gram.nElistop, gram.mkNT gram.nEadd,
          gram.mkNT gram.nEmult, gram.mkNT gram.nEseq, gram.mkNT gram.nEbase, gram.mkNT gram.nEliteral,
          gram.mkNT gram.nOpID, gram.mkNT gram.nCompOps, gram.mkNT gram.nListOps, gram.mkNT gram.nRelOps,
          gram.mkNT gram.nAddOps, gram.mkNT gram.nMultOps, gram.mkNT gram.nElist1, gram.mkNT gram.nEapp,
          gram.mkNT gram.nFQV, gram.mkNT gram.nTyvarN, gram.mkNT gram.nV] := by
  exact Aux.M3PartA.empty_update_domain_rev _

/- HOL4: peg_exec cmlPEG (nt (mkNT nV) nfn) i r eo errs k fk = peg_exec cmlPEG peg_V i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nUQTyOp) nfn) i r eo errs k fk =
  peg_exec cmlPEG (pegf (tok isAlphaSym mktokLf) (bindNT nUQTyOp)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nUQConstructorName) nfn) i r eo errs k fk =
  peg_exec cmlPEG peg_UQConstructorName i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nTyvarN) nfn) i r eo errs k fk =
  peg_exec cmlPEG (pegf (tok isTyvarT mktokLf) (bindNT nTyvarN)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nTypeName) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [pegf (pnt nUQTyOp) (bindNT nTypeName);
        seql [tokeq LparT; pnt nTyVarList; tokeq RparT; pnt nUQTyOp] (bindNT nTypeName);
        seql [tok isTyvarT mktokLf; pnt nUQTyOp] (bindNT nTypeName)]) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nTypeList2) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [pnt nType; tokeq CommaT; pnt nTypeList1] (bindNT nTypeList2)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nTypeList1) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [pnt nType; try (seql [tokeq CommaT; pnt nTypeList1] I)] (bindNT nTypeList1)) i r eo errs
    (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nTypeDec) nfn) i r eo errs k fk = peg_exec cmlPEG peg_TypeDec i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nTypeAbbrevDec) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [tokeq TypeT; pnt nTypeName; tokeq EqualsT; pnt nType] (bindNT nTypeAbbrevDec)) i r eo errs
    (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nType) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [pnt nPType; try (seql [tokeq ArrowT; pnt nType] I)] (bindNT nType)) i r eo errs (appf1 nfn k)
    fk ∧
  peg_exec cmlPEG (nt (mkNT nTyVarList) nfn) i r eo errs k fk =
  peg_exec cmlPEG (peg_linfix (mkNT nTyVarList) (pnt nTyvarN) (tokeq CommaT)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nTyOp) nfn) i r eo errs k fk =
  peg_exec cmlPEG (pegf (choicel [pnt nUQTyOp; tok isLongidT mktokLf]) (bindNT nTyOp)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nTopLevelDecs) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [seql [pnt nE; tokeq SemicolonT; pnt nTopLevelDecs] (bindNT nTopLevelDecs);
        seql [pnt nDecl; pnt nNonETopLevelDecs] (bindNT nTopLevelDecs);
        seql [tokeq SemicolonT; pnt nTopLevelDecs] (bindNT nTopLevelDecs); pegf (empty []) (bindNT nTopLevelDecs)]) i r
    eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nTbaseList) nfn) i r eo errs k fk =
  peg_exec cmlPEG (pegf (try (seql [pnt nPTbase; pnt nTbaseList] I)) (bindNT nTbaseList)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nTbase) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [seql [tokeq LparT; pnt nType; tokeq RparT] (bindNT nTbase);
        seql [tokeq LparT; pnt nTypeList2; tokeq RparT; pnt nTyOp] (bindNT nTbase);
        tok isTyvarT (bindNT nTbase ∘ mktokLf); pegf (pnt nTyOp) (bindNT nTbase)]) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nStructure) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (seql
       [tokeq StructureT; pnt nStructName; pnt nOptionalSignatureAscription; tokeq EqualsT; tokeq StructT; pnt nDecls;
        tokeq EndT] (bindNT nStructure)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nStructName) nfn) i r eo errs k fk =
  peg_exec cmlPEG peg_StructName i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nSpecLineList) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [seql [pnt nSpecLine; pnt nSpecLineList] (bindNT nSpecLineList);
        seql [tokeq SemicolonT; pnt nSpecLineList] (bindNT nSpecLineList); pegf (empty []) (bindNT nSpecLineList)]) i r
    eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nSpecLine) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [seql [tokeq ValT; pnt nV; tokeq ColonT; pnt nType] (bindNT nSpecLine);
        seql [tokeq TypeT; pnt nTypeName; pnt nOptTypEqn] (bindNT nSpecLine);
        seql [tokeq ExceptionT; pnt nDconstructor] (bindNT nSpecLine); pegf (pnt nTypeDec) (bindNT nSpecLine)]) i r eo
    errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nSignatureValue) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [tokeq SigT; pnt nSpecLineList; tokeq EndT] (bindNT nSignatureValue)) i r eo errs (appf1 nfn k)
    fk ∧
  peg_exec cmlPEG (nt (mkNT nRelOps) nfn) i r eo errs k fk =
  peg_exec cmlPEG (pegf (choicel [tokeq EqualsT; tokSymP (validRelSym ∘ explode)]) (bindNT nRelOps)) i r eo errs
    (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nPtuple) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [seql [tokeq LparT; tokeq RparT] (bindNT nPtuple);
        seql [tokeq LparT; pnt nPatternList; tokeq RparT] (bindNT nPtuple)]) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nPcons) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [pnt nPapp; try (seql [tokeq (SymbolT «::»); pnt nPcons] I)] (bindNT nPcons)) i r eo errs
    (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nPbaseList1) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [pnt nPbase; try (pnt nPbaseList1)] (bindNT nPbaseList1)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nPbase) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (pegf
       (choicel
          [pnt nV; pnt nConstructorName; tok isInt mktokLf; tok isString mktokLf; tok isCharT mktokLf; pnt nPtuple;
           tokeq UnderbarT; seql [tokeq LbrackT; try (pnt nPatternList); tokeq RbrackT] I;
           seql [tokeq OpT; pnt nOpID] I]) (bindNT nPbase)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nPatternList) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [pnt nPattern; try (seql [tokeq CommaT; pnt nPatternList] I)] (bindNT nPatternList)) i r eo errs
    (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nPattern) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [pnt nPas; try (seql [tokeq ColonT; pnt nType] I)] (bindNT nPattern)) i r eo errs (appf1 nfn k)
    fk ∧
  peg_exec cmlPEG (nt (mkNT nPas) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [try (seql [pnt nV; tokeq AsT] I); pnt nPcons] (bindNT nPas)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nPapp) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [seql [pnt nConstructorName; rpt (pnt nPbase) FLAT]
          (λpts.
             if LENGTH pts = 1 then bindNT nPapp (bindNT nPbase pts)
             else case pts of [] => [] | [c] => [] | c::v6::v7 => ptPapply pts); pegf (pnt nPbase) (bindNT nPapp)]) i r
    eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nPType) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [pnt nDType; try (seql [tokeq StarT; pnt nPType] I)] (bindNT nPType)) i r eo errs (appf1 nfn k)
    fk ∧
  peg_exec cmlPEG (nt (mkNT nPTbase) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [seql [tokeq LparT; pnt nType; tokeq RparT] (bindNT nPTbase); tok isTyvarT (bindNT nPTbase ∘ mktokLf);
        pegf (pnt nTyOp) (bindNT nPTbase)]) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nPEsfx) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [seql [tokeq HandleT; pnt nPEs] (bindNT nPEsfx); seql [tokeq BarT; pnt nPEs] (bindNT nPEsfx);
        pegf (empty []) (bindNT nPEsfx)]) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nPEs) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [pnt nPattern; tokeq DarrowT; pnt nPE] (bindNT nPEs)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nPE) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [seql [tokeq IfT; pnt nE; tokeq ThenT; pnt nE; tokeq ElseT; pnt nPE] (bindNT nPE);
        seql [tokeq CaseT; pnt nE; tokeq OfT; pnt nPEs] (bindNT nPE);
        seql [tokeq FnT; pnt nPattern; tokeq DarrowT; pnt nE] (bindNT nPE); seql [tokeq RaiseT; pnt nPE] (bindNT nPE);
        seql [pnt nElogicOR; pnt nPEsfx] (bindNT nPE)]) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nPConApp) nfn) i r eo errs k fk = Looped ∧
  peg_exec cmlPEG (nt (mkNT nOptionalSignatureAscription) nfn) i r eo errs k fk =
  peg_exec cmlPEG (pegf (try (seql [tokeq SealT; pnt nSignatureValue] I)) (bindNT nOptionalSignatureAscription)) i r eo
    errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nOptTypEqn) nfn) i r eo errs k fk =
  peg_exec cmlPEG (choicel [seql [tokeq EqualsT; pnt nType] (bindNT nOptTypEqn); pegf (empty []) (bindNT nOptTypEqn)]) i
    r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nOpID) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [tok (λt. do (str,s) <- destLongidT t; assert (s ≠ «») od = SOME ()) (bindNT nOpID ∘ mktokLf);
        tok (λt. do s <- destSymbolT t; assert (s ≠ «») od = SOME ()) (bindNT nOpID ∘ mktokLf);
        tok (λt. do s <- destAlphaT t; assert (s ≠ «») od = SOME ()) (bindNT nOpID ∘ mktokLf);
        pegf (tokeq StarT) (bindNT nOpID); pegf (tokeq EqualsT) (bindNT nOpID)]) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nNonETopLevelDecs) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [seql [pnt nDecl; pnt nNonETopLevelDecs] (bindNT nNonETopLevelDecs);
        seql [tokeq SemicolonT; pnt nTopLevelDecs] (bindNT nNonETopLevelDecs);
        pegf (empty []) (bindNT nNonETopLevelDecs)]) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nMultOps) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (pegf (choicel (tokSymP (validMultSym ∘ explode)::MAP tokeq [StarT; AlphaT «mod»; AlphaT «div»])) (bindNT nMultOps))
    i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nModPath) nfn) i r eo errs k fk =
  peg_exec cmlPEG (pegf (choicel [pnt nStructName; tok isLongModidT mktokLf]) (bindNT nModPath)) i r eo errs
    (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nListOps) nfn) i r eo errs k fk =
  peg_exec cmlPEG (pegf (tokSymP (validListSym ∘ explode)) (bindNT nListOps)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nLetDecs) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [seql [pnt nLetDec; pnt nLetDecs] (bindNT nLetDecs); seql [tokeq SemicolonT; pnt nLetDecs] (bindNT nLetDecs);
        pegf (empty []) (bindNT nLetDecs)]) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nLetDec) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [seql [tokeq ValT; pnt nPattern; tokeq EqualsT; pnt nE] (bindNT nLetDec);
        seql [tokeq FunT; pnt nAndFDecls] (bindNT nLetDec); seql [tokeq OpenT; pnt nModPath] (bindNT nLetDec)]) i r eo
    errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nFQV) nfn) i r eo errs k fk =
  peg_exec cmlPEG (choicel [pegf (pnt nV) (bindNT nFQV); peg_longV]) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nFDecl) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (seql [pnt nV; pnt nPbaseList1; try (seql [tokeq ColonT; pnt nType] I); tokeq EqualsT; pnt nE] (bindNT nFDecl)) i r
    eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nEtyped) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [pnt nEbefore; try (seql [tokeq ColonT; pnt nType] I)] (bindNT nEtyped)) i r eo errs
    (appf1 nfn k) fk ∧ peg_exec cmlPEG (nt (mkNT nEtuple) nfn) i r eo errs k fk = Looped ∧
  peg_exec cmlPEG (nt (mkNT nEseq) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [pnt nE; try (seql [tokeq SemicolonT; pnt nEseq] I)] (bindNT nEseq)) i r eo errs (appf1 nfn k)
    fk ∧
  peg_exec cmlPEG (nt (mkNT nErel) nfn) i r eo errs k fk =
  peg_exec cmlPEG (peg_linfix (mkNT nErel) (pnt nElistop) (pnt nRelOps)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nEmult) nfn) i r eo errs k fk =
  peg_exec cmlPEG (peg_linfix (mkNT nEmult) (pnt nEapp) (pnt nMultOps)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nElogicOR) nfn) i r eo errs k fk =
  peg_exec cmlPEG (peg_linfix (mkNT nElogicOR) (pnt nElogicAND) (tokeq OrelseT)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nElogicAND) nfn) i r eo errs k fk =
  peg_exec cmlPEG (peg_linfix (mkNT nElogicAND) (pnt nEtyped) (tokeq AndalsoT)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nEliteral) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [tok isInt (bindNT nEliteral ∘ mktokLf); tok isString (bindNT nEliteral ∘ mktokLf);
        tok isCharT (bindNT nEliteral ∘ mktokLf); tok isWordT (bindNT nEliteral ∘ mktokLf);
        tok (IS_SOME ∘ destFFIT) (bindNT nEliteral ∘ mktokLf)]) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nElistop) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [pnt nEadd; try (seql [pnt nListOps; pnt nElistop] I)] (bindNT nElistop)) i r eo errs
    (appf1 nfn k) fk ∧ peg_exec cmlPEG (nt (mkNT nElist2) nfn) i r eo errs k fk = Looped ∧
  peg_exec cmlPEG (nt (mkNT nElist1) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [pnt nE; try (seql [tokeq CommaT; pnt nElist1] I)] (bindNT nElist1)) i r eo errs (appf1 nfn k)
    fk ∧
  peg_exec cmlPEG (nt (mkNT nEhandle) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [pnt nElogicOR; try (seql [tokeq HandleT; pnt nPEs] I)] (bindNT nEhandle)) i r eo errs
    (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nEcomp) nfn) i r eo errs k fk =
  peg_exec cmlPEG (peg_linfix (mkNT nEcomp) (pnt nErel) (pnt nCompOps)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nEbefore) nfn) i r eo errs k fk =
  peg_exec cmlPEG (peg_linfix (mkNT nEbefore) (pnt nEcomp) (tokeq (AlphaT «before»))) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nEbase) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [pegf (pnt nEliteral) (bindNT nEbase); seql [tokeq LparT; tokeq RparT] (bindNT nEbase); peg_EbaseParen;
        seql [tokeq LbrackT; try (pnt nElist1); tokeq RbrackT] (bindNT nEbase);
        seql [tokeq LetT; pnt nLetDecs; tokeq InT; pnt nEseq; tokeq EndT] (bindNT nEbase);
        pegf (pnt nFQV) (bindNT nEbase); pegf (pnt nConstructorName) (bindNT nEbase);
        seql [tokeq OpT; pnt nOpID] (bindNT nEbase)]) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nEapp) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (seql [pnt nEbase; rpt (pnt nEbase) FLAT]
       (λl. case l of [] => [] | h::t => [FOLDL (λa b. mkNd (mkNT nEapp) [a; b]) (mkNd (mkNT nEapp) [h]) t])) i r eo
    errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nEadd) nfn) i r eo errs k fk =
  peg_exec cmlPEG (peg_linfix (mkNT nEadd) (pnt nEmult) (pnt nAddOps)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nE) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [seql [tokeq RaiseT; pnt nE] (bindNT nE); pegf (pnt nEhandle) (bindNT nE);
        seql [tokeq IfT; pnt nE; tokeq ThenT; pnt nE; tokeq ElseT; pnt nE] (bindNT nE);
        seql [tokeq FnT; pnt nPattern; tokeq DarrowT; pnt nE] (bindNT nE);
        seql [tokeq CaseT; pnt nE; tokeq OfT; pnt nPEs] (bindNT nE)]) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nDtypeDecls) nfn) i r eo errs k fk = Looped ∧
  peg_exec cmlPEG (nt (mkNT nDtypeDecl) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (seql [pnt nTypeName; tokeq EqualsT; peg_linfix (mkNT nDtypeCons) (pnt nDconstructor) (tokeq BarT)]
       (bindNT nDtypeDecl)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nDtypeCons) nfn) i r eo errs k fk = Looped ∧
  peg_exec cmlPEG (nt (mkNT nDecls) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [seql [pnt nDecl; pnt nDecls] (bindNT nDecls); seql [tokeq SemicolonT; pnt nDecls] (bindNT nDecls);
        pegf (empty []) (bindNT nDecls)]) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nDecl) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [seql [tokeq ValT; pnt nPattern; tokeq EqualsT; pnt nE] (bindNT nDecl);
        seql [tokeq FunT; pnt nAndFDecls] (bindNT nDecl); seql [tokeq ExceptionT; pnt nDconstructor] (bindNT nDecl);
        seql [tokeq LocalT; pnt nDecls; tokeq InT; pnt nDecls; tokeq EndT] (bindNT nDecl);
        seql [pnt nTypeDec] (bindNT nDecl); seql [pnt nTypeAbbrevDec] (bindNT nDecl);
        seql [tokeq OpenT; pnt nModPath] (bindNT nDecl); seql [pnt nStructure] (bindNT nDecl)]) i r eo errs
    (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nDconstructor) nfn) i r eo errs k fk =
  peg_exec cmlPEG (seql [pnt nUQConstructorName; pnt nTbaseList] (bindNT nDconstructor)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nDType) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (seql [pnt nTbase; rpt (pnt nTyOp) FLAT]
       (λsubs. case subs of [] => [] | h::t => [FOLDL (λa b. mkNd (mkNT nDType) [a; b]) (mkNd (mkNT nDType) [h]) t])) i
    r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nConstructorName) nfn) i r eo errs k fk =
  peg_exec cmlPEG
    (choicel
       [pegf (pnt nUQConstructorName) (bindNT nConstructorName);
        tok
          (λt. do (str,s) <- destLongidT t; assert (s ≠ «» ∧ isAlpha (strsub s 0) ∧ isUpper (strsub s 0)) od = SOME ())
          (bindNT nConstructorName ∘ mktokLf)]) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nCompOps) nfn) i r eo errs k fk =
  peg_exec cmlPEG (pegf (choicel [tokeq (SymbolT «:=»); tokeq (AlphaT «o»)]) (bindNT nCompOps)) i r eo errs
    (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nAndFDecls) nfn) i r eo errs k fk =
  peg_exec cmlPEG (peg_linfix (mkNT nAndFDecls) (pnt nFDecl) (tokeq AndT)) i r eo errs (appf1 nfn k) fk ∧
  peg_exec cmlPEG (nt (mkNT nAddOps) nfn) i r eo errs k fk =
  peg_exec cmlPEG (pegf (tokSymP (validAddSym ∘ explode)) (bindNT nAddOps)) i r eo errs (appf1 nfn k) fk -/
theorem cmlPEG_exec_thm (nfn : List mlptree → List mlptree) (i : List (token × locs))
    (r : List (Option (List mlptree))) (eo : Option (locs × HOL.string)) (errs : List (locs × HOL.string))
    (k fk : pegexec.kont token MMLnonT (List mlptree) HOL.string) :
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nV) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG peg_V i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nUQTyOp) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG (pegf (peg.tok tokenUtils.isAlphaSym mktokLf) (bindNT gram.nUQTyOp)) i r eo errs
        (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nUQConstructorName) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG peg_UQConstructorName i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nTyvarN) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG (pegf (peg.tok tokenUtils.isTyvarT mktokLf) (bindNT gram.nTyvarN)) i r eo errs
        (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nTypeName) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [pegf (pnt gram.nUQTyOp) (bindNT gram.nTypeName),
            seql [tokeq tokens.LparT, pnt gram.nTyVarList, tokeq tokens.RparT, pnt gram.nUQTyOp]
              (bindNT gram.nTypeName),
            seql [peg.tok tokenUtils.isTyvarT mktokLf, pnt gram.nUQTyOp] (bindNT gram.nTypeName)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nTypeList2) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [pnt gram.nType, tokeq tokens.CommaT, pnt gram.nTypeList1] (bindNT gram.nTypeList2)) i r eo errs
        (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nTypeList1) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [pnt gram.nType, cmlPEG.«try» (seql [tokeq tokens.CommaT, pnt gram.nTypeList1] I)]
          (bindNT gram.nTypeList1))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nTypeDec) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG peg_TypeDec i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nTypeAbbrevDec) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [tokeq tokens.TypeT, pnt gram.nTypeName, tokeq tokens.EqualsT, pnt gram.nType]
          (bindNT gram.nTypeAbbrevDec))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nType) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [pnt gram.nPType, cmlPEG.«try» (seql [tokeq tokens.ArrowT, pnt gram.nType] I)] (bindNT gram.nType))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nTyVarList) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG (peg_linfix (gram.mkNT gram.nTyVarList) (pnt gram.nTyvarN) (tokeq tokens.CommaT))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nTyOp) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (pegf (choicel [pnt gram.nUQTyOp, peg.tok tokenUtils.isLongidT mktokLf]) (bindNT gram.nTyOp)) i r eo
        errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nTopLevelDecs) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql [pnt gram.nE, tokeq tokens.SemicolonT, pnt gram.nTopLevelDecs] (bindNT gram.nTopLevelDecs),
            seql [pnt gram.nDecl, pnt gram.nNonETopLevelDecs] (bindNT gram.nTopLevelDecs),
            seql [tokeq tokens.SemicolonT, pnt gram.nTopLevelDecs] (bindNT gram.nTopLevelDecs),
            pegf (peg.pegsym.empty []) (bindNT gram.nTopLevelDecs)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nTbaseList) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (pegf (cmlPEG.«try» (seql [pnt gram.nPTbase, pnt gram.nTbaseList] I)) (bindNT gram.nTbaseList)) i r eo
        errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nTbase) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql [tokeq tokens.LparT, pnt gram.nType, tokeq tokens.RparT] (bindNT gram.nTbase),
            seql [tokeq tokens.LparT, pnt gram.nTypeList2, tokeq tokens.RparT, pnt gram.nTyOp]
              (bindNT gram.nTbase),
            peg.tok tokenUtils.isTyvarT (bindNT gram.nTbase ∘ mktokLf),
            pegf (pnt gram.nTyOp) (bindNT gram.nTbase)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nStructure) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql
          [tokeq tokens.StructureT, pnt gram.nStructName, pnt gram.nOptionalSignatureAscription,
            tokeq tokens.EqualsT, tokeq tokens.StructT, pnt gram.nDecls, tokeq tokens.EndT]
          (bindNT gram.nStructure))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nStructName) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG peg_StructName i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nSpecLineList) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql [pnt gram.nSpecLine, pnt gram.nSpecLineList] (bindNT gram.nSpecLineList),
            seql [tokeq tokens.SemicolonT, pnt gram.nSpecLineList] (bindNT gram.nSpecLineList),
            pegf (peg.pegsym.empty []) (bindNT gram.nSpecLineList)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nSpecLine) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql [tokeq tokens.ValT, pnt gram.nV, tokeq tokens.ColonT, pnt gram.nType] (bindNT gram.nSpecLine),
            seql [tokeq tokens.TypeT, pnt gram.nTypeName, pnt gram.nOptTypEqn] (bindNT gram.nSpecLine),
            seql [tokeq tokens.ExceptionT, pnt gram.nDconstructor] (bindNT gram.nSpecLine),
            pegf (pnt gram.nTypeDec) (bindNT gram.nSpecLine)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nSignatureValue) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [tokeq tokens.SigT, pnt gram.nSpecLineList, tokeq tokens.EndT] (bindNT gram.nSignatureValue)) i r
        eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nRelOps) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (pegf (choicel [tokeq tokens.EqualsT, tokSymP (gram.validRelSym ∘ mlstring.explode)])
          (bindNT gram.nRelOps))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nPtuple) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql [tokeq tokens.LparT, tokeq tokens.RparT] (bindNT gram.nPtuple),
            seql [tokeq tokens.LparT, pnt gram.nPatternList, tokeq tokens.RparT] (bindNT gram.nPtuple)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nPcons) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql
          [pnt gram.nPapp, cmlPEG.«try» (seql [tokeq (tokens.SymbolT (mlstring.mlit "::")), pnt gram.nPcons] I)]
          (bindNT gram.nPcons))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nPbaseList1) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [pnt gram.nPbase, cmlPEG.«try» (pnt gram.nPbaseList1)] (bindNT gram.nPbaseList1)) i r eo errs
        (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nPbase) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (pegf
          (choicel
            [pnt gram.nV, pnt gram.nConstructorName, peg.tok tokenUtils.isInt mktokLf,
              peg.tok tokenUtils.isString mktokLf, peg.tok tokenUtils.isCharT mktokLf, pnt gram.nPtuple,
              tokeq tokens.UnderbarT,
              seql [tokeq tokens.LbrackT, cmlPEG.«try» (pnt gram.nPatternList), tokeq tokens.RbrackT] I,
              seql [tokeq tokens.OpT, pnt gram.nOpID] I])
          (bindNT gram.nPbase))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nPatternList) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [pnt gram.nPattern, cmlPEG.«try» (seql [tokeq tokens.CommaT, pnt gram.nPatternList] I)]
          (bindNT gram.nPatternList))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nPattern) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [pnt gram.nPas, cmlPEG.«try» (seql [tokeq tokens.ColonT, pnt gram.nType] I)] (bindNT gram.nPattern))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nPas) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [cmlPEG.«try» (seql [pnt gram.nV, tokeq tokens.AsT] I), pnt gram.nPcons] (bindNT gram.nPas)) i r eo
        errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nPapp) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql [pnt gram.nConstructorName, peg.rpt (pnt gram.nPbase) FLAT]
              (fun pts =>
                (if LENGTH pts = 1 then bindNT gram.nPapp (bindNT gram.nPbase pts)
                else
                  (match pts with
                  | [] => []
                  | [c] => []
                  | c :: v6 :: v7 => ptPapply pts))),
            pegf (pnt gram.nPbase) (bindNT gram.nPapp)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nPType) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [pnt gram.nDType, cmlPEG.«try» (seql [tokeq tokens.StarT, pnt gram.nPType] I)] (bindNT gram.nPType))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nPTbase) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql [tokeq tokens.LparT, pnt gram.nType, tokeq tokens.RparT] (bindNT gram.nPTbase),
            peg.tok tokenUtils.isTyvarT (bindNT gram.nPTbase ∘ mktokLf),
            pegf (pnt gram.nTyOp) (bindNT gram.nPTbase)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nPEsfx) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql [tokeq tokens.HandleT, pnt gram.nPEs] (bindNT gram.nPEsfx),
            seql [tokeq tokens.BarT, pnt gram.nPEs] (bindNT gram.nPEsfx),
            pegf (peg.pegsym.empty []) (bindNT gram.nPEsfx)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nPEs) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG (seql [pnt gram.nPattern, tokeq tokens.DarrowT, pnt gram.nPE] (bindNT gram.nPEs))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nPE) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql
              [tokeq tokens.IfT, pnt gram.nE, tokeq tokens.ThenT, pnt gram.nE, tokeq tokens.ElseT, pnt gram.nPE]
              (bindNT gram.nPE),
            seql [tokeq tokens.CaseT, pnt gram.nE, tokeq tokens.OfT, pnt gram.nPEs] (bindNT gram.nPE),
            seql [tokeq tokens.FnT, pnt gram.nPattern, tokeq tokens.DarrowT, pnt gram.nE] (bindNT gram.nPE),
            seql [tokeq tokens.RaiseT, pnt gram.nPE] (bindNT gram.nPE),
            seql [pnt gram.nElogicOR, pnt gram.nPEsfx] (bindNT gram.nPE)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nPConApp) nfn) i r eo errs k fk = pegexec.Looped ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nOptionalSignatureAscription) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (pegf (cmlPEG.«try» (seql [tokeq tokens.SealT, pnt gram.nSignatureValue] I))
          (bindNT gram.nOptionalSignatureAscription))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nOptTypEqn) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql [tokeq tokens.EqualsT, pnt gram.nType] (bindNT gram.nOptTypEqn),
            pegf (peg.pegsym.empty []) (bindNT gram.nOptTypEqn)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nOpID) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [peg.tok
              (fun t =>
                OPTION_BIND (tokenUtils.destLongidT t)
                    (fun
                      | ⟨str, s⟩ => HOL.OPTION_GUARD (s ≠ (mlstring.mlit ""))) =
                  some ())
              (bindNT gram.nOpID ∘ mktokLf),
            peg.tok
              (fun t =>
                OPTION_BIND (tokenUtils.destSymbolT t) (fun s => HOL.OPTION_GUARD (s ≠ (mlstring.mlit ""))) =
                  some ())
              (bindNT gram.nOpID ∘ mktokLf),
            peg.tok
              (fun t =>
                OPTION_BIND (tokenUtils.destAlphaT t) (fun s => HOL.OPTION_GUARD (s ≠ (mlstring.mlit ""))) =
                  some ())
              (bindNT gram.nOpID ∘ mktokLf),
            pegf (tokeq tokens.StarT) (bindNT gram.nOpID), pegf (tokeq tokens.EqualsT) (bindNT gram.nOpID)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nNonETopLevelDecs) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql [pnt gram.nDecl, pnt gram.nNonETopLevelDecs] (bindNT gram.nNonETopLevelDecs),
            seql [tokeq tokens.SemicolonT, pnt gram.nTopLevelDecs] (bindNT gram.nNonETopLevelDecs),
            pegf (peg.pegsym.empty []) (bindNT gram.nNonETopLevelDecs)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nMultOps) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (pegf
          (choicel
            (tokSymP (gram.validMultSym ∘ mlstring.explode) ::
              MAP tokeq
                [tokens.StarT, tokens.AlphaT (mlstring.mlit "mod"), tokens.AlphaT (mlstring.mlit "div")]))
          (bindNT gram.nMultOps))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nModPath) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (pegf (choicel [pnt gram.nStructName, peg.tok gram.isLongModidT mktokLf]) (bindNT gram.nModPath)) i r eo
        errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nListOps) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG (pegf (tokSymP (gram.validListSym ∘ mlstring.explode)) (bindNT gram.nListOps)) i r
        eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nLetDecs) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql [pnt gram.nLetDec, pnt gram.nLetDecs] (bindNT gram.nLetDecs),
            seql [tokeq tokens.SemicolonT, pnt gram.nLetDecs] (bindNT gram.nLetDecs),
            pegf (peg.pegsym.empty []) (bindNT gram.nLetDecs)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nLetDec) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql [tokeq tokens.ValT, pnt gram.nPattern, tokeq tokens.EqualsT, pnt gram.nE] (bindNT gram.nLetDec),
            seql [tokeq tokens.FunT, pnt gram.nAndFDecls] (bindNT gram.nLetDec),
            seql [tokeq tokens.OpenT, pnt gram.nModPath] (bindNT gram.nLetDec)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nFQV) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG (choicel [pegf (pnt gram.nV) (bindNT gram.nFQV), peg_longV]) i r eo errs
        (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nFDecl) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql
          [pnt gram.nV, pnt gram.nPbaseList1, cmlPEG.«try» (seql [tokeq tokens.ColonT, pnt gram.nType] I),
            tokeq tokens.EqualsT, pnt gram.nE]
          (bindNT gram.nFDecl))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nEtyped) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [pnt gram.nEbefore, cmlPEG.«try» (seql [tokeq tokens.ColonT, pnt gram.nType] I)]
          (bindNT gram.nEtyped))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nEtuple) nfn) i r eo errs k fk = pegexec.Looped ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nEseq) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [pnt gram.nE, cmlPEG.«try» (seql [tokeq tokens.SemicolonT, pnt gram.nEseq] I)] (bindNT gram.nEseq))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nErel) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG (peg_linfix (gram.mkNT gram.nErel) (pnt gram.nElistop) (pnt gram.nRelOps)) i r eo
        errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nEmult) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG (peg_linfix (gram.mkNT gram.nEmult) (pnt gram.nEapp) (pnt gram.nMultOps)) i r eo
        errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nElogicOR) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (peg_linfix (gram.mkNT gram.nElogicOR) (pnt gram.nElogicAND) (tokeq tokens.OrelseT)) i r eo errs
        (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nElogicAND) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (peg_linfix (gram.mkNT gram.nElogicAND) (pnt gram.nEtyped) (tokeq tokens.AndalsoT)) i r eo errs
        (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nEliteral) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [peg.tok tokenUtils.isInt (bindNT gram.nEliteral ∘ mktokLf),
            peg.tok tokenUtils.isString (bindNT gram.nEliteral ∘ mktokLf),
            peg.tok tokenUtils.isCharT (bindNT gram.nEliteral ∘ mktokLf),
            peg.tok tokenUtils.isWordT (bindNT gram.nEliteral ∘ mktokLf),
            peg.tok (IS_SOME ∘ tokenUtils.destFFIT) (bindNT gram.nEliteral ∘ mktokLf)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nElistop) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [pnt gram.nEadd, cmlPEG.«try» (seql [pnt gram.nListOps, pnt gram.nElistop] I)]
          (bindNT gram.nElistop))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nElist2) nfn) i r eo errs k fk = pegexec.Looped ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nElist1) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [pnt gram.nE, cmlPEG.«try» (seql [tokeq tokens.CommaT, pnt gram.nElist1] I)] (bindNT gram.nElist1))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nEhandle) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [pnt gram.nElogicOR, cmlPEG.«try» (seql [tokeq tokens.HandleT, pnt gram.nPEs] I)]
          (bindNT gram.nEhandle))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nEcomp) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG (peg_linfix (gram.mkNT gram.nEcomp) (pnt gram.nErel) (pnt gram.nCompOps)) i r eo
        errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nEbefore) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (peg_linfix (gram.mkNT gram.nEbefore) (pnt gram.nEcomp)
          (tokeq (tokens.AlphaT (mlstring.mlit "before"))))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nEbase) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [pegf (pnt gram.nEliteral) (bindNT gram.nEbase),
            seql [tokeq tokens.LparT, tokeq tokens.RparT] (bindNT gram.nEbase), peg_EbaseParen,
            seql [tokeq tokens.LbrackT, cmlPEG.«try» (pnt gram.nElist1), tokeq tokens.RbrackT]
              (bindNT gram.nEbase),
            seql [tokeq tokens.LetT, pnt gram.nLetDecs, tokeq tokens.InT, pnt gram.nEseq, tokeq tokens.EndT]
              (bindNT gram.nEbase),
            pegf (pnt gram.nFQV) (bindNT gram.nEbase), pegf (pnt gram.nConstructorName) (bindNT gram.nEbase),
            seql [tokeq tokens.OpT, pnt gram.nOpID] (bindNT gram.nEbase)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nEapp) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [pnt gram.nEbase, peg.rpt (pnt gram.nEbase) FLAT]
          (fun l =>
            (match l with
            | [] => []
            | h :: t =>
              [FOLDL (fun a b => mkNd (gram.mkNT gram.nEapp) [a, b]) (mkNd (gram.mkNT gram.nEapp) [h]) t])))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nEadd) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG (peg_linfix (gram.mkNT gram.nEadd) (pnt gram.nEmult) (pnt gram.nAddOps)) i r eo
        errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nE) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql [tokeq tokens.RaiseT, pnt gram.nE] (bindNT gram.nE), pegf (pnt gram.nEhandle) (bindNT gram.nE),
            seql
              [tokeq tokens.IfT, pnt gram.nE, tokeq tokens.ThenT, pnt gram.nE, tokeq tokens.ElseT, pnt gram.nE]
              (bindNT gram.nE),
            seql [tokeq tokens.FnT, pnt gram.nPattern, tokeq tokens.DarrowT, pnt gram.nE] (bindNT gram.nE),
            seql [tokeq tokens.CaseT, pnt gram.nE, tokeq tokens.OfT, pnt gram.nPEs] (bindNT gram.nE)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nDtypeDecls) nfn) i r eo errs k fk = pegexec.Looped ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nDtypeDecl) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql
          [pnt gram.nTypeName, tokeq tokens.EqualsT,
            peg_linfix (gram.mkNT gram.nDtypeCons) (pnt gram.nDconstructor) (tokeq tokens.BarT)]
          (bindNT gram.nDtypeDecl))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nDtypeCons) nfn) i r eo errs k fk = pegexec.Looped ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nDecls) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql [pnt gram.nDecl, pnt gram.nDecls] (bindNT gram.nDecls),
            seql [tokeq tokens.SemicolonT, pnt gram.nDecls] (bindNT gram.nDecls),
            pegf (peg.pegsym.empty []) (bindNT gram.nDecls)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nDecl) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [seql [tokeq tokens.ValT, pnt gram.nPattern, tokeq tokens.EqualsT, pnt gram.nE] (bindNT gram.nDecl),
            seql [tokeq tokens.FunT, pnt gram.nAndFDecls] (bindNT gram.nDecl),
            seql [tokeq tokens.ExceptionT, pnt gram.nDconstructor] (bindNT gram.nDecl),
            seql [tokeq tokens.LocalT, pnt gram.nDecls, tokeq tokens.InT, pnt gram.nDecls, tokeq tokens.EndT]
              (bindNT gram.nDecl),
            seql [pnt gram.nTypeDec] (bindNT gram.nDecl), seql [pnt gram.nTypeAbbrevDec] (bindNT gram.nDecl),
            seql [tokeq tokens.OpenT, pnt gram.nModPath] (bindNT gram.nDecl),
            seql [pnt gram.nStructure] (bindNT gram.nDecl)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nDconstructor) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [pnt gram.nUQConstructorName, pnt gram.nTbaseList] (bindNT gram.nDconstructor)) i r eo errs
        (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nDType) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (seql [pnt gram.nTbase, peg.rpt (pnt gram.nTyOp) FLAT]
          (fun subs =>
            (match subs with
            | [] => []
            | h :: t =>
              [FOLDL (fun a b => mkNd (gram.mkNT gram.nDType) [a, b]) (mkNd (gram.mkNT gram.nDType) [h]) t])))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nConstructorName) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (choicel
          [pegf (pnt gram.nUQConstructorName) (bindNT gram.nConstructorName),
            peg.tok
              (fun t =>
                OPTION_BIND (tokenUtils.destLongidT t)
                    (fun
                      | ⟨str, s⟩ =>
                        HOL.OPTION_GUARD
                          (s ≠ (mlstring.mlit "") ∧
                            isAlpha (mlstring.strsub s 0) ∧ isUpper (mlstring.strsub s 0))) =
                  some ())
              (bindNT gram.nConstructorName ∘ mktokLf)])
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nCompOps) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG
        (pegf (choicel [tokeq (tokens.SymbolT (mlstring.mlit ":=")), tokeq (tokens.AlphaT (mlstring.mlit "o"))])
          (bindNT gram.nCompOps))
        i r eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nAndFDecls) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG (peg_linfix (gram.mkNT gram.nAndFDecls) (pnt gram.nFDecl) (tokeq tokens.AndT)) i r
        eo errs (pegexec.appf1 nfn k) fk ∧
    pegexec.peg_exec cmlPEG (peg.nt (gram.mkNT gram.nAddOps) nfn) i r eo errs k fk =
      pegexec.peg_exec cmlPEG (pegf (tokSymP (gram.validAddSym ∘ mlstring.explode)) (bindNT gram.nAddOps)) i r
        eo errs (pegexec.appf1 nfn k) fk := by
  have pa : (fun pts : List mlptree => if LENGTH pts = 1 then bindNT nPapp (bindNT nPbase pts) else
        (match pts with | [] => [] | [_] => [] | _ :: _ :: _ => ptPapply pts)) =
      (fun pts => if pts.length = 1 then bindNT nPapp (bindNT nPbase pts) else ptPapply pts) := by
    funext pts
    cases pts with
    | nil => rfl
    | cons a l => cases l <;> rfl
  repeat' apply And.intro
  all_goals first
    | apply Aux.M3PartA.missing_nt; exact Aux.M3PartA.updated_none (by rfl)
    | apply Aux.M3PartA.exec_nt
      first
      | exact Aux.M3PartA.updated_lookup (by rfl)
      | rw [pa]; exact Aux.M3PartA.updated_lookup (by rfl)
      | simp only [Aux.M3PartA.bind_guard, Prod.exists]; exact Aux.M3PartA.updated_lookup (by rfl)

/- HOL4: FRANGE fm = IMAGE (FAPPLY fm) (FDOM fm) -/
theorem frange_image {α β : Type} [Nonempty β] (fm : fmap α β) :
    FRANGE fm = IMAGE (FAPPLY fm) (FDOM fm) := by
  funext y
  apply propext
  unfold FRANGE IMAGE
  grind

/- HOL4: peg0 G (pegf s f) = peg0 G s -/
theorem peg0_pegf {α β γ δ : Type} (G : peg.peg α β (List γ) δ) (s : peg.pegsym α β (List γ) δ)
    (f : List γ → List γ) :
    peg.peg0 G (pegf s f) ↔ peg.peg0 G s := by
  constructor
  · intro h
    cases h with | seq a _ => exact a
  · exact fun h => .seq h .empty

/- HOL4: (peg0 G (seql [] f) ⇔ T) ∧
  (peg0 G (seql (h::t) f) ⇔ peg0 G h ∧ peg0 G (seql t I)) -/
theorem peg0_seql {α β γ δ : Type} (G : peg.peg α β (List γ) δ) (f : List γ → List γ)
    (h : peg.pegsym α β (List γ) δ) (t : List (peg.pegsym α β (List γ) δ)) :
    (peg.peg0 G (seql [] f) ↔ True) ∧ (peg.peg0 G (seql (h :: t) f) ↔ peg.peg0 G h ∧ peg.peg0 G (seql t I)) := by
  simp only [seql, peg0_pegf, List.foldr_nil, List.foldr_cons]
  refine ⟨iff_true_intro .empty, ?_⟩
  constructor
  · intro hp
    cases hp with | seq a b => exact ⟨a, b⟩
  · exact fun ⟨a, b⟩ => .seq a b

/- HOL4: peg0 G (tokeq t) = F -/
theorem peg0_tokeq {β δ : Type} (G : peg.peg token β (List mlptree) δ) (t : token) :
    peg.peg0 G (tokeq t) ↔ False := by
  constructor <;> intro h <;> cases h

/- HOL4: peg0 G (tokSymP P) ⇔ F -/
theorem peg0_tokSymP {β δ : Type} (G : peg.peg token β (List mlptree) δ) (P : mlstring.mlstring → Prop) :
    peg.peg0 G (tokSymP P) ↔ False := by
  constructor <;> intro h <;> cases h

/- HOL4: (peg0 G (choicel []) = F) ∧
  (peg0 G (choicel (h::t)) ⇔ peg0 G h ∨ pegfail G h ∧ peg0 G (choicel t)) -/
theorem peg0_choicel {α β γ δ : Type} (G : peg.peg α β (List γ) δ) (h : peg.pegsym α β (List γ) δ)
    (t : List (peg.pegsym α β (List γ) δ)) :
    (peg.peg0 G (choicel []) ↔ False) ∧
      (peg.peg0 G (choicel (h :: t)) ↔ peg.peg0 G h ∨ peg.pegfail G h ∧ peg.peg0 G (choicel t)) := by
  constructor
  · constructor
    · intro h
      cases h with | not hf => cases hf
    · exact False.elim
  · constructor
    · intro hp
      cases hp with
      | choiceL a => exact Or.inl a
      | choiceR a b => exact Or.inr ⟨a, b⟩
    · rintro (a | ⟨a,b⟩)
      · exact .choiceL a
      · exact .choiceR a b

/- HOL4: wfpeg cmlPEG (pnt nNonETopLevelDecs) ∧ wfpeg cmlPEG (pnt nTopLevelDecs) ∧
  wfpeg cmlPEG (pnt nOptionalSignatureAscription) ∧ wfpeg cmlPEG (pnt nAndFDecls) ∧ wfpeg cmlPEG (pnt nDconstructor) ∧
  wfpeg cmlPEG (pnt nDecls) ∧ wfpeg cmlPEG (pnt nOptTypEqn) ∧ wfpeg cmlPEG (pnt nDtypeDecl) ∧
  wfpeg cmlPEG (pnt nElist1) ∧ wfpeg cmlPEG (pnt nEseq) ∧ wfpeg cmlPEG (pnt nTypeList2) ∧
  wfpeg cmlPEG (pnt nTypeList1) ∧ wfpeg cmlPEG (pnt nType) ∧ wfpeg cmlPEG (pnt nE) ∧ wfpeg cmlPEG (pnt nEhandle) ∧
  wfpeg cmlPEG (pnt nPEsfx) ∧ wfpeg cmlPEG (pnt nPE) ∧ wfpeg cmlPEG (pnt nElogicOR) ∧ wfpeg cmlPEG (pnt nElogicAND) ∧
  wfpeg cmlPEG (pnt nEtyped) ∧ wfpeg cmlPEG (pnt nEbefore) ∧ wfpeg cmlPEG (pnt nEcomp) ∧ wfpeg cmlPEG (pnt nErel) ∧
  wfpeg cmlPEG (pnt nElistop) ∧ wfpeg cmlPEG (pnt nEadd) ∧ wfpeg cmlPEG (pnt nEmult) ∧ wfpeg cmlPEG (pnt nEapp) ∧
  wfpeg cmlPEG (pnt nEbase) ∧ wfpeg cmlPEG (pnt nEliteral) ∧ wfpeg cmlPEG (pnt nOpID) ∧ wfpeg cmlPEG (pnt nCompOps) ∧
  wfpeg cmlPEG (pnt nAddOps) ∧ wfpeg cmlPEG (pnt nFDecl) ∧ wfpeg cmlPEG (pnt nFQV) ∧ wfpeg cmlPEG (pnt nLetDecs) ∧
  wfpeg cmlPEG (pnt nLetDec) ∧ wfpeg cmlPEG (pnt nMultOps) ∧ wfpeg cmlPEG (pnt nPEs) ∧ wfpeg cmlPEG (pnt nPbaseList1) ∧
  wfpeg cmlPEG (pnt nPatternList) ∧ wfpeg cmlPEG (pnt nPattern) ∧ wfpeg cmlPEG (pnt nPas) ∧ wfpeg cmlPEG (pnt nPcons) ∧
  wfpeg cmlPEG (pnt nPapp) ∧ wfpeg cmlPEG (pnt nPbase) ∧ wfpeg cmlPEG (pnt nPtuple) ∧ wfpeg cmlPEG (pnt nRelOps) ∧
  wfpeg cmlPEG (pnt nListOps) ∧ wfpeg cmlPEG (pnt nPType) ∧ wfpeg cmlPEG (pnt nDType) ∧ wfpeg cmlPEG (pnt nTbaseList) ∧
  wfpeg cmlPEG (pnt nPTbase) ∧ wfpeg cmlPEG (pnt nTbase) ∧ wfpeg cmlPEG (pnt nTyOp) ∧ wfpeg cmlPEG (pnt nTypeName) ∧
  wfpeg cmlPEG (pnt nTyVarList) ∧ wfpeg cmlPEG (pnt nConstructorName) ∧ wfpeg cmlPEG (pnt nModPath) ∧
  wfpeg cmlPEG (pnt nStructName) ∧ wfpeg cmlPEG (pnt nUQConstructorName) ∧ wfpeg cmlPEG (pnt nUQTyOp) ∧
  wfpeg cmlPEG (pnt nDecl) ∧ wfpeg cmlPEG (pnt nStructure) ∧ wfpeg cmlPEG (pnt nSignatureValue) ∧
  wfpeg cmlPEG (pnt nSpecLineList) ∧ wfpeg cmlPEG (pnt nSpecLine) ∧ wfpeg cmlPEG (pnt nTypeAbbrevDec) ∧
  wfpeg cmlPEG (pnt nTypeDec) ∧ wfpeg cmlPEG (pnt nTyvarN) ∧ wfpeg cmlPEG (pnt nV) -/
end cmlPEG

namespace Aux.M3PartA
open gram HOL

def pegRank : NT → Nat
  | .inl .nPConApp | .inl .nEtuple | .inl .nElist2 | .inl .nDtypeCons | .inl .nDtypeDecls => 0
  | .inl .nFQV | .inl .nTyOp | .inl .nTypeName | .inl .nTyVarList | .inl .nDconstructor | .inl .nConstructorName | .inl .nFDecl | .inl .nDecl | .inl .nSpecLine | .inl .nModPath => 2
  | .inl .nEbase | .inl .nTbase | .inl .nPTbase | .inl .nPbase | .inl .nAndFDecls | .inl .nLetDecs | .inl .nDecls | .inl .nNonETopLevelDecs | .inl .nSpecLineList | .inl .nDtypeDecl => 3
  | .inl .nEapp | .inl .nDType | .inl .nPbaseList1 | .inl .nTbaseList | .inl .nPapp => 4
  | .inl .nEmult | .inl .nPType | .inl .nPcons => 5
  | .inl .nEadd | .inl .nType | .inl .nPas => 6
  | .inl .nElistop | .inl .nTypeList1 | .inl .nTypeList2 | .inl .nPattern => 7
  | .inl .nErel | .inl .nPEs | .inl .nPatternList => 8
  | .inl .nEcomp => 9
  | .inl .nEbefore => 10
  | .inl .nEtyped => 11
  | .inl .nElogicAND => 12
  | .inl .nElogicOR => 13
  | .inl .nEhandle | .inl .nPE => 14
  | .inl .nE => 15
  | .inl .nElist1 | .inl .nEseq | .inl .nTopLevelDecs => 16
  | .inl _ => 1
  | .inr _ => 0

def nullableNonterminal : NT → Bool
  | .inl .nOptionalSignatureAscription | .inl .nOptTypEqn | .inl .nNonETopLevelDecs
  | .inl .nTopLevelDecs | .inl .nDecls | .inl .nLetDecs | .inl .nPEsfx
  | .inl .nSpecLineList | .inl .nTbaseList => true
  | _ => false

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem cake_peg_certificate :
    (∀ n, pegRank n ≠ 0 → ∀ f, peg.wfpeg cmlPEG.cmlPEG (.nt n f)) ∧ peg.wfG cmlPEG.cmlPEG := by
  apply certify_peg cmlPEG.cmlPEG _ rfl nullableNonterminal pegRank
  · intro n hn
    apply (Aux.FDOM_iff _ _).1
    rw [cmlPEG.FDOM_cmlPEG]
    change n ∈ (_ : List NT)
    cases n with
    | inr => exact False.elim (hn rfl)
    | inl n =>
      cases n <;> first
        | exact False.elim (hn rfl)
        | repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · rfl
  · rfl

end Aux.M3PartA

namespace cmlPEG
open HOL gram tokens tokenUtils mlstring location grammar peg

theorem cml_wfpeg_thm :
    peg.wfpeg cmlPEG (pnt gram.nNonETopLevelDecs) ∧
    peg.wfpeg cmlPEG (pnt gram.nTopLevelDecs) ∧
    peg.wfpeg cmlPEG (pnt gram.nOptionalSignatureAscription) ∧
    peg.wfpeg cmlPEG (pnt gram.nAndFDecls) ∧
    peg.wfpeg cmlPEG (pnt gram.nDconstructor) ∧
    peg.wfpeg cmlPEG (pnt gram.nDecls) ∧
    peg.wfpeg cmlPEG (pnt gram.nOptTypEqn) ∧
    peg.wfpeg cmlPEG (pnt gram.nDtypeDecl) ∧
    peg.wfpeg cmlPEG (pnt gram.nElist1) ∧
    peg.wfpeg cmlPEG (pnt gram.nEseq) ∧
    peg.wfpeg cmlPEG (pnt gram.nTypeList2) ∧
    peg.wfpeg cmlPEG (pnt gram.nTypeList1) ∧
    peg.wfpeg cmlPEG (pnt gram.nType) ∧
    peg.wfpeg cmlPEG (pnt gram.nE) ∧
    peg.wfpeg cmlPEG (pnt gram.nEhandle) ∧
    peg.wfpeg cmlPEG (pnt gram.nPEsfx) ∧
    peg.wfpeg cmlPEG (pnt gram.nPE) ∧
    peg.wfpeg cmlPEG (pnt gram.nElogicOR) ∧
    peg.wfpeg cmlPEG (pnt gram.nElogicAND) ∧
    peg.wfpeg cmlPEG (pnt gram.nEtyped) ∧
    peg.wfpeg cmlPEG (pnt gram.nEbefore) ∧
    peg.wfpeg cmlPEG (pnt gram.nEcomp) ∧
    peg.wfpeg cmlPEG (pnt gram.nErel) ∧
    peg.wfpeg cmlPEG (pnt gram.nElistop) ∧
    peg.wfpeg cmlPEG (pnt gram.nEadd) ∧
    peg.wfpeg cmlPEG (pnt gram.nEmult) ∧
    peg.wfpeg cmlPEG (pnt gram.nEapp) ∧
    peg.wfpeg cmlPEG (pnt gram.nEbase) ∧
    peg.wfpeg cmlPEG (pnt gram.nEliteral) ∧
    peg.wfpeg cmlPEG (pnt gram.nOpID) ∧
    peg.wfpeg cmlPEG (pnt gram.nCompOps) ∧
    peg.wfpeg cmlPEG (pnt gram.nAddOps) ∧
    peg.wfpeg cmlPEG (pnt gram.nFDecl) ∧
    peg.wfpeg cmlPEG (pnt gram.nFQV) ∧
    peg.wfpeg cmlPEG (pnt gram.nLetDecs) ∧
    peg.wfpeg cmlPEG (pnt gram.nLetDec) ∧
    peg.wfpeg cmlPEG (pnt gram.nMultOps) ∧
    peg.wfpeg cmlPEG (pnt gram.nPEs) ∧
    peg.wfpeg cmlPEG (pnt gram.nPbaseList1) ∧
    peg.wfpeg cmlPEG (pnt gram.nPatternList) ∧
    peg.wfpeg cmlPEG (pnt gram.nPattern) ∧
    peg.wfpeg cmlPEG (pnt gram.nPas) ∧
    peg.wfpeg cmlPEG (pnt gram.nPcons) ∧
    peg.wfpeg cmlPEG (pnt gram.nPapp) ∧
    peg.wfpeg cmlPEG (pnt gram.nPbase) ∧
    peg.wfpeg cmlPEG (pnt gram.nPtuple) ∧
    peg.wfpeg cmlPEG (pnt gram.nRelOps) ∧
    peg.wfpeg cmlPEG (pnt gram.nListOps) ∧
    peg.wfpeg cmlPEG (pnt gram.nPType) ∧
    peg.wfpeg cmlPEG (pnt gram.nDType) ∧
    peg.wfpeg cmlPEG (pnt gram.nTbaseList) ∧
    peg.wfpeg cmlPEG (pnt gram.nPTbase) ∧
    peg.wfpeg cmlPEG (pnt gram.nTbase) ∧
    peg.wfpeg cmlPEG (pnt gram.nTyOp) ∧
    peg.wfpeg cmlPEG (pnt gram.nTypeName) ∧
    peg.wfpeg cmlPEG (pnt gram.nTyVarList) ∧
    peg.wfpeg cmlPEG (pnt gram.nConstructorName) ∧
    peg.wfpeg cmlPEG (pnt gram.nModPath) ∧
    peg.wfpeg cmlPEG (pnt gram.nStructName) ∧
    peg.wfpeg cmlPEG (pnt gram.nUQConstructorName) ∧
    peg.wfpeg cmlPEG (pnt gram.nUQTyOp) ∧
    peg.wfpeg cmlPEG (pnt gram.nDecl) ∧
    peg.wfpeg cmlPEG (pnt gram.nStructure) ∧
    peg.wfpeg cmlPEG (pnt gram.nSignatureValue) ∧
    peg.wfpeg cmlPEG (pnt gram.nSpecLineList) ∧
    peg.wfpeg cmlPEG (pnt gram.nSpecLine) ∧
    peg.wfpeg cmlPEG (pnt gram.nTypeAbbrevDec) ∧
    peg.wfpeg cmlPEG (pnt gram.nTypeDec) ∧
    peg.wfpeg cmlPEG (pnt gram.nTyvarN) ∧
    peg.wfpeg cmlPEG (pnt gram.nV) := by
  repeat' apply And.intro
  all_goals exact Aux.M3PartA.cake_peg_certificate.1 _ (by decide) _

/- HOL4: subexprs (pnt n) = {pnt n} -/
theorem subexprs_pnt {α β γ : Type} (n : MMLnonT) :
    peg.subexprs (pnt n : pegsym α MMLnonT β γ) = LIST_TO_SET [pnt n] := by
  funext x
  simp [pnt, peg.subexprs, LIST_TO_SET, INSERT, EMPTY]

/- HOL4: Gexprs cmlPEG =
  pnt nTopLevelDecs INSERT
  choice
    (seq (seq (pnt nDecl) (seq (pnt nNonETopLevelDecs) (empty []) $++) $++) (empty [])
       (λl1 l2. bindNT nNonETopLevelDecs l1))
    (choice
       (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nTopLevelDecs) (empty []) $++) $++) (empty [])
          (λl1 l2. bindNT nNonETopLevelDecs l1))
       (choice (seq (empty []) (empty []) (λl1 l2. bindNT nNonETopLevelDecs l1)) (not (empty []) []) sumID) sumID) sumID INSERT
  seq (seq (pnt nDecl) (seq (pnt nNonETopLevelDecs) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nNonETopLevelDecs l1) INSERT seq (pnt nDecl) (seq (pnt nNonETopLevelDecs) (empty []) $++) $++ INSERT
  pnt nDecl INSERT seq (pnt nNonETopLevelDecs) (empty []) $++ INSERT pnt nNonETopLevelDecs INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nTopLevelDecs) (empty []) $++) $++) (empty [])
       (λl1 l2. bindNT nNonETopLevelDecs l1))
    (choice (seq (empty []) (empty []) (λl1 l2. bindNT nNonETopLevelDecs l1)) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nTopLevelDecs) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nNonETopLevelDecs l1) INSERT
  seq (tok ($= SemicolonT) mktokLf) (seq (pnt nTopLevelDecs) (empty []) $++) $++ INSERT
  tok ($= SemicolonT) mktokLf INSERT seq (pnt nTopLevelDecs) (empty []) $++ INSERT pnt nTopLevelDecs INSERT
  empty [] INSERT
  choice (seq (empty []) (empty []) (λl1 l2. bindNT nNonETopLevelDecs l1)) (not (empty []) []) sumID INSERT
  seq (empty []) (empty []) (λl1 l2. bindNT nNonETopLevelDecs l1) INSERT empty [] INSERT not (empty []) [] INSERT
  empty [] INSERT
  choice
    (seq (seq (pnt nE) (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nTopLevelDecs) (empty []) $++) $++) $++) (empty [])
       (λl1 l2. bindNT nTopLevelDecs l1))
    (choice
       (seq (seq (pnt nDecl) (seq (pnt nNonETopLevelDecs) (empty []) $++) $++) (empty [])
          (λl1 l2. bindNT nTopLevelDecs l1))
       (choice
          (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nTopLevelDecs) (empty []) $++) $++) (empty [])
             (λl1 l2. bindNT nTopLevelDecs l1))
          (choice (seq (empty []) (empty []) (λl1 l2. bindNT nTopLevelDecs l1)) (not (empty []) []) sumID) sumID) sumID)
    sumID INSERT
  seq (seq (pnt nE) (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nTopLevelDecs) (empty []) $++) $++) $++) (empty [])
    (λl1 l2. bindNT nTopLevelDecs l1) INSERT
  seq (pnt nE) (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nTopLevelDecs) (empty []) $++) $++) $++ INSERT pnt nE INSERT
  seq (tok ($= SemicolonT) mktokLf) (seq (pnt nTopLevelDecs) (empty []) $++) $++ INSERT
  tok ($= SemicolonT) mktokLf INSERT seq (pnt nTopLevelDecs) (empty []) $++ INSERT pnt nTopLevelDecs INSERT
  empty [] INSERT
  choice
    (seq (seq (pnt nDecl) (seq (pnt nNonETopLevelDecs) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nTopLevelDecs l1))
    (choice
       (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nTopLevelDecs) (empty []) $++) $++) (empty [])
          (λl1 l2. bindNT nTopLevelDecs l1))
       (choice (seq (empty []) (empty []) (λl1 l2. bindNT nTopLevelDecs l1)) (not (empty []) []) sumID) sumID) sumID INSERT
  seq (seq (pnt nDecl) (seq (pnt nNonETopLevelDecs) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nTopLevelDecs l1) INSERT
  seq (pnt nDecl) (seq (pnt nNonETopLevelDecs) (empty []) $++) $++ INSERT pnt nDecl INSERT
  seq (pnt nNonETopLevelDecs) (empty []) $++ INSERT pnt nNonETopLevelDecs INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nTopLevelDecs) (empty []) $++) $++) (empty [])
       (λl1 l2. bindNT nTopLevelDecs l1))
    (choice (seq (empty []) (empty []) (λl1 l2. bindNT nTopLevelDecs l1)) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nTopLevelDecs) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nTopLevelDecs l1) INSERT
  seq (tok ($= SemicolonT) mktokLf) (seq (pnt nTopLevelDecs) (empty []) $++) $++ INSERT
  tok ($= SemicolonT) mktokLf INSERT seq (pnt nTopLevelDecs) (empty []) $++ INSERT pnt nTopLevelDecs INSERT
  empty [] INSERT choice (seq (empty []) (empty []) (λl1 l2. bindNT nTopLevelDecs l1)) (not (empty []) []) sumID INSERT
  seq (empty []) (empty []) (λl1 l2. bindNT nTopLevelDecs l1) INSERT empty [] INSERT not (empty []) [] INSERT
  empty [] INSERT
  seq
    (seq (tok ($= StructureT) mktokLf)
       (seq (pnt nStructName)
          (seq (pnt nOptionalSignatureAscription)
             (seq (tok ($= EqualsT) mktokLf)
                (seq (tok ($= StructT) mktokLf) (seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++)
                $++) $++) $++) $++) (empty []) (λl1 l2. bindNT nStructure l1) INSERT
  seq (tok ($= StructureT) mktokLf)
    (seq (pnt nStructName)
       (seq (pnt nOptionalSignatureAscription)
          (seq (tok ($= EqualsT) mktokLf)
             (seq (tok ($= StructT) mktokLf) (seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++)
             $++) $++) $++) $++ INSERT tok ($= StructureT) mktokLf INSERT
  seq (pnt nStructName)
    (seq (pnt nOptionalSignatureAscription)
       (seq (tok ($= EqualsT) mktokLf)
          (seq (tok ($= StructT) mktokLf) (seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++) $++)
       $++) $++ INSERT pnt nStructName INSERT
  seq (pnt nOptionalSignatureAscription)
    (seq (tok ($= EqualsT) mktokLf)
       (seq (tok ($= StructT) mktokLf) (seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++) $++) $++ INSERT
  pnt nOptionalSignatureAscription INSERT
  seq (tok ($= EqualsT) mktokLf)
    (seq (tok ($= StructT) mktokLf) (seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++) $++ INSERT
  tok ($= EqualsT) mktokLf INSERT
  seq (tok ($= StructT) mktokLf) (seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++ INSERT
  tok ($= StructT) mktokLf INSERT seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++ INSERT
  pnt nDecls INSERT seq (tok ($= EndT) mktokLf) (empty []) $++ INSERT tok ($= EndT) mktokLf INSERT empty [] INSERT
  seq (choice (pnt nStructName) (choice (tok isLongModidT mktokLf) (not (empty []) []) sumID) sumID) (empty [])
    (λl1 l2. bindNT nModPath l1) INSERT
  choice (pnt nStructName) (choice (tok isLongModidT mktokLf) (not (empty []) []) sumID) sumID INSERT
  pnt nStructName INSERT choice (tok isLongModidT mktokLf) (not (empty []) []) sumID INSERT
  tok isLongModidT mktokLf INSERT not (empty []) [] INSERT empty [] INSERT
  tok (λt. ∃s. t = AlphaT s ∧ s ≠ «») (bindNT nStructName ∘ mktokLf) INSERT
  seq
    (choice (seq (seq (tok ($= SealT) mktokLf) (seq (pnt nSignatureValue) (empty []) $++) $++) (empty []) (λl1 l2. l1))
       (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) (λl1 l2. bindNT nOptionalSignatureAscription l1) INSERT
  choice (seq (seq (tok ($= SealT) mktokLf) (seq (pnt nSignatureValue) (empty []) $++) $++) (empty []) (λl1 l2. l1))
    (choice (empty []) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= SealT) mktokLf) (seq (pnt nSignatureValue) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (tok ($= SealT) mktokLf) (seq (pnt nSignatureValue) (empty []) $++) $++ INSERT tok ($= SealT) mktokLf INSERT
  seq (pnt nSignatureValue) (empty []) $++ INSERT pnt nSignatureValue INSERT empty [] INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq (seq (tok ($= SigT) mktokLf) (seq (pnt nSpecLineList) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++)
    (empty []) (λl1 l2. bindNT nSignatureValue l1) INSERT
  seq (tok ($= SigT) mktokLf) (seq (pnt nSpecLineList) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++ INSERT
  tok ($= SigT) mktokLf INSERT seq (pnt nSpecLineList) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++ INSERT
  pnt nSpecLineList INSERT seq (tok ($= EndT) mktokLf) (empty []) $++ INSERT tok ($= EndT) mktokLf INSERT
  empty [] INSERT
  choice
    (seq (seq (pnt nSpecLine) (seq (pnt nSpecLineList) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nSpecLineList l1))
    (choice
       (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nSpecLineList) (empty []) $++) $++) (empty [])
          (λl1 l2. bindNT nSpecLineList l1))
       (choice (seq (empty []) (empty []) (λl1 l2. bindNT nSpecLineList l1)) (not (empty []) []) sumID) sumID) sumID INSERT
  seq (seq (pnt nSpecLine) (seq (pnt nSpecLineList) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nSpecLineList l1) INSERT
  seq (pnt nSpecLine) (seq (pnt nSpecLineList) (empty []) $++) $++ INSERT pnt nSpecLine INSERT
  seq (pnt nSpecLineList) (empty []) $++ INSERT pnt nSpecLineList INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nSpecLineList) (empty []) $++) $++) (empty [])
       (λl1 l2. bindNT nSpecLineList l1))
    (choice (seq (empty []) (empty []) (λl1 l2. bindNT nSpecLineList l1)) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nSpecLineList) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nSpecLineList l1) INSERT
  seq (tok ($= SemicolonT) mktokLf) (seq (pnt nSpecLineList) (empty []) $++) $++ INSERT
  tok ($= SemicolonT) mktokLf INSERT seq (pnt nSpecLineList) (empty []) $++ INSERT pnt nSpecLineList INSERT
  empty [] INSERT choice (seq (empty []) (empty []) (λl1 l2. bindNT nSpecLineList l1)) (not (empty []) []) sumID INSERT
  seq (empty []) (empty []) (λl1 l2. bindNT nSpecLineList l1) INSERT empty [] INSERT not (empty []) [] INSERT
  empty [] INSERT
  choice
    (seq
       (seq (tok ($= ValT) mktokLf)
          (seq (pnt nV) (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) $++) $++) (empty [])
       (λl1 l2. bindNT nSpecLine l1))
    (choice
       (seq (seq (tok ($= TypeT) mktokLf) (seq (pnt nTypeName) (seq (pnt nOptTypEqn) (empty []) $++) $++) $++)
          (empty []) (λl1 l2. bindNT nSpecLine l1))
       (choice
          (seq (seq (tok ($= ExceptionT) mktokLf) (seq (pnt nDconstructor) (empty []) $++) $++) (empty [])
             (λl1 l2. bindNT nSpecLine l1))
          (choice (seq (pnt nTypeDec) (empty []) (λl1 l2. bindNT nSpecLine l1)) (not (empty []) []) sumID) sumID) sumID)
    sumID INSERT
  seq
    (seq (tok ($= ValT) mktokLf) (seq (pnt nV) (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) $++)
       $++) (empty []) (λl1 l2. bindNT nSpecLine l1) INSERT
  seq (tok ($= ValT) mktokLf) (seq (pnt nV) (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) $++)
    $++ INSERT tok ($= ValT) mktokLf INSERT
  seq (pnt nV) (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) $++ INSERT pnt nV INSERT
  seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++ INSERT tok ($= ColonT) mktokLf INSERT
  seq (pnt nType) (empty []) $++ INSERT pnt nType INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= TypeT) mktokLf) (seq (pnt nTypeName) (seq (pnt nOptTypEqn) (empty []) $++) $++) $++) (empty [])
       (λl1 l2. bindNT nSpecLine l1))
    (choice
       (seq (seq (tok ($= ExceptionT) mktokLf) (seq (pnt nDconstructor) (empty []) $++) $++) (empty [])
          (λl1 l2. bindNT nSpecLine l1))
       (choice (seq (pnt nTypeDec) (empty []) (λl1 l2. bindNT nSpecLine l1)) (not (empty []) []) sumID) sumID) sumID INSERT
  seq (seq (tok ($= TypeT) mktokLf) (seq (pnt nTypeName) (seq (pnt nOptTypEqn) (empty []) $++) $++) $++) (empty [])
    (λl1 l2. bindNT nSpecLine l1) INSERT
  seq (tok ($= TypeT) mktokLf) (seq (pnt nTypeName) (seq (pnt nOptTypEqn) (empty []) $++) $++) $++ INSERT
  tok ($= TypeT) mktokLf INSERT seq (pnt nTypeName) (seq (pnt nOptTypEqn) (empty []) $++) $++ INSERT
  pnt nTypeName INSERT seq (pnt nOptTypEqn) (empty []) $++ INSERT pnt nOptTypEqn INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= ExceptionT) mktokLf) (seq (pnt nDconstructor) (empty []) $++) $++) (empty [])
       (λl1 l2. bindNT nSpecLine l1))
    (choice (seq (pnt nTypeDec) (empty []) (λl1 l2. bindNT nSpecLine l1)) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= ExceptionT) mktokLf) (seq (pnt nDconstructor) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nSpecLine l1) INSERT
  seq (tok ($= ExceptionT) mktokLf) (seq (pnt nDconstructor) (empty []) $++) $++ INSERT
  tok ($= ExceptionT) mktokLf INSERT seq (pnt nDconstructor) (empty []) $++ INSERT pnt nDconstructor INSERT
  empty [] INSERT choice (seq (pnt nTypeDec) (empty []) (λl1 l2. bindNT nSpecLine l1)) (not (empty []) []) sumID INSERT
  seq (pnt nTypeDec) (empty []) (λl1 l2. bindNT nSpecLine l1) INSERT pnt nTypeDec INSERT empty [] INSERT
  not (empty []) [] INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= EqualsT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nOptTypEqn l1))
    (choice (seq (empty []) (empty []) (λl1 l2. bindNT nOptTypEqn l1)) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= EqualsT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nOptTypEqn l1) INSERT
  seq (tok ($= EqualsT) mktokLf) (seq (pnt nType) (empty []) $++) $++ INSERT tok ($= EqualsT) mktokLf INSERT
  seq (pnt nType) (empty []) $++ INSERT pnt nType INSERT empty [] INSERT
  choice (seq (empty []) (empty []) (λl1 l2. bindNT nOptTypEqn l1)) (not (empty []) []) sumID INSERT
  seq (empty []) (empty []) (λl1 l2. bindNT nOptTypEqn l1) INSERT empty [] INSERT not (empty []) [] INSERT
  empty [] INSERT
  choice (seq (seq (pnt nDecl) (seq (pnt nDecls) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nDecls l1))
    (choice
       (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nDecls) (empty []) $++) $++) (empty [])
          (λl1 l2. bindNT nDecls l1))
       (choice (seq (empty []) (empty []) (λl1 l2. bindNT nDecls l1)) (not (empty []) []) sumID) sumID) sumID INSERT
  seq (seq (pnt nDecl) (seq (pnt nDecls) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nDecls l1) INSERT
  seq (pnt nDecl) (seq (pnt nDecls) (empty []) $++) $++ INSERT pnt nDecl INSERT seq (pnt nDecls) (empty []) $++ INSERT
  pnt nDecls INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nDecls) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nDecls l1))
    (choice (seq (empty []) (empty []) (λl1 l2. bindNT nDecls l1)) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nDecls) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nDecls l1) INSERT
  seq (tok ($= SemicolonT) mktokLf) (seq (pnt nDecls) (empty []) $++) $++ INSERT tok ($= SemicolonT) mktokLf INSERT
  seq (pnt nDecls) (empty []) $++ INSERT pnt nDecls INSERT empty [] INSERT
  choice (seq (empty []) (empty []) (λl1 l2. bindNT nDecls l1)) (not (empty []) []) sumID INSERT
  seq (empty []) (empty []) (λl1 l2. bindNT nDecls l1) INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq
    (seq (tok ($= TypeT) mktokLf)
       (seq (pnt nTypeName) (seq (tok ($= EqualsT) mktokLf) (seq (pnt nType) (empty []) $++) $++) $++) $++) (empty [])
    (λl1 l2. bindNT nTypeAbbrevDec l1) INSERT
  seq (tok ($= TypeT) mktokLf)
    (seq (pnt nTypeName) (seq (tok ($= EqualsT) mktokLf) (seq (pnt nType) (empty []) $++) $++) $++) $++ INSERT
  tok ($= TypeT) mktokLf INSERT
  seq (pnt nTypeName) (seq (tok ($= EqualsT) mktokLf) (seq (pnt nType) (empty []) $++) $++) $++ INSERT
  pnt nTypeName INSERT seq (tok ($= EqualsT) mktokLf) (seq (pnt nType) (empty []) $++) $++ INSERT
  tok ($= EqualsT) mktokLf INSERT seq (pnt nType) (empty []) $++ INSERT pnt nType INSERT empty [] INSERT
  choice
    (seq
       (seq (tok ($= ValT) mktokLf)
          (seq (pnt nPattern) (seq (tok ($= EqualsT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) (empty [])
       (λl1 l2. bindNT nDecl l1))
    (choice
       (seq (seq (tok ($= FunT) mktokLf) (seq (pnt nAndFDecls) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nDecl l1))
       (choice
          (seq (seq (tok ($= ExceptionT) mktokLf) (seq (pnt nDconstructor) (empty []) $++) $++) (empty [])
             (λl1 l2. bindNT nDecl l1))
          (choice
             (seq
                (seq (tok ($= LocalT) mktokLf)
                   (seq (pnt nDecls)
                      (seq (tok ($= InT) mktokLf) (seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++)
                         $++) $++) $++) (empty []) (λl1 l2. bindNT nDecl l1))
             (choice (seq (seq (pnt nTypeDec) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1))
                (choice (seq (seq (pnt nTypeAbbrevDec) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1))
                   (choice
                      (seq (seq (tok ($= OpenT) mktokLf) (seq (pnt nModPath) (empty []) $++) $++) (empty [])
                         (λl1 l2. bindNT nDecl l1))
                      (choice (seq (seq (pnt nStructure) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1))
                         (not (empty []) []) sumID) sumID) sumID) sumID) sumID) sumID) sumID) sumID INSERT
  seq
    (seq (tok ($= ValT) mktokLf)
       (seq (pnt nPattern) (seq (tok ($= EqualsT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) (empty [])
    (λl1 l2. bindNT nDecl l1) INSERT
  seq (tok ($= ValT) mktokLf)
    (seq (pnt nPattern) (seq (tok ($= EqualsT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++ INSERT
  tok ($= ValT) mktokLf INSERT
  seq (pnt nPattern) (seq (tok ($= EqualsT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++ INSERT pnt nPattern INSERT
  seq (tok ($= EqualsT) mktokLf) (seq (pnt nE) (empty []) $++) $++ INSERT tok ($= EqualsT) mktokLf INSERT
  seq (pnt nE) (empty []) $++ INSERT pnt nE INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= FunT) mktokLf) (seq (pnt nAndFDecls) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nDecl l1))
    (choice
       (seq (seq (tok ($= ExceptionT) mktokLf) (seq (pnt nDconstructor) (empty []) $++) $++) (empty [])
          (λl1 l2. bindNT nDecl l1))
       (choice
          (seq
             (seq (tok ($= LocalT) mktokLf)
                (seq (pnt nDecls)
                   (seq (tok ($= InT) mktokLf) (seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++)
                   $++) $++) (empty []) (λl1 l2. bindNT nDecl l1))
          (choice (seq (seq (pnt nTypeDec) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1))
             (choice (seq (seq (pnt nTypeAbbrevDec) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1))
                (choice
                   (seq (seq (tok ($= OpenT) mktokLf) (seq (pnt nModPath) (empty []) $++) $++) (empty [])
                      (λl1 l2. bindNT nDecl l1))
                   (choice (seq (seq (pnt nStructure) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1))
                      (not (empty []) []) sumID) sumID) sumID) sumID) sumID) sumID) sumID INSERT
  seq (seq (tok ($= FunT) mktokLf) (seq (pnt nAndFDecls) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nDecl l1) INSERT
  seq (tok ($= FunT) mktokLf) (seq (pnt nAndFDecls) (empty []) $++) $++ INSERT tok ($= FunT) mktokLf INSERT
  seq (pnt nAndFDecls) (empty []) $++ INSERT pnt nAndFDecls INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= ExceptionT) mktokLf) (seq (pnt nDconstructor) (empty []) $++) $++) (empty [])
       (λl1 l2. bindNT nDecl l1))
    (choice
       (seq
          (seq (tok ($= LocalT) mktokLf)
             (seq (pnt nDecls)
                (seq (tok ($= InT) mktokLf) (seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++) $++)
             $++) (empty []) (λl1 l2. bindNT nDecl l1))
       (choice (seq (seq (pnt nTypeDec) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1))
          (choice (seq (seq (pnt nTypeAbbrevDec) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1))
             (choice
                (seq (seq (tok ($= OpenT) mktokLf) (seq (pnt nModPath) (empty []) $++) $++) (empty [])
                   (λl1 l2. bindNT nDecl l1))
                (choice (seq (seq (pnt nStructure) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1))
                   (not (empty []) []) sumID) sumID) sumID) sumID) sumID) sumID INSERT
  seq (seq (tok ($= ExceptionT) mktokLf) (seq (pnt nDconstructor) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nDecl l1) INSERT
  seq (tok ($= ExceptionT) mktokLf) (seq (pnt nDconstructor) (empty []) $++) $++ INSERT
  tok ($= ExceptionT) mktokLf INSERT seq (pnt nDconstructor) (empty []) $++ INSERT pnt nDconstructor INSERT
  empty [] INSERT
  choice
    (seq
       (seq (tok ($= LocalT) mktokLf)
          (seq (pnt nDecls)
             (seq (tok ($= InT) mktokLf) (seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++) $++)
          $++) (empty []) (λl1 l2. bindNT nDecl l1))
    (choice (seq (seq (pnt nTypeDec) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1))
       (choice (seq (seq (pnt nTypeAbbrevDec) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1))
          (choice
             (seq (seq (tok ($= OpenT) mktokLf) (seq (pnt nModPath) (empty []) $++) $++) (empty [])
                (λl1 l2. bindNT nDecl l1))
             (choice (seq (seq (pnt nStructure) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1))
                (not (empty []) []) sumID) sumID) sumID) sumID) sumID INSERT
  seq
    (seq (tok ($= LocalT) mktokLf)
       (seq (pnt nDecls)
          (seq (tok ($= InT) mktokLf) (seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++) $++) $++)
    (empty []) (λl1 l2. bindNT nDecl l1) INSERT
  seq (tok ($= LocalT) mktokLf)
    (seq (pnt nDecls)
       (seq (tok ($= InT) mktokLf) (seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++) $++) $++ INSERT
  tok ($= LocalT) mktokLf INSERT
  seq (pnt nDecls) (seq (tok ($= InT) mktokLf) (seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++)
    $++ INSERT pnt nDecls INSERT
  seq (tok ($= InT) mktokLf) (seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++ INSERT
  tok ($= InT) mktokLf INSERT seq (pnt nDecls) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++ INSERT pnt nDecls INSERT
  seq (tok ($= EndT) mktokLf) (empty []) $++ INSERT tok ($= EndT) mktokLf INSERT empty [] INSERT
  choice (seq (seq (pnt nTypeDec) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1))
    (choice (seq (seq (pnt nTypeAbbrevDec) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1))
       (choice
          (seq (seq (tok ($= OpenT) mktokLf) (seq (pnt nModPath) (empty []) $++) $++) (empty [])
             (λl1 l2. bindNT nDecl l1))
          (choice (seq (seq (pnt nStructure) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1)) (not (empty []) [])
             sumID) sumID) sumID) sumID INSERT
  seq (seq (pnt nTypeDec) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1) INSERT
  seq (pnt nTypeDec) (empty []) $++ INSERT pnt nTypeDec INSERT empty [] INSERT
  choice (seq (seq (pnt nTypeAbbrevDec) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1))
    (choice
       (seq (seq (tok ($= OpenT) mktokLf) (seq (pnt nModPath) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nDecl l1))
       (choice (seq (seq (pnt nStructure) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1)) (not (empty []) [])
          sumID) sumID) sumID INSERT
  seq (seq (pnt nTypeAbbrevDec) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1) INSERT
  seq (pnt nTypeAbbrevDec) (empty []) $++ INSERT pnt nTypeAbbrevDec INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= OpenT) mktokLf) (seq (pnt nModPath) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nDecl l1))
    (choice (seq (seq (pnt nStructure) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1)) (not (empty []) []) sumID)
    sumID INSERT
  seq (seq (tok ($= OpenT) mktokLf) (seq (pnt nModPath) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nDecl l1) INSERT
  seq (tok ($= OpenT) mktokLf) (seq (pnt nModPath) (empty []) $++) $++ INSERT tok ($= OpenT) mktokLf INSERT
  seq (pnt nModPath) (empty []) $++ INSERT pnt nModPath INSERT empty [] INSERT
  choice (seq (seq (pnt nStructure) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1)) (not (empty []) []) sumID INSERT
  seq (seq (pnt nStructure) (empty []) $++) (empty []) (λl1 l2. bindNT nDecl l1) INSERT
  seq (pnt nStructure) (empty []) $++ INSERT pnt nStructure INSERT empty [] INSERT not (empty []) [] INSERT
  empty [] INSERT
  choice (seq (seq (pnt nLetDec) (seq (pnt nLetDecs) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nLetDecs l1))
    (choice
       (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nLetDecs) (empty []) $++) $++) (empty [])
          (λl1 l2. bindNT nLetDecs l1))
       (choice (seq (empty []) (empty []) (λl1 l2. bindNT nLetDecs l1)) (not (empty []) []) sumID) sumID) sumID INSERT
  seq (seq (pnt nLetDec) (seq (pnt nLetDecs) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nLetDecs l1) INSERT
  seq (pnt nLetDec) (seq (pnt nLetDecs) (empty []) $++) $++ INSERT pnt nLetDec INSERT
  seq (pnt nLetDecs) (empty []) $++ INSERT pnt nLetDecs INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nLetDecs) (empty []) $++) $++) (empty [])
       (λl1 l2. bindNT nLetDecs l1))
    (choice (seq (empty []) (empty []) (λl1 l2. bindNT nLetDecs l1)) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nLetDecs) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nLetDecs l1) INSERT seq (tok ($= SemicolonT) mktokLf) (seq (pnt nLetDecs) (empty []) $++) $++ INSERT
  tok ($= SemicolonT) mktokLf INSERT seq (pnt nLetDecs) (empty []) $++ INSERT pnt nLetDecs INSERT empty [] INSERT
  choice (seq (empty []) (empty []) (λl1 l2. bindNT nLetDecs l1)) (not (empty []) []) sumID INSERT
  seq (empty []) (empty []) (λl1 l2. bindNT nLetDecs l1) INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  choice
    (seq
       (seq (tok ($= ValT) mktokLf)
          (seq (pnt nPattern) (seq (tok ($= EqualsT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) (empty [])
       (λl1 l2. bindNT nLetDec l1))
    (choice
       (seq (seq (tok ($= FunT) mktokLf) (seq (pnt nAndFDecls) (empty []) $++) $++) (empty [])
          (λl1 l2. bindNT nLetDec l1))
       (choice
          (seq (seq (tok ($= OpenT) mktokLf) (seq (pnt nModPath) (empty []) $++) $++) (empty [])
             (λl1 l2. bindNT nLetDec l1)) (not (empty []) []) sumID) sumID) sumID INSERT
  seq
    (seq (tok ($= ValT) mktokLf)
       (seq (pnt nPattern) (seq (tok ($= EqualsT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) (empty [])
    (λl1 l2. bindNT nLetDec l1) INSERT
  seq (tok ($= ValT) mktokLf)
    (seq (pnt nPattern) (seq (tok ($= EqualsT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++ INSERT
  tok ($= ValT) mktokLf INSERT
  seq (pnt nPattern) (seq (tok ($= EqualsT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++ INSERT pnt nPattern INSERT
  seq (tok ($= EqualsT) mktokLf) (seq (pnt nE) (empty []) $++) $++ INSERT tok ($= EqualsT) mktokLf INSERT
  seq (pnt nE) (empty []) $++ INSERT pnt nE INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= FunT) mktokLf) (seq (pnt nAndFDecls) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nLetDec l1))
    (choice
       (seq (seq (tok ($= OpenT) mktokLf) (seq (pnt nModPath) (empty []) $++) $++) (empty [])
          (λl1 l2. bindNT nLetDec l1)) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= FunT) mktokLf) (seq (pnt nAndFDecls) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nLetDec l1) INSERT
  seq (tok ($= FunT) mktokLf) (seq (pnt nAndFDecls) (empty []) $++) $++ INSERT tok ($= FunT) mktokLf INSERT
  seq (pnt nAndFDecls) (empty []) $++ INSERT pnt nAndFDecls INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= OpenT) mktokLf) (seq (pnt nModPath) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nLetDec l1))
    (not (empty []) []) sumID INSERT
  seq (seq (tok ($= OpenT) mktokLf) (seq (pnt nModPath) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nLetDec l1) INSERT
  seq (tok ($= OpenT) mktokLf) (seq (pnt nModPath) (empty []) $++) $++ INSERT tok ($= OpenT) mktokLf INSERT
  seq (pnt nModPath) (empty []) $++ INSERT pnt nModPath INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= LparT) mktokLf) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) (empty [])
       (λl1 l2. bindNT nPtuple l1))
    (choice
       (seq
          (seq (tok ($= LparT) mktokLf) (seq (pnt nPatternList) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++)
          (empty []) (λl1 l2. bindNT nPtuple l1)) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= LparT) mktokLf) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nPtuple l1) INSERT
  seq (tok ($= LparT) mktokLf) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++ INSERT tok ($= LparT) mktokLf INSERT
  seq (tok ($= RparT) mktokLf) (empty []) $++ INSERT tok ($= RparT) mktokLf INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= LparT) mktokLf) (seq (pnt nPatternList) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++)
       (empty []) (λl1 l2. bindNT nPtuple l1)) (not (empty []) []) sumID INSERT
  seq (seq (tok ($= LparT) mktokLf) (seq (pnt nPatternList) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++)
    (empty []) (λl1 l2. bindNT nPtuple l1) INSERT
  seq (tok ($= LparT) mktokLf) (seq (pnt nPatternList) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++ INSERT
  tok ($= LparT) mktokLf INSERT seq (pnt nPatternList) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++ INSERT
  pnt nPatternList INSERT seq (tok ($= RparT) mktokLf) (empty []) $++ INSERT tok ($= RparT) mktokLf INSERT
  empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq
    (seq (pnt nPattern)
       (seq
          (choice
             (seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nPatternList) (empty []) $++) $++) (empty []) (λl1 l2. l1))
             (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nPatternList l1) INSERT
  seq (pnt nPattern)
    (seq
       (choice (seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nPatternList) (empty []) $++) $++) (empty []) (λl1 l2. l1))
          (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++ INSERT pnt nPattern INSERT
  seq
    (choice (seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nPatternList) (empty []) $++) $++) (empty []) (λl1 l2. l1))
       (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++ INSERT
  choice (seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nPatternList) (empty []) $++) $++) (empty []) (λl1 l2. l1))
    (choice (empty []) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nPatternList) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (tok ($= CommaT) mktokLf) (seq (pnt nPatternList) (empty []) $++) $++ INSERT tok ($= CommaT) mktokLf INSERT
  seq (pnt nPatternList) (empty []) $++ INSERT pnt nPatternList INSERT empty [] INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq
    (seq (pnt nPas)
       (seq
          (choice (seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
             (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nPattern l1) INSERT
  seq (pnt nPas)
    (seq
       (choice (seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
          (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++ INSERT pnt nPas INSERT
  seq
    (choice (seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
       (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++ INSERT
  choice (seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
    (choice (empty []) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++ INSERT tok ($= ColonT) mktokLf INSERT
  seq (pnt nType) (empty []) $++ INSERT pnt nType INSERT empty [] INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq
    (seq
       (choice (seq (seq (pnt nV) (seq (tok ($= AsT) mktokLf) (empty []) $++) $++) (empty []) (λl1 l2. l1))
          (choice (empty []) (not (empty []) []) sumID) sumID) (seq (pnt nPcons) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nPas l1) INSERT
  seq
    (choice (seq (seq (pnt nV) (seq (tok ($= AsT) mktokLf) (empty []) $++) $++) (empty []) (λl1 l2. l1))
       (choice (empty []) (not (empty []) []) sumID) sumID) (seq (pnt nPcons) (empty []) $++) $++ INSERT
  choice (seq (seq (pnt nV) (seq (tok ($= AsT) mktokLf) (empty []) $++) $++) (empty []) (λl1 l2. l1))
    (choice (empty []) (not (empty []) []) sumID) sumID INSERT
  seq (seq (pnt nV) (seq (tok ($= AsT) mktokLf) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (pnt nV) (seq (tok ($= AsT) mktokLf) (empty []) $++) $++ INSERT pnt nV INSERT
  seq (tok ($= AsT) mktokLf) (empty []) $++ INSERT tok ($= AsT) mktokLf INSERT empty [] INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq (pnt nPcons) (empty []) $++ INSERT pnt nPcons INSERT empty [] INSERT
  seq
    (seq (pnt nPapp)
       (seq
          (choice
             (seq (seq (tok ($= (SymbolT «::»)) mktokLf) (seq (pnt nPcons) (empty []) $++) $++) (empty []) (λl1 l2. l1))
             (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nPcons l1) INSERT
  seq (pnt nPapp)
    (seq
       (choice
          (seq (seq (tok ($= (SymbolT «::»)) mktokLf) (seq (pnt nPcons) (empty []) $++) $++) (empty []) (λl1 l2. l1))
          (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++ INSERT pnt nPapp INSERT
  seq
    (choice (seq (seq (tok ($= (SymbolT «::»)) mktokLf) (seq (pnt nPcons) (empty []) $++) $++) (empty []) (λl1 l2. l1))
       (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++ INSERT
  choice (seq (seq (tok ($= (SymbolT «::»)) mktokLf) (seq (pnt nPcons) (empty []) $++) $++) (empty []) (λl1 l2. l1))
    (choice (empty []) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= (SymbolT «::»)) mktokLf) (seq (pnt nPcons) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (tok ($= (SymbolT «::»)) mktokLf) (seq (pnt nPcons) (empty []) $++) $++ INSERT
  tok ($= (SymbolT «::»)) mktokLf INSERT seq (pnt nPcons) (empty []) $++ INSERT pnt nPcons INSERT empty [] INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  choice
    (seq (seq (pnt nConstructorName) (seq (rpt (pnt nPbase) FLAT) (empty []) $++) $++) (empty [])
       (λpts l2.
          if LENGTH pts = 1 then bindNT nPapp (bindNT nPbase pts)
          else case pts of [] => [] | [c] => [] | c::v6::v7 => ptPapply pts))
    (choice (seq (pnt nPbase) (empty []) (λl1 l2. bindNT nPapp l1)) (not (empty []) []) sumID) sumID INSERT
  seq (seq (pnt nConstructorName) (seq (rpt (pnt nPbase) FLAT) (empty []) $++) $++) (empty [])
    (λpts l2.
       if LENGTH pts = 1 then bindNT nPapp (bindNT nPbase pts)
       else case pts of [] => [] | [c] => [] | c::v6::v7 => ptPapply pts) INSERT
  seq (pnt nConstructorName) (seq (rpt (pnt nPbase) FLAT) (empty []) $++) $++ INSERT pnt nConstructorName INSERT
  seq (rpt (pnt nPbase) FLAT) (empty []) $++ INSERT rpt (pnt nPbase) FLAT INSERT pnt nPbase INSERT empty [] INSERT
  choice (seq (pnt nPbase) (empty []) (λl1 l2. bindNT nPapp l1)) (not (empty []) []) sumID INSERT
  seq (pnt nPbase) (empty []) (λl1 l2. bindNT nPapp l1) INSERT pnt nPbase INSERT empty [] INSERT
  not (empty []) [] INSERT empty [] INSERT
  seq
    (choice (pnt nV)
       (choice (pnt nConstructorName)
          (choice (tok isInt mktokLf)
             (choice (tok isString mktokLf)
                (choice (tok isCharT mktokLf)
                   (choice (pnt nPtuple)
                      (choice (tok ($= UnderbarT) mktokLf)
                         (choice
                            (seq
                               (seq (tok ($= LbrackT) mktokLf)
                                  (seq (choice (pnt nPatternList) (choice (empty []) (not (empty []) []) sumID) sumID)
                                     (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. l1))
                            (choice
                               (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty [])
                                  (λl1 l2. l1)) (not (empty []) []) sumID) sumID) sumID) sumID) sumID) sumID) sumID)
          sumID) sumID) (empty []) (λl1 l2. bindNT nPbase l1) INSERT
  choice (pnt nV)
    (choice (pnt nConstructorName)
       (choice (tok isInt mktokLf)
          (choice (tok isString mktokLf)
             (choice (tok isCharT mktokLf)
                (choice (pnt nPtuple)
                   (choice (tok ($= UnderbarT) mktokLf)
                      (choice
                         (seq
                            (seq (tok ($= LbrackT) mktokLf)
                               (seq (choice (pnt nPatternList) (choice (empty []) (not (empty []) []) sumID) sumID)
                                  (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. l1))
                         (choice
                            (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty [])
                               (λl1 l2. l1)) (not (empty []) []) sumID) sumID) sumID) sumID) sumID) sumID) sumID) sumID)
    sumID INSERT pnt nV INSERT
  choice (pnt nConstructorName)
    (choice (tok isInt mktokLf)
       (choice (tok isString mktokLf)
          (choice (tok isCharT mktokLf)
             (choice (pnt nPtuple)
                (choice (tok ($= UnderbarT) mktokLf)
                   (choice
                      (seq
                         (seq (tok ($= LbrackT) mktokLf)
                            (seq (choice (pnt nPatternList) (choice (empty []) (not (empty []) []) sumID) sumID)
                               (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. l1))
                      (choice
                         (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty []) (λl1 l2. l1))
                         (not (empty []) []) sumID) sumID) sumID) sumID) sumID) sumID) sumID) sumID INSERT
  pnt nConstructorName INSERT
  choice (tok isInt mktokLf)
    (choice (tok isString mktokLf)
       (choice (tok isCharT mktokLf)
          (choice (pnt nPtuple)
             (choice (tok ($= UnderbarT) mktokLf)
                (choice
                   (seq
                      (seq (tok ($= LbrackT) mktokLf)
                         (seq (choice (pnt nPatternList) (choice (empty []) (not (empty []) []) sumID) sumID)
                            (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. l1))
                   (choice
                      (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty []) (λl1 l2. l1))
                      (not (empty []) []) sumID) sumID) sumID) sumID) sumID) sumID) sumID INSERT
  tok isInt mktokLf INSERT
  choice (tok isString mktokLf)
    (choice (tok isCharT mktokLf)
       (choice (pnt nPtuple)
          (choice (tok ($= UnderbarT) mktokLf)
             (choice
                (seq
                   (seq (tok ($= LbrackT) mktokLf)
                      (seq (choice (pnt nPatternList) (choice (empty []) (not (empty []) []) sumID) sumID)
                         (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. l1))
                (choice (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty []) (λl1 l2. l1))
                   (not (empty []) []) sumID) sumID) sumID) sumID) sumID) sumID INSERT tok isString mktokLf INSERT
  choice (tok isCharT mktokLf)
    (choice (pnt nPtuple)
       (choice (tok ($= UnderbarT) mktokLf)
          (choice
             (seq
                (seq (tok ($= LbrackT) mktokLf)
                   (seq (choice (pnt nPatternList) (choice (empty []) (not (empty []) []) sumID) sumID)
                      (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. l1))
             (choice (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty []) (λl1 l2. l1))
                (not (empty []) []) sumID) sumID) sumID) sumID) sumID INSERT tok isCharT mktokLf INSERT
  choice (pnt nPtuple)
    (choice (tok ($= UnderbarT) mktokLf)
       (choice
          (seq
             (seq (tok ($= LbrackT) mktokLf)
                (seq (choice (pnt nPatternList) (choice (empty []) (not (empty []) []) sumID) sumID)
                   (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. l1))
          (choice (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty []) (λl1 l2. l1))
             (not (empty []) []) sumID) sumID) sumID) sumID INSERT pnt nPtuple INSERT
  choice (tok ($= UnderbarT) mktokLf)
    (choice
       (seq
          (seq (tok ($= LbrackT) mktokLf)
             (seq (choice (pnt nPatternList) (choice (empty []) (not (empty []) []) sumID) sumID)
                (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. l1))
       (choice (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty []) (λl1 l2. l1))
          (not (empty []) []) sumID) sumID) sumID INSERT tok ($= UnderbarT) mktokLf INSERT
  choice
    (seq
       (seq (tok ($= LbrackT) mktokLf)
          (seq (choice (pnt nPatternList) (choice (empty []) (not (empty []) []) sumID) sumID)
             (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. l1))
    (choice (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty []) (λl1 l2. l1))
       (not (empty []) []) sumID) sumID INSERT
  seq
    (seq (tok ($= LbrackT) mktokLf)
       (seq (choice (pnt nPatternList) (choice (empty []) (not (empty []) []) sumID) sumID)
          (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (tok ($= LbrackT) mktokLf)
    (seq (choice (pnt nPatternList) (choice (empty []) (not (empty []) []) sumID) sumID)
       (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++ INSERT tok ($= LbrackT) mktokLf INSERT
  seq (choice (pnt nPatternList) (choice (empty []) (not (empty []) []) sumID) sumID)
    (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++ INSERT
  choice (pnt nPatternList) (choice (empty []) (not (empty []) []) sumID) sumID INSERT pnt nPatternList INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq (tok ($= RbrackT) mktokLf) (empty []) $++ INSERT tok ($= RbrackT) mktokLf INSERT empty [] INSERT
  choice (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty []) (λl1 l2. l1))
    (not (empty []) []) sumID INSERT
  seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++ INSERT tok ($= OpT) mktokLf INSERT
  seq (pnt nOpID) (empty []) $++ INSERT pnt nOpID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  choice (seq (pnt nUQConstructorName) (empty []) (λl1 l2. bindNT nConstructorName l1))
    (choice
       (tok
          (λt.
             ∃x. (∃str s. t = LongidT str s ∧ x = (str,s)) ∧
                 (λ(str,s). assert (s ≠ «» ∧ isAlpha (strsub s 0) ∧ isUpper (strsub s 0))) x = SOME ())
          (bindNT nConstructorName ∘ mktokLf)) (not (empty []) []) sumID) sumID INSERT
  seq (pnt nUQConstructorName) (empty []) (λl1 l2. bindNT nConstructorName l1) INSERT pnt nUQConstructorName INSERT
  empty [] INSERT
  choice
    (tok
       (λt.
          ∃x. (∃str s. t = LongidT str s ∧ x = (str,s)) ∧
              (λ(str,s). assert (s ≠ «» ∧ isAlpha (strsub s 0) ∧ isUpper (strsub s 0))) x = SOME ())
       (bindNT nConstructorName ∘ mktokLf)) (not (empty []) []) sumID INSERT
  tok
    (λt.
       ∃x. (∃str s. t = LongidT str s ∧ x = (str,s)) ∧
           (λ(str,s). assert (s ≠ «» ∧ isAlpha (strsub s 0) ∧ isUpper (strsub s 0))) x = SOME ())
    (bindNT nConstructorName ∘ mktokLf) INSERT not (empty []) [] INSERT empty [] INSERT
  tok (λt. ∃s. t = AlphaT s ∧ s ≠ «» ∧ isUpper (strsub s 0)) (bindNT nUQConstructorName ∘ mktokLf) INSERT
  seq (seq (pnt nUQConstructorName) (seq (pnt nTbaseList) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nDconstructor l1) INSERT
  seq (pnt nUQConstructorName) (seq (pnt nTbaseList) (empty []) $++) $++ INSERT pnt nUQConstructorName INSERT
  seq (pnt nTbaseList) (empty []) $++ INSERT pnt nTbaseList INSERT empty [] INSERT
  seq
    (seq (pnt nTypeName)
       (seq (tok ($= EqualsT) mktokLf)
          (seq
             (seq (pnt nDconstructor) (rpt (seq (tok ($= BarT) mktokLf) (pnt nDconstructor) $++) FLAT)
                (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nDtypeCons) (mkNd (mkNT nDtypeCons) [h]) b]))
             (empty []) $++) $++) $++) (empty []) (λl1 l2. bindNT nDtypeDecl l1) INSERT
  seq (pnt nTypeName)
    (seq (tok ($= EqualsT) mktokLf)
       (seq
          (seq (pnt nDconstructor) (rpt (seq (tok ($= BarT) mktokLf) (pnt nDconstructor) $++) FLAT)
             (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nDtypeCons) (mkNd (mkNT nDtypeCons) [h]) b]))
          (empty []) $++) $++) $++ INSERT pnt nTypeName INSERT
  seq (tok ($= EqualsT) mktokLf)
    (seq
       (seq (pnt nDconstructor) (rpt (seq (tok ($= BarT) mktokLf) (pnt nDconstructor) $++) FLAT)
          (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nDtypeCons) (mkNd (mkNT nDtypeCons) [h]) b])) (empty [])
       $++) $++ INSERT tok ($= EqualsT) mktokLf INSERT
  seq
    (seq (pnt nDconstructor) (rpt (seq (tok ($= BarT) mktokLf) (pnt nDconstructor) $++) FLAT)
       (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nDtypeCons) (mkNd (mkNT nDtypeCons) [h]) b])) (empty [])
    $++ INSERT
  seq (pnt nDconstructor) (rpt (seq (tok ($= BarT) mktokLf) (pnt nDconstructor) $++) FLAT)
    (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nDtypeCons) (mkNd (mkNT nDtypeCons) [h]) b]) INSERT
  pnt nDconstructor INSERT rpt (seq (tok ($= BarT) mktokLf) (pnt nDconstructor) $++) FLAT INSERT
  seq (tok ($= BarT) mktokLf) (pnt nDconstructor) $++ INSERT tok ($= BarT) mktokLf INSERT pnt nDconstructor INSERT
  empty [] INSERT
  seq (tok ($= DatatypeT) mktokLf)
    (seq (pnt nDtypeDecl) (rpt (seq (tok ($= AndT) mktokLf) (pnt nDtypeDecl) $++) FLAT)
       (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nDtypeDecls) (mkNd (mkNT nDtypeDecls) [h]) b]))
    (λl1 l2. bindNT nTypeDec (l1 ++ l2)) INSERT tok ($= DatatypeT) mktokLf INSERT
  seq (pnt nDtypeDecl) (rpt (seq (tok ($= AndT) mktokLf) (pnt nDtypeDecl) $++) FLAT)
    (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nDtypeDecls) (mkNd (mkNT nDtypeDecls) [h]) b]) INSERT
  pnt nDtypeDecl INSERT rpt (seq (tok ($= AndT) mktokLf) (pnt nDtypeDecl) $++) FLAT INSERT
  seq (tok ($= AndT) mktokLf) (pnt nDtypeDecl) $++ INSERT tok ($= AndT) mktokLf INSERT pnt nDtypeDecl INSERT
  seq (pnt nTyvarN) (rpt (seq (tok ($= CommaT) mktokLf) (pnt nTyvarN) $++) FLAT)
    (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nTyVarList) (mkNd (mkNT nTyVarList) [h]) b]) INSERT
  pnt nTyvarN INSERT rpt (seq (tok ($= CommaT) mktokLf) (pnt nTyvarN) $++) FLAT INSERT
  seq (tok ($= CommaT) mktokLf) (pnt nTyvarN) $++ INSERT tok ($= CommaT) mktokLf INSERT pnt nTyvarN INSERT
  choice (seq (pnt nUQTyOp) (empty []) (λl1 l2. bindNT nTypeName l1))
    (choice
       (seq
          (seq (tok ($= LparT) mktokLf)
             (seq (pnt nTyVarList) (seq (tok ($= RparT) mktokLf) (seq (pnt nUQTyOp) (empty []) $++) $++) $++) $++)
          (empty []) (λl1 l2. bindNT nTypeName l1))
       (choice
          (seq (seq (tok isTyvarT mktokLf) (seq (pnt nUQTyOp) (empty []) $++) $++) (empty [])
             (λl1 l2. bindNT nTypeName l1)) (not (empty []) []) sumID) sumID) sumID INSERT
  seq (pnt nUQTyOp) (empty []) (λl1 l2. bindNT nTypeName l1) INSERT pnt nUQTyOp INSERT empty [] INSERT
  choice
    (seq
       (seq (tok ($= LparT) mktokLf)
          (seq (pnt nTyVarList) (seq (tok ($= RparT) mktokLf) (seq (pnt nUQTyOp) (empty []) $++) $++) $++) $++)
       (empty []) (λl1 l2. bindNT nTypeName l1))
    (choice
       (seq (seq (tok isTyvarT mktokLf) (seq (pnt nUQTyOp) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nTypeName l1))
       (not (empty []) []) sumID) sumID INSERT
  seq
    (seq (tok ($= LparT) mktokLf)
       (seq (pnt nTyVarList) (seq (tok ($= RparT) mktokLf) (seq (pnt nUQTyOp) (empty []) $++) $++) $++) $++) (empty [])
    (λl1 l2. bindNT nTypeName l1) INSERT
  seq (tok ($= LparT) mktokLf)
    (seq (pnt nTyVarList) (seq (tok ($= RparT) mktokLf) (seq (pnt nUQTyOp) (empty []) $++) $++) $++) $++ INSERT
  tok ($= LparT) mktokLf INSERT
  seq (pnt nTyVarList) (seq (tok ($= RparT) mktokLf) (seq (pnt nUQTyOp) (empty []) $++) $++) $++ INSERT
  pnt nTyVarList INSERT seq (tok ($= RparT) mktokLf) (seq (pnt nUQTyOp) (empty []) $++) $++ INSERT
  tok ($= RparT) mktokLf INSERT seq (pnt nUQTyOp) (empty []) $++ INSERT pnt nUQTyOp INSERT empty [] INSERT
  choice
    (seq (seq (tok isTyvarT mktokLf) (seq (pnt nUQTyOp) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nTypeName l1))
    (not (empty []) []) sumID INSERT
  seq (seq (tok isTyvarT mktokLf) (seq (pnt nUQTyOp) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nTypeName l1) INSERT
  seq (tok isTyvarT mktokLf) (seq (pnt nUQTyOp) (empty []) $++) $++ INSERT tok isTyvarT mktokLf INSERT
  seq (pnt nUQTyOp) (empty []) $++ INSERT pnt nUQTyOp INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq
    (seq (pnt nDType)
       (seq
          (choice (seq (seq (tok ($= StarT) mktokLf) (seq (pnt nPType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
             (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nPType l1) INSERT
  seq (pnt nDType)
    (seq
       (choice (seq (seq (tok ($= StarT) mktokLf) (seq (pnt nPType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
          (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++ INSERT pnt nDType INSERT
  seq
    (choice (seq (seq (tok ($= StarT) mktokLf) (seq (pnt nPType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
       (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++ INSERT
  choice (seq (seq (tok ($= StarT) mktokLf) (seq (pnt nPType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
    (choice (empty []) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= StarT) mktokLf) (seq (pnt nPType) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (tok ($= StarT) mktokLf) (seq (pnt nPType) (empty []) $++) $++ INSERT tok ($= StarT) mktokLf INSERT
  seq (pnt nPType) (empty []) $++ INSERT pnt nPType INSERT empty [] INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq (tok isAlphaSym mktokLf) (empty []) (λl1 l2. bindNT nUQTyOp l1) INSERT tok isAlphaSym mktokLf INSERT
  empty [] INSERT
  seq (choice (pnt nUQTyOp) (choice (tok isLongidT mktokLf) (not (empty []) []) sumID) sumID) (empty [])
    (λl1 l2. bindNT nTyOp l1) INSERT
  choice (pnt nUQTyOp) (choice (tok isLongidT mktokLf) (not (empty []) []) sumID) sumID INSERT pnt nUQTyOp INSERT
  choice (tok isLongidT mktokLf) (not (empty []) []) sumID INSERT tok isLongidT mktokLf INSERT not (empty []) [] INSERT
  empty [] INSERT
  seq
    (choice (seq (seq (pnt nPTbase) (seq (pnt nTbaseList) (empty []) $++) $++) (empty []) (λl1 l2. l1))
       (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) (λl1 l2. bindNT nTbaseList l1) INSERT
  choice (seq (seq (pnt nPTbase) (seq (pnt nTbaseList) (empty []) $++) $++) (empty []) (λl1 l2. l1))
    (choice (empty []) (not (empty []) []) sumID) sumID INSERT
  seq (seq (pnt nPTbase) (seq (pnt nTbaseList) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (pnt nPTbase) (seq (pnt nTbaseList) (empty []) $++) $++ INSERT pnt nPTbase INSERT
  seq (pnt nTbaseList) (empty []) $++ INSERT pnt nTbaseList INSERT empty [] INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq
    (seq (pnt nType)
       (seq
          (choice
             (seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nTypeList1) (empty []) $++) $++) (empty []) (λl1 l2. l1))
             (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nTypeList1 l1) INSERT
  seq (pnt nType)
    (seq
       (choice (seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nTypeList1) (empty []) $++) $++) (empty []) (λl1 l2. l1))
          (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++ INSERT pnt nType INSERT
  seq
    (choice (seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nTypeList1) (empty []) $++) $++) (empty []) (λl1 l2. l1))
       (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++ INSERT
  choice (seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nTypeList1) (empty []) $++) $++) (empty []) (λl1 l2. l1))
    (choice (empty []) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nTypeList1) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (tok ($= CommaT) mktokLf) (seq (pnt nTypeList1) (empty []) $++) $++ INSERT tok ($= CommaT) mktokLf INSERT
  seq (pnt nTypeList1) (empty []) $++ INSERT pnt nTypeList1 INSERT empty [] INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq (seq (pnt nType) (seq (tok ($= CommaT) mktokLf) (seq (pnt nTypeList1) (empty []) $++) $++) $++) (empty [])
    (λl1 l2. bindNT nTypeList2 l1) INSERT
  seq (pnt nType) (seq (tok ($= CommaT) mktokLf) (seq (pnt nTypeList1) (empty []) $++) $++) $++ INSERT pnt nType INSERT
  seq (tok ($= CommaT) mktokLf) (seq (pnt nTypeList1) (empty []) $++) $++ INSERT tok ($= CommaT) mktokLf INSERT
  seq (pnt nTypeList1) (empty []) $++ INSERT pnt nTypeList1 INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= LparT) mktokLf) (seq (pnt nType) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++)
       (empty []) (λl1 l2. bindNT nPTbase l1))
    (choice (tok isTyvarT (bindNT nPTbase ∘ mktokLf))
       (choice (seq (pnt nTyOp) (empty []) (λl1 l2. bindNT nPTbase l1)) (not (empty []) []) sumID) sumID) sumID INSERT
  seq (seq (tok ($= LparT) mktokLf) (seq (pnt nType) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++) (empty [])
    (λl1 l2. bindNT nPTbase l1) INSERT
  seq (tok ($= LparT) mktokLf) (seq (pnt nType) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++ INSERT
  tok ($= LparT) mktokLf INSERT seq (pnt nType) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++ INSERT
  pnt nType INSERT seq (tok ($= RparT) mktokLf) (empty []) $++ INSERT tok ($= RparT) mktokLf INSERT empty [] INSERT
  choice (tok isTyvarT (bindNT nPTbase ∘ mktokLf))
    (choice (seq (pnt nTyOp) (empty []) (λl1 l2. bindNT nPTbase l1)) (not (empty []) []) sumID) sumID INSERT
  tok isTyvarT (bindNT nPTbase ∘ mktokLf) INSERT
  choice (seq (pnt nTyOp) (empty []) (λl1 l2. bindNT nPTbase l1)) (not (empty []) []) sumID INSERT
  seq (pnt nTyOp) (empty []) (λl1 l2. bindNT nPTbase l1) INSERT pnt nTyOp INSERT empty [] INSERT
  not (empty []) [] INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= LparT) mktokLf) (seq (pnt nType) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++)
       (empty []) (λl1 l2. bindNT nTbase l1))
    (choice
       (seq
          (seq (tok ($= LparT) mktokLf)
             (seq (pnt nTypeList2) (seq (tok ($= RparT) mktokLf) (seq (pnt nTyOp) (empty []) $++) $++) $++) $++)
          (empty []) (λl1 l2. bindNT nTbase l1))
       (choice (tok isTyvarT (bindNT nTbase ∘ mktokLf))
          (choice (seq (pnt nTyOp) (empty []) (λl1 l2. bindNT nTbase l1)) (not (empty []) []) sumID) sumID) sumID) sumID INSERT
  seq (seq (tok ($= LparT) mktokLf) (seq (pnt nType) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++) (empty [])
    (λl1 l2. bindNT nTbase l1) INSERT
  seq (tok ($= LparT) mktokLf) (seq (pnt nType) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++ INSERT
  tok ($= LparT) mktokLf INSERT seq (pnt nType) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++ INSERT
  pnt nType INSERT seq (tok ($= RparT) mktokLf) (empty []) $++ INSERT tok ($= RparT) mktokLf INSERT empty [] INSERT
  choice
    (seq
       (seq (tok ($= LparT) mktokLf)
          (seq (pnt nTypeList2) (seq (tok ($= RparT) mktokLf) (seq (pnt nTyOp) (empty []) $++) $++) $++) $++) (empty [])
       (λl1 l2. bindNT nTbase l1))
    (choice (tok isTyvarT (bindNT nTbase ∘ mktokLf))
       (choice (seq (pnt nTyOp) (empty []) (λl1 l2. bindNT nTbase l1)) (not (empty []) []) sumID) sumID) sumID INSERT
  seq
    (seq (tok ($= LparT) mktokLf)
       (seq (pnt nTypeList2) (seq (tok ($= RparT) mktokLf) (seq (pnt nTyOp) (empty []) $++) $++) $++) $++) (empty [])
    (λl1 l2. bindNT nTbase l1) INSERT
  seq (tok ($= LparT) mktokLf)
    (seq (pnt nTypeList2) (seq (tok ($= RparT) mktokLf) (seq (pnt nTyOp) (empty []) $++) $++) $++) $++ INSERT
  tok ($= LparT) mktokLf INSERT
  seq (pnt nTypeList2) (seq (tok ($= RparT) mktokLf) (seq (pnt nTyOp) (empty []) $++) $++) $++ INSERT
  pnt nTypeList2 INSERT seq (tok ($= RparT) mktokLf) (seq (pnt nTyOp) (empty []) $++) $++ INSERT
  tok ($= RparT) mktokLf INSERT seq (pnt nTyOp) (empty []) $++ INSERT pnt nTyOp INSERT empty [] INSERT
  choice (tok isTyvarT (bindNT nTbase ∘ mktokLf))
    (choice (seq (pnt nTyOp) (empty []) (λl1 l2. bindNT nTbase l1)) (not (empty []) []) sumID) sumID INSERT
  tok isTyvarT (bindNT nTbase ∘ mktokLf) INSERT
  choice (seq (pnt nTyOp) (empty []) (λl1 l2. bindNT nTbase l1)) (not (empty []) []) sumID INSERT
  seq (pnt nTyOp) (empty []) (λl1 l2. bindNT nTbase l1) INSERT pnt nTyOp INSERT empty [] INSERT not (empty []) [] INSERT
  empty [] INSERT
  seq (seq (pnt nTbase) (seq (rpt (pnt nTyOp) FLAT) (empty []) $++) $++) (empty [])
    (λsubs l2. case subs of [] => [] | h::t => [FOLDL (λa b. mkNd (mkNT nDType) [a; b]) (mkNd (mkNT nDType) [h]) t]) INSERT
  seq (pnt nTbase) (seq (rpt (pnt nTyOp) FLAT) (empty []) $++) $++ INSERT pnt nTbase INSERT
  seq (rpt (pnt nTyOp) FLAT) (empty []) $++ INSERT rpt (pnt nTyOp) FLAT INSERT pnt nTyOp INSERT empty [] INSERT
  seq
    (seq (pnt nPType)
       (seq
          (choice (seq (seq (tok ($= ArrowT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
             (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nType l1) INSERT
  seq (pnt nPType)
    (seq
       (choice (seq (seq (tok ($= ArrowT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
          (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++ INSERT pnt nPType INSERT
  seq
    (choice (seq (seq (tok ($= ArrowT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
       (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++ INSERT
  choice (seq (seq (tok ($= ArrowT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
    (choice (empty []) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= ArrowT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (tok ($= ArrowT) mktokLf) (seq (pnt nType) (empty []) $++) $++ INSERT tok ($= ArrowT) mktokLf INSERT
  seq (pnt nType) (empty []) $++ INSERT pnt nType INSERT empty [] INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq
    (seq (pnt nPbase)
       (seq (choice (pnt nPbaseList1) (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++)
    (empty []) (λl1 l2. bindNT nPbaseList1 l1) INSERT
  seq (pnt nPbase) (seq (choice (pnt nPbaseList1) (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++)
    $++ INSERT pnt nPbase INSERT
  seq (choice (pnt nPbaseList1) (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++ INSERT
  choice (pnt nPbaseList1) (choice (empty []) (not (empty []) []) sumID) sumID INSERT pnt nPbaseList1 INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq
    (seq (pnt nV)
       (seq (pnt nPbaseList1)
          (seq
             (choice (seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
                (choice (empty []) (not (empty []) []) sumID) sumID)
             (seq (tok ($= EqualsT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) $++) (empty [])
    (λl1 l2. bindNT nFDecl l1) INSERT
  seq (pnt nV)
    (seq (pnt nPbaseList1)
       (seq
          (choice (seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
             (choice (empty []) (not (empty []) []) sumID) sumID)
          (seq (tok ($= EqualsT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) $++ INSERT pnt nV INSERT
  seq (pnt nPbaseList1)
    (seq
       (choice (seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
          (choice (empty []) (not (empty []) []) sumID) sumID)
       (seq (tok ($= EqualsT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++ INSERT pnt nPbaseList1 INSERT
  seq
    (choice (seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
       (choice (empty []) (not (empty []) []) sumID) sumID)
    (seq (tok ($= EqualsT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++ INSERT
  choice (seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
    (choice (empty []) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++ INSERT tok ($= ColonT) mktokLf INSERT
  seq (pnt nType) (empty []) $++ INSERT pnt nType INSERT empty [] INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq (tok ($= EqualsT) mktokLf) (seq (pnt nE) (empty []) $++) $++ INSERT tok ($= EqualsT) mktokLf INSERT
  seq (pnt nE) (empty []) $++ INSERT pnt nE INSERT empty [] INSERT
  seq (pnt nFDecl) (rpt (seq (tok ($= AndT) mktokLf) (pnt nFDecl) $++) FLAT)
    (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nAndFDecls) (mkNd (mkNT nAndFDecls) [h]) b]) INSERT
  pnt nFDecl INSERT rpt (seq (tok ($= AndT) mktokLf) (pnt nFDecl) $++) FLAT INSERT
  seq (tok ($= AndT) mktokLf) (pnt nFDecl) $++ INSERT tok ($= AndT) mktokLf INSERT pnt nFDecl INSERT
  choice
    (seq (seq (tok ($= HandleT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPEsfx l1))
    (choice
       (seq (seq (tok ($= BarT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPEsfx l1))
       (choice (seq (empty []) (empty []) (λl1 l2. bindNT nPEsfx l1)) (not (empty []) []) sumID) sumID) sumID INSERT
  seq (seq (tok ($= HandleT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPEsfx l1) INSERT
  seq (tok ($= HandleT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++ INSERT tok ($= HandleT) mktokLf INSERT
  seq (pnt nPEs) (empty []) $++ INSERT pnt nPEs INSERT empty [] INSERT
  choice (seq (seq (tok ($= BarT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPEsfx l1))
    (choice (seq (empty []) (empty []) (λl1 l2. bindNT nPEsfx l1)) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= BarT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPEsfx l1) INSERT
  seq (tok ($= BarT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++ INSERT tok ($= BarT) mktokLf INSERT
  seq (pnt nPEs) (empty []) $++ INSERT pnt nPEs INSERT empty [] INSERT
  choice (seq (empty []) (empty []) (λl1 l2. bindNT nPEsfx l1)) (not (empty []) []) sumID INSERT
  seq (empty []) (empty []) (λl1 l2. bindNT nPEsfx l1) INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  choice
    (seq
       (seq (tok ($= IfT) mktokLf)
          (seq (pnt nE)
             (seq (tok ($= ThenT) mktokLf)
                (seq (pnt nE) (seq (tok ($= ElseT) mktokLf) (seq (pnt nPE) (empty []) $++) $++) $++) $++) $++) $++)
       (empty []) (λl1 l2. bindNT nPE l1))
    (choice
       (seq
          (seq (tok ($= CaseT) mktokLf)
             (seq (pnt nE) (seq (tok ($= OfT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) $++) $++) (empty [])
          (λl1 l2. bindNT nPE l1))
       (choice
          (seq
             (seq (tok ($= FnT) mktokLf)
                (seq (pnt nPattern) (seq (tok ($= DarrowT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++)
             (empty []) (λl1 l2. bindNT nPE l1))
          (choice
             (seq (seq (tok ($= RaiseT) mktokLf) (seq (pnt nPE) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPE l1))
             (choice
                (seq (seq (pnt nElogicOR) (seq (pnt nPEsfx) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPE l1))
                (not (empty []) []) sumID) sumID) sumID) sumID) sumID INSERT
  seq
    (seq (tok ($= IfT) mktokLf)
       (seq (pnt nE)
          (seq (tok ($= ThenT) mktokLf)
             (seq (pnt nE) (seq (tok ($= ElseT) mktokLf) (seq (pnt nPE) (empty []) $++) $++) $++) $++) $++) $++)
    (empty []) (λl1 l2. bindNT nPE l1) INSERT
  seq (tok ($= IfT) mktokLf)
    (seq (pnt nE)
       (seq (tok ($= ThenT) mktokLf)
          (seq (pnt nE) (seq (tok ($= ElseT) mktokLf) (seq (pnt nPE) (empty []) $++) $++) $++) $++) $++) $++ INSERT
  tok ($= IfT) mktokLf INSERT
  seq (pnt nE)
    (seq (tok ($= ThenT) mktokLf) (seq (pnt nE) (seq (tok ($= ElseT) mktokLf) (seq (pnt nPE) (empty []) $++) $++) $++)
       $++) $++ INSERT pnt nE INSERT
  seq (tok ($= ThenT) mktokLf) (seq (pnt nE) (seq (tok ($= ElseT) mktokLf) (seq (pnt nPE) (empty []) $++) $++) $++) $++ INSERT
  tok ($= ThenT) mktokLf INSERT
  seq (pnt nE) (seq (tok ($= ElseT) mktokLf) (seq (pnt nPE) (empty []) $++) $++) $++ INSERT pnt nE INSERT
  seq (tok ($= ElseT) mktokLf) (seq (pnt nPE) (empty []) $++) $++ INSERT tok ($= ElseT) mktokLf INSERT
  seq (pnt nPE) (empty []) $++ INSERT pnt nPE INSERT empty [] INSERT
  choice
    (seq
       (seq (tok ($= CaseT) mktokLf) (seq (pnt nE) (seq (tok ($= OfT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) $++)
          $++) (empty []) (λl1 l2. bindNT nPE l1))
    (choice
       (seq
          (seq (tok ($= FnT) mktokLf)
             (seq (pnt nPattern) (seq (tok ($= DarrowT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) (empty [])
          (λl1 l2. bindNT nPE l1))
       (choice
          (seq (seq (tok ($= RaiseT) mktokLf) (seq (pnt nPE) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPE l1))
          (choice (seq (seq (pnt nElogicOR) (seq (pnt nPEsfx) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPE l1))
             (not (empty []) []) sumID) sumID) sumID) sumID INSERT
  seq
    (seq (tok ($= CaseT) mktokLf) (seq (pnt nE) (seq (tok ($= OfT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) $++)
       $++) (empty []) (λl1 l2. bindNT nPE l1) INSERT
  seq (tok ($= CaseT) mktokLf) (seq (pnt nE) (seq (tok ($= OfT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) $++) $++ INSERT
  tok ($= CaseT) mktokLf INSERT seq (pnt nE) (seq (tok ($= OfT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) $++ INSERT
  pnt nE INSERT seq (tok ($= OfT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++ INSERT tok ($= OfT) mktokLf INSERT
  seq (pnt nPEs) (empty []) $++ INSERT pnt nPEs INSERT empty [] INSERT
  choice
    (seq
       (seq (tok ($= FnT) mktokLf)
          (seq (pnt nPattern) (seq (tok ($= DarrowT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) (empty [])
       (λl1 l2. bindNT nPE l1))
    (choice (seq (seq (tok ($= RaiseT) mktokLf) (seq (pnt nPE) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPE l1))
       (choice (seq (seq (pnt nElogicOR) (seq (pnt nPEsfx) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPE l1))
          (not (empty []) []) sumID) sumID) sumID INSERT
  seq
    (seq (tok ($= FnT) mktokLf)
       (seq (pnt nPattern) (seq (tok ($= DarrowT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) (empty [])
    (λl1 l2. bindNT nPE l1) INSERT
  seq (tok ($= FnT) mktokLf) (seq (pnt nPattern) (seq (tok ($= DarrowT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++)
    $++ INSERT tok ($= FnT) mktokLf INSERT
  seq (pnt nPattern) (seq (tok ($= DarrowT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++ INSERT pnt nPattern INSERT
  seq (tok ($= DarrowT) mktokLf) (seq (pnt nE) (empty []) $++) $++ INSERT tok ($= DarrowT) mktokLf INSERT
  seq (pnt nE) (empty []) $++ INSERT pnt nE INSERT empty [] INSERT
  choice (seq (seq (tok ($= RaiseT) mktokLf) (seq (pnt nPE) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPE l1))
    (choice (seq (seq (pnt nElogicOR) (seq (pnt nPEsfx) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPE l1))
       (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= RaiseT) mktokLf) (seq (pnt nPE) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPE l1) INSERT
  seq (tok ($= RaiseT) mktokLf) (seq (pnt nPE) (empty []) $++) $++ INSERT tok ($= RaiseT) mktokLf INSERT
  seq (pnt nPE) (empty []) $++ INSERT pnt nPE INSERT empty [] INSERT
  choice (seq (seq (pnt nElogicOR) (seq (pnt nPEsfx) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPE l1))
    (not (empty []) []) sumID INSERT
  seq (seq (pnt nElogicOR) (seq (pnt nPEsfx) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nPE l1) INSERT
  seq (pnt nElogicOR) (seq (pnt nPEsfx) (empty []) $++) $++ INSERT pnt nElogicOR INSERT
  seq (pnt nPEsfx) (empty []) $++ INSERT pnt nPEsfx INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq (seq (pnt nPattern) (seq (tok ($= DarrowT) mktokLf) (seq (pnt nPE) (empty []) $++) $++) $++) (empty [])
    (λl1 l2. bindNT nPEs l1) INSERT
  seq (pnt nPattern) (seq (tok ($= DarrowT) mktokLf) (seq (pnt nPE) (empty []) $++) $++) $++ INSERT pnt nPattern INSERT
  seq (tok ($= DarrowT) mktokLf) (seq (pnt nPE) (empty []) $++) $++ INSERT tok ($= DarrowT) mktokLf INSERT
  seq (pnt nPE) (empty []) $++ INSERT pnt nPE INSERT empty [] INSERT
  choice (seq (seq (tok ($= RaiseT) mktokLf) (seq (pnt nE) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nE l1))
    (choice (seq (pnt nEhandle) (empty []) (λl1 l2. bindNT nE l1))
       (choice
          (seq
             (seq (tok ($= IfT) mktokLf)
                (seq (pnt nE)
                   (seq (tok ($= ThenT) mktokLf)
                      (seq (pnt nE) (seq (tok ($= ElseT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) $++) $++)
             (empty []) (λl1 l2. bindNT nE l1))
          (choice
             (seq
                (seq (tok ($= FnT) mktokLf)
                   (seq (pnt nPattern) (seq (tok ($= DarrowT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++)
                (empty []) (λl1 l2. bindNT nE l1))
             (choice
                (seq
                   (seq (tok ($= CaseT) mktokLf)
                      (seq (pnt nE) (seq (tok ($= OfT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) $++) $++)
                   (empty []) (λl1 l2. bindNT nE l1)) (not (empty []) []) sumID) sumID) sumID) sumID) sumID INSERT
  seq (seq (tok ($= RaiseT) mktokLf) (seq (pnt nE) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nE l1) INSERT
  seq (tok ($= RaiseT) mktokLf) (seq (pnt nE) (empty []) $++) $++ INSERT tok ($= RaiseT) mktokLf INSERT
  seq (pnt nE) (empty []) $++ INSERT pnt nE INSERT empty [] INSERT
  choice (seq (pnt nEhandle) (empty []) (λl1 l2. bindNT nE l1))
    (choice
       (seq
          (seq (tok ($= IfT) mktokLf)
             (seq (pnt nE)
                (seq (tok ($= ThenT) mktokLf)
                   (seq (pnt nE) (seq (tok ($= ElseT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) $++) $++)
          (empty []) (λl1 l2. bindNT nE l1))
       (choice
          (seq
             (seq (tok ($= FnT) mktokLf)
                (seq (pnt nPattern) (seq (tok ($= DarrowT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++)
             (empty []) (λl1 l2. bindNT nE l1))
          (choice
             (seq
                (seq (tok ($= CaseT) mktokLf)
                   (seq (pnt nE) (seq (tok ($= OfT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) $++) $++) (empty [])
                (λl1 l2. bindNT nE l1)) (not (empty []) []) sumID) sumID) sumID) sumID INSERT
  seq (pnt nEhandle) (empty []) (λl1 l2. bindNT nE l1) INSERT pnt nEhandle INSERT empty [] INSERT
  choice
    (seq
       (seq (tok ($= IfT) mktokLf)
          (seq (pnt nE)
             (seq (tok ($= ThenT) mktokLf)
                (seq (pnt nE) (seq (tok ($= ElseT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) $++) $++)
       (empty []) (λl1 l2. bindNT nE l1))
    (choice
       (seq
          (seq (tok ($= FnT) mktokLf)
             (seq (pnt nPattern) (seq (tok ($= DarrowT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) (empty [])
          (λl1 l2. bindNT nE l1))
       (choice
          (seq
             (seq (tok ($= CaseT) mktokLf)
                (seq (pnt nE) (seq (tok ($= OfT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) $++) $++) (empty [])
             (λl1 l2. bindNT nE l1)) (not (empty []) []) sumID) sumID) sumID INSERT
  seq
    (seq (tok ($= IfT) mktokLf)
       (seq (pnt nE)
          (seq (tok ($= ThenT) mktokLf)
             (seq (pnt nE) (seq (tok ($= ElseT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) $++) $++)
    (empty []) (λl1 l2. bindNT nE l1) INSERT
  seq (tok ($= IfT) mktokLf)
    (seq (pnt nE)
       (seq (tok ($= ThenT) mktokLf) (seq (pnt nE) (seq (tok ($= ElseT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++)
          $++) $++) $++ INSERT tok ($= IfT) mktokLf INSERT
  seq (pnt nE)
    (seq (tok ($= ThenT) mktokLf) (seq (pnt nE) (seq (tok ($= ElseT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++)
       $++) $++ INSERT pnt nE INSERT
  seq (tok ($= ThenT) mktokLf) (seq (pnt nE) (seq (tok ($= ElseT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++ INSERT
  tok ($= ThenT) mktokLf INSERT seq (pnt nE) (seq (tok ($= ElseT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++ INSERT
  pnt nE INSERT seq (tok ($= ElseT) mktokLf) (seq (pnt nE) (empty []) $++) $++ INSERT tok ($= ElseT) mktokLf INSERT
  seq (pnt nE) (empty []) $++ INSERT pnt nE INSERT empty [] INSERT
  choice
    (seq
       (seq (tok ($= FnT) mktokLf)
          (seq (pnt nPattern) (seq (tok ($= DarrowT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) (empty [])
       (λl1 l2. bindNT nE l1))
    (choice
       (seq
          (seq (tok ($= CaseT) mktokLf)
             (seq (pnt nE) (seq (tok ($= OfT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) $++) $++) (empty [])
          (λl1 l2. bindNT nE l1)) (not (empty []) []) sumID) sumID INSERT
  seq
    (seq (tok ($= FnT) mktokLf)
       (seq (pnt nPattern) (seq (tok ($= DarrowT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++) $++) (empty [])
    (λl1 l2. bindNT nE l1) INSERT
  seq (tok ($= FnT) mktokLf) (seq (pnt nPattern) (seq (tok ($= DarrowT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++)
    $++ INSERT tok ($= FnT) mktokLf INSERT
  seq (pnt nPattern) (seq (tok ($= DarrowT) mktokLf) (seq (pnt nE) (empty []) $++) $++) $++ INSERT pnt nPattern INSERT
  seq (tok ($= DarrowT) mktokLf) (seq (pnt nE) (empty []) $++) $++ INSERT tok ($= DarrowT) mktokLf INSERT
  seq (pnt nE) (empty []) $++ INSERT pnt nE INSERT empty [] INSERT
  choice
    (seq
       (seq (tok ($= CaseT) mktokLf) (seq (pnt nE) (seq (tok ($= OfT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) $++)
          $++) (empty []) (λl1 l2. bindNT nE l1)) (not (empty []) []) sumID INSERT
  seq
    (seq (tok ($= CaseT) mktokLf) (seq (pnt nE) (seq (tok ($= OfT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) $++)
       $++) (empty []) (λl1 l2. bindNT nE l1) INSERT
  seq (tok ($= CaseT) mktokLf) (seq (pnt nE) (seq (tok ($= OfT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) $++) $++ INSERT
  tok ($= CaseT) mktokLf INSERT seq (pnt nE) (seq (tok ($= OfT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) $++ INSERT
  pnt nE INSERT seq (tok ($= OfT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++ INSERT tok ($= OfT) mktokLf INSERT
  seq (pnt nPEs) (empty []) $++ INSERT pnt nPEs INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq
    (seq (pnt nElogicOR)
       (seq
          (choice (seq (seq (tok ($= HandleT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) (empty []) (λl1 l2. l1))
             (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nEhandle l1) INSERT
  seq (pnt nElogicOR)
    (seq
       (choice (seq (seq (tok ($= HandleT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) (empty []) (λl1 l2. l1))
          (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++ INSERT pnt nElogicOR INSERT
  seq
    (choice (seq (seq (tok ($= HandleT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) (empty []) (λl1 l2. l1))
       (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++ INSERT
  choice (seq (seq (tok ($= HandleT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) (empty []) (λl1 l2. l1))
    (choice (empty []) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= HandleT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (tok ($= HandleT) mktokLf) (seq (pnt nPEs) (empty []) $++) $++ INSERT tok ($= HandleT) mktokLf INSERT
  seq (pnt nPEs) (empty []) $++ INSERT pnt nPEs INSERT empty [] INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq (pnt nElogicAND) (rpt (seq (tok ($= OrelseT) mktokLf) (pnt nElogicAND) $++) FLAT)
    (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nElogicOR) (mkNd (mkNT nElogicOR) [h]) b]) INSERT
  pnt nElogicAND INSERT rpt (seq (tok ($= OrelseT) mktokLf) (pnt nElogicAND) $++) FLAT INSERT
  seq (tok ($= OrelseT) mktokLf) (pnt nElogicAND) $++ INSERT tok ($= OrelseT) mktokLf INSERT pnt nElogicAND INSERT
  seq (pnt nEtyped) (rpt (seq (tok ($= AndalsoT) mktokLf) (pnt nEtyped) $++) FLAT)
    (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nElogicAND) (mkNd (mkNT nElogicAND) [h]) b]) INSERT
  pnt nEtyped INSERT rpt (seq (tok ($= AndalsoT) mktokLf) (pnt nEtyped) $++) FLAT INSERT
  seq (tok ($= AndalsoT) mktokLf) (pnt nEtyped) $++ INSERT tok ($= AndalsoT) mktokLf INSERT pnt nEtyped INSERT
  seq
    (seq (pnt nEbefore)
       (seq
          (choice (seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
             (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nEtyped l1) INSERT
  seq (pnt nEbefore)
    (seq
       (choice (seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
          (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++ INSERT pnt nEbefore INSERT
  seq
    (choice (seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
       (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++ INSERT
  choice (seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1))
    (choice (empty []) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (tok ($= ColonT) mktokLf) (seq (pnt nType) (empty []) $++) $++ INSERT tok ($= ColonT) mktokLf INSERT
  seq (pnt nType) (empty []) $++ INSERT pnt nType INSERT empty [] INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq (pnt nEcomp) (rpt (seq (tok ($= (AlphaT «before»)) mktokLf) (pnt nEcomp) $++) FLAT)
    (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nEbefore) (mkNd (mkNT nEbefore) [h]) b]) INSERT
  pnt nEcomp INSERT rpt (seq (tok ($= (AlphaT «before»)) mktokLf) (pnt nEcomp) $++) FLAT INSERT
  seq (tok ($= (AlphaT «before»)) mktokLf) (pnt nEcomp) $++ INSERT tok ($= (AlphaT «before»)) mktokLf INSERT
  pnt nEcomp INSERT
  seq (pnt nErel) (rpt (seq (pnt nCompOps) (pnt nErel) $++) FLAT)
    (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nEcomp) (mkNd (mkNT nEcomp) [h]) b]) INSERT pnt nErel INSERT
  rpt (seq (pnt nCompOps) (pnt nErel) $++) FLAT INSERT seq (pnt nCompOps) (pnt nErel) $++ INSERT pnt nCompOps INSERT
  pnt nErel INSERT
  seq (pnt nElistop) (rpt (seq (pnt nRelOps) (pnt nElistop) $++) FLAT)
    (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nErel) (mkNd (mkNT nErel) [h]) b]) INSERT pnt nElistop INSERT
  rpt (seq (pnt nRelOps) (pnt nElistop) $++) FLAT INSERT seq (pnt nRelOps) (pnt nElistop) $++ INSERT pnt nRelOps INSERT
  pnt nElistop INSERT
  seq
    (seq (pnt nEadd)
       (seq
          (choice (seq (seq (pnt nListOps) (seq (pnt nElistop) (empty []) $++) $++) (empty []) (λl1 l2. l1))
             (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nElistop l1) INSERT
  seq (pnt nEadd)
    (seq
       (choice (seq (seq (pnt nListOps) (seq (pnt nElistop) (empty []) $++) $++) (empty []) (λl1 l2. l1))
          (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++ INSERT pnt nEadd INSERT
  seq
    (choice (seq (seq (pnt nListOps) (seq (pnt nElistop) (empty []) $++) $++) (empty []) (λl1 l2. l1))
       (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++ INSERT
  choice (seq (seq (pnt nListOps) (seq (pnt nElistop) (empty []) $++) $++) (empty []) (λl1 l2. l1))
    (choice (empty []) (not (empty []) []) sumID) sumID INSERT
  seq (seq (pnt nListOps) (seq (pnt nElistop) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (pnt nListOps) (seq (pnt nElistop) (empty []) $++) $++ INSERT pnt nListOps INSERT
  seq (pnt nElistop) (empty []) $++ INSERT pnt nElistop INSERT empty [] INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq (pnt nEmult) (rpt (seq (pnt nAddOps) (pnt nEmult) $++) FLAT)
    (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nEadd) (mkNd (mkNT nEadd) [h]) b]) INSERT pnt nEmult INSERT
  rpt (seq (pnt nAddOps) (pnt nEmult) $++) FLAT INSERT seq (pnt nAddOps) (pnt nEmult) $++ INSERT pnt nAddOps INSERT
  pnt nEmult INSERT
  seq (pnt nEapp) (rpt (seq (pnt nMultOps) (pnt nEapp) $++) FLAT)
    (λa b. case a of [] => [] | h::v1 => [mk_linfix (mkNT nEmult) (mkNd (mkNT nEmult) [h]) b]) INSERT pnt nEapp INSERT
  rpt (seq (pnt nMultOps) (pnt nEapp) $++) FLAT INSERT seq (pnt nMultOps) (pnt nEapp) $++ INSERT pnt nMultOps INSERT
  pnt nEapp INSERT
  seq
    (seq (pnt nE)
       (seq
          (choice (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nEseq) (empty []) $++) $++) (empty []) (λl1 l2. l1))
             (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nEseq l1) INSERT
  seq (pnt nE)
    (seq
       (choice (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nEseq) (empty []) $++) $++) (empty []) (λl1 l2. l1))
          (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++ INSERT pnt nE INSERT
  seq
    (choice (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nEseq) (empty []) $++) $++) (empty []) (λl1 l2. l1))
       (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++ INSERT
  choice (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nEseq) (empty []) $++) $++) (empty []) (λl1 l2. l1))
    (choice (empty []) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nEseq) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
  seq (tok ($= SemicolonT) mktokLf) (seq (pnt nEseq) (empty []) $++) $++ INSERT tok ($= SemicolonT) mktokLf INSERT
  seq (pnt nEseq) (empty []) $++ INSERT pnt nEseq INSERT empty [] INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  choice (seq (pnt nEliteral) (empty []) (λl1 l2. bindNT nEbase l1))
    (choice
       (seq (seq (tok ($= LparT) mktokLf) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) (empty [])
          (λl1 l2. bindNT nEbase l1))
       (choice
          (seq
             (seq (tok ($= LparT) mktokLf)
                (seq (pnt nE)
                   (seq
                      (choice (tok ($= RparT) mktokLf)
                         (choice
                            (seq
                               (seq (tok ($= CommaT) mktokLf)
                                  (seq (pnt nElist1) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++) (empty [])
                               (λl1 l2. l1))
                            (choice
                               (seq
                                  (seq (tok ($= SemicolonT) mktokLf)
                                     (seq (pnt nEseq) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++) (empty [])
                                  (λl1 l2. l1)) (not (empty []) []) sumID) sumID) sumID) (empty []) $++) $++) $++)
             (empty []) (λl1 l2. peg_EbaseParenFn l1))
          (choice
             (seq
                (seq (tok ($= LbrackT) mktokLf)
                   (seq (choice (pnt nElist1) (choice (empty []) (not (empty []) []) sumID) sumID)
                      (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. bindNT nEbase l1))
             (choice
                (seq
                   (seq (tok ($= LetT) mktokLf)
                      (seq (pnt nLetDecs)
                         (seq (tok ($= InT) mktokLf) (seq (pnt nEseq) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++)
                            $++) $++) $++) (empty []) (λl1 l2. bindNT nEbase l1))
                (choice (seq (pnt nFQV) (empty []) (λl1 l2. bindNT nEbase l1))
                   (choice (seq (pnt nConstructorName) (empty []) (λl1 l2. bindNT nEbase l1))
                      (choice
                         (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty [])
                            (λl1 l2. bindNT nEbase l1)) (not (empty []) []) sumID) sumID) sumID) sumID) sumID) sumID)
       sumID) sumID INSERT seq (pnt nEliteral) (empty []) (λl1 l2. bindNT nEbase l1) INSERT pnt nEliteral INSERT
  empty [] INSERT
  choice
    (seq (seq (tok ($= LparT) mktokLf) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) (empty [])
       (λl1 l2. bindNT nEbase l1))
    (choice
       (seq
          (seq (tok ($= LparT) mktokLf)
             (seq (pnt nE)
                (seq
                   (choice (tok ($= RparT) mktokLf)
                      (choice
                         (seq
                            (seq (tok ($= CommaT) mktokLf)
                               (seq (pnt nElist1) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++) (empty [])
                            (λl1 l2. l1))
                         (choice
                            (seq
                               (seq (tok ($= SemicolonT) mktokLf)
                                  (seq (pnt nEseq) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++) (empty [])
                               (λl1 l2. l1)) (not (empty []) []) sumID) sumID) sumID) (empty []) $++) $++) $++)
          (empty []) (λl1 l2. peg_EbaseParenFn l1))
       (choice
          (seq
             (seq (tok ($= LbrackT) mktokLf)
                (seq (choice (pnt nElist1) (choice (empty []) (not (empty []) []) sumID) sumID)
                   (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. bindNT nEbase l1))
          (choice
             (seq
                (seq (tok ($= LetT) mktokLf)
                   (seq (pnt nLetDecs)
                      (seq (tok ($= InT) mktokLf) (seq (pnt nEseq) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++)
                      $++) $++) (empty []) (λl1 l2. bindNT nEbase l1))
             (choice (seq (pnt nFQV) (empty []) (λl1 l2. bindNT nEbase l1))
                (choice (seq (pnt nConstructorName) (empty []) (λl1 l2. bindNT nEbase l1))
                   (choice
                      (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty [])
                         (λl1 l2. bindNT nEbase l1)) (not (empty []) []) sumID) sumID) sumID) sumID) sumID) sumID) sumID INSERT
  seq (seq (tok ($= LparT) mktokLf) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) (empty [])
    (λl1 l2. bindNT nEbase l1) INSERT
  seq (tok ($= LparT) mktokLf) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++ INSERT tok ($= LparT) mktokLf INSERT
  seq (tok ($= RparT) mktokLf) (empty []) $++ INSERT tok ($= RparT) mktokLf INSERT empty [] INSERT
  choice
    (seq
       (seq (tok ($= LparT) mktokLf)
          (seq (pnt nE)
             (seq
                (choice (tok ($= RparT) mktokLf)
                   (choice
                      (seq
                         (seq (tok ($= CommaT) mktokLf)
                            (seq (pnt nElist1) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++) (empty [])
                         (λl1 l2. l1))
                      (choice
                         (seq
                            (seq (tok ($= SemicolonT) mktokLf)
                               (seq (pnt nEseq) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++) (empty [])
                            (λl1 l2. l1)) (not (empty []) []) sumID) sumID) sumID) (empty []) $++) $++) $++) (empty [])
       (λl1 l2. peg_EbaseParenFn l1))
    (choice
       (seq
          (seq (tok ($= LbrackT) mktokLf)
             (seq (choice (pnt nElist1) (choice (empty []) (not (empty []) []) sumID) sumID)
                (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. bindNT nEbase l1))
       (choice
          (seq
             (seq (tok ($= LetT) mktokLf)
                (seq (pnt nLetDecs)
                   (seq (tok ($= InT) mktokLf) (seq (pnt nEseq) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++)
                   $++) $++) (empty []) (λl1 l2. bindNT nEbase l1))
          (choice (seq (pnt nFQV) (empty []) (λl1 l2. bindNT nEbase l1))
             (choice (seq (pnt nConstructorName) (empty []) (λl1 l2. bindNT nEbase l1))
                (choice
                   (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty [])
                      (λl1 l2. bindNT nEbase l1)) (not (empty []) []) sumID) sumID) sumID) sumID) sumID) sumID INSERT
  seq
    (seq (tok ($= LparT) mktokLf)
       (seq (pnt nE)
          (seq
             (choice (tok ($= RparT) mktokLf)
                (choice
                   (seq
                      (seq (tok ($= CommaT) mktokLf)
                         (seq (pnt nElist1) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++) (empty [])
                      (λl1 l2. l1))
                   (choice
                      (seq
                         (seq (tok ($= SemicolonT) mktokLf)
                            (seq (pnt nEseq) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++) (empty [])
                         (λl1 l2. l1)) (not (empty []) []) sumID) sumID) sumID) (empty []) $++) $++) $++) (empty [])
    (λl1 l2. peg_EbaseParenFn l1) INSERT
  seq (tok ($= LparT) mktokLf)
    (seq (pnt nE)
       (seq
          (choice (tok ($= RparT) mktokLf)
             (choice
                (seq
                   (seq (tok ($= CommaT) mktokLf) (seq (pnt nElist1) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++)
                      $++) (empty []) (λl1 l2. l1))
                (choice
                   (seq
                      (seq (tok ($= SemicolonT) mktokLf)
                         (seq (pnt nEseq) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++) (empty [])
                      (λl1 l2. l1)) (not (empty []) []) sumID) sumID) sumID) (empty []) $++) $++) $++ INSERT
  tok ($= LparT) mktokLf INSERT
  seq (pnt nE)
    (seq
       (choice (tok ($= RparT) mktokLf)
          (choice
             (seq
                (seq (tok ($= CommaT) mktokLf) (seq (pnt nElist1) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++)
                (empty []) (λl1 l2. l1))
             (choice
                (seq
                   (seq (tok ($= SemicolonT) mktokLf)
                      (seq (pnt nEseq) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. l1))
                (not (empty []) []) sumID) sumID) sumID) (empty []) $++) $++ INSERT pnt nE INSERT
  seq
    (choice (tok ($= RparT) mktokLf)
       (choice
          (seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nElist1) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++)
             (empty []) (λl1 l2. l1))
          (choice
             (seq
                (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nEseq) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++)
                   $++) (empty []) (λl1 l2. l1)) (not (empty []) []) sumID) sumID) sumID) (empty []) $++ INSERT
  choice (tok ($= RparT) mktokLf)
    (choice
       (seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nElist1) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++)
          (empty []) (λl1 l2. l1))
       (choice
          (seq
             (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nEseq) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++)
             (empty []) (λl1 l2. l1)) (not (empty []) []) sumID) sumID) sumID INSERT tok ($= RparT) mktokLf INSERT
  choice
    (seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nElist1) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++)
       (empty []) (λl1 l2. l1))
    (choice
       (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nEseq) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++)
          (empty []) (λl1 l2. l1)) (not (empty []) []) sumID) sumID INSERT
  seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nElist1) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++)
    (empty []) (λl1 l2. l1) INSERT
  seq (tok ($= CommaT) mktokLf) (seq (pnt nElist1) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++ INSERT
  tok ($= CommaT) mktokLf INSERT seq (pnt nElist1) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++ INSERT
  pnt nElist1 INSERT seq (tok ($= RparT) mktokLf) (empty []) $++ INSERT tok ($= RparT) mktokLf INSERT empty [] INSERT
  choice
    (seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nEseq) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++)
       (empty []) (λl1 l2. l1)) (not (empty []) []) sumID INSERT
  seq (seq (tok ($= SemicolonT) mktokLf) (seq (pnt nEseq) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++)
    (empty []) (λl1 l2. l1) INSERT
  seq (tok ($= SemicolonT) mktokLf) (seq (pnt nEseq) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++) $++ INSERT
  tok ($= SemicolonT) mktokLf INSERT seq (pnt nEseq) (seq (tok ($= RparT) mktokLf) (empty []) $++) $++ INSERT
  pnt nEseq INSERT seq (tok ($= RparT) mktokLf) (empty []) $++ INSERT tok ($= RparT) mktokLf INSERT empty [] INSERT
  not (empty []) [] INSERT empty [] INSERT
  choice
    (seq
       (seq (tok ($= LbrackT) mktokLf)
          (seq (choice (pnt nElist1) (choice (empty []) (not (empty []) []) sumID) sumID)
             (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. bindNT nEbase l1))
    (choice
       (seq
          (seq (tok ($= LetT) mktokLf)
             (seq (pnt nLetDecs)
                (seq (tok ($= InT) mktokLf) (seq (pnt nEseq) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++) $++)
             $++) (empty []) (λl1 l2. bindNT nEbase l1))
       (choice (seq (pnt nFQV) (empty []) (λl1 l2. bindNT nEbase l1))
          (choice (seq (pnt nConstructorName) (empty []) (λl1 l2. bindNT nEbase l1))
             (choice
                (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty [])
                   (λl1 l2. bindNT nEbase l1)) (not (empty []) []) sumID) sumID) sumID) sumID) sumID INSERT
  seq
    (seq (tok ($= LbrackT) mktokLf)
       (seq (choice (pnt nElist1) (choice (empty []) (not (empty []) []) sumID) sumID)
          (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++) (empty []) (λl1 l2. bindNT nEbase l1) INSERT
  seq (tok ($= LbrackT) mktokLf)
    (seq (choice (pnt nElist1) (choice (empty []) (not (empty []) []) sumID) sumID)
       (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++) $++ INSERT tok ($= LbrackT) mktokLf INSERT
  seq (choice (pnt nElist1) (choice (empty []) (not (empty []) []) sumID) sumID)
    (seq (tok ($= RbrackT) mktokLf) (empty []) $++) $++ INSERT
  choice (pnt nElist1) (choice (empty []) (not (empty []) []) sumID) sumID INSERT pnt nElist1 INSERT
  choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq (tok ($= RbrackT) mktokLf) (empty []) $++ INSERT tok ($= RbrackT) mktokLf INSERT empty [] INSERT
  choice
    (seq
       (seq (tok ($= LetT) mktokLf)
          (seq (pnt nLetDecs)
             (seq (tok ($= InT) mktokLf) (seq (pnt nEseq) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++) $++)
          $++) (empty []) (λl1 l2. bindNT nEbase l1))
    (choice (seq (pnt nFQV) (empty []) (λl1 l2. bindNT nEbase l1))
       (choice (seq (pnt nConstructorName) (empty []) (λl1 l2. bindNT nEbase l1))
          (choice
             (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty [])
                (λl1 l2. bindNT nEbase l1)) (not (empty []) []) sumID) sumID) sumID) sumID INSERT
  seq
    (seq (tok ($= LetT) mktokLf)
       (seq (pnt nLetDecs)
          (seq (tok ($= InT) mktokLf) (seq (pnt nEseq) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++) $++) $++)
    (empty []) (λl1 l2. bindNT nEbase l1) INSERT
  seq (tok ($= LetT) mktokLf)
    (seq (pnt nLetDecs)
       (seq (tok ($= InT) mktokLf) (seq (pnt nEseq) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++) $++) $++ INSERT
  tok ($= LetT) mktokLf INSERT
  seq (pnt nLetDecs) (seq (tok ($= InT) mktokLf) (seq (pnt nEseq) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++)
    $++ INSERT pnt nLetDecs INSERT
  seq (tok ($= InT) mktokLf) (seq (pnt nEseq) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++) $++ INSERT
  tok ($= InT) mktokLf INSERT seq (pnt nEseq) (seq (tok ($= EndT) mktokLf) (empty []) $++) $++ INSERT pnt nEseq INSERT
  seq (tok ($= EndT) mktokLf) (empty []) $++ INSERT tok ($= EndT) mktokLf INSERT empty [] INSERT
  choice (seq (pnt nFQV) (empty []) (λl1 l2. bindNT nEbase l1))
    (choice (seq (pnt nConstructorName) (empty []) (λl1 l2. bindNT nEbase l1))
       (choice
          (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nEbase l1))
          (not (empty []) []) sumID) sumID) sumID INSERT seq (pnt nFQV) (empty []) (λl1 l2. bindNT nEbase l1) INSERT
  pnt nFQV INSERT empty [] INSERT
  choice (seq (pnt nConstructorName) (empty []) (λl1 l2. bindNT nEbase l1))
    (choice
       (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nEbase l1))
       (not (empty []) []) sumID) sumID INSERT seq (pnt nConstructorName) (empty []) (λl1 l2. bindNT nEbase l1) INSERT
  pnt nConstructorName INSERT empty [] INSERT
  choice (seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nEbase l1))
    (not (empty []) []) sumID INSERT
  seq (seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++) (empty []) (λl1 l2. bindNT nEbase l1) INSERT
  seq (tok ($= OpT) mktokLf) (seq (pnt nOpID) (empty []) $++) $++ INSERT tok ($= OpT) mktokLf INSERT
  seq (pnt nOpID) (empty []) $++ INSERT pnt nOpID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  choice (tok isInt (bindNT nEliteral ∘ mktokLf))
    (choice (tok isString (bindNT nEliteral ∘ mktokLf))
       (choice (tok isCharT (bindNT nEliteral ∘ mktokLf))
          (choice (tok isWordT (bindNT nEliteral ∘ mktokLf))
             (choice (tok (IS_SOME ∘ destFFIT) (bindNT nEliteral ∘ mktokLf)) (not (empty []) []) sumID) sumID) sumID)
       sumID) sumID INSERT tok isInt (bindNT nEliteral ∘ mktokLf) INSERT
  choice (tok isString (bindNT nEliteral ∘ mktokLf))
    (choice (tok isCharT (bindNT nEliteral ∘ mktokLf))
       (choice (tok isWordT (bindNT nEliteral ∘ mktokLf))
          (choice (tok (IS_SOME ∘ destFFIT) (bindNT nEliteral ∘ mktokLf)) (not (empty []) []) sumID) sumID) sumID) sumID INSERT
  tok isString (bindNT nEliteral ∘ mktokLf) INSERT
  choice (tok isCharT (bindNT nEliteral ∘ mktokLf))
    (choice (tok isWordT (bindNT nEliteral ∘ mktokLf))
       (choice (tok (IS_SOME ∘ destFFIT) (bindNT nEliteral ∘ mktokLf)) (not (empty []) []) sumID) sumID) sumID INSERT
  tok isCharT (bindNT nEliteral ∘ mktokLf) INSERT
  choice (tok isWordT (bindNT nEliteral ∘ mktokLf))
    (choice (tok (IS_SOME ∘ destFFIT) (bindNT nEliteral ∘ mktokLf)) (not (empty []) []) sumID) sumID INSERT
  tok isWordT (bindNT nEliteral ∘ mktokLf) INSERT
  choice (tok (IS_SOME ∘ destFFIT) (bindNT nEliteral ∘ mktokLf)) (not (empty []) []) sumID INSERT
  tok (IS_SOME ∘ destFFIT) (bindNT nEliteral ∘ mktokLf) INSERT not (empty []) [] INSERT empty [] INSERT
  choice
    (tok (λt. ∃x. (∃str s. t = LongidT str s ∧ x = (str,s)) ∧ (λ(str,s). assert (s ≠ «»)) x = SOME ())
       (bindNT nOpID ∘ mktokLf))
    (choice (tok (λt. ∃s. t = SymbolT s ∧ s ≠ «») (bindNT nOpID ∘ mktokLf))
       (choice (tok (λt. ∃s. t = AlphaT s ∧ s ≠ «») (bindNT nOpID ∘ mktokLf))
          (choice (seq (tok ($= StarT) mktokLf) (empty []) (λl1 l2. bindNT nOpID l1))
             (choice (seq (tok ($= EqualsT) mktokLf) (empty []) (λl1 l2. bindNT nOpID l1)) (not (empty []) []) sumID)
             sumID) sumID) sumID) sumID INSERT
  tok (λt. ∃x. (∃str s. t = LongidT str s ∧ x = (str,s)) ∧ (λ(str,s). assert (s ≠ «»)) x = SOME ())
    (bindNT nOpID ∘ mktokLf) INSERT
  choice (tok (λt. ∃s. t = SymbolT s ∧ s ≠ «») (bindNT nOpID ∘ mktokLf))
    (choice (tok (λt. ∃s. t = AlphaT s ∧ s ≠ «») (bindNT nOpID ∘ mktokLf))
       (choice (seq (tok ($= StarT) mktokLf) (empty []) (λl1 l2. bindNT nOpID l1))
          (choice (seq (tok ($= EqualsT) mktokLf) (empty []) (λl1 l2. bindNT nOpID l1)) (not (empty []) []) sumID) sumID)
       sumID) sumID INSERT tok (λt. ∃s. t = SymbolT s ∧ s ≠ «») (bindNT nOpID ∘ mktokLf) INSERT
  choice (tok (λt. ∃s. t = AlphaT s ∧ s ≠ «») (bindNT nOpID ∘ mktokLf))
    (choice (seq (tok ($= StarT) mktokLf) (empty []) (λl1 l2. bindNT nOpID l1))
       (choice (seq (tok ($= EqualsT) mktokLf) (empty []) (λl1 l2. bindNT nOpID l1)) (not (empty []) []) sumID) sumID)
    sumID INSERT tok (λt. ∃s. t = AlphaT s ∧ s ≠ «») (bindNT nOpID ∘ mktokLf) INSERT
  choice (seq (tok ($= StarT) mktokLf) (empty []) (λl1 l2. bindNT nOpID l1))
    (choice (seq (tok ($= EqualsT) mktokLf) (empty []) (λl1 l2. bindNT nOpID l1)) (not (empty []) []) sumID) sumID INSERT
  seq (tok ($= StarT) mktokLf) (empty []) (λl1 l2. bindNT nOpID l1) INSERT tok ($= StarT) mktokLf INSERT empty [] INSERT
  choice (seq (tok ($= EqualsT) mktokLf) (empty []) (λl1 l2. bindNT nOpID l1)) (not (empty []) []) sumID INSERT
  seq (tok ($= EqualsT) mktokLf) (empty []) (λl1 l2. bindNT nOpID l1) INSERT tok ($= EqualsT) mktokLf INSERT
  empty [] INSERT not (empty []) [] INSERT empty [] INSERT
  seq
    (choice (tok ($= (SymbolT «:=»)) mktokLf) (choice (tok ($= (AlphaT «o»)) mktokLf) (not (empty []) []) sumID) sumID)
    (empty []) (λl1 l2. bindNT nCompOps l1) INSERT
  choice (tok ($= (SymbolT «:=»)) mktokLf) (choice (tok ($= (AlphaT «o»)) mktokLf) (not (empty []) []) sumID) sumID INSERT
  tok ($= (SymbolT «:=»)) mktokLf INSERT choice (tok ($= (AlphaT «o»)) mktokLf) (not (empty []) []) sumID INSERT
  tok ($= (AlphaT «o»)) mktokLf INSERT not (empty []) [] INSERT empty [] INSERT
  seq (tokSymP (validListSym ∘ explode)) (empty []) (λl1 l2. bindNT nListOps l1) INSERT
  subexprs (tokSymP (validListSym ∘ explode)) ∪ {empty []} ∪
  (seq (choice (tok ($= EqualsT) mktokLf) (choice (tokSymP (validRelSym ∘ explode)) (not (empty []) []) sumID) sumID)
     (empty []) (λl1 l2. bindNT nRelOps l1) INSERT
   choice (tok ($= EqualsT) mktokLf) (choice (tokSymP (validRelSym ∘ explode)) (not (empty []) []) sumID) sumID INSERT
   tok ($= EqualsT) mktokLf INSERT choice (tokSymP (validRelSym ∘ explode)) (not (empty []) []) sumID INSERT
   subexprs (tokSymP (validRelSym ∘ explode)) ∪ {not (empty []) []; empty []} ∪ {empty []} ∪
   (seq (tokSymP (validAddSym ∘ explode)) (empty []) (λl1 l2. bindNT nAddOps l1) INSERT
    subexprs (tokSymP (validAddSym ∘ explode)) ∪ {empty []} ∪
    (seq
       (choice (tokSymP (validMultSym ∘ explode))
          (choice (tok ($= StarT) mktokLf)
             (choice (tok ($= (AlphaT «mod»)) mktokLf)
                (choice (tok ($= (AlphaT «div»)) mktokLf) (not (empty []) []) sumID) sumID) sumID) sumID) (empty [])
       (λl1 l2. bindNT nMultOps l1) INSERT
     choice (tokSymP (validMultSym ∘ explode))
       (choice (tok ($= StarT) mktokLf)
          (choice (tok ($= (AlphaT «mod»)) mktokLf) (choice (tok ($= (AlphaT «div»)) mktokLf) (not (empty []) []) sumID)
             sumID) sumID) sumID INSERT
     subexprs (tokSymP (validMultSym ∘ explode)) ∪
     {choice (tok ($= StarT) mktokLf)
        (choice (tok ($= (AlphaT «mod»)) mktokLf) (choice (tok ($= (AlphaT «div»)) mktokLf) (not (empty []) []) sumID)
           sumID) sumID; tok ($= StarT) mktokLf;
      choice (tok ($= (AlphaT «mod»)) mktokLf) (choice (tok ($= (AlphaT «div»)) mktokLf) (not (empty []) []) sumID)
        sumID; tok ($= (AlphaT «mod»)) mktokLf; choice (tok ($= (AlphaT «div»)) mktokLf) (not (empty []) []) sumID;
      tok ($= (AlphaT «div»)) mktokLf; not (empty []) []; empty []} ∪ {empty []} ∪
     (seq
        (seq (pnt nE)
           (seq
              (choice
                 (seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nElist1) (empty []) $++) $++) (empty []) (λl1 l2. l1))
                 (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++) (empty [])
        (λl1 l2. bindNT nElist1 l1) INSERT
      seq (pnt nE)
        (seq
           (choice (seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nElist1) (empty []) $++) $++) (empty []) (λl1 l2. l1))
              (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++) $++ INSERT pnt nE INSERT
      seq
        (choice (seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nElist1) (empty []) $++) $++) (empty []) (λl1 l2. l1))
           (choice (empty []) (not (empty []) []) sumID) sumID) (empty []) $++ INSERT
      choice (seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nElist1) (empty []) $++) $++) (empty []) (λl1 l2. l1))
        (choice (empty []) (not (empty []) []) sumID) sumID INSERT
      seq (seq (tok ($= CommaT) mktokLf) (seq (pnt nElist1) (empty []) $++) $++) (empty []) (λl1 l2. l1) INSERT
      seq (tok ($= CommaT) mktokLf) (seq (pnt nElist1) (empty []) $++) $++ INSERT tok ($= CommaT) mktokLf INSERT
      seq (pnt nElist1) (empty []) $++ INSERT pnt nElist1 INSERT empty [] INSERT
      choice (empty []) (not (empty []) []) sumID INSERT empty [] INSERT not (empty []) [] INSERT empty [] INSERT
      seq (seq (pnt nEbase) (seq (rpt (pnt nEbase) FLAT) (empty []) $++) $++) (empty [])
        (λl l2. case l of [] => [] | h::t => [FOLDL (λa b. mkNd (mkNT nEapp) [a; b]) (mkNd (mkNT nEapp) [h]) t]) INSERT
      seq (pnt nEbase) (seq (rpt (pnt nEbase) FLAT) (empty []) $++) $++ INSERT pnt nEbase INSERT
      seq (rpt (pnt nEbase) FLAT) (empty []) $++ INSERT rpt (pnt nEbase) FLAT INSERT pnt nEbase INSERT empty [] INSERT
      choice (seq (pnt nV) (empty []) (λl1 l2. bindNT nFQV l1))
        (choice
           (tok
              (λt.
                 ∃x. (∃str s. t = LongidT str s ∧ x = (str,s)) ∧
                     (λ(str,s). assert (s ≠ «» ∧ (isAlpha (strsub s 0) ⇒ ¬isUpper (strsub s 0)))) x = SOME ())
              (bindNT nFQV ∘ mktokLf)) (not (empty []) []) sumID) sumID INSERT
      seq (pnt nV) (empty []) (λl1 l2. bindNT nFQV l1) INSERT pnt nV INSERT empty [] INSERT
      choice
        (tok
           (λt.
              ∃x. (∃str s. t = LongidT str s ∧ x = (str,s)) ∧
                  (λ(str,s). assert (s ≠ «» ∧ (isAlpha (strsub s 0) ⇒ ¬isUpper (strsub s 0)))) x = SOME ())
           (bindNT nFQV ∘ mktokLf)) (not (empty []) []) sumID INSERT
      tok
        (λt.
           ∃x. (∃str s. t = LongidT str s ∧ x = (str,s)) ∧
               (λ(str,s). assert (s ≠ «» ∧ (isAlpha (strsub s 0) ⇒ ¬isUpper (strsub s 0)))) x = SOME ())
        (bindNT nFQV ∘ mktokLf) INSERT not (empty []) [] INSERT empty [] INSERT
      seq (tok isTyvarT mktokLf) (empty []) (λl1 l2. bindNT nTyvarN l1) INSERT tok isTyvarT mktokLf INSERT
      empty [] INSERT
      choice
        (tok (λt. ∃s. t = AlphaT s ∧ (s ≠ «before» ∧ s ≠ «div» ∧ s ≠ «mod» ∧ s ≠ «o») ∧ s ≠ «» ∧ ¬isUpper (strsub s 0))
           (bindNT nV ∘ mktokLf))
        (choice (seq (tokSymP (validPrefixSym ∘ explode)) (empty []) (λl1 l2. bindNT nV l1)) (not (empty []) []) sumID)
        sumID INSERT
      tok (λt. ∃s. t = AlphaT s ∧ (s ≠ «before» ∧ s ≠ «div» ∧ s ≠ «mod» ∧ s ≠ «o») ∧ s ≠ «» ∧ ¬isUpper (strsub s 0))
        (bindNT nV ∘ mktokLf) INSERT
      choice (seq (tokSymP (validPrefixSym ∘ explode)) (empty []) (λl1 l2. bindNT nV l1)) (not (empty []) []) sumID INSERT
      seq (tokSymP (validPrefixSym ∘ explode)) (empty []) (λl1 l2. bindNT nV l1) INSERT
      subexprs (tokSymP (validPrefixSym ∘ explode)) ∪ {empty []} ∪ {not (empty []) []; empty []})))) -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem PEG_exprs :
    peg.Gexprs cmlPEG =
      List.foldr INSERT
        (UNION
          (UNION (peg.subexprs (tokSymP (gram.validListSym ∘ mlstring.explode)))
            (LIST_TO_SET [peg.pegsym.empty []]))
          (List.foldr INSERT
            (UNION
              (UNION
                (UNION (peg.subexprs (tokSymP (gram.validRelSym ∘ mlstring.explode)))
                  (LIST_TO_SET [peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty []]))
                (LIST_TO_SET [peg.pegsym.empty []]))
              (INSERT
                (peg.pegsym.seq (tokSymP (gram.validAddSym ∘ mlstring.explode)) (peg.pegsym.empty [])
                  (fun l1 l2 => bindNT gram.nAddOps l1))
                (UNION
                  (UNION (peg.subexprs (tokSymP (gram.validAddSym ∘ mlstring.explode)))
                    (LIST_TO_SET [peg.pegsym.empty []]))
                  (INSERT
                    (peg.pegsym.seq
                      (peg.pegsym.choice (tokSymP (gram.validMultSym ∘ mlstring.explode))
                        (peg.pegsym.choice (peg.tok (Eq tokens.StarT) mktokLf)
                          (peg.pegsym.choice (peg.tok (Eq (tokens.AlphaT (mlstring.mlit "mod"))) mktokLf)
                            (peg.pegsym.choice (peg.tok (Eq (tokens.AlphaT (mlstring.mlit "div"))) mktokLf)
                              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                            sumID)
                          sumID)
                        sumID)
                      (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nMultOps l1))
                    (UNION
                      (UNION
                        (UNION (peg.subexprs (tokSymP (gram.validMultSym ∘ mlstring.explode)))
                          (LIST_TO_SET
                            [choicel [tokSymP (gram.validMultSym ∘ mlstring.explode), tokeq tokens.StarT,
                                tokeq (tokens.AlphaT (mlstring.mlit "mod")), tokeq (tokens.AlphaT (mlstring.mlit "div"))],
                              peg.pegsym.choice (peg.tok (Eq tokens.StarT) mktokLf)
                                (peg.pegsym.choice (peg.tok (Eq (tokens.AlphaT (mlstring.mlit "mod"))) mktokLf)
                                  (peg.pegsym.choice
                                    (peg.tok (Eq (tokens.AlphaT (mlstring.mlit "div"))) mktokLf)
                                    (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                                  sumID)
                                sumID,
                              peg.tok (Eq tokens.StarT) mktokLf,
                              peg.pegsym.choice (peg.tok (Eq (tokens.AlphaT (mlstring.mlit "mod"))) mktokLf)
                                (peg.pegsym.choice (peg.tok (Eq (tokens.AlphaT (mlstring.mlit "div"))) mktokLf)
                                  (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                                sumID,
                              peg.tok (Eq (tokens.AlphaT (mlstring.mlit "mod"))) mktokLf,
                              peg.pegsym.choice (peg.tok (Eq (tokens.AlphaT (mlstring.mlit "div"))) mktokLf)
                                (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
                              peg.tok (Eq (tokens.AlphaT (mlstring.mlit "div"))) mktokLf,
                              peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty []]))
                        (LIST_TO_SET [peg.pegsym.empty []]))
                      (List.foldr INSERT
                        (UNION
                          (UNION (peg.subexprs (tokSymP (gram.validPrefixSym ∘ mlstring.explode)))
                            (LIST_TO_SET [peg.pegsym.empty []]))
                          (LIST_TO_SET [peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty []]))
                        [peg.pegsym.seq
                            (peg.pegsym.seq (pnt gram.nE)
                              (peg.pegsym.seq
                                (peg.pegsym.choice
                                  (peg.pegsym.seq
                                    (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                                      (peg.pegsym.seq (pnt gram.nElist1) (peg.pegsym.empty []) List.append)
                                      List.append)
                                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                                  (peg.pegsym.choice (peg.pegsym.empty [])
                                    (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                                  sumID)
                                (peg.pegsym.empty []) List.append)
                              List.append)
                            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nElist1 l1),
                          peg.pegsym.seq (pnt gram.nE)
                            (peg.pegsym.seq
                              (peg.pegsym.choice
                                (peg.pegsym.seq
                                  (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                                    (peg.pegsym.seq (pnt gram.nElist1) (peg.pegsym.empty []) List.append)
                                    List.append)
                                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                                (peg.pegsym.choice (peg.pegsym.empty [])
                                  (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                                sumID)
                              (peg.pegsym.empty []) List.append)
                            List.append,
                          pnt gram.nE,
                          peg.pegsym.seq
                            (peg.pegsym.choice
                              (peg.pegsym.seq
                                (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                                  (peg.pegsym.seq (pnt gram.nElist1) (peg.pegsym.empty []) List.append)
                                  List.append)
                                (peg.pegsym.empty []) (fun l1 l2 => l1))
                              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) [])
                                sumID)
                              sumID)
                            (peg.pegsym.empty []) List.append,
                          peg.pegsym.choice
                            (peg.pegsym.seq
                              (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                                (peg.pegsym.seq (pnt gram.nElist1) (peg.pegsym.empty []) List.append)
                                List.append)
                              (peg.pegsym.empty []) (fun l1 l2 => l1))
                            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) [])
                              sumID)
                            sumID,
                          peg.pegsym.seq
                            (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                              (peg.pegsym.seq (pnt gram.nElist1) (peg.pegsym.empty []) List.append) List.append)
                            (peg.pegsym.empty []) (fun l1 l2 => l1),
                          peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                            (peg.pegsym.seq (pnt gram.nElist1) (peg.pegsym.empty []) List.append) List.append,
                          peg.tok (Eq tokens.CommaT) mktokLf,
                          peg.pegsym.seq (pnt gram.nElist1) (peg.pegsym.empty []) List.append, pnt gram.nElist1,
                          peg.pegsym.empty [],
                          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) [])
                            sumID,
                          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
                          peg.pegsym.seq
                            (peg.pegsym.seq (pnt gram.nEbase)
                              (peg.pegsym.seq (peg.rpt (pnt gram.nEbase) FLAT) (peg.pegsym.empty [])
                                List.append)
                              List.append)
                            (peg.pegsym.empty [])
                            (fun l l2 =>
                              (match l with
                              | [] => []
                              | h :: t =>
                                [FOLDL (fun a b => mkNd (gram.mkNT gram.nEapp) [a, b])
                                    (mkNd (gram.mkNT gram.nEapp) [h]) t])),
                          peg.pegsym.seq (pnt gram.nEbase)
                            (peg.pegsym.seq (peg.rpt (pnt gram.nEbase) FLAT) (peg.pegsym.empty []) List.append)
                            List.append,
                          pnt gram.nEbase,
                          peg.pegsym.seq (peg.rpt (pnt gram.nEbase) FLAT) (peg.pegsym.empty []) List.append,
                          peg.rpt (pnt gram.nEbase) FLAT, pnt gram.nEbase, peg.pegsym.empty [],
                          peg.pegsym.choice
                            (peg.pegsym.seq (pnt gram.nV) (peg.pegsym.empty [])
                              (fun l1 l2 => bindNT gram.nFQV l1))
                            (peg.pegsym.choice
                              (peg.tok
                                (fun t =>
                                  ∃ x,
                                    (∃ str s, t = tokens.LongidT str s ∧ x = (str, s)) ∧
                                      (fun
                                            | ⟨str, s⟩ =>
                                              HOL.OPTION_GUARD
                                                (s ≠ (mlstring.mlit "") ∧
                                                  (isAlpha (mlstring.strsub s 0) →
                                                    ¬isUpper (mlstring.strsub s 0))))
                                          x =
                                        some ())
                                (bindNT gram.nFQV ∘ mktokLf))
                              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                            sumID,
                          peg.pegsym.seq (pnt gram.nV) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nFQV l1),
                          pnt gram.nV, peg.pegsym.empty [],
                          peg.pegsym.choice
                            (peg.tok
                              (fun t =>
                                ∃ x,
                                  (∃ str s, t = tokens.LongidT str s ∧ x = (str, s)) ∧
                                    (fun
                                          | ⟨str, s⟩ =>
                                            HOL.OPTION_GUARD
                                              (s ≠ (mlstring.mlit "") ∧
                                                (isAlpha (mlstring.strsub s 0) →
                                                  ¬isUpper (mlstring.strsub s 0))))
                                        x =
                                      some ())
                              (bindNT gram.nFQV ∘ mktokLf))
                            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
                          peg.tok
                            (fun t =>
                              ∃ x,
                                (∃ str s, t = tokens.LongidT str s ∧ x = (str, s)) ∧
                                  (fun
                                        | ⟨str, s⟩ =>
                                          HOL.OPTION_GUARD
                                            (s ≠ (mlstring.mlit "") ∧
                                              (isAlpha (mlstring.strsub s 0) → ¬isUpper (mlstring.strsub s 0))))
                                      x =
                                    some ())
                            (bindNT gram.nFQV ∘ mktokLf),
                          peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
                          peg.pegsym.seq (peg.tok tokenUtils.isTyvarT mktokLf) (peg.pegsym.empty [])
                            (fun l1 l2 => bindNT gram.nTyvarN l1),
                          peg.tok tokenUtils.isTyvarT mktokLf, peg.pegsym.empty [],
                          peg.pegsym.choice
                            (peg.tok
                              (fun t =>
                                ∃ s,
                                  t = tokens.AlphaT s ∧
                                    (s ≠ (mlstring.mlit "before") ∧
                                        s ≠ (mlstring.mlit "div") ∧
                                          s ≠ (mlstring.mlit "mod") ∧ s ≠ (mlstring.mlit "o")) ∧
                                      s ≠ (mlstring.mlit "") ∧ ¬isUpper (mlstring.strsub s 0))
                              (bindNT gram.nV ∘ mktokLf))
                            (peg.pegsym.choice
                              (peg.pegsym.seq (tokSymP (gram.validPrefixSym ∘ mlstring.explode))
                                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nV l1))
                              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                            sumID,
                          peg.tok
                            (fun t =>
                              ∃ s,
                                t = tokens.AlphaT s ∧
                                  (s ≠ (mlstring.mlit "before") ∧
                                      s ≠ (mlstring.mlit "div") ∧
                                        s ≠ (mlstring.mlit "mod") ∧ s ≠ (mlstring.mlit "o")) ∧
                                    s ≠ (mlstring.mlit "") ∧ ¬isUpper (mlstring.strsub s 0))
                            (bindNT gram.nV ∘ mktokLf),
                          peg.pegsym.choice
                            (peg.pegsym.seq (tokSymP (gram.validPrefixSym ∘ mlstring.explode))
                              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nV l1))
                            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
                          peg.pegsym.seq (tokSymP (gram.validPrefixSym ∘ mlstring.explode))
                            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nV l1)]))))))
            [peg.pegsym.seq
                (peg.pegsym.choice (peg.tok (Eq tokens.EqualsT) mktokLf)
                  (peg.pegsym.choice (tokSymP (gram.validRelSym ∘ mlstring.explode))
                    (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nRelOps l1),
              peg.pegsym.choice (peg.tok (Eq tokens.EqualsT) mktokLf)
                (peg.pegsym.choice (tokSymP (gram.validRelSym ∘ mlstring.explode))
                  (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                sumID,
              peg.tok (Eq tokens.EqualsT) mktokLf,
              peg.pegsym.choice (tokSymP (gram.validRelSym ∘ mlstring.explode))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID]))
        [pnt gram.nTopLevelDecs,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (pnt gram.nDecl)
                (peg.pegsym.seq (pnt gram.nNonETopLevelDecs) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nNonETopLevelDecs l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nNonETopLevelDecs l1))
              (peg.pegsym.choice
                (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
                  (fun l1 l2 => bindNT gram.nNonETopLevelDecs l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nDecl)
              (peg.pegsym.seq (pnt gram.nNonETopLevelDecs) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nNonETopLevelDecs l1),
          peg.pegsym.seq (pnt gram.nDecl)
            (peg.pegsym.seq (pnt gram.nNonETopLevelDecs) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nDecl, peg.pegsym.seq (pnt gram.nNonETopLevelDecs) (peg.pegsym.empty []) List.append,
          pnt gram.nNonETopLevelDecs, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                (peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nNonETopLevelDecs l1))
            (peg.pegsym.choice
              (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
                (fun l1 l2 => bindNT gram.nNonETopLevelDecs l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
              (peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nNonETopLevelDecs l1),
          peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
            (peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.SemicolonT) mktokLf,
          peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append, pnt gram.nTopLevelDecs,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
              (fun l1 l2 => bindNT gram.nNonETopLevelDecs l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
            (fun l1 l2 => bindNT gram.nNonETopLevelDecs l1),
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (pnt gram.nE)
                (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append) List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTopLevelDecs l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (pnt gram.nDecl)
                  (peg.pegsym.seq (pnt gram.nNonETopLevelDecs) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTopLevelDecs l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTopLevelDecs l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
                    (fun l1 l2 => bindNT gram.nTopLevelDecs l1))
                  (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nE)
              (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                (peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTopLevelDecs l1),
          peg.pegsym.seq (pnt gram.nE)
            (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
              (peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          pnt gram.nE,
          peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
            (peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.SemicolonT) mktokLf,
          peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append, pnt gram.nTopLevelDecs,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (pnt gram.nDecl)
                (peg.pegsym.seq (pnt gram.nNonETopLevelDecs) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTopLevelDecs l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTopLevelDecs l1))
              (peg.pegsym.choice
                (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
                  (fun l1 l2 => bindNT gram.nTopLevelDecs l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nDecl)
              (peg.pegsym.seq (pnt gram.nNonETopLevelDecs) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTopLevelDecs l1),
          peg.pegsym.seq (pnt gram.nDecl)
            (peg.pegsym.seq (pnt gram.nNonETopLevelDecs) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nDecl, peg.pegsym.seq (pnt gram.nNonETopLevelDecs) (peg.pegsym.empty []) List.append,
          pnt gram.nNonETopLevelDecs, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                (peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTopLevelDecs l1))
            (peg.pegsym.choice
              (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
                (fun l1 l2 => bindNT gram.nTopLevelDecs l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
              (peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTopLevelDecs l1),
          peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
            (peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.SemicolonT) mktokLf,
          peg.pegsym.seq (pnt gram.nTopLevelDecs) (peg.pegsym.empty []) List.append, pnt gram.nTopLevelDecs,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
              (fun l1 l2 => bindNT gram.nTopLevelDecs l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
            (fun l1 l2 => bindNT gram.nTopLevelDecs l1),
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.StructureT) mktokLf)
              (peg.pegsym.seq (pnt gram.nStructName)
                (peg.pegsym.seq (pnt gram.nOptionalSignatureAscription)
                  (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                    (peg.pegsym.seq (peg.tok (Eq tokens.StructT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nDecls)
                        (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                        List.append)
                      List.append)
                    List.append)
                  List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nStructure l1),
          peg.pegsym.seq (peg.tok (Eq tokens.StructureT) mktokLf)
            (peg.pegsym.seq (pnt gram.nStructName)
              (peg.pegsym.seq (pnt gram.nOptionalSignatureAscription)
                (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                  (peg.pegsym.seq (peg.tok (Eq tokens.StructT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nDecls)
                      (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                      List.append)
                    List.append)
                  List.append)
                List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.StructureT) mktokLf,
          peg.pegsym.seq (pnt gram.nStructName)
            (peg.pegsym.seq (pnt gram.nOptionalSignatureAscription)
              (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                (peg.pegsym.seq (peg.tok (Eq tokens.StructT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nDecls)
                    (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                    List.append)
                  List.append)
                List.append)
              List.append)
            List.append,
          pnt gram.nStructName,
          peg.pegsym.seq (pnt gram.nOptionalSignatureAscription)
            (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
              (peg.pegsym.seq (peg.tok (Eq tokens.StructT) mktokLf)
                (peg.pegsym.seq (pnt gram.nDecls)
                  (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                  List.append)
                List.append)
              List.append)
            List.append,
          pnt gram.nOptionalSignatureAscription,
          peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
            (peg.pegsym.seq (peg.tok (Eq tokens.StructT) mktokLf)
              (peg.pegsym.seq (pnt gram.nDecls)
                (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.EqualsT) mktokLf,
          peg.pegsym.seq (peg.tok (Eq tokens.StructT) mktokLf)
            (peg.pegsym.seq (pnt gram.nDecls)
              (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          peg.tok (Eq tokens.StructT) mktokLf,
          peg.pegsym.seq (pnt gram.nDecls)
            (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nDecls, peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append,
          peg.tok (Eq tokens.EndT) mktokLf, peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.choice (pnt gram.nStructName)
              (peg.pegsym.choice (peg.tok gram.isLongModidT mktokLf) (peg.pegsym.not (peg.pegsym.empty []) [])
                sumID)
              sumID)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nModPath l1),
          peg.pegsym.choice (pnt gram.nStructName)
            (peg.pegsym.choice (peg.tok gram.isLongModidT mktokLf) (peg.pegsym.not (peg.pegsym.empty []) [])
              sumID)
            sumID,
          pnt gram.nStructName,
          peg.pegsym.choice (peg.tok gram.isLongModidT mktokLf) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.tok gram.isLongModidT mktokLf, peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.tok (fun t => ∃ s, t = tokens.AlphaT s ∧ s ≠ (mlstring.mlit ""))
            (bindNT gram.nStructName ∘ mktokLf),
          peg.pegsym.seq
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.SealT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nSignatureValue) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nOptionalSignatureAscription l1),
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.SealT) mktokLf)
                (peg.pegsym.seq (pnt gram.nSignatureValue) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.SealT) mktokLf)
              (peg.pegsym.seq (pnt gram.nSignatureValue) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (peg.tok (Eq tokens.SealT) mktokLf)
            (peg.pegsym.seq (pnt gram.nSignatureValue) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.SealT) mktokLf,
          peg.pegsym.seq (pnt gram.nSignatureValue) (peg.pegsym.empty []) List.append, pnt gram.nSignatureValue,
          peg.pegsym.empty [],
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.SigT) mktokLf)
              (peg.pegsym.seq (pnt gram.nSpecLineList)
                (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSignatureValue l1),
          peg.pegsym.seq (peg.tok (Eq tokens.SigT) mktokLf)
            (peg.pegsym.seq (pnt gram.nSpecLineList)
              (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          peg.tok (Eq tokens.SigT) mktokLf,
          peg.pegsym.seq (pnt gram.nSpecLineList)
            (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nSpecLineList,
          peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append,
          peg.tok (Eq tokens.EndT) mktokLf, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (pnt gram.nSpecLine)
                (peg.pegsym.seq (pnt gram.nSpecLineList) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLineList l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nSpecLineList) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLineList l1))
              (peg.pegsym.choice
                (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
                  (fun l1 l2 => bindNT gram.nSpecLineList l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nSpecLine)
              (peg.pegsym.seq (pnt gram.nSpecLineList) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLineList l1),
          peg.pegsym.seq (pnt gram.nSpecLine)
            (peg.pegsym.seq (pnt gram.nSpecLineList) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nSpecLine, peg.pegsym.seq (pnt gram.nSpecLineList) (peg.pegsym.empty []) List.append,
          pnt gram.nSpecLineList, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                (peg.pegsym.seq (pnt gram.nSpecLineList) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLineList l1))
            (peg.pegsym.choice
              (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
                (fun l1 l2 => bindNT gram.nSpecLineList l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
              (peg.pegsym.seq (pnt gram.nSpecLineList) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLineList l1),
          peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
            (peg.pegsym.seq (pnt gram.nSpecLineList) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.SemicolonT) mktokLf,
          peg.pegsym.seq (pnt gram.nSpecLineList) (peg.pegsym.empty []) List.append, pnt gram.nSpecLineList,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
              (fun l1 l2 => bindNT gram.nSpecLineList l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
            (fun l1 l2 => bindNT gram.nSpecLineList l1),
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.ValT) mktokLf)
                (peg.pegsym.seq (pnt gram.nV)
                  (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLine l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.TypeT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nTypeName)
                    (peg.pegsym.seq (pnt gram.nOptTypEqn) (peg.pegsym.empty []) List.append) List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLine l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.ExceptionT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nDconstructor) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLine l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq (pnt gram.nTypeDec) (peg.pegsym.empty [])
                    (fun l1 l2 => bindNT gram.nSpecLine l1))
                  (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.ValT) mktokLf)
              (peg.pegsym.seq (pnt gram.nV)
                (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLine l1),
          peg.pegsym.seq (peg.tok (Eq tokens.ValT) mktokLf)
            (peg.pegsym.seq (pnt gram.nV)
              (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.ValT) mktokLf,
          peg.pegsym.seq (pnt gram.nV)
            (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
              (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          pnt gram.nV,
          peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
            (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.ColonT) mktokLf, peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append,
          pnt gram.nType, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.TypeT) mktokLf)
                (peg.pegsym.seq (pnt gram.nTypeName)
                  (peg.pegsym.seq (pnt gram.nOptTypEqn) (peg.pegsym.empty []) List.append) List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLine l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.ExceptionT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nDconstructor) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLine l1))
              (peg.pegsym.choice
                (peg.pegsym.seq (pnt gram.nTypeDec) (peg.pegsym.empty [])
                  (fun l1 l2 => bindNT gram.nSpecLine l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.TypeT) mktokLf)
              (peg.pegsym.seq (pnt gram.nTypeName)
                (peg.pegsym.seq (pnt gram.nOptTypEqn) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLine l1),
          peg.pegsym.seq (peg.tok (Eq tokens.TypeT) mktokLf)
            (peg.pegsym.seq (pnt gram.nTypeName)
              (peg.pegsym.seq (pnt gram.nOptTypEqn) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          peg.tok (Eq tokens.TypeT) mktokLf,
          peg.pegsym.seq (pnt gram.nTypeName)
            (peg.pegsym.seq (pnt gram.nOptTypEqn) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nTypeName, peg.pegsym.seq (pnt gram.nOptTypEqn) (peg.pegsym.empty []) List.append,
          pnt gram.nOptTypEqn, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.ExceptionT) mktokLf)
                (peg.pegsym.seq (pnt gram.nDconstructor) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLine l1))
            (peg.pegsym.choice
              (peg.pegsym.seq (pnt gram.nTypeDec) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLine l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.ExceptionT) mktokLf)
              (peg.pegsym.seq (pnt gram.nDconstructor) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLine l1),
          peg.pegsym.seq (peg.tok (Eq tokens.ExceptionT) mktokLf)
            (peg.pegsym.seq (pnt gram.nDconstructor) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.ExceptionT) mktokLf,
          peg.pegsym.seq (pnt gram.nDconstructor) (peg.pegsym.empty []) List.append, pnt gram.nDconstructor,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (pnt gram.nTypeDec) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLine l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq (pnt gram.nTypeDec) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nSpecLine l1),
          pnt gram.nTypeDec, peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nOptTypEqn l1))
            (peg.pegsym.choice
              (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
                (fun l1 l2 => bindNT gram.nOptTypEqn l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
              (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nOptTypEqn l1),
          peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
            (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.EqualsT) mktokLf,
          peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append, pnt gram.nType,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
              (fun l1 l2 => bindNT gram.nOptTypEqn l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nOptTypEqn l1),
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (pnt gram.nDecl)
                (peg.pegsym.seq (pnt gram.nDecls) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecls l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nDecls) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecls l1))
              (peg.pegsym.choice
                (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
                  (fun l1 l2 => bindNT gram.nDecls l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nDecl)
              (peg.pegsym.seq (pnt gram.nDecls) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecls l1),
          peg.pegsym.seq (pnt gram.nDecl) (peg.pegsym.seq (pnt gram.nDecls) (peg.pegsym.empty []) List.append)
            List.append,
          pnt gram.nDecl, peg.pegsym.seq (pnt gram.nDecls) (peg.pegsym.empty []) List.append, pnt gram.nDecls,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                (peg.pegsym.seq (pnt gram.nDecls) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecls l1))
            (peg.pegsym.choice
              (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecls l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
              (peg.pegsym.seq (pnt gram.nDecls) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecls l1),
          peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
            (peg.pegsym.seq (pnt gram.nDecls) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.SemicolonT) mktokLf,
          peg.pegsym.seq (pnt gram.nDecls) (peg.pegsym.empty []) List.append, pnt gram.nDecls,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecls l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecls l1),
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.TypeT) mktokLf)
              (peg.pegsym.seq (pnt gram.nTypeName)
                (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTypeAbbrevDec l1),
          peg.pegsym.seq (peg.tok (Eq tokens.TypeT) mktokLf)
            (peg.pegsym.seq (pnt gram.nTypeName)
              (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.TypeT) mktokLf,
          peg.pegsym.seq (pnt gram.nTypeName)
            (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
              (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          pnt gram.nTypeName,
          peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
            (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.EqualsT) mktokLf,
          peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append, pnt gram.nType,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.ValT) mktokLf)
                (peg.pegsym.seq (pnt gram.nPattern)
                  (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.FunT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nAndFDecls) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.ExceptionT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nDconstructor) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.LocalT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nDecls)
                        (peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
                          (peg.pegsym.seq (pnt gram.nDecls)
                            (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty [])
                              List.append)
                            List.append)
                          List.append)
                        List.append)
                      List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                  (peg.pegsym.choice
                    (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nTypeDec) (peg.pegsym.empty []) List.append)
                      (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                    (peg.pegsym.choice
                      (peg.pegsym.seq
                        (peg.pegsym.seq (pnt gram.nTypeAbbrevDec) (peg.pegsym.empty []) List.append)
                        (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                      (peg.pegsym.choice
                        (peg.pegsym.seq
                          (peg.pegsym.seq (peg.tok (Eq tokens.OpenT) mktokLf)
                            (peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append) List.append)
                          (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                        (peg.pegsym.choice
                          (peg.pegsym.seq
                            (peg.pegsym.seq (pnt gram.nStructure) (peg.pegsym.empty []) List.append)
                            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                          (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                        sumID)
                      sumID)
                    sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.ValT) mktokLf)
              (peg.pegsym.seq (pnt gram.nPattern)
                (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1),
          peg.pegsym.seq (peg.tok (Eq tokens.ValT) mktokLf)
            (peg.pegsym.seq (pnt gram.nPattern)
              (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.ValT) mktokLf,
          peg.pegsym.seq (pnt gram.nPattern)
            (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
              (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          pnt gram.nPattern,
          peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
            (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.EqualsT) mktokLf, peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append,
          pnt gram.nE, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.FunT) mktokLf)
                (peg.pegsym.seq (pnt gram.nAndFDecls) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.ExceptionT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nDconstructor) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.LocalT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nDecls)
                      (peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nDecls)
                          (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                          List.append)
                        List.append)
                      List.append)
                    List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nTypeDec) (peg.pegsym.empty []) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                  (peg.pegsym.choice
                    (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nTypeAbbrevDec) (peg.pegsym.empty []) List.append)
                      (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                    (peg.pegsym.choice
                      (peg.pegsym.seq
                        (peg.pegsym.seq (peg.tok (Eq tokens.OpenT) mktokLf)
                          (peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append) List.append)
                        (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                      (peg.pegsym.choice
                        (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nStructure) (peg.pegsym.empty []) List.append)
                          (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                        (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                      sumID)
                    sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.FunT) mktokLf)
              (peg.pegsym.seq (pnt gram.nAndFDecls) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1),
          peg.pegsym.seq (peg.tok (Eq tokens.FunT) mktokLf)
            (peg.pegsym.seq (pnt gram.nAndFDecls) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.FunT) mktokLf,
          peg.pegsym.seq (pnt gram.nAndFDecls) (peg.pegsym.empty []) List.append, pnt gram.nAndFDecls,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.ExceptionT) mktokLf)
                (peg.pegsym.seq (pnt gram.nDconstructor) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.LocalT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nDecls)
                    (peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nDecls)
                        (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                        List.append)
                      List.append)
                    List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
              (peg.pegsym.choice
                (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nTypeDec) (peg.pegsym.empty []) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nTypeAbbrevDec) (peg.pegsym.empty []) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                  (peg.pegsym.choice
                    (peg.pegsym.seq
                      (peg.pegsym.seq (peg.tok (Eq tokens.OpenT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append) List.append)
                      (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                    (peg.pegsym.choice
                      (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nStructure) (peg.pegsym.empty []) List.append)
                        (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                      (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                    sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.ExceptionT) mktokLf)
              (peg.pegsym.seq (pnt gram.nDconstructor) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1),
          peg.pegsym.seq (peg.tok (Eq tokens.ExceptionT) mktokLf)
            (peg.pegsym.seq (pnt gram.nDconstructor) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.ExceptionT) mktokLf,
          peg.pegsym.seq (pnt gram.nDconstructor) (peg.pegsym.empty []) List.append, pnt gram.nDconstructor,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.LocalT) mktokLf)
                (peg.pegsym.seq (pnt gram.nDecls)
                  (peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nDecls)
                      (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                      List.append)
                    List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
            (peg.pegsym.choice
              (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nTypeDec) (peg.pegsym.empty []) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
              (peg.pegsym.choice
                (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nTypeAbbrevDec) (peg.pegsym.empty []) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.OpenT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                  (peg.pegsym.choice
                    (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nStructure) (peg.pegsym.empty []) List.append)
                      (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                    (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.LocalT) mktokLf)
              (peg.pegsym.seq (pnt gram.nDecls)
                (peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nDecls)
                    (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                    List.append)
                  List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1),
          peg.pegsym.seq (peg.tok (Eq tokens.LocalT) mktokLf)
            (peg.pegsym.seq (pnt gram.nDecls)
              (peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
                (peg.pegsym.seq (pnt gram.nDecls)
                  (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                  List.append)
                List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.LocalT) mktokLf,
          peg.pegsym.seq (pnt gram.nDecls)
            (peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
              (peg.pegsym.seq (pnt gram.nDecls)
                (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                List.append)
              List.append)
            List.append,
          pnt gram.nDecls,
          peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
            (peg.pegsym.seq (pnt gram.nDecls)
              (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          peg.tok (Eq tokens.InT) mktokLf,
          peg.pegsym.seq (pnt gram.nDecls)
            (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nDecls, peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append,
          peg.tok (Eq tokens.EndT) mktokLf, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nTypeDec) (peg.pegsym.empty []) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
            (peg.pegsym.choice
              (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nTypeAbbrevDec) (peg.pegsym.empty []) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.OpenT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nStructure) (peg.pegsym.empty []) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                  (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq (peg.pegsym.seq (pnt gram.nTypeDec) (peg.pegsym.empty []) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1),
          peg.pegsym.seq (pnt gram.nTypeDec) (peg.pegsym.empty []) List.append, pnt gram.nTypeDec,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nTypeAbbrevDec) (peg.pegsym.empty []) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.OpenT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
              (peg.pegsym.choice
                (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nStructure) (peg.pegsym.empty []) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.pegsym.seq (peg.pegsym.seq (pnt gram.nTypeAbbrevDec) (peg.pegsym.empty []) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1),
          peg.pegsym.seq (pnt gram.nTypeAbbrevDec) (peg.pegsym.empty []) List.append, pnt gram.nTypeAbbrevDec,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.OpenT) mktokLf)
                (peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
            (peg.pegsym.choice
              (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nStructure) (peg.pegsym.empty []) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.OpenT) mktokLf)
              (peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1),
          peg.pegsym.seq (peg.tok (Eq tokens.OpenT) mktokLf)
            (peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.OpenT) mktokLf,
          peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append, pnt gram.nModPath,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (peg.pegsym.seq (pnt gram.nStructure) (peg.pegsym.empty []) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq (peg.pegsym.seq (pnt gram.nStructure) (peg.pegsym.empty []) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDecl l1),
          peg.pegsym.seq (pnt gram.nStructure) (peg.pegsym.empty []) List.append, pnt gram.nStructure,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (pnt gram.nLetDec)
                (peg.pegsym.seq (pnt gram.nLetDecs) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDecs l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nLetDecs) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDecs l1))
              (peg.pegsym.choice
                (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
                  (fun l1 l2 => bindNT gram.nLetDecs l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nLetDec)
              (peg.pegsym.seq (pnt gram.nLetDecs) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDecs l1),
          peg.pegsym.seq (pnt gram.nLetDec)
            (peg.pegsym.seq (pnt gram.nLetDecs) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nLetDec, peg.pegsym.seq (pnt gram.nLetDecs) (peg.pegsym.empty []) List.append,
          pnt gram.nLetDecs, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                (peg.pegsym.seq (pnt gram.nLetDecs) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDecs l1))
            (peg.pegsym.choice
              (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
                (fun l1 l2 => bindNT gram.nLetDecs l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
              (peg.pegsym.seq (pnt gram.nLetDecs) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDecs l1),
          peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
            (peg.pegsym.seq (pnt gram.nLetDecs) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.SemicolonT) mktokLf,
          peg.pegsym.seq (pnt gram.nLetDecs) (peg.pegsym.empty []) List.append, pnt gram.nLetDecs,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDecs l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDecs l1),
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.ValT) mktokLf)
                (peg.pegsym.seq (pnt gram.nPattern)
                  (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDec l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.FunT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nAndFDecls) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDec l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.OpenT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDec l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.ValT) mktokLf)
              (peg.pegsym.seq (pnt gram.nPattern)
                (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDec l1),
          peg.pegsym.seq (peg.tok (Eq tokens.ValT) mktokLf)
            (peg.pegsym.seq (pnt gram.nPattern)
              (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.ValT) mktokLf,
          peg.pegsym.seq (pnt gram.nPattern)
            (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
              (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          pnt gram.nPattern,
          peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
            (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.EqualsT) mktokLf, peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append,
          pnt gram.nE, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.FunT) mktokLf)
                (peg.pegsym.seq (pnt gram.nAndFDecls) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDec l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.OpenT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDec l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.FunT) mktokLf)
              (peg.pegsym.seq (pnt gram.nAndFDecls) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDec l1),
          peg.pegsym.seq (peg.tok (Eq tokens.FunT) mktokLf)
            (peg.pegsym.seq (pnt gram.nAndFDecls) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.FunT) mktokLf,
          peg.pegsym.seq (pnt gram.nAndFDecls) (peg.pegsym.empty []) List.append, pnt gram.nAndFDecls,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.OpenT) mktokLf)
                (peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDec l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.OpenT) mktokLf)
              (peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nLetDec l1),
          peg.pegsym.seq (peg.tok (Eq tokens.OpenT) mktokLf)
            (peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.OpenT) mktokLf,
          peg.pegsym.seq (pnt gram.nModPath) (peg.pegsym.empty []) List.append, pnt gram.nModPath,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
                (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPtuple l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nPatternList)
                    (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                    List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPtuple l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
              (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPtuple l1),
          peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
            (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.LparT) mktokLf,
          peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append,
          peg.tok (Eq tokens.RparT) mktokLf, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
                (peg.pegsym.seq (pnt gram.nPatternList)
                  (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPtuple l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
              (peg.pegsym.seq (pnt gram.nPatternList)
                (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPtuple l1),
          peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
            (peg.pegsym.seq (pnt gram.nPatternList)
              (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.LparT) mktokLf,
          peg.pegsym.seq (pnt gram.nPatternList)
            (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nPatternList,
          peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append,
          peg.tok (Eq tokens.RparT) mktokLf, peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [],
          peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nPattern)
              (peg.pegsym.seq
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nPatternList) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                  (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                (peg.pegsym.empty []) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPatternList l1),
          peg.pegsym.seq (pnt gram.nPattern)
            (peg.pegsym.seq
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nPatternList) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
              (peg.pegsym.empty []) List.append)
            List.append,
          pnt gram.nPattern,
          peg.pegsym.seq
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nPatternList) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.empty []) List.append,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                (peg.pegsym.seq (pnt gram.nPatternList) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
              (peg.pegsym.seq (pnt gram.nPatternList) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
            (peg.pegsym.seq (pnt gram.nPatternList) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.CommaT) mktokLf,
          peg.pegsym.seq (pnt gram.nPatternList) (peg.pegsym.empty []) List.append, pnt gram.nPatternList,
          peg.pegsym.empty [],
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nPas)
              (peg.pegsym.seq
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                  (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                (peg.pegsym.empty []) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPattern l1),
          peg.pegsym.seq (pnt gram.nPas)
            (peg.pegsym.seq
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
              (peg.pegsym.empty []) List.append)
            List.append,
          pnt gram.nPas,
          peg.pegsym.seq
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.empty []) List.append,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
              (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
            (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.ColonT) mktokLf, peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append,
          pnt gram.nType, peg.pegsym.empty [],
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (pnt gram.nV)
                    (peg.pegsym.seq (peg.tok (Eq tokens.AsT) mktokLf) (peg.pegsym.empty []) List.append)
                    List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
              (peg.pegsym.seq (pnt gram.nPcons) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPas l1),
          peg.pegsym.seq
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (pnt gram.nV)
                  (peg.pegsym.seq (peg.tok (Eq tokens.AsT) mktokLf) (peg.pegsym.empty []) List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.seq (pnt gram.nPcons) (peg.pegsym.empty []) List.append) List.append,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (pnt gram.nV)
                (peg.pegsym.seq (peg.tok (Eq tokens.AsT) mktokLf) (peg.pegsym.empty []) List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nV)
              (peg.pegsym.seq (peg.tok (Eq tokens.AsT) mktokLf) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (pnt gram.nV)
            (peg.pegsym.seq (peg.tok (Eq tokens.AsT) mktokLf) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nV, peg.pegsym.seq (peg.tok (Eq tokens.AsT) mktokLf) (peg.pegsym.empty []) List.append,
          peg.tok (Eq tokens.AsT) mktokLf, peg.pegsym.empty [],
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq (pnt gram.nPcons) (peg.pegsym.empty []) List.append, pnt gram.nPcons,
          peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nPapp)
              (peg.pegsym.seq
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq (tokens.SymbolT (mlstring.mlit "::"))) mktokLf)
                      (peg.pegsym.seq (pnt gram.nPcons) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                  (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                (peg.pegsym.empty []) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPcons l1),
          peg.pegsym.seq (pnt gram.nPapp)
            (peg.pegsym.seq
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq (tokens.SymbolT (mlstring.mlit "::"))) mktokLf)
                    (peg.pegsym.seq (pnt gram.nPcons) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
              (peg.pegsym.empty []) List.append)
            List.append,
          pnt gram.nPapp,
          peg.pegsym.seq
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq (tokens.SymbolT (mlstring.mlit "::"))) mktokLf)
                  (peg.pegsym.seq (pnt gram.nPcons) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.empty []) List.append,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq (tokens.SymbolT (mlstring.mlit "::"))) mktokLf)
                (peg.pegsym.seq (pnt gram.nPcons) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq (tokens.SymbolT (mlstring.mlit "::"))) mktokLf)
              (peg.pegsym.seq (pnt gram.nPcons) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (peg.tok (Eq (tokens.SymbolT (mlstring.mlit "::"))) mktokLf)
            (peg.pegsym.seq (pnt gram.nPcons) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq (tokens.SymbolT (mlstring.mlit "::"))) mktokLf,
          peg.pegsym.seq (pnt gram.nPcons) (peg.pegsym.empty []) List.append, pnt gram.nPcons,
          peg.pegsym.empty [],
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (pnt gram.nConstructorName)
                (peg.pegsym.seq (peg.rpt (pnt gram.nPbase) FLAT) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty [])
              (fun pts l2 =>
                (if LENGTH pts = 1 then bindNT gram.nPapp (bindNT gram.nPbase pts)
                else
                  (match pts with
                  | [] => []
                  | [c] => []
                  | c :: v6 :: v7 => ptPapply pts))))
            (peg.pegsym.choice
              (peg.pegsym.seq (pnt gram.nPbase) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPapp l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nConstructorName)
              (peg.pegsym.seq (peg.rpt (pnt gram.nPbase) FLAT) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty [])
            (fun pts l2 =>
              (if LENGTH pts = 1 then bindNT gram.nPapp (bindNT gram.nPbase pts)
              else
                (match pts with
                | [] => []
                | [c] => []
                | c :: v6 :: v7 => ptPapply pts))),
          peg.pegsym.seq (pnt gram.nConstructorName)
            (peg.pegsym.seq (peg.rpt (pnt gram.nPbase) FLAT) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nConstructorName,
          peg.pegsym.seq (peg.rpt (pnt gram.nPbase) FLAT) (peg.pegsym.empty []) List.append,
          peg.rpt (pnt gram.nPbase) FLAT, pnt gram.nPbase, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (pnt gram.nPbase) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPapp l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq (pnt gram.nPbase) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPapp l1),
          pnt gram.nPbase, peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.choice (pnt gram.nV)
              (peg.pegsym.choice (pnt gram.nConstructorName)
                (peg.pegsym.choice (peg.tok tokenUtils.isInt mktokLf)
                  (peg.pegsym.choice (peg.tok tokenUtils.isString mktokLf)
                    (peg.pegsym.choice (peg.tok tokenUtils.isCharT mktokLf)
                      (peg.pegsym.choice (pnt gram.nPtuple)
                        (peg.pegsym.choice (peg.tok (Eq tokens.UnderbarT) mktokLf)
                          (peg.pegsym.choice
                            (peg.pegsym.seq
                              (peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
                                (peg.pegsym.seq
                                  (peg.pegsym.choice (pnt gram.nPatternList)
                                    (peg.pegsym.choice (peg.pegsym.empty [])
                                      (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                                    sumID)
                                  (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty [])
                                    List.append)
                                  List.append)
                                List.append)
                              (peg.pegsym.empty []) (fun l1 l2 => l1))
                            (peg.pegsym.choice
                              (peg.pegsym.seq
                                (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                                  (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append)
                                  List.append)
                                (peg.pegsym.empty []) (fun l1 l2 => l1))
                              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                            sumID)
                          sumID)
                        sumID)
                      sumID)
                    sumID)
                  sumID)
                sumID)
              sumID)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPbase l1),
          peg.pegsym.choice (pnt gram.nV)
            (peg.pegsym.choice (pnt gram.nConstructorName)
              (peg.pegsym.choice (peg.tok tokenUtils.isInt mktokLf)
                (peg.pegsym.choice (peg.tok tokenUtils.isString mktokLf)
                  (peg.pegsym.choice (peg.tok tokenUtils.isCharT mktokLf)
                    (peg.pegsym.choice (pnt gram.nPtuple)
                      (peg.pegsym.choice (peg.tok (Eq tokens.UnderbarT) mktokLf)
                        (peg.pegsym.choice
                          (peg.pegsym.seq
                            (peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
                              (peg.pegsym.seq
                                (peg.pegsym.choice (pnt gram.nPatternList)
                                  (peg.pegsym.choice (peg.pegsym.empty [])
                                    (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                                  sumID)
                                (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty [])
                                  List.append)
                                List.append)
                              List.append)
                            (peg.pegsym.empty []) (fun l1 l2 => l1))
                          (peg.pegsym.choice
                            (peg.pegsym.seq
                              (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                                (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
                              (peg.pegsym.empty []) (fun l1 l2 => l1))
                            (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                          sumID)
                        sumID)
                      sumID)
                    sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          pnt gram.nV,
          peg.pegsym.choice (pnt gram.nConstructorName)
            (peg.pegsym.choice (peg.tok tokenUtils.isInt mktokLf)
              (peg.pegsym.choice (peg.tok tokenUtils.isString mktokLf)
                (peg.pegsym.choice (peg.tok tokenUtils.isCharT mktokLf)
                  (peg.pegsym.choice (pnt gram.nPtuple)
                    (peg.pegsym.choice (peg.tok (Eq tokens.UnderbarT) mktokLf)
                      (peg.pegsym.choice
                        (peg.pegsym.seq
                          (peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
                            (peg.pegsym.seq
                              (peg.pegsym.choice (pnt gram.nPatternList)
                                (peg.pegsym.choice (peg.pegsym.empty [])
                                  (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                                sumID)
                              (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty [])
                                List.append)
                              List.append)
                            List.append)
                          (peg.pegsym.empty []) (fun l1 l2 => l1))
                        (peg.pegsym.choice
                          (peg.pegsym.seq
                            (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                              (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
                            (peg.pegsym.empty []) (fun l1 l2 => l1))
                          (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                        sumID)
                      sumID)
                    sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          pnt gram.nConstructorName,
          peg.pegsym.choice (peg.tok tokenUtils.isInt mktokLf)
            (peg.pegsym.choice (peg.tok tokenUtils.isString mktokLf)
              (peg.pegsym.choice (peg.tok tokenUtils.isCharT mktokLf)
                (peg.pegsym.choice (pnt gram.nPtuple)
                  (peg.pegsym.choice (peg.tok (Eq tokens.UnderbarT) mktokLf)
                    (peg.pegsym.choice
                      (peg.pegsym.seq
                        (peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
                          (peg.pegsym.seq
                            (peg.pegsym.choice (pnt gram.nPatternList)
                              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) [])
                                sumID)
                              sumID)
                            (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty [])
                              List.append)
                            List.append)
                          List.append)
                        (peg.pegsym.empty []) (fun l1 l2 => l1))
                      (peg.pegsym.choice
                        (peg.pegsym.seq
                          (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                            (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
                          (peg.pegsym.empty []) (fun l1 l2 => l1))
                        (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                      sumID)
                    sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          peg.tok tokenUtils.isInt mktokLf,
          peg.pegsym.choice (peg.tok tokenUtils.isString mktokLf)
            (peg.pegsym.choice (peg.tok tokenUtils.isCharT mktokLf)
              (peg.pegsym.choice (pnt gram.nPtuple)
                (peg.pegsym.choice (peg.tok (Eq tokens.UnderbarT) mktokLf)
                  (peg.pegsym.choice
                    (peg.pegsym.seq
                      (peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
                        (peg.pegsym.seq
                          (peg.pegsym.choice (pnt gram.nPatternList)
                            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) [])
                              sumID)
                            sumID)
                          (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty [])
                            List.append)
                          List.append)
                        List.append)
                      (peg.pegsym.empty []) (fun l1 l2 => l1))
                    (peg.pegsym.choice
                      (peg.pegsym.seq
                        (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                          (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
                        (peg.pegsym.empty []) (fun l1 l2 => l1))
                      (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                    sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          peg.tok tokenUtils.isString mktokLf,
          peg.pegsym.choice (peg.tok tokenUtils.isCharT mktokLf)
            (peg.pegsym.choice (pnt gram.nPtuple)
              (peg.pegsym.choice (peg.tok (Eq tokens.UnderbarT) mktokLf)
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
                      (peg.pegsym.seq
                        (peg.pegsym.choice (pnt gram.nPatternList)
                          (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) [])
                            sumID)
                          sumID)
                        (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append)
                        List.append)
                      List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                  (peg.pegsym.choice
                    (peg.pegsym.seq
                      (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
                      (peg.pegsym.empty []) (fun l1 l2 => l1))
                    (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          peg.tok tokenUtils.isCharT mktokLf,
          peg.pegsym.choice (pnt gram.nPtuple)
            (peg.pegsym.choice (peg.tok (Eq tokens.UnderbarT) mktokLf)
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
                    (peg.pegsym.seq
                      (peg.pegsym.choice (pnt gram.nPatternList)
                        (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) [])
                          sumID)
                        sumID)
                      (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append)
                      List.append)
                    List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                  (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                sumID)
              sumID)
            sumID,
          pnt gram.nPtuple,
          peg.pegsym.choice (peg.tok (Eq tokens.UnderbarT) mktokLf)
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
                  (peg.pegsym.seq
                    (peg.pegsym.choice (pnt gram.nPatternList)
                      (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                      sumID)
                    (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append)
                    List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.tok (Eq tokens.UnderbarT) mktokLf,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
                (peg.pegsym.seq
                  (peg.pegsym.choice (pnt gram.nPatternList)
                    (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                    sumID)
                  (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
              (peg.pegsym.seq
                (peg.pegsym.choice (pnt gram.nPatternList)
                  (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
            (peg.pegsym.seq
              (peg.pegsym.choice (pnt gram.nPatternList)
                (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
              (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.LbrackT) mktokLf,
          peg.pegsym.seq
            (peg.pegsym.choice (pnt gram.nPatternList)
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append)
            List.append,
          peg.pegsym.choice (pnt gram.nPatternList)
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          pnt gram.nPatternList,
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append,
          peg.tok (Eq tokens.RbrackT) mktokLf, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
              (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
            (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.OpT) mktokLf, peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append,
          pnt gram.nOpID, peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (pnt gram.nUQConstructorName) (peg.pegsym.empty [])
              (fun l1 l2 => bindNT gram.nConstructorName l1))
            (peg.pegsym.choice
              (peg.tok
                (fun t =>
                  ∃ x,
                    (∃ str s, t = tokens.LongidT str s ∧ x = (str, s)) ∧
                      (fun
                            | ⟨str, s⟩ =>
                              HOL.OPTION_GUARD
                                (s ≠ (mlstring.mlit "") ∧
                                  isAlpha (mlstring.strsub s 0) ∧ isUpper (mlstring.strsub s 0)))
                          x =
                        some ())
                (bindNT gram.nConstructorName ∘ mktokLf))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq (pnt gram.nUQConstructorName) (peg.pegsym.empty [])
            (fun l1 l2 => bindNT gram.nConstructorName l1),
          pnt gram.nUQConstructorName, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.tok
              (fun t =>
                ∃ x,
                  (∃ str s, t = tokens.LongidT str s ∧ x = (str, s)) ∧
                    (fun
                          | ⟨str, s⟩ =>
                            HOL.OPTION_GUARD
                              (s ≠ (mlstring.mlit "") ∧
                                isAlpha (mlstring.strsub s 0) ∧ isUpper (mlstring.strsub s 0)))
                        x =
                      some ())
              (bindNT gram.nConstructorName ∘ mktokLf))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.tok
            (fun t =>
              ∃ x,
                (∃ str s, t = tokens.LongidT str s ∧ x = (str, s)) ∧
                  (fun
                        | ⟨str, s⟩ =>
                          HOL.OPTION_GUARD
                            (s ≠ (mlstring.mlit "") ∧
                              isAlpha (mlstring.strsub s 0) ∧ isUpper (mlstring.strsub s 0)))
                      x =
                    some ())
            (bindNT gram.nConstructorName ∘ mktokLf),
          peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.tok (fun t => ∃ s, t = tokens.AlphaT s ∧ s ≠ (mlstring.mlit "") ∧ isUpper (mlstring.strsub s 0))
            (bindNT gram.nUQConstructorName ∘ mktokLf),
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nUQConstructorName)
              (peg.pegsym.seq (pnt gram.nTbaseList) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDconstructor l1),
          peg.pegsym.seq (pnt gram.nUQConstructorName)
            (peg.pegsym.seq (pnt gram.nTbaseList) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nUQConstructorName, peg.pegsym.seq (pnt gram.nTbaseList) (peg.pegsym.empty []) List.append,
          pnt gram.nTbaseList, peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nTypeName)
              (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                (peg.pegsym.seq
                  (peg.pegsym.seq (pnt gram.nDconstructor)
                    (peg.rpt
                      (peg.pegsym.seq (peg.tok (Eq tokens.BarT) mktokLf) (pnt gram.nDconstructor) List.append)
                      FLAT)
                    (fun a b =>
                      (match a with
                      | [] => []
                      | h :: v1 =>
                        [mk_linfix (gram.mkNT gram.nDtypeCons) (mkNd (gram.mkNT gram.nDtypeCons) [h]) b])))
                  (peg.pegsym.empty []) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nDtypeDecl l1),
          peg.pegsym.seq (pnt gram.nTypeName)
            (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
              (peg.pegsym.seq
                (peg.pegsym.seq (pnt gram.nDconstructor)
                  (peg.rpt
                    (peg.pegsym.seq (peg.tok (Eq tokens.BarT) mktokLf) (pnt gram.nDconstructor) List.append)
                    FLAT)
                  (fun a b =>
                    (match a with
                    | [] => []
                    | h :: v1 =>
                      [mk_linfix (gram.mkNT gram.nDtypeCons) (mkNd (gram.mkNT gram.nDtypeCons) [h]) b])))
                (peg.pegsym.empty []) List.append)
              List.append)
            List.append,
          pnt gram.nTypeName,
          peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
            (peg.pegsym.seq
              (peg.pegsym.seq (pnt gram.nDconstructor)
                (peg.rpt
                  (peg.pegsym.seq (peg.tok (Eq tokens.BarT) mktokLf) (pnt gram.nDconstructor) List.append) FLAT)
                (fun a b =>
                  (match a with
                  | [] => []
                  | h :: v1 =>
                    [mk_linfix (gram.mkNT gram.nDtypeCons) (mkNd (gram.mkNT gram.nDtypeCons) [h]) b])))
              (peg.pegsym.empty []) List.append)
            List.append,
          peg.tok (Eq tokens.EqualsT) mktokLf,
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nDconstructor)
              (peg.rpt (peg.pegsym.seq (peg.tok (Eq tokens.BarT) mktokLf) (pnt gram.nDconstructor) List.append)
                FLAT)
              (fun a b =>
                (match a with
                | [] => []
                | h :: v1 => [mk_linfix (gram.mkNT gram.nDtypeCons) (mkNd (gram.mkNT gram.nDtypeCons) [h]) b])))
            (peg.pegsym.empty []) List.append,
          peg.pegsym.seq (pnt gram.nDconstructor)
            (peg.rpt (peg.pegsym.seq (peg.tok (Eq tokens.BarT) mktokLf) (pnt gram.nDconstructor) List.append)
              FLAT)
            (fun a b =>
              (match a with
              | [] => []
              | h :: v1 => [mk_linfix (gram.mkNT gram.nDtypeCons) (mkNd (gram.mkNT gram.nDtypeCons) [h]) b])),
          pnt gram.nDconstructor,
          peg.rpt (peg.pegsym.seq (peg.tok (Eq tokens.BarT) mktokLf) (pnt gram.nDconstructor) List.append) FLAT,
          peg.pegsym.seq (peg.tok (Eq tokens.BarT) mktokLf) (pnt gram.nDconstructor) List.append,
          peg.tok (Eq tokens.BarT) mktokLf, pnt gram.nDconstructor, peg.pegsym.empty [],
          peg.pegsym.seq (peg.tok (Eq tokens.DatatypeT) mktokLf)
            (peg.pegsym.seq (pnt gram.nDtypeDecl)
              (peg.rpt (peg.pegsym.seq (peg.tok (Eq tokens.AndT) mktokLf) (pnt gram.nDtypeDecl) List.append)
                FLAT)
              (fun a b =>
                (match a with
                | [] => []
                | h :: v1 =>
                  [mk_linfix (gram.mkNT gram.nDtypeDecls) (mkNd (gram.mkNT gram.nDtypeDecls) [h]) b])))
            (fun l1 l2 => bindNT gram.nTypeDec (l1 ++ l2)),
          peg.tok (Eq tokens.DatatypeT) mktokLf,
          peg.pegsym.seq (pnt gram.nDtypeDecl)
            (peg.rpt (peg.pegsym.seq (peg.tok (Eq tokens.AndT) mktokLf) (pnt gram.nDtypeDecl) List.append) FLAT)
            (fun a b =>
              (match a with
              | [] => []
              | h :: v1 => [mk_linfix (gram.mkNT gram.nDtypeDecls) (mkNd (gram.mkNT gram.nDtypeDecls) [h]) b])),
          pnt gram.nDtypeDecl,
          peg.rpt (peg.pegsym.seq (peg.tok (Eq tokens.AndT) mktokLf) (pnt gram.nDtypeDecl) List.append) FLAT,
          peg.pegsym.seq (peg.tok (Eq tokens.AndT) mktokLf) (pnt gram.nDtypeDecl) List.append,
          peg.tok (Eq tokens.AndT) mktokLf, pnt gram.nDtypeDecl,
          peg.pegsym.seq (pnt gram.nTyvarN)
            (peg.rpt (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf) (pnt gram.nTyvarN) List.append) FLAT)
            (fun a b =>
              (match a with
              | [] => []
              | h :: v1 => [mk_linfix (gram.mkNT gram.nTyVarList) (mkNd (gram.mkNT gram.nTyVarList) [h]) b])),
          pnt gram.nTyvarN,
          peg.rpt (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf) (pnt gram.nTyvarN) List.append) FLAT,
          peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf) (pnt gram.nTyvarN) List.append,
          peg.tok (Eq tokens.CommaT) mktokLf, pnt gram.nTyvarN,
          peg.pegsym.choice
            (peg.pegsym.seq (pnt gram.nUQTyOp) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTypeName l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nTyVarList)
                    (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nUQTyOp) (peg.pegsym.empty []) List.append) List.append)
                    List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTypeName l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok tokenUtils.isTyvarT mktokLf)
                    (peg.pegsym.seq (pnt gram.nUQTyOp) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTypeName l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.pegsym.seq (pnt gram.nUQTyOp) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTypeName l1),
          pnt gram.nUQTyOp, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
                (peg.pegsym.seq (pnt gram.nTyVarList)
                  (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nUQTyOp) (peg.pegsym.empty []) List.append) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTypeName l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok tokenUtils.isTyvarT mktokLf)
                  (peg.pegsym.seq (pnt gram.nUQTyOp) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTypeName l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
              (peg.pegsym.seq (pnt gram.nTyVarList)
                (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nUQTyOp) (peg.pegsym.empty []) List.append) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTypeName l1),
          peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
            (peg.pegsym.seq (pnt gram.nTyVarList)
              (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf)
                (peg.pegsym.seq (pnt gram.nUQTyOp) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.LparT) mktokLf,
          peg.pegsym.seq (pnt gram.nTyVarList)
            (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf)
              (peg.pegsym.seq (pnt gram.nUQTyOp) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          pnt gram.nTyVarList,
          peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf)
            (peg.pegsym.seq (pnt gram.nUQTyOp) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.RparT) mktokLf,
          peg.pegsym.seq (pnt gram.nUQTyOp) (peg.pegsym.empty []) List.append, pnt gram.nUQTyOp,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok tokenUtils.isTyvarT mktokLf)
                (peg.pegsym.seq (pnt gram.nUQTyOp) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTypeName l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok tokenUtils.isTyvarT mktokLf)
              (peg.pegsym.seq (pnt gram.nUQTyOp) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTypeName l1),
          peg.pegsym.seq (peg.tok tokenUtils.isTyvarT mktokLf)
            (peg.pegsym.seq (pnt gram.nUQTyOp) (peg.pegsym.empty []) List.append) List.append,
          peg.tok tokenUtils.isTyvarT mktokLf,
          peg.pegsym.seq (pnt gram.nUQTyOp) (peg.pegsym.empty []) List.append, pnt gram.nUQTyOp,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nDType)
              (peg.pegsym.seq
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.StarT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nPType) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                  (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                (peg.pegsym.empty []) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPType l1),
          peg.pegsym.seq (pnt gram.nDType)
            (peg.pegsym.seq
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.StarT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nPType) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
              (peg.pegsym.empty []) List.append)
            List.append,
          pnt gram.nDType,
          peg.pegsym.seq
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.StarT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nPType) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.empty []) List.append,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.StarT) mktokLf)
                (peg.pegsym.seq (pnt gram.nPType) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.StarT) mktokLf)
              (peg.pegsym.seq (pnt gram.nPType) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (peg.tok (Eq tokens.StarT) mktokLf)
            (peg.pegsym.seq (pnt gram.nPType) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.StarT) mktokLf, peg.pegsym.seq (pnt gram.nPType) (peg.pegsym.empty []) List.append,
          pnt gram.nPType, peg.pegsym.empty [],
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq (peg.tok tokenUtils.isAlphaSym mktokLf) (peg.pegsym.empty [])
            (fun l1 l2 => bindNT gram.nUQTyOp l1),
          peg.tok tokenUtils.isAlphaSym mktokLf, peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.choice (pnt gram.nUQTyOp)
              (peg.pegsym.choice (peg.tok tokenUtils.isLongidT mktokLf)
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTyOp l1),
          peg.pegsym.choice (pnt gram.nUQTyOp)
            (peg.pegsym.choice (peg.tok tokenUtils.isLongidT mktokLf) (peg.pegsym.not (peg.pegsym.empty []) [])
              sumID)
            sumID,
          pnt gram.nUQTyOp,
          peg.pegsym.choice (peg.tok tokenUtils.isLongidT mktokLf) (peg.pegsym.not (peg.pegsym.empty []) [])
            sumID,
          peg.tok tokenUtils.isLongidT mktokLf, peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (pnt gram.nPTbase)
                  (peg.pegsym.seq (pnt gram.nTbaseList) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTbaseList l1),
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (pnt gram.nPTbase)
                (peg.pegsym.seq (pnt gram.nTbaseList) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nPTbase)
              (peg.pegsym.seq (pnt gram.nTbaseList) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (pnt gram.nPTbase)
            (peg.pegsym.seq (pnt gram.nTbaseList) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nPTbase, peg.pegsym.seq (pnt gram.nTbaseList) (peg.pegsym.empty []) List.append,
          pnt gram.nTbaseList, peg.pegsym.empty [],
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nType)
              (peg.pegsym.seq
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nTypeList1) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                  (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                (peg.pegsym.empty []) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTypeList1 l1),
          peg.pegsym.seq (pnt gram.nType)
            (peg.pegsym.seq
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nTypeList1) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
              (peg.pegsym.empty []) List.append)
            List.append,
          pnt gram.nType,
          peg.pegsym.seq
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nTypeList1) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.empty []) List.append,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                (peg.pegsym.seq (pnt gram.nTypeList1) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
              (peg.pegsym.seq (pnt gram.nTypeList1) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
            (peg.pegsym.seq (pnt gram.nTypeList1) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.CommaT) mktokLf,
          peg.pegsym.seq (pnt gram.nTypeList1) (peg.pegsym.empty []) List.append, pnt gram.nTypeList1,
          peg.pegsym.empty [],
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nType)
              (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                (peg.pegsym.seq (pnt gram.nTypeList1) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTypeList2 l1),
          peg.pegsym.seq (pnt gram.nType)
            (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
              (peg.pegsym.seq (pnt gram.nTypeList1) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          pnt gram.nType,
          peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
            (peg.pegsym.seq (pnt gram.nTypeList1) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.CommaT) mktokLf,
          peg.pegsym.seq (pnt gram.nTypeList1) (peg.pegsym.empty []) List.append, pnt gram.nTypeList1,
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
                (peg.pegsym.seq (pnt gram.nType)
                  (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPTbase l1))
            (peg.pegsym.choice (peg.tok tokenUtils.isTyvarT (bindNT gram.nPTbase ∘ mktokLf))
              (peg.pegsym.choice
                (peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPTbase l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
              (peg.pegsym.seq (pnt gram.nType)
                (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPTbase l1),
          peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
            (peg.pegsym.seq (pnt gram.nType)
              (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.LparT) mktokLf,
          peg.pegsym.seq (pnt gram.nType)
            (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nType, peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append,
          peg.tok (Eq tokens.RparT) mktokLf, peg.pegsym.empty [],
          peg.pegsym.choice (peg.tok tokenUtils.isTyvarT (bindNT gram.nPTbase ∘ mktokLf))
            (peg.pegsym.choice
              (peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPTbase l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.tok tokenUtils.isTyvarT (bindNT gram.nPTbase ∘ mktokLf),
          peg.pegsym.choice
            (peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPTbase l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPTbase l1),
          pnt gram.nTyOp, peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
                (peg.pegsym.seq (pnt gram.nType)
                  (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTbase l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nTypeList2)
                    (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) List.append) List.append)
                    List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTbase l1))
              (peg.pegsym.choice (peg.tok tokenUtils.isTyvarT (bindNT gram.nTbase ∘ mktokLf))
                (peg.pegsym.choice
                  (peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTbase l1))
                  (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
              (peg.pegsym.seq (pnt gram.nType)
                (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTbase l1),
          peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
            (peg.pegsym.seq (pnt gram.nType)
              (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.LparT) mktokLf,
          peg.pegsym.seq (pnt gram.nType)
            (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nType, peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append,
          peg.tok (Eq tokens.RparT) mktokLf, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
                (peg.pegsym.seq (pnt gram.nTypeList2)
                  (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) List.append) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTbase l1))
            (peg.pegsym.choice (peg.tok tokenUtils.isTyvarT (bindNT gram.nTbase ∘ mktokLf))
              (peg.pegsym.choice
                (peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTbase l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
              (peg.pegsym.seq (pnt gram.nTypeList2)
                (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) List.append) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTbase l1),
          peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
            (peg.pegsym.seq (pnt gram.nTypeList2)
              (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf)
                (peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.LparT) mktokLf,
          peg.pegsym.seq (pnt gram.nTypeList2)
            (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf)
              (peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          pnt gram.nTypeList2,
          peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf)
            (peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.RparT) mktokLf, peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) List.append,
          pnt gram.nTyOp, peg.pegsym.empty [],
          peg.pegsym.choice (peg.tok tokenUtils.isTyvarT (bindNT gram.nTbase ∘ mktokLf))
            (peg.pegsym.choice
              (peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTbase l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.tok tokenUtils.isTyvarT (bindNT gram.nTbase ∘ mktokLf),
          peg.pegsym.choice
            (peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTbase l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq (pnt gram.nTyOp) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nTbase l1),
          pnt gram.nTyOp, peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nTbase)
              (peg.pegsym.seq (peg.rpt (pnt gram.nTyOp) FLAT) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty [])
            (fun subs l2 =>
              (match subs with
              | [] => []
              | h :: t =>
                [FOLDL (fun a b => mkNd (gram.mkNT gram.nDType) [a, b]) (mkNd (gram.mkNT gram.nDType) [h]) t])),
          peg.pegsym.seq (pnt gram.nTbase)
            (peg.pegsym.seq (peg.rpt (pnt gram.nTyOp) FLAT) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nTbase, peg.pegsym.seq (peg.rpt (pnt gram.nTyOp) FLAT) (peg.pegsym.empty []) List.append,
          peg.rpt (pnt gram.nTyOp) FLAT, pnt gram.nTyOp, peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nPType)
              (peg.pegsym.seq
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.ArrowT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                  (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                (peg.pegsym.empty []) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nType l1),
          peg.pegsym.seq (pnt gram.nPType)
            (peg.pegsym.seq
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.ArrowT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
              (peg.pegsym.empty []) List.append)
            List.append,
          pnt gram.nPType,
          peg.pegsym.seq
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.ArrowT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.empty []) List.append,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.ArrowT) mktokLf)
                (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.ArrowT) mktokLf)
              (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (peg.tok (Eq tokens.ArrowT) mktokLf)
            (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.ArrowT) mktokLf, peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append,
          pnt gram.nType, peg.pegsym.empty [],
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nPbase)
              (peg.pegsym.seq
                (peg.pegsym.choice (pnt gram.nPbaseList1)
                  (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                (peg.pegsym.empty []) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPbaseList1 l1),
          peg.pegsym.seq (pnt gram.nPbase)
            (peg.pegsym.seq
              (peg.pegsym.choice (pnt gram.nPbaseList1)
                (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
              (peg.pegsym.empty []) List.append)
            List.append,
          pnt gram.nPbase,
          peg.pegsym.seq
            (peg.pegsym.choice (pnt gram.nPbaseList1)
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.empty []) List.append,
          peg.pegsym.choice (pnt gram.nPbaseList1)
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          pnt gram.nPbaseList1,
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nV)
              (peg.pegsym.seq (pnt gram.nPbaseList1)
                (peg.pegsym.seq
                  (peg.pegsym.choice
                    (peg.pegsym.seq
                      (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                      (peg.pegsym.empty []) (fun l1 l2 => l1))
                    (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                    sumID)
                  (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                  List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nFDecl l1),
          peg.pegsym.seq (pnt gram.nV)
            (peg.pegsym.seq (pnt gram.nPbaseList1)
              (peg.pegsym.seq
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                  (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                List.append)
              List.append)
            List.append,
          pnt gram.nV,
          peg.pegsym.seq (pnt gram.nPbaseList1)
            (peg.pegsym.seq
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
              (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
                (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            List.append,
          pnt gram.nPbaseList1,
          peg.pegsym.seq
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
              (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
              (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
            (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.ColonT) mktokLf, peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append,
          pnt gram.nType, peg.pegsym.empty [],
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf)
            (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.EqualsT) mktokLf, peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append,
          pnt gram.nE, peg.pegsym.empty [],
          peg.pegsym.seq (pnt gram.nFDecl)
            (peg.rpt (peg.pegsym.seq (peg.tok (Eq tokens.AndT) mktokLf) (pnt gram.nFDecl) List.append) FLAT)
            (fun a b =>
              (match a with
              | [] => []
              | h :: v1 => [mk_linfix (gram.mkNT gram.nAndFDecls) (mkNd (gram.mkNT gram.nAndFDecls) [h]) b])),
          pnt gram.nFDecl,
          peg.rpt (peg.pegsym.seq (peg.tok (Eq tokens.AndT) mktokLf) (pnt gram.nFDecl) List.append) FLAT,
          peg.pegsym.seq (peg.tok (Eq tokens.AndT) mktokLf) (pnt gram.nFDecl) List.append,
          peg.tok (Eq tokens.AndT) mktokLf, pnt gram.nFDecl,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.HandleT) mktokLf)
                (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPEsfx l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.BarT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPEsfx l1))
              (peg.pegsym.choice
                (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty [])
                  (fun l1 l2 => bindNT gram.nPEsfx l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.HandleT) mktokLf)
              (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPEsfx l1),
          peg.pegsym.seq (peg.tok (Eq tokens.HandleT) mktokLf)
            (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.HandleT) mktokLf, peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append,
          pnt gram.nPEs, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.BarT) mktokLf)
                (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPEsfx l1))
            (peg.pegsym.choice
              (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPEsfx l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.BarT) mktokLf)
              (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPEsfx l1),
          peg.pegsym.seq (peg.tok (Eq tokens.BarT) mktokLf)
            (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.BarT) mktokLf, peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append,
          pnt gram.nPEs, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPEsfx l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq (peg.pegsym.empty []) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPEsfx l1),
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.IfT) mktokLf)
                (peg.pegsym.seq (pnt gram.nE)
                  (peg.pegsym.seq (peg.tok (Eq tokens.ThenT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nE)
                      (peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append)
                      List.append)
                    List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.CaseT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nE)
                    (peg.pegsym.seq (peg.tok (Eq tokens.OfT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
                    List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.FnT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nPattern)
                      (peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                      List.append)
                    List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.RaiseT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1))
                  (peg.pegsym.choice
                    (peg.pegsym.seq
                      (peg.pegsym.seq (pnt gram.nElogicOR)
                        (peg.pegsym.seq (pnt gram.nPEsfx) (peg.pegsym.empty []) List.append) List.append)
                      (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1))
                    (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.IfT) mktokLf)
              (peg.pegsym.seq (pnt gram.nE)
                (peg.pegsym.seq (peg.tok (Eq tokens.ThenT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nE)
                    (peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append)
                    List.append)
                  List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1),
          peg.pegsym.seq (peg.tok (Eq tokens.IfT) mktokLf)
            (peg.pegsym.seq (pnt gram.nE)
              (peg.pegsym.seq (peg.tok (Eq tokens.ThenT) mktokLf)
                (peg.pegsym.seq (pnt gram.nE)
                  (peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append)
                  List.append)
                List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.IfT) mktokLf,
          peg.pegsym.seq (pnt gram.nE)
            (peg.pegsym.seq (peg.tok (Eq tokens.ThenT) mktokLf)
              (peg.pegsym.seq (pnt gram.nE)
                (peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append)
                List.append)
              List.append)
            List.append,
          pnt gram.nE,
          peg.pegsym.seq (peg.tok (Eq tokens.ThenT) mktokLf)
            (peg.pegsym.seq (pnt gram.nE)
              (peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
                (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.ThenT) mktokLf,
          peg.pegsym.seq (pnt gram.nE)
            (peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
              (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          pnt gram.nE,
          peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
            (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.ElseT) mktokLf, peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append,
          pnt gram.nPE, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.CaseT) mktokLf)
                (peg.pegsym.seq (pnt gram.nE)
                  (peg.pegsym.seq (peg.tok (Eq tokens.OfT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.FnT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nPattern)
                    (peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                    List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.RaiseT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (pnt gram.nElogicOR)
                      (peg.pegsym.seq (pnt gram.nPEsfx) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1))
                  (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.CaseT) mktokLf)
              (peg.pegsym.seq (pnt gram.nE)
                (peg.pegsym.seq (peg.tok (Eq tokens.OfT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1),
          peg.pegsym.seq (peg.tok (Eq tokens.CaseT) mktokLf)
            (peg.pegsym.seq (pnt gram.nE)
              (peg.pegsym.seq (peg.tok (Eq tokens.OfT) mktokLf)
                (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.CaseT) mktokLf,
          peg.pegsym.seq (pnt gram.nE)
            (peg.pegsym.seq (peg.tok (Eq tokens.OfT) mktokLf)
              (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          pnt gram.nE,
          peg.pegsym.seq (peg.tok (Eq tokens.OfT) mktokLf)
            (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.OfT) mktokLf, peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append,
          pnt gram.nPEs, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.FnT) mktokLf)
                (peg.pegsym.seq (pnt gram.nPattern)
                  (peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.RaiseT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (pnt gram.nElogicOR)
                    (peg.pegsym.seq (pnt gram.nPEsfx) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.FnT) mktokLf)
              (peg.pegsym.seq (pnt gram.nPattern)
                (peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1),
          peg.pegsym.seq (peg.tok (Eq tokens.FnT) mktokLf)
            (peg.pegsym.seq (pnt gram.nPattern)
              (peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
                (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.FnT) mktokLf,
          peg.pegsym.seq (pnt gram.nPattern)
            (peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
              (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          pnt gram.nPattern,
          peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
            (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.DarrowT) mktokLf, peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append,
          pnt gram.nE, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.RaiseT) mktokLf)
                (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (pnt gram.nElogicOR)
                  (peg.pegsym.seq (pnt gram.nPEsfx) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.RaiseT) mktokLf)
              (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1),
          peg.pegsym.seq (peg.tok (Eq tokens.RaiseT) mktokLf)
            (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.RaiseT) mktokLf, peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append,
          pnt gram.nPE, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (pnt gram.nElogicOR)
                (peg.pegsym.seq (pnt gram.nPEsfx) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nElogicOR)
              (peg.pegsym.seq (pnt gram.nPEsfx) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPE l1),
          peg.pegsym.seq (pnt gram.nElogicOR)
            (peg.pegsym.seq (pnt gram.nPEsfx) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nElogicOR, peg.pegsym.seq (pnt gram.nPEsfx) (peg.pegsym.empty []) List.append,
          pnt gram.nPEsfx, peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nPattern)
              (peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
                (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nPEs l1),
          peg.pegsym.seq (pnt gram.nPattern)
            (peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
              (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          pnt gram.nPattern,
          peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
            (peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.DarrowT) mktokLf, peg.pegsym.seq (pnt gram.nPE) (peg.pegsym.empty []) List.append,
          pnt gram.nPE, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.RaiseT) mktokLf)
                (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1))
            (peg.pegsym.choice
              (peg.pegsym.seq (pnt gram.nEhandle) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.IfT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nE)
                      (peg.pegsym.seq (peg.tok (Eq tokens.ThenT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nE)
                          (peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
                            (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                          List.append)
                        List.append)
                      List.append)
                    List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.FnT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nPattern)
                        (peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
                          (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                        List.append)
                      List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1))
                  (peg.pegsym.choice
                    (peg.pegsym.seq
                      (peg.pegsym.seq (peg.tok (Eq tokens.CaseT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nE)
                          (peg.pegsym.seq (peg.tok (Eq tokens.OfT) mktokLf)
                            (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
                          List.append)
                        List.append)
                      (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1))
                    (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.RaiseT) mktokLf)
              (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1),
          peg.pegsym.seq (peg.tok (Eq tokens.RaiseT) mktokLf)
            (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.RaiseT) mktokLf, peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append,
          pnt gram.nE, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (pnt gram.nEhandle) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.IfT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nE)
                    (peg.pegsym.seq (peg.tok (Eq tokens.ThenT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nE)
                        (peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
                          (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                        List.append)
                      List.append)
                    List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.FnT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nPattern)
                      (peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                      List.append)
                    List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.CaseT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nE)
                        (peg.pegsym.seq (peg.tok (Eq tokens.OfT) mktokLf)
                          (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
                        List.append)
                      List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1))
                  (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq (pnt gram.nEhandle) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1),
          pnt gram.nEhandle, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.IfT) mktokLf)
                (peg.pegsym.seq (pnt gram.nE)
                  (peg.pegsym.seq (peg.tok (Eq tokens.ThenT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nE)
                      (peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                      List.append)
                    List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.FnT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nPattern)
                    (peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                    List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.CaseT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nE)
                      (peg.pegsym.seq (peg.tok (Eq tokens.OfT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
                      List.append)
                    List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.IfT) mktokLf)
              (peg.pegsym.seq (pnt gram.nE)
                (peg.pegsym.seq (peg.tok (Eq tokens.ThenT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nE)
                    (peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                    List.append)
                  List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1),
          peg.pegsym.seq (peg.tok (Eq tokens.IfT) mktokLf)
            (peg.pegsym.seq (pnt gram.nE)
              (peg.pegsym.seq (peg.tok (Eq tokens.ThenT) mktokLf)
                (peg.pegsym.seq (pnt gram.nE)
                  (peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                  List.append)
                List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.IfT) mktokLf,
          peg.pegsym.seq (pnt gram.nE)
            (peg.pegsym.seq (peg.tok (Eq tokens.ThenT) mktokLf)
              (peg.pegsym.seq (pnt gram.nE)
                (peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                List.append)
              List.append)
            List.append,
          pnt gram.nE,
          peg.pegsym.seq (peg.tok (Eq tokens.ThenT) mktokLf)
            (peg.pegsym.seq (pnt gram.nE)
              (peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
                (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.ThenT) mktokLf,
          peg.pegsym.seq (pnt gram.nE)
            (peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
              (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          pnt gram.nE,
          peg.pegsym.seq (peg.tok (Eq tokens.ElseT) mktokLf)
            (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.ElseT) mktokLf, peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append,
          pnt gram.nE, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.FnT) mktokLf)
                (peg.pegsym.seq (pnt gram.nPattern)
                  (peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.CaseT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nE)
                    (peg.pegsym.seq (peg.tok (Eq tokens.OfT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
                    List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.FnT) mktokLf)
              (peg.pegsym.seq (pnt gram.nPattern)
                (peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1),
          peg.pegsym.seq (peg.tok (Eq tokens.FnT) mktokLf)
            (peg.pegsym.seq (pnt gram.nPattern)
              (peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
                (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.FnT) mktokLf,
          peg.pegsym.seq (pnt gram.nPattern)
            (peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
              (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          pnt gram.nPattern,
          peg.pegsym.seq (peg.tok (Eq tokens.DarrowT) mktokLf)
            (peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.DarrowT) mktokLf, peg.pegsym.seq (pnt gram.nE) (peg.pegsym.empty []) List.append,
          pnt gram.nE, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.CaseT) mktokLf)
                (peg.pegsym.seq (pnt gram.nE)
                  (peg.pegsym.seq (peg.tok (Eq tokens.OfT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.CaseT) mktokLf)
              (peg.pegsym.seq (pnt gram.nE)
                (peg.pegsym.seq (peg.tok (Eq tokens.OfT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nE l1),
          peg.pegsym.seq (peg.tok (Eq tokens.CaseT) mktokLf)
            (peg.pegsym.seq (pnt gram.nE)
              (peg.pegsym.seq (peg.tok (Eq tokens.OfT) mktokLf)
                (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.CaseT) mktokLf,
          peg.pegsym.seq (pnt gram.nE)
            (peg.pegsym.seq (peg.tok (Eq tokens.OfT) mktokLf)
              (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          pnt gram.nE,
          peg.pegsym.seq (peg.tok (Eq tokens.OfT) mktokLf)
            (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.OfT) mktokLf, peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append,
          pnt gram.nPEs, peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nElogicOR)
              (peg.pegsym.seq
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.HandleT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                  (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                (peg.pegsym.empty []) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEhandle l1),
          peg.pegsym.seq (pnt gram.nElogicOR)
            (peg.pegsym.seq
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.HandleT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
              (peg.pegsym.empty []) List.append)
            List.append,
          pnt gram.nElogicOR,
          peg.pegsym.seq
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.HandleT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.empty []) List.append,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.HandleT) mktokLf)
                (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.HandleT) mktokLf)
              (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (peg.tok (Eq tokens.HandleT) mktokLf)
            (peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.HandleT) mktokLf, peg.pegsym.seq (pnt gram.nPEs) (peg.pegsym.empty []) List.append,
          pnt gram.nPEs, peg.pegsym.empty [],
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq (pnt gram.nElogicAND)
            (peg.rpt (peg.pegsym.seq (peg.tok (Eq tokens.OrelseT) mktokLf) (pnt gram.nElogicAND) List.append)
              FLAT)
            (fun a b =>
              (match a with
              | [] => []
              | h :: v1 => [mk_linfix (gram.mkNT gram.nElogicOR) (mkNd (gram.mkNT gram.nElogicOR) [h]) b])),
          pnt gram.nElogicAND,
          peg.rpt (peg.pegsym.seq (peg.tok (Eq tokens.OrelseT) mktokLf) (pnt gram.nElogicAND) List.append) FLAT,
          peg.pegsym.seq (peg.tok (Eq tokens.OrelseT) mktokLf) (pnt gram.nElogicAND) List.append,
          peg.tok (Eq tokens.OrelseT) mktokLf, pnt gram.nElogicAND,
          peg.pegsym.seq (pnt gram.nEtyped)
            (peg.rpt (peg.pegsym.seq (peg.tok (Eq tokens.AndalsoT) mktokLf) (pnt gram.nEtyped) List.append)
              FLAT)
            (fun a b =>
              (match a with
              | [] => []
              | h :: v1 => [mk_linfix (gram.mkNT gram.nElogicAND) (mkNd (gram.mkNT gram.nElogicAND) [h]) b])),
          pnt gram.nEtyped,
          peg.rpt (peg.pegsym.seq (peg.tok (Eq tokens.AndalsoT) mktokLf) (pnt gram.nEtyped) List.append) FLAT,
          peg.pegsym.seq (peg.tok (Eq tokens.AndalsoT) mktokLf) (pnt gram.nEtyped) List.append,
          peg.tok (Eq tokens.AndalsoT) mktokLf, pnt gram.nEtyped,
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nEbefore)
              (peg.pegsym.seq
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                  (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                (peg.pegsym.empty []) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEtyped l1),
          peg.pegsym.seq (pnt gram.nEbefore)
            (peg.pegsym.seq
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
              (peg.pegsym.empty []) List.append)
            List.append,
          pnt gram.nEbefore,
          peg.pegsym.seq
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.empty []) List.append,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
                (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
              (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (peg.tok (Eq tokens.ColonT) mktokLf)
            (peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.ColonT) mktokLf, peg.pegsym.seq (pnt gram.nType) (peg.pegsym.empty []) List.append,
          pnt gram.nType, peg.pegsym.empty [],
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq (pnt gram.nEcomp)
            (peg.rpt
              (peg.pegsym.seq (peg.tok (Eq (tokens.AlphaT (mlstring.mlit "before"))) mktokLf) (pnt gram.nEcomp)
                List.append)
              FLAT)
            (fun a b =>
              (match a with
              | [] => []
              | h :: v1 => [mk_linfix (gram.mkNT gram.nEbefore) (mkNd (gram.mkNT gram.nEbefore) [h]) b])),
          pnt gram.nEcomp,
          peg.rpt
            (peg.pegsym.seq (peg.tok (Eq (tokens.AlphaT (mlstring.mlit "before"))) mktokLf) (pnt gram.nEcomp)
              List.append)
            FLAT,
          peg.pegsym.seq (peg.tok (Eq (tokens.AlphaT (mlstring.mlit "before"))) mktokLf) (pnt gram.nEcomp)
            List.append,
          peg.tok (Eq (tokens.AlphaT (mlstring.mlit "before"))) mktokLf, pnt gram.nEcomp,
          peg.pegsym.seq (pnt gram.nErel)
            (peg.rpt (peg.pegsym.seq (pnt gram.nCompOps) (pnt gram.nErel) List.append) FLAT)
            (fun a b =>
              (match a with
              | [] => []
              | h :: v1 => [mk_linfix (gram.mkNT gram.nEcomp) (mkNd (gram.mkNT gram.nEcomp) [h]) b])),
          pnt gram.nErel, peg.rpt (peg.pegsym.seq (pnt gram.nCompOps) (pnt gram.nErel) List.append) FLAT,
          peg.pegsym.seq (pnt gram.nCompOps) (pnt gram.nErel) List.append, pnt gram.nCompOps, pnt gram.nErel,
          peg.pegsym.seq (pnt gram.nElistop)
            (peg.rpt (peg.pegsym.seq (pnt gram.nRelOps) (pnt gram.nElistop) List.append) FLAT)
            (fun a b =>
              (match a with
              | [] => []
              | h :: v1 => [mk_linfix (gram.mkNT gram.nErel) (mkNd (gram.mkNT gram.nErel) [h]) b])),
          pnt gram.nElistop, peg.rpt (peg.pegsym.seq (pnt gram.nRelOps) (pnt gram.nElistop) List.append) FLAT,
          peg.pegsym.seq (pnt gram.nRelOps) (pnt gram.nElistop) List.append, pnt gram.nRelOps,
          pnt gram.nElistop,
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nEadd)
              (peg.pegsym.seq
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (pnt gram.nListOps)
                      (peg.pegsym.seq (pnt gram.nElistop) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                  (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                (peg.pegsym.empty []) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nElistop l1),
          peg.pegsym.seq (pnt gram.nEadd)
            (peg.pegsym.seq
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (pnt gram.nListOps)
                    (peg.pegsym.seq (pnt gram.nElistop) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
              (peg.pegsym.empty []) List.append)
            List.append,
          pnt gram.nEadd,
          peg.pegsym.seq
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (pnt gram.nListOps)
                  (peg.pegsym.seq (pnt gram.nElistop) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.empty []) List.append,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (pnt gram.nListOps)
                (peg.pegsym.seq (pnt gram.nElistop) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nListOps)
              (peg.pegsym.seq (pnt gram.nElistop) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (pnt gram.nListOps)
            (peg.pegsym.seq (pnt gram.nElistop) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nListOps, peg.pegsym.seq (pnt gram.nElistop) (peg.pegsym.empty []) List.append,
          pnt gram.nElistop, peg.pegsym.empty [],
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq (pnt gram.nEmult)
            (peg.rpt (peg.pegsym.seq (pnt gram.nAddOps) (pnt gram.nEmult) List.append) FLAT)
            (fun a b =>
              (match a with
              | [] => []
              | h :: v1 => [mk_linfix (gram.mkNT gram.nEadd) (mkNd (gram.mkNT gram.nEadd) [h]) b])),
          pnt gram.nEmult, peg.rpt (peg.pegsym.seq (pnt gram.nAddOps) (pnt gram.nEmult) List.append) FLAT,
          peg.pegsym.seq (pnt gram.nAddOps) (pnt gram.nEmult) List.append, pnt gram.nAddOps, pnt gram.nEmult,
          peg.pegsym.seq (pnt gram.nEapp)
            (peg.rpt (peg.pegsym.seq (pnt gram.nMultOps) (pnt gram.nEapp) List.append) FLAT)
            (fun a b =>
              (match a with
              | [] => []
              | h :: v1 => [mk_linfix (gram.mkNT gram.nEmult) (mkNd (gram.mkNT gram.nEmult) [h]) b])),
          pnt gram.nEapp, peg.rpt (peg.pegsym.seq (pnt gram.nMultOps) (pnt gram.nEapp) List.append) FLAT,
          peg.pegsym.seq (pnt gram.nMultOps) (pnt gram.nEapp) List.append, pnt gram.nMultOps, pnt gram.nEapp,
          peg.pegsym.seq
            (peg.pegsym.seq (pnt gram.nE)
              (peg.pegsym.seq
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nEseq) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                  (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                (peg.pegsym.empty []) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEseq l1),
          peg.pegsym.seq (pnt gram.nE)
            (peg.pegsym.seq
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nEseq) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
              (peg.pegsym.empty []) List.append)
            List.append,
          pnt gram.nE,
          peg.pegsym.seq
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nEseq) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.empty []) List.append,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                (peg.pegsym.seq (pnt gram.nEseq) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
              (peg.pegsym.seq (pnt gram.nEseq) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
            (peg.pegsym.seq (pnt gram.nEseq) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.SemicolonT) mktokLf,
          peg.pegsym.seq (pnt gram.nEseq) (peg.pegsym.empty []) List.append, pnt gram.nEseq,
          peg.pegsym.empty [],
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (pnt gram.nEliteral) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
                  (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nE)
                      (peg.pegsym.seq
                        (peg.pegsym.choice (peg.tok (Eq tokens.RparT) mktokLf)
                          (peg.pegsym.choice
                            (peg.pegsym.seq
                              (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                                (peg.pegsym.seq (pnt gram.nElist1)
                                  (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty [])
                                    List.append)
                                  List.append)
                                List.append)
                              (peg.pegsym.empty []) (fun l1 l2 => l1))
                            (peg.pegsym.choice
                              (peg.pegsym.seq
                                (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                                  (peg.pegsym.seq (pnt gram.nEseq)
                                    (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty [])
                                      List.append)
                                    List.append)
                                  List.append)
                                (peg.pegsym.empty []) (fun l1 l2 => l1))
                              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                            sumID)
                          sumID)
                        (peg.pegsym.empty []) List.append)
                      List.append)
                    List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => peg_EbaseParenFn l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
                      (peg.pegsym.seq
                        (peg.pegsym.choice (pnt gram.nElist1)
                          (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) [])
                            sumID)
                          sumID)
                        (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append)
                        List.append)
                      List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
                  (peg.pegsym.choice
                    (peg.pegsym.seq
                      (peg.pegsym.seq (peg.tok (Eq tokens.LetT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nLetDecs)
                          (peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
                            (peg.pegsym.seq (pnt gram.nEseq)
                              (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty [])
                                List.append)
                              List.append)
                            List.append)
                          List.append)
                        List.append)
                      (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
                    (peg.pegsym.choice
                      (peg.pegsym.seq (pnt gram.nFQV) (peg.pegsym.empty [])
                        (fun l1 l2 => bindNT gram.nEbase l1))
                      (peg.pegsym.choice
                        (peg.pegsym.seq (pnt gram.nConstructorName) (peg.pegsym.empty [])
                          (fun l1 l2 => bindNT gram.nEbase l1))
                        (peg.pegsym.choice
                          (peg.pegsym.seq
                            (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                              (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
                            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
                          (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                        sumID)
                      sumID)
                    sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq (pnt gram.nEliteral) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1),
          pnt gram.nEliteral, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
                (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nE)
                    (peg.pegsym.seq
                      (peg.pegsym.choice (peg.tok (Eq tokens.RparT) mktokLf)
                        (peg.pegsym.choice
                          (peg.pegsym.seq
                            (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                              (peg.pegsym.seq (pnt gram.nElist1)
                                (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty [])
                                  List.append)
                                List.append)
                              List.append)
                            (peg.pegsym.empty []) (fun l1 l2 => l1))
                          (peg.pegsym.choice
                            (peg.pegsym.seq
                              (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                                (peg.pegsym.seq (pnt gram.nEseq)
                                  (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty [])
                                    List.append)
                                  List.append)
                                List.append)
                              (peg.pegsym.empty []) (fun l1 l2 => l1))
                            (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                          sumID)
                        sumID)
                      (peg.pegsym.empty []) List.append)
                    List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => peg_EbaseParenFn l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
                    (peg.pegsym.seq
                      (peg.pegsym.choice (pnt gram.nElist1)
                        (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) [])
                          sumID)
                        sumID)
                      (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append)
                      List.append)
                    List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.LetT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nLetDecs)
                        (peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
                          (peg.pegsym.seq (pnt gram.nEseq)
                            (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty [])
                              List.append)
                            List.append)
                          List.append)
                        List.append)
                      List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
                  (peg.pegsym.choice
                    (peg.pegsym.seq (pnt gram.nFQV) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
                    (peg.pegsym.choice
                      (peg.pegsym.seq (pnt gram.nConstructorName) (peg.pegsym.empty [])
                        (fun l1 l2 => bindNT gram.nEbase l1))
                      (peg.pegsym.choice
                        (peg.pegsym.seq
                          (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                            (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
                          (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
                        (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                      sumID)
                    sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
              (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1),
          peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
            (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.LparT) mktokLf,
          peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append,
          peg.tok (Eq tokens.RparT) mktokLf, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
                (peg.pegsym.seq (pnt gram.nE)
                  (peg.pegsym.seq
                    (peg.pegsym.choice (peg.tok (Eq tokens.RparT) mktokLf)
                      (peg.pegsym.choice
                        (peg.pegsym.seq
                          (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                            (peg.pegsym.seq (pnt gram.nElist1)
                              (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty [])
                                List.append)
                              List.append)
                            List.append)
                          (peg.pegsym.empty []) (fun l1 l2 => l1))
                        (peg.pegsym.choice
                          (peg.pegsym.seq
                            (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                              (peg.pegsym.seq (pnt gram.nEseq)
                                (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty [])
                                  List.append)
                                List.append)
                              List.append)
                            (peg.pegsym.empty []) (fun l1 l2 => l1))
                          (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                        sumID)
                      sumID)
                    (peg.pegsym.empty []) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => peg_EbaseParenFn l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
                  (peg.pegsym.seq
                    (peg.pegsym.choice (pnt gram.nElist1)
                      (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                      sumID)
                    (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append)
                    List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.LetT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nLetDecs)
                      (peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nEseq)
                          (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                          List.append)
                        List.append)
                      List.append)
                    List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq (pnt gram.nFQV) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
                  (peg.pegsym.choice
                    (peg.pegsym.seq (pnt gram.nConstructorName) (peg.pegsym.empty [])
                      (fun l1 l2 => bindNT gram.nEbase l1))
                    (peg.pegsym.choice
                      (peg.pegsym.seq
                        (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                          (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
                        (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
                      (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                    sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
              (peg.pegsym.seq (pnt gram.nE)
                (peg.pegsym.seq
                  (peg.pegsym.choice (peg.tok (Eq tokens.RparT) mktokLf)
                    (peg.pegsym.choice
                      (peg.pegsym.seq
                        (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                          (peg.pegsym.seq (pnt gram.nElist1)
                            (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty [])
                              List.append)
                            List.append)
                          List.append)
                        (peg.pegsym.empty []) (fun l1 l2 => l1))
                      (peg.pegsym.choice
                        (peg.pegsym.seq
                          (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                            (peg.pegsym.seq (pnt gram.nEseq)
                              (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty [])
                                List.append)
                              List.append)
                            List.append)
                          (peg.pegsym.empty []) (fun l1 l2 => l1))
                        (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                      sumID)
                    sumID)
                  (peg.pegsym.empty []) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => peg_EbaseParenFn l1),
          peg.pegsym.seq (peg.tok (Eq tokens.LparT) mktokLf)
            (peg.pegsym.seq (pnt gram.nE)
              (peg.pegsym.seq
                (peg.pegsym.choice (peg.tok (Eq tokens.RparT) mktokLf)
                  (peg.pegsym.choice
                    (peg.pegsym.seq
                      (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nElist1)
                          (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                          List.append)
                        List.append)
                      (peg.pegsym.empty []) (fun l1 l2 => l1))
                    (peg.pegsym.choice
                      (peg.pegsym.seq
                        (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                          (peg.pegsym.seq (pnt gram.nEseq)
                            (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty [])
                              List.append)
                            List.append)
                          List.append)
                        (peg.pegsym.empty []) (fun l1 l2 => l1))
                      (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                    sumID)
                  sumID)
                (peg.pegsym.empty []) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.LparT) mktokLf,
          peg.pegsym.seq (pnt gram.nE)
            (peg.pegsym.seq
              (peg.pegsym.choice (peg.tok (Eq tokens.RparT) mktokLf)
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nElist1)
                        (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                        List.append)
                      List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                  (peg.pegsym.choice
                    (peg.pegsym.seq
                      (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nEseq)
                          (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                          List.append)
                        List.append)
                      (peg.pegsym.empty []) (fun l1 l2 => l1))
                    (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                sumID)
              (peg.pegsym.empty []) List.append)
            List.append,
          pnt gram.nE,
          peg.pegsym.seq
            (peg.pegsym.choice (peg.tok (Eq tokens.RparT) mktokLf)
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nElist1)
                      (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                      List.append)
                    List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nEseq)
                        (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                        List.append)
                      List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => l1))
                  (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                sumID)
              sumID)
            (peg.pegsym.empty []) List.append,
          peg.pegsym.choice (peg.tok (Eq tokens.RparT) mktokLf)
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nElist1)
                    (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                    List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nEseq)
                      (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                      List.append)
                    List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.tok (Eq tokens.RparT) mktokLf,
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
                (peg.pegsym.seq (pnt gram.nElist1)
                  (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nEseq)
                    (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                    List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
              (peg.pegsym.seq (pnt gram.nElist1)
                (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (peg.tok (Eq tokens.CommaT) mktokLf)
            (peg.pegsym.seq (pnt gram.nElist1)
              (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.CommaT) mktokLf,
          peg.pegsym.seq (pnt gram.nElist1)
            (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nElist1,
          peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append,
          peg.tok (Eq tokens.RparT) mktokLf, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
                (peg.pegsym.seq (pnt gram.nEseq)
                  (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
              (peg.pegsym.seq (pnt gram.nEseq)
                (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => l1),
          peg.pegsym.seq (peg.tok (Eq tokens.SemicolonT) mktokLf)
            (peg.pegsym.seq (pnt gram.nEseq)
              (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.SemicolonT) mktokLf,
          peg.pegsym.seq (pnt gram.nEseq)
            (peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nEseq, peg.pegsym.seq (peg.tok (Eq tokens.RparT) mktokLf) (peg.pegsym.empty []) List.append,
          peg.tok (Eq tokens.RparT) mktokLf, peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [],
          peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
                (peg.pegsym.seq
                  (peg.pegsym.choice (pnt gram.nElist1)
                    (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                    sumID)
                  (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.LetT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nLetDecs)
                    (peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nEseq)
                        (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                        List.append)
                      List.append)
                    List.append)
                  List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
              (peg.pegsym.choice
                (peg.pegsym.seq (pnt gram.nFQV) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq (pnt gram.nConstructorName) (peg.pegsym.empty [])
                    (fun l1 l2 => bindNT gram.nEbase l1))
                  (peg.pegsym.choice
                    (peg.pegsym.seq
                      (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                        (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
                      (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
                    (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
              (peg.pegsym.seq
                (peg.pegsym.choice (pnt gram.nElist1)
                  (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1),
          peg.pegsym.seq (peg.tok (Eq tokens.LbrackT) mktokLf)
            (peg.pegsym.seq
              (peg.pegsym.choice (pnt gram.nElist1)
                (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
              (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.LbrackT) mktokLf,
          peg.pegsym.seq
            (peg.pegsym.choice (pnt gram.nElist1)
              (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID)
            (peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append)
            List.append,
          peg.pegsym.choice (pnt gram.nElist1)
            (peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID) sumID,
          pnt gram.nElist1,
          peg.pegsym.choice (peg.pegsym.empty []) (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.seq (peg.tok (Eq tokens.RbrackT) mktokLf) (peg.pegsym.empty []) List.append,
          peg.tok (Eq tokens.RbrackT) mktokLf, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.LetT) mktokLf)
                (peg.pegsym.seq (pnt gram.nLetDecs)
                  (peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nEseq)
                      (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                      List.append)
                    List.append)
                  List.append)
                List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
            (peg.pegsym.choice
              (peg.pegsym.seq (pnt gram.nFQV) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
              (peg.pegsym.choice
                (peg.pegsym.seq (pnt gram.nConstructorName) (peg.pegsym.empty [])
                  (fun l1 l2 => bindNT gram.nEbase l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq
                    (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                      (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
                    (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
                  (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                sumID)
              sumID)
            sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.LetT) mktokLf)
              (peg.pegsym.seq (pnt gram.nLetDecs)
                (peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nEseq)
                    (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                    List.append)
                  List.append)
                List.append)
              List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1),
          peg.pegsym.seq (peg.tok (Eq tokens.LetT) mktokLf)
            (peg.pegsym.seq (pnt gram.nLetDecs)
              (peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
                (peg.pegsym.seq (pnt gram.nEseq)
                  (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                  List.append)
                List.append)
              List.append)
            List.append,
          peg.tok (Eq tokens.LetT) mktokLf,
          peg.pegsym.seq (pnt gram.nLetDecs)
            (peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
              (peg.pegsym.seq (pnt gram.nEseq)
                (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append)
                List.append)
              List.append)
            List.append,
          pnt gram.nLetDecs,
          peg.pegsym.seq (peg.tok (Eq tokens.InT) mktokLf)
            (peg.pegsym.seq (pnt gram.nEseq)
              (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append) List.append)
            List.append,
          peg.tok (Eq tokens.InT) mktokLf,
          peg.pegsym.seq (pnt gram.nEseq)
            (peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append) List.append,
          pnt gram.nEseq, peg.pegsym.seq (peg.tok (Eq tokens.EndT) mktokLf) (peg.pegsym.empty []) List.append,
          peg.tok (Eq tokens.EndT) mktokLf, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (pnt gram.nFQV) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
            (peg.pegsym.choice
              (peg.pegsym.seq (pnt gram.nConstructorName) (peg.pegsym.empty [])
                (fun l1 l2 => bindNT gram.nEbase l1))
              (peg.pegsym.choice
                (peg.pegsym.seq
                  (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                    (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
                  (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.pegsym.seq (pnt gram.nFQV) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1),
          pnt gram.nFQV, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (pnt gram.nConstructorName) (peg.pegsym.empty [])
              (fun l1 l2 => bindNT gram.nEbase l1))
            (peg.pegsym.choice
              (peg.pegsym.seq
                (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                  (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
                (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq (pnt gram.nConstructorName) (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1),
          pnt gram.nConstructorName, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq
              (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
                (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
              (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq
            (peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
              (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nEbase l1),
          peg.pegsym.seq (peg.tok (Eq tokens.OpT) mktokLf)
            (peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append) List.append,
          peg.tok (Eq tokens.OpT) mktokLf, peg.pegsym.seq (pnt gram.nOpID) (peg.pegsym.empty []) List.append,
          pnt gram.nOpID, peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.choice (peg.tok tokenUtils.isInt (bindNT gram.nEliteral ∘ mktokLf))
            (peg.pegsym.choice (peg.tok tokenUtils.isString (bindNT gram.nEliteral ∘ mktokLf))
              (peg.pegsym.choice (peg.tok tokenUtils.isCharT (bindNT gram.nEliteral ∘ mktokLf))
                (peg.pegsym.choice (peg.tok tokenUtils.isWordT (bindNT gram.nEliteral ∘ mktokLf))
                  (peg.pegsym.choice (peg.tok (IS_SOME ∘ tokenUtils.destFFIT) (bindNT gram.nEliteral ∘ mktokLf))
                    (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          peg.tok tokenUtils.isInt (bindNT gram.nEliteral ∘ mktokLf),
          peg.pegsym.choice (peg.tok tokenUtils.isString (bindNT gram.nEliteral ∘ mktokLf))
            (peg.pegsym.choice (peg.tok tokenUtils.isCharT (bindNT gram.nEliteral ∘ mktokLf))
              (peg.pegsym.choice (peg.tok tokenUtils.isWordT (bindNT gram.nEliteral ∘ mktokLf))
                (peg.pegsym.choice (peg.tok (IS_SOME ∘ tokenUtils.destFFIT) (bindNT gram.nEliteral ∘ mktokLf))
                  (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                sumID)
              sumID)
            sumID,
          peg.tok tokenUtils.isString (bindNT gram.nEliteral ∘ mktokLf),
          peg.pegsym.choice (peg.tok tokenUtils.isCharT (bindNT gram.nEliteral ∘ mktokLf))
            (peg.pegsym.choice (peg.tok tokenUtils.isWordT (bindNT gram.nEliteral ∘ mktokLf))
              (peg.pegsym.choice (peg.tok (IS_SOME ∘ tokenUtils.destFFIT) (bindNT gram.nEliteral ∘ mktokLf))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.tok tokenUtils.isCharT (bindNT gram.nEliteral ∘ mktokLf),
          peg.pegsym.choice (peg.tok tokenUtils.isWordT (bindNT gram.nEliteral ∘ mktokLf))
            (peg.pegsym.choice (peg.tok (IS_SOME ∘ tokenUtils.destFFIT) (bindNT gram.nEliteral ∘ mktokLf))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.tok tokenUtils.isWordT (bindNT gram.nEliteral ∘ mktokLf),
          peg.pegsym.choice (peg.tok (IS_SOME ∘ tokenUtils.destFFIT) (bindNT gram.nEliteral ∘ mktokLf))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.tok (IS_SOME ∘ tokenUtils.destFFIT) (bindNT gram.nEliteral ∘ mktokLf),
          peg.pegsym.not (peg.pegsym.empty []) [], peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.tok
              (fun t =>
                ∃ x,
                  (∃ str s, t = tokens.LongidT str s ∧ x = (str, s)) ∧
                    (fun
                          | ⟨str, s⟩ => HOL.OPTION_GUARD (s ≠ (mlstring.mlit "")))
                        x =
                      some ())
              (bindNT gram.nOpID ∘ mktokLf))
            (peg.pegsym.choice
              (peg.tok (fun t => ∃ s, t = tokens.SymbolT s ∧ s ≠ (mlstring.mlit ""))
                (bindNT gram.nOpID ∘ mktokLf))
              (peg.pegsym.choice
                (peg.tok (fun t => ∃ s, t = tokens.AlphaT s ∧ s ≠ (mlstring.mlit ""))
                  (bindNT gram.nOpID ∘ mktokLf))
                (peg.pegsym.choice
                  (peg.pegsym.seq (peg.tok (Eq tokens.StarT) mktokLf) (peg.pegsym.empty [])
                    (fun l1 l2 => bindNT gram.nOpID l1))
                  (peg.pegsym.choice
                    (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf) (peg.pegsym.empty [])
                      (fun l1 l2 => bindNT gram.nOpID l1))
                    (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                  sumID)
                sumID)
              sumID)
            sumID,
          peg.tok
            (fun t =>
              ∃ x,
                (∃ str s, t = tokens.LongidT str s ∧ x = (str, s)) ∧
                  (fun
                        | ⟨str, s⟩ => HOL.OPTION_GUARD (s ≠ (mlstring.mlit "")))
                      x =
                    some ())
            (bindNT gram.nOpID ∘ mktokLf),
          peg.pegsym.choice
            (peg.tok (fun t => ∃ s, t = tokens.SymbolT s ∧ s ≠ (mlstring.mlit ""))
              (bindNT gram.nOpID ∘ mktokLf))
            (peg.pegsym.choice
              (peg.tok (fun t => ∃ s, t = tokens.AlphaT s ∧ s ≠ (mlstring.mlit ""))
                (bindNT gram.nOpID ∘ mktokLf))
              (peg.pegsym.choice
                (peg.pegsym.seq (peg.tok (Eq tokens.StarT) mktokLf) (peg.pegsym.empty [])
                  (fun l1 l2 => bindNT gram.nOpID l1))
                (peg.pegsym.choice
                  (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf) (peg.pegsym.empty [])
                    (fun l1 l2 => bindNT gram.nOpID l1))
                  (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
                sumID)
              sumID)
            sumID,
          peg.tok (fun t => ∃ s, t = tokens.SymbolT s ∧ s ≠ (mlstring.mlit "")) (bindNT gram.nOpID ∘ mktokLf),
          peg.pegsym.choice
            (peg.tok (fun t => ∃ s, t = tokens.AlphaT s ∧ s ≠ (mlstring.mlit "")) (bindNT gram.nOpID ∘ mktokLf))
            (peg.pegsym.choice
              (peg.pegsym.seq (peg.tok (Eq tokens.StarT) mktokLf) (peg.pegsym.empty [])
                (fun l1 l2 => bindNT gram.nOpID l1))
              (peg.pegsym.choice
                (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf) (peg.pegsym.empty [])
                  (fun l1 l2 => bindNT gram.nOpID l1))
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            sumID,
          peg.tok (fun t => ∃ s, t = tokens.AlphaT s ∧ s ≠ (mlstring.mlit "")) (bindNT gram.nOpID ∘ mktokLf),
          peg.pegsym.choice
            (peg.pegsym.seq (peg.tok (Eq tokens.StarT) mktokLf) (peg.pegsym.empty [])
              (fun l1 l2 => bindNT gram.nOpID l1))
            (peg.pegsym.choice
              (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf) (peg.pegsym.empty [])
                (fun l1 l2 => bindNT gram.nOpID l1))
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.pegsym.seq (peg.tok (Eq tokens.StarT) mktokLf) (peg.pegsym.empty [])
            (fun l1 l2 => bindNT gram.nOpID l1),
          peg.tok (Eq tokens.StarT) mktokLf, peg.pegsym.empty [],
          peg.pegsym.choice
            (peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf) (peg.pegsym.empty [])
              (fun l1 l2 => bindNT gram.nOpID l1))
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.pegsym.seq (peg.tok (Eq tokens.EqualsT) mktokLf) (peg.pegsym.empty [])
            (fun l1 l2 => bindNT gram.nOpID l1),
          peg.tok (Eq tokens.EqualsT) mktokLf, peg.pegsym.empty [], peg.pegsym.not (peg.pegsym.empty []) [],
          peg.pegsym.empty [],
          peg.pegsym.seq
            (peg.pegsym.choice (peg.tok (Eq (tokens.SymbolT (mlstring.mlit ":="))) mktokLf)
              (peg.pegsym.choice (peg.tok (Eq (tokens.AlphaT (mlstring.mlit "o"))) mktokLf)
                (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
              sumID)
            (peg.pegsym.empty []) (fun l1 l2 => bindNT gram.nCompOps l1),
          peg.pegsym.choice (peg.tok (Eq (tokens.SymbolT (mlstring.mlit ":="))) mktokLf)
            (peg.pegsym.choice (peg.tok (Eq (tokens.AlphaT (mlstring.mlit "o"))) mktokLf)
              (peg.pegsym.not (peg.pegsym.empty []) []) sumID)
            sumID,
          peg.tok (Eq (tokens.SymbolT (mlstring.mlit ":="))) mktokLf,
          peg.pegsym.choice (peg.tok (Eq (tokens.AlphaT (mlstring.mlit "o"))) mktokLf)
            (peg.pegsym.not (peg.pegsym.empty []) []) sumID,
          peg.tok (Eq (tokens.AlphaT (mlstring.mlit "o"))) mktokLf, peg.pegsym.not (peg.pegsym.empty []) [],
          peg.pegsym.empty [],
          peg.pegsym.seq (tokSymP (gram.validListSym ∘ mlstring.explode)) (peg.pegsym.empty [])
            (fun l1 l2 => bindNT gram.nListOps l1)] := by
  classical
  let patternAction := fun (pts _ : List mlptree) =>
    if pts.length = 1 then bindNT nPapp (bindNT nPbase pts) else ptPapply pts
  have lin (tgt : NT) (a b : TokenPEG MMLnonT HOL.string) :
      peg_linfix tgt a b = .seq a (.rpt (.seq b a List.append) FLAT) (fun a b =>
        match a with | [] => [] | h :: t => [mk_linfix tgt (mkNd tgt [h]) b]) := by
    unfold peg_linfix
    congr 1
    funext a b
    cases a <;> rfl
  have long (t : token) (p : tokens.path) (s : mlstring) :
      destLongidT t = some (p,s) ↔ t = tokens.LongidT p s := by cases t <;> simp [destLongidT]
  have expandLong (t : token) (P : tokens.path × mlstring → Prop) :
      (∃ x, (∃ p s, t = tokens.LongidT p s ∧ x = (p,s)) ∧ P x) ↔
      ∃ p s, t = tokens.LongidT p s ∧ P (p,s) := by
    constructor
    · rintro ⟨_,⟨p,s,ht,rfl⟩,hp⟩; exact ⟨p,s,ht,hp⟩
    · rintro ⟨p,s,ht,hp⟩; exact ⟨_,⟨p,s,ht,rfl⟩,hp⟩
  have guard (p : Prop) : HOL.OPTION_GUARD p = some () ↔ p := by by_cases h : p <;> simp [HOL.OPTION_GUARD,h]
  run_tac Lean.Elab.Tactic.withMainContext do
    let action ← Lean.Meta.getLocalDeclFromUserName `patternAction
    Aux.M3PartA.normalizeAction (← Lean.Elab.Tactic.getMainGoal) ``ptPapply action.value
  rw [Aux.M3PartA.expr_table cmlPEG _ rfl (by decide)]
  funext x
  simp only [show cmlPEG.start = pnt nTopLevelDecs from rfl,Aux.M3PartA.tableExprs,
    peg_V,peg_TypeDec,peg_UQConstructorName,peg_longV,peg_StructName,peg_EbaseParen,lin,pegf,seql,
    choicel,«try»,tokeq,pnt,tokSymP,List.foldr_cons,List.foldr_nil,MAP,List.map_cons,List.map_nil,
    peg.subexprs,UNION,INSERT,EMPTY,LIST_TO_SET,List.mem_cons,List.not_mem_nil,
    tokenUtils.destAlphaT_EQ_SOME,tokenUtils.destSymbolT_EQ_SOME,long,expandLong,guard,not_or,
    Prod.mk.injEq,exists_and_left,exists_eq_left',exists_eq_right',
    or_false,false_or]
  run_tac Aux.M3PartA.closeFormula (← Lean.Elab.Tactic.getMainGoal)


/- HOL4: wfG cmlPEG -/
theorem PEG_wellformed :
    peg.wfG cmlPEG := by
  exact Aux.M3PartA.cake_peg_certificate.2

/- HOL4: ∀i. ∃r. peg_exec cmlPEG (pnt nTopLevelDecs) i [] NONE [] done failed = Result r -/
theorem parse_TopLevelDecs_total :
    ∀ i,
      ∃ r,
        pegexec.peg_exec cmlPEG (pnt gram.nTopLevelDecs) i [] none [] pegexec.done pegexec.failed =
          pegexec.Result r := by
  exact Aux.M3PartA.start_total cmlPEG PEG_wellformed

/- HOL4: ∀i. ∃r. coreloop cmlPEG (pegexec$EV (pnt nTopLevelDecs) i [] NONE [] done failed) = SOME (Result r) -/
theorem coreloop_TopLevelDecs_total :
    ∀ i,
      ∃ r,
        pegexec.coreloop cmlPEG (pegexec.EV (pnt gram.nTopLevelDecs) i [] none [] pegexec.done pegexec.failed) =
          some (pegexec.Result r) := by
  intro i
  obtain ⟨r, hr⟩ := parse_TopLevelDecs_total i
  refine ⟨r, ?_⟩
  unfold pegexec.peg_exec at hr
  generalize pegexec.coreloop cmlPEG _ = o at hr ⊢
  cases o <;> simp_all

/- HOL4: ∀i. ∃r.
    OWHILE
      (λs.
         case s of
           pegexec$EV v13 v14 v15 v16 v17 v18 v19 => T
         | pegexec$AP v20 v21 v22 v23 v24 => T
         | Result v25 => F
         | Looped => T)
      (λs.
         case s of
           pegexec$EV (empty v) i r eo errs k fk => pegexec$AP k i (SOME v::r) eo errs
         | pegexec$EV (any tf) i r eo errs k fk =>
           (case i of
              [] =>
                (let
                   err = (Locs EOFpt EOFpt,cmlPEG.anyEOF)
                 in
                   pegexec$AP fk i r (optmax MAXerr eo (SOME err)) (err::errs))
            | h::t => pegexec$AP k t (SOME (tf h)::r) eo errs)
         | pegexec$EV (tok P tf2) i r eo errs k fk =>
           (case i of
              [] =>
                (let
                   err = (Locs EOFpt EOFpt,cmlPEG.tokEOF)
                 in
                   pegexec$AP fk i r (optmax MAXerr eo (SOME err)) (err::errs))
            | h::t =>
              if P (FST h) then pegexec$AP k t (SOME (tf2 h)::r) eo errs
              else (let err = (sloc i,cmlPEG.tokFALSE) in pegexec$AP fk i r (optmax MAXerr eo (SOME err)) (err::errs)))
         | pegexec$EV (nt n tf3) i r eo errs k fk =>
           if n ∈ FDOM cmlPEG.rules then pegexec$EV cmlPEG.rules⟨n⟩ i r eo errs (appf1 tf3 k) fk else Looped
         | pegexec$EV (seq e1 e2 f) i r eo errs k fk =>
           pegexec$EV e1 i r eo errs (restoreEO eo (ksym e2 (appf2 f k) (cmpEO eo (returnTo i r fk)))) fk
         | pegexec$EV (choice e1' e2' cf) i r eo errs k fk =>
           pegexec$EV e1' i r eo errs (appf1 (cf ∘ INL) k)
             (returnTo i r (ksym e2' (dropErr (appf1 (cf ∘ INR) k)) (cmpErrs fk)))
         | pegexec$EV (rpt e lf) i r eo errs k fk =>
           pegexec$EV e i (NONE::r) eo errs (restoreEO eo (listsym e lf k)) (poplist lf k)
         | pegexec$EV (not e' v') i r eo errs k fk =>
           pegexec$EV e' i r eo errs (restoreEO eo (returnTo i r (addErr (sloc i) cmlPEG.notFAIL fk)))
             (restoreEO eo (returnTo i (SOME v'::r) (dropErr k)))
         | pegexec$EV (error err) i r eo errs k fk =>
           (let err = (sloc i,err) in pegexec$AP fk i r (optmax MAXerr eo (SOME err)) (err::errs))
         | pegexec$AP (ksym e'⁴' k'⁵' fk') i' r' eo' errs' => pegexec$EV e'⁴' i' r' eo' errs' k'⁵' fk'
         | pegexec$AP (appf1 f1 k'⁶') i' [] eo' errs' => Looped
         | pegexec$AP (appf1 f1 k'⁶') i' (NONE::r'') eo' errs' => Looped
         | pegexec$AP (appf1 f1 k'⁶') i' (SOME v''::r'') eo' errs' => pegexec$AP k'⁶' i' (SOME (f1 v'')::r'') eo' errs'
         | pegexec$AP (appf2 f2 k'⁷') i' [] eo' errs' => Looped
         | pegexec$AP (appf2 f2 k'⁷') i' [v65] eo' errs' => Looped
         | pegexec$AP (appf2 f2 k'⁷') i' (v65::NONE::r'³') eo' errs' => Looped
         | pegexec$AP (appf2 f2 k'⁷') i' (NONE::SOME v2::r'³') eo' errs' => Looped
         | pegexec$AP (appf2 f2 k'⁷') i' (SOME v1::SOME v2::r'³') eo' errs' =>
           pegexec$AP k'⁷' i' (SOME (f2 v2 v1)::r'³') eo' errs'
         | pegexec$AP (dropErr k') i' r' eo' [] => Looped
         | pegexec$AP (dropErr k') i' r' eo' (v75::t') => pegexec$AP k' i' r' eo' t'
         | pegexec$AP (addErr l' e'³' k'') i' r' eo' errs' =>
           pegexec$AP k'' i' r' (optmax MAXerr eo' (SOME (l',e'³'))) ((l',e'³')::errs')
         | pegexec$AP (cmpErrs k'³') i' r' eo' [] => Looped
         | pegexec$AP (cmpErrs k'³') i' r' eo' [v77] => Looped
         | pegexec$AP (cmpErrs k'³') i' r' eo' ((l2,er2)::(l1,er1)::rest) =>
           pegexec$AP k'³' i' r' eo' ((if locsle l1 l2 then (l2,er2) else (l1,er1))::rest)
         | pegexec$AP (cmpEO eo1 k'⁴') i' r' eo' [] => Looped
         | pegexec$AP (cmpEO eo1 k'⁴') i' r' eo' ((l'',err')::rest') =>
           pegexec$AP k'⁴' i' r' (optmax MAXerr eo1 (SOME (l'',err'))) ((l'',err')::rest')
         | pegexec$AP (returnTo i'' r'⁴' k'⁸') i' r' eo' errs' => pegexec$AP k'⁸' i'' r'⁴' eo' errs'
         | pegexec$AP (restoreEO eo'' k'⁹') i' r' eo' errs' => pegexec$AP k'⁹' i' r' eo'' errs'
         | pegexec$AP (poplist f'' k'¹¹') i' r' eo' [] => Looped
         | pegexec$AP (poplist f'' k'¹¹') i' r' eo' (e'⁶'::errs'') => pegexec$AP k'¹¹' i' (poplistval f'' r') eo' errs''
         | pegexec$AP (listsym e'⁵' f' k'¹⁰') i' r' eo' errs' =>
           pegexec$EV e'⁵' i' r' eo' errs' (restoreEO eo' (listsym e'⁵' f' k'¹⁰')) (poplist f' k'¹⁰')
         | pegexec$AP done i' [] eo' errs' => Looped
         | pegexec$AP done i' (NONE::t) eo' errs' => Looped
         | pegexec$AP done i' (SOME rv::t) eo' errs' => Result (Success i' rv eo')
         | pegexec$AP failed i' r' eo' [] => Looped
         | pegexec$AP failed i' r' eo' ((l,e'')::v95) => Result (Failure l e'')
         | Result r'⁵' => Result r'⁵'
         | Looped => Looped) (pegexec$EV (pnt nTopLevelDecs) i [] NONE [] done failed) = SOME (Result r) -/
theorem owhile_TopLevelDecs_total :
    ∀ i,
      ∃ r,
        OWHILE
            (fun s =>
              (match s with
              | pegexec.EV v13 v14 v15 v16 v17 v18 v19 => True
              | pegexec.AP v20 v21 v22 v23 v24 => True
              | pegexec.Result v25 => False
              | pegexec.Looped => True))
            (pegexec.coreloop.step cmlPEG)
            (pegexec.EV (pnt gram.nTopLevelDecs) i [] none [] pegexec.done pegexec.failed) =
          some (pegexec.Result r) := by
  intro i
  obtain ⟨r,h⟩ := coreloop_TopLevelDecs_total i
  refine ⟨r, Eq.trans ?_ h⟩
  unfold pegexec.coreloop
  congr 1
  funext s
  cases s <;> rfl

/- HOL4: mkNT nV ∈ FDOM cmlPEG.rules ∧ mkNT nTyvarN ∈ FDOM cmlPEG.rules ∧ mkNT nFQV ∈ FDOM cmlPEG.rules ∧
  mkNT nEapp ∈ FDOM cmlPEG.rules ∧ mkNT nElist1 ∈ FDOM cmlPEG.rules ∧ mkNT nMultOps ∈ FDOM cmlPEG.rules ∧
  mkNT nAddOps ∈ FDOM cmlPEG.rules ∧ mkNT nRelOps ∈ FDOM cmlPEG.rules ∧ mkNT nListOps ∈ FDOM cmlPEG.rules ∧
  mkNT nCompOps ∈ FDOM cmlPEG.rules ∧ mkNT nOpID ∈ FDOM cmlPEG.rules ∧ mkNT nEliteral ∈ FDOM cmlPEG.rules ∧
  mkNT nEbase ∈ FDOM cmlPEG.rules ∧ mkNT nEseq ∈ FDOM cmlPEG.rules ∧ mkNT nEmult ∈ FDOM cmlPEG.rules ∧
  mkNT nEadd ∈ FDOM cmlPEG.rules ∧ mkNT nElistop ∈ FDOM cmlPEG.rules ∧ mkNT nErel ∈ FDOM cmlPEG.rules ∧
  mkNT nEcomp ∈ FDOM cmlPEG.rules ∧ mkNT nEbefore ∈ FDOM cmlPEG.rules ∧ mkNT nEtyped ∈ FDOM cmlPEG.rules ∧
  mkNT nElogicAND ∈ FDOM cmlPEG.rules ∧ mkNT nElogicOR ∈ FDOM cmlPEG.rules ∧ mkNT nEhandle ∈ FDOM cmlPEG.rules ∧
  mkNT nE ∈ FDOM cmlPEG.rules ∧ mkNT nPEs ∈ FDOM cmlPEG.rules ∧ mkNT nPE ∈ FDOM cmlPEG.rules ∧
  mkNT nPEsfx ∈ FDOM cmlPEG.rules ∧ mkNT nAndFDecls ∈ FDOM cmlPEG.rules ∧ mkNT nFDecl ∈ FDOM cmlPEG.rules ∧
  mkNT nPbaseList1 ∈ FDOM cmlPEG.rules ∧ mkNT nType ∈ FDOM cmlPEG.rules ∧ mkNT nDType ∈ FDOM cmlPEG.rules ∧
  mkNT nTbase ∈ FDOM cmlPEG.rules ∧ mkNT nPTbase ∈ FDOM cmlPEG.rules ∧ mkNT nTypeList2 ∈ FDOM cmlPEG.rules ∧
  mkNT nTypeList1 ∈ FDOM cmlPEG.rules ∧ mkNT nTbaseList ∈ FDOM cmlPEG.rules ∧ mkNT nTyOp ∈ FDOM cmlPEG.rules ∧
  mkNT nUQTyOp ∈ FDOM cmlPEG.rules ∧ mkNT nPType ∈ FDOM cmlPEG.rules ∧ mkNT nTypeName ∈ FDOM cmlPEG.rules ∧
  mkNT nTyVarList ∈ FDOM cmlPEG.rules ∧ mkNT nTypeDec ∈ FDOM cmlPEG.rules ∧ mkNT nDtypeDecl ∈ FDOM cmlPEG.rules ∧
  mkNT nDconstructor ∈ FDOM cmlPEG.rules ∧ mkNT nUQConstructorName ∈ FDOM cmlPEG.rules ∧
  mkNT nConstructorName ∈ FDOM cmlPEG.rules ∧ mkNT nPbase ∈ FDOM cmlPEG.rules ∧ mkNT nPapp ∈ FDOM cmlPEG.rules ∧
  mkNT nPcons ∈ FDOM cmlPEG.rules ∧ mkNT nPas ∈ FDOM cmlPEG.rules ∧ mkNT nPattern ∈ FDOM cmlPEG.rules ∧
  mkNT nPatternList ∈ FDOM cmlPEG.rules ∧ mkNT nPtuple ∈ FDOM cmlPEG.rules ∧ mkNT nLetDec ∈ FDOM cmlPEG.rules ∧
  mkNT nLetDecs ∈ FDOM cmlPEG.rules ∧ mkNT nDecl ∈ FDOM cmlPEG.rules ∧ mkNT nTypeAbbrevDec ∈ FDOM cmlPEG.rules ∧
  mkNT nDecls ∈ FDOM cmlPEG.rules ∧ mkNT nOptTypEqn ∈ FDOM cmlPEG.rules ∧ mkNT nSpecLine ∈ FDOM cmlPEG.rules ∧
  mkNT nSpecLineList ∈ FDOM cmlPEG.rules ∧ mkNT nSignatureValue ∈ FDOM cmlPEG.rules ∧
  mkNT nOptionalSignatureAscription ∈ FDOM cmlPEG.rules ∧ mkNT nStructName ∈ FDOM cmlPEG.rules ∧
  mkNT nModPath ∈ FDOM cmlPEG.rules ∧ mkNT nStructure ∈ FDOM cmlPEG.rules ∧ mkNT nTopLevelDecs ∈ FDOM cmlPEG.rules ∧
  mkNT nNonETopLevelDecs ∈ FDOM cmlPEG.rules -/
theorem FDOM_cmlPEG_nts :
    gram.mkNT gram.nV ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nTyvarN ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nFQV ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nEapp ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nElist1 ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nMultOps ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nAddOps ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nRelOps ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nListOps ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nCompOps ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nOpID ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nEliteral ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nEbase ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nEseq ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nEmult ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nEadd ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nElistop ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nErel ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nEcomp ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nEbefore ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nEtyped ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nElogicAND ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nElogicOR ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nEhandle ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nE ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nPEs ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nPE ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nPEsfx ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nAndFDecls ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nFDecl ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nPbaseList1 ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nType ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nDType ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nTbase ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nPTbase ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nTypeList2 ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nTypeList1 ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nTbaseList ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nTyOp ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nUQTyOp ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nPType ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nTypeName ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nTyVarList ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nTypeDec ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nDtypeDecl ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nDconstructor ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nUQConstructorName ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nConstructorName ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nPbase ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nPapp ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nPcons ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nPas ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nPattern ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nPatternList ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nPtuple ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nLetDec ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nLetDecs ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nDecl ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nTypeAbbrevDec ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nDecls ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nOptTypEqn ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nSpecLine ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nSpecLineList ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nSignatureValue ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nOptionalSignatureAscription ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nStructName ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nModPath ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nStructure ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nTopLevelDecs ∈ FDOM cmlPEG.rules ∧
    gram.mkNT gram.nNonETopLevelDecs ∈ FDOM cmlPEG.rules := by
  rw [FDOM_cmlPEG]
  repeat' apply And.intro
  all_goals change _ ∈ (_ : List gram.NT)
  all_goals repeat' first | exact List.Mem.head _ | apply List.Mem.tail

/- HOL4: nt (mkNT nV) I ∈ Gexprs cmlPEG ∧ nt (mkNT nTyvarN) I ∈ Gexprs cmlPEG ∧ nt (mkNT nFQV) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nEapp) I ∈ Gexprs cmlPEG ∧ nt (mkNT nElist1) I ∈ Gexprs cmlPEG ∧ nt (mkNT nMultOps) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nAddOps) I ∈ Gexprs cmlPEG ∧ nt (mkNT nRelOps) I ∈ Gexprs cmlPEG ∧ nt (mkNT nListOps) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nCompOps) I ∈ Gexprs cmlPEG ∧ nt (mkNT nOpID) I ∈ Gexprs cmlPEG ∧ nt (mkNT nEliteral) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nEbase) I ∈ Gexprs cmlPEG ∧ nt (mkNT nEseq) I ∈ Gexprs cmlPEG ∧ nt (mkNT nEmult) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nEadd) I ∈ Gexprs cmlPEG ∧ nt (mkNT nElistop) I ∈ Gexprs cmlPEG ∧ nt (mkNT nErel) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nEcomp) I ∈ Gexprs cmlPEG ∧ nt (mkNT nEbefore) I ∈ Gexprs cmlPEG ∧ nt (mkNT nEtyped) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nElogicAND) I ∈ Gexprs cmlPEG ∧ nt (mkNT nElogicOR) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nEhandle) I ∈ Gexprs cmlPEG ∧ nt (mkNT nE) I ∈ Gexprs cmlPEG ∧ nt (mkNT nPEs) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nPE) I ∈ Gexprs cmlPEG ∧ nt (mkNT nPEsfx) I ∈ Gexprs cmlPEG ∧ nt (mkNT nAndFDecls) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nFDecl) I ∈ Gexprs cmlPEG ∧ nt (mkNT nPbaseList1) I ∈ Gexprs cmlPEG ∧ nt (mkNT nType) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nDType) I ∈ Gexprs cmlPEG ∧ nt (mkNT nTbase) I ∈ Gexprs cmlPEG ∧ nt (mkNT nPTbase) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nTypeList2) I ∈ Gexprs cmlPEG ∧ nt (mkNT nTypeList1) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nTbaseList) I ∈ Gexprs cmlPEG ∧ nt (mkNT nTyOp) I ∈ Gexprs cmlPEG ∧ nt (mkNT nUQTyOp) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nPType) I ∈ Gexprs cmlPEG ∧ nt (mkNT nTypeName) I ∈ Gexprs cmlPEG ∧ nt (mkNT nTyVarList) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nTypeDec) I ∈ Gexprs cmlPEG ∧ nt (mkNT nDtypeDecl) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nDconstructor) I ∈ Gexprs cmlPEG ∧ nt (mkNT nUQConstructorName) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nConstructorName) I ∈ Gexprs cmlPEG ∧ nt (mkNT nPbase) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nPapp) I ∈ Gexprs cmlPEG ∧ nt (mkNT nPcons) I ∈ Gexprs cmlPEG ∧ nt (mkNT nPas) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nPattern) I ∈ Gexprs cmlPEG ∧ nt (mkNT nPatternList) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nPtuple) I ∈ Gexprs cmlPEG ∧ nt (mkNT nLetDec) I ∈ Gexprs cmlPEG ∧ nt (mkNT nLetDecs) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nDecl) I ∈ Gexprs cmlPEG ∧ nt (mkNT nTypeAbbrevDec) I ∈ Gexprs cmlPEG ∧ nt (mkNT nDecls) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nOptTypEqn) I ∈ Gexprs cmlPEG ∧ nt (mkNT nSpecLine) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nSpecLineList) I ∈ Gexprs cmlPEG ∧ nt (mkNT nSignatureValue) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nOptionalSignatureAscription) I ∈ Gexprs cmlPEG ∧ nt (mkNT nStructName) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nModPath) I ∈ Gexprs cmlPEG ∧ nt (mkNT nStructure) I ∈ Gexprs cmlPEG ∧
  nt (mkNT nTopLevelDecs) I ∈ Gexprs cmlPEG ∧ nt (mkNT nNonETopLevelDecs) I ∈ Gexprs cmlPEG -/
theorem NTS_in_PEG_exprs :
    peg.nt (gram.mkNT gram.nV) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nTyvarN) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nFQV) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nEapp) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nElist1) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nMultOps) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nAddOps) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nRelOps) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nListOps) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nCompOps) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nOpID) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nEliteral) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nEbase) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nEseq) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nEmult) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nEadd) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nElistop) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nErel) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nEcomp) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nEbefore) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nEtyped) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nElogicAND) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nElogicOR) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nEhandle) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nE) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nPEs) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nPE) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nPEsfx) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nAndFDecls) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nFDecl) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nPbaseList1) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nType) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nDType) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nTbase) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nPTbase) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nTypeList2) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nTypeList1) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nTbaseList) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nTyOp) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nUQTyOp) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nPType) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nTypeName) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nTyVarList) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nTypeDec) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nDtypeDecl) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nDconstructor) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nUQConstructorName) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nConstructorName) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nPbase) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nPapp) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nPcons) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nPas) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nPattern) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nPatternList) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nPtuple) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nLetDec) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nLetDecs) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nDecl) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nTypeAbbrevDec) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nDecls) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nOptTypEqn) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nSpecLine) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nSpecLineList) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nSignatureValue) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nOptionalSignatureAscription) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nStructName) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nModPath) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nStructure) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nTopLevelDecs) I ∈ peg.Gexprs cmlPEG ∧
    peg.nt (gram.mkNT gram.nNonETopLevelDecs) I ∈ peg.Gexprs cmlPEG := by
  repeat' apply And.intro
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nFQV) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nTyVarList) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nEbase) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nEmult) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nElist1) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nEmult) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nEadd) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nErel) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nElistop) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nEcomp) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nPbase) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nEbase) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nEapp) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nEseq) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nEadd) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nElistop) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nErel) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nEcomp) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nEbefore) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nEtyped) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nElogicAND) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nElogicOR) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nEhandle) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nE) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nElist1) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nEhandle) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nPEs) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nPE) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nLetDec) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nAndFDecls) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nPbaseList1) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nTypeList2) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nPType) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nDType) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nTbaseList) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nTbase) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nTypeList2) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nDconstructor) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nPTbase) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nTyOp) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nType) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nTypeAbbrevDec) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nTypeName) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nSpecLine) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nTypeDec) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nDtypeDecl) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nDconstructor) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nPapp) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nPbaseList1) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nPcons) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nPas) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nPattern) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nPEs) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nPatternList) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nPbase) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nLetDecs) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nLetDecs) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nDecls) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nDecl) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nStructure) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nSpecLine) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nSpecLineList) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nSignatureValue) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nOptionalSignatureAscription) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nStructure) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nModPath) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nLetDec) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nDecl) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nNonETopLevelDecs) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail
  · apply Aux.M3PartA.nt_in_rule (G := cmlPEG) rfl (mkNT nNonETopLevelDecs) (by rfl)
    repeat' first | exact List.Mem.head _ | apply List.Mem.tail

end cmlPEG
