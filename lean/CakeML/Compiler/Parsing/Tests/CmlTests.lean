import CakeML.Compiler.Parsing.CmlPEG
import CakeML.Semantics.Gram
import CakeML.Semantics.CmlPtreeConversion
import CakeML.Semantics.LexerFun
import CakeML.Compiler.Parsing.LexerImpl
import CakeML.Compiler.Parsing.CmlParse

noncomputable section
open Classical
namespace cmlTests
open HOL ast gram tokens grammar location «namespace» mlstring

/- HOL4: Overload ND = “λn l. Nd (mkNT n, l)” -/
abbrev ND {α β : Type} (n : MMLnonT) (l : β) := @Nd α MMLnonT β (mkNT n,l)

/- HOL4: Overload NN = ``λn. Nd (mkNT n,unknown_loc)`` -/
abbrev NN {τ : Type} (n : MMLnonT) := @Nd τ MMLnonT location.locs (mkNT n,unknown_loc)

/- HOL4: Overload Tf = ``λt. Lf (TK t,unknown_loc)`` -/
abbrev Tf (t : token) : mlptree := Lf (TOK t,unknown_loc)

/- HOL4: Overload Tfa = ``λs. Lf (TK (AlphaT s),unknown_loc)`` -/
abbrev Tfa (s : mlstring) := Tf (AlphaT s)

/- HOL4: Overload Tfs = ``λs. Lf (TK (SymbolT s),unknown_loc)`` -/
abbrev Tfs (s : mlstring) := Tf (SymbolT s)

/- HOL4: Overload EREL =
  ``λl. NN nE [NN nEhandle
                  [NN nElogicOR
                      [NN nElogicAND
                          [NN nEtyped [NN nEbefore [NN nEcomp l]]]]]]`` -/
abbrev EREL {τ : Type} (l : List (parsetree τ MMLnonT location.locs)) :=
  NN nE [NN nEhandle [NN nElogicOR [NN nElogicAND [NN nEtyped [NN nEbefore [NN nEcomp l]]]]]]

/- HOL4: Overload EB = ``λl. EREL [NN nErel [NN nElistop [NN nEadd [NN nEmult [NN nEapp [NN nEbase l]]]]]]`` -/
abbrev EB {τ : Type} (l : List (parsetree τ MMLnonT location.locs)) :=
  EREL [NN nErel [NN nElistop [NN nEadd [NN nEmult [NN nEapp [NN nEbase l]]]]]]

/- HOL4: Overload OLDAPP = ``λt1 t2. App Opapp [t1; t2]`` -/
abbrev OLDAPP (a b : exp) := App Opapp [a,b]

/- HOL4: Overload vbinop = ``λopn a1 a2. App Opapp [App Opapp [Var opn; a1]; a2]`` -/
abbrev vbinop (n : «namespace».id modN varN) (x y : exp) := OLDAPP (OLDAPP (exp.Ident n) x) y

/- HOL4: Overload V = ``λvnm. Var (Short vnm)`` -/
abbrev V (n : varN) := exp.Ident (Short n)

/- HOL4: Overload Pc = ``λcnm. Pcon (SOME (Short cnm))`` -/
abbrev Pc (n : conN) := Pcon (some (Short n))

end cmlTests
