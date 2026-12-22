import CakeML.Semantics.Proofs.GramProps
import CakeML.Aux.M3PartD.FirstML

noncomputable section
open Classical

namespace cmlNTProps


open HOL gram NTproperties tokens mlstring

/- HOL4: ~p \/ q ⇔ p ⇒ q -/
theorem disjImpI (p q : Prop) :
    (¬ p ∨ q) ↔ (p → q) := by by_cases h : p <;> simp [h]

/- HOL4: firstSet cmlG (NN nUQTyOp::rest) =
  {AlphaT s | T} ∪ {SymbolT s | T} -/
theorem firstSet_nUQTyOp (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nUQTyOp :: rest) =
    (UNION (fun tk => ∃ s, tk = AlphaT s) (fun tk => ∃ s, tk = SymbolT s)) := by exact Aux.M3PartD.starts_nUQTyOp rest

/- HOL4: firstSet cmlG (NN nTyOp :: rest) =
  {AlphaT s | T} ∪ {SymbolT s | T} ∪ {LongidT s1 s2 | T} -/
theorem firstSet_nTyOp (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nTyOp :: rest) =
    (UNION (UNION (fun tk => ∃ s, tk = AlphaT s) (fun tk => ∃ s, tk = SymbolT s)) (fun tk => ∃ s1 s2, tk = LongidT s1 s2)) := by exact Aux.M3PartD.starts_nTyOp rest

/- HOL4: firstSet cmlG (NN nPTbase :: rest) =
  firstSet cmlG [NN nTyOp] ∪ {LparT} ∪ {TyvarT s | T} -/
theorem firstSet_nPTbase (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nPTbase :: rest) =
    (UNION (UNION (firstSet cmlG [NN nTyOp]) (LIST_TO_SET [LparT])) (fun tk => ∃ s, tk = TyvarT s)) := by exact Aux.M3PartD.starts_nPTbase rest

/- HOL4: firstSet cmlG (NN nTbaseList :: rest) =
  firstSet cmlG [NN nPTbase] ∪ firstSet cmlG rest -/
theorem firstSet_nTbaseList (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nTbaseList :: rest) =
    (UNION (firstSet cmlG [NN nPTbase]) (firstSet cmlG rest)) := by exact Aux.M3PartD.starts_nTbaseList rest

/- HOL4: firstSet cmlG [NT (mkNT nTyVarList)] = { TyvarT s | T } -/
theorem firstSet_nTyVarList :
    firstSet cmlG [grammar.NT (mkNT nTyVarList)] = (fun tk => ∃ s, tk = TyvarT s) := by exact Aux.M3PartD.starts_nTyVarList []

/- HOL4: firstSet cmlG (NN nModPath::rest) =
    {AlphaT s | s ≠ «»} ∪
    {LongidT path s | path,s | validModPath path ∧ validModName s} -/
theorem firstSet_nModPath (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nModPath :: rest) =
    (UNION (fun tk => ∃ s, tk = AlphaT s ∧ s ≠ (mlit "")) (fun tk => ∃ path s, tk = LongidT path s ∧ validModPath path ∧ validModName s)) := by exact Aux.M3PartD.starts_nModPath rest

/- HOL4: firstSet cmlG [NT (mkNT nLetDec)] = {ValT; FunT; OpenT} -/
theorem firstSet_nLetDec :
    firstSet cmlG [grammar.NT (mkNT nLetDec)] = (LIST_TO_SET [ValT, FunT, OpenT]) := by exact Aux.M3PartD.starts_nLetDec []

/- HOL4: firstSet cmlG [NT (mkNT nLetDecs)] = {ValT; FunT; OpenT; SemicolonT} -/
theorem firstSet_nLetDecs :
    firstSet cmlG [grammar.NT (mkNT nLetDecs)] = (LIST_TO_SET [ValT, FunT, OpenT, SemicolonT]) := by 
  funext tk
  simpa only [UNION, Aux.M3PartD.first_nil, or_false] using congrFun (Aux.M3PartD.starts_nLetDecs []) tk

/- HOL4: firstSet cmlG [NT (mkNT nTypeDec)] = {DatatypeT} -/
theorem firstSet_nTypeDec :
    firstSet cmlG [grammar.NT (mkNT nTypeDec)] = (LIST_TO_SET [DatatypeT]) := by exact Aux.M3PartD.starts_nTypeDec []

/- HOL4: firstSet cmlG [NT (mkNT nTypeAbbrevDec)] = {TypeT} -/
theorem firstSet_nTypeAbbrevDec :
    firstSet cmlG [grammar.NT (mkNT nTypeAbbrevDec)] = (LIST_TO_SET [TypeT]) := by exact Aux.M3PartD.starts_nTypeAbbrevDec []

/- HOL4: firstSet cmlG [NT (mkNT nStructure)] = {StructureT} -/
theorem firstSet_nStructure :
    firstSet cmlG [grammar.NT (mkNT nStructure)] = (LIST_TO_SET [StructureT]) := by exact Aux.M3PartD.starts_nStructure []

/- HOL4: firstSet cmlG [NT (mkNT nDecl)] =
  {ValT; FunT; DatatypeT;ExceptionT;TypeT;LocalT;OpenT;StructureT} -/
theorem firstSet_nDecl :
    firstSet cmlG [grammar.NT (mkNT nDecl)] =
    (LIST_TO_SET [ValT, FunT, DatatypeT, ExceptionT, TypeT, LocalT, OpenT, StructureT]) := by exact Aux.M3PartD.starts_nDecl []

/- HOL4: firstSet cmlG [NN nDecls] =
  {ValT; DatatypeT; FunT; SemicolonT; ExceptionT; TypeT; LocalT;OpenT;StructureT} -/
theorem firstSet_nDecls :
    firstSet cmlG [NN nDecls] =
    (LIST_TO_SET [ValT, DatatypeT, FunT, SemicolonT, ExceptionT, TypeT, LocalT, OpenT, StructureT]) := by 
  funext tk
  simpa only [UNION, Aux.M3PartD.first_nil, or_false] using congrFun (Aux.M3PartD.starts_nDecls []) tk

/- HOL4: IMAGE f (GSPEC (λa. (g a, P a))) = GSPEC (λa. (f (g a), P a)) -/
theorem IMAGE_GSPEC1 {α β γ : Type} (f : β → γ) (g : α → β) (P : α → Prop) :
    IMAGE f (GSPEC (fun a => (g a, P a))) = GSPEC (fun a => (f (g a), P a)) := by 
  funext y
  apply propext
  simp [IMAGE, GSPEC]
  grind

/- HOL4: BIGUNION (GSPEC (λa. {f a}, P a)) = GSPEC (λa. f a, P a) -/
theorem BIGUNION_singletons {α β : Type} (f : α → β) (P : α → Prop) :
    BIGUNION (GSPEC (fun a => (INSERT (f a) EMPTY, P a))) = GSPEC (fun a => (f a, P a)) := by 
  funext y
  apply propext
  simp only [BIGUNION, GSPEC, Prod.mk.injEq, true_iff]
  constructor
  · rintro ⟨_,⟨a,rfl,h⟩,hy⟩
    exact ⟨a,hy.elim id False.elim,h⟩
  · rintro ⟨a,rfl,h⟩
    exact ⟨_,⟨a,rfl,h⟩,Or.inl rfl⟩

/- HOL4: firstSet cmlG (NT (mkNT nMultOps)::rest) =
  {AlphaT «div»; AlphaT«mod»; StarT} ∪ {SymbolT s | validMultSym (explode s)} -/
theorem firstSet_nMultOps (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nMultOps) :: rest) =
    (UNION (LIST_TO_SET [AlphaT (mlit "div"), AlphaT (mlit "mod"), StarT]) (fun tk => ∃ s, tk = SymbolT s ∧ validMultSym (explode s))) := by exact Aux.M3PartD.starts_nMultOps rest

/- HOL4: firstSet cmlG (NT (mkNT nRelOps)::rest) =
  EqualsT INSERT {SymbolT s | validRelSym (explode s)} -/
theorem firstSet_nRelOps (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nRelOps) :: rest) =
    INSERT EqualsT (fun tk => ∃ s, tk = SymbolT s ∧ validRelSym (explode s)) := by exact Aux.M3PartD.starts_nRelOps rest

/- HOL4: firstSet cmlG (NT (mkNT nAddOps)::rest) = {SymbolT s | validAddSym (explode s)} -/
theorem firstSet_nAddOps (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nAddOps) :: rest) = (fun tk => ∃ s, tk = SymbolT s ∧ validAddSym (explode s)) := by exact Aux.M3PartD.starts_nAddOps rest

/- HOL4: firstSet cmlG (NT (mkNT nCompOps)::rest) = {AlphaT «o»; SymbolT «:=»} -/
theorem firstSet_nCompOps (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nCompOps) :: rest) = (LIST_TO_SET [AlphaT (mlit "o"), SymbolT (mlit ":=")]) := by exact Aux.M3PartD.starts_nCompOps rest

/- HOL4: firstSet cmlG (NT (mkNT nListOps)::rest) = {SymbolT s | validListSym (explode s)} -/
theorem firstSet_nListOps (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nListOps) :: rest) = (fun tk => ∃ s, tk = SymbolT s ∧ validListSym (explode s)) := by exact Aux.M3PartD.starts_nListOps rest

/- HOL4: firstSet cmlG [NT (mkNT nSpecLine)] =
  {ValT; DatatypeT; TypeT; ExceptionT} -/
theorem firstSet_nSpecLine :
    firstSet cmlG [grammar.NT (mkNT nSpecLine)] =
    (LIST_TO_SET [ValT, DatatypeT, TypeT, ExceptionT]) := by exact Aux.M3PartD.starts_nSpecLine []

/- HOL4: firstSet cmlG [NT (mkNT nSpecLineList)] =
  {ValT; DatatypeT; TypeT; SemicolonT; ExceptionT} -/
theorem firstSet_nSpecLineList :
    firstSet cmlG [grammar.NT (mkNT nSpecLineList)] =
    (LIST_TO_SET [ValT, DatatypeT, TypeT, SemicolonT, ExceptionT]) := by 
  funext tk
  simpa only [UNION, Aux.M3PartD.first_nil, or_false] using congrFun (Aux.M3PartD.starts_nSpecLineList []) tk

/- HOL4: firstSet cmlG (NN nV:: rest) =
  { AlphaT s | s ≠ «» ∧ ¬isUpper (strsub s 0) ∧ s ≠ «before» ∧ s ≠ «div» ∧
               s ≠ «mod» ∧ s ≠ «o»} ∪
                                    { SymbolT s | validPrefixSym (explode s) } -/
theorem firstSet_nV (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nV:: rest) =
    (UNION (fun tk => ∃ s, tk = AlphaT s ∧ s ≠ (mlit "") ∧ ¬ isUpper (strsub s 0) ∧ s ≠ (mlit "before") ∧ s ≠ (mlit "div") ∧
    s ≠ (mlit "mod") ∧ s ≠ (mlit "o")) (fun tk => ∃ s, tk = SymbolT s ∧ validPrefixSym (explode s))) := by exact Aux.M3PartD.starts_nV rest

/- HOL4: firstSet cmlG [NT (mkNT nFQV)] =
  firstSet cmlG [NT (mkNT nV)] ∪
           { LongidT m i | (m,i) | i ≠ «» ∧ (isAlpha (strsub i 0) ⇒ ¬isUpper (strsub i 0))} -/
theorem firstSet_nFQV :
    firstSet cmlG [grammar.NT (mkNT nFQV)] =
    (UNION (firstSet cmlG [grammar.NT (mkNT nV)]) (fun tk => ∃ m i, tk = LongidT m i ∧ i ≠ (mlit "") ∧ (isAlpha (strsub i 0) → ¬ isUpper (strsub i 0)))) := by exact Aux.M3PartD.starts_nFQV []

/- HOL4: firstSet cmlG (NN nUQConstructorName :: rest) =
  { AlphaT s | s ≠ «» ∧ isUpper (strsub s 0) } -/
theorem firstSet_nUQConstructorName (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nUQConstructorName :: rest) =
    (fun tk => ∃ s, tk = AlphaT s ∧ s ≠ (mlit "") ∧ isUpper (strsub s 0)) := by exact Aux.M3PartD.starts_nUQConstructorName rest

/- HOL4: firstSet cmlG (NN nConstructorName :: rest) =
  { LongidT str s | (str,s) | s ≠ «» ∧ isAlpha (strsub s 0) ∧ isUpper (strsub s 0)} ∪
                                                                        { AlphaT s | s ≠ «» ∧ isUpper (strsub s 0) } -/
theorem firstSet_nConstructorName (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nConstructorName :: rest) =
    (UNION (fun tk => ∃ str s, tk = LongidT str s ∧ s ≠ (mlit "") ∧ isAlpha (strsub s 0) ∧ isUpper (strsub s 0)) (fun tk => ∃ s, tk = AlphaT s ∧ s ≠ (mlit "") ∧ isUpper (strsub s 0))) := by exact Aux.M3PartD.starts_nConstructorName rest

/- HOL4: mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ⇒
  (firstSetML cmlG sn (NN nConstructorName::rest) =
   firstSet cmlG [NN nConstructorName]) -/
theorem firstSetML_nConstructorName (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn →
    (firstSetML cmlG sn (NN nConstructorName :: rest) =
    firstSet cmlG [NN nConstructorName]) := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nConstructorName _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]

/- HOL4: mkNT nV ∉ sn ⇒
  (firstSetML cmlG sn (NN nV::rest) = firstSet cmlG [NN nV]) -/
theorem firstSetML_nV (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nV ∉ sn →
    (firstSetML cmlG sn (NN nV :: rest) = firstSet cmlG [NN nV]) := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nV _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]

/- HOL4: mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ⇒
  (firstSetML cmlG sn (NN nFQV::rest) = firstSet cmlG [NN nFQV]) -/
theorem firstSetML_nFQV (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn →
    (firstSetML cmlG sn (NN nFQV :: rest) = firstSet cmlG [NN nFQV]) := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nFQV _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]

/- HOL4: firstSet cmlG [NT (mkNT nEtuple)] = {LparT} -/
theorem firstSet_nEtuple :
    firstSet cmlG [grammar.NT (mkNT nEtuple)] = (LIST_TO_SET [LparT]) := by exact Aux.M3PartD.starts_nEtuple []

/- HOL4: firstSet cmlG [NT (mkNT nEliteral)] =
  {IntT i | T} ∪ {StringT s | T} ∪ {CharT c | T} ∪ {WordT w | T} ∪
               {FFIT s | T} -/
theorem firstSet_nEliteral :
    firstSet cmlG [grammar.NT (mkNT nEliteral)] =
    (UNION (UNION (UNION (UNION (fun tk => ∃ i, tk = IntT i) (fun tk => ∃ s, tk = StringT s)) (fun tk => ∃ c, tk = CharT c)) (fun tk => ∃ w, tk = WordT w)) (fun tk => ∃ s, tk = FFIT s)) := by exact Aux.M3PartD.starts_nEliteral []

/- HOL4: mkNT nEliteral ∉ sn ⇒
  firstSetML cmlG sn (NT (mkNT nEliteral)::rest) =
  firstSet cmlG [NT (mkNT nEliteral)] -/
theorem firstSetML_nEliteral (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nEliteral ∉ sn →
    firstSetML cmlG sn (grammar.NT (mkNT nEliteral) :: rest) =
    firstSet cmlG [grammar.NT (mkNT nEliteral)] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nEliteral _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]

/- HOL4: firstSet cmlG [NT (mkNT nEbase)] =
  {LetT; LparT; LbrackT; OpT} ∪ firstSet cmlG [NT (mkNT nFQV)] ∪
                              firstSet cmlG [NT (mkNT nEliteral)] ∪
                              firstSet cmlG [NT (mkNT nConstructorName)] -/
theorem firstSet_nEbase :
    firstSet cmlG [grammar.NT (mkNT nEbase)] =
    (UNION (UNION (UNION (LIST_TO_SET [LetT, LparT, LbrackT, OpT]) (firstSet cmlG [grammar.NT (mkNT nFQV)])) (firstSet cmlG [grammar.NT (mkNT nEliteral)])) (firstSet cmlG [grammar.NT (mkNT nConstructorName)])) := by exact Aux.M3PartD.starts_nEbase []

/- HOL4: mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
  mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEliteral ∉ sn ⇒
  firstSetML cmlG sn (NT (mkNT nEbase)::rest) =
  firstSet cmlG [NT (mkNT nEbase)] -/
theorem firstSetML_nEbase (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
    mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEliteral ∉ sn →
    firstSetML cmlG sn (grammar.NT (mkNT nEbase) :: rest) =
    firstSet cmlG [grammar.NT (mkNT nEbase)] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nEbase _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]

/- HOL4: firstSet cmlG [NT (mkNT nEapp)] = firstSet cmlG [NT (mkNT nEbase)] -/
theorem firstSet_nEapp :
    firstSet cmlG [grammar.NT (mkNT nEapp)] = firstSet cmlG [grammar.NT (mkNT nEbase)] := by exact Aux.M3PartD.starts_nEapp []

/- HOL4: mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
  mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
  mkNT nEliteral ∉ sn
  ⇒
  firstSetML cmlG sn (NT (mkNT nEapp) :: rest) =
  firstSet cmlG [NT(mkNT nEbase)] -/
theorem firstSetML_nEapp (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
    mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
    mkNT nEliteral ∉ sn
    →
    firstSetML cmlG sn (grammar.NT (mkNT nEapp) :: rest) =
    firstSet cmlG [grammar.NT (mkNT nEbase)] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nEapp _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nEapp []

/- HOL4: firstSet cmlG [NT (mkNT nEmult)] = firstSet cmlG [NT (mkNT nEbase)] -/
theorem firstSet_nEmult :
    firstSet cmlG [grammar.NT (mkNT nEmult)] = firstSet cmlG [grammar.NT (mkNT nEbase)] := by exact Aux.M3PartD.starts_nEmult []

/- HOL4: mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
  mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
  mkNT nEmult ∉ sn ∧ mkNT nEliteral ∉ sn
  ⇒
  firstSetML cmlG sn (NT (mkNT nEmult) :: rest) =
  firstSet cmlG [NT (mkNT nEbase)] -/
theorem firstSetML_nEmult (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
    mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
    mkNT nEmult ∉ sn ∧ mkNT nEliteral ∉ sn
    →
    firstSetML cmlG sn (grammar.NT (mkNT nEmult) :: rest) =
    firstSet cmlG [grammar.NT (mkNT nEbase)] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nEmult _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nEmult []

/- HOL4: firstSet cmlG [NT (mkNT nEadd)] = firstSet cmlG [NT (mkNT nEbase)] -/
theorem firstSet_nEadd :
    firstSet cmlG [grammar.NT (mkNT nEadd)] = firstSet cmlG [grammar.NT (mkNT nEbase)] := by exact Aux.M3PartD.starts_nEadd []

/- HOL4: mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
  mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
  mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nEliteral ∉ sn⇒
  firstSetML cmlG sn (NT (mkNT nEadd) :: rest) =
  firstSet cmlG [NT(mkNT nEbase)] -/
theorem firstSetML_nEadd (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
    mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
    mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nEliteral ∉ sn → 
    firstSetML cmlG sn (grammar.NT (mkNT nEadd) :: rest) =
    firstSet cmlG [grammar.NT (mkNT nEbase)] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nEadd _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nEadd []

/- HOL4: firstSet cmlG (NT (mkNT nElistop)::rest) =
  firstSet cmlG [NT (mkNT nEbase)] -/
theorem firstSet_nElistop (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nElistop) :: rest) =
    firstSet cmlG [grammar.NT (mkNT nEbase)] := by exact Aux.M3PartD.starts_nElistop rest

/- HOL4: mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
  mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
  mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nElistop ∉ sn ∧
  mkNT nEliteral ∉ sn
  ⇒
  firstSetML cmlG sn (NT (mkNT nElistop) :: rest) =
  firstSet cmlG [NT(mkNT nEbase)] -/
theorem firstSetML_nElistop (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
    mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
    mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nElistop ∉ sn ∧
    mkNT nEliteral ∉ sn
    →
    firstSetML cmlG sn (grammar.NT (mkNT nElistop) :: rest) =
    firstSet cmlG [grammar.NT (mkNT nEbase)] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nElistop _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nElistop []

/- HOL4: firstSet cmlG (NT(mkNT nErel)::rest) = firstSet cmlG [NT (mkNT nEbase)] -/
theorem firstSet_nErel (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nErel) :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by exact Aux.M3PartD.starts_nErel rest

/- HOL4: mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
  mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
  mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nElistop ∉ sn ∧
  mkNT nEliteral ∉ sn
  ⇒
  firstSetML cmlG sn (NT (mkNT nErel) :: rest) = firstSet cmlG [NN nEbase] -/
theorem firstSetML_nErel (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
    mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
    mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nElistop ∉ sn ∧
    mkNT nEliteral ∉ sn
    →
    firstSetML cmlG sn (grammar.NT (mkNT nErel) :: rest) = firstSet cmlG [NN nEbase] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nErel _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nErel []

/- HOL4: firstSet cmlG (NT(mkNT nEcomp)::rest) = firstSet cmlG [NT (mkNT nEbase)] -/
theorem firstSet_nEcomp (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nEcomp) :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by exact Aux.M3PartD.starts_nEcomp rest

/- HOL4: mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
  mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
  mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nEcomp ∉ sn ∧
  mkNT nElistop ∉ sn ∧ mkNT nEliteral ∉ sn ⇒
  firstSetML cmlG sn (NT (mkNT nEcomp) :: rest) = firstSet cmlG [NN nEbase] -/
theorem firstSetML_nEcomp (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
    mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
    mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nEcomp ∉ sn ∧
    mkNT nElistop ∉ sn ∧ mkNT nEliteral ∉ sn →
    firstSetML cmlG sn (grammar.NT (mkNT nEcomp) :: rest) = firstSet cmlG [NN nEbase] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nEcomp _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nEcomp []

/- HOL4: firstSet cmlG (NT(mkNT nEbefore)::rest) =
  firstSet cmlG [NT (mkNT nEbase)] -/
theorem firstSet_nEbefore (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nEbefore) :: rest) =
    firstSet cmlG [grammar.NT (mkNT nEbase)] := by exact Aux.M3PartD.starts_nEbefore rest

/- HOL4: mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
  mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
  mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nEcomp ∉ sn ∧
  mkNT nEbefore ∉ sn ∧ mkNT nElistop ∉ sn ∧ mkNT nEliteral ∉ sn ⇒
  firstSetML cmlG sn (NT (mkNT nEbefore)::rest) = firstSet cmlG [NN nEbase] -/
theorem firstSetML_nEbefore (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
    mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
    mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nEcomp ∉ sn ∧
    mkNT nEbefore ∉ sn ∧ mkNT nElistop ∉ sn ∧ mkNT nEliteral ∉ sn →
    firstSetML cmlG sn (grammar.NT (mkNT nEbefore) :: rest) = firstSet cmlG [NN nEbase] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nEbefore _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nEbefore []

/- HOL4: firstSet cmlG (NT(mkNT nEtyped)::rest) = firstSet cmlG [NT (mkNT nEbase)] -/
theorem firstSet_nEtyped (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nEtyped) :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by exact Aux.M3PartD.starts_nEtyped rest

/- HOL4: mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
  mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
  mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nEcomp ∉ sn ∧
  mkNT nEbefore ∉ sn ∧ mkNT nEtyped ∉ sn ∧ mkNT nElistop ∉ sn ∧
  mkNT nEliteral ∉ sn
  ⇒
  firstSetML cmlG sn (NT (mkNT nEtyped)::rest) = firstSet cmlG [NN nEbase] -/
theorem firstSetML_nEtyped (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
    mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
    mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nEcomp ∉ sn ∧
    mkNT nEbefore ∉ sn ∧ mkNT nEtyped ∉ sn ∧ mkNT nElistop ∉ sn ∧
    mkNT nEliteral ∉ sn
    →
    firstSetML cmlG sn (grammar.NT (mkNT nEtyped) :: rest) = firstSet cmlG [NN nEbase] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nEtyped _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nEtyped []

/- HOL4: firstSet cmlG (NT(mkNT nElogicAND)::rest) = firstSet cmlG [NT (mkNT nEbase)] -/
theorem firstSet_nElogicAND (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nElogicAND) :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by exact Aux.M3PartD.starts_nElogicAND rest

/- HOL4: mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
  mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
  mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nEcomp ∉ sn ∧
  mkNT nEbefore ∉ sn ∧ mkNT nEtyped ∉ sn ∧ mkNT nElogicAND ∉ sn ∧
  mkNT nElistop ∉ sn ∧ mkNT nEliteral ∉ sn
  ⇒
  firstSetML cmlG sn (NT (mkNT nElogicAND)::rest) =
  firstSet cmlG [NN nEbase] -/
theorem firstSetML_nElogicAND (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
    mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
    mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nEcomp ∉ sn ∧
    mkNT nEbefore ∉ sn ∧ mkNT nEtyped ∉ sn ∧ mkNT nElogicAND ∉ sn ∧
    mkNT nElistop ∉ sn ∧ mkNT nEliteral ∉ sn
    →
    firstSetML cmlG sn (grammar.NT (mkNT nElogicAND) :: rest) =
    firstSet cmlG [NN nEbase] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nElogicAND _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nElogicAND []

/- HOL4: firstSet cmlG (NT(mkNT nElogicOR)::rest) = firstSet cmlG [NT (mkNT nEbase)] -/
theorem firstSet_nElogicOR (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nElogicOR) :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by exact Aux.M3PartD.starts_nElogicOR rest

/- HOL4: mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
  mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
  mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nEcomp ∉ sn ∧
  mkNT nEbefore ∉ sn ∧ mkNT nEtyped ∉ sn ∧ mkNT nElogicAND ∉ sn ∧
  mkNT nElogicOR ∉ sn ∧ mkNT nElistop ∉ sn ∧ mkNT nEliteral ∉ sn
  ⇒
  firstSetML cmlG sn (NT (mkNT nElogicOR)::rest) =
  firstSet cmlG [NN nEbase] -/
theorem firstSetML_nElogicOR (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
    mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
    mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nEcomp ∉ sn ∧
    mkNT nEbefore ∉ sn ∧ mkNT nEtyped ∉ sn ∧ mkNT nElogicAND ∉ sn ∧
    mkNT nElogicOR ∉ sn ∧ mkNT nElistop ∉ sn ∧ mkNT nEliteral ∉ sn
    →
    firstSetML cmlG sn (grammar.NT (mkNT nElogicOR) :: rest) =
    firstSet cmlG [NN nEbase] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nElogicOR _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nElogicOR []

/- HOL4: firstSet cmlG (NT(mkNT nEhandle)::rest) = firstSet cmlG [NT (mkNT nEbase)] -/
theorem firstSet_nEhandle (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nEhandle) :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by exact Aux.M3PartD.starts_nEhandle rest

/- HOL4: mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
  mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
  mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nEcomp ∉ sn ∧
  mkNT nEbefore ∉ sn ∧ mkNT nEtyped ∉ sn ∧ mkNT nElogicAND ∉ sn ∧
  mkNT nElogicOR ∉ sn ∧ mkNT nEhandle ∉ sn ∧ mkNT nElistop ∉ sn ∧
  mkNT nEliteral ∉ sn
  ⇒
  firstSetML cmlG sn (NT (mkNT nEhandle)::rest) =
  firstSet cmlG [NN nEbase] -/
theorem firstSetML_nEhandle (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
    mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
    mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nEcomp ∉ sn ∧
    mkNT nEbefore ∉ sn ∧ mkNT nEtyped ∉ sn ∧ mkNT nElogicAND ∉ sn ∧
    mkNT nElogicOR ∉ sn ∧ mkNT nEhandle ∉ sn ∧ mkNT nElistop ∉ sn ∧
    mkNT nEliteral ∉ sn
    →
    firstSetML cmlG sn (grammar.NT (mkNT nEhandle) :: rest) =
    firstSet cmlG [NN nEbase] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nEhandle _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nEhandle []

/- HOL4: firstSet cmlG (NT(mkNT nE)::rest) =
  firstSet cmlG [NT (mkNT nEbase)] ∪ {IfT; CaseT; FnT; RaiseT} -/
theorem firstSet_nE (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nE) :: rest) =
    (UNION (firstSet cmlG [grammar.NT (mkNT nEbase)]) (LIST_TO_SET [IfT, CaseT, FnT, RaiseT])) := by exact Aux.M3PartD.starts_nE rest

/- HOL4: firstSet cmlG [NN nTopLevelDecs] =
  {ValT; FunT; SemicolonT; DatatypeT; StructureT; ExceptionT; TypeT;
   LocalT; OpenT} ∪
           firstSet cmlG [NT (mkNT nE)] -/
theorem firstSet_nTopLevelDecs :
    firstSet cmlG [NN nTopLevelDecs] =
    (UNION (LIST_TO_SET [ValT, FunT, SemicolonT, DatatypeT, StructureT, ExceptionT, TypeT, LocalT, OpenT]) (firstSet cmlG [grammar.NT (mkNT nE)])) := by 
  funext tk
  simpa only [UNION, Aux.M3PartD.first_nil, or_false] using congrFun (Aux.M3PartD.starts_nTopLevelDecs []) tk

/- HOL4: firstSet cmlG [NN nNonETopLevelDecs] =
  {ValT; FunT; SemicolonT; DatatypeT; StructureT; ExceptionT; TypeT;
   LocalT; OpenT} -/
theorem firstSet_nNonETopLevelDecs :
    firstSet cmlG [NN nNonETopLevelDecs] =
    (LIST_TO_SET [ValT, FunT, SemicolonT, DatatypeT, StructureT, ExceptionT, TypeT, LocalT, OpenT]) := by 
  funext tk
  simpa only [UNION, Aux.M3PartD.first_nil, or_false] using congrFun (Aux.M3PartD.starts_nNonETopLevelDecs []) tk

/- HOL4: firstSet cmlG (NN nEseq :: rest) = firstSet cmlG [NN nE] -/
theorem firstSet_nEseq (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nEseq :: rest) = firstSet cmlG [NN nE] := by exact Aux.M3PartD.starts_nEseq rest

/- HOL4: ValT ∉ firstSet cmlG (NT (mkNT nE) :: rest) ∧
  StructureT ∉ firstSet cmlG (NT (mkNT nE) :: rest) ∧
  FunT ∉ firstSet cmlG (NT (mkNT nE) :: rest) ∧
  DatatypeT ∉ firstSet cmlG (NT (mkNT nE) :: rest) ∧
  ExceptionT ∉ firstSet cmlG (NT (mkNT nE) :: rest) ∧
  SemicolonT ∉ firstSet cmlG (NT (mkNT nE) :: rest) ∧
  RparT ∉ firstSet cmlG (NN nE :: rest) ∧
  RbrackT ∉ firstSet cmlG (NN nE :: rest) ∧
  OpenT ∉ firstSet cmlG (NN nE :: rest) ∧
  TypeT ∉ firstSet cmlG (NN nE :: rest) -/
theorem NOTIN_firstSet_nE (rest : List (grammar.symbol token MMLnonT)) :
    ValT ∉ firstSet cmlG (grammar.NT (mkNT nE) :: rest) ∧
    StructureT ∉ firstSet cmlG (grammar.NT (mkNT nE) :: rest) ∧
    FunT ∉ firstSet cmlG (grammar.NT (mkNT nE) :: rest) ∧
    DatatypeT ∉ firstSet cmlG (grammar.NT (mkNT nE) :: rest) ∧
    ExceptionT ∉ firstSet cmlG (grammar.NT (mkNT nE) :: rest) ∧
    SemicolonT ∉ firstSet cmlG (grammar.NT (mkNT nE) :: rest) ∧
    RparT ∉ firstSet cmlG (NN nE :: rest) ∧
    RbrackT ∉ firstSet cmlG (NN nE :: rest) ∧
    OpenT ∉ firstSet cmlG (NN nE :: rest) ∧
    TypeT ∉ firstSet cmlG (NN nE :: rest) := by 
  have mem_set (x : token) (s : set token) : (x ∈ s) ↔ s x := Iff.rfl
  simp only [mem_set, Aux.M3PartD.starts_nE, Aux.M3PartD.starts_nEbase, Aux.M3PartD.starts_nFQV, Aux.M3PartD.starts_nV, Aux.M3PartD.starts_nConstructorName, Aux.M3PartD.starts_nEliteral, UNION, LIST_TO_SET]
  simp [validPrefixSym, mlit, explode_implode, List.Mem] <;>
    change lit "::" ≠ lit "~" ∧ ¬ (CHR 33 = CHR 58 ∧ True) ∧ ¬ (CHR 63 = CHR 58 ∧ True) <;> decide

/- HOL4: mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
  mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
  mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nEcomp ∉ sn ∧
  mkNT nEbefore ∉ sn ∧ mkNT nEtyped ∉ sn ∧ mkNT nElogicAND ∉ sn ∧
  mkNT nElogicOR ∉ sn ∧ mkNT nEhandle ∉ sn ∧ mkNT nE ∉ sn ∧
  mkNT nElistop ∉ sn ∧ mkNT nEliteral ∉ sn ⇒
  firstSetML cmlG sn (NT (mkNT nE)::rest) = firstSet cmlG [NN nE] -/
theorem firstSetML_nE (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nConstructorName ∉ sn ∧ mkNT nUQConstructorName ∉ sn ∧
    mkNT nEbase ∉ sn ∧ mkNT nFQV ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nEapp ∉ sn ∧
    mkNT nEmult ∉ sn ∧ mkNT nEadd ∉ sn ∧ mkNT nErel ∉ sn ∧ mkNT nEcomp ∉ sn ∧
    mkNT nEbefore ∉ sn ∧ mkNT nEtyped ∉ sn ∧ mkNT nElogicAND ∉ sn ∧
    mkNT nElogicOR ∉ sn ∧ mkNT nEhandle ∉ sn ∧ mkNT nE ∉ sn ∧
    mkNT nElistop ∉ sn ∧ mkNT nEliteral ∉ sn →
    firstSetML cmlG sn (grammar.NT (mkNT nE) :: rest) = firstSet cmlG [NN nE] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nE _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]

/- HOL4: firstSet cmlG (NT (mkNT nElist1)::rest) = firstSet cmlG [NT (mkNT nE)] -/
theorem firstSet_nElist1 (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nElist1) :: rest) = firstSet cmlG [grammar.NT (mkNT nE)] := by exact Aux.M3PartD.starts_nElist1 rest

/- HOL4: firstSet cmlG (NT (mkNT nElist2)::rest) = firstSet cmlG [NT (mkNT nE)] -/
theorem firstSet_nElist2 (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (grammar.NT (mkNT nElist2) :: rest) = firstSet cmlG [grammar.NT (mkNT nE)] := by exact Aux.M3PartD.starts_nElist2 rest

/- HOL4: mkNT nPtuple ∉ sn ⇒ (firstSetML cmlG sn (NN nPtuple :: rest) = {LparT}) -/
theorem firstSetML_nPtuple (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nPtuple ∉ sn → (firstSetML cmlG sn (NN nPtuple :: rest) = (LIST_TO_SET [LparT])) := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nPtuple _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nPtuple []

/- HOL4: firstSet cmlG (NN nPtuple :: rest) = {LparT} -/
theorem firstSet_nPtuple (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nPtuple :: rest) = (LIST_TO_SET [LparT]) := by exact Aux.M3PartD.starts_nPtuple rest

/- HOL4: firstSet cmlG (NN nPbase :: rest) =
  {LparT; UnderbarT; LbrackT; OpT} ∪ {IntT i | T } ∪ {StringT s | T } ∪
                                   {CharT c | T } ∪
                                   firstSet cmlG [NN nConstructorName] ∪ firstSet cmlG [NN nV] -/
theorem firstSet_nPbase (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nPbase :: rest) =
    (UNION (UNION (UNION (UNION (UNION (LIST_TO_SET [LparT, UnderbarT, LbrackT, OpT]) (fun tk => ∃ i, tk = IntT i)) (fun tk => ∃ s, tk = StringT s)) (fun tk => ∃ c, tk = CharT c)) (firstSet cmlG [NN nConstructorName])) (firstSet cmlG [NN nV])) := by exact Aux.M3PartD.starts_nPbase rest

/- HOL4: mkNT nPbase ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nConstructorName ∉ sn ∧
  mkNT nUQConstructorName ∉ sn ∧ mkNT nPtuple ∉ sn ⇒
  firstSetML cmlG sn (NN nPbase :: rest) = firstSet cmlG [NN nPbase] -/
theorem firstSetML_nPbase (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nPbase ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nConstructorName ∉ sn ∧
    mkNT nUQConstructorName ∉ sn ∧ mkNT nPtuple ∉ sn →
    firstSetML cmlG sn (NN nPbase :: rest) = firstSet cmlG [NN nPbase] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nPbase _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]

/- HOL4: firstSet cmlG (NN nPConApp :: rest) =
  firstSet cmlG [NN nConstructorName] -/
theorem firstSet_nPConApp (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nPConApp :: rest) =
    firstSet cmlG [NN nConstructorName] := by exact Aux.M3PartD.starts_nPConApp rest

/- HOL4: mkNT nConstructorName ∉ sn ∧ mkNT nPConApp ∉ sn ∧
  mkNT nUQConstructorName ∉ sn ⇒
  firstSetML cmlG sn (NN nPConApp :: rest) =
  firstSet cmlG [NN nConstructorName] -/
theorem firstSetML_nPConApp (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nConstructorName ∉ sn ∧ mkNT nPConApp ∉ sn ∧
    mkNT nUQConstructorName ∉ sn →
    firstSetML cmlG sn (NN nPConApp :: rest) =
    firstSet cmlG [NN nConstructorName] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nPConApp _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nPConApp []

/- HOL4: firstSet cmlG (NN nPapp :: rest) = firstSet cmlG [NN nPbase] -/
theorem firstSet_nPapp (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nPapp :: rest) = firstSet cmlG [NN nPbase] := by exact Aux.M3PartD.starts_nPapp rest

/- HOL4: mkNT nPbase ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nConstructorName ∉ sn ∧
  mkNT nUQConstructorName ∉ sn ∧ mkNT nPtuple ∉ sn ∧ mkNT nPapp ∉ sn ∧
  mkNT nPConApp ∉ sn ⇒
  firstSetML cmlG sn (NN nPapp :: rest) = firstSet cmlG [NN nPbase] -/
theorem firstSetML_nPapp (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nPbase ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nConstructorName ∉ sn ∧
    mkNT nUQConstructorName ∉ sn ∧ mkNT nPtuple ∉ sn ∧ mkNT nPapp ∉ sn ∧
    mkNT nPConApp ∉ sn →
    firstSetML cmlG sn (NN nPapp :: rest) = firstSet cmlG [NN nPbase] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nPapp _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nPapp []

/- HOL4: firstSet cmlG (NN nPcons :: rest) = firstSet cmlG [NN nPbase] -/
theorem firstSet_nPcons (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nPcons :: rest) = firstSet cmlG [NN nPbase] := by exact Aux.M3PartD.starts_nPcons rest

/- HOL4: mkNT nPbase ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nConstructorName ∉ sn ∧
  mkNT nUQConstructorName ∉ sn ∧ mkNT nPtuple ∉ sn ∧ mkNT nPapp ∉ sn ∧
  mkNT nPcons ∉ sn ∧ mkNT nPConApp ∉ sn ⇒
  firstSetML cmlG sn (NN nPcons :: rest) = firstSet cmlG [NN nPbase] -/
theorem firstSetML_nPcons (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nPbase ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nConstructorName ∉ sn ∧
    mkNT nUQConstructorName ∉ sn ∧ mkNT nPtuple ∉ sn ∧ mkNT nPapp ∉ sn ∧
    mkNT nPcons ∉ sn ∧ mkNT nPConApp ∉ sn →
    firstSetML cmlG sn (NN nPcons :: rest) = firstSet cmlG [NN nPbase] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nPcons _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nPcons []

/- HOL4: firstSet cmlG (NN nPas :: rest) = firstSet cmlG [NN nPbase] -/
theorem firstSet_nPas (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nPas :: rest) = firstSet cmlG [NN nPbase] := by exact Aux.M3PartD.starts_nPas rest

/- HOL4: mkNT nPbase ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nConstructorName ∉ sn ∧
  mkNT nUQConstructorName ∉ sn ∧ mkNT nPtuple ∉ sn ∧ mkNT nPapp ∉ sn ∧
  mkNT nPcons ∉ sn ∧ mkNT nPConApp ∉ sn ∧ mkNT nPas ∉ sn ⇒
  firstSetML cmlG sn (NN nPas :: rest) = firstSet cmlG [NN nPbase] -/
theorem firstSetML_nPas (rest : List (grammar.symbol token MMLnonT)) (sn : set gram.NT) :
    mkNT nPbase ∉ sn ∧ mkNT nV ∉ sn ∧ mkNT nConstructorName ∉ sn ∧
    mkNT nUQConstructorName ∉ sn ∧ mkNT nPtuple ∉ sn ∧ mkNT nPapp ∉ sn ∧
    mkNT nPcons ∉ sn ∧ mkNT nPConApp ∉ sn ∧ mkNT nPas ∉ sn →
    firstSetML cmlG sn (NN nPas :: rest) = firstSet cmlG [NN nPbase] := by 
  intro h
  unfold firstSetML
  rw [Aux.M3PartD.grammar_fuel, Aux.M3PartD.computes_nPas _ sn (by decide)
    (by simpa [Aux.M3PartD.allowed] using h) rest]
  exact Aux.M3PartD.starts_nPas []

/- HOL4: firstSet cmlG (NN nPattern :: rest) = firstSet cmlG [NN nPbase] -/
theorem firstSet_nPattern (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nPattern :: rest) = firstSet cmlG [NN nPbase] := by exact Aux.M3PartD.starts_nPattern rest

/- HOL4: firstSet cmlG (NN nPatternList :: rest) = firstSet cmlG [NN nPattern] -/
theorem firstSet_nPatternList (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nPatternList :: rest) = firstSet cmlG [NN nPattern] := by exact Aux.M3PartD.starts_nPatternList rest

/- HOL4: firstSet cmlG (NN nPbaseList1 :: rest) = firstSet cmlG [NN nPbase] -/
theorem firstSet_nPbaseList1 (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nPbaseList1 :: rest) = firstSet cmlG [NN nPbase] := by exact Aux.M3PartD.starts_nPbaseList1 rest

/- HOL4: firstSet cmlG (NN nPEsfx :: rest) =
  BarT INSERT HandleT INSERT firstSet cmlG rest -/
theorem firstSet_nPEsfx (rest : List (grammar.symbol token MMLnonT)) :
    firstSet cmlG (NN nPEsfx :: rest) =
    INSERT BarT (INSERT HandleT (firstSet cmlG rest)) := by exact Aux.M3PartD.starts_nPEsfx rest

/- HOL4: CommaT ∉ firstSet cmlG [NN nV] ∧ LparT ∉ firstSet cmlG [NN nV] ∧
  RparT ∉ firstSet cmlG [NN nV] ∧ UnderbarT ∉ firstSet cmlG [NN nV] ∧
  BarT ∉ firstSet cmlG [NN nV] ∧ OpT ∉ firstSet cmlG [NN nV] ∧
  FnT ∉ firstSet cmlG [NN nV] ∧ IfT ∉ firstSet cmlG [NN nV] ∧
  EqualsT ∉ firstSet cmlG [NN nV] ∧ DarrowT ∉ firstSet cmlG [NN nV] ∧
  ValT ∉ firstSet cmlG [NN nV] ∧
  ExceptionT ∉ firstSet cmlG [NN nV] ∧
  EndT ∉ firstSet cmlG [NN nV] ∧
  AndT ∉ firstSet cmlG [NN nV] ∧
  FFIT s ∉ firstSet cmlG [NN nV] ∧
  FunT ∉ firstSet cmlG [NN nV] ∧
  LbrackT ∉ firstSet cmlG [NN nV] ∧
  LocalT ∉ firstSet cmlG [NN nV] ∧
  RbrackT ∉ firstSet cmlG [NN nV] ∧
  InT ∉ firstSet cmlG [NN nV] ∧
  IntT i ∉ firstSet cmlG [NN nV] ∧
  StringT s ∉ firstSet cmlG [NN nV] ∧
  CharT c ∉ firstSet cmlG [NN nV] ∧
  ThenT ∉ firstSet cmlG [NN nV] ∧
  ElseT ∉ firstSet cmlG [NN nV] ∧
  CaseT ∉ firstSet cmlG [NN nV] ∧
  LetT ∉ firstSet cmlG [NN nV] ∧
  OfT ∉ firstSet cmlG [NN nV] ∧
  RaiseT ∉ firstSet cmlG [NN nV] ∧
  DatatypeT ∉ firstSet cmlG [NN nV] ∧
  TypeT ∉ firstSet cmlG [NN nV] ∧
  SemicolonT ∉ firstSet cmlG [NN nV] ∧ ColonT ∉ firstSet cmlG [NN nV] ∧
  OpenT ∉ firstSet cmlG [NN nV] ∧
  StructureT ∉ firstSet cmlG [NN nV] ∧ WordT w ∉ firstSet cmlG [NN nV] ∧
  SymbolT «::» ∉ firstSet cmlG [NN nV] ∧
  HandleT ∉ firstSet cmlG [NN nV] -/
theorem NOTIN_firstSet_nV (s : mlstring) (i : Int) (c : char) (w : Nat) :
    CommaT ∉ firstSet cmlG [NN nV] ∧ LparT ∉ firstSet cmlG [NN nV] ∧
    RparT ∉ firstSet cmlG [NN nV] ∧ UnderbarT ∉ firstSet cmlG [NN nV] ∧
    BarT ∉ firstSet cmlG [NN nV] ∧ OpT ∉ firstSet cmlG [NN nV] ∧
    FnT ∉ firstSet cmlG [NN nV] ∧ IfT ∉ firstSet cmlG [NN nV] ∧
    EqualsT ∉ firstSet cmlG [NN nV] ∧ DarrowT ∉ firstSet cmlG [NN nV] ∧
    ValT ∉ firstSet cmlG [NN nV] ∧
    ExceptionT ∉ firstSet cmlG [NN nV] ∧
    EndT ∉ firstSet cmlG [NN nV] ∧
    AndT ∉ firstSet cmlG [NN nV] ∧
    FFIT s ∉ firstSet cmlG [NN nV] ∧
    FunT ∉ firstSet cmlG [NN nV] ∧
    LbrackT ∉ firstSet cmlG [NN nV] ∧
    LocalT ∉ firstSet cmlG [NN nV] ∧
    RbrackT ∉ firstSet cmlG [NN nV] ∧
    InT ∉ firstSet cmlG [NN nV] ∧
    IntT i ∉ firstSet cmlG [NN nV] ∧
    StringT s ∉ firstSet cmlG [NN nV] ∧
    CharT c ∉ firstSet cmlG [NN nV] ∧
    ThenT ∉ firstSet cmlG [NN nV] ∧
    ElseT ∉ firstSet cmlG [NN nV] ∧
    CaseT ∉ firstSet cmlG [NN nV] ∧
    LetT ∉ firstSet cmlG [NN nV] ∧
    OfT ∉ firstSet cmlG [NN nV] ∧
    RaiseT ∉ firstSet cmlG [NN nV] ∧
    DatatypeT ∉ firstSet cmlG [NN nV] ∧
    TypeT ∉ firstSet cmlG [NN nV] ∧
    SemicolonT ∉ firstSet cmlG [NN nV] ∧ ColonT ∉ firstSet cmlG [NN nV] ∧
    OpenT ∉ firstSet cmlG [NN nV] ∧
    StructureT ∉ firstSet cmlG [NN nV] ∧ WordT w ∉ firstSet cmlG [NN nV] ∧
    SymbolT (mlit "::") ∉ firstSet cmlG [NN nV] ∧
    HandleT ∉ firstSet cmlG [NN nV] := by 
  have mem_set (x : token) (s : set token) : (x ∈ s) ↔ s x := Iff.rfl
  simp only [mem_set, Aux.M3PartD.starts_nFQV, Aux.M3PartD.starts_nV, UNION, LIST_TO_SET]
  simp [validPrefixSym, mlit, explode_implode, List.Mem] <;>
    change lit "::" ≠ lit "~" ∧ ¬ (CHR 33 = CHR 58 ∧ True) ∧ ¬ (CHR 63 = CHR 58 ∧ True) <;> decide

/- HOL4: AndT ∉ firstSet cmlG [NN nFQV] ∧
  BarT ∉ firstSet cmlG [NN nFQV] ∧
  CaseT ∉ firstSet cmlG [NN nFQV] ∧
  CharT c ∉ firstSet cmlG [NN nFQV] ∧
  ColonT ∉ firstSet cmlG [NN nFQV] ∧
  CommaT ∉ firstSet cmlG [NN nFQV] ∧
  DarrowT ∉ firstSet cmlG [NN nFQV] ∧
  DatatypeT ∉ firstSet cmlG [NN nFQV] ∧
  ElseT ∉ firstSet cmlG [NN nFQV] ∧
  EndT ∉ firstSet cmlG [NN nFQV] ∧
  EqualsT ∉ firstSet cmlG [NN nFQV] ∧
  ExceptionT ∉ firstSet cmlG [NN nFQV] ∧
  FFIT s ∉ firstSet cmlG [NN nFQV] ∧
  FnT ∉ firstSet cmlG [NN nFQV] ∧
  FunT ∉ firstSet cmlG [NN nFQV] ∧
  IfT ∉ firstSet cmlG [NN nFQV] ∧
  InT ∉ firstSet cmlG [NN nFQV] ∧
  IntT i ∉ firstSet cmlG [NN nFQV] ∧
  LbrackT ∉ firstSet cmlG [NN nFQV] ∧
  LetT ∉ firstSet cmlG [NN nFQV] ∧
  LocalT ∉ firstSet cmlG [NN nFQV] ∧
  LparT ∉ firstSet cmlG [NN nFQV] ∧
  OfT ∉ firstSet cmlG [NN nFQV] ∧
  OpenT ∉ firstSet cmlG [NN nFQV] ∧
  OpT ∉ firstSet cmlG [NN nFQV] ∧
  RaiseT ∉ firstSet cmlG [NN nFQV] ∧
  RbrackT ∉ firstSet cmlG [NN nFQV] ∧
  RparT ∉ firstSet cmlG [NN nFQV] ∧
  SemicolonT ∉ firstSet cmlG [NN nFQV] ∧
  StringT s ∉ firstSet cmlG [NN nFQV] ∧
  StructureT ∉ firstSet cmlG [NN nFQV] ∧
  ThenT ∉ firstSet cmlG [NN nFQV] ∧
  TypeT ∉ firstSet cmlG [NN nFQV] ∧
  UnderbarT ∉ firstSet cmlG [NN nFQV] ∧
  ValT ∉ firstSet cmlG [NN nFQV] ∧
  WordT w ∉ firstSet cmlG [NN nFQV] ∧
  HandleT ∉ firstSet cmlG [NN nV] -/
theorem NOTIN_firstSet_nFQV (s : mlstring) (i : Int) (c : char) (w : Nat) :
    AndT ∉ firstSet cmlG [NN nFQV] ∧
    BarT ∉ firstSet cmlG [NN nFQV] ∧
    CaseT ∉ firstSet cmlG [NN nFQV] ∧
    CharT c ∉ firstSet cmlG [NN nFQV] ∧
    ColonT ∉ firstSet cmlG [NN nFQV] ∧
    CommaT ∉ firstSet cmlG [NN nFQV] ∧
    DarrowT ∉ firstSet cmlG [NN nFQV] ∧
    DatatypeT ∉ firstSet cmlG [NN nFQV] ∧
    ElseT ∉ firstSet cmlG [NN nFQV] ∧
    EndT ∉ firstSet cmlG [NN nFQV] ∧
    EqualsT ∉ firstSet cmlG [NN nFQV] ∧
    ExceptionT ∉ firstSet cmlG [NN nFQV] ∧
    FFIT s ∉ firstSet cmlG [NN nFQV] ∧
    FnT ∉ firstSet cmlG [NN nFQV] ∧
    FunT ∉ firstSet cmlG [NN nFQV] ∧
    IfT ∉ firstSet cmlG [NN nFQV] ∧
    InT ∉ firstSet cmlG [NN nFQV] ∧
    IntT i ∉ firstSet cmlG [NN nFQV] ∧
    LbrackT ∉ firstSet cmlG [NN nFQV] ∧
    LetT ∉ firstSet cmlG [NN nFQV] ∧
    LocalT ∉ firstSet cmlG [NN nFQV] ∧
    LparT ∉ firstSet cmlG [NN nFQV] ∧
    OfT ∉ firstSet cmlG [NN nFQV] ∧
    OpenT ∉ firstSet cmlG [NN nFQV] ∧
    OpT ∉ firstSet cmlG [NN nFQV] ∧
    RaiseT ∉ firstSet cmlG [NN nFQV] ∧
    RbrackT ∉ firstSet cmlG [NN nFQV] ∧
    RparT ∉ firstSet cmlG [NN nFQV] ∧
    SemicolonT ∉ firstSet cmlG [NN nFQV] ∧
    StringT s ∉ firstSet cmlG [NN nFQV] ∧
    StructureT ∉ firstSet cmlG [NN nFQV] ∧
    ThenT ∉ firstSet cmlG [NN nFQV] ∧
    TypeT ∉ firstSet cmlG [NN nFQV] ∧
    UnderbarT ∉ firstSet cmlG [NN nFQV] ∧
    ValT ∉ firstSet cmlG [NN nFQV] ∧
    WordT w ∉ firstSet cmlG [NN nFQV] ∧
    HandleT ∉ firstSet cmlG [NN nV] := by 
  have mem_set (x : token) (s : set token) : (x ∈ s) ↔ s x := Iff.rfl
  simp only [mem_set, Aux.M3PartD.starts_nFQV, Aux.M3PartD.starts_nV, UNION, LIST_TO_SET]
  simp [validPrefixSym, mlit, explode_implode, List.Mem] <;>
    change lit "::" ≠ lit "~" ∧ ¬ (CHR 33 = CHR 58 ∧ True) ∧ ¬ (CHR 63 = CHR 58 ∧ True) <;> decide

/- HOL4: AndT ∉ firstSet cmlG [NN nConstructorName] ∧
  BarT ∉ firstSet cmlG [NN nConstructorName] ∧
  ColonT ∉ firstSet cmlG [NN nConstructorName] ∧
  CaseT ∉ firstSet cmlG [NN nConstructorName] ∧
  CharT c ∉ firstSet cmlG [NN nConstructorName] ∧
  CommaT ∉ firstSet cmlG [NN nConstructorName] ∧
  DarrowT ∉ firstSet cmlG [NN nConstructorName] ∧
  DatatypeT ∉ firstSet cmlG [NN nConstructorName] ∧
  ElseT ∉ firstSet cmlG [NN nConstructorName] ∧
  EndT ∉ firstSet cmlG [NN nConstructorName] ∧
  EqualsT ∉ firstSet cmlG [NN nConstructorName] ∧
  ExceptionT ∉ firstSet cmlG [NN nConstructorName] ∧
  FFIT s ∉ firstSet cmlG [NN nConstructorName] ∧
  FnT ∉ firstSet cmlG [NN nConstructorName] ∧
  FunT ∉ firstSet cmlG [NN nConstructorName] ∧
  IfT ∉ firstSet cmlG [NN nConstructorName] ∧
  InT ∉ firstSet cmlG [NN nConstructorName] ∧
  IntT i ∉ firstSet cmlG [NN nConstructorName] ∧
  LbrackT ∉ firstSet cmlG [NN nConstructorName] ∧
  LetT ∉ firstSet cmlG [NN nConstructorName] ∧
  LocalT ∉ firstSet cmlG [NN nConstructorName] ∧
  LparT ∉ firstSet cmlG [NN nConstructorName] ∧
  OfT ∉ firstSet cmlG [NN nConstructorName] ∧
  OpenT ∉ firstSet cmlG [NN nConstructorName] ∧
  OpT ∉ firstSet cmlG [NN nConstructorName] ∧
  RaiseT ∉ firstSet cmlG [NN nConstructorName] ∧
  RbrackT ∉ firstSet cmlG [NN nConstructorName] ∧
  RparT ∉ firstSet cmlG [NN nConstructorName] ∧
  SemicolonT ∉ firstSet cmlG [NN nConstructorName] ∧
  StringT s ∉ firstSet cmlG [NN nConstructorName] ∧
  StructureT ∉ firstSet cmlG [NN nConstructorName] ∧
  SymbolT «::» ∉ firstSet cmlG [NN nConstructorName] ∧
  SymbolT «ref» ∉ firstSet cmlG [NN nConstructorName] ∧
  ThenT ∉ firstSet cmlG [NN nConstructorName] ∧
  TypeT ∉ firstSet cmlG [NN nConstructorName] ∧
  UnderbarT ∉ firstSet cmlG [NN nConstructorName] ∧
  ValT ∉ firstSet cmlG [NN nConstructorName] ∧
  WordT w ∉ firstSet cmlG [NN nConstructorName] -/
theorem NOTIN_firstSet_nConstructorName (s : mlstring) (i : Int) (c : char) (w : Nat) :
    AndT ∉ firstSet cmlG [NN nConstructorName] ∧
    BarT ∉ firstSet cmlG [NN nConstructorName] ∧
    ColonT ∉ firstSet cmlG [NN nConstructorName] ∧
    CaseT ∉ firstSet cmlG [NN nConstructorName] ∧
    CharT c ∉ firstSet cmlG [NN nConstructorName] ∧
    CommaT ∉ firstSet cmlG [NN nConstructorName] ∧
    DarrowT ∉ firstSet cmlG [NN nConstructorName] ∧
    DatatypeT ∉ firstSet cmlG [NN nConstructorName] ∧
    ElseT ∉ firstSet cmlG [NN nConstructorName] ∧
    EndT ∉ firstSet cmlG [NN nConstructorName] ∧
    EqualsT ∉ firstSet cmlG [NN nConstructorName] ∧
    ExceptionT ∉ firstSet cmlG [NN nConstructorName] ∧
    FFIT s ∉ firstSet cmlG [NN nConstructorName] ∧
    FnT ∉ firstSet cmlG [NN nConstructorName] ∧
    FunT ∉ firstSet cmlG [NN nConstructorName] ∧
    IfT ∉ firstSet cmlG [NN nConstructorName] ∧
    InT ∉ firstSet cmlG [NN nConstructorName] ∧
    IntT i ∉ firstSet cmlG [NN nConstructorName] ∧
    LbrackT ∉ firstSet cmlG [NN nConstructorName] ∧
    LetT ∉ firstSet cmlG [NN nConstructorName] ∧
    LocalT ∉ firstSet cmlG [NN nConstructorName] ∧
    LparT ∉ firstSet cmlG [NN nConstructorName] ∧
    OfT ∉ firstSet cmlG [NN nConstructorName] ∧
    OpenT ∉ firstSet cmlG [NN nConstructorName] ∧
    OpT ∉ firstSet cmlG [NN nConstructorName] ∧
    RaiseT ∉ firstSet cmlG [NN nConstructorName] ∧
    RbrackT ∉ firstSet cmlG [NN nConstructorName] ∧
    RparT ∉ firstSet cmlG [NN nConstructorName] ∧
    SemicolonT ∉ firstSet cmlG [NN nConstructorName] ∧
    StringT s ∉ firstSet cmlG [NN nConstructorName] ∧
    StructureT ∉ firstSet cmlG [NN nConstructorName] ∧
    SymbolT (mlit "::") ∉ firstSet cmlG [NN nConstructorName] ∧
    SymbolT (mlit "ref") ∉ firstSet cmlG [NN nConstructorName] ∧
    ThenT ∉ firstSet cmlG [NN nConstructorName] ∧
    TypeT ∉ firstSet cmlG [NN nConstructorName] ∧
    UnderbarT ∉ firstSet cmlG [NN nConstructorName] ∧
    ValT ∉ firstSet cmlG [NN nConstructorName] ∧
    WordT w ∉ firstSet cmlG [NN nConstructorName] := by 
  have mem_set (x : token) (s : set token) : (x ∈ s) ↔ s x := Iff.rfl
  simp only [mem_set, Aux.M3PartD.starts_nConstructorName, UNION, LIST_TO_SET]
  simp [validPrefixSym, mlit, explode_implode, List.Mem] <;>
    change lit "::" ≠ lit "~" ∧ ¬ (CHR 33 = CHR 58 ∧ True) ∧ ¬ (CHR 63 = CHR 58 ∧ True) <;> decide

/- HOL4: ¬(t ∈ firstSet cmlG [NN nConstructorName] ∧ t ∈ firstSet cmlG [NN nV]) -/
theorem firstSets_nV_nConstructorName (t : token) :
    ¬ (t ∈ firstSet cmlG [NN nConstructorName] ∧ t ∈ firstSet cmlG [NN nV]) := by 
  change ¬ (firstSet _ _ t ∧ firstSet _ _ t)
  rw [Aux.M3PartD.starts_nConstructorName, Aux.M3PartD.starts_nV]
  simp only [UNION]
  grind

end cmlNTProps
