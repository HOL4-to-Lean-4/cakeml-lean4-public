import CakeML.Aux.M3PartD.First

namespace Aux.M3PartD
set_option maxHeartbeats 2000000
open HOL grammar gram NTproperties tokens mlstring

theorem mem_list_set {α : Type} (x : α) (xs : List α) : x ∈ LIST_TO_SET xs ↔ x ∈ xs := Iff.rfl

local macro "rule_domain" : tactic => `(tactic|
  (rw [gramProps.cmlG_FDOM]; simp [LIST_TO_SET, mkNT]))

local macro "expand_first" pr:Lean.Parser.Tactic.rwRule "," "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (funext tk
   apply propext
   rw [first_expand _ _ _ (by rule_domain)]
   change heads cmlG _ _ _ ↔ _
   rw [$pr]
   simp only [UNION, INSERT, LIST_TO_SET, List.mem_cons, List.not_mem_nil,
     heads_set_union, heads_insert, heads_cons, heads_nil, heads_union, heads_ex, heads_eq, heads_guard, heads_false,
     List.cons_append, List.nil_append, first_tok, first_nil, true_and, and_true,
     or_false, false_or, $hs,*]
   try simp [mem_list_set, LIST_TO_SET, UNION, INSERT, and_comm, and_left_comm, and_assoc,
     or_comm, or_left_comm, or_assoc, not_or]
   try grind only))

theorem starts_nTyvarN (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nTyvarN :: rest) = (fun tk => ∃ s, tk = TyvarT s) := by
  expand_first gramProps.cmlG_applied.2.2.2.1, []

theorem starts_nStructName (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nStructName :: rest) = (fun tk => ∃ s, tk = AlphaT s ∧ s ≠ mlit "") := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, []

theorem starts_nUQTyOp (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nUQTyOp :: rest) = (UNION (fun tk => ∃ s, tk = AlphaT s) (fun tk => ∃ s, tk = SymbolT s)) := by
  expand_first gramProps.cmlG_applied.2.1, []

theorem starts_nTyOp (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nTyOp :: rest) = (UNION (UNION (fun tk => ∃ s, tk = AlphaT s) (fun tk => ∃ s, tk = SymbolT s)) (fun tk => ∃ s1 s2, tk = LongidT s1 s2)) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nUQTyOp]

theorem starts_nPTbase (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nPTbase :: rest) = (UNION (UNION (firstSet cmlG [NN nTyOp]) (LIST_TO_SET [LparT])) (fun tk => ∃ s, tk = TyvarT s)) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nTyOp]

theorem starts_nTbaseList (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nTbaseList :: rest) = (UNION (firstSet cmlG [NN nPTbase]) (firstSet cmlG rest)) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nPTbase]

theorem starts_nTyVarList (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nTyVarList :: rest) = (fun tk => ∃ s, tk = TyvarT s) := by
  apply first_recursive_pair (child := mkNT nTyvarN) (extra := [TK CommaT, NN nTyvarN]) (tail := []) (hd := by rule_domain)
  · intro r
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.1]
    simp [LIST_TO_SET, or_comm]
  · intro xs
    simp only [starts_nTyvarN]

theorem starts_nModPath (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nModPath :: rest) = (UNION (fun tk => ∃ s, tk = AlphaT s ∧ s ≠ (mlit "")) (fun tk => ∃ path s, tk = LongidT path s ∧ validModPath path ∧ validModName s)) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nStructName]

theorem starts_nLetDec (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nLetDec :: rest) = (LIST_TO_SET [ValT, FunT, OpenT]) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nModPath]

theorem starts_nLetDecs (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nLetDecs :: rest) = UNION (LIST_TO_SET [ValT, FunT, OpenT, SemicolonT]) (firstSet cmlG rest) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nLetDec]

theorem starts_nTypeDec (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nTypeDec :: rest) = (LIST_TO_SET [DatatypeT]) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.1, []

theorem starts_nTypeAbbrevDec (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nTypeAbbrevDec :: rest) = (LIST_TO_SET [TypeT]) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.1, []

theorem starts_nStructure (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nStructure :: rest) = (LIST_TO_SET [StructureT]) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nStructName]

theorem starts_nDecl (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nDecl :: rest) = (LIST_TO_SET [ValT, FunT, DatatypeT, ExceptionT, TypeT, LocalT, OpenT, StructureT]) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nModPath, starts_nTypeDec, starts_nTypeAbbrevDec, starts_nStructure]

theorem starts_nDecls (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nDecls :: rest) = UNION (LIST_TO_SET [ValT, DatatypeT, FunT, SemicolonT, ExceptionT, TypeT, LocalT, OpenT, StructureT]) (firstSet cmlG rest) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nDecl]

theorem starts_nMultOps (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nMultOps :: rest) = (UNION (LIST_TO_SET [AlphaT (mlit "div"), AlphaT (mlit "mod"), StarT]) (fun tk => ∃ s, tk = SymbolT s ∧ validMultSym (explode s))) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, []

theorem starts_nRelOps (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nRelOps :: rest) = INSERT EqualsT (fun tk => ∃ s, tk = SymbolT s ∧ validRelSym (explode s)) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, []

theorem starts_nAddOps (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nAddOps :: rest) = (fun tk => ∃ s, tk = SymbolT s ∧ validAddSym (explode s)) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, []

theorem starts_nCompOps (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nCompOps :: rest) = (LIST_TO_SET [AlphaT (mlit "o"), SymbolT (mlit ":=")]) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, []

theorem starts_nListOps (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nListOps :: rest) = (fun tk => ∃ s, tk = SymbolT s ∧ validListSym (explode s)) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, []

theorem starts_nSpecLine (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nSpecLine :: rest) = (LIST_TO_SET [ValT, DatatypeT, TypeT, ExceptionT]) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nTypeDec]

theorem starts_nSpecLineList (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nSpecLineList :: rest) = UNION (LIST_TO_SET [ValT, DatatypeT, TypeT, SemicolonT, ExceptionT]) (firstSet cmlG rest) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nSpecLine]

theorem starts_nV (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nV :: rest) = (UNION (fun tk => ∃ s, tk = AlphaT s ∧ s ≠ (mlit "") ∧ ¬ isUpper (strsub s 0) ∧ s ≠ (mlit "before") ∧ s ≠ (mlit "div") ∧
    s ≠ (mlit "mod") ∧ s ≠ (mlit "o")) (fun tk => ∃ s, tk = SymbolT s ∧ validPrefixSym (explode s))) := by
  expand_first gramProps.cmlG_applied.1, []

theorem starts_nFQV (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nFQV :: rest) = (UNION (firstSet cmlG [grammar.NT (mkNT nV)]) (fun tk => ∃ m i, tk = LongidT m i ∧ i ≠ (mlit "") ∧ (isAlpha (strsub i 0) → ¬ isUpper (strsub i 0)))) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nV]

theorem starts_nUQConstructorName (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nUQConstructorName :: rest) = (fun tk => ∃ s, tk = AlphaT s ∧ s ≠ (mlit "") ∧ isUpper (strsub s 0)) := by
  expand_first gramProps.cmlG_applied.2.2.1, []

theorem starts_nConstructorName (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nConstructorName :: rest) = (UNION (fun tk => ∃ str s, tk = LongidT str s ∧ s ≠ (mlit "") ∧ isAlpha (strsub s 0) ∧ isUpper (strsub s 0)) (fun tk => ∃ s, tk = AlphaT s ∧ s ≠ (mlit "") ∧ isUpper (strsub s 0))) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nUQConstructorName]

theorem starts_nEtuple (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nEtuple :: rest) = (LIST_TO_SET [LparT]) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, []

theorem starts_nEliteral (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nEliteral :: rest) = (UNION (UNION (UNION (UNION (fun tk => ∃ i, tk = IntT i) (fun tk => ∃ s, tk = StringT s)) (fun tk => ∃ c, tk = CharT c)) (fun tk => ∃ w, tk = WordT w)) (fun tk => ∃ s, tk = FFIT s)) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, []

theorem starts_nEbase (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nEbase :: rest) = (UNION (UNION (UNION (LIST_TO_SET [LetT, LparT, LbrackT, OpT]) (firstSet cmlG [grammar.NT (mkNT nFQV)])) (firstSet cmlG [grammar.NT (mkNT nEliteral)])) (firstSet cmlG [grammar.NT (mkNT nConstructorName)])) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nLetDecs, starts_nFQV, starts_nConstructorName, starts_nEtuple, starts_nEliteral]

theorem starts_nEapp (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nEapp :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by
  apply first_recursive_pair (child := mkNT nEbase) (extra := [NN nEbase]) (tail := []) (hd := by rule_domain)
  · intro r
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [LIST_TO_SET, or_comm]
  · intro xs
    simp only [starts_nEbase]

theorem starts_nEmult (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nEmult :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by
  apply first_recursive_pair (child := mkNT nEapp) (extra := [NN nMultOps, NN nEapp]) (tail := []) (hd := by rule_domain)
  · intro r
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [LIST_TO_SET, or_comm]
  · intro xs
    simp only [starts_nEapp]

theorem starts_nEadd (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nEadd :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by
  apply first_recursive_pair (child := mkNT nEmult) (extra := [NN nAddOps, NN nEmult]) (tail := []) (hd := by rule_domain)
  · intro r
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [LIST_TO_SET, or_comm]
  · intro xs
    simp only [starts_nEmult]

theorem starts_nElistop (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nElistop :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nListOps, starts_nEbase, starts_nEadd]

theorem starts_nErel (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nErel :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by
  apply first_recursive_pair (child := mkNT nElistop) (extra := [NN nRelOps, NN nElistop]) (tail := []) (hd := by rule_domain)
  · intro r
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [LIST_TO_SET, or_comm]
  · intro xs
    simp only [starts_nElistop]

theorem starts_nEcomp (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nEcomp :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by
  apply first_recursive_pair (child := mkNT nErel) (extra := [NN nCompOps, NN nErel]) (tail := []) (hd := by rule_domain)
  · intro r
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [LIST_TO_SET, or_comm]
  · intro xs
    simp only [starts_nErel]

theorem starts_nEbefore (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nEbefore :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by
  apply first_recursive_pair (child := mkNT nEcomp) (extra := [TK (AlphaT (mlit "before")), NN nEcomp]) (tail := []) (hd := by rule_domain)
  · intro r
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [LIST_TO_SET, or_comm]
  · intro xs
    simp only [starts_nEcomp]

theorem starts_nEtyped (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nEtyped :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nEbase, starts_nEbefore]

theorem starts_nElogicAND (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nElogicAND :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by
  apply first_recursive_pair (child := mkNT nEtyped) (extra := [TK AndalsoT, NN nEtyped]) (tail := []) (hd := by rule_domain)
  · intro r
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [LIST_TO_SET, or_comm]
  · intro xs
    simp only [starts_nEtyped]

theorem starts_nElogicOR (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nElogicOR :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by
  apply first_recursive_pair (child := mkNT nElogicAND) (extra := [TK OrelseT, NN nElogicAND]) (tail := []) (hd := by rule_domain)
  · intro r
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [LIST_TO_SET, or_comm]
  · intro xs
    simp only [starts_nElogicAND]

theorem starts_nEhandle (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nEhandle :: rest) = firstSet cmlG [grammar.NT (mkNT nEbase)] := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nEbase, starts_nElogicOR]

theorem starts_nE (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nE :: rest) = (UNION (firstSet cmlG [grammar.NT (mkNT nEbase)]) (LIST_TO_SET [IfT, CaseT, FnT, RaiseT])) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nEbase, starts_nEhandle]

theorem starts_nTopLevelDecs (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nTopLevelDecs :: rest) = UNION (UNION (LIST_TO_SET [ValT, FunT, SemicolonT, DatatypeT, StructureT, ExceptionT, TypeT, LocalT, OpenT]) (firstSet cmlG [grammar.NT (mkNT nE)])) (firstSet cmlG rest) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nDecl, starts_nE]

theorem starts_nNonETopLevelDecs (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nNonETopLevelDecs :: rest) = UNION (LIST_TO_SET [ValT, FunT, SemicolonT, DatatypeT, StructureT, ExceptionT, TypeT, LocalT, OpenT]) (firstSet cmlG rest) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nDecl, starts_nTopLevelDecs]

theorem starts_nEseq (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nEseq :: rest) = firstSet cmlG [NN nE] := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nE]

theorem starts_nElist1 (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nElist1 :: rest) = firstSet cmlG [grammar.NT (mkNT nE)] := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nE]

theorem starts_nElist2 (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nElist2 :: rest) = firstSet cmlG [grammar.NT (mkNT nE)] := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nE, starts_nElist1]

theorem starts_nPtuple (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nPtuple :: rest) = (LIST_TO_SET [LparT]) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, []

theorem starts_nPbase (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nPbase :: rest) = (UNION (UNION (UNION (UNION (UNION (LIST_TO_SET [LparT, UnderbarT, LbrackT, OpT]) (fun tk => ∃ i, tk = IntT i)) (fun tk => ∃ s, tk = StringT s)) (fun tk => ∃ c, tk = CharT c)) (firstSet cmlG [NN nConstructorName])) (firstSet cmlG [NN nV])) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nV, starts_nConstructorName, starts_nPtuple]

theorem starts_nPConApp (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nPConApp :: rest) = firstSet cmlG [NN nConstructorName] := by
  apply first_recursive_pair (child := mkNT nConstructorName) (extra := [NN nPbase]) (tail := []) (hd := by rule_domain)
  · intro r
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [LIST_TO_SET, or_comm]
  · intro xs
    simp only [starts_nConstructorName]

theorem starts_nPapp (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nPapp :: rest) = firstSet cmlG [NN nPbase] := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nPbase, starts_nPConApp]

theorem starts_nPcons (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nPcons :: rest) = firstSet cmlG [NN nPbase] := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nPbase, starts_nPapp]

theorem starts_nPas (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nPas :: rest) = firstSet cmlG [NN nPbase] := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nV, starts_nPbase, starts_nPcons]

theorem starts_nPattern (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nPattern :: rest) = firstSet cmlG [NN nPbase] := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nPbase, starts_nPas]

theorem starts_nPatternList (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nPatternList :: rest) = firstSet cmlG [NN nPattern] := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nPattern]

theorem starts_nPbaseList1 (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nPbaseList1 :: rest) = firstSet cmlG [NN nPbase] := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nPbase]

theorem starts_nPEsfx (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nPEsfx :: rest) = INSERT BarT (INSERT HandleT (firstSet cmlG rest)) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, []

theorem starts_nTbase (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nTbase :: rest) = UNION (UNION (firstSet cmlG [NN nTyOp]) (LIST_TO_SET [LparT])) (fun tk => ∃ s, tk = TyvarT s) := by
  expand_first gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, [starts_nTyOp]

theorem starts_nDType (rest : List (symbol token MMLnonT)) :
    firstSet cmlG (NN nDType :: rest) = firstSet cmlG [grammar.NT (mkNT nTbase)] := by
  apply first_recursive_pair (child := mkNT nTbase) (extra := [NN nTyOp]) (tail := []) (hd := by rule_domain)
  · intro r
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [LIST_TO_SET, or_comm]
  · intro xs
    simp only [starts_nTbase]

end Aux.M3PartD
