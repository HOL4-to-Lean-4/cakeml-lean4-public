-- Translation of CakeML `translator/other-examples/auxiliary/slr_parser_genScript.sml` (milestone 7).
import CakeML.Prelude.List
import CakeML.Prelude.String
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.While

noncomputable section
open Classical
namespace slr_parser_gen
open HOL

/- HOL4: ∀l e. push l e = e::l -/
def push{α : Type} (l : List α) (e : α) : List α :=
  e :: l
/- HOL4: (∀v0. pop [] v0 = []) ∧ ∀h t n. pop (h::t) n = if n = 0 then h::t else pop t (n − 1) -/
def pop {α : Type} : List α → Nat → List α
  | [], v0 => []
  | h :: t, n => if n = 0 then h :: t else pop t (n - 1)
private structure take1_outside (α : Type) where
  fn : Nat → List α → List α
/-- values of `take1` at the arguments for which HOL4 saves no equation -/
private def take1_out {α : Type} : take1_outside α := Classical.choice ⟨⟨fun _ _ => []⟩⟩
/- HOL4: take1 0 [] = [] ∧ ∀xs x n. take1 n (x::xs) = if n = 0 then [] else x::take1 (n − 1) xs -/
def take1 {α : Type} : Nat → List α → List α
  | 0, [] => []
  | n, x :: xs => if n = 0 then [] else x :: (take1 (n - 1) xs)
  | n, l => take1_out.fn n l
/- HOL4: ∀n l. take n l = if LENGTH l ≥ n then SOME (take1 n l) else NONE -/
def take{α : Type} (n : Nat) (l : List α) : Option (List α) :=
  if (LENGTH l) ≥ n then some (take1 n l) else none

/- HOL4: Datatype:
  symbol = TS string | NTS string -/
inductive symbol where
  | TS : (HOL.string) → symbol
  | NTS : (HOL.string) → symbol
instance : Nonempty (symbol) := ⟨.TS Classical.ofNonempty⟩
export symbol (TS NTS)
/- HOL4: (∀a0 f f0. symbol_CASE (TS a0) f f0 = f a0) ∧ ∀a0 f f0. symbol_CASE (NTS a0) f f0 = f0 a0 -/
def symbol_CASE {ρ : Type} : symbol → ((HOL.string) → ρ) → ((HOL.string) → ρ) → ρ
  | .TS a0, f, f0 => f a0
  | .NTS a0, f, f0 => f0 a0
/- HOL4: (∀a0. symbol_size (TS a0) = 1 + list_size char_size a0) ∧ ∀a0. symbol_size (NTS a0) = 1 + list_size char_size a0 -/
def symbol_size  : symbol → Nat
  | .TS a0 => 1 + (HOL.list_size char_size a0)
  | .NTS a0 => 1 + (HOL.list_size char_size a0)
def Aux.symbol_from : ((HOL.string)) ⊕ ((HOL.string)) → symbol
  | .inl x0 => .TS x0
  | .inr (x0) => .NTS x0
def Aux.symbol_to : symbol → ((HOL.string)) ⊕ ((HOL.string))
  | .TS x0 => .inl x0
  | .NTS x0 => .inr (x0)
/- HOL4: (∀a. symbol_ABS (symbol_REP a) = a) ∧ ∀r. (λx. T) r ⇔ symbol_REP (symbol_ABS r) = r -/
def Aux.symbol_bij : HOL.Aux.DatatypeBijection (((HOL.string)) ⊕ ((HOL.string))) symbol :=
  Classical.choice ⟨⟨Aux.symbol_from, Aux.symbol_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩⟩
/- HOL4: (∀a. symbol_ABS (symbol_REP a) = a) ∧ ∀r. (λx. T) r ⇔ symbol_REP (symbol_ABS r) = r -/
def symbol_ABS : ((HOL.string)) ⊕ ((HOL.string)) → symbol := Aux.symbol_bij.abs
/- HOL4: (∀a. symbol_ABS (symbol_REP a) = a) ∧ ∀r. (λx. T) r ⇔ symbol_REP (symbol_ABS r) = r -/
def symbol_REP : symbol → ((HOL.string)) ⊕ ((HOL.string)) := Aux.symbol_bij.rep
/- HOL4: symbol_CONS = symbol_ABS -/
def symbol_CONS : ((HOL.string)) ⊕ ((HOL.string)) → symbol := symbol_ABS
/- HOL4: (isNonTmnlSym (NTS v0) ⇔ T) ∧ (isNonTmnlSym (TS v) ⇔ F) -/
def isNonTmnlSym : symbol → Prop
  | .NTS v0 => True
  | .TS v => False
/- HOL4: (∀s. sym2Str (TS s) = s) ∧ ∀s. sym2Str (NTS s) = s -/
def sym2Str : symbol → HOL.string
  | .TS s => s
  | .NTS s => s

/- HOL4: Datatype:
  rule = rule string (symbol list) -/
inductive rule where
  | rule : (HOL.string) → (List symbol) → rule
instance : Nonempty (rule) := ⟨.rule Classical.ofNonempty Classical.ofNonempty⟩
/- HOL4: ∀a0 a1 f. rule_CASE (rule a0 a1) f = f a0 a1 -/
def rule_CASE {ρ : Type} : rule → ((HOL.string) → (List symbol) → ρ) → ρ
  | .rule a0 a1, f => f a0 a1
/- HOL4: ∀a0 a1. rule_size (rule a0 a1) = 1 + list_size char_size a0 + list_size symbol_size a1 -/
def rule_size  : rule → Nat
  | .rule a0 a1 => (1 + (HOL.list_size char_size a0)) + (HOL.list_size symbol_size a1)
def Aux.rule_from : ((HOL.string) × (List symbol)) → rule
  | (x0, x1) => .rule x0 x1
def Aux.rule_to : rule → ((HOL.string) × (List symbol))
  | .rule x0 x1 => (x0, x1)
/- HOL4: (∀a. rule_ABS (rule_REP a) = a) ∧ ∀r. (λx. T) r ⇔ rule_REP (rule_ABS r) = r -/
def Aux.rule_bij : HOL.Aux.DatatypeBijection (((HOL.string) × (List symbol))) rule :=
  Classical.choice ⟨⟨Aux.rule_from, Aux.rule_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩⟩
/- HOL4: (∀a. rule_ABS (rule_REP a) = a) ∧ ∀r. (λx. T) r ⇔ rule_REP (rule_ABS r) = r -/
def rule_ABS : ((HOL.string) × (List symbol)) → rule := Aux.rule_bij.abs
/- HOL4: (∀a. rule_ABS (rule_REP a) = a) ∧ ∀r. (λx. T) r ⇔ rule_REP (rule_ABS r) = r -/
def rule_REP : rule → ((HOL.string) × (List symbol)) := Aux.rule_bij.rep
/- HOL4: rule_CONS = rule_ABS -/
def rule_CONS : ((HOL.string) × (List symbol)) → rule := rule_ABS
/- HOL4: ∀l r. ruleRhs (rule l r) = r -/
def ruleRhs : rule → List symbol
  | .rule l r => r
/- HOL4: ∀l r. ruleLhs (rule l r) = l -/
def ruleLhs : rule → HOL.string
  | .rule l r => l

/- HOL4: Datatype:
  ptree = Leaf string | Node string (ptree list) -/
inductive ptree where
  | Leaf : (HOL.string) → ptree
  | Node : (HOL.string) → (List (ptree)) → ptree
instance : Nonempty (ptree) := ⟨.Leaf Classical.ofNonempty⟩
export ptree (Leaf Node)
/- HOL4: (∀a0 f f0. ptree_CASE (Leaf a0) f f0 = f a0) ∧ ∀a0 a1 f f0. ptree_CASE (Node a0 a1) f f0 = f0 a0 a1 -/
def ptree_CASE {ρ : Type} : ptree → ((HOL.string) → ρ) → ((HOL.string) → (List (ptree)) → ρ) → ρ
  | .Leaf a0, f, f0 => f a0
  | .Node a0 a1, f, f0 => f0 a0 a1
/- HOL4: ptree_CONS (no saved equation relates it to the public constructors) -/
private structure ptreeLayer where
  pack : ((HOL.string)) ⊕ ((HOL.string) × (List (ptree))) → ptree
private def ptreeLayer.pick : ptreeLayer := Classical.choice ⟨⟨fun _ => Classical.ofNonempty⟩⟩
def ptree_CONS : ((HOL.string)) ⊕ ((HOL.string) × (List (ptree))) → ptree := ptreeLayer.pick.pack
mutual
/- HOL4: (∀a0. ptree_size (Leaf a0) = 1 + list_size char_size a0) ∧
  ∀a0 a1. ptree_size (Node a0 a1) = 1 + list_size char_size a0 + list_size ptree_size a1 -/
def ptree_size : ptree → Nat
  | .Leaf a0 => 1 + HOL.list_size char_size a0
  | .Node a0 a1 => 1 + HOL.list_size char_size a0 + Aux.ptree_list_size a1
/- HOL4: list_size ptree_size (the instance used above) -/
def Aux.ptree_list_size : List ptree → Nat
  | [] => 0
  | x :: xs => 1 + (ptree_size x + Aux.ptree_list_size xs)
end

/- HOL4: Datatype:
  grammar = G (rule list) string -/
inductive grammar where
  | G : (List rule) → (HOL.string) → grammar
instance : Nonempty (grammar) := ⟨.G Classical.ofNonempty Classical.ofNonempty⟩
export grammar (G)
/- HOL4: ∀a0 a1 f. grammar_CASE (G a0 a1) f = f a0 a1 -/
def grammar_CASE {ρ : Type} : grammar → ((List rule) → (HOL.string) → ρ) → ρ
  | .G a0 a1, f => f a0 a1
/- HOL4: ∀a0 a1. grammar_size (G a0 a1) = 1 + list_size rule_size a0 + list_size char_size a1 -/
def grammar_size  : grammar → Nat
  | .G a0 a1 => (1 + (HOL.list_size rule_size a0)) + (HOL.list_size char_size a1)
def Aux.grammar_from : ((List rule) × (HOL.string)) → grammar
  | (x0, x1) => .G x0 x1
def Aux.grammar_to : grammar → ((List rule) × (HOL.string))
  | .G x0 x1 => (x0, x1)
/- HOL4: (∀a. grammar_ABS (grammar_REP a) = a) ∧ ∀r. (λx. T) r ⇔ grammar_REP (grammar_ABS r) = r -/
def Aux.grammar_bij : HOL.Aux.DatatypeBijection (((List rule) × (HOL.string))) grammar :=
  Classical.choice ⟨⟨Aux.grammar_from, Aux.grammar_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩⟩
/- HOL4: (∀a. grammar_ABS (grammar_REP a) = a) ∧ ∀r. (λx. T) r ⇔ grammar_REP (grammar_ABS r) = r -/
def grammar_ABS : ((List rule) × (HOL.string)) → grammar := Aux.grammar_bij.abs
/- HOL4: (∀a. grammar_ABS (grammar_REP a) = a) ∧ ∀r. (λx. T) r ⇔ grammar_REP (grammar_ABS r) = r -/
def grammar_REP : grammar → ((List rule) × (HOL.string)) := Aux.grammar_bij.rep
/- HOL4: grammar_CONS = grammar_ABS -/
def grammar_CONS : ((List rule) × (HOL.string)) → grammar := grammar_ABS
/- HOL4: Datatype:
  item = item string (symbol list # symbol list) -/
inductive item where
  | item : (HOL.string) → (List symbol × List symbol) → item
instance : Nonempty (item) := ⟨.item Classical.ofNonempty Classical.ofNonempty⟩
/- HOL4: ∀a0 a1 f. item_CASE (item a0 a1) f = f a0 a1 -/
def item_CASE {ρ : Type} : item → ((HOL.string) → (List symbol × List symbol) → ρ) → ρ
  | .item a0 a1, f => f a0 a1
/- HOL4: ∀a0 a1.
    item_size (item a0 a1) = 1 + list_size char_size a0 + pair_size (list_size symbol_size) (list_size symbol_size) a1 -/
def item_size  : item → Nat
  | .item a0 a1 => (1 + (HOL.list_size char_size a0)) + (pair_size (HOL.list_size symbol_size) (HOL.list_size symbol_size) a1)
def Aux.item_from : ((HOL.string) × (List symbol × List symbol)) → item
  | (x0, x1) => .item x0 x1
def Aux.item_to : item → ((HOL.string) × (List symbol × List symbol))
  | .item x0 x1 => (x0, x1)
/- HOL4: (∀a. item_ABS (item_REP a) = a) ∧ ∀r. (λx. T) r ⇔ item_REP (item_ABS r) = r -/
def Aux.item_bij : HOL.Aux.DatatypeBijection (((HOL.string) × (List symbol × List symbol))) item :=
  Classical.choice ⟨⟨Aux.item_from, Aux.item_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩⟩
/- HOL4: (∀a. item_ABS (item_REP a) = a) ∧ ∀r. (λx. T) r ⇔ item_REP (item_ABS r) = r -/
def item_ABS : ((HOL.string) × (List symbol × List symbol)) → item := Aux.item_bij.abs
/- HOL4: (∀a. item_ABS (item_REP a) = a) ∧ ∀r. (λx. T) r ⇔ item_REP (item_ABS r) = r -/
def item_REP : item → ((HOL.string) × (List symbol × List symbol)) := Aux.item_bij.rep
/- HOL4: item_CONS = item_ABS -/
def item_CONS : ((HOL.string) × (List symbol × List symbol)) → item := item_ABS

/- HOL4: Type state = ``:item list`` -/
abbrev state := List item

/- HOL4: Datatype:
  action = REDUCE rule | GOTO state | NA -/
inductive action where
  | REDUCE : (rule) → action
  | GOTO : (List item) → action
  | NA : action
instance : Nonempty (action) := ⟨.NA⟩
export action (REDUCE GOTO NA)
/- HOL4: (∀a0 f f0 v. action_CASE (REDUCE a0) f f0 v = f a0) ∧ (∀a0 f f0 v. action_CASE (GOTO a0) f f0 v = f0 a0) ∧
  ∀f f0 v. action_CASE NA f f0 v = v -/
def action_CASE {ρ : Type} : action → ((rule) → ρ) → ((List item) → ρ) → (ρ) → ρ
  | .REDUCE a0, f, f0, v => f a0
  | .GOTO a0, f, f0, v => f0 a0
  | .NA, f, f0, v => v
/- HOL4: (∀a0. action_size (REDUCE a0) = 1 + rule_size a0) ∧ (∀a0. action_size (GOTO a0) = 1 + list_size item_size a0) ∧
  action_size NA = 0 -/
def action_size  : action → Nat
  | .REDUCE a0 => 1 + (rule_size a0)
  | .GOTO a0 => 1 + (HOL.list_size item_size a0)
  | .NA => 0
def Aux.action_from : ((rule)) ⊕ ((List item)) ⊕ Unit → action
  | .inl x0 => .REDUCE x0
  | .inr (.inl x0) => .GOTO x0
  | .inr (.inr (())) => .NA 
def Aux.action_to : action → ((rule)) ⊕ ((List item)) ⊕ Unit
  | .REDUCE x0 => .inl x0
  | .GOTO x0 => .inr (.inl x0)
  | .NA  => .inr (.inr (()))
/- HOL4: (∀a. action_ABS (action_REP a) = a) ∧ ∀r. (λx. T) r ⇔ action_REP (action_ABS r) = r -/
def Aux.action_bij : HOL.Aux.DatatypeBijection (((rule)) ⊕ ((List item)) ⊕ Unit) action :=
  Classical.choice ⟨⟨Aux.action_from, Aux.action_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩⟩
/- HOL4: (∀a. action_ABS (action_REP a) = a) ∧ ∀r. (λx. T) r ⇔ action_REP (action_ABS r) = r -/
def action_ABS : ((rule)) ⊕ ((List item)) ⊕ Unit → action := Aux.action_bij.abs
/- HOL4: (∀a. action_ABS (action_REP a) = a) ∧ ∀r. (λx. T) r ⇔ action_REP (action_ABS r) = r -/
def action_REP : action → ((rule)) ⊕ ((List item)) ⊕ Unit := Aux.action_bij.rep
/- HOL4: action_CONS = action_ABS -/
def action_CONS : ((rule)) ⊕ ((List item)) ⊕ Unit → action := action_ABS

/- HOL4: (∀nt ptl. ptree2Sym (Node nt ptl) = NTS nt) ∧ ∀tm. ptree2Sym (Leaf tm) = TS tm -/
def ptree2Sym : ptree → symbol
  | .Node nt ptl => NTS nt
  | .Leaf tm => TS tm
/- HOL4: ∀p r.
    buildTree p r =
    (let
       s = take (LENGTH r) (MAP (ptree2Sym ∘ SND) p)
     in
       if s = NONE then NONE else if r = THE s then take (LENGTH r) (MAP SND p) else NONE) -/
def buildTree {α : Type} (p : List (α × ptree)) (r : List symbol) : Option (List ptree) :=
  let s := take (LENGTH r) (List.map (ptree2Sym ∘ Prod.snd) p)
  if s = none then none
  else if r = THE s then take (LENGTH r) (List.map Prod.snd p)
  else none
/- HOL4: ∀p l r.
    addRule p (rule l r) =
    (let x = buildTree p (REVERSE r) in if x = NONE then NONE else SOME (Node l (REVERSE (THE x)))) -/
def addRule {α : Type} (p : List (α × ptree)) : rule → Option ptree
  | .rule l r =>
    let x := buildTree p (REVERSE r)
    if x = none then none else some (Node l (REVERSE (THE x)))
/- HOL4: (findItemInRules (item l1 (r1,[])) [] ⇔ F) ∧ (findItemInRules (item l1 (r1,[])) (rule l2 r2::rst) ⇔ T) ∧
  (findItemInRules (item v4 (v8,v12::v13)) v2 ⇔ F) -/
def findItemInRules : item → List rule → Prop
  | .item l1 (r1, []), [] => False
  | .item l1 (r1, []), (.rule l2 r2) :: rst => True
  | .item v4 (v8, v12 :: v13), v2 => False
/- HOL4: (itemEqRuleList [] [] ⇔ T) ∧ (∀v9 v10. itemEqRuleList [] (v9::v10) ⇔ T) ∧ (∀v4 v3. itemEqRuleList (v3::v4) [] ⇔ F) ∧
  ∀v6 v5 v16 v15.
    itemEqRuleList (v5::v6) (v15::v16) ⇔
    if LENGTH (v5::v6) ≠ LENGTH (v15::v16) then F
    else if findItemInRules (HD (v5::v6)) (v15::v16) then itemEqRuleList (TL (v5::v6)) (v15::v16)
    else F -/
def itemEqRuleList : List item → List rule → Prop
  | [], [] => True
  | [], _ :: _ => True
  | _ :: _, [] => False
  | v5 :: v6, v15 :: v16 =>
    if LENGTH (v5 :: v6) ≠ LENGTH (v15 :: v16) then False
    else if findItemInRules (HD (v5 :: v6)) (v15 :: v16) then itemEqRuleList (TL (v5 :: v6)) (v15 :: v16)
    else False
termination_by l1 => l1.length
decreasing_by simp [TL]
/- HOL4: ∀sg red itl sym.
    getState (sg,red) itl sym =
    (let
       newitl = sg itl sym and rl = red itl (sym2Str sym)
     in
       case (newitl,rl) of
         ([],[]) => NA
       | ([],y::ys) => if LENGTH rl = 1 then REDUCE (HD rl) else NA
       | (x::xs,[]) => GOTO newitl
       | (x::xs,y'::ys') => if itemEqRuleList (x::xs) (y'::ys') then REDUCE (HD rl) else NA) -/
def getState : (List item → symbol → List item) × (List item → HOL.string → List rule) → List item → symbol → action
  | (sg, red), itl, sym =>
    let newitl := sg itl sym
    let rl := red itl (sym2Str sym)
    match (newitl, rl) with
    | ([], []) => NA
    | ([], _ :: _) => if LENGTH rl = 1 then REDUCE (HD rl) else NA
    | (_ :: _, []) => GOTO newitl
    | (x :: xs, y' :: ys') => if itemEqRuleList (x :: xs) (y' :: ys') then REDUCE (HD rl) else NA
/- HOL4: ∀stl. stackSyms stl = REVERSE (MAP FST (MAP FST stl)) -/
def stackSyms {α β γ : Type} (stl : List ((α × β) × γ)) : List α :=
  REVERSE (List.map Prod.fst (List.map Prod.fst stl))
/- HOL4: ∀eof oldSym inp stl csl. exitCond (eof,oldSym) (inp,stl,csl) ⇔ stl ≠ [] ∧ stackSyms stl = [oldSym] ∧ inp = [TS eof] -/
def exitCond {α : Type} : HOL.string × symbol → List symbol × List ((symbol × state) × ptree) × α → Prop
  | (eof, oldSym), (inp, stl, _) => stl ≠ [] ∧ stackSyms stl = [oldSym] ∧ inp = [TS eof]
/- HOL4: ∀inis sl. init inis sl = (sl,[],[inis]) -/
def init {α β : Type} (inis : α) (sl : β) : β × List ((symbol × state) × ptree) × List α := (sl, [], [inis])

private structure doReduce_outside (α β : Type) where
  fn : (List α → symbol → List α) × β → List symbol × List ((symbol × List α) × ptree) × List (symbol × List α) → rule → Option (List symbol × List ((symbol × List α) × ptree) × List (symbol × List α))
/-- values of `doReduce` at the arguments for which HOL4 saves no equation -/
private def doReduce_out {α β : Type} : doReduce_outside α β := Classical.choice ⟨⟨fun _ _ _ => none⟩⟩
/- HOL4: doReduce m (sym::rst,os,(s,itl):: $rem) ru =
  if isNonTmnlSym sym then NONE
  else
    (let
       l = ruleLhs ru and r = ruleRhs ru;
       ptree = addRule os ru
     in
       case ptree of
         NONE => NONE
       | SOME p =>
         (let
            newStk = pop os (LENGTH r);
            newStateStk = pop ((s,itl):: $rem) (LENGTH r)
          in
            if newStateStk = [] then NONE
            else
              (let
                 topitl = SND (HD newStateStk);
                 nx = FST m topitl (NTS l)
               in
                 if nx = [] then NONE
                 else (let ns = (NTS l,nx) in SOME (sym::rst,[(ns,p)] ++ newStk,push newStateStk ns))))) -/
def doReduce {α β : Type} (m : (List α → symbol → List α) × β) :
    List symbol × List ((symbol × List α) × ptree) × List (symbol × List α) → rule →
      Option (List symbol × List ((symbol × List α) × ptree) × List (symbol × List α))
  | (sym :: rst, os, (s, itl) :: rem), ru =>
    if isNonTmnlSym sym then none
    else
      let l := ruleLhs ru
      let r := ruleRhs ru
      let ptree := addRule os ru
      match ptree with
      | none => none
      | some p =>
        let newStk := pop os (LENGTH r)
        let newStateStk := pop ((s, itl) :: rem) (LENGTH r)
        if newStateStk = [] then none
        else
          let topitl := (HD newStateStk).2
          let nx := m.1 topitl (NTS l)
          if nx = [] then none
          else
            let ns := (NTS l, nx)
            some (sym :: rst, [(ns, p)] ++ newStk, push newStateStk ns)
  | st, ru => doReduce_out.fn m st ru

private structure parse_outside where
  fn : Option ((List item → symbol → List item) × (List item → HOL.string → List rule)) → List symbol × List ((symbol × state) × ptree) × List (symbol × state) → Option (List symbol × List ((symbol × state) × ptree) × List (symbol × state))
/-- values of `parse` at the arguments for which HOL4 saves no equation -/
private def parse_out : parse_outside  := Classical.choice ⟨⟨fun _ _ => none⟩⟩
/- HOL4: parse mac (inp,os,(s,itl):: $rem) =
  case mac of
    NONE => NONE
  | SOME m =>
    case inp of
      [] => NONE
    | [e] =>
      (let
         newState = getState m itl e
       in
         case newState of REDUCE ru => doReduce m ([e],os,(s,itl):: $rem) ru | GOTO st => NONE | NA => NONE)
    | e::v4::v5 =>
      (let
         newState = getState m itl e
       in
         case newState of
           REDUCE ru => doReduce m (e::v4::v5,os,(s,itl):: $rem) ru
         | GOTO st =>
           if isNonTmnlSym e then NONE else SOME (v4::v5,((e,st),Leaf (sym2Str e))::os,push ((s,itl):: $rem) (e,st))
         | NA => NONE) -/
def parse (mac : Option ((List item → symbol → List item) × (List item → HOL.string → List rule))) :
    List symbol × List ((symbol × state) × ptree) × List (symbol × state) →
      Option (List symbol × List ((symbol × state) × ptree) × List (symbol × state))
  | (inp, os, (s, itl) :: rem) =>
    match mac with
    | none => none
    | some m =>
      match inp with
      | [] => none
      | [e] =>
        let newState := getState m itl e
        match newState with
        | .REDUCE ru => doReduce m ([e], os, (s, itl) :: rem) ru
        | .GOTO _ => none
        | .NA => none
      | e :: v4 :: v5 =>
        let newState := getState m itl e
        match newState with
        | .REDUCE ru => doReduce m (e :: v4 :: v5, os, (s, itl) :: rem) ru
        | .GOTO st =>
          if isNonTmnlSym e then none
          else some (v4 :: v5, ((e, st), Leaf (sym2Str e)) :: os, push ((s, itl) :: rem) (e, st))
        | .NA => none
  | st => parse_out.fn mac st

/- HOL4: ∀g f s.
    mwhile g f s =
    OWHILE (λopt. case opt of NONE => F | SOME s => g s) (λopt. case opt of NONE => NONE | SOME s => f s) (SOME s) -/
def mwhile {α : Type} (g : α → Prop) (f : α → Option α) (s : α) : Option (Option α) :=
  OWHILE (fun opt => match opt with | none => False | some s => g s)
    (fun opt => match opt with | none => none | some s => f s) (some s)

/- HOL4: ∀initState eof oldS m sl.
    parser (initState,eof,oldS) m sl =
    (let
       out = mwhile (λs. ¬exitCond (eof,NTS oldS) s) (λ(sli,stli,csli). parse m (sli,stli,csli)) (init initState sl)
     in
       case out of
         NONE => NONE
       | SOME NONE => SOME NONE
       | SOME (SOME (slo,[],cs)) => SOME NONE
       | SOME (SOME (slo,[(st1,pt)],cs)) => SOME (SOME pt)
       | SOME (SOME (slo,v13::v17::v18,cs)) => SOME NONE) -/
def parser : (symbol × state) × HOL.string × HOL.string →
    Option ((List item → symbol → List item) × (List item → HOL.string → List rule)) → List symbol →
      Option (Option ptree)
  | (initState, eof, oldS), m, sl =>
    let out := mwhile (fun s => ¬ exitCond (eof, NTS oldS) s) (fun (sli, stli, csli) => parse m (sli, stli, csli))
      (init initState sl)
    match out with
    | none => none
    | some none => some none
    | some (some (_, [], _)) => some none
    | some (some (_, [(_, pt)], _)) => some (some pt)
    | some (some (_, _ :: _ :: _, _)) => some none

end slr_parser_gen

