import CakeML.Compiler.Backend.WordLang
import CakeML.Prelude.BalancedMap
import CakeML.Misc.Misc
import CakeML.Prelude.TypeDefinition

open Classical
noncomputable section
namespace word_cse
open HOL wordLang misc
open asm (inst arith fp memop reg_imm binop addr)
open stackLang (store_name)

/- HOL4: knowledge = <| to_canonical : num num_map ; to_latest : num num_map ;
  gets_mem : (store_name,num) alist ; instrs_mem : (num list,num) balanced_map ;
  loads_mem : (num list,num) balanced_map |> -/
structure knowledge where
  to_canonical : HOL.num_map Nat
  to_latest : HOL.num_map Nat
  gets_mem : List (store_name × Nat)
  instrs_mem : balanced_map.Tree (List Nat) Nat
  loads_mem : balanced_map.Tree (List Nat) Nat

instance : Nonempty knowledge := by
  exact ⟨{ to_canonical := HOL.LN, to_latest := HOL.LN, gets_mem := [],
           instrs_mem := balanced_map.empty, loads_mem := balanced_map.empty }⟩

/- HOL4: knowledge_size (knowledge a0 a1 a2 a3 a4) =
  1 + (spt_size (λx. x) a0 + (spt_size (λx. x) a1 +
    (list_size (pair_size store_name_size (λx. x)) a2 +
      (balanced_map_size (list_size (λx. x)) (λx. x) a3 +
        balanced_map_size (list_size (λx. x)) (λx. x) a4)))) -/
def knowledge_size (s : knowledge) : Nat :=
  1 + (sptree.spt_size id s.to_canonical + (sptree.spt_size id s.to_latest +
    (HOL.list_size (HOL.pair_size stackLang.store_name_size id) s.gets_mem +
      (balanced_map.balanced_map_size (HOL.list_size id) id s.instrs_mem +
        balanced_map.balanced_map_size (HOL.list_size id) id s.loads_mem))))

/- HOL4: knowledge_CASE (knowledge a0 a1 a2 a3 a4) f = f a0 a1 a2 a3 a4 -/
def knowledge_CASE {α : Type} (s : knowledge)
    (f : HOL.num_map Nat → HOL.num_map Nat → List (store_name × Nat) →
      balanced_map.Tree (List Nat) Nat → balanced_map.Tree (List Nat) Nat → α) : α :=
  f s.to_canonical s.to_latest s.gets_mem s.instrs_mem s.loads_mem

private abbrev knowledge_repr := HOL.num_map Nat × HOL.num_map Nat × List (store_name × Nat) ×
  balanced_map.Tree (List Nat) Nat × balanced_map.Tree (List Nat) Nat

/- HOL4: (∀a. knowledge_ABS (knowledge_REP a) = a) ∧
    ∀r. (λx. T) r ⇔ knowledge_REP (knowledge_ABS r) = r -/
opaque knowledge_bij : HOL.Aux.DatatypeBijection knowledge_repr knowledge := {
  abs := fun (a,b,c,d,e) => ⟨a,b,c,d,e⟩
  rep := fun s => (s.to_canonical,s.to_latest,s.gets_mem,s.instrs_mem,s.loads_mem)
  abs_rep := by intro s; cases s; rfl
  rep_abs := by intro r; rcases r with ⟨a,b,c,d,e⟩; rfl
}

/- HOL4: word_cse$knowledge_ABS -/
def knowledge_ABS := knowledge_bij.abs
/- HOL4: word_cse$knowledge_REP -/
def knowledge_REP := knowledge_bij.rep
/- HOL4: knowledge_CONS = knowledge_ABS -/
abbrev knowledge_CONS := knowledge_ABS

/- HOL4: word_cse$recordtype.knowledge -/
abbrev recordtype.knowledge := knowledge.mk
namespace recordtype.knowledge.seldef
/- HOL4: (knowledge s s0 l b b0).to_canonical = s -/
abbrev to_canonical := word_cse.knowledge.to_canonical
/- HOL4: (knowledge s s0 l b b0).to_latest = s0 -/
abbrev to_latest := word_cse.knowledge.to_latest
/- HOL4: (knowledge s s0 l b b0).gets_mem = l -/
abbrev gets_mem := word_cse.knowledge.gets_mem
/- HOL4: (knowledge s s0 l b b0).instrs_mem = b -/
abbrev instrs_mem := word_cse.knowledge.instrs_mem
/- HOL4: (knowledge s s0 l b b0).loads_mem = b0 -/
abbrev loads_mem := word_cse.knowledge.loads_mem
/- HOL4: knowledge s s0 l b b0 with to_canonical updated_by f = knowledge (f s) s0 l b b0 -/
def to_canonical_fupd (f : HOL.num_map Nat → HOL.num_map Nat) (s : word_cse.knowledge) :=
  {s with to_canonical := f s.to_canonical}
/- HOL4: knowledge s s0 l b b0 with to_latest updated_by f = knowledge s (f s0) l b b0 -/
def to_latest_fupd (f : HOL.num_map Nat → HOL.num_map Nat) (s : word_cse.knowledge) :=
  {s with to_latest := f s.to_latest}
/- HOL4: knowledge s s0 l b b0 with gets_mem updated_by f = knowledge s s0 (f l) b b0 -/
def gets_mem_fupd (f : List (store_name × Nat) → List (store_name × Nat)) (s : word_cse.knowledge) :=
  {s with gets_mem := f s.gets_mem}
/- HOL4: knowledge s s0 l b b0 with instrs_mem updated_by f = knowledge s s0 l (f b) b0 -/
def instrs_mem_fupd (f : balanced_map.Tree (List Nat) Nat → balanced_map.Tree (List Nat) Nat)
    (s : word_cse.knowledge) := {s with instrs_mem := f s.instrs_mem}
/- HOL4: knowledge s s0 l b b0 with loads_mem updated_by f = knowledge s s0 l b (f b0) -/
def loads_mem_fupd (f : balanced_map.Tree (List Nat) Nat → balanced_map.Tree (List Nat) Nat)
    (s : word_cse.knowledge) := {s with loads_mem := f s.loads_mem}
end recordtype.knowledge.seldef

/- HOL4: listCmp (equations from the definition) -/
def listCmp : List Nat → List Nat → ordering
  | x::xs, y::ys => if x = y then listCmp xs ys else if x > y then Greater else Less
  | [], [] => Equal
  | _::_, [] => Greater
  | [], _::_ => Less

/- HOL4: empty_data = <| to_canonical := LN; to_latest := LN; gets_mem := [];
  instrs_mem := empty; loads_mem := empty |> -/
def empty_data : knowledge :=
  {to_canonical := HOL.LN, to_latest := HOL.LN, gets_mem := [],
   instrs_mem := balanced_map.empty, loads_mem := balanced_map.empty}

/- HOL4: keep_data canon write_to_reg = IS_NONE (lookup write_to_reg canon) -/
def keep_data {α : Type} (canon : HOL.num_map α) (write_to_reg : Nat) : Prop :=
  (sptree.lookup write_to_reg canon).isNone

/- HOL4: invalidate_data data write_to_reg = if keep_data data.to_canonical write_to_reg then data else empty_data -/
def invalidate_data (data : knowledge) (write_to_reg : Nat) : knowledge :=
  if keep_data data.to_canonical write_to_reg then data else empty_data

/- HOL4: invalidate_regs data [] = data / invalidate_regs data (r::rs) = invalidate_regs (invalidate_data data r) rs -/
def invalidate_regs : knowledge → List Nat → knowledge
  | data, [] => data
  | data, r::rs => invalidate_regs (invalidate_data data r) rs

/- HOL4: register_read data r = if ¬EVEN r ∧ keep_data data.to_canonical r then data with to_canonical := insert r r data.to_canonical else data -/
def register_read (data : knowledge) (r : Nat) : knowledge :=
  if ¬ EVEN r ∧ keep_data data.to_canonical r then
    {data with to_canonical := sptree.insert r r data.to_canonical} else data

/- HOL4: register_reads data [] = data / register_reads data (r::rs) = register_reads (register_read data r) rs -/
def register_reads : knowledge → List Nat → knowledge
  | data, [] => data
  | data, r::rs => register_reads (register_read data r) rs

/- HOL4: canonicalRegs data r = lookup_any r data.to_canonical r -/
def canonicalRegs (data : knowledge) (r : Nat) : Nat := lookup_any r data.to_canonical r

/- HOL4: canonicalRegs' avoid data r = let n = canonicalRegs data r in if n = avoid then r else n -/
def canonicalRegs' (avoid : Nat) (data : knowledge) (r : Nat) : Nat :=
  let n := canonicalRegs data r
  if n = avoid then r else n

/- HOL4: canonicalImmReg data (Reg r) = Reg (canonicalRegs data r) / canonicalImmReg data (Imm w) = Imm w -/
def canonicalImmReg (data : knowledge) : reg_imm → reg_imm
  | .Reg r => .Reg (canonicalRegs data r)
  | .Imm w => .Imm w

/- HOL4: canonicalImmReg' avoid data (Reg r) = Reg (canonicalRegs' avoid data r) / ... -/
def canonicalImmReg' (avoid : Nat) (data : knowledge) : reg_imm → reg_imm
  | .Reg r => .Reg (canonicalRegs' avoid data r)
  | .Imm w => .Imm w

/- HOL4: canonicalMultRegs data regs = MAP (canonicalRegs data) regs -/
def canonicalMultRegs (data : knowledge) (regs : List Nat) := regs.map (canonicalRegs data)

/- HOL4: map_insert [] m = m / map_insert ((x,y)::xs) m = insert x y (map_insert xs m) -/
def map_insert {α : Type} : List (Nat × α) → HOL.num_map α → HOL.num_map α
  | [], m => m
  | (x,y)::xs, m => sptree.insert x y (map_insert xs m)

/- HOL4: canonicalMoveRegs data moves = ... -/
def canonicalMoveRegs (data : knowledge) (moves : List (Nat × Nat)) : knowledge :=
  let data := register_reads data (moves.map Prod.snd)
  if EVERY (keep_data data.to_canonical) (moves.map Prod.fst) then
    let xs := FILTER (fun p => ¬ EVEN p.1 ∧ ¬ EVEN p.2) moves
    let ys := xs.map (fun p => (p.1, canonicalRegs data p.2))
    let to_c := map_insert ys data.to_canonical
    let zs := ys.map (fun p => (p.2,p.1))
    let to_l := map_insert zs data.to_latest
    {data with to_canonical := to_c, to_latest := to_l}
  else empty_data

/- HOL4: canonicalArith data (all arith cases) -/
def canonicalArith (data : knowledge) : arith → arith
  | .Binop op r1 r2 r3 => .Binop op r1 (canonicalRegs' r1 data r2) (canonicalImmReg' r1 data r3)
  | .Shift s r1 r2 ri => .Shift s r1 (canonicalRegs' r1 data r2) (canonicalImmReg' r1 data ri)
  | .Div r1 r2 r3 => .Div r1 (canonicalRegs data r2) (canonicalRegs data r3)
  | .LongMul r1 r2 r3 r4 => .LongMul r1 r2 (canonicalRegs data r3) (canonicalRegs data r4)
  | .LongDiv r1 r2 r3 r4 r5 => .LongDiv r1 r2 (canonicalRegs data r3) (canonicalRegs data r4) (canonicalRegs data r5)
  | .AddCarry r1 r2 r3 r4 => .AddCarry r1 (canonicalRegs' r1 data r2) (canonicalRegs' r1 data r3) r4
  | .AddOverflow r1 r2 r3 r4 => .AddOverflow r1 (canonicalRegs' r1 data r2) (canonicalRegs' r1 data r3) r4
  | .SubOverflow r1 r2 r3 r4 => .SubOverflow r1 (canonicalRegs' r1 data r2) (canonicalRegs' r1 data r3) r4
  | .IMul r1 r2 r3 r4 => .IMul r1 (canonicalRegs' r1 data r2) (canonicalRegs' r1 data r3) r4
  | .IDiv r1 r2 r3 r4 => .IDiv r1 r2 (canonicalRegs data r3) (canonicalRegs' r2 data r4)

/- HOL4: canonicalFp data (all fp cases) -/
def canonicalFp (data : knowledge) : fp → fp
  | .FPLess r1 r2 r3 => .FPLess r1 (canonicalRegs data r2) (canonicalRegs data r3)
  | .FPLessEqual r1 r2 r3 => .FPLessEqual r1 (canonicalRegs data r2) (canonicalRegs data r3)
  | .FPEqual r1 r2 r3 => .FPEqual r1 (canonicalRegs data r2) (canonicalRegs data r3)
  | .FPAbs r1 r2 => .FPAbs r1 (canonicalRegs data r2)
  | .FPNeg r1 r2 => .FPNeg r1 (canonicalRegs data r2)
  | .FPSqrt r1 r2 => .FPSqrt r1 (canonicalRegs data r2)
  | .FPAdd r1 r2 r3 => .FPAdd r1 (canonicalRegs data r2) (canonicalRegs data r3)
  | .FPSub r1 r2 r3 => .FPSub r1 (canonicalRegs data r2) (canonicalRegs data r3)
  | .FPMul r1 r2 r3 => .FPMul r1 (canonicalRegs data r2) (canonicalRegs data r3)
  | .FPDiv r1 r2 r3 => .FPDiv r1 (canonicalRegs data r2) (canonicalRegs data r3)
  | .FPFma r1 r2 r3 => .FPFma r1 (canonicalRegs data r2) (canonicalRegs data r3)
  | .FPMov r1 r2 => .FPMov r1 (canonicalRegs data r2)
  | .FPMovToReg r1 r2 r3 => .FPMovToReg r1 (canonicalRegs data r2) (canonicalRegs data r3)
  | .FPMovFromReg r1 r2 r3 => .FPMovFromReg r1 (canonicalRegs data r2) (canonicalRegs data r3)
  | .FPToInt r1 r2 => .FPToInt r1 (canonicalRegs data r2)
  | .FPFromInt r1 r2 => .FPFromInt r1 (canonicalRegs data r2)

/- HOL4: intToNum i = if i < 0 then 2 * Num (-i) - 1 else 2 * Num i -/
def intToNum (i : Int) : Nat := if i < 0 then 2 * Int.natAbs (-i) - 1 else 2 * Int.natAbs i

/- HOL4: shiftToNum Lsl=40, Lsr=41, Asr=42, Ror=43 -/
def shiftToNum : ast.shift → Nat
  | .Lsl => 40 | .Lsr => 41 | .Asr => 42 | .Ror => 43

/- HOL4: arithOpToNum Add=35, Sub=36, And=37, Or=38, Xor=39 -/
def arithOpToNum : binop → Nat
  | .Add => 35 | .Sub => 36 | .And => 37 | .Or => 38 | .Xor => 39

/- HOL4: regImmToNumList (Reg r)=[33;r+100] / (Imm i)=[34;intToNum i] -/
def regImmToNumList : reg_imm → List Nat
  | .Reg r => [33,r+100] | .Imm i => [34,intToNum i]

/- HOL4: arithToNumList (all arith cases) -/
def arithToNumList : arith → List Nat
  | .Binop op _ r2 ri => [25,arithOpToNum op,r2+100] ++ regImmToNumList ri
  | .LongMul _ _ r3 r4 => [26,r3+100,r4+100]
  | .LongDiv _ _ r3 r4 r5 => [27,r3+100,r4+100,r5+100]
  | .Shift s _ r2 ri => [28,shiftToNum s,r2+100] ++ regImmToNumList ri
  | .Div _ r2 r3 => [29,r2+100,r3+100]
  | .AddCarry _ r2 r3 _ => [30,r2+100,r3+100]
  | .AddOverflow _ r2 r3 _ => [31,r2+100,r3+100]
  | .SubOverflow _ r2 r3 _ => [32,r2+100,r3+100]
  | .IMul _ r2 r3 _ => [48,r2+100,r3+100]
  | .IDiv _ _ r3 r4 => [49,r3+100,r4+100]

/- HOL4: memOpToNum Load=21, Load8=22, Load16=46, Load32=44, Store=23, Store8=47, Store16=24, Store32=45 -/
def memOpToNum : memop → Nat
  | .Load => 21 | .Load8 => 22 | .Load16 => 46 | .Load32 => 44
  | .Store => 23 | .Store8 => 47 | .Store16 => 24 | .Store32 => 45

/- HOL4: loadToNumList op a ofs = [memOpToNum op;a+100;intToNum ofs] -/
def loadToNumList (op : memop) (a : Nat) (ofs : Int) := [memOpToNum op,a+100,intToNum ofs]

/- HOL4: fpToNumList (all fp cases) -/
def fpToNumList : fp → List Nat
  | .FPLess _ r2 r3 => [5,r2+100,r3+100] | .FPLessEqual _ r2 r3 => [6,r2+100,r3+100]
  | .FPEqual _ r2 r3 => [7,r2+100,r3+100] | .FPAbs _ r2 => [8,r2+100]
  | .FPNeg _ r2 => [9,r2+100] | .FPSqrt _ r2 => [10,r2+100]
  | .FPAdd _ r2 r3 => [11,r2+100,r3+100] | .FPSub _ r2 r3 => [12,r2+100,r3+100]
  | .FPMul _ r2 r3 => [13,r2+100,r3+100] | .FPDiv _ r2 r3 => [14,r2+100,r3+100]
  | .FPFma r1 r2 r3 => [15,r1+100,r2+100,r3+100] | .FPMov _ r2 => [16,r2+100]
  | .FPMovToReg _ r2 r3 => [17,r2+100,r3+100] | .FPMovFromReg _ r2 r3 => [18,r2+100,r3+100]
  | .FPToInt _ r2 => [19,r2+100] | .FPFromInt _ r2 => [20,r2+100]

/- HOL4: instToNumList (Const r w)=[2;intToNum w], Arith=3::..., FP=4::..., _=[1] -/
def instToNumList : inst → List Nat
  | .Const _ w => [2,intToNum w] | .Arith a => 3 :: arithToNumList a
  | .FP f => 4 :: fpToNumList f | _ => [1]

/- HOL4: OpCurrHeapToNumList op r2 = [0;arithOpToNum op;r2+100] -/
def OpCurrHeapToNumList (op : binop) (r2 : Nat) := [0,arithOpToNum op,r2+100]

/- HOL4: firstRegOfArith (all cases) -/
def firstRegOfArith : arith → Nat
  | .Binop _ r _ _ | .Shift _ r _ _ | .Div r _ _ | .LongMul r _ _ _ | .LongDiv r _ _ _ _
  | .AddCarry r _ _ _ | .AddOverflow r _ _ _ | .SubOverflow r _ _ _ | .IMul r _ _ _ | .IDiv r _ _ _ => r

/- HOL4: arithWrites (all cases) -/
def arithWrites : arith → List Nat
  | .Binop _ r _ _ | .Shift _ r _ _ | .Div r _ _ => [r]
  | .LongMul r1 r2 _ _ | .LongDiv r1 r2 _ _ _ | .IDiv r1 r2 _ _ => [r1,r2]
  | .AddCarry r1 _ _ r4 | .AddOverflow r1 _ _ r4 | .SubOverflow r1 _ _ r4
  | .IMul r1 _ _ r4 => [r1,r4]

/- HOL4: arithReads (all cases) -/
def arithReads : arith → List Nat
  | .Binop _ _ r2 (.Reg r3) | .Shift _ _ r2 (.Reg r3) => [r2,r3]
  | .Binop _ _ r2 (.Imm _) | .Shift _ _ r2 (.Imm _) => [r2]
  | .Div _ r2 r3 => [r2,r3] | .LongMul _ _ r3 r4 => [r3,r4]
  | .LongDiv _ _ r3 r4 r5 => [r3,r4,r5] | .AddCarry _ r2 r3 r4 => [r2,r3,r4]
  | .AddOverflow _ r2 r3 _ | .SubOverflow _ r2 r3 _ | .IMul _ r2 r3 _ => [r2,r3]
  | .IDiv _ _ r3 r4 => [r3,r4]

/- HOL4: fpWrites (FPLess/FPLessEqual/FPEqual/FPMovToReg cases, otherwise []) -/
def fpWrites : fp → List Nat
  | .FPLess r _ _ | .FPLessEqual r _ _ | .FPEqual r _ _ => [r]
  | .FPMovToReg r1 r2 _ => [r1,r2]
  | _ => []

/- HOL4: add_to_data_aux data r i x = ... -/
def add_to_data_aux (data : knowledge) (r : Nat) (i : List Nat) (x : wordLang.prog) : knowledge × wordLang.prog :=
  match balanced_map.lookup listCmp i data.instrs_mem with
  | some r' => let k := lookup_any r' data.to_latest r'; if EVEN r then (data, .Move 0 [(r,k)]) else
      ({data with to_canonical := sptree.insert r r' data.to_canonical, to_latest := sptree.insert r' r data.to_latest}, .Move 0 [(r,k)])
  | none => if EVEN r then (data, x) else
      (let d := {data with instrs_mem := balanced_map.insert listCmp i r data.instrs_mem}
       let d := {d with to_canonical := sptree.insert r r data.to_canonical}
       ({d with to_latest := sptree.insert r r data.to_latest}, x))

/- HOL4: add_to_data data r adjusted x = add_to_data_aux data r (instToNumList adjusted) (Inst x) -/
def add_to_data (data : knowledge) (r : Nat) (adjusted : inst) (x : inst) := add_to_data_aux data r (instToNumList adjusted) (.Inst x)

/- HOL4: add_to_data_const data r w = ... -/
def add_to_data_const (data : knowledge) (r : Nat) (w : Int) : knowledge × wordLang.prog :=
  let i := instToNumList (.Const r w)
  match balanced_map.lookup listCmp i data.instrs_mem with
  | some r' => ({data with to_canonical := sptree.insert r r' data.to_canonical, to_latest := sptree.insert r' r data.to_latest}, .Inst (.Const r w))
  | none => (let d := {data with instrs_mem := balanced_map.insert listCmp i r data.instrs_mem}
      let d := {d with to_canonical := sptree.insert r r data.to_canonical}
      ({d with to_latest := sptree.insert r r data.to_latest}, .Inst (.Const r w)))

/- HOL4: add_to_load_aux data r i x = ... -/
def add_to_load_aux (data : knowledge) (r : Nat) (i : List Nat) (x : wordLang.prog) : knowledge × wordLang.prog :=
  match balanced_map.lookup listCmp i data.loads_mem with
  | some r' => let k := lookup_any r' data.to_latest r'; if EVEN r then (data, .Move 0 [(r,k)]) else
      ({data with to_canonical := sptree.insert r r' data.to_canonical, to_latest := sptree.insert r' r data.to_latest}, .Move 0 [(r,k)])
  | none => if EVEN r then (data,x) else
      (let d := {data with loads_mem := balanced_map.insert listCmp i r data.loads_mem}
       let d := {d with to_canonical := sptree.insert r r data.to_canonical}
       ({d with to_latest := sptree.insert r r data.to_latest}, x))

/- HOL4: can_mem_arith (all cases) -/
def can_mem_arith : arith → Prop
  | .Binop _ _ r1 (.Reg r2) => ODD r1 ∧ ODD r2 | .Binop _ _ r1 (.Imm _) => ODD r1
  | .Div _ r1 r2 => ODD r1 ∧ ODD r2 | .Shift _ _ r (.Imm _) => ODD r | _ => False

/- HOL4: is_store Load/Load8/Load16/Load32 = F, Store/... = T -/
def is_store : memop → Prop
  | .Load | .Load8 | .Load16 | .Load32 => False
  | .Store | .Store8 | .Store16 | .Store32 => True

/- HOL4: word_cseInst data inst (all equations) -/
def word_cseInst (data : knowledge) : inst → knowledge × wordLang.prog
  | .Skip => (data,.Inst .Skip)
  | .Const r w => let data := invalidate_data data r; if EVEN r then (data,.Inst (.Const r w)) else add_to_data_const data r w
  | .Arith a =>
      let r := firstRegOfArith a
      let data := invalidate_regs data (arithWrites a)
      let a' := canonicalArith data a
      let rds := arithReads a'
      if can_mem_arith a' ∧ ¬ r ∈ rds then add_to_data (register_reads data rds) r (.Arith a') (.Arith a)
      else (data,.Inst (.Arith a))
  | .Mem op r (.Addr a ofs) =>
      if is_store op then ({data with loads_mem := balanced_map.empty}, .Inst (.Mem op r (.Addr a ofs)))
      else let data := invalidate_data data r
        if EVEN r ∨ EVEN a ∨ a = r then (data,.Inst (.Mem op r (.Addr a ofs)))
        else let a' := canonicalRegs' r data a; add_to_load_aux (register_read data a') r (loadToNumList op a' ofs) (.Inst (.Mem op r (.Addr a ofs)))
  | .FP f => (invalidate_regs data (fpWrites f), .Inst (.FP f))

/- HOL4: dest_Var (Var v) = SOME v / dest_Var _ = NONE -/
def dest_Var : wordLang.exp → Option Nat | .Var v => some v | _ => none

/- HOL4: bm_inter_eq_acc and bm_inter_eq -/
def bm_inter_eq_acc {α : Type} (m2 : balanced_map.Tree (List Nat) α) : balanced_map.Tree (List Nat) α → balanced_map.Tree (List Nat) α → balanced_map.Tree (List Nat) α
  | .Tip, acc => acc
  | .Bin _ k v l r, acc => bm_inter_eq_acc m2 l (bm_inter_eq_acc m2 r (if balanced_map.lookup listCmp k m2 = some v then balanced_map.insert listCmp k v acc else acc))
def bm_inter_eq {α : Type} (m1 m2 : balanced_map.Tree (List Nat) α) := bm_inter_eq_acc m2 m1 balanced_map.empty

/- HOL4: merge_data d1 d2 = <| to_canonical := inter_eq ...; to_latest := LN; gets_mem := FILTER ...; instrs_mem := ...; loads_mem := ... |> -/
def merge_data (d1 d2 : knowledge) : knowledge :=
  {to_canonical := sptree.inter_eq d1.to_canonical d2.to_canonical, to_latest := HOL.LN,
   gets_mem := FILTER (fun p => ALOOKUP d2.gets_mem p.1 = some p.2) d1.gets_mem,
   instrs_mem := bm_inter_eq d1.instrs_mem d2.instrs_mem, loads_mem := bm_inter_eq d1.loads_mem d2.loads_mem}

/- HOL4: word_cse data prog (all equations in source definition) -/
def word_cse : knowledge → wordLang.prog → knowledge × wordLang.prog
  | data, .Move r rs => let data' := canonicalMoveRegs data rs; (data',.Move r rs)
  | data, .Inst i => word_cseInst data i
  | data, .Get r x =>
      let data := invalidate_data data r
      match ALOOKUP data.gets_mem x with
      | none => if EVEN r then (data,.Get r x) else ({data with gets_mem := (x,r)::data.gets_mem, to_canonical := sptree.insert r r data.to_canonical, to_latest := sptree.insert r r data.to_latest}, .Get r x)
      | some k => if EVEN r then (data,.Move 1 [(r,lookup_any k data.to_latest k)]) else ({data with to_canonical := sptree.insert r k data.to_canonical, to_latest := sptree.insert k r data.to_latest}, .Move 1 [(r,lookup_any k data.to_latest k)])
  | data, .Set x e => if x = store_name.CurrHeap then (empty_data,.Set x e) else
      let new_gets_mem := FILTER (fun p => p.1 ≠ x) data.gets_mem
      match dest_Var e with
      | none => ({data with gets_mem := new_gets_mem}, .Set x e)
      | some v => if EVEN v then ({data with gets_mem := new_gets_mem}, .Set x e) else ({data with gets_mem := (x,canonicalRegs data v)::new_gets_mem, to_canonical := sptree.insert v (lookup_any v data.to_canonical v) data.to_canonical}, .Set x e)
  | data, .MustTerminate p => let (d,q) := word_cse data p; (d,.MustTerminate q)
  | _, .Call ret dest args h => (empty_data,.Call ret dest args h)
  | data, .Seq p q => let (d,p') := word_cse data p; let (d',q') := word_cse d q; (d',.Seq p' q')
  | data, .If c r ri p q => let (d,p') := word_cse data p; let (d',q') := word_cse data q; (merge_data d d',.If c r ri p' q')
  | data, .OpCurrHeap b r1 r2 => let data := invalidate_data data r1; if EVEN r2 ∨ r2 = r1 then (data,.OpCurrHeap b r1 r2) else let r2' := canonicalRegs' r1 data r2; add_to_data_aux (register_read data r2') r1 (OpCurrHeapToNumList b r2') (.OpCurrHeap b r1 r2)
  | data, .LocValue r l => add_to_data_aux (invalidate_data data r) r [48,l] (.LocValue r l)
  | data, .Skip => (data,.Skip)
  | data, .Store e r => ({data with loads_mem := balanced_map.empty},.Store e r)
  | data, .Assign r e => (data,.Assign r e)
  | data, .Raise r => (data,.Raise r)
  | data, .Return r rs => (data,.Return r rs)
  | data, .Tick => (data,.Tick)
  | _, .Alloc r m => (empty_data,.Alloc r m)
  | _, .Install p l cp dp dpe m => (empty_data,.Install p l cp dp dpe m)
  | data, .DataBufferWrite r1 r2 => (data,.DataBufferWrite r1 r2)
  | _, .FFI s p1 l1 p2 l2 m => (empty_data,.FFI s p1 l1 p2 l2 m)
  | data, .StoreConsts r1 r2 r3 r4 payload => let data := invalidate_regs data [r1,r2,r3,r4]; ({data with loads_mem := balanced_map.empty},.StoreConsts r1 r2 r3 r4 payload)
  | data, .ShareInst op r exp => (if is_store op then data else invalidate_data data r, .ShareInst op r exp)
  | _, .Loop names c exits => let (_,c') := word_cse empty_data c; (empty_data,.Loop names c' exits)
  | data, .Break k => (data,.Break k) | data, .Continue k => (data,.Continue k)
  | data, .PtrEq dst v1 v2 tw fw => (invalidate_data data dst,.PtrEq dst v1 v2 tw fw)

/- HOL4: word_common_subexp_elim prog = SND (word_cse empty_data prog) -/
def word_common_subexp_elim (prog : wordLang.prog) := (word_cse empty_data prog).2

end word_cse
