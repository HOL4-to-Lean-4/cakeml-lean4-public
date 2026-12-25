import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.RegAlloc.RegAlloc
import CakeML.Prelude.TypeDefinition

open Classical
noncomputable section
namespace word_copy
open HOL wordLang reg_alloc
open asm (inst reg_imm binop cmp memop addr)
open stackLang (store_name)

/- HOL4: Datatype:
  copy_state = <| to_eq : num num_map ; from_eq : num num_map ;
                  store_to_eq : (store_name,num) alist ; next : num |>
-/
structure copy_state where
  to_eq : HOL.num_map Nat
  from_eq : HOL.num_map Nat
  store_to_eq : List (store_name × Nat)
  next : Nat
  deriving Inhabited

/- HOL4: copy_state_size (copy_state a0 a1 a2 a3) =
    1 + (spt_size (λx. x) a0 + (spt_size (λx. x) a1 +
      (list_size (pair_size store_name_size (λx. x)) a2 + a3))) -/
def copy_state_size (s : copy_state) : Nat :=
  1 + (sptree.spt_size id s.to_eq + (sptree.spt_size id s.from_eq +
    (HOL.list_size (HOL.pair_size stackLang.store_name_size id) s.store_to_eq + s.next)))

/- HOL4: copy_state_CASE (copy_state a0 a1 a2 a3) f = f a0 a1 a2 a3 -/
def copy_state_CASE {α : Type} (s : copy_state)
    (f : HOL.num_map Nat → HOL.num_map Nat → List (store_name × Nat) → Nat → α) : α :=
  f s.to_eq s.from_eq s.store_to_eq s.next

private abbrev copy_state_repr := HOL.num_map Nat × HOL.num_map Nat × List (store_name × Nat) × Nat

/- HOL4: (∀a. copy_state_ABS (copy_state_REP a) = a) ∧
    ∀r. (λx. T) r ⇔ copy_state_REP (copy_state_ABS r) = r -/
opaque copy_state_bij : HOL.Aux.DatatypeBijection copy_state_repr copy_state := {
  abs := fun (a,b,c,d) => ⟨a,b,c,d⟩
  rep := fun s => (s.to_eq,s.from_eq,s.store_to_eq,s.next)
  abs_rep := by intro s; cases s; rfl
  rep_abs := by intro r; rcases r with ⟨a,b,c,d⟩; rfl
}

/- HOL4: word_copy$copy_state_ABS -/
def copy_state_ABS := copy_state_bij.abs
/- HOL4: word_copy$copy_state_REP -/
def copy_state_REP := copy_state_bij.rep
/- HOL4: copy_state_CONS = copy_state_ABS -/
abbrev copy_state_CONS := copy_state_ABS

/- HOL4: word_copy$recordtype.copy_state -/
abbrev recordtype.copy_state := copy_state.mk
namespace recordtype.copy_state.seldef
/- HOL4: (copy_state s s0 l n).to_eq = s -/
abbrev to_eq := word_copy.copy_state.to_eq
/- HOL4: (copy_state s s0 l n).from_eq = s0 -/
abbrev from_eq := word_copy.copy_state.from_eq
/- HOL4: (copy_state s s0 l n).store_to_eq = l -/
abbrev store_to_eq := word_copy.copy_state.store_to_eq
/- HOL4: (copy_state s s0 l n).next = n -/
abbrev next := word_copy.copy_state.next
/- HOL4: copy_state s s0 l n with to_eq updated_by f = copy_state (f s) s0 l n -/
def to_eq_fupd (f : HOL.num_map Nat → HOL.num_map Nat) (s : word_copy.copy_state) :=
  {s with to_eq := f s.to_eq}
/- HOL4: copy_state s s0 l n with from_eq updated_by f = copy_state s (f s0) l n -/
def from_eq_fupd (f : HOL.num_map Nat → HOL.num_map Nat) (s : word_copy.copy_state) :=
  {s with from_eq := f s.from_eq}
/- HOL4: copy_state s s0 l n with store_to_eq updated_by f = copy_state s s0 (f l) n -/
def store_to_eq_fupd (f : List (store_name × Nat) → List (store_name × Nat)) (s : word_copy.copy_state) :=
  {s with store_to_eq := f s.store_to_eq}
/- HOL4: copy_state s s0 l n with next updated_by f = copy_state s s0 l (f n) -/
def next_fupd (f : Nat → Nat) (s : word_copy.copy_state) := {s with next := f s.next}
end recordtype.copy_state.seldef

/- HOL4: empty_eq = <| to_eq := LN ; from_eq := LN; store_to_eq := []; next := 0|> -/
def empty_eq : copy_state := {to_eq := HOL.LN, from_eq := HOL.LN, store_to_eq := [], next := 0}

/- HOL4: lookup_eq cs v = case lookup v cs.to_eq of NONE => v | SOME c => case lookup c cs.from_eq of NONE => v | SOME v' => v' -/
def lookup_eq (cs : copy_state) (v : Nat) : Nat :=
  match sptree.lookup v cs.to_eq with
  | none => v
  | some c => match sptree.lookup c cs.from_eq with | none => v | some v' => v'

/- HOL4: lookup_eq_imm cs vi = case vi of Reg v => Reg (lookup_eq cs v) | Imm v4 => vi -/
def lookup_eq_imm (cs : copy_state) : reg_imm → reg_imm
  | .Reg v => .Reg (lookup_eq cs v)
  | x => x

/- HOL4: remove_eq cs v = case lookup v cs.to_eq of NONE => cs | SOME c => empty_eq -/
def remove_eq (cs : copy_state) (v : Nat) : copy_state :=
  match sptree.lookup v cs.to_eq with | none => cs | some _ => empty_eq

/- HOL4: (remove_eqs cs [] = cs) ∧ (remove_eqs cs (v::vs) = remove_eqs (remove_eq cs v) vs) -/
def remove_eqs : copy_state → List Nat → copy_state
  | cs, [] => cs
  | cs, v :: vs => remove_eqs (remove_eq cs v) vs

/- HOL4: copy_prop_inst (all equations in the source definition) -/
private def copy_prop_inst_instruction : inst → copy_state → inst × copy_state
  | .Skip, cs => (.Skip, cs)
  | .Const r w, cs => (.Const r w, remove_eq cs r)
  | .Arith (.Binop bop r1 r2 ri), cs =>
      let cs' := remove_eq cs r1
      let r2' := lookup_eq cs r2
      let ri' := lookup_eq_imm cs ri
      let ri'' := if ri' = .Reg r1 then ri else ri'
      (.Arith (.Binop bop r1 r2' ri''), cs')
  | .Arith (.Shift sh r1 r2 n), cs =>
      let cs' := remove_eq cs r1
      let r2' := lookup_eq cs r2
      let n' := lookup_eq_imm cs n
      let n'' := if n' = .Reg r1 then n else n'
      (.Arith (.Shift sh r1 r2' n''), cs')
  | .Arith (.Div r1 r2 r3), cs =>
      (.Arith (.Div r1 (lookup_eq cs r2) (lookup_eq cs r3)), remove_eq cs r1)
  | .Arith (.AddCarry r1 r2 r3 r4), cs =>
      let cs' := remove_eqs cs [r1,r4]
      let r3' := lookup_eq cs r3
      let r3'' := if r3' = r1 then r3 else r3'
      (.Arith (.AddCarry r1 (lookup_eq cs r2) r3'' r4), cs')
  | .Arith (.AddOverflow r1 r2 r3 r4), cs =>
      let cs' := remove_eqs cs [r1,r4]
      let r3' := lookup_eq cs r3
      let r3'' := if r3' = r1 then r3 else r3'
      (.Arith (.AddOverflow r1 (lookup_eq cs r2) r3'' r4), cs')
  | .Arith (.SubOverflow r1 r2 r3 r4), cs =>
      let cs' := remove_eqs cs [r1,r4]
      let r3' := lookup_eq cs r3
      let r3'' := if r3' = r1 then r3 else r3'
      (.Arith (.SubOverflow r1 (lookup_eq cs r2) r3'' r4), cs')
  | .Arith (.IMul r1 r2 r3 r4), cs =>
      let cs' := remove_eqs cs [r1,r4]
      let r3' := lookup_eq cs r3
      let r3'' := if r3' = r1 then r3 else r3'
      (.Arith (.IMul r1 (lookup_eq cs r2) r3'' r4), cs')
  | .Arith (.IDiv r1 r2 r3 r4), cs =>
      let r4' := lookup_eq cs r4
      let r4'' := if r4' = r2 then r4 else r4'
      (.Arith (.IDiv r1 r2 (lookup_eq cs r3) r4''), remove_eqs cs [r2,r1])
  | .Arith (.LongMul r1 r2 r3 r4), cs =>
      (.Arith (.LongMul r1 r2 r3 r4), remove_eqs cs [r1,r2])
  | .Arith (.LongDiv r1 r2 r3 r4 r5), cs =>
      (.Arith (.LongDiv r1 r2 (lookup_eq cs r3) (lookup_eq cs r4) (lookup_eq cs r5)), remove_eqs cs [r2,r1])
  | .Mem .Load r (.Addr a w), cs => (.Mem .Load r (.Addr (lookup_eq cs a) w), remove_eq cs r)
  | .Mem .Store r (.Addr a w), cs => (.Mem .Store (lookup_eq cs r) (.Addr (lookup_eq cs a) w), cs)
  | .Mem .Load8 r (.Addr a w), cs => (.Mem .Load8 r (.Addr (lookup_eq cs a) w), remove_eq cs r)
  | .Mem .Store8 r (.Addr a w), cs => (.Mem .Store8 (lookup_eq cs r) (.Addr (lookup_eq cs a) w), cs)
  | .Mem .Load16 r (.Addr a w), cs => (.Mem .Load16 r (.Addr (lookup_eq cs a) w), remove_eq cs r)
  | .Mem .Store16 r (.Addr a w), cs => (.Mem .Store16 (lookup_eq cs r) (.Addr (lookup_eq cs a) w), cs)
  | .Mem .Load32 r (.Addr a w), cs => (.Mem .Load32 r (.Addr (lookup_eq cs a) w), remove_eq cs r)
  | .Mem .Store32 r (.Addr a w), cs => (.Mem .Store32 (lookup_eq cs r) (.Addr (lookup_eq cs a) w), cs)
  | .FP (.FPLess r f1 f2), cs => (.FP (.FPLess r f1 f2), remove_eq cs r)
  | .FP (.FPLessEqual r f1 f2), cs => (.FP (.FPLessEqual r f1 f2), remove_eq cs r)
  | .FP (.FPEqual r f1 f2), cs => (.FP (.FPEqual r f1 f2), remove_eq cs r)
  | .FP (.FPMovToReg r1 r2 d), cs => (.FP (.FPMovToReg r1 r2 d), remove_eqs cs [r1,r2])
  | .FP (.FPMovFromReg d r1 r2), cs =>
      let r1' := lookup_eq cs r1
      let r2' := lookup_eq cs r2
      let (a,b) := if r1' = r2' then (r1,r2) else (r1',r2')
      (.FP (.FPMovFromReg d a b), cs)
  | .FP x, cs => (.FP x, cs)

/- HOL4: (copy_prop_inst Skip cs = (Skip,cs)) ∧
  (copy_prop_inst (Const reg w) cs = (Inst (Const reg w), remove_eq cs reg)) -/
def copy_prop_inst (i : inst) (cs : copy_state) : wordLang.prog × copy_state :=
  match i with
  | .Skip => (.Skip, cs)
  | _ => let (i', cs') := copy_prop_inst_instruction i cs; (.Inst i', cs')

/- HOL4: set_eq cs x y = if is_alloc_var x ∧ is_alloc_var y then ... else cs -/
def set_eq (cs : copy_state) (x y : Nat) : copy_state :=
  if is_alloc_var x ∧ is_alloc_var y then
    match sptree.lookup y cs.to_eq with
    | some c => (if (sptree.lookup c cs.from_eq).isNone then
        ⟨sptree.insert x cs.next (sptree.insert y cs.next cs.to_eq), sptree.insert cs.next x cs.from_eq,
         cs.store_to_eq, cs.next + 1⟩
      else ⟨sptree.insert x c cs.to_eq, sptree.insert c x cs.from_eq,
         cs.store_to_eq, cs.next⟩)
    | none => ⟨sptree.insert x cs.next (sptree.insert y cs.next cs.to_eq), sptree.insert cs.next x cs.from_eq,
         cs.store_to_eq, cs.next + 1⟩
  else cs

/- HOL4: set_store_eq cs s y = if is_alloc_var y then ... else empty_eq -/
def set_store_eq (cs : copy_state) (s : store_name) (y : Nat) : copy_state :=
  if is_alloc_var y then
    match sptree.lookup y cs.to_eq with
    | some c => (if (sptree.lookup c cs.from_eq).isNone then
        ⟨sptree.insert y cs.next cs.to_eq, sptree.insert cs.next y cs.from_eq,
         (s,cs.next) :: cs.store_to_eq, cs.next + 1⟩
      else ⟨cs.to_eq, cs.from_eq, (s,c) :: cs.store_to_eq, cs.next⟩)
    | none => ⟨sptree.insert y cs.next cs.to_eq, sptree.insert cs.next y cs.from_eq,
         (s,cs.next) :: cs.store_to_eq, cs.next + 1⟩
  else empty_eq

/- HOL4: lookup_store_eq cs s = case ALOOKUP cs.store_to_eq s of NONE => NONE | SOME c => case lookup c cs.from_eq of NONE => NONE | SOME v' => SOME v' -/
def lookup_store_eq (cs : copy_state) (s : store_name) : Option Nat :=
  match ALOOKUP cs.store_to_eq s with | none => none | some c => sptree.lookup c cs.from_eq

/- HOL4: merge_eqs cs ds = <| to_eq := inter_eq cs.to_eq ds.to_eq; from_eq := inter_eq cs.from_eq ds.from_eq; store_to_eq := FILTER ...; next := MAX cs.next ds.next |> -/
def merge_eqs (cs ds : copy_state) : copy_state :=
  {to_eq := sptree.inter_eq cs.to_eq ds.to_eq, from_eq := sptree.inter_eq cs.from_eq ds.from_eq,
   store_to_eq := FILTER (fun p => ALOOKUP cs.store_to_eq p.1 = some p.2 ∧ ALOOKUP ds.store_to_eq p.1 = some p.2) cs.store_to_eq,
   next := MAX cs.next ds.next}

/- HOL4: (copy_prop_move [] cs = ([],cs)) ∧ (copy_prop_move ((x,y)::xs) cs = ...) -/
def copy_prop_move : List (Nat × Nat) → copy_state → List (Nat × Nat) × copy_state
  | [], cs => ([], cs)
  | (x,y) :: xs, cs =>
      let y' := lookup_eq cs y
      let (ms,cs') := copy_prop_move xs cs
      let cs'' := set_eq (remove_eq cs' x) x y
      ((x,y') :: ms, cs'')

/- HOL4: copy_prop_share exp cs = case exp of Var r => Var (lookup_eq cs r) | Op Add [Var r;Const c] => Op Add [Var (lookup_eq cs r);Const c] | _ => exp -/
def copy_prop_share (exp : wordLang.exp) (cs : copy_state) : wordLang.exp :=
  match exp with
  | .Var r => .Var (lookup_eq cs r)
  | .Op .Add [.Var r, .Const c] => .Op .Add [.Var (lookup_eq cs r), .Const c]
  | x => x

/- HOL4: copy_prop_prog (all equations in the source definition) -/
def copy_prop_prog : wordLang.prog → copy_state → wordLang.prog × copy_state
  | .Skip, cs => (.Skip, cs)
  | .Move pri xs, cs =>
      let tt := xs.map Prod.fst
      let ss := xs.map Prod.snd
      if EVERY (fun t => ¬ t ∈ ss) tt then
        let (xs',cs') := copy_prop_move xs cs
        (.Move pri xs', cs')
      else (.Move pri xs, empty_eq)
  | .Inst i, cs => copy_prop_inst i cs
  | .Return v1 v2, cs => (.Return (lookup_eq cs v1) (v2.map (lookup_eq cs)), cs)
  | .Raise v, cs => (.Raise (lookup_eq cs v), cs)
  | .OpCurrHeap b dst src, cs =>
      let src' := lookup_eq cs src
      let src'' := if src' = dst then src else src'
      (.OpCurrHeap b dst src'', remove_eq cs dst)
  | .Tick, cs => (.Tick, cs)
  | .MustTerminate p, cs => let (p',cs') := copy_prop_prog p cs; (.MustTerminate p',cs')
  | .Seq p q, cs =>
      let (p',cs') := copy_prop_prog p cs
      let (q',cs'') := copy_prop_prog q cs'
      (.Seq p' q', cs'')
  | .If cmp r ri p q, cs =>
      let r' := lookup_eq cs r
      let ri' := lookup_eq_imm cs ri
      let (p',cs') := copy_prop_prog p cs
      let (q',cs'') := copy_prop_prog q cs
      (.If cmp r' ri' p' q', merge_eqs cs' cs'')
  | .Set name exp, cs => match exp with
      | .Var n => let n' := lookup_eq cs n; (.Set name (.Var n'), set_store_eq cs name n)
      | _ => (.Set name exp, empty_eq)
  | .Get n name, cs => match lookup_store_eq cs name with
      | none => (.Get n name, set_store_eq (remove_eq cs n) name n)
      | some v => if v ≠ n then let (xs',cs') := copy_prop_move [(n,v)] cs; (.Move 0 xs',cs') else (.Skip,cs)
  | .Call ret dest args handler, _ => (.Call ret dest args handler, empty_eq)
  | .Alloc r live, _ => (.Alloc r live, empty_eq)
  | .StoreConsts a b c d ws, cs => (.StoreConsts a b c d ws, remove_eqs cs [a,b,c,d])
  | .LocValue r l, cs => (.LocValue r l, remove_eq cs r)
  | .Install a b c d e live, _ => (.Install a b c d e live, empty_eq)
  | .DataBufferWrite r1 r2, cs => (.DataBufferWrite (lookup_eq cs r1) (lookup_eq cs r2), cs)
  | .FFI i a b c d live, _ => (.FFI i a b c d live, empty_eq)
  | .ShareInst op v exp, cs => (.ShareInst op v (copy_prop_share exp cs), remove_eq cs v)
  | .Loop names body exits, _ => let (body',_) := copy_prop_prog body empty_eq; (.Loop names body' exits, empty_eq)
  | .Break k, cs => (.Break k, cs)
  | .Continue k, cs => (.Continue k, cs)
  | p, _ => (p, empty_eq)

/- HOL4: copy_prop (e:wordLang$prog) = FST (copy_prop_prog e empty_eq) -/
def copy_prop (e : wordLang.prog) : wordLang.prog := (copy_prop_prog e empty_eq).1

end word_copy
