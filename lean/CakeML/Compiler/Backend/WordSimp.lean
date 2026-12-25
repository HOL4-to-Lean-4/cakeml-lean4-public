import CakeML.Compiler.Backend.WordLang
import CakeML.Prelude.IntBitwise
import CakeML.Misc.Misc

open Classical
noncomputable section
namespace word_simp
open HOL wordLang misc int_bitwise
open asm (inst arith fp reg_imm binop cmp memop addr)
open stackLang (store_name)

/- HOL4: SmartSeq p1 p2 = if p1 = Skip then p2 else Seq p1 p2 -/
def SmartSeq (p1 p2 : prog) : prog := if p1 = .Skip then p2 else .Seq p1 p2

/- HOL4: Seq_assoc equations -/
def Seq_assoc_fuel : Nat → prog → prog → prog
  | 0, p1, p2 => SmartSeq p1 p2
  | fuel+1, p1, p2 => match p2 with
  | .Skip => p1
  | .Seq q1 q2 => Seq_assoc_fuel fuel (Seq_assoc_fuel fuel p1 q1) q2
  | .If v n r q1 q2 => SmartSeq p1 (.If v n r (Seq_assoc_fuel fuel .Skip q1) (Seq_assoc_fuel fuel .Skip q2))
  | .MustTerminate q => SmartSeq p1 (.MustTerminate (Seq_assoc_fuel fuel .Skip q))
  | .Call ret dest args handler =>
      SmartSeq p1 (.Call (ret.map (fun z => (z.1,z.2.1,Seq_assoc_fuel fuel .Skip z.2.2.1,z.2.2.2.1,z.2.2.2.2))) dest args
        (handler.map (fun z => (z.1,Seq_assoc_fuel fuel .Skip z.2.1,z.2.2.1,z.2.2.2))))
  | .Loop names body exits => SmartSeq p1 (.Loop names (Seq_assoc_fuel fuel .Skip body) exits)
  | other => SmartSeq p1 other

def Seq_assoc (p1 p2 : prog) : prog := Seq_assoc_fuel (prog_size p2 + 1) p1 p2


/- HOL4: dest_Seq (Seq p1 p2)=(p1,p2), dest_Seq p=(Skip,p) -/
def dest_Seq : prog → prog × prog | .Seq p1 p2 => (p1,p2) | p => (.Skip,p)

/- HOL4: dest_If (If x1 x2 x3 p1 p2)=SOME (...), otherwise NONE -/
def dest_If : prog → Option (cmp × Nat × reg_imm × prog × prog)
  | .If c n r p q => some (c,n,r,p,q) | _ => none

/- HOL4: dest_If_Eq_Imm p = case dest_If p of SOME (Equal,n,Imm w,p1,p2) => SOME (...) | _ => NONE -/
def dest_If_Eq_Imm (p : prog) : Option (Nat × Int × prog × prog) :=
  match dest_If p with | some (.Equal,n,.Imm w,p1,p2) => some (n,w,p1,p2) | _ => none

/- HOL4: dest_Seq_Assign_Const n p = ... -/
def dest_Seq_Assign_Const (n : Nat) (p : prog) : Option (prog × Int) :=
  let (p1,p2) := dest_Seq p
  match p2 with | .Assign m (.Const w) => if m = n then some (p1,w) else none | _ => none

/- HOL4: strip_const equations -/
def strip_const : List wordLang.exp → Option (List Int)
  | [] => some []
  | .Const w :: cs => (strip_const cs).map (fun ws => w :: ws)
  | _ => none

/- HOL4: int_op op ws = ... -/
def int_op (op : binop) (ws : List Int) : Option Int :=
  match op, ws with
  | .And, _ => some (FOLDR int_and (-1) ws)
  | .Add, _ => some (FOLDR (· + ·) 0 ws)
  | .Or, _ => some (FOLDR int_or 0 ws)
  | .Xor, _ => some (FOLDR int_xor 0 ws)
  | .Sub, [w1,w2] => some (w1-w2)
  | _, _ => none

/- HOL4: int_unsigned bits i = i % &(2 ** bits) -/
def int_unsigned (bits : Nat) (i : Int) : Int := i % (Int.ofNat (2^bits))

/- HOL4: int_signed bits i = let u=int_unsigned bits i in if u < &(2 ** (bits-1)) then u else u-&(2**bits) -/
def int_signed (bits : Nat) (i : Int) : Int :=
  let u := int_unsigned bits i
  if u < (Int.ofNat (2^(bits-1))) then u else u - Int.ofNat (2^bits)

/- HOL4: int_sh bits sh i j = ... -/
def int_sh (bits : Nat) (sh : ast.shift) (i j : Int) : Option Int :=
  let n := (int_unsigned bits j).natAbs
  if n = 0 then some i else if bits ≤ n then none else
    let p : Int := Int.ofNat (2^n)
    match sh with
    | .Lsl => some (i*p)
    | .Lsr => some (int_unsigned bits i / p)
    | .Asr => some (int_signed bits i / p)
    | .Ror => let u := int_unsigned bits i; some (u/p + (u%p) * Int.ofNat (2^(bits-n)))

/- HOL4: int_cmp bits cmp i j = ... -/
def int_cmp (bits : Nat) (c : cmp) (i j : Int) : Prop :=
  let u := int_unsigned bits i; let v := int_unsigned bits j
  match c with
  | .Equal => u = v | .NotEqual => u ≠ v | .Lower => u < v | .NotLower => ¬ u < v
  | .Less => int_signed bits i < int_signed bits j | .NotLess => ¬ int_signed bits i < int_signed bits j
  | .Test => int_and u v = 0 | .NotTest => int_and u v ≠ 0

/- HOL4: const_fp_exp equations -/
def const_fp_exp (bits : Nat) : wordLang.exp → HOL.num_map Int → wordLang.exp
  | .Var v, cs => match sptree.lookup v cs with | some x => .Const x | none => .Var v
  | .Op op args, cs =>
      let aa := args.map (const_fp_exp bits · cs)
      match strip_const aa with
      | some ws => match int_op op ws with | some w => .Const w | none => .Op op (ws.map .Const)
      | none => .Op op aa
  | .Shift sh e e1, cs =>
      let e' := const_fp_exp bits e cs; let e1' := const_fp_exp bits e1 cs
      match e',e1' with
      | .Const i,.Const j => match int_sh bits sh i j with | some k => .Const k | none => .Shift sh e' e1'
      | _,_ => .Shift sh e' e1'
  | e, _ => e

/- HOL4: const_fp_move_cs equations -/
def const_fp_move_cs {α : Type} : List (Nat × Nat) → HOL.num_map α → HOL.num_map α → HOL.num_map α
  | [], _, cs => cs
  | m::ms, ocs, ncs =>
      let v := m.1
      let nncs := match sptree.lookup m.2 ocs with | some c => sptree.insert v c ncs | none => sptree.delete v ncs
      const_fp_move_cs ms ocs nncs

/- HOL4: const_fp_inst_cs equations -/
def const_fp_inst_cs (bits : Nat) : inst → HOL.num_map Int → HOL.num_map Int
  | .Const r _, cs => sptree.delete r cs
  | .Arith (.Binop _ r _ _), cs | .Arith (.Shift _ r _ _), cs | .Arith (.Div r _ _), cs => sptree.delete r cs
  | .Arith (.AddCarry r1 _ _ r2), cs | .Arith (.AddOverflow r1 _ _ r2), cs
  | .Arith (.SubOverflow r1 _ _ r2), cs | .Arith (.IMul r1 _ _ r2), cs => sptree.delete r2 (sptree.delete r1 cs)
  | .Arith (.IDiv r1 r2 _ _), cs | .Arith (.LongMul r1 r2 _ _), cs | .Arith (.LongDiv r1 r2 _ _ _), cs => sptree.delete r1 (sptree.delete r2 cs)
  | .Mem .Load r _ , cs | .Mem .Load32 r _, cs | .Mem .Load8 r _, cs => sptree.delete r cs
  | .FP (.FPLess r _ _), cs | .FP (.FPLessEqual r _ _), cs | .FP (.FPEqual r _ _), cs => sptree.delete r cs
  | .FP (.FPMovToReg r1 r2 _), cs => if bits = 64 then sptree.delete r1 cs else sptree.delete r2 (sptree.delete r1 cs)
  | _, cs => cs

/- HOL4: get_var_imm_cs (Reg r) cs = lookup r cs / (Imm i) _ = SOME i -/
def get_var_imm_cs : reg_imm → HOL.num_map Int → Option Int
  | .Reg r, cs => sptree.lookup r cs | .Imm i, _ => some i

/- HOL4: is_gc_const c = (int_and c 1 = 0) -/
def is_gc_const (c : Int) : Prop := int_and c 1 = 0

/- HOL4: all_names (n,m) = union n m -/
def all_names {α : Type} (p : HOL.num_map α × HOL.num_map α) := sptree.union p.1 p.2

/- HOL4: delete_all n l = FOLDR delete l n -/
def delete_all (n : List Nat) (m : HOL.num_map Int) : HOL.num_map Int := FOLDR (fun x a => sptree.delete x a) m n

/- HOL4: drop_consts equations -/
def drop_consts (cs : HOL.num_map Int) : List Nat → prog
  | [] => .Skip
  | n::ns => match sptree.lookup n cs with | none => drop_consts cs ns | some w => SmartSeq (drop_consts cs ns) (.Assign n (.Const w))

/- HOL4: cmp_symmetric Equal=T, NotEqual=T, otherwise F -/
def cmp_symmetric : cmp → Prop | .Equal | .NotEqual => True | _ => False

/- HOL4: const_fp_if_args cmp lhs rhs cs = ... -/
def const_fp_if_args (c : cmp) (lhs : Nat) (rhs : reg_imm) (cs : HOL.num_map Int) : Nat × reg_imm :=
  match get_var_imm_cs rhs cs with
  | some x => (lhs,.Imm x)
  | none => match sptree.lookup lhs cs, rhs with | some x,.Reg r => if cmp_symmetric c then (r,.Imm x) else (lhs,rhs) | _,_ => (lhs,rhs)

/- HOL4: const_fp_loop equations -/
def const_fp_loop (bits : Nat) : prog → HOL.num_map Int → prog × HOL.num_map Int
  | .Move pri moves, cs => (.Move pri moves, const_fp_move_cs moves cs cs)
  | .Inst i, cs => (.Inst i, const_fp_inst_cs bits i cs)
  | .Assign v e, cs => let e' := const_fp_exp bits e cs; match e' with | .Const c => (.Assign v e',sptree.insert v c cs) | _ => (.Assign v e',sptree.delete v cs)
  | .Get v name, cs => (.Get v name,sptree.delete v cs)
  | .OpCurrHeap b v w, cs => (.OpCurrHeap b v w,sptree.delete v cs)
  | .MustTerminate p, cs => let (p',cs') := const_fp_loop bits p cs; (.MustTerminate p',cs')
  | .Seq p q, cs => let (p',cs') := const_fp_loop bits p cs; let (q',cs'') := const_fp_loop bits q cs'; (.Seq p' q',cs'')
  | .If c lhs rhs p q, cs =>
      match sptree.lookup lhs cs,get_var_imm_cs rhs cs with
      | some a,some b => if int_cmp bits c a b then const_fp_loop bits p cs else const_fp_loop bits q cs
      | _,_ => let (lhs',rhs') := const_fp_if_args c lhs rhs cs; let (p',cs1) := const_fp_loop bits p cs; let (q',cs2) := const_fp_loop bits q cs; (.If c lhs' rhs' p' q',sptree.inter_eq cs1 cs2)
  | .Call ret dest args handler, cs =>
      match ret with
      | none => (SmartSeq (drop_consts cs args) (.Call ret dest args handler),sptree.filter_v is_gc_const cs)
      | some (n,names,rh,l1,l2) => if handler = none then
          let cs' := delete_all n (sptree.filter_v is_gc_const (sptree.inter cs (all_names names)))
          let (rh',cs'') := const_fp_loop bits rh cs'
          (SmartSeq (drop_consts cs args) (.Call (some (n,names,rh',l1,l2)) dest args handler),cs'')
        else (SmartSeq (drop_consts cs args) (.Call ret dest args handler),HOL.LN)
  | .FFI x0 x1 x2 x3 x4 names, cs => (SmartSeq (drop_consts cs [x1,x2,x3,x4]) (.FFI x0 x1 x2 x3 x4 names),sptree.inter cs (all_names names))
  | .LocValue v x, cs => (.LocValue v x,sptree.delete v cs)
  | .Alloc n names, cs => (SmartSeq (drop_consts cs [n]) (.Alloc n names),sptree.filter_v is_gc_const (sptree.inter cs (all_names names)))
  | .StoreConsts a b c d ws, cs => (.StoreConsts a b c d ws,sptree.delete a (sptree.delete b (sptree.delete c (sptree.delete d cs))))
  | .Install r1 r2 r3 r4 r5 names, cs => (SmartSeq (drop_consts cs [r1,r2,r3,r4,r5]) (.Install r1 r2 r3 r4 r5 names),sptree.delete r1 (sptree.filter_v is_gc_const (sptree.inter cs (all_names names))))
  | .Store e v, cs => (.Store (const_fp_exp bits e cs) v,cs)
  | .ShareInst op v e, cs => match op with
      | .Load | .Load8 | .Load16 | .Load32 => (.ShareInst op v (const_fp_exp bits e cs),sptree.delete v cs)
      | _ => (.ShareInst op v (const_fp_exp bits e cs),cs)
  | .Loop names body exits, _ => (.Loop names (const_fp_loop bits body HOL.LN).1 exits,HOL.LN)
  | .PtrEq dst v1 v2 tw fw, cs => (.PtrEq dst v1 v2 tw fw,sptree.delete dst cs)
  | p, cs => (p,cs)

/- HOL4: const_fp bits p = FST (const_fp_loop bits p LN) -/
def const_fp (bits : Nat) (p : prog) := (const_fp_loop bits p HOL.LN).1

/- HOL4: rewrite_duplicate_if_max_reassoc = 8n -/
def rewrite_duplicate_if_max_reassoc : Nat := 8

/- HOL4: dest_Raise_num p = pmatch p of Raise n => n | _ => 0 -/
def dest_Raise_num : prog → Nat | .Raise n => n | _ => 0

/- HOL4: is_simple p = pmatch p of Tick|Skip|Move _ _|Assign _ _ => T | _ => F -/
def is_simple : prog → Prop | .Tick | .Skip | .Move _ _ | .Assign _ _ => True | _ => False

/- HOL4: try_if_hoist2 and try_if_hoist1 -/
def try_if_hoist2 (bits N : Nat) (p1 interm dummy p2 : prog) : Option prog :=
  if N = 0 then none else match p1 with
  | .If c lhs rhs br1 br2 =>
      let r1 := dest_Raise_num (const_fp bits (dest_Seq (const_fp bits (.Seq (.Seq br1 interm) dummy))).2)
      if r1 = 0 then none else let r2 := dest_Raise_num (const_fp bits (dest_Seq (const_fp bits (.Seq (.Seq br2 interm) dummy))).2)
        if r1+r2 ≠ 3 then none else some (const_fp bits (.If c lhs rhs (.Seq (.Seq br1 interm) p2) (.Seq (.Seq br2 interm) p2)))
  | .Seq p3 p4 => match dest_If p4 with
      | some (c,lhs,rhs,br1,br2) => let r1 := dest_Raise_num (const_fp bits (dest_Seq (const_fp bits (.Seq (.Seq br1 interm) dummy))).2); if r1=0 then none else let r2 := dest_Raise_num (const_fp bits (dest_Seq (const_fp bits (.Seq (.Seq br2 interm) dummy))).2); if r1+r2≠3 then none else some (.Seq p3 (const_fp bits (.If c lhs rhs (.Seq (.Seq br1 interm) p2) (.Seq (.Seq br2 interm) p2))))
      | none => if is_simple p4 then try_if_hoist2 bits (N-1) p3 (.Seq p4 interm) dummy p2 else none
  | _ => none

def try_if_hoist1 (bits : Nat) (p1 p2 : prog) : Option prog :=
  match dest_If p2 with | none => none | some (c,lhs,rhs,_,_) => try_if_hoist2 bits rewrite_duplicate_if_max_reassoc p1 .Skip (.If c lhs rhs (.Raise 1) (.Raise 2)) p2

/- HOL4: simp_duplicate_if equations -/
def simp_duplicate_if_fuel : Nat → Nat → prog → prog
  | 0, _, p => p
  | fuel+1, bits, p => match p with
    | .MustTerminate q => .MustTerminate (simp_duplicate_if_fuel fuel bits q)
    | .Call ret dest args h => .Call (ret.map (fun z => (z.1,z.2.1,simp_duplicate_if_fuel fuel bits z.2.2.1,z.2.2.2.1,z.2.2.2.2))) dest args (h.map (fun z => (z.1,simp_duplicate_if_fuel fuel bits z.2.1,z.2.2.1,z.2.2.2)))
    | .If c lhs rhs p q => .If c lhs rhs (simp_duplicate_if_fuel fuel bits p) (simp_duplicate_if_fuel fuel bits q)
    | .Seq p q => let p' := simp_duplicate_if_fuel fuel bits p; let q' := simp_duplicate_if_fuel fuel bits q; match try_if_hoist1 bits p' q' with | none => .Seq p' q' | some r => Seq_assoc .Skip r
    | .Loop names body exits => .Loop names (simp_duplicate_if_fuel fuel bits body) exits
    | p => p

def simp_duplicate_if (bits : Nat) (p : prog) : prog := simp_duplicate_if_fuel (prog_size p + 1) bits p

/- HOL4: push_out_if_aux equations -/
def push_out_if_aux : prog → prog × Prop
  | .MustTerminate q => let (c,b) := push_out_if_aux q; (.MustTerminate c,b)
  | p@(.Return _ _) => (p,True) | p@(.Raise _) => (p,True) | p@(.Call none _ _ _) => (p,True)
  | .If c r ri p q => let (p',b1) := push_out_if_aux p; let (q',b2) := push_out_if_aux q; if b1 ∧ b2 then (.If c r ri p' q',True) else if ¬b1 ∧ b2 then (.Seq (.If c r ri .Skip q') p',False) else if b1 ∧ ¬b2 then (.Seq (.If c r ri p' .Skip) q',False) else (.If c r ri p' q',False)
  | .Seq p q => let (p',b) := push_out_if_aux p; if b then (.Seq p' q,True) else let (q',b') := push_out_if_aux q; (.Seq p' q',b')
  | .Loop names body exits => (.Loop names (push_out_if_aux body).1 exits,False)
  | p => (p,False)

/- HOL4: push_out_if p = FST (push_out_if_aux p) -/
def push_out_if (p : prog) := (push_out_if_aux p).1

/- HOL4: compile_exp bits e = push_out_if (simp_duplicate_if bits (const_fp bits (Seq_assoc Skip e))) -/
def compile_exp (bits : Nat) (e : prog) := push_out_if (simp_duplicate_if bits (const_fp bits (Seq_assoc .Skip e)))

/- HOL4: ∀p. dest_Seq p = PMATCH p [PMATCH_ROW (λ(p1,p2). Seq p1 p2) (λ(p1,p2). T) (λ(p1,p2). (p1,p2)); PMATCH_ROW (λp. p) (λp. T) (λp. (Skip,p))] -/
theorem dest_Seq_pmatch : ∀ p, dest_Seq p = match p with | .Seq p1 p2 => (p1,p2) | p => (.Skip,p) := by intro p; rfl
/- HOL4: ∀p. dest_If p = PMATCH p [PMATCH_ROW (λ(x1,x2,x3,p1,p2). If x1 x2 x3 p1 p2) (λ(x1,x2,x3,p1,p2). T) (λ(x1,x2,x3,p1,p2). SOME (x1,x2,x3,p1,p2)); PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. NONE)] -/
theorem dest_If_pmatch : ∀ p, dest_If p = match p with | .If c n r p1 p2 => some (c,n,r,p1,p2) | _ => none := by intro p; rfl
/- HOL4: ∀p. dest_If_Eq_Imm p = PMATCH (dest_If p) [PMATCH_ROW (λ(n,w,p1,p2). SOME (Equal,n,Imm w,p1,p2)) (λ(n,w,p1,p2). T) (λ(n,w,p1,p2). SOME (n,w,p1,p2)); PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. NONE)] -/
theorem dest_If_Eq_Imm_pmatch : ∀ p, dest_If_Eq_Imm p = match dest_If p with | some (.Equal,n,.Imm w,p1,p2) => some (n,w,p1,p2) | _ => none := by intro p; rfl
/- HOL4: ∀n p. dest_Seq_Assign_Const n p = (let (p1,p2) = dest_Seq p in PMATCH p2 [PMATCH_ROW (λ(m,w). Assign m (Const w)) (λ(m,w). T) (λ(m,w). if m = n then SOME (p1,w) else NONE); PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. NONE)]) -/
theorem dest_Seq_Assign_Const_pmatch : ∀ n p, dest_Seq_Assign_Const n p = let (p1,p2) := dest_Seq p; match p2 with | .Assign m (.Const w) => if m = n then some (p1,w) else none | _ => none := by intro n p; rfl
/- HOL4: ∀p. dest_Raise_num p = case p of Raise n => n | _ => 0 -/
theorem dest_Raise_num_def : ∀ p, dest_Raise_num p = match p with | .Raise n => n | _ => 0 := by intro p; rfl
/- HOL4: ∀p. is_simple p ⇔ case p of Skip => T | Move _ _ => T | Assign _ _ => T | Tick => T | _ => F -/
theorem is_simple_def : ∀ p, is_simple p ↔ match p with | .Tick | .Skip | .Move _ _ | .Assign _ _ => True | _ => False := by intro p; rfl
end word_simp

namespace Aux.M12PartH
open wordLang word_simp HOL

theorem seq_assoc_fuel_eq (f g : Nat) (p q : prog)
    (hf : prog_size q < f) (hg : prog_size q < g) :
    Seq_assoc_fuel f p q = Seq_assoc_fuel g p q := by
  induction f generalizing g p q with
  | zero => omega
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      cases q <;> simp_all [Seq_assoc_fuel, prog_size]
      case Call ret dest args handler =>
        rcases ret with _ | ⟨v, cuts, p', l1, l2⟩ <;>
          rcases handler with _ | ⟨v', q', l1', l2'⟩ <;>
          simp_all [prog_size]
        all_goals try rw [ih g .Skip p' (by omega) (by omega)]
        all_goals try rw [ih g .Skip q' (by omega) (by omega)]
      all_goals first
        | (apply ih <;> omega)
        | (congr 2 <;> apply ih <;> omega)
        | (rw [ih g p _ (by omega) (by omega)]; apply ih <;> omega)

theorem seq_assoc_fuel (f : Nat) (p q : prog) (h : prog_size q < f) :
    Seq_assoc_fuel f p q = Seq_assoc p q :=
  seq_assoc_fuel_eq f (prog_size q + 1) p q h (by omega)

end Aux.M12PartH

namespace word_simp
open HOL wordLang misc int_bitwise
open asm (inst arith fp reg_imm binop cmp memop addr)
open stackLang (store_name)

/- HOL4: ∀p1 prog.
    Seq_assoc p1 prog =
    PMATCH prog
      [PMATCH_ROW (λ_. Skip) (λ_. T) (λ_. p1);
       PMATCH_ROW (λ(q1,q2). Seq q1 q2) (λ(q1,q2). T) (λ(q1,q2). Seq_assoc (Seq_assoc p1 q1) q2);
       PMATCH_ROW (λ(v,n,r,q1,q2). If v n r q1 q2) (λ(v,n,r,q1,q2). T)
         (λ(v,n,r,q1,q2). SmartSeq p1 (If v n r (Seq_assoc Skip q1) (Seq_assoc Skip q2)));
       PMATCH_ROW (λq. MustTerminate q) (λq. T) (λq. SmartSeq p1 (MustTerminate (Seq_assoc Skip q)));
       PMATCH_ROW (λ(ret_prog,dest,args,handler). Call ret_prog dest args handler) (λ(ret_prog,dest,args,handler). T)
         (λ(ret_prog,dest,args,handler).
            SmartSeq p1
              (Call (case ret_prog of NONE => NONE | SOME (x1,x2,q1,x3,x4) => SOME (x1,x2,Seq_assoc Skip q1,x3,x4)) dest
                 args (case handler of NONE => NONE | SOME (y1,q2,y2,y3) => SOME (y1,Seq_assoc Skip q2,y2,y3))));
       PMATCH_ROW (λ(names,body,exit_names). Loop names body exit_names) (λ(names,body,exit_names). T)
         (λ(names,body,exit_names). SmartSeq p1 (Loop names (Seq_assoc Skip body) exit_names));
       PMATCH_ROW (λother. other) (λother. T) (λother. SmartSeq p1 other)] -/
theorem Seq_assoc_pmatch : ∀ p1 prog,
    Seq_assoc p1 prog =
      match prog with
      | .Skip => p1
      | .Seq q1 q2 => Seq_assoc (Seq_assoc p1 q1) q2
      | .If v n r q1 q2 => SmartSeq p1 (.If v n r (Seq_assoc .Skip q1) (Seq_assoc .Skip q2))
      | .MustTerminate q => SmartSeq p1 (.MustTerminate (Seq_assoc .Skip q))
      | .Call ret_prog dest args handler =>
          SmartSeq p1 (.Call (ret_prog.map (fun z => (z.1,z.2.1,Seq_assoc .Skip z.2.2.1,z.2.2.2.1,z.2.2.2.2))) dest args
            (handler.map (fun z => (z.1,Seq_assoc .Skip z.2.1,z.2.2.1,z.2.2.2))))
      | .Loop names body exit_names => SmartSeq p1 (.Loop names (Seq_assoc .Skip body) exit_names)
      | other => SmartSeq p1 other := by
  intro p q
  change Seq_assoc_fuel (prog_size q + 1) p q = _
  generalize hf : prog_size q + 1 = f
  cases f with
  | zero => omega
  | succ f =>
    cases q <;> simp_all [Seq_assoc_fuel, prog_size]
    case Call ret dest args handler =>
      rcases ret with _ | ⟨v, cuts, p', l1, l2⟩ <;>
        rcases handler with _ | ⟨v', q', l1', l2'⟩ <;>
        simp_all [prog_size]
      all_goals try rw [Aux.M12PartH.seq_assoc_fuel f .Skip p' (by omega)]
      all_goals try rw [Aux.M12PartH.seq_assoc_fuel f .Skip q' (by omega)]
    case Seq q1 q2 =>
      rw [Aux.M12PartH.seq_assoc_fuel f p q1 (by omega),
        Aux.M12PartH.seq_assoc_fuel f (Seq_assoc p q1) q2 (by omega)]
    all_goals first
      | rfl
      | (congr 2 <;> apply Aux.M12PartH.seq_assoc_fuel <;> omega)

end word_simp
