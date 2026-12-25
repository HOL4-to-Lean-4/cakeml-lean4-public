import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.RegAlloc.RegAlloc
import CakeML.Compiler.Backend.RegAlloc.LinearScan

open Classical
noncomputable section
namespace word_alloc
open HOL wordLang reg_alloc linear_scan ml_monadBase
open asm (inst reg_imm binop cmp memop addr)
open asm

/- HOL4: Overload Move0[inferior] = ``Move 0n`` -/
abbrev Move0 := wordLang.Move 0

/- HOL4: Overload Move1[inferior] = ``Move 1n`` -/
abbrev Move1 := wordLang.Move 1

/- HOL4:
  apply_nummap_key f names =
  fromAList (MAP (λx,y.f x,y) (toAList names))
-/
def apply_nummap_key {α : Type} (f : Nat → Nat) (names : HOL.num_map α) : HOL.num_map α :=
  sptree.fromAList ((sptree.toAList names).map fun (x, y) => (f x, y))

/- HOL4:
  apply_nummaps_key f names =
  (fromAList (MAP (λx,y.f x,y) (toAList (FST names))),
   fromAList (MAP (λx,y.f x,y) (toAList (SND names))))
-/
def apply_nummaps_key {α β : Type} (f : Nat → Nat)
    (names : HOL.num_map α × HOL.num_map β) : HOL.num_map α × HOL.num_map β :=
  (apply_nummap_key f names.1, apply_nummap_key f names.2)

/- HOL4: option_lookup t v = case lookup v t of NONE => 0n | SOME x => x -/
def option_lookup (t : HOL.num_map Nat) (v : Nat) : Nat :=
  (sptree.lookup v t).getD 0

/- HOL4: even_list = GENLIST (λx.2*x) -/
def even_list (n : Nat) : List Nat := GENLIST (fun x => 2 * x) n

/- HOL4: next_var_rename v ssa (na:num) = (na,insert v na ssa,na+4) -/
def next_var_rename (v : Nat) (ssa : HOL.num_map Nat) (na : Nat) : Nat × HOL.num_map Nat × Nat :=
  (na, sptree.insert v na ssa, na + 4)

/- HOL4:
  (list_next_var_rename [] ssa (na:num) = ([],ssa,na)) /\
  (list_next_var_rename (x::xs) ssa na =
    let (y,ssa',na') = next_var_rename x ssa na in
    let (ys,ssa'',na'') = list_next_var_rename xs ssa' na' in
      (y::ys,ssa'',na''))
-/
def list_next_var_rename : List Nat → HOL.num_map Nat → Nat → List Nat × HOL.num_map Nat × Nat
  | [], ssa, na => ([], ssa, na)
  | x :: xs, ssa, na =>
      let (y, ssa', na') := next_var_rename x ssa na
      let (ys, ssa'', na'') := list_next_var_rename xs ssa' na'
      (y :: ys, ssa'', na'')

/- HOL4: fake_move v : wordLang$prog = Inst (Const v 0) -/
def fake_move (v : Nat) : wordLang.prog := Inst (.Const v 0)

/- HOL4:
  (merge_moves [] ssa_L ssa_R (na:num) = ([],[],na,ssa_L,ssa_R)) /\
  (merge_moves (x::xs) ssa_L ssa_R na =
    let (seqL,seqR,na',ssa_L',ssa_R') = merge_moves xs ssa_L ssa_R na in
    let optLx = lookup x ssa_L' in
    let optLy = lookup x ssa_R' in
    case (optLx,optLy) of
      (SOME Lx,SOME Ly) =>
      if Lx = Ly then (seqL,seqR,na',ssa_L',ssa_R')
      else
        let Lmove = (na',Lx) in
        let Rmove = (na',Ly) in
        (Lmove::seqL, Rmove::seqR,na'+4, insert x na' ssa_L', insert x na' ssa_R')
    | _ => (seqL,seqR,na',ssa_L',ssa_R'))
-/
def merge_moves : List Nat → HOL.num_map Nat → HOL.num_map Nat → Nat →
    List (Nat × Nat) × List (Nat × Nat) × Nat × HOL.num_map Nat × HOL.num_map Nat
  | [], ssaL, ssaR, na => ([], [], na, ssaL, ssaR)
  | x :: xs, ssaL, ssaR, na =>
      let (seqL, seqR, na', ssaL', ssaR') := merge_moves xs ssaL ssaR na
      match sptree.lookup x ssaL', sptree.lookup x ssaR' with
      | some l, some r =>
          if l = r then (seqL, seqR, na', ssaL', ssaR')
          else ((na', l) :: seqL, (na', r) :: seqR, na' + 4,
            sptree.insert x na' ssaL', sptree.insert x na' ssaR')
      | _, _ => (seqL, seqR, na', ssaL', ssaR')

/- HOL4:
  (priority NONE b = 1n) /\
  (priority (SOME (INL())) b = if b then 2 else 1) /\
  (priority (SOME (INR())) b = if b then 1 else 2)
-/
def priority : Option (Sum Unit Unit) → Bool → Nat
  | none, _ => 1
  | some (.inl _), true => 2
  | some (.inl _), false => 1
  | some (.inr _), true => 1
  | some (.inr _), false => 2

/- HOL4:
  (fake_moves prio [] ssa_L ssa_R (na:num) = (Skip:wordLang$prog,Skip:wordLang$prog,na,ssa_L,ssa_R)) /\
  (fake_moves prio (x::xs) ssa_L ssa_R na =
    let (seqL,seqR,na',ssa_L',ssa_R') = fake_moves prio xs ssa_L ssa_R na in
    let optLx = lookup x ssa_L' in
    let optLy = lookup x ssa_R' in
    case (optLx,optLy) of
      (NONE,SOME Ly) =>
        let Lmove = Seq seqL (fake_move na') in
        let Rmove = Seq seqR (Move (priority prio F) [(na',Ly)]) in
        (Lmove, Rmove,na'+4, insert x na' ssa_L', insert x na' ssa_R')
    | (SOME Lx,NONE) =>
        let Lmove = Seq seqL (Move (priority prio T) [(na',Lx)]) in
        let Rmove = Seq seqR (fake_move na') in
        (Lmove, Rmove,na'+4, insert x na' ssa_L', insert x na' ssa_R')
    | _ => (seqL,seqR,na',ssa_L',ssa_R'))
-/
def fake_moves : Option (Sum Unit Unit) → List Nat → HOL.num_map Nat → HOL.num_map Nat → Nat →
    wordLang.prog × wordLang.prog × Nat × HOL.num_map Nat × HOL.num_map Nat
  | prio, [], ssaL, ssaR, na => (Skip, Skip, na, ssaL, ssaR)
  | prio, x :: xs, ssaL, ssaR, na =>
      let (seqL, seqR, na', ssaL', ssaR') := fake_moves prio xs ssaL ssaR na
      match sptree.lookup x ssaL', sptree.lookup x ssaR' with
      | none, some ry =>
          (Seq seqL (fake_move na'), Seq seqR (Move (priority prio false) [(na', ry)]),
            na' + 4, sptree.insert x na' ssaL', sptree.insert x na' ssaR')
      | some lx, none =>
          (Seq seqL (Move (priority prio true) [(na', lx)]), Seq seqR (fake_move na'),
            na' + 4, sptree.insert x na' ssaL', sptree.insert x na' ssaR')
      | _, _ => (seqL, seqR, na', ssaL', ssaR')

/- HOL4:
  fix_inconsistencies prio ssa_L ssa_R na =
  let var_union = MAP FST (toAList (union ssa_L ssa_R)) in
  let (Lmov,Rmov,na',ssa_L',ssa_R') = merge_moves var_union ssa_L ssa_R na in
  let (Lseq,Rseq,na'',ssa_L'',ssa_R'') = fake_moves prio var_union ssa_L' ssa_R' na' in
    (Seq (Move (priority prio T) Lmov) Lseq,Seq (Move (priority prio F) Rmov) Rseq,na'',ssa_L'')
-/
def fix_inconsistencies (prio : Option (Sum Unit Unit)) (ssaL ssaR : HOL.num_map Nat) (na : Nat) :
    wordLang.prog × wordLang.prog × Nat × HOL.num_map Nat :=
  let vars := (sptree.toAList (sptree.union ssaL ssaR)).map Prod.fst
  let (lmov, rmov, na', ssaL', ssaR') := merge_moves vars ssaL ssaR na
  let (lseq, rseq, na'', ssaL'', _) := fake_moves prio vars ssaL' ssaR' na'
  (Seq (Move (priority prio true) lmov) lseq, Seq (Move (priority prio false) rmov) rseq, na'', ssaL'')

/- HOL4:
  (ssa_cc_trans_inst (bits:num) Skip ssa na = (Skip:prog,ssa,na)) /\
  (ssa_cc_trans_inst bits (Const reg w) ssa na =
    let (reg',ssa',na') = next_var_rename reg ssa na in
      (Inst (Const reg' w),ssa',na')) /\
  (ssa_cc_trans_inst bits (Arith (Binop bop r1 r2 ri)) ssa na =
    case ri of
      Reg r3 =>
      let r3' = option_lookup ssa r3 in
      let r2' = option_lookup ssa r2 in
      let (r1',ssa',na') = next_var_rename r1 ssa na in
        (Inst (Arith (Binop bop r1' r2' (Reg r3'))),ssa',na')
    | _ =>
      let r2' = option_lookup ssa r2 in
      let (r1',ssa',na') = next_var_rename r1 ssa na in
        (Inst (Arith (Binop bop r1' r2' ri)),ssa',na')) /\
  (ssa_cc_trans_inst bits (Arith (Shift shift r1 r2 ri)) ssa na =
    case ri of
    | Reg r3 =>
      let r3' = option_lookup ssa r3 in
      let r2' = option_lookup ssa r2 in
      let mov_in = Move1 [(8,r3')] in
      let (r1',ssa',na') = next_var_rename r1 ssa na in
        (Seq mov_in (Inst (Arith (Shift shift r1' r2' (Reg 8)))),ssa',na')
    | _ =>
      let r2' = option_lookup ssa r2 in
      let (r1',ssa',na') = next_var_rename r1 ssa na in
        (Inst (Arith (Shift shift r1' r2' ri)),ssa',na')) /\
  (ssa_cc_trans_inst bits (Arith (Div r1 r2 r3)) ssa na =
    let r2' = option_lookup ssa r2 in
    let r3' = option_lookup ssa r3 in
    let (r1',ssa',na') = next_var_rename r1 ssa na in
    (Inst (Arith (Div r1' r2' r3')),ssa',na')) /\
  (ssa_cc_trans_inst bits (Arith (AddCarry r1 r2 r3 r4)) ssa na =
    let r2' = option_lookup ssa r2 in
    let r3' = option_lookup ssa r3 in
    let r4' = option_lookup ssa r4 in
    let (r1',ssa',na') = next_var_rename r1 ssa na in
    let mov_in = Move1 [(0,r4')] in
    let (r4'',ssa'',na'') = next_var_rename r4 ssa' na' in
    let mov_out = Move1 [(r4'',0)] in
      (Seq mov_in (Seq (Inst (Arith (AddCarry r1' r2' r3' 0))) mov_out), ssa'',na'')) /\
  (ssa_cc_trans_inst bits (Arith (AddOverflow r1 r2 r3 r4)) ssa na =
    let r2' = option_lookup ssa r2 in
    let r3' = option_lookup ssa r3 in
    let (r1',ssa',na') = next_var_rename r1 ssa na in
    let (r4'',ssa'',na'') = next_var_rename r4 ssa' na' in
    let mov_out = Move1 [(r4'',0)] in
      (Seq (Inst (Arith (AddOverflow r1' r2' r3' 0))) mov_out, ssa'',na'')) /\
  (ssa_cc_trans_inst bits (Arith (SubOverflow r1 r2 r3 r4)) ssa na =
    let r2' = option_lookup ssa r2 in
    let r3' = option_lookup ssa r3 in
    let (r1',ssa',na') = next_var_rename r1 ssa na in
    let (r4'',ssa'',na'') = next_var_rename r4 ssa' na' in
    let mov_out = Move1 [(r4'',0)] in
      (Seq (Inst (Arith (SubOverflow r1' r2' r3' 0))) mov_out, ssa'',na'')) /\
  (ssa_cc_trans_inst bits (Arith (IMul rd ra rb ro)) ssa na =
    let ra' = option_lookup ssa ra in
    let rb' = option_lookup ssa rb in
    let (rd',ssa',na') = next_var_rename rd ssa na in
    let (ro',ssa'',na'') = next_var_rename ro ssa' na' in
    let mov_out = Move1 [(ro',0)] in
      (Seq (Inst (Arith (IMul rd' ra' rb' 0))) mov_out, ssa'',na'')) /\
  (ssa_cc_trans_inst bits (Arith (IDiv rq rr ra rb)) ssa na =
    let ra' = option_lookup ssa ra in
    let rb' = option_lookup ssa rb in
    let mov_in = Move1 [(0,ra')] in
    let (rr',ssa',na') = next_var_rename rr ssa na in
    let (rq',ssa'',na'') = next_var_rename rq ssa' na' in
    let mov_out = Move1 [(rr',6);(rq',0)] in
      (Seq mov_in (Seq (Inst (Arith (IDiv 0 6 0 rb'))) mov_out),ssa'',na'')) /\
  (ssa_cc_trans_inst bits (Arith (LongMul r1 r2 r3 r4)) ssa na =
    let r3' = option_lookup ssa r3 in
    let r4' = option_lookup ssa r4 in
    let mov_in = Move1 [(0,r3');(4,r4')] in
    let (r1',ssa',na') = next_var_rename r1 ssa na in
    let (r2',ssa'',na'') = next_var_rename r2 ssa' na' in
    let mov_out = Move1 [(r2',0);(r1',6)] in
      (Seq mov_in (Seq (Inst (Arith (LongMul 6 0 0 4))) mov_out),ssa'',na'')) /\
  (ssa_cc_trans_inst bits (Arith (LongDiv r1 r2 r3 r4 r5)) ssa na =
    let r3' = option_lookup ssa r3 in
    let r4' = option_lookup ssa r4 in
    let r5' = option_lookup ssa r5 in
    let mov_in = Move1 [(6,r3');(0,r4')] in
    let (r2',ssa',na') = next_var_rename r2 ssa na in
    let (r1',ssa'',na'') = next_var_rename r1 ssa' na' in
    let mov_out = Move1 [(r2',6);(r1',0)] in
      (Seq mov_in (Seq (Inst (Arith (LongDiv 0 6 6 0 r5'))) mov_out),ssa'',na'')) /\
  (ssa_cc_trans_inst bits (Mem Load r (Addr a w)) ssa na =
    let a' = option_lookup ssa a in
    let (r',ssa',na') = next_var_rename r ssa na in
      (Inst (Mem Load r' (Addr a' w)),ssa',na')) /\
  (ssa_cc_trans_inst bits (Mem Store r (Addr a w)) ssa na =
    let a' = option_lookup ssa a in
    let r' = option_lookup ssa r in
      (Inst (Mem Store r' (Addr a' w)),ssa,na)) /\
  (ssa_cc_trans_inst bits (Mem Load32 r (Addr a w)) ssa na =
    let a' = option_lookup ssa a in
    let (r',ssa',na') = next_var_rename r ssa na in
      (Inst (Mem Load32 r' (Addr a' w)),ssa',na')) /\
  (ssa_cc_trans_inst bits (Mem Store32 r (Addr a w)) ssa na =
    let a' = option_lookup ssa a in
    let r' = option_lookup ssa r in
      (Inst (Mem Store32 r' (Addr a' w)),ssa,na)) /\
  (ssa_cc_trans_inst bits (Mem Load8 r (Addr a w)) ssa na =
    let a' = option_lookup ssa a in
    let (r',ssa',na') = next_var_rename r ssa na in
      (Inst (Mem Load8 r' (Addr a' w)),ssa',na')) /\
  (ssa_cc_trans_inst bits (Mem Store8 r (Addr a w)) ssa na =
    let a' = option_lookup ssa a in
    let r' = option_lookup ssa r in
      (Inst (Mem Store8 r' (Addr a' w)),ssa,na)) /\
  (ssa_cc_trans_inst bits (FP (FPLess r f1 f2)) ssa na =
    let (r',ssa',na') = next_var_rename r ssa na in (Inst (FP (FPLess r' f1 f2)),ssa',na')) /\
  (ssa_cc_trans_inst bits (FP (FPLessEqual r f1 f2)) ssa na =
    let (r',ssa',na') = next_var_rename r ssa na in (Inst (FP (FPLessEqual r' f1 f2)),ssa',na')) /\
  (ssa_cc_trans_inst bits (FP (FPEqual r f1 f2)) ssa na =
    let (r',ssa',na') = next_var_rename r ssa na in (Inst (FP (FPEqual r' f1 f2)),ssa',na')) /\
  (ssa_cc_trans_inst bits (FP (FPMovToReg r1 r2 d):inst) ssa na =
    if bits = 64 then
      let (r1',ssa',na') = next_var_rename r1 ssa na in (Inst (FP (FPMovToReg r1' r2 d)),ssa',na')
    else
      let (r1',ssa',na') = next_var_rename r1 ssa na in
      let (r2',ssa'',na'') = next_var_rename r2 ssa' na' in
        (Inst (FP (FPMovToReg r1' r2' d)),ssa'',na'')) /\
  (ssa_cc_trans_inst bits (FP (FPMovFromReg d r1 r2)) ssa na =
    if bits = 64 then
      let r1' = option_lookup ssa r1 in (Inst (FP (FPMovFromReg d r1' 0)),ssa,na)
    else
      let r1' = option_lookup ssa r1 in
      let r2' = option_lookup ssa r2 in
      if r1' = r2' then
        let (r2'',ssa',na') = next_var_rename r2 ssa na in
        let mov_in = Move0 [(r2'',r2')] in
        (Seq mov_in (Inst (FP (FPMovFromReg d r1' r2''))),ssa',na')
      else (Inst (FP (FPMovFromReg d r1' r2')),ssa,na)) /\
  (ssa_cc_trans_inst bits x ssa na = (Inst x,ssa,na))
-/
def ssa_cc_trans_inst (bits : Nat) (x : asm.inst) (ssa : HOL.num_map Nat) (na : Nat) :
    wordLang.prog × HOL.num_map Nat × Nat :=
  match x with
  | .Skip => (wordLang.Skip, ssa, na)
  | .Const reg w =>
      let (reg', ssa', na') := next_var_rename reg ssa na
      (wordLang.Inst (.Const reg' w), ssa', na')
  | .Arith ar =>
      match ar with
      | .Binop bop r1 r2 ri =>
          let r2' := option_lookup ssa r2
          let (r1', ssa', na') := next_var_rename r1 ssa na
          match ri with
            | .Reg r3 =>
                (wordLang.Inst (.Arith (.Binop bop r1' r2' (.Reg (option_lookup ssa r3)))), ssa', na')
            | .Imm _ => (wordLang.Inst (.Arith (.Binop bop r1' r2' ri)), ssa', na')
      | .Shift sh r1 r2 ri =>
          let r2' := option_lookup ssa r2
          let (r1', ssa', na') := next_var_rename r1 ssa na
          match ri with
            | .Reg r3 =>
                let movIn := wordLang.Move 1 [(8, option_lookup ssa r3)]
                (wordLang.Seq movIn (wordLang.Inst (.Arith (.Shift sh r1' r2' (.Reg 8)))), ssa', na')
            | .Imm _ => (wordLang.Inst (.Arith (.Shift sh r1' r2' ri)), ssa', na')
      | .Div r1 r2 r3 =>
          let r2' := option_lookup ssa r2
          let r3' := option_lookup ssa r3
          let (r1', ssa', na') := next_var_rename r1 ssa na
          (wordLang.Inst (.Arith (.Div r1' r2' r3')), ssa', na')
      | .AddCarry r1 r2 r3 r4 =>
          let r2' := option_lookup ssa r2
          let r3' := option_lookup ssa r3
          let r4' := option_lookup ssa r4
          let (r1', ssa', na') := next_var_rename r1 ssa na
          let (r4'', ssa'', na'') := next_var_rename r4 ssa' na'
          (wordLang.Seq (wordLang.Move 1 [(0, r4')])
            (wordLang.Seq (wordLang.Inst (.Arith (.AddCarry r1' r2' r3' 0)))
              (wordLang.Move 1 [(r4'', 0)])), ssa'', na'')
      | .AddOverflow r1 r2 r3 r4 =>
          let r2' := option_lookup ssa r2
          let r3' := option_lookup ssa r3
          let (r1', ssa', na') := next_var_rename r1 ssa na
          let (r4'', ssa'', na'') := next_var_rename r4 ssa' na'
          (wordLang.Seq (wordLang.Inst (.Arith (.AddOverflow r1' r2' r3' 0)))
            (wordLang.Move 1 [(r4'', 0)]), ssa'', na'')
      | .SubOverflow r1 r2 r3 r4 =>
          let r2' := option_lookup ssa r2
          let r3' := option_lookup ssa r3
          let (r1', ssa', na') := next_var_rename r1 ssa na
          let (r4'', ssa'', na'') := next_var_rename r4 ssa' na'
          (wordLang.Seq (wordLang.Inst (.Arith (.SubOverflow r1' r2' r3' 0)))
            (wordLang.Move 1 [(r4'', 0)]), ssa'', na'')
      | .IMul rd ra rb ro =>
          let ra' := option_lookup ssa ra
          let rb' := option_lookup ssa rb
          let (rd', ssa', na') := next_var_rename rd ssa na
          let (ro', ssa'', na'') := next_var_rename ro ssa' na'
          (wordLang.Seq (wordLang.Inst (.Arith (.IMul rd' ra' rb' 0)))
            (wordLang.Move 1 [(ro', 0)]), ssa'', na'')
      | .IDiv rq rr ra rb =>
          let ra' := option_lookup ssa ra
          let rb' := option_lookup ssa rb
          let (rr', ssa', na') := next_var_rename rr ssa na
          let (rq', ssa'', na'') := next_var_rename rq ssa' na'
          (wordLang.Seq (wordLang.Move 1 [(0, ra')])
            (wordLang.Seq (wordLang.Inst (.Arith (.IDiv 0 6 0 rb')))
              (wordLang.Move 1 [(rr', 6), (rq', 0)])), ssa'', na'')
      | .LongMul r1 r2 r3 r4 =>
          let r3' := option_lookup ssa r3
          let r4' := option_lookup ssa r4
          let (r1', ssa', na') := next_var_rename r1 ssa na
          let (r2', ssa'', na'') := next_var_rename r2 ssa' na'
          (wordLang.Seq (wordLang.Move 1 [(0, r3'), (4, r4')])
            (wordLang.Seq (wordLang.Inst (.Arith (.LongMul 6 0 0 4)))
              (wordLang.Move 1 [(r2', 0), (r1', 6)])), ssa'', na'')
      | .LongDiv r1 r2 r3 r4 r5 =>
          let r3' := option_lookup ssa r3
          let r4' := option_lookup ssa r4
          let r5' := option_lookup ssa r5
          let (r2', ssa', na') := next_var_rename r2 ssa na
          let (r1', ssa'', na'') := next_var_rename r1 ssa' na'
          (wordLang.Seq (wordLang.Move 1 [(6, r3'), (0, r4')])
            (wordLang.Seq (wordLang.Inst (.Arith (.LongDiv 0 6 6 0 r5')))
              (wordLang.Move 1 [(r2', 6), (r1', 0)])), ssa'', na'')
  | .Mem m r a =>
      match m, a with
        | .Load, .Addr addr w =>
            let (r', ssa', na') := next_var_rename r ssa na
            (wordLang.Inst (.Mem .Load r' (.Addr (option_lookup ssa addr) w)), ssa', na')
        | .Store, .Addr addr w =>
            (wordLang.Inst (.Mem .Store (option_lookup ssa r) (.Addr (option_lookup ssa addr) w)), ssa, na)
        | .Load32, .Addr addr w =>
            let (r', ssa', na') := next_var_rename r ssa na
            (wordLang.Inst (.Mem .Load32 r' (.Addr (option_lookup ssa addr) w)), ssa', na')
        | .Store32, .Addr addr w =>
            (wordLang.Inst (.Mem .Store32 (option_lookup ssa r) (.Addr (option_lookup ssa addr) w)), ssa, na)
        | .Load8, .Addr addr w =>
            let (r', ssa', na') := next_var_rename r ssa na
            (wordLang.Inst (.Mem .Load8 r' (.Addr (option_lookup ssa addr) w)), ssa', na')
        | .Store8, .Addr addr w =>
            (wordLang.Inst (.Mem .Store8 (option_lookup ssa r) (.Addr (option_lookup ssa addr) w)), ssa, na)
        | _, _ => (wordLang.Inst x, ssa, na)
  | .FP fp =>
      match fp with
        | .FPLess r f1 f2 =>
            let (r', ssa', na') := next_var_rename r ssa na
            (wordLang.Inst (.FP (.FPLess r' f1 f2)), ssa', na')
        | .FPLessEqual r f1 f2 =>
            let (r', ssa', na') := next_var_rename r ssa na
            (wordLang.Inst (.FP (.FPLessEqual r' f1 f2)), ssa', na')
        | .FPEqual r f1 f2 =>
            let (r', ssa', na') := next_var_rename r ssa na
            (wordLang.Inst (.FP (.FPEqual r' f1 f2)), ssa', na')
        | .FPMovToReg r1 r2 d =>
            if bits = 64 then
              let (r1', ssa', na') := next_var_rename r1 ssa na
              (wordLang.Inst (.FP (.FPMovToReg r1' r2 d)), ssa', na')
            else
              let (r1', ssa', na') := next_var_rename r1 ssa na
              let (r2', ssa'', na'') := next_var_rename r2 ssa' na'
              (wordLang.Inst (.FP (.FPMovToReg r1' r2' d)), ssa'', na'')
        | .FPMovFromReg d r1 r2 =>
            let r1' := option_lookup ssa r1
            let r2' := option_lookup ssa r2
            if bits = 64 then (wordLang.Inst (.FP (.FPMovFromReg d r1' 0)), ssa, na)
            else if r1' = r2' then
              let (r2'', ssa', na') := next_var_rename r2 ssa na
              (wordLang.Seq (wordLang.Move 0 [(r2'', r2')])
                (wordLang.Inst (.FP (.FPMovFromReg d r1' r2''))), ssa', na')
            else (wordLang.Inst (.FP (.FPMovFromReg d r1' r2')), ssa, na)
        | _ => (wordLang.Inst x, ssa, na)

/- HOL4:
  (ssa_cc_trans_exp t (Var num) = Var (option_lookup t num)) /\
  (ssa_cc_trans_exp t (Load exp) = Load (ssa_cc_trans_exp t exp)) /\
  (ssa_cc_trans_exp t (Op wop ls) = Op wop (MAP (ssa_cc_trans_exp t) ls)) /\
  (ssa_cc_trans_exp t (Shift sh exp nexp) =
    Shift sh (ssa_cc_trans_exp t exp) (ssa_cc_trans_exp t nexp)) /\
  (ssa_cc_trans_exp t expr = expr)
-/
def ssa_cc_trans_exp (t : HOL.num_map Nat) : wordLang.exp → wordLang.exp
  | .Var n => .Var (option_lookup t n)
  | .Load e => .Load (ssa_cc_trans_exp t e)
  | .Op op es => .Op op (es.map (ssa_cc_trans_exp t))
  | .Shift sh e1 e2 => .Shift sh (ssa_cc_trans_exp t e1) (ssa_cc_trans_exp t e2)
  | e => e

/- HOL4:
  list_next_var_rename_move ssa n ls =
    let cur_ls = MAP (option_lookup ssa) ls in
    let (new_ls,ssa',n') = list_next_var_rename ls ssa n in
    (Move0 (ZIP(new_ls,cur_ls)),ssa',n')
-/
def list_next_var_rename_move (ssa : HOL.num_map Nat) (n : Nat) (ls : List Nat) :
    wordLang.prog × HOL.num_map Nat × Nat :=
  let curLs := ls.map (option_lookup ssa)
  let (newLs, ssa', n') := list_next_var_rename ls ssa n
  (wordLang.Move 0 (newLs.zip curLs), ssa', n')

/- HOL4:
  (force_rename [] ssa = ssa) /\
  (force_rename ((x,y)::xs) ssa = force_rename xs (insert x y ssa))
-/
def force_rename {α : Type} : List (Nat × α) → HOL.num_map α → HOL.num_map α
  | [], ssa => ssa
  | (x, y) :: xs, ssa => force_rename xs (sptree.insert x y ssa)

/- HOL4: mk_prio el er = if el = Skip then SOME (INL()) else if er = Skip then SOME (INR()) else NONE -/
def mk_prio (el er : wordLang.prog) : Option (Sum Unit Unit) :=
  if el = wordLang.Skip then some (.inl ()) else if er = wordLang.Skip then some (.inr ()) else none

/- HOL4:
  ssa_reconcile cur_ssa tgt_ssa ns =
    let vars = MAP FST (toAList ns) in
    let moves = FILTER (λ(a,b). a ≠ b)
      (FLAT (MAP (λv. case lookup v cur_ssa of
        | NONE => []
        | SOME cur_v => [(option_lookup tgt_ssa v, cur_v)]) vars)) in
    if moves = [] then (Skip:wordLang$prog) else Move 1 moves
-/
def ssa_reconcile {α : Type} (curSsa tgtSsa : HOL.num_map Nat) (ns : HOL.num_map α) : wordLang.prog :=
  let vars := (sptree.toAList ns).map Prod.fst
  let moves := vars.flatMap fun v =>
    match sptree.lookup v curSsa with
    | none => []
    | some curV =>
        let dest := option_lookup tgtSsa v
        if dest = curV then [] else [(dest, curV)]
  if moves = [] then wordLang.Skip else wordLang.Move 1 moves

/- HOL4:
  loop_setup (names:unit num_map) (exit_names:unit num_map) ssa na =
    let all_vars_ls = MAP FST (toAList (union names exit_names)) in
    let extend_ls = FILTER (λv. lookup v ssa = NONE) all_vars_ls in
    let refresh_ls = FILTER (λv. IS_SOME (lookup v ssa)) all_vars_ls in
    let (fresh_pos_ls, ssa_ext, na_ext) = list_next_var_rename extend_ls ssa na in
    let fake_prog = FOLDR Seq (Skip:wordLang$prog) (MAP (λr. fake_move r) fresh_pos_ls) in
    let (refresh_mov, ssa_refreshed, na_refreshed) =
      list_next_var_rename_move ssa_ext na_ext refresh_ls in
    (Seq fake_prog refresh_mov, ssa_refreshed, na_refreshed)
-/
def loop_setup (names exitNames : HOL.num_map Unit) (ssa : HOL.num_map Nat) (na : Nat) :
    wordLang.prog × HOL.num_map Nat × Nat :=
  let allVars := (sptree.toAList (sptree.union names exitNames)).map Prod.fst
  let extend := allVars.filter fun v => sptree.lookup v ssa = none
  let refresh := allVars.filter fun v => (sptree.lookup v ssa).isSome
  let (freshPos, ssaExt, naExt) := list_next_var_rename extend ssa na
  let fakeProg := FOLDR wordLang.Seq wordLang.Skip (freshPos.map fake_move)
  let (refreshMove, ssaRefreshed, naRefreshed) := list_next_var_rename_move ssaExt naExt refresh
  (wordLang.Seq fakeProg refreshMove, ssaRefreshed, naRefreshed)

/- HOL4:
  (ssa_cc_trans bits (Skip:prog) ssa na lt = (Skip,ssa,na)) /\
  (ssa_cc_trans bits (Move pri ls) ssa na lt =
    let ls_1 = MAP FST ls in
    let ls_2 = MAP SND ls in
    let ren_ls2 = MAP (option_lookup ssa) ls_2 in
    let (ren_ls1,ssa',na') = list_next_var_rename ls_1 ssa na in
    let force = FILTER (λ(x,y). ¬ MEM x ls_1) (ZIP(ls_2,ren_ls1)) in
      (Move pri (ZIP(ren_ls1,ren_ls2)),force_rename force ssa',na')) /\
  (ssa_cc_trans bits (StoreConsts a b c d ws) ssa na lt =
    let c1 = option_lookup ssa c in let d1 = option_lookup ssa d in
    let (d2,ssa',na') = next_var_rename d ssa na in
    let (c2,ssa'',na'') = next_var_rename c ssa' na' in
    let prog = Seq (Move1 [(4,c1);(6,d1)])
      (Seq (StoreConsts 0 2 4 6 ws) (Move1 [(c2,4);(d2,6)])) in (prog,ssa'',na'')) /\
  (ssa_cc_trans bits (Inst i) ssa na lt =
    let (i',ssa',na') = ssa_cc_trans_inst bits i ssa na in (i',ssa',na')) /\
  (ssa_cc_trans bits (Assign num exp) ssa na lt =
    let exp' = ssa_cc_trans_exp ssa exp in
    let (num',ssa',na') = next_var_rename num ssa na in (Assign num' exp',ssa',na')) /\
  (ssa_cc_trans bits (Get num store) ssa na lt =
    let (num',ssa',na') = next_var_rename num ssa na in (Get num' store,ssa',na')) /\
  (ssa_cc_trans bits (Store exp num) ssa na lt =
    let exp' = ssa_cc_trans_exp ssa exp in let num' = option_lookup ssa num in
    (Store exp' num',ssa,na)) /\
  (ssa_cc_trans bits (Seq s1 s2) ssa na lt =
    let (s1',ssa',na') = ssa_cc_trans bits s1 ssa na lt in
    let (s2',ssa'',na'') = ssa_cc_trans bits s2 ssa' na' lt in (Seq s1' s2',ssa'',na'')) /\
  (ssa_cc_trans bits (MustTerminate s1) ssa na lt =
    let (s1',ssa',na') = ssa_cc_trans bits s1 ssa na lt in (MustTerminate s1',ssa',na')) /\
  (ssa_cc_trans bits (If cmp r1 ri e2 e3) ssa na lt =
    let r1' = option_lookup ssa r1 in
    let ri' = case ri of Reg r => Reg (option_lookup ssa r) | Imm v => Imm v in
    let (e2',ssa2,na2) = ssa_cc_trans bits e2 ssa na lt in
    let (e3',ssa3,na3) = ssa_cc_trans bits e3 ssa na2 lt in
    let prio = mk_prio e2' e3' in
    let (e2_cons,e3_cons,na_fin,ssa_fin) = fix_inconsistencies prio ssa2 ssa3 na3 in
    (If cmp r1' ri' (Seq e2' e2_cons) (Seq e3' e3_cons),ssa_fin,na_fin)) /\
  (ssa_cc_trans bits (Alloc num numset) ssa na lt =
    let all_names = union (FST numset) (SND numset) in
    let ls = MAP FST (toAList all_names) in
    let (stack_mov,ssa',na') = list_next_var_rename_move ssa (na+2) ls in
    let num' = option_lookup ssa' num in
    let stack_set = apply_nummaps_key (option_lookup ssa') numset in
    let ssa_cut = inter ssa' all_names in
    let (ret_mov,ssa'',na'') = list_next_var_rename_move ssa_cut (na'+2) ls in
    let prog = Seq stack_mov (Seq (Move1 [(2,num')]) (Seq (Alloc 2 stack_set) ret_mov)) in
    (prog,ssa'',na'')) /\
  (ssa_cc_trans bits (Raise num) ssa na lt =
    let num' = option_lookup ssa num in (Seq (Move1 [(2,num')]) (Raise 2),ssa,na)) /\
  (ssa_cc_trans bits (OpCurrHeap b dst src) ssa na lt =
    let src' = option_lookup ssa src in
    let (dst',ssa',na') = next_var_rename dst ssa na in (OpCurrHeap b dst' src',ssa',na')) /\
  (ssa_cc_trans bits (Return num nums) ssa na lt =
    let num' = option_lookup ssa num in let nums' = MAP (option_lookup ssa) nums in
    let rets = GENLIST (λx.2*(x+1)) (LENGTH nums') in
    (Seq (Move 0 (ZIP (rets,nums'))) (Return num' rets),ssa,na)) /\
  (ssa_cc_trans bits Tick ssa na lt = (Tick,ssa,na)) /\
  (ssa_cc_trans bits (Set n exp) ssa na lt =
    let exp' = ssa_cc_trans_exp ssa exp in (Set n exp',ssa,na)) /\
  (ssa_cc_trans bits (LocValue r l1) ssa na lt =
    let (r',ssa',na') = next_var_rename r ssa na in (LocValue r' l1,ssa',na')) /\
  (ssa_cc_trans bits (Install ptr len cptr dptr dptr_end numset) ssa na lt =
    let all_names = union (FST numset) (SND numset) in let ls = MAP FST (toAList all_names) in
    let (stack_mov,ssa',na') = list_next_var_rename_move ssa (na+2) ls in
    let stack_set = apply_nummaps_key (option_lookup ssa') numset in
    let ptr' = option_lookup ssa' ptr in let len' = option_lookup ssa' len in
    let cptr' = option_lookup ssa' cptr in let dptr' = option_lookup ssa' dptr in
    let dptr_end' = option_lookup ssa' dptr_end in let ssa_cut = inter ssa' all_names in
    let (ptr'',ssa'',na'') = next_var_rename ptr ssa_cut (na'+2) in
    let (ret_mov,ssa''',na''') = list_next_var_rename_move ssa'' na'' ls in
    let prog = Seq stack_mov (Seq (Move1 [(2,ptr');(4,len');(6,cptr')])
      (Seq (Install 2 4 6 dptr' dptr_end' stack_set) (Seq (Move1 [(ptr'',2)]) ret_mov))) in
    (prog,ssa''',na''')) /\
  (ssa_cc_trans bits (DataBufferWrite r1 r2) ssa na lt =
    (DataBufferWrite (option_lookup ssa r1) (option_lookup ssa r2),ssa,na)) /\
  (ssa_cc_trans bits (FFI ffi_index ptr1 len1 ptr2 len2 numset) ssa na lt =
    let all_names = union (FST numset) (SND numset) in let ls = MAP FST (toAList all_names) in
    let (stack_mov,ssa',na') = list_next_var_rename_move ssa (na+2) ls in
    let stack_set = apply_nummaps_key (option_lookup ssa') numset in
    let cptr1 = option_lookup ssa' ptr1 in let clen1 = option_lookup ssa' len1 in
    let cptr2 = option_lookup ssa' ptr2 in let clen2 = option_lookup ssa' len2 in
    let ssa_cut = inter ssa' all_names in
    let (ret_mov,ssa'',na'') = list_next_var_rename_move ssa_cut (na'+2) ls in
    let prog = Seq stack_mov (Seq (Move1 [(2,cptr1);(4,clen1);(6,cptr2);(8,clen2)])
      (Seq (FFI ffi_index 2 4 6 8 stack_set) ret_mov)) in (prog,ssa'',na'')) /\
  (ssa_cc_trans bits (Call NONE dest args h) ssa na lt =
    let names = MAP (option_lookup ssa) args in let conv_args = GENLIST (λx.2*x) (LENGTH names) in
    let move_args = Move1 (ZIP (conv_args,names)) in
    (Seq move_args (Call NONE dest conv_args h),ssa,na)) /\
  (ssa_cc_trans bits (Call (SOME(ret,numset,ret_handler,l1,l2)) dest args h) ssa na lt =
    let all_names = union (FST numset) (SND numset) in let ls = MAP FST (toAList all_names) in
    let (stack_mov,ssa',na') = list_next_var_rename_move ssa (na+2) ls in
    let stack_set = apply_nummaps_key (option_lookup ssa') numset in
    let names = MAP (option_lookup ssa) args in let conv_args = GENLIST (λx.2*(x+1)) (LENGTH names) in
    let move_args = Move1 (ZIP (conv_args,names)) in let ssa_cut = inter ssa' all_names in
    let (ret_mov,ssa'',na'') = list_next_var_rename_move ssa_cut (na'+2) ls in
    let (ret',ssa_2_p,na_2_p) = list_next_var_rename ret ssa'' na'' in
    let (ren_ret_handler,ssa_2,na_2) = ssa_cc_trans bits ret_handler ssa_2_p na_2_p lt in
    let regs = GENLIST (λx.2*(x+1)) (LENGTH ret) in
    let mov_ret_handler = Seq ret_mov (Seq (Move1 (ZIP (ret',regs))) ren_ret_handler) in
    case h of
      NONE => (Seq stack_mov (Seq move_args
        (Call (SOME(regs,stack_set,mov_ret_handler,l1,l2)) dest conv_args NONE)),ssa_2,na_2)
    | SOME(n,hp,l1',l2') =>
        let (n',ssa_3_p,na_3_p) = next_var_rename n ssa'' na_2 in
        let (ren_exc_handler,ssa_3,na_3) = ssa_cc_trans bits hp ssa_3_p na_3_p lt in
        let mov_exc_handler = Seq ret_mov (Seq (Move1 [(n',2)]) ren_exc_handler) in
        let prio = mk_prio mov_ret_handler mov_exc_handler in
        let (ret_cons,exc_cons,na_fin,ssa_fin) = fix_inconsistencies prio ssa_2 ssa_3 na_3 in
        let cons_ret_handler = Seq mov_ret_handler ret_cons in
        let cons_exc_handler = Seq mov_exc_handler exc_cons in
        (Seq stack_mov (Seq move_args
          (Call (SOME(regs,stack_set,cons_ret_handler,l1,l2)) dest conv_args
            (SOME(2,cons_exc_handler,l1',l2')))),ssa_fin,na_fin)) /\
  (ssa_cc_trans bits (ShareInst op v exp) ssa na lt =
    let exp' = ssa_cc_trans_exp ssa exp in
    if op = Store ∨ op = Store8 ∨ op = Store16 ∨ op = Store32 then
      (ShareInst op (option_lookup ssa v) exp',ssa,na)
    else let (v',ssa',na') = next_var_rename v ssa na in (ShareInst op v' exp',ssa',na')) /\
  (ssa_cc_trans bits (Loop names body exit_names) ssa na lt =
    let (setup_prog, ssa_refreshed, na_refreshed) = loop_setup names exit_names ssa na in
    let ssa_names = apply_nummap_key (option_lookup ssa_refreshed) names in
    let ssa_exit = apply_nummap_key (option_lookup ssa_refreshed) exit_names in
    let ssa_body = inter ssa_refreshed names in
    let (body', ssa', na') = ssa_cc_trans bits body ssa_body na_refreshed
      ((ssa_refreshed, names, exit_names)::lt) in
    let back_moves = ssa_reconcile ssa' ssa_refreshed names in
    let body_final = if back_moves = Skip then body' else Seq body' back_moves in
    (Seq setup_prog (Loop ssa_names body_final ssa_exit), inter ssa_refreshed exit_names, na')) /\
  (ssa_cc_trans bits (Break n) ssa na lt =
    case oEL n lt of NONE => (Break n,ssa,na) | SOME (tgt_ssa,names,exit_names) =>
      let moves = ssa_reconcile ssa tgt_ssa exit_names in
      (if moves = Skip then Break n else Seq moves (Break n),ssa,na)) /\
  (ssa_cc_trans bits (Continue n) ssa na lt =
    case oEL n lt of NONE => (Continue n,ssa,na) | SOME (tgt_ssa,names,exit_names) =>
      let moves = ssa_reconcile ssa tgt_ssa names in
      (if moves = Skip then Continue n else Seq moves (Continue n),ssa,na)) /\
  (ssa_cc_trans bits (PtrEq dst v1 v2 tw fw) ssa na lt =
    let v1' = option_lookup ssa v1 in let v2' = option_lookup ssa v2 in
    let (dst',ssa',na') = next_var_rename dst ssa na in (PtrEq dst' v1' v2' tw fw,ssa',na'))
-/
def ssa_cc_trans (bits : Nat) : wordLang.prog → HOL.num_map Nat → Nat →
    List (HOL.num_map Nat × HOL.num_map Unit × HOL.num_map Unit) →
    wordLang.prog × HOL.num_map Nat × Nat
  | .Skip, ssa, na, _ => (.Skip, ssa, na)
  | .Move pri ls, ssa, na, _ =>
      let lhs := ls.map Prod.fst
      let rhs := ls.map Prod.snd
      let renRhs := rhs.map (option_lookup ssa)
      let (renLhs, ssa', na') := list_next_var_rename lhs ssa na
      let force := (rhs.zip renLhs).filter fun p => !(lhs.contains p.1)
      (.Move pri (renLhs.zip renRhs), force_rename force ssa', na')
  | .StoreConsts a b c d ws, ssa, na, _ =>
      let c1 := option_lookup ssa c
      let d1 := option_lookup ssa d
      let (d2, ssa', na') := next_var_rename d ssa na
      let (c2, ssa'', na'') := next_var_rename c ssa' na'
      let p := .Seq (.Move 1 [(4, c1), (6, d1)])
        (.Seq (.StoreConsts 0 2 4 6 ws) (.Move 1 [(c2, 4), (d2, 6)]))
      (p, ssa'', na'')
  | .Inst i, ssa, na, _ => ssa_cc_trans_inst bits i ssa na
  | .Assign n e, ssa, na, _ =>
      let e' := ssa_cc_trans_exp ssa e
      let (n', ssa', na') := next_var_rename n ssa na
      (.Assign n' e', ssa', na')
  | .Get n store, ssa, na, _ =>
      let (n', ssa', na') := next_var_rename n ssa na
      (.Get n' store, ssa', na')
  | .Store e n, ssa, na, _ => (.Store (ssa_cc_trans_exp ssa e) (option_lookup ssa n), ssa, na)
  | .Seq s1 s2, ssa, na, lt =>
      let (s1', ssa', na') := ssa_cc_trans bits s1 ssa na lt
      let (s2', ssa'', na'') := ssa_cc_trans bits s2 ssa' na' lt
      (.Seq s1' s2', ssa'', na'')
  | .MustTerminate s1, ssa, na, lt =>
      let (s1', ssa', na') := ssa_cc_trans bits s1 ssa na lt
      (.MustTerminate s1', ssa', na')
  | .If cmp r1 ri e2 e3, ssa, na, lt =>
      let ri' := match ri with | .Reg r => .Reg (option_lookup ssa r) | .Imm v => .Imm v
      let (e2', ssa2, na2) := ssa_cc_trans bits e2 ssa na lt
      let (e3', ssa3, na3) := ssa_cc_trans bits e3 ssa na2 lt
      let prio := mk_prio e2' e3'
      let (e2c, e3c, naFin, ssaFin) := fix_inconsistencies prio ssa2 ssa3 na3
      (.If cmp (option_lookup ssa r1) ri' (.Seq e2' e2c) (.Seq e3' e3c), ssaFin, naFin)
  | .Alloc n cuts, ssa, na, _ =>
      let allNames := sptree.union cuts.1 cuts.2
      let ls := (sptree.toAList allNames).map Prod.fst
      let (stackMov, ssa', na') := list_next_var_rename_move ssa (na + 2) ls
      let n' := option_lookup ssa' n
      let stackSet := apply_nummaps_key (option_lookup ssa') cuts
      let ssaCut := sptree.inter ssa' allNames
      let (retMov, ssa'', na'') := list_next_var_rename_move ssaCut (na' + 2) ls
      (.Seq stackMov (.Seq (.Move 1 [(2, n')]) (.Seq (.Alloc 2 stackSet) retMov)), ssa'', na'')
  | .Raise n, ssa, na, _ => (.Seq (.Move 1 [(2, option_lookup ssa n)]) (.Raise 2), ssa, na)
  | .OpCurrHeap b dst src, ssa, na, _ =>
      let src' := option_lookup ssa src
      let (dst', ssa', na') := next_var_rename dst ssa na
      (.OpCurrHeap b dst' src', ssa', na')
  | .Return n ns, ssa, na, _ =>
      let regs := (ns.map (option_lookup ssa)).mapIdx fun i _ => 2 * (i + 1)
      (.Seq (.Move 0 (regs.zip (ns.map (option_lookup ssa))))
        (.Return (option_lookup ssa n) regs), ssa, na)
  | .Tick, ssa, na, _ => (.Tick, ssa, na)
  | .Set name e, ssa, na, _ => (.Set name (ssa_cc_trans_exp ssa e), ssa, na)
  | .LocValue r loc, ssa, na, _ =>
      let (r', ssa', na') := next_var_rename r ssa na
      (.LocValue r' loc, ssa', na')
  | .Install ptr len cptr dptr dptrEnd cuts, ssa, na, _ =>
      let allNames := sptree.union cuts.1 cuts.2
      let ls := (sptree.toAList allNames).map Prod.fst
      let (stackMov, ssa', na') := list_next_var_rename_move ssa (na + 2) ls
      let stackSet := apply_nummaps_key (option_lookup ssa') cuts
      let ptr' := option_lookup ssa' ptr
      let len' := option_lookup ssa' len
      let cptr' := option_lookup ssa' cptr
      let dptr' := option_lookup ssa' dptr
      let dptrEnd' := option_lookup ssa' dptrEnd
      let ssaCut := sptree.inter ssa' allNames
      let (ptr'', ssa'', na'') := next_var_rename ptr ssaCut (na' + 2)
      let (retMov, ssa''', na''') := list_next_var_rename_move ssa'' na'' ls
      (.Seq stackMov (.Seq (.Move 1 [(2, ptr'), (4, len'), (6, cptr')])
        (.Seq (.Install 2 4 6 dptr' dptrEnd' stackSet) (.Seq (.Move 1 [(ptr'', 2)]) retMov))), ssa''', na''')
  | .DataBufferWrite r1 r2, ssa, na, _ =>
      (.DataBufferWrite (option_lookup ssa r1) (option_lookup ssa r2), ssa, na)
  | .FFI ffiIndex ptr1 len1 ptr2 len2 cuts, ssa, na, _ =>
      let allNames := sptree.union cuts.1 cuts.2
      let ls := (sptree.toAList allNames).map Prod.fst
      let (stackMov, ssa', na') := list_next_var_rename_move ssa (na + 2) ls
      let stackSet := apply_nummaps_key (option_lookup ssa') cuts
      let cptr1 := option_lookup ssa' ptr1
      let clen1 := option_lookup ssa' len1
      let cptr2 := option_lookup ssa' ptr2
      let clen2 := option_lookup ssa' len2
      let ssaCut := sptree.inter ssa' allNames
      let (retMov, ssa'', na'') := list_next_var_rename_move ssaCut (na' + 2) ls
      (.Seq stackMov (.Seq (.Move 1 [(2, cptr1), (4, clen1), (6, cptr2), (8, clen2)])
        (.Seq (.FFI ffiIndex 2 4 6 8 stackSet) retMov)), ssa'', na'')
  | .Call none dest args h, ssa, na, _ =>
      let names := args.map (option_lookup ssa)
      let convArgs := names.mapIdx fun i _ => 2 * i
      (.Seq (.Move 1 (convArgs.zip names)) (.Call none dest convArgs h), ssa, na)
  | .Call (some (rets, cuts, retHandler, l1, l2)) dest args h, ssa, na, lt =>
      let allNames := sptree.union cuts.1 cuts.2
      let ls := (sptree.toAList allNames).map Prod.fst
      let (stackMov, ssa', na') := list_next_var_rename_move ssa (na + 2) ls
      let stackSet := apply_nummaps_key (option_lookup ssa') cuts
      let names := args.map (option_lookup ssa)
      let convArgs := names.mapIdx fun i _ => 2 * (i + 1)
      let moveArgs := .Move 1 (convArgs.zip names)
      let ssaCut := sptree.inter ssa' allNames
      let (retMov, ssa'', na'') := list_next_var_rename_move ssaCut (na' + 2) ls
      let (ret', ssa2p, na2p) := list_next_var_rename rets ssa'' na''
      let (renRetHandler, ssa2, na2) := ssa_cc_trans bits retHandler ssa2p na2p lt
      let regs := rets.mapIdx fun i _ => 2 * (i + 1)
      let movRetHandler := .Seq retMov (.Seq (.Move 1 (ret'.zip regs)) renRetHandler)
      match h with
      | none => (.Seq stackMov (.Seq moveArgs
          (.Call (some (regs, stackSet, movRetHandler, l1, l2)) dest convArgs none)), ssa2, na2)
      | some (n, hp, l1', l2') =>
          let (n', ssa3p, na3p) := next_var_rename n ssa'' na2
          let (renExcHandler, ssa3, na3) := ssa_cc_trans bits hp ssa3p na3p lt
          let movExcHandler := .Seq retMov (.Seq (.Move 1 [(n', 2)]) renExcHandler)
          let prio := mk_prio movRetHandler movExcHandler
          let (retCons, excCons, naFin, ssaFin) := fix_inconsistencies prio ssa2 ssa3 na3
          let consRetHandler := .Seq movRetHandler retCons
          let consExcHandler := .Seq movExcHandler excCons
          (.Seq stackMov (.Seq moveArgs
            (.Call (some (regs, stackSet, consRetHandler, l1, l2)) dest convArgs
              (some (2, consExcHandler, l1', l2')))), ssaFin, naFin)
  | .ShareInst op v e, ssa, na, _ =>
      let e' := ssa_cc_trans_exp ssa e
      if op = asm.Store || op = asm.Store8 || op = asm.Store16 || op = asm.Store32 then
        (.ShareInst op (option_lookup ssa v) e', ssa, na)
      else
        let (v', ssa', na') := next_var_rename v ssa na
        (.ShareInst op v' e', ssa', na')
  | .Loop names body exitNames, ssa, na, lt =>
      let (setupProg, ssaRefreshed, naRefreshed) := loop_setup names exitNames ssa na
      let ssaNames := apply_nummap_key (option_lookup ssaRefreshed) names
      let ssaExit := apply_nummap_key (option_lookup ssaRefreshed) exitNames
      let ssaBody := sptree.inter ssaRefreshed names
      let (body', ssa', na') := ssa_cc_trans bits body ssaBody naRefreshed
        ((ssaRefreshed, names, exitNames) :: lt)
      let backMoves := ssa_reconcile ssa' ssaRefreshed names
      let bodyFinal := if backMoves = .Skip then body' else .Seq body' backMoves
      (.Seq setupProg (.Loop ssaNames bodyFinal ssaExit), sptree.inter ssaRefreshed exitNames, na')
  | .Break n, ssa, na, lt =>
      match oEL n lt with
      | none => (.Break n, ssa, na)
      | some (tgtSsa, _, exitNames) =>
          let moves := ssa_reconcile ssa tgtSsa exitNames
          (if moves = .Skip then .Break n else .Seq moves (.Break n), ssa, na)
  | .Continue n, ssa, na, lt =>
      match oEL n lt with
      | none => (.Continue n, ssa, na)
      | some (tgtSsa, names, _) =>
          let moves := ssa_reconcile ssa tgtSsa names
          (if moves = .Skip then .Continue n else .Seq moves (.Continue n), ssa, na)
  | .PtrEq dst v1 v2 tw fw, ssa, na, _ =>
      let (dst', ssa', na') := next_var_rename dst ssa na
      (.PtrEq dst' (option_lookup ssa v1) (option_lookup ssa v2) tw fw, ssa', na')

/- HOL4:
  (apply_colour_exp f (Var num) = Var (f num)) /\
  (apply_colour_exp f (Load exp) = Load (apply_colour_exp f exp)) /\
  (apply_colour_exp f (Op wop ls) = Op wop (MAP (apply_colour_exp f) ls)) /\
  (apply_colour_exp f (Shift sh exp nexp) = Shift sh (apply_colour_exp f exp) (apply_colour_exp f nexp)) /\
  (apply_colour_exp f expr = expr)
-/
def apply_colour_exp (f : Nat → Nat) : wordLang.exp → wordLang.exp
  | .Var n => .Var (f n)
  | .Load e => .Load (apply_colour_exp f e)
  | .Op op es => .Op op (es.map (apply_colour_exp f))
  | .Shift sh e1 e2 => .Shift sh (apply_colour_exp f e1) (apply_colour_exp f e2)
  | e => e

/- HOL4:
  (apply_colour_imm f (Reg n) = Reg (f n)) /\ (apply_colour_imm f x = x)
-/
def apply_colour_imm (f : Nat → Nat) : asm.reg_imm → asm.reg_imm
  | .Reg n => .Reg (f n)
  | x => x

/- HOL4:
  (apply_colour_inst f Skip = Skip) /\ (apply_colour_inst f (Const reg w) = Const (f reg) w) /\
  (apply_colour_inst f (Arith (Binop bop r1 r2 ri)) = Arith (Binop bop (f r1) (f r2) (apply_colour_imm f ri))) /\
  (apply_colour_inst f (Arith (Shift shift r1 r2 ri)) = Arith (Shift shift (f r1) (f r2) (apply_colour_imm f ri))) /\
  (apply_colour_inst f (Arith (Div r1 r2 r3)) = Arith (Div (f r1) (f r2) (f r3))) /\
  (apply_colour_inst f (Arith (AddCarry r1 r2 r3 r4)) = Arith (AddCarry (f r1) (f r2) (f r3) (f r4))) /\
  (apply_colour_inst f (Arith (AddOverflow r1 r2 r3 r4)) = Arith (AddOverflow (f r1) (f r2) (f r3) (f r4))) /\
  (apply_colour_inst f (Arith (SubOverflow r1 r2 r3 r4)) = Arith (SubOverflow (f r1) (f r2) (f r3) (f r4))) /\
  (apply_colour_inst f (Arith (IMul rd ra rb ro)) = Arith (IMul (f rd) (f ra) (f rb) (f ro))) /\
  (apply_colour_inst f (Arith (IDiv rq rr ra rb)) = Arith (IDiv (f rq) (f rr) (f ra) (f rb))) /\
  (apply_colour_inst f (Arith (LongMul r1 r2 r3 r4)) = Arith (LongMul (f r1) (f r2) (f r3) (f r4))) /\
  (apply_colour_inst f (Arith (LongDiv r1 r2 r3 r4 r5)) = Arith (LongDiv (f r1) (f r2) (f r3) (f r4) (f r5))) /\
  (apply_colour_inst f (Mem Load r (Addr a w)) = Mem Load (f r) (Addr (f a) w)) /\
  (apply_colour_inst f (Mem Store r (Addr a w)) = Mem Store (f r) (Addr (f a) w)) /\
  (apply_colour_inst f (Mem Load32 r (Addr a w)) = Mem Load32 (f r) (Addr (f a) w)) /\
  (apply_colour_inst f (Mem Store32 r (Addr a w)) = Mem Store32 (f r) (Addr (f a) w)) /\
  (apply_colour_inst f (Mem Load8 r (Addr a w)) = Mem Load8 (f r) (Addr (f a) w)) /\
  (apply_colour_inst f (Mem Store8 r (Addr a w)) = Mem Store8 (f r) (Addr (f a) w)) /\
  (apply_colour_inst f (FP (FPLess r f1 f2)) = FP (FPLess (f r) f1 f2)) /\
  (apply_colour_inst f (FP (FPLessEqual r f1 f2)) = FP (FPLessEqual (f r) f1 f2)) /\
  (apply_colour_inst f (FP (FPEqual r f1 f2)) = FP (FPEqual (f r) f1 f2)) /\
  (apply_colour_inst f (FP (FPMovToReg r1 r2 d)) = FP (FPMovToReg (f r1) (f r2) d)) /\
  (apply_colour_inst f (FP (FPMovFromReg d r1 r2)) = FP (FPMovFromReg d (f r1) (f r2)) /\
  (apply_colour_inst f x = x)
-/
def apply_colour_inst (f : Nat → Nat) (x : asm.inst) : asm.inst :=
  match x with
  | .Skip => .Skip
  | .Const r w => .Const (f r) w
  | .Arith ar => .Arith <| match ar with
      | .Binop op r1 r2 ri => .Binop op (f r1) (f r2) (apply_colour_imm f ri)
      | .Shift sh r1 r2 ri => .Shift sh (f r1) (f r2) (apply_colour_imm f ri)
      | .Div r1 r2 r3 => .Div (f r1) (f r2) (f r3)
      | .AddCarry a b c d => .AddCarry (f a) (f b) (f c) (f d)
      | .AddOverflow a b c d => .AddOverflow (f a) (f b) (f c) (f d)
      | .SubOverflow a b c d => .SubOverflow (f a) (f b) (f c) (f d)
      | .IMul a b c d => .IMul (f a) (f b) (f c) (f d)
      | .IDiv a b c d => .IDiv (f a) (f b) (f c) (f d)
      | .LongMul a b c d => .LongMul (f a) (f b) (f c) (f d)
      | .LongDiv a b c d e => .LongDiv (f a) (f b) (f c) (f d) (f e)
  | .Mem m r (.Addr a w) =>
      match m with
      | .Load => .Mem .Load (f r) (.Addr (f a) w)
      | .Store => .Mem .Store (f r) (.Addr (f a) w)
      | .Load32 => .Mem .Load32 (f r) (.Addr (f a) w)
      | .Store32 => .Mem .Store32 (f r) (.Addr (f a) w)
      | .Load8 => .Mem .Load8 (f r) (.Addr (f a) w)
      | .Store8 => .Mem .Store8 (f r) (.Addr (f a) w)
      | _ => x
  | .FP fp =>
      match fp with
      | .FPLess r a b => .FP (.FPLess (f r) a b)
      | .FPLessEqual r a b => .FP (.FPLessEqual (f r) a b)
      | .FPEqual r a b => .FP (.FPEqual (f r) a b)
      | .FPMovToReg r1 r2 d => .FP (.FPMovToReg (f r1) (f r2) d)
      | .FPMovFromReg d r1 r2 => .FP (.FPMovFromReg d (f r1) (f r2))
      | _ => x

/- HOL4:
  (apply_colour f Skip = Skip) /\
  (apply_colour f (Move pri ls) = Move pri (ZIP (MAP (f o FST) ls, MAP (f o SND) ls)) ) /\
  (apply_colour f (Inst i) = Inst (apply_colour_inst f i)) /\
  (apply_colour f (Assign num exp) = Assign (f num) (apply_colour_exp f exp)) /\
  (apply_colour f (Get num store) = Get (f num) store) /\
  (apply_colour f (Store exp num) = Store (apply_colour_exp f exp) (f num)) /\
  (apply_colour f (Call ret dest args h) =
    let ret = case ret of NONE => NONE | SOME (vs,cutset,ret_handler,l1,l2) =>
      SOME (MAP f vs,apply_nummaps_key f cutset,apply_colour f ret_handler,l1,l2) in
    let args = MAP f args in
    let h = case h of NONE => NONE | SOME (v,prog,l1,l2) => SOME (f v, apply_colour f prog,l1,l2) in
      Call ret dest args h) /\
  (apply_colour f (Seq s1 s2) = Seq (apply_colour f s1) (apply_colour f s2)) /\
  (apply_colour f (MustTerminate s1) = MustTerminate (apply_colour f s1)) /\
  (apply_colour f (If cmp r1 ri e2 e3) = If cmp (apply_colour_imm f ri) (apply_colour f e2) (apply_colour f e3)) /\
  (apply_colour f (Install r1 r2 r3 r4 r5 numset) = Install (f r1) (f r2) (f r3) (f r4) (f r5) (apply_nummaps_key f numset)) /\
  (apply_colour f (DataBufferWrite r1 r2) = DataBufferWrite (f r1) (f r2)) /\
  (apply_colour f (FFI ffi_index ptr1 len1 ptr2 len2 numset) = FFI ffi_index (f ptr1) (f len1) (f ptr2) (f len2) (apply_nummaps_key f numset)) /\
  (apply_colour f (LocValue r l1) = LocValue (f r) l1) /\
  (apply_colour f (Alloc num numset) = Alloc (f num) (apply_nummaps_key f numset)) /\
  (apply_colour f (StoreConsts a b c d ws) = StoreConsts (f a) (f b) (f c) (f d) ws) /\
  (apply_colour f (Raise num) = Raise (f num)) /\
  (apply_colour f (Return num1 nums) = Return (f num1) (MAP f nums)) /\
  (apply_colour f Tick = Tick) /\
  (apply_colour f (Set n exp) = Set n (apply_colour_exp f exp)) /\
  (apply_colour f (OpCurrHeap b n1 n2) = OpCurrHeap b (f n1) (f n2)) /\
  (apply_colour f (ShareInst op v exp) = ShareInst op (f v) (apply_colour_exp f exp)) /\
  (apply_colour f (Loop names body exit_names) = Loop (apply_nummap_key f names) (apply_colour f body) (apply_nummap_key f exit_names)) /\
  (apply_colour f (PtrEq dst v1 v2 tw fw) = PtrEq (f dst) (f v1) (f v2) tw fw) /\
  (apply_colour f p = p)
-/
def apply_colour_fuel : Nat → (Nat → Nat) → wordLang.prog → wordLang.prog
  | 0, _, p => p
  | fuel + 1, f, .Skip => .Skip
  | fuel + 1, f, .Move pri ls => .Move pri ((ls.map fun p => (f p.1, f p.2)))
  | fuel + 1, f, .Inst i => .Inst (apply_colour_inst f i)
  | fuel + 1, f, .Assign n e => .Assign (f n) (apply_colour_exp f e)
  | fuel + 1, f, .Get n st => .Get (f n) st
  | fuel + 1, f, .Store e n => .Store (apply_colour_exp f e) (f n)
  | fuel + 1, f, .Call ret dest args h =>
      let ret' := ret.map fun (vs, cuts, handler, l1, l2) =>
        (vs.map f, apply_nummaps_key f cuts, apply_colour_fuel fuel f handler, l1, l2)
      let h' := h.map fun (v, p, l1, l2) => (f v, apply_colour_fuel fuel f p, l1, l2)
      .Call ret' dest (args.map f) h'
  | fuel + 1, f, .Seq p q => .Seq (apply_colour_fuel fuel f p) (apply_colour_fuel fuel f q)
  | fuel + 1, f, .MustTerminate p => .MustTerminate (apply_colour_fuel fuel f p)
  | fuel + 1, f, .If cmp r ri p q => .If cmp (f r) (apply_colour_imm f ri) (apply_colour_fuel fuel f p) (apply_colour_fuel fuel f q)
  | fuel + 1, f, .Install a b c d e cuts => .Install (f a) (f b) (f c) (f d) (f e) (apply_nummaps_key f cuts)
  | fuel + 1, f, .DataBufferWrite a b => .DataBufferWrite (f a) (f b)
  | fuel + 1, f, .FFI i a b c d cuts => .FFI i (f a) (f b) (f c) (f d) (apply_nummaps_key f cuts)
  | fuel + 1, f, .LocValue r loc => .LocValue (f r) loc
  | fuel + 1, f, .Alloc n cuts => .Alloc (f n) (apply_nummaps_key f cuts)
  | fuel + 1, f, .StoreConsts a b c d ws => .StoreConsts (f a) (f b) (f c) (f d) ws
  | fuel + 1, f, .Raise n => .Raise (f n)
  | fuel + 1, f, .Return n ns => .Return (f n) (ns.map f)
  | fuel + 1, f, .Tick => .Tick
  | fuel + 1, f, .Set n e => .Set n (apply_colour_exp f e)
  | fuel + 1, f, .OpCurrHeap b a c => .OpCurrHeap b (f a) (f c)
  | fuel + 1, f, .ShareInst op v e => .ShareInst op (f v) (apply_colour_exp f e)
  | fuel + 1, f, .Loop names p exits => .Loop (apply_nummap_key f names) (apply_colour_fuel fuel f p) (apply_nummap_key f exits)
  | fuel + 1, f, .PtrEq dst a b tw fw => .PtrEq (f dst) (f a) (f b) tw fw
  | _, _, p => p

def apply_colour (f : Nat → Nat) (p : wordLang.prog) : wordLang.prog :=
  apply_colour_fuel (sizeOf p) f p

/- HOL4:
  (get_writes_inst (bits:num) (Const reg w) = insert reg () LN) /\
  (get_writes_inst bits (Arith (Binop bop r1 r2 ri)) = insert r1 () LN) /\
  (get_writes_inst bits (Arith (Shift shift r1 r2 ri)) = insert r1 () LN) /\
  (get_writes_inst bits (Arith (Div r1 r2 r3)) = insert r1 () LN) /\
  (get_writes_inst bits (Arith (AddCarry r1 r2 r3 r4)) = insert r4 () (insert r1 () LN)) /\
  (get_writes_inst bits (Arith (AddOverflow r1 r2 r3 r4)) = insert r4 () (insert r1 () LN)) /\
  (get_writes_inst bits (Arith (SubOverflow r1 r2 r3 r4)) = insert r4 () (insert r1 () LN)) /\
  (get_writes_inst bits (Arith (IMul rd ra rb ro)) = insert ro () (insert rd () LN)) /\
  (get_writes_inst bits (Arith (IDiv rq rr ra rb)) = insert rq () (insert rr () LN)) /\
  (get_writes_inst bits (Arith (LongMul r1 r2 r3 r4)) = insert r2 () (insert r1 () LN)) /\
  (get_writes_inst bits (Arith (LongDiv r1 r2 r3 r4 r5)) = insert r2 () (insert r1 () LN)) /\
  (get_writes_inst bits (Mem Load r (Addr a w)) = insert r () LN) /\
  (get_writes_inst bits (Mem Load32 r (Addr a w)) = insert r () LN) /\
  (get_writes_inst bits (Mem Load8 r (Addr a w)) = insert r () LN) /\
  (get_writes_inst bits (FP (FPLess r f1 f2)) = insert r () LN) /\
  (get_writes_inst bits (FP (FPLessEqual r f1 f2)) = insert r () LN) /\
  (get_writes_inst bits (FP (FPEqual r f1 f2)) = insert r () LN) /\
  (get_writes_inst bits (FP (FPMovToReg r1 r2 d):inst) = if bits = 64 then insert r1 () LN else insert r2 () (insert r1 () LN)) /\
  (get_writes_inst bits inst = LN)
-/
def get_writes_inst (bits : Nat) (x : asm.inst) : HOL.num_set :=
  match x with
  | .Const r _ => sptree.insert r () HOL.LN
  | .Arith ar =>
      match ar with
      | .Binop _ r _ _ | .Shift _ r _ _ | .Div r _ _ => sptree.insert r () HOL.LN
      | .AddCarry r1 _ _ r4 | .AddOverflow r1 _ _ r4 | .SubOverflow r1 _ _ r4 =>
          sptree.insert r4 () (sptree.insert r1 () HOL.LN)
      | .IMul rd _ _ ro => sptree.insert ro () (sptree.insert rd () HOL.LN)
      | .IDiv rq rr _ _ => sptree.insert rq () (sptree.insert rr () HOL.LN)
      | .LongMul r1 r2 _ _ | .LongDiv r1 r2 _ _ _ => sptree.insert r2 () (sptree.insert r1 () HOL.LN)
  | .Mem .Load r _ | .Mem .Load32 r _ | .Mem .Load8 r _ => sptree.insert r () HOL.LN
  | .FP (.FPLess r _ _) | .FP (.FPLessEqual r _ _) | .FP (.FPEqual r _ _) => sptree.insert r () HOL.LN
  | .FP (.FPMovToReg r1 r2 _) =>
      if bits = 64 then sptree.insert r1 () HOL.LN else sptree.insert r2 () (sptree.insert r1 () HOL.LN)
  | _ => HOL.LN

/- HOL4:
  (get_live_inst (bits:num) Skip live:num_set = live) /\
  (get_live_inst bits (Const reg w) live = delete reg live) /\
  (get_live_inst bits (Arith (Binop bop r1 r2 ri)) live =
    case ri of Reg r3 => insert r2 () (insert r3 () (delete r1 live)) | _ => insert r2 () (delete r1 live)) /\
  (get_live_inst bits (Arith (Shift shift r1 r2 ri)) live =
    case ri of Reg r3 => insert r2 () (insert r3 () (delete r1 live)) | _ => insert r2 () (delete r1 live)) /\
  (get_live_inst bits (Arith (Div r1 r2 r3)) live = insert r3 () (insert r2 () (delete r1 live))) /\
  (get_live_inst bits (Arith (AddCarry r1 r2 r3 r4)) live = insert r4 () (insert r3 () (insert r2 () (delete r1 live)))) /\
  (get_live_inst bits (Arith (AddOverflow r1 r2 r3 r4)) live = insert r3 () (insert r2 () (delete r4 (delete r1 live)))) /\
  (get_live_inst bits (Arith (SubOverflow r1 r2 r3 r4)) live = insert r3 () (insert r2 () (delete r4 (delete r1 live)))) /\
  (get_live_inst bits (Arith (IMul rd ra rb ro)) live = insert rb () (insert ra () (delete ro (delete rd live)))) /\
  (get_live_inst bits (Arith (IDiv rq rr ra rb)) live = insert rb () (insert ra () (delete rq (delete rr live)))) /\
  (get_live_inst bits (Arith (LongMul r1 r2 r3 r4)) live = insert r4 () (insert r3 () (delete r2 (delete r1 live)))) /\
  (get_live_inst bits (Arith (LongDiv r1 r2 r3 r4 r5)) live = insert r5 () (insert r4 () (insert r3 () (delete r2 (delete r1 live))))) /\
  (get_live_inst bits (Mem Load r (Addr a w)) live = insert a () (delete r live)) /\
  (get_live_inst bits (Mem Store r (Addr a w)) live = insert a () (insert r () live)) /\
  (get_live_inst bits (Mem Load32 r (Addr a w)) live = insert a () (delete r live)) /\
  (get_live_inst bits (Mem Store32 r (Addr a w)) live = insert a () (insert r () live)) /\
  (get_live_inst bits (Mem Load8 r (Addr a w)) live = insert a () (delete r live)) /\
  (get_live_inst bits (Mem Store8 r (Addr a w)) live = insert a () (insert r () live)) /\
  (get_live_inst bits (FP (FPLess r f1 f2)) live = delete r live) /\
  (get_live_inst bits (FP (FPLessEqual r f1 f2)) live = delete r live) /\
  (get_live_inst bits (FP (FPEqual r f1 f2)) live = delete r live) /\
  (get_live_inst bits (FP (FPMovToReg r1 r2 d):inst) live = if bits = 64 then delete r1 live else delete r1 (delete r2 live)) /\
  (get_live_inst bits (FP (FPMovFromReg d r1 r2)) live = if bits = 64 then insert r1 () live else insert r2 () (insert r1 () live)) /\
  (get_live_inst bits x live = live)
-/
def get_live_inst (bits : Nat) (x : asm.inst) (live : HOL.num_set) : HOL.num_set :=
  match x with
  | .Skip => live
  | .Const r _ => sptree.delete r live
  | .Arith ar =>
      match ar with
      | .Binop _ r1 r2 ri | .Shift _ r1 r2 ri =>
          match ri with
          | .Reg r3 => sptree.insert r2 () (sptree.insert r3 () (sptree.delete r1 live))
          | .Imm _ => sptree.insert r2 () (sptree.delete r1 live)
      | .Div r1 r2 r3 => sptree.insert r3 () (sptree.insert r2 () (sptree.delete r1 live))
      | .AddCarry r1 r2 r3 r4 => sptree.insert r4 () (sptree.insert r3 () (sptree.insert r2 () (sptree.delete r1 live)))
      | .AddOverflow r1 r2 r3 r4 | .SubOverflow r1 r2 r3 r4 =>
          sptree.insert r3 () (sptree.insert r2 () (sptree.delete r4 (sptree.delete r1 live)))
      | .IMul rd ra rb ro => sptree.insert rb () (sptree.insert ra () (sptree.delete ro (sptree.delete rd live)))
      | .IDiv rq rr ra rb => sptree.insert rb () (sptree.insert ra () (sptree.delete rq (sptree.delete rr live)))
      | .LongMul r1 r2 r3 r4 => sptree.insert r4 () (sptree.insert r3 () (sptree.delete r2 (sptree.delete r1 live)))
      | .LongDiv r1 r2 r3 r4 r5 => sptree.insert r5 () (sptree.insert r4 () (sptree.insert r3 () (sptree.delete r2 (sptree.delete r1 live))))
  | .Mem m r (.Addr a _) =>
      match m with
      | .Load | .Load32 | .Load8 => sptree.insert a () (sptree.delete r live)
      | .Store | .Store32 | .Store8 => sptree.insert a () (sptree.insert r () live)
      | _ => live
  | .FP (.FPLess r _ _) | .FP (.FPLessEqual r _ _) | .FP (.FPEqual r _ _) => sptree.delete r live
  | .FP (.FPMovToReg r1 r2 _) => if bits = 64 then sptree.delete r1 live else sptree.delete r1 (sptree.delete r2 live)
  | .FP (.FPMovFromReg _ r1 r2) =>
      if bits = 64 then sptree.insert r1 () live else sptree.insert r2 () (sptree.insert r1 () live)
  | _ => live

/- HOL4: big_union ls = FOLDR (λx y. union x y) LN ls -/
def big_union {α : Type} (ls : List (HOL.num_map α)) : HOL.num_map α := FOLDR sptree.union HOL.LN ls

/- HOL4:
  (get_live_exp (Var num) = insert num () LN) /\
  (get_live_exp (Load exp) = get_live_exp exp) /\
  (get_live_exp (Op wop ls) = big_union (MAP get_live_exp ls)) /\
  (get_live_exp (Shift sh exp nexp) = union (get_live_exp exp) (get_live_exp nexp)) /\
  (get_live_exp expr = LN)
-/
def get_live_exp : wordLang.exp → HOL.num_set
  | .Var n => sptree.insert n () HOL.LN
  | .Load e => get_live_exp e
  | .Op _ es => big_union (es.map get_live_exp)
  | .Shift _ e1 e2 => sptree.union (get_live_exp e1) (get_live_exp e2)
  | _ => HOL.LN

/- HOL4:
  (numset_list_insert [] t = t) /\
  (numset_list_insert (x::xs) t = insert x () (numset_list_insert xs t))
-/
def numset_list_insert : List Nat → HOL.num_set → HOL.num_set
  | [], t => t
  | x :: xs, t => sptree.insert x () (numset_list_insert xs t)

/- HOL4:
  (get_live bits (Skip:prog) live lt = live) /\
  (get_live bits (Move pri ls) live lt =
    let killed = FOLDR delete live (MAP FST ls) in numset_list_insert (MAP SND ls) killed) /\
  (get_live bits (Inst i) live lt = get_live_inst bits i live) /\
  (get_live bits (Assign num exp) live lt = union (get_live_exp exp) (delete num live)) /\
  (get_live bits (Get num store) live lt = delete num live) /\
  (get_live bits (Store exp num) live lt = insert num () (union (get_live_exp exp) live)) /\
  (get_live bits (Seq s1 s2) live lt = get_live bits s1 (get_live bits s2 live lt) lt) /\
  (get_live bits (MustTerminate s1) live lt = get_live bits s1 live lt) /\
  (get_live bits (If cmp r1 ri e2 e3) live lt =
    let e2_live = get_live bits e2 live lt in
    let e3_live = get_live bits e3 live lt in
    let union_live = union e2_live e3_live in
      case ri of Reg r2 => insert r2 () (insert r1 () union_live) | _ => insert r1 () union_live) /\
  (get_live bits (Alloc num numset) live lt = insert num () (union (FST numset) (SND numset))) /\
  (get_live bits (StoreConsts a b c d ws) live lt = insert c () (insert d () (delete a (delete b live)))) /\
  (get_live bits (Install r1 r2 r3 r4 r5 numset) live lt = list_insert [r1;r2;r3;r4;r5] (union (FST numset) (SND numset))) /\
  (get_live bits (DataBufferWrite r1 r2) live lt = list_insert [r1;r2] live) /\
  (get_live bits (FFI ffi_index ptr1 len1 ptr2 len2 numset) live lt =
    insert ptr1 () (insert len1 () (insert ptr2 () (insert len2 () (union (FST numset) (SND numset)))))) /\
  (get_live bits (Raise num) live lt = insert num () live) /\
  (get_live bits (Return num1 nums) live lt = insert num1 () (numset_list_insert nums live)) /\
  (get_live bits Tick live lt = live) /\
  (get_live bits (LocValue r l1) live lt = delete r live) /\
  (get_live bits (Set n exp) live lt = union (get_live_exp exp) live) /\
  (get_live bits (OpCurrHeap b n1 n2) live lt = insert n2 () (delete n1 live)) /\
  (get_live bits (ShareInst mop v exp) live lt =
    let sub = get_live_exp exp in
    if mop = Store ∨ mop = Store8 ∨ mop = Store16 ∨ mop = Store32
    then union sub (insert v () live) else union sub (delete v live)) /\
  (get_live bits (Loop names body exit_names) live lt = names) /\
  (get_live bits (Break n) live lt = case oEL n lt of NONE => LN | SOME (names,exit_names) => exit_names) /\
  (get_live bits (Continue n) live lt = case oEL n lt of NONE => LN | SOME (names,exit_names) => names) /\
  (get_live bits (Call NONE dest args h) live lt = numset_list_insert args LN) /\
  (get_live bits (Call (SOME(_,cutset,_)) dest args h) live lt =
    union (union (FST cutset) (SND cutset)) (numset_list_insert args LN)) /\
  (get_live bits (PtrEq dst v1 v2 tw fw) live lt = insert v1 () (insert v2 () (delete dst live)))
-/
def get_live (bits : Nat) : wordLang.prog → HOL.num_set →
    List (HOL.num_set × HOL.num_set) → HOL.num_set
  | .Skip, live, _ => live
  | .Move _ ls, live, _ =>
      let killed := FOLDR (fun n acc => sptree.delete n acc) live (ls.map Prod.fst)
      numset_list_insert (ls.map Prod.snd) killed
  | .Inst i, live, _ => get_live_inst bits i live
  | .Assign n e, live, _ => sptree.union (get_live_exp e) (sptree.delete n live)
  | .Get n _, live, _ => sptree.delete n live
  | .Store e n, live, _ => sptree.insert n () (sptree.union (get_live_exp e) live)
  | .Seq s1 s2, live, lt => get_live bits s1 (get_live bits s2 live lt) lt
  | .MustTerminate p, live, lt => get_live bits p live lt
  | .If _ r ri e2 e3, live, lt =>
      let branchLive := sptree.union (get_live bits e2 live lt) (get_live bits e3 live lt)
      match ri with
      | .Reg r2 => sptree.insert r2 () (sptree.insert r () branchLive)
      | .Imm _ => sptree.insert r () branchLive
  | .Alloc n cuts, _, _ => sptree.insert n () (sptree.union cuts.1 cuts.2)
  | .StoreConsts a b c d _, live, _ => sptree.insert c () (sptree.insert d () (sptree.delete a (sptree.delete b live)))
  | .Install r1 r2 r3 r4 r5 cuts, _, _ => sptree.list_insert [r1, r2, r3, r4, r5] (sptree.union cuts.1 cuts.2)
  | .DataBufferWrite r1 r2, live, _ => sptree.list_insert [r1, r2] live
  | .FFI _ p1 n1 p2 n2 cuts, _, _ =>
      sptree.insert p1 () (sptree.insert n1 () (sptree.insert p2 () (sptree.insert n2 () (sptree.union cuts.1 cuts.2))))
  | .Raise n, live, _ => sptree.insert n () live
  | .Return n ns, live, _ => sptree.insert n () (numset_list_insert ns live)
  | .Tick, live, _ => live
  | .LocValue r _, live, _ => sptree.delete r live
  | .Set _ e, live, _ => sptree.union (get_live_exp e) live
  | .OpCurrHeap _ n1 n2, live, _ => sptree.insert n2 () (sptree.delete n1 live)
  | .ShareInst op v e, live, _ =>
      let sub := get_live_exp e
      if op = asm.Store || op = asm.Store8 || op = asm.Store16 || op = asm.Store32 then
        sptree.union sub (sptree.insert v () live)
      else sptree.union sub (sptree.delete v live)
  | .Loop names _ _, _, _ => names
  | .Break n, _, lt => match oEL n lt with | none => HOL.LN | some (_, exits) => exits
  | .Continue n, _, lt => match oEL n lt with | none => HOL.LN | some (names, _) => names
  | .Call none _ args _, _, _ => numset_list_insert args HOL.LN
  | .Call (some (_, cuts, _, _, _)) _ args _, _, _ =>
      sptree.union (sptree.union cuts.1 cuts.2) (numset_list_insert args HOL.LN)
  | .PtrEq dst v1 v2 _ _, live, _ => sptree.insert v1 () (sptree.insert v2 () (sptree.delete dst live))

/- HOL4: remove_dead_inst equations -/
def remove_dead_inst (bits : Nat) (x : asm.inst) (live : HOL.num_set) : Prop :=
  match x with
  | .Skip => True
  | .Const r _ | .Arith (.Binop _ r _ _) | .Arith (.Shift _ r _ _) | .Arith (.Div r _ _)
  | .Mem .Load r _ | .Mem .Load32 r _ | .Mem .Load8 r _
  | .FP (.FPLess r _ _) | .FP (.FPLessEqual r _ _) | .FP (.FPEqual r _ _) =>
      sptree.lookup r live = none
  | .Arith (.AddCarry r1 _ _ r4) | .Arith (.AddOverflow r1 _ _ r4)
  | .Arith (.SubOverflow r1 _ _ r4) => sptree.lookup r1 live = none ∧ sptree.lookup r4 live = none
  | .Arith (.IMul rd _ _ ro) => sptree.lookup rd live = none ∧ sptree.lookup ro live = none
  | .Arith (.IDiv rq rr _ _) => sptree.lookup rq live = none ∧ sptree.lookup rr live = none
  | .Arith (.LongMul r1 r2 _ _) | .Arith (.LongDiv r1 r2 _ _ _) =>
      sptree.lookup r1 live = none ∧ sptree.lookup r2 live = none
  | .FP (.FPMovToReg r1 r2 _) =>
      if bits = 64 then sptree.lookup r1 live = none
      else sptree.lookup r1 live = none ∧ sptree.lookup r2 live = none
  | _ => False

def remove_dead_fuel : Nat → Nat → wordLang.prog → HOL.num_set → List stackLang.store_name →
    List (HOL.num_set × HOL.num_set) → wordLang.prog × HOL.num_set × List stackLang.store_name
  | 0, _, p, live, nlive, _ => (p, live, nlive)
  | fuel + 1, bits, .Move pri ls, live, nlive, _ =>
      let ls' := ls.filter (fun p => sptree.lookup p.1 live = some ())
      if ls' = [] then (.Skip, live, nlive) else
        let killed := FOLDR (fun n acc => sptree.delete n acc) live (ls'.map Prod.fst)
        (.Move pri ls', numset_list_insert (ls'.map Prod.snd) killed, nlive)
  | fuel + 1, bits, .Inst i, live, nlive, _ =>
      if remove_dead_inst bits i live then (.Skip, live, nlive)
      else (.Inst i, get_live_inst bits i live, nlive)
  | fuel + 1, bits, .Get n st, live, nlive, _ =>
      if sptree.lookup n live = none then (.Skip, live, nlive)
      else (.Get n st, sptree.delete n live, nlive.filter (fun s => s ≠ st))
  | fuel + 1, bits, .OpCurrHeap b n src, live, nlive, _ =>
      if sptree.lookup n live = none then (.Skip, live, nlive)
      else (.OpCurrHeap b n src, sptree.insert src () (sptree.delete n live),
        nlive.filter (fun s => s ≠ stackLang.store_name.CurrHeap))
  | fuel + 1, bits, .LocValue r loc, live, nlive, _ =>
      if sptree.lookup r live = none then (.Skip, live, nlive)
      else (.LocValue r loc, sptree.delete r live, nlive)
  | fuel + 1, bits, .Set st e, live, nlive, lt =>
      match e with
      | .Var r => if MEM st nlive then (.Skip, live, nlive)
          else (.Set st (.Var r), sptree.insert r () live, st :: nlive)
      | _ => let p := .Set st e; (p, get_live bits p live lt, [])
  | fuel + 1, bits, .Seq p q, live, nlive, lt =>
      let (q', qlive, qnlive) := remove_dead_fuel fuel bits q live nlive lt
      let (p', plive, pnlive) := remove_dead_fuel fuel bits p qlive qnlive lt
      let p'' := if p' = .Skip then q' else if q' = .Skip then p' else .Seq p' q'
      (p'', plive, pnlive)
  | fuel + 1, bits, .MustTerminate p, live, nlive, lt =>
      let (p', plive, pnlive) := remove_dead_fuel fuel bits p live nlive lt
      (.MustTerminate p', plive, pnlive)
  | fuel + 1, bits, .If cmp r ri p q, live, nlive, lt =>
      let (p', plive, pnlive) := remove_dead_fuel fuel bits p live nlive lt
      let (q', qlive, qnlive) := remove_dead_fuel fuel bits q live nlive lt
      let unionLive := sptree.union plive qlive
      let liveset := match ri with | .Reg r2 => sptree.insert r2 () (sptree.insert r () unionLive) | _ => sptree.insert r () unionLive
      let nliveset := pnlive.filter (fun s => MEM s qnlive)
      let p'' := if p' = .Skip ∧ q' = .Skip then .Skip else .If cmp r ri p' q'
      (p'', liveset, nliveset)
  | fuel + 1, bits, .Call (some (v, cuts, retHandler, l1, l2)) dest args h, live, nlive, lt =>
      let argsSet := numset_list_insert args HOL.LN
      let cutset := sptree.union cuts.1 cuts.2
      let liveSet := sptree.union cutset argsSet
      let (rh, _, _) := remove_dead_fuel fuel bits retHandler live nlive lt
      let h' := h.map fun (v', p, a, b) => (v', (remove_dead_fuel fuel bits p live nlive lt).1, a, b)
      (.Call (some (v, cuts, rh, l1, l2)) dest args h', liveSet, [])
  | fuel + 1, bits, .Call none dest args h, live, nlive, lt =>
      let p := .Call none dest args h
      (p, get_live bits p live lt, [])
  | fuel + 1, bits, p@(.Alloc _ _), live, nlive, lt => (p, get_live bits p live lt, [])
  | fuel + 1, bits, p@(.Raise _), live, nlive, lt => (p, get_live bits p live lt, [])
  | fuel + 1, bits, p@(.Return _ _), live, nlive, lt => (p, get_live bits p live lt, [])
  | fuel + 1, bits, .Loop names body exits, live, nlive, lt =>
      let (body', _, _) := remove_dead_fuel fuel bits body names [] ((names, exits) :: lt)
      (.Loop names body' exits, names, [])
  | fuel + 1, bits, p@(.Break _), live, nlive, lt => (p, get_live bits p live lt, [])
  | fuel + 1, bits, p@(.Continue _), live, nlive, lt => (p, get_live bits p live lt, [])
  | fuel + 1, bits, p@(.PtrEq _ _ _ _ _), live, nlive, lt => (p, get_live bits p live lt, [])
  | _, bits, p, live, nlive, lt => (p, get_live bits p live lt, nlive)

/- HOL4: remove_dead_prog bits prog = FST (remove_dead bits prog LN [] []) -/
def remove_dead_prog (bits : Nat) (prog : wordLang.prog) : wordLang.prog :=
  (remove_dead_fuel (sizeOf prog) bits prog HOL.LN [] []).1

/- HOL4: remove_dead bits prog live nlive lt is the dead-code removal recursion -/
def remove_dead (bits : Nat) (prog : wordLang.prog) (live : HOL.num_set)
    (nlive : List stackLang.store_name) (lt : List (HOL.num_set × HOL.num_set)) :
    wordLang.prog × HOL.num_set × List stackLang.store_name :=
  remove_dead_fuel (sizeOf prog) bits prog live nlive lt

/- HOL4: get_writes equations -/
def get_writes (bits : Nat) (p : wordLang.prog) : HOL.num_set :=
  match p with
  | .Move _ ls => numset_list_insert (ls.map Prod.fst) HOL.LN
  | .Inst i => get_writes_inst bits i
  | .Assign n _ | .Get n _ | .LocValue n _ | .OpCurrHeap _ n _ | .PtrEq n _ _ _ _ => sptree.insert n () HOL.LN
  | .Install n _ _ _ _ _ => sptree.insert n () HOL.LN
  | .StoreConsts a b c d _ => sptree.insert a () (sptree.insert b () (sptree.insert c () (sptree.insert d () HOL.LN)))
  | .ShareInst .Load v _ | .ShareInst .Load8 v _ | .ShareInst .Load16 v _
  | .ShareInst .Load32 v _ => sptree.insert v () HOL.LN
  | _ => HOL.LN

/- HOL4: get_delta_inst equations -/
def get_delta_inst (bits : Nat) (x : asm.inst) : reg_alloc.clash_tree :=
  match x with
  | .Skip => .Delta [] []
  | .Const r _ => .Delta [r] []
  | .Arith (.Binop _ r1 r2 ri) | .Arith (.Shift _ r1 r2 ri) =>
      match ri with | .Reg r3 => .Delta [r1] [r2, r3] | _ => .Delta [r1] [r2]
  | .Arith (.Div r1 r2 r3) => .Delta [r1] [r3, r2]
  | .Arith (.AddCarry r1 r2 r3 r4) => .Delta [r1,r4] [r4,r3,r2]
  | .Arith (.AddOverflow r1 r2 r3 r4) | .Arith (.SubOverflow r1 r2 r3 r4) => .Delta [r1,r4] [r3,r2]
  | .Arith (.IMul rd ra rb ro) => .Delta [rd,ro] [rb,ra]
  | .Arith (.IDiv rq rr ra rb) => .Delta [rq,rr] [rb,ra]
  | .Arith (.LongMul r1 r2 r3 r4) => .Delta [r1,r2] [r4,r3]
  | .Arith (.LongDiv r1 r2 r3 r4 r5) => .Delta [r1,r2] [r5,r4,r3]
  | .Mem .Load r (.Addr a _) | .Mem .Load32 r (.Addr a _) | .Mem .Load8 r (.Addr a _) => .Delta [r] [a]
  | .Mem .Store r (.Addr a _) | .Mem .Store32 r (.Addr a _) | .Mem .Store8 r (.Addr a _) => .Delta [] [r,a]
  | .FP (.FPLess r _ _) | .FP (.FPLessEqual r _ _) | .FP (.FPEqual r _ _) => .Delta [r] []
  | .FP (.FPMovToReg r1 r2 _) => if bits = 64 then .Delta [r1] [] else .Delta [r1,r2] []
  | .FP (.FPMovFromReg _ r1 r2) => if bits = 64 then .Delta [] [r1] else .Delta [] [r1,r2]
  | _ => .Delta [] []

/- HOL4: get_reads_exp equations -/
def get_reads_exp : wordLang.exp → List Nat
  | .Var n => [n]
  | .Load e => get_reads_exp e
  | .Op _ es => es.flatMap get_reads_exp
  | .Shift _ e1 e2 => get_reads_exp e1 ++ get_reads_exp e2
  | _ => []

def get_clash_tree_fuel : Nat → Nat → wordLang.prog → List (HOL.num_set × HOL.num_set) → reg_alloc.clash_tree
  | 0, _, _, _ => .Delta [] []
  | fuel + 1, bits, .Skip, _ => .Delta [] []
  | fuel + 1, bits, .Move _ ls, _ => .Delta (ls.map Prod.fst) (ls.map Prod.snd)
  | fuel + 1, bits, .Inst i, _ => get_delta_inst bits i
  | fuel + 1, bits, .Assign n e, _ => .Delta [n] (get_reads_exp e)
  | fuel + 1, bits, .Get n _, _ => .Delta [n] []
  | fuel + 1, bits, .Store e n, _ => .Delta [] (n :: get_reads_exp e)
  | fuel + 1, bits, .Seq p q, lt => .Seq (get_clash_tree_fuel fuel bits p lt) (get_clash_tree_fuel fuel bits q lt)
  | fuel + 1, bits, .If _ r ri p q, lt =>
      let t1 := get_clash_tree_fuel fuel bits p lt
      let t2 := get_clash_tree_fuel fuel bits q lt
      match ri with | .Reg r2 => .Seq (.Delta [] [r,r2]) (.Branch none t1 t2) | _ => .Seq (.Delta [] [r]) (.Branch none t1 t2)
  | fuel + 1, bits, .MustTerminate p, lt => get_clash_tree_fuel fuel bits p lt
  | fuel + 1, bits, .Alloc n cuts, _ => .Seq (.Delta [] [n]) (.Set (sptree.union cuts.1 cuts.2))
  | fuel + 1, bits, .Install r1 r2 r3 r4 r5 cuts, _ =>
      .Seq (.Delta [] [r5,r4,r3,r2,r1]) (.Seq (.Set (sptree.union cuts.1 cuts.2)) (.Delta [r1] []))
  | fuel + 1, bits, .DataBufferWrite r1 r2, _ => .Delta [] [r2,r1]
  | fuel + 1, bits, .FFI _ p1 l1 p2 l2 cuts, _ =>
      .Seq (.Delta [] [p1,l1,p2,l2]) (.Set (sptree.union cuts.1 cuts.2))
  | fuel + 1, bits, .Raise n, _ => .Delta [] [n]
  | fuel + 1, bits, .Return n ns, _ => .Delta [] (n :: ns)
  | fuel + 1, bits, .Tick, _ => .Delta [] []
  | fuel + 1, bits, .LocValue r _, _ => .Delta [r] []
  | fuel + 1, bits, .Set _ e, _ => .Delta [] (get_reads_exp e)
  | fuel + 1, bits, .OpCurrHeap _ d s, _ => .Delta [d] [s]
  | fuel + 1, bits, .StoreConsts a b c d _, _ => .Delta [a,b,c,d] [c,d]
  | fuel + 1, bits, .ShareInst op v e, _ =>
      if op = asm.Store || op = asm.Store8 || op = asm.Store16 || op = asm.Store32 then .Delta [] (v :: get_reads_exp e) else .Delta [v] (get_reads_exp e)
  | fuel + 1, bits, .Loop names body exits, lt =>
      .Seq (.Set names) (.Seq (.Set exits) (.Seq (get_clash_tree_fuel fuel bits body ((names,exits)::lt)) (.Set names)))
  | fuel + 1, bits, .Break n, lt => match oEL n lt with | none => .Set HOL.LN | some (_, exits) => .Set exits
  | fuel + 1, bits, .Continue n, lt => match oEL n lt with | none => .Set HOL.LN | some (names, _) => .Set names
  | fuel + 1, bits, .Call ret _ args h, lt =>
      let argsSet := numset_list_insert args HOL.LN
      match ret with
      | none => .Set argsSet
      | some (vs,cuts,rh,_,_) =>
          let cutset := sptree.union cuts.1 cuts.2
          let liveSet := sptree.union cutset argsSet
          let rt := .Seq (.Set (numset_list_insert vs cutset)) (get_clash_tree_fuel fuel bits rh lt)
          match h with
          | none => .Seq (.Set liveSet) rt
          | some (v, p, _, _) =>
              let ht := .Seq (.Set (sptree.insert v () cutset)) (get_clash_tree_fuel fuel bits p lt)
              .Branch (some liveSet) rt ht
  | fuel + 1, bits, .PtrEq dst v1 v2 _ _, _ => .Delta [dst] [v1,v2]

/- HOL4: get_clash_tree bits prog lt = the clash tree generated by prog -/
def get_clash_tree (bits : Nat) (prog : wordLang.prog) (lt : List (HOL.num_set × HOL.num_set)) : reg_alloc.clash_tree :=
  get_clash_tree_fuel (sizeOf prog) bits prog lt

/- HOL4: get_prefs equations -/
def get_prefs_fuel : Nat → wordLang.prog → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | 0, _, acc => acc
  | fuel + 1, .Move pri ls, acc => ls.map (fun (x,y) => (pri,x,y)) ++ acc
  | fuel + 1, .MustTerminate p, acc => get_prefs_fuel fuel p acc
  | fuel + 1, .Seq p q, acc => get_prefs_fuel fuel p (get_prefs_fuel fuel q acc)
  | fuel + 1, .If _ _ _ p q, acc => get_prefs_fuel fuel p (get_prefs_fuel fuel q acc)
  | fuel + 1, .Call (some (_,_,rh,_,_)) _ _ h, acc =>
      match h with | none => get_prefs_fuel fuel rh acc | some (_,p,_,_) => get_prefs_fuel fuel p (get_prefs_fuel fuel rh acc)
  | fuel + 1, .Loop _ p _, acc => get_prefs_fuel fuel p acc
  | _, _, acc => acc
def get_prefs (p : wordLang.prog) (acc : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) := get_prefs_fuel (sizeOf p) p acc

/- HOL4: heu_data = num#num#num#num#num -/
abbrev heu_data := Nat × Nat × Nat × Nat × Nat
def add1_lhs_const (x : Nat) (t : HOL.num_map heu_data) : HOL.num_map heu_data :=
  match sptree.lookup x t with | none => sptree.insert x (1,0,0,0,0) t | some (a,b,c,d,e) => sptree.insert x (a+1,b,c,d,e) t
def add1_lhs_reg (x : Nat) (t : HOL.num_map heu_data) : HOL.num_map heu_data :=
  match sptree.lookup x t with | none => sptree.insert x (0,1,0,0,0) t | some (a,b,c,d,e) => sptree.insert x (a,b+1,c,d,e) t
def add1_lhs_mem (x : Nat) (t : HOL.num_map heu_data) : HOL.num_map heu_data :=
  match sptree.lookup x t with | none => sptree.insert x (0,0,1,0,0) t | some (a,b,c,d,e) => sptree.insert x (a,b,c+1,d,e) t
def add1_rhs_reg (x : Nat) (t : HOL.num_map heu_data) : HOL.num_map heu_data :=
  match sptree.lookup x t with | none => sptree.insert x (0,0,0,1,0) t | some (a,b,c,d,e) => sptree.insert x (a,b,c,d+1,e) t
def add1_rhs_mem (x : Nat) (t : HOL.num_map heu_data) : HOL.num_map heu_data :=
  match sptree.lookup x t with | none => sptree.insert x (0,0,0,0,1) t | some (a,b,c,d,e) => sptree.insert x (a,b,c,d,e+1) t

/- HOL4: get_heu_inst equations -/
def get_heu_inst (x : asm.inst) (lr : HOL.num_map heu_data) : HOL.num_map heu_data :=
  match x with
  | .Const r _ => add1_lhs_const r lr
  | .Arith (.Binop _ r1 r2 ri) | .Arith (.Shift _ r1 r2 ri) =>
      match ri with | .Reg r3 => add1_lhs_reg r1 (add1_rhs_reg r3 (add1_rhs_reg r2 lr)) | _ => add1_lhs_reg r1 (add1_rhs_reg r2 lr)
  | .Arith (.Div r1 r2 r3) => add1_lhs_reg r1 (add1_rhs_reg r3 (add1_rhs_reg r2 lr))
  | .Arith (.AddCarry r1 r2 r3 r4) => add1_lhs_reg r4 (add1_lhs_reg r1 (add1_rhs_reg r4 (add1_rhs_reg r3 (add1_rhs_reg r2 lr))))
  | .Arith (.AddOverflow r1 r2 r3 r4) | .Arith (.SubOverflow r1 r2 r3 r4) => add1_lhs_reg r4 (add1_lhs_reg r1 (add1_rhs_reg r3 (add1_rhs_reg r2 lr)))
  | .Arith (.IMul rd ra rb ro) => add1_lhs_reg ro (add1_lhs_reg rd (add1_rhs_reg rb (add1_rhs_reg ra lr)))
  | .Arith (.IDiv rq rr ra rb) => add1_lhs_reg rr (add1_lhs_reg rq (add1_rhs_reg rb (add1_rhs_reg ra lr)))
  | .Arith (.LongMul r1 r2 r3 r4) => add1_lhs_reg r2 (add1_lhs_reg r1 (add1_rhs_reg r4 (add1_rhs_reg r3 lr)))
  | .Arith (.LongDiv r1 r2 r3 r4 r5) => add1_lhs_reg r2 (add1_lhs_reg r1 (add1_rhs_reg r5 (add1_rhs_reg r4 (add1_rhs_reg r3 lr))))
  | .Mem .Load r _ | .Mem .Load32 r _ | .Mem .Load8 r _ => add1_lhs_mem r lr
  | .Mem .Store r _ | .Mem .Store32 r _ | .Mem .Store8 r _ => add1_rhs_mem r lr
  | .FP (.FPLess r _ _) | .FP (.FPLessEqual r _ _) | .FP (.FPEqual r _ _) => add1_lhs_reg r lr
  | .FP (.FPMovToReg r1 r2 _) => add1_lhs_reg r2 (add1_lhs_reg r1 lr)
  | .FP (.FPMovFromReg _ r1 r2) => add1_rhs_reg r2 (add1_rhs_reg r1 lr)
  | _ => lr

def heu_max (x y : heu_data) : heu_data := (max x.1 y.1, max x.2.1 y.2.1, max x.2.2.1 y.2.2.1, max x.2.2.2.1 y.2.2.2.1, max x.2.2.2.2 y.2.2.2.2)
def heu_max_all (t1 t2 : HOL.num_map heu_data) : HOL.num_map heu_data :=
  sptree.union (sptree.difference t1 t2) (sptree.mapi (fun k v => match sptree.lookup k t1 with | none => v | some v' => heu_max v v') t2)
def heu_merge_call (t1 t2 : HOL.num_set) : HOL.num_set := sptree.union t1 t2
def add_call {α : Type} (lr : HOL.num_map α) (calls : HOL.num_set) : HOL.num_set := sptree.union (sptree.map (fun _ => ()) lr) calls

def get_heu_fuel : Nat → Nat → wordLang.prog → HOL.num_map heu_data × HOL.num_set → HOL.num_map heu_data × HOL.num_set
  | 0, _, _, st => st
  | fuel + 1, fc, .Move _ ls, (lr,calls) => (FOLDR add1_lhs_reg (FOLDR add1_rhs_reg lr (ls.map Prod.snd)) (ls.map Prod.fst), calls)
  | fuel + 1, _, .Inst i, (lr,calls) => (get_heu_inst i lr,calls)
  | fuel + 1, _, .Get n _, (lr,calls) => (add1_lhs_mem n lr,calls)
  | fuel + 1, _, .Set _ (.Var r), (lr,calls) => (add1_rhs_mem r lr,calls)
  | fuel + 1, _, .OpCurrHeap _ d s, (lr,calls) => (add1_lhs_reg d (add1_rhs_reg s lr),calls)
  | fuel + 1, _, .LocValue r _, (lr,calls) => (add1_lhs_reg r lr,calls)
  | fuel + 1, fc, .Seq p q, st => get_heu_fuel fuel fc q (get_heu_fuel fuel fc p st)
  | fuel + 1, fc, .MustTerminate p, st => get_heu_fuel fuel fc p st
  | fuel + 1, fc, .If _ r ri p q, st =>
      let (l2,c2) := get_heu_fuel fuel fc p st
      let (l3,c3) := get_heu_fuel fuel fc q st
      let l := heu_max_all l2 l3
      let l := match ri with | .Reg r2 => add1_rhs_reg r (add1_rhs_reg r2 l) | _ => add1_rhs_reg r l
      (l, heu_merge_call c2 c3)
  | fuel + 1, fc, .Call none dest _ _, (lr,calls) => match dest with | some p => if p = fc then (lr,add_call lr calls) else (lr,calls) | none => (lr,calls)
  | fuel + 1, fc, .Call (some (_,_,rh,_,_)) dest _ h, (lr,calls) =>
      let calls' := match dest with | some p => if p = fc then add_call lr calls else calls | none => calls
      let (lr2,calls2) := get_heu_fuel fuel fc rh (lr,calls')
      match h with
      | none => (lr2,calls')
      | some (_,hp,_,_) =>
          let (lr3,calls3) := get_heu_fuel fuel fc hp (lr,calls')
          (heu_max_all lr2 lr3, heu_merge_call calls2 calls3)
  | fuel + 1, _, .ShareInst .Load r _, (lr,calls) => (add1_lhs_mem r lr,calls)
  | fuel + 1, _, .ShareInst .Load8 r _, (lr,calls) => (add1_lhs_mem r lr,calls)
  | fuel + 1, _, .ShareInst .Load16 r _, (lr,calls) => (add1_lhs_mem r lr,calls)
  | fuel + 1, _, .ShareInst .Load32 r _, (lr,calls) => (add1_lhs_mem r lr,calls)
  | fuel + 1, _, .ShareInst .Store r _, (lr,calls) => (add1_rhs_mem r lr,calls)
  | fuel + 1, _, .ShareInst .Store8 r _, (lr,calls) => (add1_rhs_mem r lr,calls)
  | fuel + 1, _, .ShareInst .Store16 r _, (lr,calls) => (add1_rhs_mem r lr,calls)
  | fuel + 1, _, .ShareInst .Store32 r _, (lr,calls) => (add1_rhs_mem r lr,calls)
  | fuel + 1, fc, .Loop _ p _, st => get_heu_fuel fuel fc p st
  | _, _, _, st => st
def get_heu (fc : Nat) (p : wordLang.prog) (st : HOL.num_map heu_data × HOL.num_set) := get_heu_fuel (sizeOf p) fc p st

/- HOL4: get_forced equations -/
def get_forced_fuel : Nat → asm_config → wordLang.prog → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _, acc => acc
  | fuel + 1, c, .Inst i, acc =>
      match i with
      | .Arith (.AddCarry r1 _ r3 r4) =>
          if c.ISA = MIPS || c.ISA = RISC_V then
            (if r1 = r3 then [] else [(r1,r3)]) ++ (if r1 = r4 then [] else [(r1,r4)]) ++ acc
          else acc
      | .Arith (.AddOverflow r1 _ r3 _) | .Arith (.SubOverflow r1 _ r3 _) =>
          if c.ISA = MIPS || c.ISA = RISC_V then (if r1 = r3 then [] else [(r1,r3)]) ++ acc else acc
      | .Arith (.IMul rd _ _ ro) => (if rd = ro then [] else [(rd,ro)]) ++ acc
      | .Arith (.IDiv rq rr _ rb) => (if rq = rr then [] else [(rq,rr)]) ++ (if c.ISA = x86_64 ∧ rb ≠ rr then [(rb,rr)] else []) ++ acc
      | .Arith (.LongMul r1 r2 r3 r4) =>
          if c.ISA = ARMv7 then (if r1 = r2 then [] else [(r1,r2)]) ++ acc
          else if c.ISA = ARMv8 || c.ISA = RISC_V || c.ISA = Ag32 then
            (if r1 = r3 then [] else [(r1,r3)]) ++ (if r1 = r4 then [] else [(r1,r4)]) ++ acc
          else acc
      | .FP (.FPMovToReg r1 r2 _) | .FP (.FPMovFromReg _ r1 r2) => (if isa_bits c = 32 ∧ r1 ≠ r2 then [(r1,r2)] else []) ++ acc
      | _ => acc
  | fuel + 1, c, .MustTerminate p, acc => get_forced_fuel fuel c p acc
  | fuel + 1, c, .Seq p q, acc => get_forced_fuel fuel c p (get_forced_fuel fuel c q acc)
  | fuel + 1, c, .If _ _ _ p q, acc => get_forced_fuel fuel c p (get_forced_fuel fuel c q acc)
  | fuel + 1, c, .Call (some (_,_,rh,_,_)) _ _ h, acc => match h with | none => get_forced_fuel fuel c rh acc | some (_,p,_,_) => get_forced_fuel fuel c p (get_forced_fuel fuel c rh acc)
  | fuel + 1, c, .Loop _ p _, acc => get_forced_fuel fuel c p acc
  | _, _, _, acc => acc
def get_forced (c : asm_config) (p : wordLang.prog) (acc : List (Nat × Nat)) := get_forced_fuel (sizeOf p) c p acc

/- HOL4: check_colouring_ok_alt col [] = T; for x::xs all mapped names are distinct -/
def check_colouring_ok_alt {α β : Type} (col : Nat → α) : List (HOL.num_map β) → Prop
  | [] => True
  | x :: xs => ALL_DISTINCT ((sptree.toAList x).map (fun p => col p.1)) ∧ check_colouring_ok_alt col xs
def every_even_colour (col : HOL.num_map Nat) : Prop :=
  EVERY (fun p => if is_phy_var p.1 then p.2 = p.1 / 2 else True) (sptree.toAList col)
def total_colour (col : HOL.num_map Nat) (x : Nat) : Nat :=
  match sptree.lookup x col with | none => if is_phy_var x then x else 0 | some v => 2 * v
def oracle_colour_ok (k : Nat) (colOpt : Option (HOL.num_map Nat)) (tree : reg_alloc.clash_tree)
    (prog : wordLang.prog) (forced : List (Nat × Nat)) : Option wordLang.prog :=
  match colOpt with
  | none => none
  | some col =>
      let tcol := total_colour col
      match check_clash_tree tcol tree HOL.LN HOL.LN with
      | none => none
      | some _ =>
          let prog := apply_colour tcol prog
          if every_even_colour col ∧ every_stack_var (fun x => x ≥ 2*k) prog ∧
            EVERY (fun p => tcol p.1 ≠ tcol p.2) forced then some prog else none

/- HOL4:
  (canonize_moves_aux curp curm ctr [] acc = (ctr,curp,curm)::acc) ∧
  (canonize_moves_aux curp curm ctr ((p,m)::xs) acc =
    if curm = m then canonize_moves_aux (MAX curp p) m (ctr+1n) xs acc
    else canonize_moves_aux p m 1 xs ((ctr,curp,curm)::acc))
-/
def canonize_moves_aux {α : Type} : Nat → α → Nat → List (Nat × α) → List (Nat × Nat × α) → List (Nat × Nat × α)
  | curp, curm, ctr, [], acc => (ctr,curp,curm) :: acc
  | curp, curm, ctr, (p,m) :: xs, acc => if curm = m then canonize_moves_aux (max curp p) m (ctr+1) xs acc else canonize_moves_aux p m 1 xs ((ctr,curp,curm)::acc)
def canonize_moves (ls : List (Nat × Nat × Nat)) : List (Nat × Nat × (Nat × Nat)) :=
  let can : List (Nat × (Nat × Nat)) := ls.map (fun (p,x,y) => if x ≤ y then (p,(x,y)) else (p,(y,x)))
  let ordered := mergesort (fun a b => if a.2.1 = b.2.1 then (if a.2.2 = b.2.2 then a.1 < b.1 else a.2.2 < b.2.2) else a.2.1 < b.2.1) can
  match ordered with | [] => [] | (p,m) :: xs => canonize_moves_aux p m 1 xs []
def get_spillcost (x : heu_data) (isTail : Prop) : Nat :=
  (x.1 + 2*x.2.1 + 4*x.2.2.1 + 2*x.2.2.2.1 + 4*x.2.2.2.2) * if isTail then 5 else 1
def get_coalescecost {α : Type} (spillcost : HOL.num_map α) (x : Nat × Nat × Nat × Nat) : Nat × Nat × Nat :=
  let n := x.1; let p := x.2.1; let a := x.2.2.1; let b := x.2.2.2
  (n * (10 * (p+1) + (if (sptree.lookup a spillcost).isNone then 0 else 1) + (if (sptree.lookup b spillcost).isNone then 0 else 1)), a, b)
def get_heuristics (alg fc : Nat) (prog : wordLang.prog) : List (Nat × Nat × Nat) × Option (HOL.num_map Nat) :=
  if alg % 2 = 1 then
    let (lr,calls) := get_heu fc prog (HOL.LN,HOL.LN)
    let spillcosts := sptree.mapi (fun k v => get_spillcost v (sptree.lookup k calls = none)) lr
    let moves := canonize_moves (get_prefs prog [])
    (moves.map (get_coalescecost spillcosts), some spillcosts)
  else (get_prefs prog [], none)

def merge_stack_only (p : Nat × Nat) (tfs : HOL.num_set × HOL.num_set) : HOL.num_set × HOL.num_set :=
  let (x,y) := p; let (ts,fs) := tfs
  if sptree.lookup x ts = some () then
    (if is_alloc_var y then sptree.insert y () ts else ts, if is_phy_var y then fs else sptree.insert x () fs)
  else if is_stack_var x then (if is_alloc_var y then sptree.insert y () ts else ts, fs)
  else (sptree.delete y ts, fs)
/- HOL4:
  merge_stack_sets (ts,fs) (tsL,fsL) (tsR,fsR) =
  let keep1 = inter tsR (inter tsL ts) in
  let keep2 = union (difference tsL ts) (difference tsR ts) in
    (union keep1 keep2, union fsL fsR)
-/
def merge_stack_sets {α β γ δ : Type} (a : HOL.num_map α × β)
    (b c : HOL.num_map γ × HOL.num_map δ) : HOL.num_map γ × HOL.num_map δ :=
  let (ts,fs) := a; let (tl,fl) := b; let (tr,fr) := c
  (sptree.union (sptree.inter tr (sptree.inter tl ts)) (sptree.union (sptree.difference tl ts) (sptree.difference tr ts)), sptree.union fl fr)
/- HOL4: remove_temp_stack ls (ts,fs) = (FOLDR delete ts ls,fs) -/
def remove_temp_stack {α β : Type} (ls : List Nat) (tfs : HOL.num_map α × β) : HOL.num_map α × β := (FOLDR (fun n t => sptree.delete n t) tfs.1 ls, tfs.2)
def get_stack_only_aux_fuel : Nat → Nat → (HOL.num_set × HOL.num_set) → wordLang.prog → HOL.num_set × HOL.num_set
  | 0, _, tfs, _ => tfs
  | fuel + 1, bits, tfs, .Move _ ls => FOLDR merge_stack_only tfs ls
  | fuel + 1, bits, tfs, .Seq p q => get_stack_only_aux_fuel fuel bits (get_stack_only_aux_fuel fuel bits tfs q) p
  | fuel + 1, bits, tfs, .If _ r ri p q => let m := merge_stack_sets tfs (get_stack_only_aux_fuel fuel bits tfs p) (get_stack_only_aux_fuel fuel bits tfs q); match ri with | .Reg r2 => remove_temp_stack [r,r2] m | _ => remove_temp_stack [r] m
  | fuel + 1, bits, tfs, .MustTerminate p => get_stack_only_aux_fuel fuel bits tfs p
  | fuel + 1, _, tfs, .Call none _ _ _ => tfs
  | fuel + 1, bits, tfs, .Call (some (_,_,rh,_,_)) _ _ h => match h with | none => get_stack_only_aux_fuel fuel bits tfs rh | some (_,p,_,_) => merge_stack_sets tfs (get_stack_only_aux_fuel fuel bits tfs rh) (get_stack_only_aux_fuel fuel bits tfs p)
  | fuel + 1, bits, tfs, .Loop _ p _ => get_stack_only_aux_fuel fuel bits tfs p
  | _, bits, tfs, p => match get_clash_tree bits p [] with | .Delta ws rs => remove_temp_stack (ws ++ rs) tfs | _ => tfs

/- HOL4: get_stack_only_aux equations over wordLang programs -/
def get_stack_only_aux (bits : Nat) (tfs : HOL.num_set × HOL.num_set) (p : wordLang.prog) :
    HOL.num_set × HOL.num_set :=
  get_stack_only_aux_fuel (sizeOf p) bits tfs p
def get_stack_only (bits : Nat) (p : wordLang.prog) : HOL.num_set := (get_stack_only_aux_fuel (sizeOf p) bits (HOL.LN,HOL.LN) p).2

def setup_ssa (bits n lim : Nat) (prog : wordLang.prog) : wordLang.prog × HOL.num_map Nat × Nat :=
  let args := even_list n; let (newls, ssa, na) := list_next_var_rename args HOL.LN lim
  (.Move 1 (newls.zip args), ssa, na)
def limit_var (bits : Nat) (prog : wordLang.prog) : Nat := let x := max_var bits prog; x + (4 - x % 4) + 1
def full_ssa_cc_trans (bits n : Nat) (prog : wordLang.prog) : wordLang.prog :=
  let lim := limit_var bits prog; let (mov,ssa,na) := setup_ssa bits n lim prog; let (p,_,_) := ssa_cc_trans bits prog ssa na []; .Seq mov p

/- HOL4: select_reg_alloc alg spillcosts k heu_moves tree forced fs =
    if 4 <= alg then linear_scan$linear_scan_reg_alloc k heu_moves tree forced
    else reg_alloc (if alg <= 1 then Simple else IRC) spillcosts k heu_moves tree forced fs -/
def select_reg_alloc (alg : Nat) (spillcosts : Option (spt Nat)) (k : Nat)
    (heu_moves : List (Nat × Nat × Nat)) (tree : reg_alloc.clash_tree)
    (forced : List (Nat × Nat)) (fs : num_set) : exc (spt Nat) reg_alloc.state_exn :=
  if 4 ≤ alg then
    linear_scan.linear_scan_reg_alloc k heu_moves tree forced
  else
    reg_alloc.reg_alloc (if alg ≤ 1 then .Simple else .IRC) spillcosts k heu_moves tree forced fs

/- HOL4: word_alloc bits fc c alg k prog col_opt = register allocation result -/
def word_alloc (bits fc : Nat) (c : asm_config) (alg k : Nat) (prog : wordLang.prog) (colOpt : Option (HOL.num_map Nat)) : wordLang.prog :=
  let tree := get_clash_tree bits prog []
  let fs := get_stack_only bits prog
  let forced := get_forced c prog []
  match oracle_colour_ok k colOpt tree prog forced with
  | some p => p
  | none =>
      let (heuMoves, spillcosts) := get_heuristics alg fc prog
      match select_reg_alloc alg spillcosts k heuMoves tree forced fs with
      | .M_success col => apply_colour (total_colour col) prog
      | .M_failure _ => prog

/- HOL4: !inst. get_writes bits (inst:prog) = pmatch inst of
    | Move pri ls => numset_list_insert (MAP FST ls) LN
    | Inst i => get_writes_inst bits i
    | Assign num exp => insert num () LN
    | Get num store => insert num () LN
    | LocValue r l1 => insert r () LN
    | Install r1 _ _ _ _ _ => insert r1 () LN
    | OpCurrHeap b r1 _ => insert r1 () LN
    | StoreConsts a b c d _ => insert a () (insert b () (insert c () (insert d () LN)))
    | ShareInst Load v _ => insert v () LN
    | ShareInst Load8 v _ => insert v () LN
    | ShareInst Load16 v _ => insert v () LN
    | ShareInst Load32 v _ => insert v () LN
    | PtrEq dst _ _ _ _ => insert dst () LN
    | prog => LN -/
theorem get_writes_pmatch (bits : Nat) : ∀ (inst : wordLang.prog), get_writes bits inst =
    match inst with
    | .Move _ ls => numset_list_insert (MAP Prod.fst ls) .LN
    | .Inst i => get_writes_inst bits i
    | .Assign n _ => sptree.insert n () .LN
    | .Get n _ => sptree.insert n () .LN
    | .LocValue r _ => sptree.insert r () .LN
    | .Install r _ _ _ _ _ => sptree.insert r () .LN
    | .OpCurrHeap _ r _ => sptree.insert r () .LN
    | .StoreConsts a b c d _ => sptree.insert a () (sptree.insert b () (sptree.insert c () (sptree.insert d () .LN)))
    | .ShareInst .Load v _ | .ShareInst .Load8 v _ | .ShareInst .Load16 v _ | .ShareInst .Load32 v _ => sptree.insert v () .LN
    | .PtrEq dst _ _ _ _ => sptree.insert dst () .LN
    | _ => .LN := by
  intro inst
  cases inst <;> try rfl
  case ShareInst op v e => cases op <;> rfl

end word_alloc

namespace Aux.M12PartH
open wordLang word_alloc asm

theorem prefs_fuel_eq (f g : Nat) (p : prog) (acc : List (Nat × Nat × Nat))
    (hf : sizeOf p ≤ f) (hg : sizeOf p ≤ g) :
    get_prefs_fuel f p acc = get_prefs_fuel g p acc := by
  induction f generalizing g p acc with
  | zero => cases p <;> simp_all
  | succ f ih =>
    cases g with
    | zero => cases p <;> simp_all
    | succ g =>
      cases p <;> simp_all [get_prefs_fuel]
      case Call ret dest args handler =>
        rcases ret with _ | ⟨v, cuts, p, l1, l2⟩ <;>
          rcases handler with _ | ⟨v', q, l1', l2'⟩ <;> simp_all [get_prefs_fuel]
        all_goals rw [ih g p _ (by omega) (by omega)]
        all_goals apply ih <;> omega
      all_goals first
        | (apply ih <;> omega)
        | (rw [ih g _ _ (by omega) (by omega)]; congr 1; apply ih <;> omega)

theorem forced_fuel_eq (f g : Nat) (c : asm_config) (p : prog) (acc : List (Nat × Nat))
    (hf : sizeOf p ≤ f) (hg : sizeOf p ≤ g) :
    get_forced_fuel f c p acc = get_forced_fuel g c p acc := by
  induction f generalizing g p acc with
  | zero => cases p <;> simp_all
  | succ f ih =>
    cases g with
    | zero => cases p <;> simp_all
    | succ g =>
      cases p <;> simp_all [get_forced_fuel]
      case Call ret dest args handler =>
        rcases ret with _ | ⟨v, cuts, p, l1, l2⟩ <;>
          rcases handler with _ | ⟨v', q, l1', l2'⟩ <;> simp_all [get_forced_fuel]
        all_goals rw [ih g p _ (by omega) (by omega)]
        all_goals apply ih <;> omega
      all_goals first
        | (apply ih <;> omega)
        | (rw [ih g _ _ (by omega) (by omega)]; congr 1; apply ih <;> omega)

end Aux.M12PartH

namespace word_alloc
open HOL wordLang reg_alloc asm

/- HOL4: !s acc. get_prefs s acc = pmatch s of
    | (Move pri ls) => (MAP (λx,y. (pri,x,y)) ls) ++ acc
    | (MustTerminate s1) => get_prefs s1 acc
    | (Seq s1 s2) => get_prefs s1 (get_prefs s2 acc)
    | (If cmp num rimm e2 e3) => get_prefs e2 (get_prefs e3 acc)
    | (Call (SOME (v,cutset,ret_handler,l1,l2)) dest args NONE) => get_prefs ret_handler acc
    | (Call (SOME (v,cutset,ret_handler,l1,l2)) dest args (SOME (_,prog,_,_))) => get_prefs prog (get_prefs ret_handler acc)
    | (Loop names body exit_names) => get_prefs body acc
    | prog => acc -/
theorem get_prefs_pmatch : ∀ s acc, get_prefs s acc =
    match s with
    | .Move pri ls => MAP (fun (x, y) => (pri, x, y)) ls ++ acc
    | .MustTerminate s1 => get_prefs s1 acc
    | .Seq s1 s2 => get_prefs s1 (get_prefs s2 acc)
    | .If _ _ _ e2 e3 => get_prefs e2 (get_prefs e3 acc)
    | .Call (some (_, _, rh, _, _)) _ _ none => get_prefs rh acc
    | .Call (some (_, _, rh, _, _)) _ _ (some (_, p, _, _)) => get_prefs p (get_prefs rh acc)
    | .Loop _ body _ => get_prefs body acc
    | _ => acc := by
  intro p acc
  unfold get_prefs
  generalize hf : sizeOf p = f
  cases f with
  | zero => cases p <;> simp_all
  | succ f =>
    cases p <;> simp_all [get_prefs_fuel]
    case Call ret dest args handler =>
      rcases ret with _ | ⟨v, cuts, p, l1, l2⟩ <;>
        rcases handler with _ | ⟨v', q, l1', l2'⟩ <;> simp_all [get_prefs_fuel]
      all_goals rw [Aux.M12PartH.prefs_fuel_eq f (sizeOf p) p _ (by omega) (by omega)]
      all_goals apply Aux.M12PartH.prefs_fuel_eq <;> omega
    case Seq p q =>
      rw [Aux.M12PartH.prefs_fuel_eq f (sizeOf p) p _ (by omega) (by omega)]
      congr 1
      apply Aux.M12PartH.prefs_fuel_eq <;> omega
    case If c r ri p q =>
      rw [Aux.M12PartH.prefs_fuel_eq f (sizeOf p) p _ (by omega) (by omega)]
      congr 1
      apply Aux.M12PartH.prefs_fuel_eq <;> omega
    all_goals apply Aux.M12PartH.prefs_fuel_eq <;> omega

/- HOL4: !c prog acc. (get_forced (c:asm_config) (prog:wordLang$prog) acc = pmatch prog of
    Inst(Arith (AddCarry r1 r2 r3 r4)) => if (c.ISA = MIPS ∨ c.ISA = RISC_V) then
      (if r1=r3 then [] else [(r1,r3)]) ++ (if r1=r4 then [] else [(r1,r4)]) ++ acc else acc
    | Inst(Arith (AddOverflow r1 r2 r3 r4)) => if (c.ISA = MIPS ∨ c.ISA = RISC_V) then (if r1=r3 then [] else [(r1,r3)]) ++ acc else acc
    | Inst(Arith (SubOverflow r1 r2 r3 r4)) => if (c.ISA = MIPS ∨ c.ISA = RISC_V) then (if r1=r3 then [] else [(r1,r3)]) ++ acc else acc
    | Inst (Arith (IMul rd ra rb ro)) => (if rd = ro then [] else [(rd,ro)]) ++ acc
    | Inst (Arith (IDiv rq rr ra rb)) => (if rq = rr then [] else [(rq,rr)]) ++ (if c.ISA = x86_64 ∧ rb ≠ rr then [(rb,rr)] else []) ++ acc
    | Inst(Arith (LongMul r1 r2 r3 r4)) => if (c.ISA = ARMv7) then (if (r1=r2) then [] else [(r1,r2)]) ++ acc
      else if (c.ISA = ARMv8) \/ (c.ISA = RISC_V) \/ (c.ISA = Ag32) then
        (if r1=r3 then [] else [(r1,r3)]) ++ (if r1=r4 then [] else [(r1,r4)]) ++ acc else acc
    | Inst (FP (FPMovToReg r1 r2 d)) => (if isa_bits c = 32 ∧ r1 ≠ r2 then [(r1,r2)] else []) ++ acc
    | Inst (FP (FPMovFromReg d r1 r2)) => (if isa_bits c = 32 ∧ r1 ≠ r2 then [(r1,r2)] else []) ++ acc
    | MustTerminate s1 => get_forced c s1 acc
    | Seq s1 s2 => get_forced c s1 (get_forced c s2 acc)
    | If cmp num rimm e2 e3 => get_forced c e2 (get_forced c e3 acc)
    | Call (SOME (v,cutset,ret_handler,l1,l2)) dest args NONE => get_forced c ret_handler acc
    | Call (SOME (v,cutset,ret_handler,l1,l2)) dest args (SOME (_,prog,_,_)) => get_forced c prog (get_forced c ret_handler acc)
    | Loop names body exit_names => get_forced c body acc
    | _ => acc) -/
theorem get_forced_pmatch : ∀ (c : asm_config) (prog : wordLang.prog) acc, get_forced c prog acc =
    match prog with
    | .Inst (.Arith (.AddCarry r1 _ r3 r4)) =>
      if c.ISA = MIPS ∨ c.ISA = RISC_V then (if r1 = r3 then [] else [(r1, r3)]) ++ (if r1 = r4 then [] else [(r1, r4)]) ++ acc else acc
    | .Inst (.Arith (.AddOverflow r1 _ r3 _)) | .Inst (.Arith (.SubOverflow r1 _ r3 _)) =>
      if c.ISA = MIPS ∨ c.ISA = RISC_V then (if r1 = r3 then [] else [(r1, r3)]) ++ acc else acc
    | .Inst (.Arith (.IMul rd _ _ ro)) => (if rd = ro then [] else [(rd, ro)]) ++ acc
    | .Inst (.Arith (.IDiv rq rr _ rb)) => (if rq = rr then [] else [(rq, rr)]) ++ (if c.ISA = x86_64 ∧ rb ≠ rr then [(rb, rr)] else []) ++ acc
    | .Inst (.Arith (.LongMul r1 r2 r3 r4)) =>
      if c.ISA = ARMv7 then (if r1 = r2 then [] else [(r1, r2)]) ++ acc
      else if c.ISA = ARMv8 ∨ c.ISA = RISC_V ∨ c.ISA = Ag32 then
        (if r1 = r3 then [] else [(r1, r3)]) ++ (if r1 = r4 then [] else [(r1, r4)]) ++ acc else acc
    | .Inst (.FP (.FPMovToReg r1 r2 _)) | .Inst (.FP (.FPMovFromReg _ r1 r2)) =>
      (if isa_bits c = 32 ∧ r1 ≠ r2 then [(r1, r2)] else []) ++ acc
    | .MustTerminate s1 => get_forced c s1 acc
    | .Seq s1 s2 => get_forced c s1 (get_forced c s2 acc)
    | .If _ _ _ e2 e3 => get_forced c e2 (get_forced c e3 acc)
    | .Call (some (_, _, rh, _, _)) _ _ none => get_forced c rh acc
    | .Call (some (_, _, rh, _, _)) _ _ (some (_, p, _, _)) => get_forced c p (get_forced c rh acc)
    | .Loop _ body _ => get_forced c body acc
    | _ => acc := by
  intro c p acc
  unfold get_forced
  generalize hf : sizeOf p = f
  cases f with
  | zero => cases p <;> simp_all
  | succ f =>
    cases p <;> simp_all [get_forced_fuel]
    case Call ret dest args handler =>
      rcases ret with _ | ⟨v, cuts, p, l1, l2⟩ <;>
        rcases handler with _ | ⟨v', q, l1', l2'⟩ <;> simp_all [get_forced_fuel]
      all_goals rw [Aux.M12PartH.forced_fuel_eq f (sizeOf p) c p _ (by omega) (by omega)]
      all_goals apply Aux.M12PartH.forced_fuel_eq <;> omega
    case Inst i =>
      cases i <;> try rfl
      case Arith a => cases a <;> simp [or_assoc]
      case FP a => cases a <;> rfl
    case Seq p q =>
      rw [Aux.M12PartH.forced_fuel_eq f (sizeOf p) c p _ (by omega) (by omega)]
      congr 1
      apply Aux.M12PartH.forced_fuel_eq <;> omega
    case If cmp r ri p q =>
      rw [Aux.M12PartH.forced_fuel_eq f (sizeOf p) c p _ (by omega) (by omega)]
      congr 1
      apply Aux.M12PartH.forced_fuel_eq <;> omega
    all_goals apply Aux.M12PartH.forced_fuel_eq <;> omega

/- HOL4: total_colour col = (\x. 2 * x) o (sp_default col) -/
theorem total_colour_alt (col : HOL.num_map Nat) : total_colour col = (fun x => 2 * x) ∘ sp_default col := by
  funext x
  simp only [total_colour, Function.comp_def, sp_default]
  cases sptree.lookup x col with
  | some v => rfl
  | none =>
    simp only
    split
    · rename_i h
      unfold is_phy_var at h
      omega
    · simp

end word_alloc
