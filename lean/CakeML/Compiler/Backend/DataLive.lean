import CakeML.Compiler.Backend.DataLang
import CakeML.Prelude.PatternMatches

open Classical
noncomputable section
namespace data_live
open HOL dataLang

/- HOL4:
  (is_pure (FFI _) = F) /\
  (is_pure (IntOp Add) = F) /\ (* TODO: these would be pure if space usage were not tracked *)
  (is_pure (IntOp Sub) = F) /\ (* which could be a switch in the semantics *)
  (is_pure (IntOp Mult) = F) /\
  (is_pure (IntOp Div) = F) /\
  (is_pure (IntOp Mod) = F) /\
  (is_pure (IntOp Less) = F) /\ (* TODO: are these really impure? *)
  (is_pure (IntOp LessEq) = F) /\
  (is_pure (WordOp (WordOpw W64 _)) = F) /\
  (is_pure (WordOp (WordShift W64 _ _)) = F) /\
  (is_pure (WordOp (WordShiftVar W64 _)) = F) /\
  (is_pure (WordOp WordFromInt) = F) /\
  (is_pure (WordOp WordToInt) = F) /\
  (is_pure (WordOp (WordFromWord b)) = F) /\
  (is_pure (WordOp (FP_uop _)) = F) /\
  (is_pure (WordOp (FP_bop _)) = F) /\
  (is_pure (WordOp (FP_top _)) = F) /\
  (is_pure (BlockOp (Build _)) = F) /\
  (is_pure (BlockOp (Cons _)) = F) /\
  (is_pure (BlockOp (ConsExtend _)) = F) /\
  (is_pure (BlockOp (FromList _)) = F) /\
  (is_pure (BlockOp ListAppend) = F) /\
  (is_pure (BlockOp Equal) = F) /\
  (is_pure (BlockOp PolyCompare) = F) /\
  (is_pure (BlockOp PtrEqual) = F) /\
  (is_pure (GlobOp (SetGlobal _)) = F) /\
  (is_pure (GlobOp SetGlobalsPtr) = F) /\
  (is_pure (MemOp Ref) = F) /\
  (is_pure (MemOp (RefByte _)) = F) /\
  (is_pure (MemOp RefArray) = F) /\
  (is_pure (MemOp Update) = F) /\
  (is_pure (MemOp (MutCons _ _)) = F) /\
  (is_pure (MemOp UpdateCons) = F) /\
  (is_pure (MemOp FinaliseCons) = F) /\
  (is_pure (MemOp UpdateByte) = F) /\
  (is_pure (MemOp UpdateBit) = F) /\
  (is_pure (MemOp FromListByte) = F) /\
  (is_pure (MemOp (CopyWord _)) = F) /\
  (is_pure (MemOp (CopyByte _)) = F) /\
  (is_pure (MemOp XorByte) = F) /\
  (is_pure (MemOp ConfigGC) = F) /\
  (is_pure Install = F) /\
  (is_pure (ThunkOp _) = F) /\
  (is_pure _ = T)
-/
def is_pure : closLang.op → Prop
  | .FFI _ => False
  | .IntOp .Add | .IntOp .Sub | .IntOp .Mult | .IntOp .Div | .IntOp .Mod
  | .IntOp .Less | .IntOp .LessEq => False
  | .WordOp (.WordOpw .W64 _) | .WordOp (.WordShift .W64 _ _)
  | .WordOp (.WordShiftVar .W64 _) | .WordOp .WordFromInt | .WordOp .WordToInt
  | .WordOp (.WordFromWord _) | .WordOp (.FP_uop _) | .WordOp (.FP_bop _)
  | .WordOp (.FP_top _) => False
  | .BlockOp (.Build _) | .BlockOp (.Cons _) | .BlockOp (.ConsExtend _)
  | .BlockOp (.FromList _) | .BlockOp .ListAppend | .BlockOp .Equal
  | .BlockOp .PolyCompare | .BlockOp .PtrEqual => False
  | .GlobOp (.SetGlobal _) | .GlobOp .SetGlobalsPtr => False
  | .MemOp .Ref | .MemOp (.RefByte _) | .MemOp .RefArray | .MemOp .Update
  | .MemOp (.MutCons _ _) | .MemOp .UpdateCons | .MemOp .FinaliseCons
  | .MemOp .UpdateByte | .MemOp .UpdateBit | .MemOp .FromListByte
  | .MemOp (.CopyWord _) | .MemOp (.CopyByte _) | .MemOp .XorByte
  | .MemOp .ConfigGC => False
  | .Install | .ThunkOp _ => False
  | _ => True

/- HOL4:
  (compile Skip live = (Skip,live)) /\
  (compile (Return ns) live = (Return ns, list_insert ns LN)) /\
  (compile (Raise n) live = (Raise n, insert n () LN)) /\
  (compile (Move n1 n2) live =
    (Move n1 n2, insert n2 () (delete n1 live))) /\
  (compile (Seq c1 c2) live =
     let (d2,l2) = compile c2 live in
     let (d1,l1) = compile c1 l2 in
       (Seq d1 d2, l1)) /\
  (compile Tick live = (Tick,live)) /\
  (compile (MakeSpace k names) live =
     let l1 = inter names live in (MakeSpace k l1,l1)) /\
  (compile (Assign v op vs NONE) live =
     if IS_NONE (lookup v live) /\ is_pure op then (Skip,live) else
       let l1 = list_insert vs (delete v live) in
         (Assign v op vs NONE,l1)) /\
  (compile (Assign v op vs (SOME names)) live =
     let l1 = inter names (delete v live) in
       (Assign v op vs (SOME l1),list_insert vs l1)) /\
  (compile (If n c2 c3) live =
     let (d3,l3) = compile c3 live in
     let (d2,l2) = compile c2 live in
       (If n d2 d3, insert n () (union l2 l3))) /\
  (compile (Force NONE loc src) live =
     (Force NONE loc src,insert src () LN)) /\
  (compile (Force (SOME (n,names)) loc src) live =
     let l1 = inter names (delete n live) in
     let l2 = insert src () l1 in
       (Force (SOME (n,l1)) loc src,l2)) /\
  (compile (Call NONE dest vs handler) live =
     (Call NONE dest vs handler,list_to_num_set vs)) /\
  (compile (Call (SOME (ns,names)) dest vs NONE) live =
     let l1 = inter names (list_delete ns live) in
     let l2 = list_insert vs l1 in
       (Call (SOME (ns,l1)) dest vs NONE,l2)) /\
  (compile (Call (SOME (ns,names)) dest vs (SOME (v,c))) live =
     let (d,l3) = compile c live in
     let l0 = union (list_delete ns live) (delete v l3) in
     let l1 = inter names l0 in
     let l2 = list_insert vs l1 in
       (Call (SOME (ns,l1)) dest vs (SOME (v,d)),l2))
-/
def compile : prog → num_set → prog × num_set
  | .Skip, live => (.Skip, live)
  | .Return ns, _ => (.Return ns, sptree.list_insert ns LN)
  | .Raise n, _ => (.Raise n, sptree.insert n () LN)
  | .Move n1 n2, live => (.Move n1 n2, sptree.insert n2 () (sptree.delete n1 live))
  | .Seq c1 c2, live =>
      let (d2, l2) := compile c2 live
      let (d1, l1) := compile c1 l2
      (.Seq d1 d2, l1)
  | .Tick, live => (.Tick, live)
  | .MakeSpace k names, live =>
      let l1 := sptree.inter names live
      (.MakeSpace k l1, l1)
  | .Assign v op vs none, live =>
      if IS_NONE (sptree.lookup v live) ∧ is_pure op then (.Skip, live)
      else
        let l1 := sptree.list_insert vs (sptree.delete v live)
        (.Assign v op vs none, l1)
  | .Assign v op vs (some names), live =>
      let l1 := sptree.inter names (sptree.delete v live)
      (.Assign v op vs (some l1), sptree.list_insert vs l1)
  | .If n c2 c3, live =>
      let (d3, l3) := compile c3 live
      let (d2, l2) := compile c2 live
      (.If n d2 d3, sptree.insert n () (sptree.union l2 l3))
  | .Force none loc src, _ =>
      (.Force none loc src, sptree.insert src () LN)
  | .Force (some (n, names)) loc src, live =>
      let l1 := sptree.inter names (sptree.delete n live)
      let l2 := sptree.insert src () l1
      (.Force (some (n, l1)) loc src, l2)
  | .Call none dest vs handler, _ =>
      (.Call none dest vs handler, sptree.list_to_num_set vs)
  | .Call (some (ns, names)) dest vs none, live =>
      let l1 := sptree.inter names (backend_common.list_delete ns live)
      let l2 := sptree.list_insert vs l1
      (.Call (some (ns, l1)) dest vs none, l2)
  | .Call (some (ns, names)) dest vs (some (v, c)), live =>
      let (d, l3) := compile c live
      let l0 := sptree.union (backend_common.list_delete ns live) (sptree.delete v l3)
      let l1 := sptree.inter names l0
      let l2 := sptree.list_insert vs l1
      (.Call (some (ns, l1)) dest vs (some (v, d)), l2)

end data_live

namespace Aux.M16PartZC
open HOL

theorem skipRow {α β : Type} (x : β) (pat : α → β) (rs : List (β → Option Prop)) :
    PMATCH x (PMATCH_ROW pat (fun _ => True) (fun _ => False) :: rs) =
      ((¬ ∃ y, pat y = x) ∧ PMATCH x rs) := by
  simp only [PMATCH, PMATCH_ROW, option_some, PMATCH_ROW_COND, and_true]
  split <;> simp_all

theorem defaultRow {β : Type} (x : β) :
    PMATCH x [PMATCH_ROW (fun y => y) (fun _ => True) (fun _ => True)] = True := by
  simp [PMATCH, PMATCH_ROW, option_some, PMATCH_ROW_COND]

end Aux.M16PartZC

/-! ## More theorems of the script -/

namespace data_live
open Classical
open HOL
open ast (W64 shift thunk_op word_size)
open backend_common (opw)
open closLang (BlockOp Build ConfigGC Cons ConsExtend CopyByte CopyWord FFI FP_bop FP_top FP_uop FinaliseCons FromList FromListByte GlobOp Install IntOp LessEq ListAppend MemOp Mult MutCons PolyCompare PtrEqual Ref RefArray RefByte SetGlobal SetGlobalsPtr ThunkOp Update UpdateBit UpdateByte UpdateCons WordFromInt WordFromWord WordOp WordOpw WordShift WordShiftVar WordToInt XorByte block_op const_part glob_op int_op mem_op op word_op)
open fpSem (fp_bop fp_top fp_uop)
open mlstring (mlstring)

/- HOL4: ∀op.
    is_pure op ⇔
    PMATCH op
      [PMATCH_ROW (λ_0. FFI _0) (λ_0. T) (λ_0. F); PMATCH_ROW (λ_0. GlobOp (SetGlobal _0)) (λ_0. T) (λ_0. F);
       PMATCH_ROW (λ_. GlobOp SetGlobalsPtr) (λ_. T) (λ_. F);
       PMATCH_ROW (λ_0. WordOp (WordOpw W64 _0)) (λ_0. T) (λ_0. F);
       PMATCH_ROW (λ(_0,_1). WordOp (WordShift W64 _0 _1)) (λ(_0,_1). T) (λ(_0,_1). F);
       PMATCH_ROW (λ_0. WordOp (WordShiftVar W64 _0)) (λ_0. T) (λ_0. F);
       PMATCH_ROW (λ_. WordOp WordFromInt) (λ_. T) (λ_. F); PMATCH_ROW (λ_. WordOp WordToInt) (λ_. T) (λ_. F);
       PMATCH_ROW (λb. WordOp (WordFromWord b)) (λb. T) (λb. F); PMATCH_ROW (λ_0. WordOp (FP_uop _0)) (λ_0. T) (λ_0. F);
       PMATCH_ROW (λ_0. WordOp (FP_bop _0)) (λ_0. T) (λ_0. F); PMATCH_ROW (λ_0. WordOp (FP_top _0)) (λ_0. T) (λ_0. F);
       PMATCH_ROW (λ_0. BlockOp (Build _0)) (λ_0. T) (λ_0. F); PMATCH_ROW (λ_0. BlockOp (Cons _0)) (λ_0. T) (λ_0. F);
       PMATCH_ROW (λ_0. BlockOp (ConsExtend _0)) (λ_0. T) (λ_0. F);
       PMATCH_ROW (λ_0. BlockOp (FromList _0)) (λ_0. T) (λ_0. F); PMATCH_ROW (λ_. BlockOp ListAppend) (λ_. T) (λ_. F);
       PMATCH_ROW (λ_. BlockOp Equal) (λ_. T) (λ_. F); PMATCH_ROW (λ_. BlockOp PolyCompare) (λ_. T) (λ_. F);
       PMATCH_ROW (λ_. BlockOp PtrEqual) (λ_. T) (λ_. F); PMATCH_ROW (λ_. MemOp Ref) (λ_. T) (λ_. F);
       PMATCH_ROW (λ_0. MemOp (RefByte _0)) (λ_0. T) (λ_0. F); PMATCH_ROW (λ_. MemOp RefArray) (λ_. T) (λ_. F);
       PMATCH_ROW (λ_. MemOp Update) (λ_. T) (λ_. F);
       PMATCH_ROW (λ(_0,_1). MemOp (MutCons _0 _1)) (λ(_0,_1). T) (λ(_0,_1). F);
       PMATCH_ROW (λ_. MemOp UpdateCons) (λ_. T) (λ_. F); PMATCH_ROW (λ_. MemOp FinaliseCons) (λ_. T) (λ_. F);
       PMATCH_ROW (λ_. MemOp UpdateByte) (λ_. T) (λ_. F); PMATCH_ROW (λ_. MemOp UpdateBit) (λ_. T) (λ_. F);
       PMATCH_ROW (λ_. MemOp FromListByte) (λ_. T) (λ_. F); PMATCH_ROW (λ_0. MemOp (CopyWord _0)) (λ_0. T) (λ_0. F);
       PMATCH_ROW (λ_0. MemOp (CopyByte _0)) (λ_0. T) (λ_0. F); PMATCH_ROW (λ_. MemOp XorByte) (λ_. T) (λ_. F);
       PMATCH_ROW (λ_. IntOp Add) (λ_. T) (λ_. F); PMATCH_ROW (λ_. IntOp Sub) (λ_. T) (λ_. F);
       PMATCH_ROW (λ_. IntOp Mult) (λ_. T) (λ_. F); PMATCH_ROW (λ_. IntOp Div) (λ_. T) (λ_. F);
       PMATCH_ROW (λ_. IntOp Mod) (λ_. T) (λ_. F); PMATCH_ROW (λ_. IntOp Less) (λ_. T) (λ_. F);
       PMATCH_ROW (λ_. IntOp LessEq) (λ_. T) (λ_. F); PMATCH_ROW (λ_. Install) (λ_. T) (λ_. F);
       PMATCH_ROW (λ_. MemOp ConfigGC) (λ_. T) (λ_. F); PMATCH_ROW (λ_0. ThunkOp _0) (λ_0. T) (λ_0. F);
       PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. T)] -/
theorem is_pure_pmatch (op : closLang.op) :
    is_pure op =
      PMATCH op
        [PMATCH_ROW (fun (_0 : mlstring) => FFI _0) (fun (_0 : mlstring) => True) fun (_0 : mlstring) => False,
          PMATCH_ROW (fun (_0 : Nat) => GlobOp (SetGlobal _0)) (fun (_0 : Nat) => True) fun (_0 : Nat) => False,
          PMATCH_ROW (fun (_ : Unit) => GlobOp SetGlobalsPtr) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_0 : opw) => WordOp (WordOpw W64 _0)) (fun (_0 : opw) => True) fun (_0 : opw) => False,
          PMATCH_ROW (fun (_0, _1) => WordOp (WordShift W64 _0 _1) : shift × Nat → closLang.op) (fun (_, _) => True)
            fun (_, _) => False,
          PMATCH_ROW (fun (_0 : shift) => WordOp (WordShiftVar W64 _0)) (fun (_0 : shift) => True) fun (_0 : shift) =>
            False,
          PMATCH_ROW (fun (_ : Unit) => WordOp WordFromInt) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => WordOp WordToInt) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (b : Prop) => WordOp (WordFromWord b)) (fun (b : Prop) => True) fun (b : Prop) => False,
          PMATCH_ROW (fun (_0 : fp_uop) => WordOp (FP_uop _0)) (fun (_0 : fp_uop) => True) fun (_0 : fp_uop) => False,
          PMATCH_ROW (fun (_0 : fp_bop) => WordOp (FP_bop _0)) (fun (_0 : fp_bop) => True) fun (_0 : fp_bop) => False,
          PMATCH_ROW (fun (_0 : fp_top) => WordOp (FP_top _0)) (fun (_0 : fp_top) => True) fun (_0 : fp_top) => False,
          PMATCH_ROW (fun (_0 : List const_part) => BlockOp (Build _0)) (fun (_0 : List const_part) => True)
            fun (_0 : List const_part) => False,
          PMATCH_ROW (fun (_0 : Nat) => BlockOp (Cons _0)) (fun (_0 : Nat) => True) fun (_0 : Nat) => False,
          PMATCH_ROW (fun (_0 : Nat) => BlockOp (ConsExtend _0)) (fun (_0 : Nat) => True) fun (_0 : Nat) => False,
          PMATCH_ROW (fun (_0 : Nat) => BlockOp (FromList _0)) (fun (_0 : Nat) => True) fun (_0 : Nat) => False,
          PMATCH_ROW (fun (_ : Unit) => BlockOp ListAppend) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => BlockOp closLang.Equal) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => BlockOp PolyCompare) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => BlockOp PtrEqual) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => MemOp Ref) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_0 : Prop) => MemOp (RefByte _0)) (fun (_0 : Prop) => True) fun (_0 : Prop) => False,
          PMATCH_ROW (fun (_ : Unit) => MemOp RefArray) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => MemOp Update) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_0, _1) => MemOp (MutCons _0 _1) : Nat × Nat → closLang.op) (fun (_, _) => True) fun (_, _) =>
            False,
          PMATCH_ROW (fun (_ : Unit) => MemOp UpdateCons) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => MemOp FinaliseCons) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => MemOp UpdateByte) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => MemOp UpdateBit) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => MemOp FromListByte) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_0 : Prop) => MemOp (CopyWord _0)) (fun (_0 : Prop) => True) fun (_0 : Prop) => False,
          PMATCH_ROW (fun (_0 : Prop) => MemOp (CopyByte _0)) (fun (_0 : Prop) => True) fun (_0 : Prop) => False,
          PMATCH_ROW (fun (_ : Unit) => MemOp XorByte) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => IntOp int_op.Add) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => IntOp int_op.Sub) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => IntOp Mult) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => IntOp int_op.Div) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => IntOp int_op.Mod) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => IntOp closLang.Less) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => IntOp LessEq) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => Install) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_ : Unit) => MemOp ConfigGC) (fun (_ : Unit) => True) fun (_ : Unit) => False,
          PMATCH_ROW (fun (_0 : thunk_op) => ThunkOp _0) (fun (_0 : thunk_op) => True) fun (_0 : thunk_op) => False,
          PMATCH_ROW (fun (_0 : closLang.op) => _0) (fun (_0 : closLang.op) => True) fun (_0 : closLang.op) => True] := by
  set_option maxHeartbeats 2000000 in
    simp only [Aux.M16PartZC.skipRow, Aux.M16PartZC.defaultRow]
    cases op <;> simp [is_pure, Prod.exists]
    all_goals
      rename_i o
      cases o <;> simp
    all_goals
      first | cases ‹word_size› <;> simp | exact ⟨_, Iff.rfl⟩

end data_live
