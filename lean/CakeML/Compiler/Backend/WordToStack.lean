import CakeML.Compiler.Backend.RegAlloc.Parmove
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Misc.Misc

open Classical
noncomputable section
namespace word_to_stack
open HOL asm wordLang stackLang backend_common misc parmove

structure config where
  bitmaps_length : Nat
  stack_frame_size : HOL.num_map Nat

instance : Nonempty config := ⟨{ bitmaps_length := 0, stack_frame_size := HOL.LN }⟩

def wReg1 (r : Nat) (kf : Nat × Nat × Nat) : List (Nat × Nat) × Nat := let r := r / 2; if r < kf.1 then ([],r) else ([(kf.1,kf.2.1-1-(r-kf.1))],kf.1)
def wReg2 (r : Nat) (kf : Nat × Nat × Nat) : List (Nat × Nat) × Nat := let r := r / 2; if r < kf.1 then ([],r) else ([(kf.1+1,kf.2.1-1-(r-kf.1))],kf.1+1)
def wRegWrite1 (g : Nat → stackLang.prog) (r : Nat) (kf : Nat × Nat × Nat) := let r := r / 2; if r < kf.1 then g r else stackLang.Seq (g kf.1) (stackLang.StackStore kf.1 (kf.2.1-1-(r-kf.1)))
def wRegWrite2 (g : Nat → stackLang.prog) (r : Nat) (kf : Nat × Nat × Nat) := let r := r / 2; if r < kf.1 then g r else stackLang.Seq (g (kf.1+1)) (stackLang.StackStore (kf.1+1) (kf.2.1-1-(r-kf.1)))
def wStackLoad : List (Nat × Nat) → stackLang.prog → stackLang.prog | [],x => x | (r,i)::ps,x => stackLang.Seq (stackLang.StackLoad r i) (wStackLoad ps x)
def wStackStore : List (Nat × Nat) → stackLang.prog → stackLang.prog | [],x => x | (r,i)::ps,x => stackLang.Seq (wStackStore ps x) (stackLang.StackStore r i)
def wMoveSingle : (Sum Nat Nat × Sum Nat Nat) → (Nat × Nat × Nat) → stackLang.prog
  | (.inl r1,.inl r2),_ => stackLang.Inst (.Arith (.Binop .Or r1 r2 (.Reg r2)))
  | (.inl r1,.inr r2),(k,f,_) => stackLang.StackLoad r1 (f-1-(r2-k))
  | (.inr r1,.inl r2),(k,f,_) => stackLang.StackStore r2 (f-1-(r1-k))
  | (.inr r1,.inr r2),(k,f,_) => stackLang.Seq (stackLang.StackLoad k (f-1-(r2-k))) (stackLang.StackStore k (f-1-(r1-k)))
def wMoveAux : List (Sum Nat Nat × Sum Nat Nat) → (Nat × Nat × Nat) → stackLang.prog | [],_ => .Skip | [x],kf => wMoveSingle x kf | x::xs,kf => .Seq (wMoveSingle x kf) (wMoveAux xs kf)
def format_var (k : Nat) : Option Nat → Sum Nat Nat | none => .inl (k+1) | some x => if x < k then .inl x else .inr x
def wMove (xs : List (Nat × Nat)) (kf : Nat × Nat × Nat) :=
  wMoveAux ((parmove (xs.map (fun p => (p.1 / 2,p.2 / 2)))).map (fun p => (format_var kf.1 p.1,format_var kf.1 p.2))) kf

def wInst (aw : arch_width) (i : asm.inst) (kf : Nat × Nat × Nat) : stackLang.prog :=
  match i with
  | .Const n c => wRegWrite1 (fun n => .Inst (.Const n c)) n kf
  | .Arith (.Binop bop n1 n2 (.Imm imm)) => let (l,n2') := wReg1 n2 kf; wStackLoad l (wRegWrite1 (fun n1' => .Inst (.Arith (.Binop bop n1' n2' (.Imm imm)))) n1 kf)
  | .Arith (.Binop bop n1 n2 (.Reg n3)) => let (l,n2') := wReg1 n2 kf; let (l',n3') := wReg2 n3 kf; wStackLoad (l++l') (wRegWrite1 (fun n1' => .Inst (.Arith (.Binop bop n1' n2' (.Reg n3')))) n1 kf)
  | .Arith (.Shift sh n1 n2 (.Imm imm)) => let (l,n2') := wReg1 n2 kf; wStackLoad l (wRegWrite1 (fun n1' => .Inst (.Arith (.Shift sh n1' n2' (.Imm imm)))) n1 kf)
  | .Arith (.Shift sh n1 n2 (.Reg n3)) => let (l,n2') := wReg1 n2 kf; let (l',n3') := wReg2 n3 kf; wStackLoad (l++l') (wRegWrite1 (fun n1' => .Inst (.Arith (.Shift sh n1' n2' (.Reg n3')))) n1 kf)
  | .Arith (.Div n1 n2 n3) => let (l,n2') := wReg1 n2 kf; let (l',n3') := wReg2 n3 kf; wStackLoad (l++l') (wRegWrite1 (fun n1' => .Inst (.Arith (.Div n1' n2' n3'))) n1 kf)
  | .Arith (.AddCarry n1 n2 n3 n4) => let (l,n2') := wReg1 n2 kf; let (l',n3') := wReg2 n3 kf; wStackLoad (l++l') (wRegWrite1 (fun n1' => .Inst (.Arith (.AddCarry n1' n2' n3' n4))) n1 kf)
  | .Arith (.AddOverflow n1 n2 n3 n4) => let (l,n2') := wReg1 n2 kf; let (l',n3') := wReg2 n3 kf; wStackLoad (l++l') (wRegWrite1 (fun n1' => .Inst (.Arith (.AddOverflow n1' n2' n3' n4))) n1 kf)
  | .Arith (.SubOverflow n1 n2 n3 n4) => let (l,n2') := wReg1 n2 kf; let (l',n3') := wReg2 n3 kf; wStackLoad (l++l') (wRegWrite1 (fun n1' => .Inst (.Arith (.SubOverflow n1' n2' n3' n4))) n1 kf)
  | .Arith (.IMul n1 n2 n3 n4) => let (l,n2') := wReg1 n2 kf; let (l',n3') := wReg2 n3 kf; wStackLoad (l++l') (wRegWrite1 (fun n1' => .Inst (.Arith (.IMul n1' n2' n3' n4))) n1 kf)
  | .Arith (.IDiv _ _ _ n4) => let (l,n4') := wReg1 n4 kf; wStackLoad l (.Inst (.Arith (.IDiv 0 3 0 n4')))
  | .Arith (.LongMul _ _ _ _) => .Inst (.Arith (.LongMul 3 0 0 2))
  | .Arith (.LongDiv _ _ _ _ n5) => let (l,n5') := wReg1 n5 kf; wStackLoad l (.Inst (.Arith (.LongDiv 0 3 3 0 n5')))
  | .Mem .Load n1 (.Addr n2 off) => let (l,n2') := wReg1 n2 kf; wStackLoad l (wRegWrite1 (fun n1' => .Inst (.Mem .Load n1' (.Addr n2' off))) n1 kf)
  | .Mem .Store n1 (.Addr n2 off) => let (l1,n2') := wReg1 n2 kf; let (l2,n1') := wReg2 n1 kf; wStackLoad (l1++l2) (.Inst (.Mem .Store n1' (.Addr n2' off)))
  | .Mem .Load8 n1 (.Addr n2 off) => let (l,n2') := wReg1 n2 kf; wStackLoad l (wRegWrite1 (fun n1' => .Inst (.Mem .Load8 n1' (.Addr n2' off))) n1 kf)
  | .Mem .Store8 n1 (.Addr n2 off) => let (l1,n2') := wReg1 n2 kf; let (l2,n1') := wReg2 n1 kf; wStackLoad (l1++l2) (.Inst (.Mem .Store8 n1' (.Addr n2' off)))
  | .Mem .Load32 n1 (.Addr n2 off) => let (l,n2') := wReg1 n2 kf; wStackLoad l (wRegWrite1 (fun n1' => .Inst (.Mem .Load32 n1' (.Addr n2' off))) n1 kf)
  | .Mem .Store32 n1 (.Addr n2 off) => let (l1,n2') := wReg1 n2 kf; let (l2,n1') := wReg2 n1 kf; wStackLoad (l1++l2) (.Inst (.Mem .Store32 n1' (.Addr n2' off)))
  | .FP (.FPLess r f1 f2) => wRegWrite1 (fun r' => .Inst (.FP (.FPLess r' f1 f2))) r kf
  | .FP (.FPLessEqual r f1 f2) => wRegWrite1 (fun r' => .Inst (.FP (.FPLessEqual r' f1 f2))) r kf
  | .FP (.FPEqual r f1 f2) => wRegWrite1 (fun r' => .Inst (.FP (.FPEqual r' f1 f2))) r kf
  | .FP (.FPMovToReg r1 r2 d) => if aw = .Arch64 then wRegWrite1 (fun r' => .Inst (.FP (.FPMovToReg r' 0 d))) r1 kf else wRegWrite2 (fun r2' => wRegWrite1 (fun r1' => .Inst (.FP (.FPMovToReg r1' r2' d))) r1 kf) r2 kf
  | .FP (.FPMovFromReg d r1 r2) => let (l,n1) := wReg1 r1 kf; let (l',n2) := if aw = .Arch64 then ([],0) else wReg2 r2 kf; wStackLoad (l++l') (.Inst (.FP (.FPMovFromReg d n1 n2)))
  | .FP f => .Inst (.FP f)
  | _ => .Inst .Skip
def wShareInst (op : memop) (v : Nat) (a : addr) (kf : Nat × Nat × Nat) : stackLang.prog :=
  match op,a with
  | .Load, .Addr ad off => let (l,n2) := wReg1 ad kf; wStackLoad l (wRegWrite1 (fun r => .ShMemOp .Load r (.Addr n2 off)) v kf)
  | .Load8, .Addr ad off => let (l,n2) := wReg1 ad kf; wStackLoad l (wRegWrite1 (fun r => .ShMemOp .Load8 r (.Addr n2 off)) v kf)
  | .Load16, .Addr ad off => let (l,n2) := wReg1 ad kf; wStackLoad l (wRegWrite1 (fun r => .ShMemOp .Load16 r (.Addr n2 off)) v kf)
  | .Load32, .Addr ad off => let (l,n2) := wReg1 ad kf; wStackLoad l (wRegWrite1 (fun r => .ShMemOp .Load32 r (.Addr n2 off)) v kf)
  | .Store, .Addr ad off => let (l1,n2) := wReg1 ad kf; let (l2,n1) := wReg2 v kf; wStackLoad (l1++l2) (.ShMemOp .Store n1 (.Addr n2 off))
  | .Store8, .Addr ad off => let (l1,n2) := wReg1 ad kf; let (l2,n1) := wReg2 v kf; wStackLoad (l1++l2) (.ShMemOp .Store8 n1 (.Addr n2 off))
  | .Store16, .Addr ad off => let (l1,n2) := wReg1 ad kf; let (l2,n1) := wReg2 v kf; wStackLoad (l1++l2) (.ShMemOp .Store16 n1 (.Addr n2 off))
  | .Store32, .Addr ad off => let (l1,n2) := wReg1 ad kf; let (l2,n1) := wReg2 v kf; wStackLoad (l1++l2) (.ShMemOp .Store32 n1 (.Addr n2 off))
def bits_to_word : List Bool → Nat | [] => 0 | true::xs => 2*bits_to_word xs+1 | false::xs => 2*bits_to_word xs
def word_list (xs : List Bool) (d : Nat) : List Nat :=
  let rec go (fuel : Nat) (ys : List Bool) := if fuel=0 then [bits_to_word ys] else if ys.length ≤ d ∨ d=0 then [bits_to_word ys] else bits_to_word (ys.take d ++ [true]) :: go (fuel-1) (ys.drop d)
  go (xs.length+1) xs
def write_bitmap (bits : Nat) (live : HOL.num_set) (k f' : Nat) : List Nat := word_list (HOL.GENLIST (fun x => if x ∈ (sptree.toAList live).map (fun p => f'-1-(p.1/2-k)) then true else false) f' ++ [true]) (bits-1)
def insert_bitmap (ws : List Nat) (data : misc.app_list Nat × Nat) := ((misc.app_list.Append data.1 (misc.app_list.List ws), data.2+ws.length),data.2)
def wLive (bits : Nat) (live : cutsets) (bitmaps : misc.app_list Nat × Nat) (kf : Nat × Nat × Nat) : stackLang.prog × (misc.app_list Nat × Nat) := if kf.2.1=0 then (.Skip,bitmaps) else let z := insert_bitmap (write_bitmap bits live.2 kf.1 kf.2.2) bitmaps; (.Seq (.Inst (.Const kf.1 (Int.ofNat (z.2+1)))) (.StackStore kf.1 0),z.1)
def SeqStackFree (n : Nat) (p : stackLang.prog) := if n=0 then p else .Seq (.StackFree n) p
def call_dest (dest : Option Nat) (args : List Nat) (kf : Nat × Nat × Nat) : stackLang.prog × Sum Nat Nat :=
  match dest with
  | some p => (.Skip,.inl p)
  | none => match args.getLast? with
    | none => (.Skip,.inl wordLang.raise_stub_location)
    | some x => let (l,r) := wReg2 x kf; (wStackLoad l .Skip,.inr r)
def stack_arg_count (dest : Sum Nat Nat) (arg_count k : Nat) := match dest with | .inl _ => arg_count-k | .inr _ => (arg_count-1)-k
def stack_free (dest : Sum Nat Nat) (arg_count : Nat) (kf : Nat × Nat × Nat) := kf.2.1-stack_arg_count dest arg_count kf.1
def stack_move : Nat → Nat → Nat → Nat → stackLang.prog → stackLang.prog | 0,_,_,_,p => p | n+1,start,offset,i,p => .Seq (stack_move n (start+1) offset i p) (.Seq (.StackLoad i (start+offset)) (.StackStore i start))
def StackArgs (dest : Sum Nat Nat) (arg_count : Nat) (kf : Nat × Nat × Nat) := stack_move (stack_arg_count dest arg_count kf.1) 0 kf.2.1 kf.1 (.StackAlloc (stack_arg_count dest arg_count kf.1))
def perf_rsp : Nat := 14
def perf_rbp : Nat := 15
def perf_call_prefix (l1 l2 k : Nat) : stackLang.prog :=
  stackLang.list_Seq [.LocValue k l1 l2, .Inst (.Mem .Store k (.Addr perf_rsp (-8))), .Inst (.Mem .Store perf_rbp (.Addr perf_rsp (-16))), .Inst (.Arith (.Binop .Sub perf_rsp perf_rsp (.Imm 16))), .Inst (.Arith (.Binop .Or perf_rbp perf_rsp (.Reg perf_rsp)))]
def perf_call_suffix : stackLang.prog :=
  stackLang.list_Seq [.Inst (.Mem .Load perf_rbp (.Addr perf_rsp 0)), .Inst (.Arith (.Binop .Add perf_rsp perf_rsp (.Imm 16)))]
def handler_slots (perf : Bool) := if perf then 5 else 3
def StackHandlerArgs (perf : Bool) (dest : Sum Nat Nat) (arg_count : Nat) (kf : Nat × Nat × Nat) := StackArgs dest arg_count (kf.1,kf.2.1+handler_slots perf,kf.2.2+handler_slots perf)
def PushHandler (perf : Bool) (l1 l2 : Nat) (kf : Nat × Nat × Nat) : stackLang.prog :=
  let k := kf.1
  let extra := if perf then stackLang.list_Seq [.Inst (.Arith (.Binop .Or k perf_rsp (.Reg perf_rsp))), .StackStore k 3, .Inst (.Arith (.Binop .Or k perf_rbp (.Reg perf_rbp))), .StackStore k 4] else .Skip
  stackLang.Seq (.StackAlloc (handler_slots perf))
    (stackLang.Seq (.Inst (.Const k 1))
      (stackLang.Seq (.StackStore k 0)
        (stackLang.Seq (.LocValue k l1 l2)
          (stackLang.Seq (.StackStore k 1)
            (stackLang.Seq (.Get k .Handler)
              (stackLang.Seq (.StackStore k 2)
                (stackLang.Seq extra
                  (stackLang.Seq (.StackGetSize k) (.Set .Handler k)))))))))
def PopHandler (perf : Bool) (kf : Nat × Nat × Nat) (p : stackLang.prog) : stackLang.prog :=
  .Seq (.StackLoad kf.1 2) (.Seq (.Set .Handler kf.1) (.Seq (.StackFree (handler_slots perf)) p))
def chunk_to_bits : List (Prop × Int) → Nat | [] => 1 | (b,_)::ws => let r := 2*chunk_to_bits ws; if b then r+1 else r
def chunk_to_bitmap (bits : Nat) (ws : List (Prop × Int)) := chunk_to_bits ws :: ws.map (fun p => HOL.Num (p.2 % (Int.ofNat (2^bits))))
def const_words_to_bitmap (bits : Nat) (ws : List (Prop × Int)) (ws_len : Nat) := if ws_len < bits-1 ∨ bits-1=0 then chunk_to_bitmap bits ws else chunk_to_bitmap bits (ws.take (bits-1)) ++ const_words_to_bitmap bits (ws.drop (bits-1)) (ws_len-(bits-1))
def num_stack_ret (k : Nat) (vs : List Nat) := vs.length+1-k
def skip_free (kf : Nat × Nat × Nat) (vs : List Nat) := kf.2.1-num_stack_ret kf.1 vs
def copy_ret_aux (k f : Nat) : Nat → stackLang.prog
  | 0 => .Skip
  | n+1 => stackLang.list_Seq [.StackLoad k n, .StackStore k (n+f), copy_ret_aux k f n]
def copy_ret (perf is_handle : Bool) (kf : Nat × Nat × Nat) (vs : List Nat) (kont : stackLang.prog) :=
  let n := num_stack_ret kf.1 vs
  if n = 0 then kont else .Seq (copy_ret_aux kf.1 (if is_handle then kf.2.1 + handler_slots perf else kf.2.1) n) (SeqStackFree n kont)

def comp (conf : asm.asm_config) (perf : Bool) : wordLang.prog → (misc.app_list Nat × Nat) → (Nat × Nat × Nat) → stackLang.prog × (misc.app_list Nat × Nat)
  | .Skip, bs, _ => (.Skip,bs)
  | .Move _ xs, bs, kf => (wMove xs kf,bs)
  | .Inst i, bs, kf => (wInst (asm.arch_wordsize conf.ISA) i kf,bs)
  | .Return v vs, bs, kf => let (xs,x) := wReg1 v kf; (wStackLoad xs (SeqStackFree (skip_free kf vs) (.Return x)),bs)
  | .Raise _, bs, _ => (.Call none (.inl wordLang.raise_stub_location) none,bs)
  | .OpCurrHeap b dst src, bs, kf => let (xs,src_r) := wReg1 src kf; (wStackLoad xs (wRegWrite1 (fun d => .OpCurrHeap b d src_r) dst kf),bs)
  | .Tick, bs, _ => (.Tick,bs)
  | .Break k, bs, _ => (.Break k,bs)
  | .Continue k, bs, _ => (.Continue k,bs)
  | .MustTerminate p, bs, kf => comp conf perf p bs kf
  | .Seq p1 p2, bs, kf => let (q1,bs1) := comp conf perf p1 bs kf; let (q2,bs2) := comp conf perf p2 bs1 kf; (.Seq q1 q2,bs2)
  | .If c r ri p1 p2, bs, kf =>
      let (x1,r') := wReg1 r kf
      let (q1,bs1) := comp conf perf p1 bs kf
      let (q2,bs2) := comp conf perf p2 bs1 kf
      match ri with
      | .Reg r0 => let (x2,n) := wReg2 r0 kf; (wStackLoad (x1++x2) (.If c r' (.Reg n) q1 q2),bs2)
      | .Imm i => if conf.valid_imm (.inr c) i then (wStackLoad x1 (.If c r' (.Imm i) q1 q2),bs2) else let r0 := kf.1+1; (.Seq (.Inst (.Const r0 i)) (wStackLoad x1 (.If c r' (.Reg r0) q1 q2)),bs2)
  | .Loop _ p _, bs, kf => let (q,bs1) := comp conf perf p bs kf; (.Loop q,bs1)
  | .Assign _ _, bs, _ => (.Skip,bs)
  | .Store _ _, bs, _ => (.Skip,bs)
  | .Set name e, bs, kf => if name = .BitmapBase then (.Skip,bs) else match e with | .Var n => let (x,r) := wReg1 n kf; (wStackLoad x (.Set name r),bs) | _ => (.Skip,bs)
  | .Get n name, bs, kf => (wRegWrite1 (fun r => .Get r name) n kf,bs)
  | .Call ret dest args handler, bs, kf =>
      let (q0,dest') := call_dest dest args kf
      match ret with
      | none => (.Seq q0 (SeqStackFree (stack_free dest' args.length kf) (.Call none dest' none)),bs)
      | some (vs,live,ret_code,l1,l2) =>
          let (q1,bs1) := wLive (asm.isa_bits conf) live bs kf
          let (q2,bs2) := comp conf perf ret_code bs1 kf
          let pre := if perf then perf_call_prefix l1 l2 kf.1 else .Skip
          let suf := if perf then perf_call_suffix else .Skip
          match handler with
          | none => let q3 := .Seq suf (copy_ret perf false kf vs q2); (.Seq q0 (.Seq q1 (.Seq (StackArgs dest' (args.length+1) kf) (.Seq pre (.Call (some (q3,0,l1,l2)) dest' none)))),bs2)
          | some (_,handle_code,h1,h2) =>
              let q3 := .Seq suf (copy_ret perf true kf vs (PopHandler perf kf q2))
              let (q4,bs3) := comp conf perf handle_code bs2 kf
              let cp := .Call (some (q3,0,l1,l2)) dest' (some (q4,h1,h2))
              let q := .Seq (PushHandler perf h1 h2 kf) (.Seq (StackHandlerArgs perf dest' (args.length+1) kf) (.Seq pre cp))
              (.Seq q0 (.Seq q1 q),bs3)
  | .Alloc _ live, bs, kf => let (q,bs1) := wLive (asm.isa_bits conf) live bs kf; (.Seq q (.Alloc 1),bs1)
  | .StoreConsts _ _ _ _ ws, bs, kf => let z := insert_bitmap (const_words_to_bitmap (asm.isa_bits conf) ws ws.length) bs; (.Seq (.Inst (.Const 1 (Int.ofNat z.2))) (.StoreConsts kf.1 (kf.1+1) (some wordLang.store_consts_stub_location)),z.1)
  | .LocValue r l, bs, kf => (wRegWrite1 (fun r' => .LocValue r' l 0) r kf,bs)
  | .Install r1 r2 r3 r4 r5 _, bs, kf => let (l4,r4') := wReg1 r4 kf; let (l5,r5') := wReg2 r5 kf; (wStackLoad (l4++l5) (.Install (r1/2) (r2/2) (r3/2) r4' r5' 0),bs)
  | .DataBufferWrite r1 r2, bs, kf => let (l1,r1') := wReg1 r1 kf; let (l2,r2') := wReg2 r2 kf; (wStackLoad (l1++l2) (.DataBufferWrite r1' r2'),bs)
  | .FFI ffi r1 r2 r3 r4 _, bs, _ => (.FFI ffi (r1/2) (r2/2) (r3/2) (r4/2) 0,bs)
  | .ShareInst op v e, bs, kf => match wordLang.exp_to_addr e with | none => (.Skip,bs) | some a => (wShareInst op v a kf,bs)
  | .PtrEq dst v1 v2 tw fw, bs, kf => let (l1,r1) := wReg1 v1 kf; let (l2,r2) := wReg2 v2 kf; (wStackLoad (l1++l2) (wRegWrite1 (fun d => .If .Equal r1 (.Reg r2) (.Inst (.Const d tw)) (.Inst (.Const d fw))) dst kf),bs)
termination_by p => sizeOf p
decreasing_by all_goals simp_wf <;> omega

def raise_stub (perf : Bool) (k : Nat) : stackLang.prog :=
  .Seq (.Get k .Handler) (.Seq (.StackSetSize k) (.Seq (if perf then stackLang.list_Seq [.StackLoad k 3, .Inst (.Arith (.Binop .Or perf_rsp k (.Reg k))), .StackLoad k 4, .Inst (.Arith (.Binop .Or perf_rbp k (.Reg k)))] else .Skip) (.Seq (.StackLoad k 2) (.Seq (.Set .Handler k) (.Seq (.StackLoad k 1) (.Seq (.StackFree (handler_slots perf)) (.Raise k)))))))
def store_consts_stub (k : Nat) : stackLang.prog := .Seq (.StoreConsts k (k+1) none) (.Return 0)
def compile_prog (asm_conf : asm.asm_config) (perf : Bool) (p : wordLang.prog) (arg_count reg_count : Nat) (bitmaps : misc.app_list Nat × Nat) : stackLang.prog × Nat × (misc.app_list Nat × Nat) :=
  let stack_arg_count := arg_count - reg_count
  let stack_var_count := max ((wordLang.max_var (asm.isa_bits asm_conf) p / 2 + 1) - reg_count) stack_arg_count
  let f := if stack_var_count = 0 then 0 else stack_var_count + 1
  let (q,bs) := comp asm_conf perf p bitmaps (reg_count,f,stack_var_count)
  (.Seq (.StackAlloc (f-stack_arg_count)) q, f, bs)
def compile_word_to_stack (asm_conf : asm.asm_config) (perf : Bool) (k : Nat) : List (Nat × Nat × wordLang.prog × metadata) → (misc.app_list Nat × Nat) → List (Nat × stackLang.prog × metadata) × List Nat × (misc.app_list Nat × Nat)
  | [], bitmaps => ([],[],bitmaps)
  | (i,n,p,md)::ps, bitmaps => let (q,f,bs) := compile_prog asm_conf perf p n k bitmaps; let (qs,fs,bs') := compile_word_to_stack asm_conf perf k ps bs; ((i,q,md)::qs,f::fs,bs')
def compile (asm_conf : asm.asm_config) (perf : Bool) (progs : List (Nat × Nat × wordLang.prog × metadata)) : List Nat × config × List Nat × List (Nat × stackLang.prog × metadata) :=
  let k := asm_conf.reg_count - (5 + asm_conf.avoid_regs.length)
  let init := if perf then (misc.app_list.List [16],1) else (misc.app_list.List [4],1)
  let (qs,fs,bs) := compile_word_to_stack asm_conf perf k progs init
  let sfs := sptree.fromAList ((qs.zip fs).map (fun p => (p.1.1,p.2)))
  (misc.append bs.1, config.mk bs.2 sfs,
    0 :: fs,
    (wordLang.raise_stub_location,raise_stub perf k,metadata.Metadata (mlstring.mlit "_Raise") [.Stub]) ::
    (wordLang.store_consts_stub_location,store_consts_stub k,metadata.Metadata (mlstring.mlit "_StoreConsts") [.Stub]) :: qs)
def stub_names (_ : Unit) : List (Nat × mlstring.mlstring) := [(wordLang.raise_stub_location, mlstring.mlit "_Raise"),(wordLang.store_consts_stub_location,mlstring.mlit "_StoreConsts")]

end word_to_stack
