import CakeML.Prelude.M22Library
import CakeML.Prelude.M16Library
import CakeML.Compiler.Encoders.Ag32.Ag32Target
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.RegAlloc.RegAlloc
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.WordAlloc
import CakeML.Compiler.Backend.WordInst
import CakeML.Compiler.Backend.WordSimp
import CakeML.Compiler.Backend.WordToStack

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace backend_ag32
open HOL
open ag32_target (ag32_enc)
open asm (Addr Ag32 Arith Binop Imm Load Load16 Load32 Load8 Mem Reg Shift Store Store16 Store32 Store8 addr arch_width arch_width_bits arch_wordsize architecture arith asm binop cmp fp inst int_offset_ok memop reg_imm)
open ast (shift)
open backend_common (metadata)
open ffi (ffiname)
open labLang (Asm LabAsm Label Section asm_or_shmem asm_with_lab line sec)
open lab_to_target (get_jump_offset lab_inst)
open misc (app_list)
open mlstring (mlstring)
open reg_alloc (clash_tree)
open stackLang (BitmapBase StackAlloc store_name)
open wordLang (Move MustTerminate Op PtrEq Raise ShareInst Var exp exp_to_addr max_var raise_stub_location store_consts_stub_location)
open word_alloc (get_clash_tree oracle_colour_ok)
open word_inst (flatten_exp is_Lookup_CurrHeap pull_exp)
open word_simp (int_unsigned)
open word_to_stack (PopHandler PushHandler SeqStackFree StackArgs StackHandlerArgs call_dest const_words_to_bitmap copy_ret insert_bitmap perf_call_prefix perf_call_suffix skip_free stack_free wInst wLive wMove wReg1 wReg2 wRegWrite1 wShareInst wStackLoad)

/- HOL4: comp_ag32 perf v bs kf =
  case v of
    Skip => (Skip,bs)
  | Move v0 xs => (wMove xs kf,bs)
  | Inst i => (wInst (arch_wordsize Ag32) i kf,bs)
  | Assign v26 v27 => (Skip,bs)
  | Get n name => (wRegWrite1 (λr. Get r name) n kf,bs)
  | Set BitmapBase v23 => (Skip,bs)
  | Set v22 (Const v9) => (Skip,bs)
  | Set v22 (Var n) => (let (x1,r') = wReg1 n kf in (wStackLoad x1 (Set v22 r'),bs))
  | Set v22 (Lookup v11) => (Skip,bs)
  | Set v22 (Load v12) => (Skip,bs)
  | Set v22 (Op v13 v14) => (Skip,bs)
  | Set v22 (Shift v15 v16 v17) => (Skip,bs)
  | Store v32 v33 => (Skip,bs)
  | MustTerminate p1 => comp_ag32 perf p1 bs kf
  | Call ret dest args handler =>
    (let
       (q0,dest') = call_dest dest args kf
     in
       case ret of
         NONE => (Seq q0 (SeqStackFree (stack_free dest' (LENGTH args) kf) (Call NONE dest' NONE)),bs)
       | SOME (vs,live,ret_code,l1,l2) =>
         (let
            (q1,bs') = wLive (arch_width_bits (arch_wordsize Ag32)) live bs kf;
            (q2,bs'') = comp_ag32 perf ret_code bs' kf;
            pre = if perf then perf_call_prefix l1 l2 (FST kf) else Skip;
            suf = if perf then perf_call_suffix else Skip
          in
            case handler of
              NONE =>
                (let
                   q3 = Seq suf (copy_ret perf F kf vs q2)
                 in
                   (Seq q0
                      (Seq q1
                         (Seq (StackArgs dest' (LENGTH args + 1) kf) (Seq pre (Call (SOME (q3,0,l1,l2)) dest' NONE)))),
                    bs''))
            | SOME (handle_var,handle_code,h1,h2) =>
              (let
                 q3 = Seq suf (copy_ret perf T kf vs (PopHandler perf kf q2));
                 (q4,bs'³') = comp_ag32 perf handle_code bs'' kf
               in
                 (Seq q0
                    (Seq q1
                       (Seq (PushHandler perf h1 h2 kf)
                          (Seq (StackHandlerArgs perf dest' (LENGTH args + 1) kf)
                             (Seq pre (Call (SOME (q3,0,l1,l2)) dest' (SOME (q4,h1,h2))))))),bs'³'))))
  | Seq p1' p2 => (let (q1,bs') = comp_ag32 perf p1' bs kf; (q2,bs'') = comp_ag32 perf p2 bs' kf in (Seq q1 q2,bs''))
  | If cmp r ri p1'' p2' =>
    (let
       (x1,r') = wReg1 r kf;
       (q1,bs') = comp_ag32 perf p1'' bs kf;
       (q2,bs'') = comp_ag32 perf p2' bs' kf
     in
       case ri of
         Reg r => (let (x2,n) = wReg2 r kf in (wStackLoad (x1 ++ x2) (If cmp r' (Reg n) q1 q2),bs''))
       | Imm i =>
         if -32 ≤ i ∧ i < 32 then (wStackLoad x1 (If cmp r' (Imm i) q1 q2),bs'')
         else (let r = FST kf + 1 in (Seq (const_inst r i) (wStackLoad x1 (If cmp r' (Reg r) q1 q2)),bs'')))
  | Loop v3 p1'³' v4 => (let (q1,bs') = comp_ag32 perf p1'³' bs kf in (Loop q1,bs'))
  | Alloc r' live => (let (q1,bs) = wLive (arch_width_bits (arch_wordsize Ag32)) live bs kf in (Seq q1 (Alloc 1),bs))
  | StoreConsts a b' c d ws =>
    (let
       (new_bs,i) = insert_bitmap (const_words_to_bitmap (arch_width_bits (arch_wordsize Ag32)) ws (LENGTH ws)) bs
     in
       (Seq (const_inst 1 (&i)) (StoreConsts (FST kf) (FST kf + 1) (SOME store_consts_stub_location)),new_bs))
  | Raise v => (Call NONE (INL raise_stub_location) NONE,bs)
  | Return v1 vs => (let (xs,x) = wReg1 v1 kf in (wStackLoad xs (SeqStackFree (skip_free kf vs) (Return x)),bs))
  | Break k => (Break k,bs)
  | Continue k' => (Continue k',bs)
  | Tick => (Tick,bs)
  | OpCurrHeap b dst src =>
    (let (xs,src_r) = wReg1 src kf in (wStackLoad xs (wRegWrite1 (λdst_r. OpCurrHeap b dst_r src_r) dst kf),bs))
  | LocValue r'' l1 => (wRegWrite1 (λr. LocValue r l1 0) r'' kf,bs)
  | Install r1 r2 r3 r4 r5 live' =>
    (let
       (l4,r4) = wReg1 r4 kf;
       (l5,r5) = wReg2 r5 kf
     in
       (wStackLoad (l4 ++ l5) (Install (r1 DIV 2) (r2 DIV 2) (r3 DIV 2) r4 r5 0),bs))
  | DataBufferWrite r1' r2' =>
    (let (l1,r1) = wReg1 r1' kf; (l2,r2) = wReg2 r2' kf in (wStackLoad (l1 ++ l2) (DataBufferWrite r1 r2),bs))
  | FFI i' r1'' r2'' r3' r4' live'' => (FFI i' (r1'' DIV 2) (r2'' DIV 2) (r3' DIV 2) (r4' DIV 2) 0,bs)
  | ShareInst op v' exp => (case exp_to_addr exp of NONE => (Skip,bs) | SOME addr => (wShareInst op v' addr kf,bs))
  | PtrEq dst' v1' v2 tw fw =>
    (let
       (l1,r1) = wReg1 v1' kf;
       (l2,r2) = wReg2 v2 kf
     in
       (wStackLoad (l1 ++ l2)
          (wRegWrite1 (λdst_r. If Equal r1 (Reg r2) (const_inst dst_r tw) (const_inst dst_r fw)) dst' kf),bs)) -/
def comp_ag32 : Prop → wordLang.prog → app_list Nat × Nat → Nat × Nat × Nat → stackLang.prog × app_list Nat × Nat
  | perf, v, bs, kf =>
    match v with
    | .Move _ xs => (wMove xs kf, bs)
    | .Inst i => (wInst (arch_wordsize Ag32) i kf, bs)
    | .Get n name => (wRegWrite1 (fun r => stackLang.Get r name) n kf, bs)
    | .Set v22 v23 =>
      (if v22 = BitmapBase then (stackLang.Skip, bs)
      else
        match v23 with
        | .Var n =>
          let (x1, r') := wReg1 n kf;
          (wStackLoad x1 (stackLang.Set v22 r'), bs)
        | _ => (stackLang.Skip, bs))
    | .MustTerminate p1 => comp_ag32 perf p1 bs kf
    | .Call ret dest args handler =>
      (let (q0, dest') := call_dest dest args kf;
      match ret with
      | none => (stackLang.Seq q0 (SeqStackFree (stack_free dest' (LENGTH args) kf) (stackLang.Call none dest' none)), bs)
      | some v1 =>
        match v1 with
        | (vs, v5) =>
          match v5 with
          | (live, v7) =>
            match v7 with
            | (ret_code, v9) =>
              match v9 with
              | (l1, l2) =>
                let (q1, bs') := wLive (arch_width_bits (arch_wordsize Ag32)) live bs kf;
                let (q2, bs'') := comp_ag32 perf ret_code bs' kf;
                let pre := if perf then perf_call_prefix l1 l2 (Prod.fst kf) else stackLang.Skip;
                let suf := if perf then perf_call_suffix else stackLang.Skip;
                match handler with
                | none =>
                  let q3 := stackLang.Seq suf (copy_ret (decide perf) (decide False) kf vs q2);
                  (stackLang.Seq q0
                      (stackLang.Seq q1
                        (stackLang.Seq (StackArgs dest' (LENGTH args + 1) kf)
                          (stackLang.Seq pre (stackLang.Call (some (q3, 0, l1, l2)) dest' none)))),
                    bs'')
                | some v =>
                  match v with
                  | (_, v2) =>
                    match v2 with
                    | (handle_code, v4) =>
                      match v4 with
                      | (h1, h2) =>
                        let q3 :=
                          stackLang.Seq suf (copy_ret (decide perf) (decide True) kf vs (PopHandler (decide perf) kf q2));
                        let (q4, bs''') := comp_ag32 perf handle_code bs'' kf;
                        (stackLang.Seq q0
                            (stackLang.Seq q1
                              (stackLang.Seq (PushHandler (decide perf) h1 h2 kf)
                                (stackLang.Seq (StackHandlerArgs (decide perf) dest' (LENGTH args + 1) kf)
                                  (stackLang.Seq pre
                                    (stackLang.Call (some (q3, 0, l1, l2)) dest' (some (q4, h1, h2))))))),
                          bs'''))
    | .Seq p1' p2 =>
      let (q1, bs') := comp_ag32 perf p1' bs kf;
      let (q2, bs'') := comp_ag32 perf p2 bs' kf;
      (stackLang.Seq q1 q2, bs'')
    | .If cmp r ri p1'' p2' =>
      (let (x1, r') := wReg1 r kf;
      let (q1, bs') := comp_ag32 perf p1'' bs kf;
      let (q2, bs'') := comp_ag32 perf p2' bs' kf;
      match ri with
      | .Reg r =>
        let (x2, n) := wReg2 r kf;
        (wStackLoad (APPEND x1 x2) (stackLang.If cmp r' (Reg n) q1 q2), bs'')
      | .Imm i =>
        if -int_of_num 32 ≤ i ∧ i < int_of_num 32 then (wStackLoad x1 (stackLang.If cmp r' (Imm i) q1 q2), bs'')
        else
          let r := Prod.fst kf + 1;
          (stackLang.Seq (stackLang.Inst (asm.Const r i)) (wStackLoad x1 (stackLang.If cmp r' (Reg r) q1 q2)), bs''))
    | .Loop _ p1''' _ =>
      let (q1, bs') := comp_ag32 perf p1''' bs kf;
      (stackLang.Loop q1, bs')
    | .Alloc _ live =>
      let (q1, bs) := wLive (arch_width_bits (arch_wordsize Ag32)) live bs kf;
      (stackLang.Seq q1 (stackLang.Alloc 1), bs)
    | .StoreConsts _ _ _ _ ws =>
      let (new_bs, i) := insert_bitmap (const_words_to_bitmap (arch_width_bits (arch_wordsize Ag32)) ws (LENGTH ws)) bs;
      (stackLang.Seq (stackLang.Inst (asm.Const 1 (int_of_num i)))
          (stackLang.StoreConsts (Prod.fst kf) (Prod.fst kf + 1) (some store_consts_stub_location)),
        new_bs)
    | .Raise _ => (stackLang.Call none (Sum.inl raise_stub_location) none, bs)
    | .Return v1 vs =>
      let (xs, x) := wReg1 v1 kf;
      (wStackLoad xs (SeqStackFree (skip_free kf vs) (stackLang.Return x)), bs)
    | .Break k => (stackLang.Break k, bs)
    | .Continue k' => (stackLang.Continue k', bs)
    | .Tick => (stackLang.Tick, bs)
    | .OpCurrHeap b dst src =>
      let (xs, src_r) := wReg1 src kf;
      (wStackLoad xs (wRegWrite1 (fun dst_r => stackLang.OpCurrHeap b dst_r src_r) dst kf), bs)
    | .LocValue r'' l1 => (wRegWrite1 (fun r => stackLang.LocValue r l1 0) r'' kf, bs)
    | .Install r1 r2 r3 r4 r5 _ =>
      let (l4, r4) := wReg1 r4 kf;
      let (l5, r5) := wReg2 r5 kf;
      (wStackLoad (APPEND l4 l5) (stackLang.Install (r1 / 2) (r2 / 2) (r3 / 2) r4 r5 0), bs)
    | .DataBufferWrite r1' r2' =>
      let (l1, r1) := wReg1 r1' kf;
      let (l2, r2) := wReg2 r2' kf;
      (wStackLoad (APPEND l1 l2) (stackLang.DataBufferWrite r1 r2), bs)
    | .FFI i' r1'' r2'' r3' r4' _ => (stackLang.FFI i' (r1'' / 2) (r2'' / 2) (r3' / 2) (r4' / 2) 0, bs)
    | .ShareInst op v' exp =>
      (match exp_to_addr exp with
      | none => (stackLang.Skip, bs)
      | some addr => (wShareInst op v' addr kf, bs))
    | .PtrEq dst' v1' v2 tw fw =>
      let (l1, r1) := wReg1 v1' kf;
      let (l2, r2) := wReg2 v2 kf;
      (wStackLoad (APPEND l1 l2)
          (wRegWrite1
            (fun dst_r =>
              stackLang.If asm.Equal r1 (Reg r2) (stackLang.Inst (asm.Const dst_r tw))
                (stackLang.Inst (asm.Const dst_r fw)))
            dst' kf),
        bs)
    | _ => (stackLang.Skip, bs)
  decreasing_by all_goals decreasing_tactic

/- HOL4: compile_prog_ag32 perf prog arg_count reg_count bitmaps =
  (let
     stack_arg_count = arg_count − reg_count;
     stack_var_count = MAX (max_var (arch_width_bits (arch_wordsize Ag32)) prog DIV 2 + 1 − reg_count) stack_arg_count;
     f = if stack_var_count = 0 then 0 else stack_var_count + 1;
     (q1,bitmaps) = comp_ag32 perf prog bitmaps (reg_count,f,stack_var_count)
   in
     (Seq (StackAlloc (f − stack_arg_count)) q1,f,bitmaps)) -/
def compile_prog_ag32 (perf : Prop) (prog : wordLang.prog) (arg_count : Nat) (reg_count : Nat) (bitmaps : app_list Nat × Nat) : stackLang.prog × Nat × app_list Nat × Nat :=
  let stack_arg_count := arg_count - reg_count;
  let stack_var_count := MAX (max_var (arch_width_bits (arch_wordsize Ag32)) prog / 2 + 1 - reg_count) stack_arg_count;
  let f := if stack_var_count = 0 then 0 else stack_var_count + 1;
  let (q1, bitmaps) := comp_ag32 perf prog bitmaps (reg_count, f, stack_var_count);
  (stackLang.Seq (StackAlloc (f - stack_arg_count)) q1, f, bitmaps)

/- HOL4: enc_lines_again_ag32 labs ffis pos' v0 v =
  case v0 of
    [] => (case v of (acc,ok) => (REVERSE acc,pos',ok))
  | Label k1 k2 l::xs =>
    (case v of (acc',ok') => enc_lines_again_ag32 labs ffis (pos' + l) xs (Label k1 k2 l::acc',ok'))
  | Asm x1 x2 l'::xs =>
    (case v of (acc'',ok'') => enc_lines_again_ag32 labs ffis (pos' + l') xs (Asm x1 x2 l'::acc'',ok''))
  | LabAsm a w bytes l''::xs =>
    case v of
      (acc'³',ok'³') =>
        (let
           w1 = get_jump_offset a ffis labs pos'
         in
           if w = w1 then enc_lines_again_ag32 labs ffis (pos' + l'') xs (LabAsm a w1 bytes l''::acc'³',ok'³')
           else
             (let
                bs = ag32_enc (lab_inst w1 a);
                l1 = MAX (LENGTH bs) l''
              in
                enc_lines_again_ag32 labs ffis (pos' + l1) xs (LabAsm a w1 bs l1::acc'³',ok'³' ∧ l1 = l''))) -/
def enc_lines_again_ag32 (labs : spt (spt Nat)) (ffis : List ffiname) (pos' : Nat) (v0 : List line) (v : List line × Prop) : List line × Nat × Prop :=
  match v0 with
  | [] =>
    (match v with
    | (acc, ok) => (REVERSE acc, pos', ok))
  | v2 :: xs =>
    match v2 with
    | .Label k1 k2 l =>
      (match v with
      | (acc', ok') => enc_lines_again_ag32 labs ffis (pos' + l) xs (Label k1 k2 l :: acc', ok'))
    | .Asm x1 x2 l' =>
      (match v with
      | (acc'', ok'') => enc_lines_again_ag32 labs ffis (pos' + l') xs (Asm x1 x2 l' :: acc'', ok''))
    | .LabAsm a w bytes l'' =>
      match v with
      | (acc''', ok''') =>
        let w1 := get_jump_offset a ffis labs pos';
        if w = w1 then enc_lines_again_ag32 labs ffis (pos' + l'') xs (LabAsm a w1 bytes l'' :: acc''', ok''')
        else
          let bs := ag32_enc (lab_inst w1 a);
          let l1 := MAX (LENGTH bs) l'';
          enc_lines_again_ag32 labs ffis (pos' + l1) xs (LabAsm a w1 bs l1 :: acc''', ok''' ∧ l1 = l'')

/- HOL4: enc_secs_again_ag32 pos' labs ffis v =
  case v of
    [] => ([],T)
  | Section s lines md::rest =>
    (let
       (lines1,pos1,ok) = enc_lines_again_ag32 labs ffis pos' lines ([],T);
       (rest1,ok1) = enc_secs_again_ag32 pos1 labs ffis rest
     in
       (Section s lines1 md::rest1,ok ∧ ok1)) -/
def enc_secs_again_ag32 (pos' : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (v : List sec) : List sec × Prop :=
  match v with
  | [] => ([], True)
  | v :: rest =>
    match v with
    | .Section s lines md =>
      let (lines1, (pos1, ok)) := enc_lines_again_ag32 labs ffis pos' lines ([], True);
      let (rest1, ok1) := enc_secs_again_ag32 pos1 labs ffis rest;
      (Section s lines1 md :: rest1, ok ∧ ok1)

/- HOL4: inst_select_exp_ag32 bits tar temp v =
  case v of
    Const w => Inst (Const tar w)
  | Var v => Move0 [(tar,v)]
  | Lookup store_name => Get tar store_name
  | Load exp =>
    (case exp of
       Const v9 => (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Var v10 => (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Lookup v11 =>
       (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Load v12 => (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Op Add [] => (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Op Add [exp'] =>
       (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Op Add [exp'; Const w] =>
       if int_offset_ok (-8388607,8388607) w then
         (let prog = inst_select_exp_ag32 bits temp temp exp' in Seq prog (Inst (Mem Load tar (Addr temp w))))
       else (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Op Add (exp'::Const w::v46::v47) =>
       (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Op Add (exp'::Var v36::v25) =>
       (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Op Add (exp'::Lookup v37::v25) =>
       (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Op Add (exp'::Load v38::v25) =>
       (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Op Add (exp'::Op v39 v40::v25) =>
       (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Op Add (exp'::Shift v41 v42 v43::v25) =>
       (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Op Sub v14 =>
       (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Op And v14 =>
       (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Op Or v14 => (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Op Xor v14 =>
       (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))
     | Shift v15 v16 v17 =>
       (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0)))))
  | Op op [] => Skip
  | Op op [e1] => Skip
  | Op op [e1; e2] =>
    if is_Lookup_CurrHeap e2 then (let p1 = inst_select_exp_ag32 bits temp temp e1 in Seq p1 (OpCurrHeap op tar temp))
    else if is_Lookup_CurrHeap e1 ∧ op ≠ Sub then
      (let p2 = inst_select_exp_ag32 bits temp temp e2 in Seq p2 (OpCurrHeap op tar temp))
    else
      (let
         p1 = inst_select_exp_ag32 bits temp temp e1
       in
         case e2 of
           Const w =>
             if -8388607 ≤ w ∧ w < 8388607 then Seq p1 (Inst (Arith (Binop op tar temp (Imm w))))
             else if op = Add ∧ w ≤ 8388607 ∧ -w < 8388607 then Seq p1 (Inst (Arith (Binop Sub tar temp (Imm (-w)))))
             else
               (let
                  p2 = Inst (Const (temp + 1) w)
                in
                  Seq p1 (Seq p2 (Inst (Arith (Binop op tar temp (Reg (temp + 1)))))))
         | Var v10 =>
           (let
              p2 = inst_select_exp_ag32 bits (temp + 1) (temp + 1) e2
            in
              Seq p1 (Seq p2 (Inst (Arith (Binop op tar temp (Reg (temp + 1)))))))
         | Lookup v11 =>
           (let
              p2 = inst_select_exp_ag32 bits (temp + 1) (temp + 1) e2
            in
              Seq p1 (Seq p2 (Inst (Arith (Binop op tar temp (Reg (temp + 1)))))))
         | Load v12 =>
           (let
              p2 = inst_select_exp_ag32 bits (temp + 1) (temp + 1) e2
            in
              Seq p1 (Seq p2 (Inst (Arith (Binop op tar temp (Reg (temp + 1)))))))
         | Op v13 v14 =>
           (let
              p2 = inst_select_exp_ag32 bits (temp + 1) (temp + 1) e2
            in
              Seq p1 (Seq p2 (Inst (Arith (Binop op tar temp (Reg (temp + 1)))))))
         | Shift v15 v16 v17 =>
           (let
              p2 = inst_select_exp_ag32 bits (temp + 1) (temp + 1) e2
            in
              Seq p1 (Seq p2 (Inst (Arith (Binop op tar temp (Reg (temp + 1))))))))
  | Op op (e1::e2::v60::v61) => Skip
  | Shift sh exp' e1' =>
    case e1' of
      Const shift_len =>
        (let
           n = Num (int_unsigned bits shift_len)
         in
           if n < bits then
             (let
                prog = inst_select_exp_ag32 bits temp temp exp'
              in
                if n = 0 then Seq prog (Move0 [(tar,temp)]) else Seq prog (Inst (Arith (Shift sh tar temp (Imm (&n))))))
           else Inst (Const tar 0))
    | Var v10 =>
      (let
         p = inst_select_exp_ag32 bits temp temp exp';
         p1 = inst_select_exp_ag32 bits (temp + 1) (temp + 1) e1'
       in
         Seq p (Seq p1 (Inst (Arith (Shift sh tar temp (Reg (temp + 1)))))))
    | Lookup v11 =>
      (let
         p = inst_select_exp_ag32 bits temp temp exp';
         p1 = inst_select_exp_ag32 bits (temp + 1) (temp + 1) e1'
       in
         Seq p (Seq p1 (Inst (Arith (Shift sh tar temp (Reg (temp + 1)))))))
    | Load v12 =>
      (let
         p = inst_select_exp_ag32 bits temp temp exp';
         p1 = inst_select_exp_ag32 bits (temp + 1) (temp + 1) e1'
       in
         Seq p (Seq p1 (Inst (Arith (Shift sh tar temp (Reg (temp + 1)))))))
    | Op v13 v14 =>
      (let
         p = inst_select_exp_ag32 bits temp temp exp';
         p1 = inst_select_exp_ag32 bits (temp + 1) (temp + 1) e1'
       in
         Seq p (Seq p1 (Inst (Arith (Shift sh tar temp (Reg (temp + 1)))))))
    | Shift v15 v16 v17 =>
      (let
         p = inst_select_exp_ag32 bits temp temp exp';
         p1 = inst_select_exp_ag32 bits (temp + 1) (temp + 1) e1'
       in
         Seq p (Seq p1 (Inst (Arith (Shift sh tar temp (Reg (temp + 1))))))) -/
def inst_select_exp_ag32 : Nat → Nat → Nat → exp → wordLang.prog
  | bits, tar, temp, v =>
    match hm : v with
    | .Const w => wordLang.Inst (asm.Const tar w)
    | .Var v => Move 0 [(tar, v)]
    | .Lookup store_name => wordLang.Get tar store_name
    | .Load exp =>
      (match hm : exp with
      | .Op v13 v14 =>
        (match hm : v13 with
        | .Add =>
          (match hm : v14 with
          | [] =>
            let prog := inst_select_exp_ag32 bits temp temp exp;
            wordLang.Seq prog (wordLang.Inst (Mem Load tar (Addr temp (int_of_num 0))))
          | exp' :: v21 =>
            match hm : v21 with
            | [] =>
              let prog := inst_select_exp_ag32 bits temp temp exp;
              wordLang.Seq prog (wordLang.Inst (Mem Load tar (Addr temp (int_of_num 0))))
            | v24 :: v25 =>
              match hm : v24 with
              | .Const w =>
                (match hm : v25 with
                | [] =>
                  if int_offset_ok (-int_of_num 8388607, int_of_num 8388607) w then
                    let prog := inst_select_exp_ag32 bits temp temp exp';
                    wordLang.Seq prog (wordLang.Inst (Mem Load tar (Addr temp w)))
                  else
                    let prog := inst_select_exp_ag32 bits temp temp exp;
                    wordLang.Seq prog (wordLang.Inst (Mem Load tar (Addr temp (int_of_num 0))))
                | _ :: _ =>
                  let prog := inst_select_exp_ag32 bits temp temp exp;
                  wordLang.Seq prog (wordLang.Inst (Mem Load tar (Addr temp (int_of_num 0)))))
              | _ =>
                let prog := inst_select_exp_ag32 bits temp temp exp;
                wordLang.Seq prog (wordLang.Inst (Mem Load tar (Addr temp (int_of_num 0)))))
        | _ =>
          let prog := inst_select_exp_ag32 bits temp temp exp;
          wordLang.Seq prog (wordLang.Inst (Mem Load tar (Addr temp (int_of_num 0)))))
      | _ =>
        let prog := inst_select_exp_ag32 bits temp temp exp;
        wordLang.Seq prog (wordLang.Inst (Mem Load tar (Addr temp (int_of_num 0)))))
    | .Op op v6 =>
      (match hm : v6 with
      | [] => wordLang.Skip
      | e1 :: v20 =>
        match hm : v20 with
        | [] => wordLang.Skip
        | e2 :: v23 =>
          match hm : v23 with
          | [] =>
            (if is_Lookup_CurrHeap e2 then
              let p1 := inst_select_exp_ag32 bits temp temp e1;
              wordLang.Seq p1 (wordLang.OpCurrHeap op tar temp)
            else
              if is_Lookup_CurrHeap e1 ∧ ¬op = asm.Sub then
                let p2 := inst_select_exp_ag32 bits temp temp e2;
                wordLang.Seq p2 (wordLang.OpCurrHeap op tar temp)
              else
                let p1 := inst_select_exp_ag32 bits temp temp e1;
                match hm : e2 with
                | .Const w =>
                  if -int_of_num 8388607 ≤ w ∧ w < int_of_num 8388607 then
                    wordLang.Seq p1 (wordLang.Inst (Arith (Binop op tar temp (Imm w))))
                  else
                    if op = asm.Add ∧ w ≤ int_of_num 8388607 ∧ -w < int_of_num 8388607 then
                      wordLang.Seq p1 (wordLang.Inst (Arith (Binop asm.Sub tar temp (Imm (-w)))))
                    else
                      let p2 := wordLang.Inst (asm.Const (temp + (1 : Nat)) w);
                      wordLang.Seq p1
                        (wordLang.Seq p2 (wordLang.Inst (Arith (Binop op tar temp (Reg (temp + (1 : Nat)))))))
                | _ =>
                  let p2 := inst_select_exp_ag32 bits (temp + (1 : Nat)) (temp + (1 : Nat)) e2;
                  wordLang.Seq p1 (wordLang.Seq p2 (wordLang.Inst (Arith (Binop op tar temp (Reg (temp + (1 : Nat))))))))
          | _ :: _ => wordLang.Skip)
    | .Shift sh exp' e1' =>
      match hm : e1' with
      | .Const shift_len =>
        let n := Num (int_unsigned bits shift_len);
        if n < bits then
          let prog := inst_select_exp_ag32 bits temp temp exp';
          if n = 0 then wordLang.Seq prog (Move 0 [(tar, temp)])
          else wordLang.Seq prog (wordLang.Inst (Arith (Shift sh tar temp (Imm (int_of_num n)))))
        else wordLang.Inst (asm.Const tar (int_of_num 0))
      | _ =>
        let p := inst_select_exp_ag32 bits temp temp exp';
        let p1 := inst_select_exp_ag32 bits (temp + (1 : Nat)) (temp + (1 : Nat)) e1';
        wordLang.Seq p (wordLang.Seq p1 (wordLang.Inst (Arith (Shift sh tar temp (Reg (temp + (1 : Nat)))))))
  termination_by _ _ _ x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: ¬fp_reg_ok_ag32 d -/
def fp_reg_ok_ag32 (d : Nat) : Prop := False

/- HOL4: reg_ok_ag32 r ⇔ r < 64 ∧ r ≠ 63 -/
def reg_ok_ag32 (r : Nat) : Prop := r < 64 ∧ ¬r = 63

/- HOL4: fp_ok_ag32 v ⇔
  case v of
    FPLess r d1 d2 => reg_ok_ag32 r ∧ fp_reg_ok_ag32 d1 ∧ fp_reg_ok_ag32 d2
  | FPLessEqual r' d1' d2' => reg_ok_ag32 r' ∧ fp_reg_ok_ag32 d1' ∧ fp_reg_ok_ag32 d2'
  | FPEqual r'' d1'' d2'' => reg_ok_ag32 r'' ∧ fp_reg_ok_ag32 d1'' ∧ fp_reg_ok_ag32 d2''
  | FPAbs d1'³' d2'³' => fp_reg_ok_ag32 d1'³' ∧ fp_reg_ok_ag32 d2'³'
  | FPNeg d1'⁴' d2'⁴' => fp_reg_ok_ag32 d1'⁴' ∧ fp_reg_ok_ag32 d2'⁴'
  | FPSqrt d1'⁵' d2'⁵' => fp_reg_ok_ag32 d1'⁵' ∧ fp_reg_ok_ag32 d2'⁵'
  | FPAdd d1'⁶' d2'⁶' d3 => fp_reg_ok_ag32 d1'⁶' ∧ fp_reg_ok_ag32 d2'⁶' ∧ fp_reg_ok_ag32 d3
  | FPSub d1'⁷' d2'⁷' d3' => fp_reg_ok_ag32 d1'⁷' ∧ fp_reg_ok_ag32 d2'⁷' ∧ fp_reg_ok_ag32 d3'
  | FPMul d1'⁸' d2'⁸' d3'' => fp_reg_ok_ag32 d1'⁸' ∧ fp_reg_ok_ag32 d2'⁸' ∧ fp_reg_ok_ag32 d3''
  | FPDiv d1'⁹' d2'⁹' d3'³' => fp_reg_ok_ag32 d1'⁹' ∧ fp_reg_ok_ag32 d2'⁹' ∧ fp_reg_ok_ag32 d3'³'
  | FPFma d1'¹⁰' d2'¹⁰' d3'⁴' => F
  | FPMov d1'¹¹' d2'¹¹' => fp_reg_ok_ag32 d1'¹¹' ∧ fp_reg_ok_ag32 d2'¹¹'
  | FPMovToReg r1 r2 d =>
    reg_ok_ag32 r1 ∧ (arch_width_bits (arch_wordsize Ag32) = 32 ⇒ r1 ≠ r2 ∧ reg_ok_ag32 r2) ∧ fp_reg_ok_ag32 d
  | FPMovFromReg d' r1' r2' =>
    reg_ok_ag32 r1' ∧ (arch_width_bits (arch_wordsize Ag32) = 32 ⇒ r1' ≠ r2' ∧ reg_ok_ag32 r2') ∧ fp_reg_ok_ag32 d'
  | FPToInt r'³' d'' => fp_reg_ok_ag32 r'³' ∧ fp_reg_ok_ag32 d''
  | FPFromInt d'³' r'⁴' => fp_reg_ok_ag32 r'⁴' ∧ fp_reg_ok_ag32 d'³' -/
def fp_ok_ag32 (v : fp) : Prop :=
  match v with
  | .FPLess r d1 d2 => reg_ok_ag32 r ∧ fp_reg_ok_ag32 d1 ∧ fp_reg_ok_ag32 d2
  | .FPLessEqual r' d1' d2' => reg_ok_ag32 r' ∧ fp_reg_ok_ag32 d1' ∧ fp_reg_ok_ag32 d2'
  | .FPEqual r'' d1'' d2'' => reg_ok_ag32 r'' ∧ fp_reg_ok_ag32 d1'' ∧ fp_reg_ok_ag32 d2''
  | .FPAbs d1''' d2''' => fp_reg_ok_ag32 d1''' ∧ fp_reg_ok_ag32 d2'''
  | .FPNeg d1'''' d2'''' => fp_reg_ok_ag32 d1'''' ∧ fp_reg_ok_ag32 d2''''
  | .FPSqrt d1''''' d2''''' => fp_reg_ok_ag32 d1''''' ∧ fp_reg_ok_ag32 d2'''''
  | .FPAdd d1'''''' d2'''''' d3 => fp_reg_ok_ag32 d1'''''' ∧ fp_reg_ok_ag32 d2'''''' ∧ fp_reg_ok_ag32 d3
  | .FPSub d1''''''' d2''''''' d3' => fp_reg_ok_ag32 d1''''''' ∧ fp_reg_ok_ag32 d2''''''' ∧ fp_reg_ok_ag32 d3'
  | .FPMul d1'''''''' d2'''''''' d3'' => fp_reg_ok_ag32 d1'''''''' ∧ fp_reg_ok_ag32 d2'''''''' ∧ fp_reg_ok_ag32 d3''
  | .FPDiv d1''''''''' d2''''''''' d3''' =>
    fp_reg_ok_ag32 d1''''''''' ∧ fp_reg_ok_ag32 d2''''''''' ∧ fp_reg_ok_ag32 d3'''
  | .FPFma _ _ _ => False
  | .FPMov d1''''''''''' d2''''''''''' => fp_reg_ok_ag32 d1''''''''''' ∧ fp_reg_ok_ag32 d2'''''''''''
  | .FPMovToReg r1 r2 d =>
    reg_ok_ag32 r1 ∧ (arch_width_bits (arch_wordsize Ag32) = 32 → ¬r1 = r2 ∧ reg_ok_ag32 r2) ∧ fp_reg_ok_ag32 d
  | .FPMovFromReg d' r1' r2' =>
    reg_ok_ag32 r1' ∧ (arch_width_bits (arch_wordsize Ag32) = 32 → ¬r1' = r2' ∧ reg_ok_ag32 r2') ∧ fp_reg_ok_ag32 d'
  | .FPToInt r''' d'' => fp_reg_ok_ag32 r''' ∧ fp_reg_ok_ag32 d''
  | .FPFromInt d''' r'''' => fp_reg_ok_ag32 r'''' ∧ fp_reg_ok_ag32 d'''

/- HOL4: get_forced_ag32 v acc =
  case v of
    Skip => acc
  | Move v17 v18 => acc
  | Inst Skip => acc
  | Inst (Const v7 v8) => acc
  | Inst (Arith (Binop v54 v55 v56 v57)) => acc
  | Inst (Arith (Shift v58 v59 v60 v61)) => acc
  | Inst (Arith (Div v62 v63 v64)) => acc
  | Inst (Arith (LongMul r1'³' r2'³' r3'³' r4'³')) =>
    (if r1'³' = r3'³' then [] else [(r1'³',r3'³')]) ++ (if r1'³' = r4'³' then [] else [(r1'³',r4'³')]) ++ acc
  | Inst (Arith (LongDiv v69 v70 v71 v72 v73)) => acc
  | Inst (Arith (AddCarry r1 r2 r3 r4)) => acc
  | Inst (Arith (AddOverflow r1' r2' r3' r4')) => acc
  | Inst (Arith (SubOverflow r1'' r2'' r3'' r4'')) => acc
  | Inst (Arith (IMul rd ra rb ro)) => (if rd = ro then [] else [(rd,ro)]) ++ acc
  | Inst (Arith (IDiv rq rr ra' rb')) => (if rq = rr then [] else [(rq,rr)]) ++ acc
  | Inst (Mem v10 v11 v12) => acc
  | Inst (FP (FPLess v136 v137 v138)) => acc
  | Inst (FP (FPLessEqual v139 v140 v141)) => acc
  | Inst (FP (FPEqual v142 v143 v144)) => acc
  | Inst (FP (FPAbs v145 v146)) => acc
  | Inst (FP (FPNeg v147 v148)) => acc
  | Inst (FP (FPSqrt v149 v150)) => acc
  | Inst (FP (FPAdd v151 v152 v153)) => acc
  | Inst (FP (FPSub v154 v155 v156)) => acc
  | Inst (FP (FPMul v157 v158 v159)) => acc
  | Inst (FP (FPDiv v160 v161 v162)) => acc
  | Inst (FP (FPFma v163 v164 v165)) => acc
  | Inst (FP (FPMov v166 v167)) => acc
  | Inst (FP (FPMovToReg r1'⁴' r2'⁴' d)) =>
    (if arch_width_bits (arch_wordsize Ag32) = 32 ∧ r1'⁴' ≠ r2'⁴' then [(r1'⁴',r2'⁴')] else []) ++ acc
  | Inst (FP (FPMovFromReg d' r1'⁵' r2'⁵')) =>
    (if arch_width_bits (arch_wordsize Ag32) = 32 ∧ r1'⁵' ≠ r2'⁵' then [(r1'⁵',r2'⁵')] else []) ++ acc
  | Inst (FP (FPToInt v174 v175)) => acc
  | Inst (FP (FPFromInt v176 v177)) => acc
  | Assign v20 v21 => acc
  | Get v22 v23 => acc
  | Set v24 v25 => acc
  | Store v26 v27 => acc
  | MustTerminate s1 => get_forced_ag32 s1 acc
  | Call NONE v30 v31 v32 => acc
  | Call (SOME (v183,v185,v187,v189,v190)) v30 v31 NONE => get_forced_ag32 v187 acc
  | Call (SOME (v183,v185,v187,v189,v190)) v30 v31 (SOME (v2,v4,v5)) => get_forced_ag32 v4 (get_forced_ag32 v187 acc)
  | Seq s1' s2 => get_forced_ag32 s1' (get_forced_ag32 s2 acc)
  | If cmp num rimm e2 e3 => get_forced_ag32 e2 (get_forced_ag32 e3 acc)
  | Loop names body exit_names => get_forced_ag32 body acc
  | Alloc v43 v44 => acc
  | StoreConsts v45 v46 v47 v48 v49 => acc
  | Raise v50 => acc
  | Return v51 v52 => acc
  | Break v53 => acc
  | Continue v65 => acc
  | Tick => acc
  | OpCurrHeap v66 v67 v68 => acc
  | LocValue v74 v75 => acc
  | Install v76 v77 v78 v79 v80 v81 => acc
  | DataBufferWrite v82 v83 => acc
  | FFI v84 v85 v86 v87 v88 v89 => acc
  | ShareInst v90 v91 v92 => acc
  | PtrEq v93 v94 v95 v96 v97 => acc -/
def get_forced_ag32 (v : wordLang.prog) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
  match v with
  | .Inst v15 =>
    (match v15 with
    | .Arith v9 =>
      (match v9 with
      | .LongMul r1''' _ r3''' r4''' =>
        APPEND
          (APPEND (if r1''' = r3''' then [] else [(r1''', r3''')]) (if r1''' = r4''' then [] else [(r1''', r4''')])) acc
      | .IMul rd _ _ ro => APPEND (if rd = ro then [] else [(rd, ro)]) acc
      | .IDiv rq rr _ _ => APPEND (if rq = rr then [] else [(rq, rr)]) acc
      | _ => acc)
    | .FP v13 =>
      (match v13 with
      | .FPMovToReg r1'''' r2'''' _ =>
        APPEND (if arch_width_bits (arch_wordsize Ag32) = 32 ∧ ¬r1'''' = r2'''' then [(r1'''', r2'''')] else []) acc
      | .FPMovFromReg _ r1''''' r2''''' =>
        APPEND (if arch_width_bits (arch_wordsize Ag32) = 32 ∧ ¬r1''''' = r2''''' then [(r1''''', r2''''')] else []) acc
      | _ => acc)
    | _ => acc)
  | .MustTerminate s1 => get_forced_ag32 s1 acc
  | .Call v38 _ _ v32 =>
    (match v38 with
    | none => acc
    | some v182 =>
      match v182 with
      | (_, v184) =>
        match v184 with
        | (_, v186) =>
          match v186 with
          | (v187, v188) =>
            match v188 with
            | (_, _) =>
              match v32 with
              | none => get_forced_ag32 v187 acc
              | some v1 =>
                match v1 with
                | (_, v3) =>
                  match v3 with
                  | (v4, _) => get_forced_ag32 v4 (get_forced_ag32 v187 acc))
  | .Seq s1' s2 => get_forced_ag32 s1' (get_forced_ag32 s2 acc)
  | .If _ _ _ e2 e3 => get_forced_ag32 e2 (get_forced_ag32 e3 acc)
  | .Loop _ body _ => get_forced_ag32 body acc
  | _ => acc

/- HOL4: inst_select_ag32 bits temp v =
  case v of
    Skip => Skip
  | Move v20 v23 => Move v20 v23
  | Inst v27 => Inst v27
  | Assign v exp => inst_select_exp_ag32 bits v temp (flatten_exp (pull_exp exp))
  | Get v30 v31 => Get v30 v31
  | Set store exp' =>
    (let prog = inst_select_exp_ag32 bits temp temp (flatten_exp (pull_exp exp')) in Seq prog (Set store (Var temp)))
  | Store exp'' var =>
    (let
       exp = flatten_exp (pull_exp exp'')
     in
       case exp of
         Const v9 =>
           (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Var v10 =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Lookup v11 =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Load v12 =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Op Add [] =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Op Add [exp'] =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Op Add [exp'; Const w] =>
         if int_offset_ok (-8388607,8388607) w then
           (let prog = inst_select_exp_ag32 bits temp temp exp' in Seq prog (Inst (Mem Store var (Addr temp w))))
         else (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Op Add (exp'::Const w::v46::v47) =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Op Add (exp'::Var v36::v25) =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Op Add (exp'::Lookup v37::v25) =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Op Add (exp'::Load v38::v25) =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Op Add (exp'::Op v39 v40::v25) =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Op Add (exp'::Shift v41 v42 v43::v25) =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Op Sub v14 =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Op And v14 =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Op Or v14 =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Op Xor v14 =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))
       | Shift v15 v16 v17 =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0)))))
  | MustTerminate p1' => MustTerminate (inst_select_ag32 bits temp p1')
  | Call ret dest args handler =>
    (let
       retsel =
         case ret of
           NONE => NONE
         | SOME (n,names,ret_handler,l1,l2) => SOME (n,names,inst_select_ag32 bits temp ret_handler,l1,l2);
       handlersel = case handler of NONE => NONE | SOME (n,h,l1,l2) => SOME (n,inst_select_ag32 bits temp h,l1,l2)
     in
       Call retsel dest args handlersel)
  | Seq p1 p2 => Seq (inst_select_ag32 bits temp p1) (inst_select_ag32 bits temp p2)
  | If cmp r1 ri c1 c2 => If cmp r1 ri (inst_select_ag32 bits temp c1) (inst_select_ag32 bits temp c2)
  | Loop names body exit_names => Loop names (inst_select_ag32 bits temp body) exit_names
  | Alloc v63 v64 => Alloc v63 v64
  | StoreConsts v65 v66 v67 v68 v69 => StoreConsts v65 v66 v67 v68 v69
  | Raise v70 => Raise v70
  | Return v71 v72 => Return v71 v72
  | Break v73 => Break v73
  | Continue v74 => Continue v74
  | Tick => Tick
  | OpCurrHeap v75 v76 v77 => OpCurrHeap v75 v76 v77
  | LocValue v78 v79 => LocValue v78 v79
  | Install v80 v81 v82 v83 v84 v85 => Install v80 v81 v82 v83 v84 v85
  | DataBufferWrite v86 v87 => DataBufferWrite v86 v87
  | FFI v88 v89 v90 v91 v92 v93 => FFI v88 v89 v90 v91 v92 v93
  | ShareInst op v' exp'³' =>
    (let
       exp = flatten_exp (pull_exp exp'³')
     in
       case exp of
         Const v10 => (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Var v11 => (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Lookup v12 => (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Load v13 => (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Op Add [] => (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Op Add [exp'] => (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Op Add [exp'; Const w] =>
         if
           (op = Load ∨ op = Store) ∧ int_offset_ok (-8388607,8388607) w ∨
           (op = Load32 ∨ op = Store32) ∧ int_offset_ok (-8388607,8388607) w ∨
           (op = Load16 ∨ op = Store16) ∧ int_offset_ok (-8388607,8388607) w ∨
           (op = Load8 ∨ op = Store8) ∧ int_offset_ok (-32,31) w
         then
           (let
              prog = inst_select_exp_ag32 bits temp temp exp'
            in
              Seq prog (ShareInst op v' (Op Add [Var temp; Const w])))
         else (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Op Add (exp'::Const w::v47::v48) =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Op Add (exp'::Var v37::v26) =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Op Add (exp'::Lookup v38::v26) =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Op Add (exp'::Load v39::v26) =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Op Add (exp'::Op v40 v41::v26) =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Op Add (exp'::Shift v42 v43 v44::v26) =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Op Sub v15 => (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Op And v15 => (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Op Or v15 => (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Op Xor v15 => (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp)))
       | Shift v16 v17 v18 =>
         (let prog = inst_select_exp_ag32 bits temp temp exp in Seq prog (ShareInst op v' (Var temp))))
  | PtrEq v97 v98 v99 v100 v101 => PtrEq v97 v98 v99 v100 v101 -/
def inst_select_ag32 : Nat → Nat → wordLang.prog → wordLang.prog
  | bits, temp, v =>
    match v with
    | .Skip => wordLang.Skip
    | .Move v20 v23 => Move v20 v23
    | .Inst v27 => wordLang.Inst v27
    | .Assign v exp => inst_select_exp_ag32 bits v temp (flatten_exp (pull_exp exp))
    | .Get v30 v31 => wordLang.Get v30 v31
    | .Set store exp' =>
      let prog := inst_select_exp_ag32 bits temp temp (flatten_exp (pull_exp exp'));
      wordLang.Seq prog (wordLang.Set store (Var temp))
    | .Store exp'' var =>
      (let exp := flatten_exp (pull_exp exp'');
      match exp with
      | .Op v13 v14 =>
        (match v13 with
        | .Add =>
          (match v14 with
          | [] =>
            let prog := inst_select_exp_ag32 bits temp temp exp;
            wordLang.Seq prog (wordLang.Inst (Mem Store var (Addr temp (int_of_num 0))))
          | exp' :: v21 =>
            match v21 with
            | [] =>
              let prog := inst_select_exp_ag32 bits temp temp exp;
              wordLang.Seq prog (wordLang.Inst (Mem Store var (Addr temp (int_of_num 0))))
            | v24 :: v25 =>
              match v24 with
              | .Const w =>
                (match v25 with
                | [] =>
                  if int_offset_ok (-int_of_num 8388607, int_of_num 8388607) w then
                    let prog := inst_select_exp_ag32 bits temp temp exp';
                    wordLang.Seq prog (wordLang.Inst (Mem Store var (Addr temp w)))
                  else
                    let prog := inst_select_exp_ag32 bits temp temp exp;
                    wordLang.Seq prog (wordLang.Inst (Mem Store var (Addr temp (int_of_num 0))))
                | _ :: _ =>
                  let prog := inst_select_exp_ag32 bits temp temp exp;
                  wordLang.Seq prog (wordLang.Inst (Mem Store var (Addr temp (int_of_num 0)))))
              | _ =>
                let prog := inst_select_exp_ag32 bits temp temp exp;
                wordLang.Seq prog (wordLang.Inst (Mem Store var (Addr temp (int_of_num 0)))))
        | _ =>
          let prog := inst_select_exp_ag32 bits temp temp exp;
          wordLang.Seq prog (wordLang.Inst (Mem Store var (Addr temp (int_of_num 0)))))
      | _ =>
        let prog := inst_select_exp_ag32 bits temp temp exp;
        wordLang.Seq prog (wordLang.Inst (Mem Store var (Addr temp (int_of_num 0)))))
    | .MustTerminate p1' => MustTerminate (inst_select_ag32 bits temp p1')
    | .Call ret dest args handler =>
      (let retsel :=
        match ret with
        | none => none
        | some v =>
          match v with
          | (n, v2) =>
            match v2 with
            | (names, v4) =>
              match v4 with
              | (ret_handler, v6) =>
                match v6 with
                | (l1, l2) => some (n, names, inst_select_ag32 bits temp ret_handler, l1, l2);
      let handlersel :=
        match handler with
        | none => none
        | some v =>
          match v with
          | (n, v2) =>
            match v2 with
            | (h, v4) =>
              match v4 with
              | (l1, l2) => some (n, inst_select_ag32 bits temp h, l1, l2);
      wordLang.Call retsel dest args handlersel)
    | .Seq p1 p2 => wordLang.Seq (inst_select_ag32 bits temp p1) (inst_select_ag32 bits temp p2)
    | .If cmp r1 ri c1 c2 => wordLang.If cmp r1 ri (inst_select_ag32 bits temp c1) (inst_select_ag32 bits temp c2)
    | .Loop names body exit_names => wordLang.Loop names (inst_select_ag32 bits temp body) exit_names
    | .Alloc v63 v64 => wordLang.Alloc v63 v64
    | .StoreConsts v65 v66 v67 v68 v69 => wordLang.StoreConsts v65 v66 v67 v68 v69
    | .Raise v70 => Raise v70
    | .Return v71 v72 => wordLang.Return v71 v72
    | .Break v73 => wordLang.Break v73
    | .Continue v74 => wordLang.Continue v74
    | .Tick => wordLang.Tick
    | .OpCurrHeap v75 v76 v77 => wordLang.OpCurrHeap v75 v76 v77
    | .LocValue v78 v79 => wordLang.LocValue v78 v79
    | .Install v80 v81 v82 v83 v84 v85 => wordLang.Install v80 v81 v82 v83 v84 v85
    | .DataBufferWrite v86 v87 => wordLang.DataBufferWrite v86 v87
    | .FFI v88 v89 v90 v91 v92 v93 => wordLang.FFI v88 v89 v90 v91 v92 v93
    | .ShareInst op v' exp''' =>
      (let exp := flatten_exp (pull_exp exp''');
      match exp with
      | .Op v14 v15 =>
        (match v14 with
        | .Add =>
          (match v15 with
          | [] =>
            let prog := inst_select_exp_ag32 bits temp temp exp;
            wordLang.Seq prog (ShareInst op v' (Var temp))
          | exp' :: v22 =>
            match v22 with
            | [] =>
              let prog := inst_select_exp_ag32 bits temp temp exp;
              wordLang.Seq prog (ShareInst op v' (Var temp))
            | v25 :: v26 =>
              match v25 with
              | .Const w =>
                (match v26 with
                | [] =>
                  if
                      (op = Load ∨ op = Store) ∧ int_offset_ok (-int_of_num 8388607, int_of_num 8388607) w ∨
                        (op = Load32 ∨ op = Store32) ∧ int_offset_ok (-int_of_num 8388607, int_of_num 8388607) w ∨
                          (op = Load16 ∨ op = Store16) ∧ int_offset_ok (-int_of_num 8388607, int_of_num 8388607) w ∨
                            (op = Load8 ∨ op = Store8) ∧ int_offset_ok (-int_of_num 32, int_of_num 31) w then
                    let prog := inst_select_exp_ag32 bits temp temp exp';
                    wordLang.Seq prog (ShareInst op v' (Op asm.Add [Var temp, wordLang.Const w]))
                  else
                    let prog := inst_select_exp_ag32 bits temp temp exp;
                    wordLang.Seq prog (ShareInst op v' (Var temp))
                | _ :: _ =>
                  let prog := inst_select_exp_ag32 bits temp temp exp;
                  wordLang.Seq prog (ShareInst op v' (Var temp)))
              | _ =>
                let prog := inst_select_exp_ag32 bits temp temp exp;
                wordLang.Seq prog (ShareInst op v' (Var temp)))
        | _ =>
          let prog := inst_select_exp_ag32 bits temp temp exp;
          wordLang.Seq prog (ShareInst op v' (Var temp)))
      | _ =>
        let prog := inst_select_exp_ag32 bits temp temp exp;
        wordLang.Seq prog (ShareInst op v' (Var temp)))
    | .PtrEq v97 v98 v99 v100 v101 => PtrEq v97 v98 v99 v100 v101
  decreasing_by all_goals decreasing_tactic

/- HOL4: word_alloc_inlogic_ag32 prog col_opt =
  (let
     tree = get_clash_tree (arch_width_bits (arch_wordsize Ag32)) prog [];
     forced = get_forced_ag32 prog []
   in
     oracle_colour_ok 58 col_opt tree prog forced) -/
def word_alloc_inlogic_ag32 (prog : wordLang.prog) (col_opt : Option (spt Nat)) : Option wordLang.prog :=
  let tree := get_clash_tree (arch_width_bits (arch_wordsize Ag32)) prog [];
  let forced := get_forced_ag32 prog [];
  oracle_colour_ok 58 col_opt tree prog forced

end backend_ag32
