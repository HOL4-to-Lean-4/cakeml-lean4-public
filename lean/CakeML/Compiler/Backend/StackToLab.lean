import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.StackAlloc
import CakeML.Compiler.Backend.StackRemove
import CakeML.Compiler.Backend.StackNames
import CakeML.Compiler.Backend.BvlToBvi
import CakeML.Compiler.Backend.StackRawcall
import CakeML.Prelude.PatternMatches
import CakeML.Aux.M16PartZD.Pattern

noncomputable section
namespace stack_to_lab
open Classical HOL labLang
open backend_common (metadata)
open misc (app_list)

/- HOL4: Overload Asm[local] = ``λa. Asm (Asmi a)`` -/
local notation "AsmInst" => fun a => labLang.Asm (Asmi a)

/- HOL4:
  (compile_jump (INL n) = LabAsm (Jump (Lab n 0)) 0 [] 0) /\
  (compile_jump (INR r) = Asm (JumpReg r) [] 0)
-/
def compile_jump : Sum Nat Nat → line
  | .inl n => LabAsm (Jump (Lab n 0)) 0 [] 0
  | .inr r => AsmInst (.JumpReg r) [] 0

/- HOL4:
  (negate Less = NotLess) /\
  (negate Equal = NotEqual) /\
  (negate Lower = NotLower) /\
  (negate Test = NotTest) /\
  (negate NotLess = Less) /\
  (negate NotEqual = Equal) /\
  (negate NotLower = Lower) /\
  (negate NotTest = Test)
-/
def negate : asm.cmp → asm.cmp
  | .Less => .NotLess
  | .Equal => .NotEqual
  | .Lower => .NotLower
  | .Test => .NotTest
  | .NotLess => .Less
  | .NotEqual => .Equal
  | .NotLower => .Lower
  | .NotTest => .Test

/- HOL4:
  find_lab n labs =
    case oEL n labs of
    | NONE => 0:num
    | SOME k => k
-/
def find_lab (n : Nat) (labs : List Nat) : Nat :=
  match oEL n labs with
  | none => 0
  | some k => k

/- HOL4: Overload "++"[local] = ``misc$Append`` -/
local infixl:65 " ++ₐ " => misc.app_list.Append

/- HOL4:
  flatten t p n m conts breaks =
    case p of
    | Tick => (List [Asm (Inst (Skip)) [] 0],F,m)
    | Inst a => (List [Asm (Inst a) [] 0],F,m)
    | Halt _ => (List [LabAsm Halt 0 [] 0],T,m)
    | Seq p1 p2 =>
        let (xs,nr1,m) = flatten F p1 n m conts breaks in
        let (ys,nr2,m) = flatten F p2 n m conts breaks in
          if t then (xs ++ List [Label n 1 0] ++ ys, nr1 ∨ nr2, m)
          else (xs ++ ys, nr1 ∨ nr2, m)
    | If c r ri p1 p2 =>
        let (xs,nr1,m) = flatten F p1 n m conts breaks in
        let (ys,nr2,m) = flatten F p2 n m conts breaks in
          if (p1 = Skip) /\ (p2 = Skip) then (List [],F,m)
          else if p1 = Skip then
            (List [LabAsm (JumpCmp c r ri (Lab n m)) 0 [] 0] ++ ys ++
             List [Label n m 0],F,m+1)
          else if p2 = Skip then
            (List [LabAsm (JumpCmp (negate c) r ri (Lab n m)) 0 [] 0] ++ xs ++
             List [Label n m 0],F,m+1)
          else if nr1 then
            (List [LabAsm (JumpCmp (negate c) r ri (Lab n m)) 0 [] 0] ++ xs ++
             List [Label n m 0] ++ ys,nr2,m+1)
          else if nr2 then
            (List [LabAsm (JumpCmp c r ri (Lab n m)) 0 [] 0] ++ ys ++
             List [Label n m 0] ++ xs,nr1,m+1)
          else
            (List [LabAsm (JumpCmp c r ri (Lab n m)) 0 [] 0] ++ ys ++
             List [LabAsm (Jump (Lab n (m+1))) 0 [] 0; Label n m 0] ++ xs ++
             List [Label n (m+1) 0],nr1 ∧ nr2,m+2)
    | Loop p1 =>
        let cont_lab = m in
        let break_lab = m+1 in
        let (xs,_,m) = flatten F p1 n (m+2) (cont_lab :: conts) (break_lab :: breaks) in
          (List [Label n cont_lab 0] ++
           xs ++
           List [LabAsm (Jump (Lab n cont_lab)) 0 [] 0;
                 Label n break_lab 0],F,m)
    | Raise r => (List [Asm (JumpReg r) [] 0],T,m)
    | Return r => (List [Asm (JumpReg r) [] 0],T,m)
    | Break k => (List [LabAsm (Jump (Lab n (find_lab k breaks))) 0 [] 0],T,m)
    | Continue k => (List [LabAsm (Jump (Lab n (find_lab k conts))) 0 [] 0],T,m)
    | RawCall n => (List [LabAsm (Jump (Lab n 1)) 0 [] 0],T,m)
    | Call NONE dest handler => (List [compile_jump dest],T,m)
    | Call (SOME (p1,lr,l1,l2)) dest handler =>
        let (xs,nr1,m) = flatten F p1 n m conts breaks in
        let prefix = List [LabAsm (LocValue lr (Lab l1 l2)) 0 [] 0;
                 compile_jump dest; Label l1 l2 0] ++ xs in
        (case handler of
        | NONE => (prefix, nr1, m)
        | SOME (p2,k1,k2) =>
            let (ys,nr2,m) = flatten F p2 n m conts breaks in
              (prefix ++ (List [LabAsm (Jump (Lab n m)) 0 [] 0; Label k1 k2 0] ++
              ys ++ List [Label n m 0]), nr1 ∧ nr2, m+1))
    | JumpLower r1 r2 target =>
        (List [LabAsm (JumpCmp Lower r1 (Reg r2) (Lab target 0)) 0 [] 0],F,m)
    | FFI ffi_index _ _ _ _ lr => (List [LabAsm (LocValue lr (Lab n m)) 0 [] 0;
                                         LabAsm (CallFFI ffi_index) 0 [] 0;
                                         Label n m 0],F,m+1)
    | LocValue i l1 l2 => (List [LabAsm (LocValue i (Lab l1 l2)) 0 [] 0],F,m)
    | Install _ _ _ _ _ ret =>
      (List [LabAsm (LocValue ret (Lab n m)) 0 [] 0;
      LabAsm Install 0 [] 0;
      Label n m 0],F,m+1)
    | ShMemOp op r ad => (List [Asm (ShareMem op r ad) [] 0],F,m)
    | _  => (List [],F,m)
-/
def flatten (t : Prop) (p : stackLang.prog) (n m : Nat) (conts breaks : List Nat) :
    app_list line × Prop × Nat :=
  match p with
  | .Tick => (.List [AsmInst (.Inst .Skip) [] 0], False, m)
  | .Inst a => (.List [AsmInst (.Inst a) [] 0], False, m)
  | .Halt _ => (.List [LabAsm Halt 0 [] 0], True, m)
  | .Seq p1 p2 =>
      let (xs, nr1, m) := flatten False p1 n m conts breaks
      let (ys, nr2, m) := flatten False p2 n m conts breaks
      if t then (xs ++ₐ .List [Label n 1 0] ++ₐ ys, nr1 ∨ nr2, m)
      else (xs ++ₐ ys, nr1 ∨ nr2, m)
  | .If c r ri p1 p2 =>
      let (xs, nr1, m) := flatten False p1 n m conts breaks
      let (ys, nr2, m) := flatten False p2 n m conts breaks
      if p1 = .Skip ∧ p2 = .Skip then (.List [], False, m)
      else if p1 = .Skip then
        (.List [LabAsm (JumpCmp c r ri (Lab n m)) 0 [] 0] ++ₐ ys ++ₐ
          .List [Label n m 0], False, m + 1)
      else if p2 = .Skip then
        (.List [LabAsm (JumpCmp (negate c) r ri (Lab n m)) 0 [] 0] ++ₐ xs ++ₐ
          .List [Label n m 0], False, m + 1)
      else if nr1 then
        (.List [LabAsm (JumpCmp (negate c) r ri (Lab n m)) 0 [] 0] ++ₐ xs ++ₐ
          .List [Label n m 0] ++ₐ ys, nr2, m + 1)
      else if nr2 then
        (.List [LabAsm (JumpCmp c r ri (Lab n m)) 0 [] 0] ++ₐ ys ++ₐ
          .List [Label n m 0] ++ₐ xs, nr1, m + 1)
      else
        (.List [LabAsm (JumpCmp c r ri (Lab n m)) 0 [] 0] ++ₐ ys ++ₐ
          .List [LabAsm (Jump (Lab n (m + 1))) 0 [] 0, Label n m 0] ++ₐ xs ++ₐ
          .List [Label n (m + 1) 0], nr1 ∧ nr2, m + 2)
  | .Loop p1 =>
      let cont_lab := m
      let break_lab := m + 1
      let (xs, _, m) := flatten False p1 n (m + 2) (cont_lab :: conts) (break_lab :: breaks)
      (.List [Label n cont_lab 0] ++ₐ xs ++ₐ
        .List [LabAsm (Jump (Lab n cont_lab)) 0 [] 0, Label n break_lab 0], False, m)
  | .Raise r => (.List [AsmInst (.JumpReg r) [] 0], True, m)
  | .Return r => (.List [AsmInst (.JumpReg r) [] 0], True, m)
  | .Break k => (.List [LabAsm (Jump (Lab n (find_lab k breaks))) 0 [] 0], True, m)
  | .Continue k => (.List [LabAsm (Jump (Lab n (find_lab k conts))) 0 [] 0], True, m)
  | .RawCall dest => (.List [LabAsm (Jump (Lab dest 1)) 0 [] 0], True, m)
  | .Call none dest _ => (.List [compile_jump dest], True, m)
  | .Call (some (p1, lr, l1, l2)) dest handler =>
      let (xs, nr1, m) := flatten False p1 n m conts breaks
      let callPrefix := app_list.List [LabAsm (LocValue lr (Lab l1 l2)) 0 [] 0,
        compile_jump dest, Label l1 l2 0] ++ₐ xs
      match handler with
      | none => (callPrefix, nr1, m)
      | some (p2, k1, k2) =>
          let (ys, nr2, m) := flatten False p2 n m conts breaks
          (callPrefix ++ₐ (.List [LabAsm (Jump (Lab n m)) 0 [] 0, Label k1 k2 0] ++ₐ
            ys ++ₐ .List [Label n m 0]), nr1 ∧ nr2, m + 1)
  | .JumpLower r1 r2 target =>
      (.List [LabAsm (JumpCmp .Lower r1 (.Reg r2) (Lab target 0)) 0 [] 0], False, m)
  | .FFI ffi_index _ _ _ _ lr =>
      (.List [LabAsm (LocValue lr (Lab n m)) 0 [] 0,
        LabAsm (CallFFI ffi_index) 0 [] 0, Label n m 0], False, m + 1)
  | .LocValue i l1 l2 => (.List [LabAsm (LocValue i (Lab l1 l2)) 0 [] 0], False, m)
  | .Install _ _ _ _ _ ret =>
      (.List [LabAsm (LocValue ret (Lab n m)) 0 [] 0,
        LabAsm Install 0 [] 0, Label n m 0], False, m + 1)
  | .ShMemOp op r ad => (.List [Asm (ShareMem op r ad) [] 0], False, m)
  | _ => (.List [], False, m)
termination_by structural p

/- HOL4:
  is_Seq (stackLang$Seq p1 p2) = T /\
  is_Seq _ = F
-/
def is_Seq : stackLang.prog → Prop
  | .Seq _ _ => True
  | _ => False

/- HOL4:
  prog_to_section (n,p,md) =
    let (lines,_,m) = (flatten T p n (next_lab p 2) [] []) in
      Section n (append (Append lines
        (List [Label n (if is_Seq p then m else 1) 0]))) md
-/
def prog_to_section : Nat × stackLang.prog × metadata → sec
  | (n, p, md) =>
      let (lines, _, m) := flatten True p n (stack_alloc.next_lab p 2) [] []
      Section n (misc.append (lines ++ₐ .List [Label n (if is_Seq p then m else 1) 0])) md

/- HOL4:
  (is_gen_gc (Generational l) = T) /\
  (is_gen_gc _ = F)
-/
def is_gen_gc : data_to_word.gc_kind → Prop
  | .Generational _ => True
  | _ => False

/- HOL4:
  config =
  <| reg_names : num num_map
   ; jump : bool (* whether to compile to JumpLower or If Lower ... in stack_remove*)
   ; perf_calls : bool (* unverified: emit C-stack shadowing for perf call graphs (x64 only) *)
   |>
-/
structure config where
  reg_names : num_map Nat
  jump : Prop
  perf_calls : Prop
  deriving Inhabited

/- HOL4: config = <| reg_names : num num_map ; jump : bool ; perf_calls : bool |> -/
abbrev recordtype.config := config.mk

namespace recordtype.config.seldef

/- HOL4: ∀s b b0. (config s b b0).reg_names = s -/
abbrev reg_names := stack_to_lab.config.reg_names

/- HOL4: ∀f s b b0. config s b b0 with reg_names updated_by f = config (f s) b b0 -/
def reg_names_fupd (f : num_map Nat → num_map Nat) (c : stack_to_lab.config) :=
  { c with reg_names := f c.reg_names }

/- HOL4: ∀s b b0. (config s b b0).jump ⇔ b -/
abbrev jump := stack_to_lab.config.jump

/- HOL4: ∀f s b b0. config s b b0 with jump updated_by f = config s (f b) b0 -/
def jump_fupd (f : Prop → Prop) (c : stack_to_lab.config) :=
  { c with jump := f c.jump }

/- HOL4: ∀s b b0. (config s b b0).perf_calls ⇔ b0 -/
abbrev perf_calls := stack_to_lab.config.perf_calls

/- HOL4: ∀f s b b0. config s b b0 with perf_calls updated_by f = config s b (f b0) -/
def perf_calls_fupd (f : Prop → Prop) (c : stack_to_lab.config) :=
  { c with perf_calls := f c.perf_calls }

end recordtype.config.seldef

/- HOL4: ∀a0 a1 a2 f. config_CASE (config a0 a1 a2) f = f a0 a1 a2 -/
def config_CASE {α : Type} (c : config) (f : num_map Nat → Prop → Prop → α) : α :=
  f c.reg_names c.jump c.perf_calls

/- HOL4: ∀a0 a1 a2. config_size (config a0 a1 a2) = 1 + (spt_size (λx. x) a0 + (bool_size a1 + bool_size a2)) -/
def config_size (c : config) : Nat :=
  1 + (sptree.spt_size (fun x => x) c.reg_names + (bool_size c.jump + bool_size c.perf_calls))

/- HOL4: (∀a. config_ABS (config_REP a) = a) ∧ ∀r. (λx. T) r ⇔ config_REP (config_ABS r) = r -/
opaque config_bij : HOL.Aux.DatatypeBijection (num_map Nat × Prop × Prop) config := {
  abs := fun (s, b, b0) => ⟨s, b, b0⟩
  rep := fun c => (c.reg_names, c.jump, c.perf_calls)
  abs_rep := by intro c; rfl
  rep_abs := by intro r; rfl
}

/- HOL4: ∀a. config_ABS (config_REP a) = a -/
def config_ABS := config_bij.abs

/- HOL4: ∀r. (λx. T) r ⇔ config_REP (config_ABS r) = r -/
def config_REP := config_bij.rep

/- HOL4: config_CONS = config_ABS -/
abbrev config_CONS := config_ABS

/- HOL4:
 compile aw stack_conf data_conf max_heap sp offset prog =
   let prog = stack_rawcall$compile prog in
   let prog = stack_alloc$compile aw data_conf prog in
   let prog = stack_remove$compile aw stack_conf.jump offset (is_gen_gc data_conf.gc_kind)
                max_heap sp InitGlobals_location prog in
   let prog = stack_names$compile stack_conf.reg_names prog in
     MAP prog_to_section prog
-/
def compile (aw : asm.arch_width) (stack_conf : config) (data_conf : data_to_word.config)
    (max_heap sp : Nat) (offset : Int × Int) (prog : List (Nat × stackLang.prog × metadata)) :
    labLang.prog :=
  let prog := stack_rawcall.compile prog
  let prog := stack_alloc.compile aw data_conf prog
  let prog := stack_remove.compile aw stack_conf.jump offset (is_gen_gc data_conf.gc_kind)
    max_heap sp bvl_to_bvi.InitGlobals_location prog
  let prog := stack_names.compile stack_conf.reg_names prog
  MAP prog_to_section prog

/- HOL4:
  compile_no_stubs aw f jump offset sp prog =
  MAP prog_to_section
    (stack_names$compile f
      (MAP (prog_comp aw jump offset sp)
        (MAP prog_comp prog)))
-/
def compile_no_stubs (aw : asm.arch_width) (f : num_map Nat) (jump : Prop) (offset : Int × Int)
    (sp : Nat) (prog : List (Nat × stackLang.prog × metadata)) : labLang.prog :=
  MAP prog_to_section
    (stack_names.compile f
      (MAP (stack_remove.prog_comp aw jump offset sp)
        (MAP stack_alloc.prog_comp prog)))

end stack_to_lab

/-! ## More theorems of the script -/

namespace stack_to_lab
open Classical
open HOL
open asm (JumpReg Lower Reg addr asm cmp inst memop reg_imm)
open labLang (Asm Asmi CallFFI Jump JumpCmp Lab LabAsm Label ShareMem asm_or_shmem asm_with_lab lab line)
open misc (app_list)
open mlstring (mlstring)
open stackLang (Break Call Continue FFI If JumpLower Loop Raise RawCall Return ShMemOp Tick prog)

/- HOL4: ∀p n m conts breaks.
    flatten t p n m conts breaks =
    PMATCH p
      [PMATCH_ROW (λ_. Tick) (λ_. T) (λ_. (List [Asm (Asmi (Inst Skip)) [] 0],F,m));
       PMATCH_ROW (λa. Inst a) (λa. T) (λa. (List [Asm (Asmi (Inst a)) [] 0],F,m));
       PMATCH_ROW (λ_0. Halt _0) (λ_0. T) (λ_0. (List [LabAsm Halt 0 [] 0],T,m));
       PMATCH_ROW (λ(p1,p2). Seq p1 p2) (λ(p1,p2). T)
         (λ(p1,p2).
            (let
               (xs,nr1,m) = flatten F p1 n m conts breaks;
               (ys,nr2,m) = flatten F p2 n m conts breaks
             in
               if t then (Append (Append xs (List [Label n 1 0])) ys,nr1 ∨ nr2,m) else (Append xs ys,nr1 ∨ nr2,m)));
       PMATCH_ROW (λ(c,r,ri,p1,p2). If c r ri p1 p2) (λ(c,r,ri,p1,p2). T)
         (λ(c,r,ri,p1,p2).
            (let
               (xs,nr1,m) = flatten F p1 n m conts breaks;
               (ys,nr2,m) = flatten F p2 n m conts breaks
             in
               if p1 = Skip ∧ p2 = Skip then (List [],F,m)
               else if p1 = Skip then
                 (Append (Append (List [LabAsm (JumpCmp c r ri (Lab n m)) 0 [] 0]) ys) (List [Label n m 0]),F,m + 1)
               else if p2 = Skip then
                 (Append (Append (List [LabAsm (JumpCmp (negate c) r ri (Lab n m)) 0 [] 0]) xs) (List [Label n m 0]),F,
                  m + 1)
               else if nr1 then
                 (Append
                    (Append (Append (List [LabAsm (JumpCmp (negate c) r ri (Lab n m)) 0 [] 0]) xs) (List [Label n m 0]))
                    ys,nr2,m + 1)
               else if nr2 then
                 (Append (Append (Append (List [LabAsm (JumpCmp c r ri (Lab n m)) 0 [] 0]) ys) (List [Label n m 0])) xs,
                  nr1,m + 1)
               else
                 (Append
                    (Append
                       (Append (Append (List [LabAsm (JumpCmp c r ri (Lab n m)) 0 [] 0]) ys)
                          (List [LabAsm (Jump (Lab n (m + 1))) 0 [] 0; Label n m 0])) xs) (List [Label n (m + 1) 0]),
                  nr1 ∧ nr2,m + 2)));
       PMATCH_ROW (λp1. Loop p1) (λp1. T)
         (λp1.
            (let
               cont_lab = m;
               break_lab = m + 1;
               (xs,_0,m) = flatten F p1 n (m + 2) (cont_lab::conts) (break_lab::breaks)
             in
               (Append (Append (List [Label n cont_lab 0]) xs)
                  (List [LabAsm (Jump (Lab n cont_lab)) 0 [] 0; Label n break_lab 0]),F,m)));
       PMATCH_ROW (λr. Raise r) (λr. T) (λr. (List [Asm (Asmi (JumpReg r)) [] 0],T,m));
       PMATCH_ROW (λr. Return r) (λr. T) (λr. (List [Asm (Asmi (JumpReg r)) [] 0],T,m));
       PMATCH_ROW (λk. Break k) (λk. T) (λk. (List [LabAsm (Jump (Lab n (find_lab k breaks))) 0 [] 0],T,m));
       PMATCH_ROW (λk. Continue k) (λk. T) (λk. (List [LabAsm (Jump (Lab n (find_lab k conts))) 0 [] 0],T,m));
       PMATCH_ROW (λn. RawCall n) (λn. T) (λn. (List [LabAsm (Jump (Lab n 1)) 0 [] 0],T,m));
       PMATCH_ROW (λ(dest,handler). Call NONE dest handler) (λ(dest,handler). T)
         (λ(dest,handler). (List [compile_jump dest],T,m));
       PMATCH_ROW (λ(p1,lr,l1,l2,dest,handler). Call (SOME (p1,lr,l1,l2)) dest handler) (λ(p1,lr,l1,l2,dest,handler). T)
         (λ(p1,lr,l1,l2,dest,handler).
            (let
               (xs,nr1,m) = flatten F p1 n m conts breaks;
               prefix = Append (List [LabAsm (LocValue lr (Lab l1 l2)) 0 [] 0; compile_jump dest; Label l1 l2 0]) xs
             in
               PMATCH handler
                 [PMATCH_ROW (λ_. NONE) (λ_. T) (λ_. (prefix,nr1,m));
                  PMATCH_ROW (λ(p2,k1,k2). SOME (p2,k1,k2)) (λ(p2,k1,k2). T)
                    (λ(p2,k1,k2).
                       (let
                          (ys,nr2,m) = flatten F p2 n m conts breaks
                        in
                          (Append prefix
                             (Append (Append (List [LabAsm (Jump (Lab n m)) 0 [] 0; Label k1 k2 0]) ys)
                                (List [Label n m 0])),nr1 ∧ nr2,m + 1)))]));
       PMATCH_ROW (λ(r1,r2,target). JumpLower r1 r2 target) (λ(r1,r2,target). T)
         (λ(r1,r2,target). (List [LabAsm (JumpCmp Lower r1 (Reg r2) (Lab target 0)) 0 [] 0],F,m));
       PMATCH_ROW (λ(ffi_index,_0,_1,_2,_3,lr). FFI ffi_index _0 _1 _2 _3 lr) (λ(ffi_index,_0,_1,_2,_3,lr). T)
         (λ(ffi_index,_0,_1,_2,_3,lr).
            (List [LabAsm (LocValue lr (Lab n m)) 0 [] 0; LabAsm (CallFFI ffi_index) 0 [] 0; Label n m 0],F,m + 1));
       PMATCH_ROW (λ(i,l1,l2). LocValue i l1 l2) (λ(i,l1,l2). T)
         (λ(i,l1,l2). (List [LabAsm (LocValue i (Lab l1 l2)) 0 [] 0],F,m));
       PMATCH_ROW (λ(_0,_1,_2,_3,_4,ret). Install _0 _1 _2 _3 _4 ret) (λ(_0,_1,_2,_3,_4,ret). T)
         (λ(_0,_1,_2,_3,_4,ret).
            (List [LabAsm (LocValue ret (Lab n m)) 0 [] 0; LabAsm Install 0 [] 0; Label n m 0],F,m + 1));
       PMATCH_ROW (λ(op,r,ad). ShMemOp op r ad) (λ(op,r,ad). T) (λ(op,r,ad). (List [Asm (ShareMem op r ad) [] 0],F,m));
       PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. (List [],F,m))] -/
theorem flatten_pmatch (t : Prop) (p : prog) (n : Nat) (m : Nat) (conts : List Nat) (breaks : List Nat) :
    flatten t p n m conts breaks =
      PMATCH p
        [PMATCH_ROW (fun (_ : Unit) => Tick) (fun (_ : Unit) => True) fun (_ : Unit) =>
            (app_list.List [Asm (Asmi (asm.Inst asm.Skip)) [] (0 : Nat)], False, m),
          PMATCH_ROW (fun (a : inst) => stackLang.Inst a) (fun (a : inst) => True) fun (a : inst) =>
            (app_list.List [Asm (Asmi (asm.Inst a)) [] (0 : Nat)], False, m),
          PMATCH_ROW (fun (_0 : Nat) => stackLang.Halt _0) (fun (_0 : Nat) => True) fun (_0 : Nat) =>
            (app_list.List [LabAsm labLang.Halt (int_of_num (0 : Nat)) [] (0 : Nat)], True, m),
          PMATCH_ROW (fun (p1, p2) => stackLang.Seq p1 p2 : prog × prog → prog) (fun (_, _) => True) fun (p1, p2) =>
            let (xs, (nr1, m)) := flatten False p1 n m conts breaks;
            let (ys, (nr2, m)) := flatten False p2 n m conts breaks;
            if t then
              (app_list.Append (app_list.Append xs (app_list.List [Label n (1 : Nat) (0 : Nat)])) ys, nr1 ∨ nr2, m)
            else (app_list.Append xs ys, nr1 ∨ nr2, m),
          PMATCH_ROW (fun (c, (r, (ri, (p1, p2)))) => If c r ri p1 p2 : cmp × Nat × reg_imm × prog × prog → prog)
            (fun (_, (_, (_, (_, _)))) => True) fun (c, (r, (ri, (p1, p2)))) =>
            let (xs, (nr1, m)) := flatten False p1 n m conts breaks;
            let (ys, (nr2, m)) := flatten False p2 n m conts breaks;
            if p1 = stackLang.Skip ∧ p2 = stackLang.Skip then (app_list.List [], False, m)
            else
              if p1 = stackLang.Skip then
                (app_list.Append
                    (app_list.Append
                      (app_list.List [LabAsm (JumpCmp c r ri (Lab n m)) (int_of_num (0 : Nat)) [] (0 : Nat)]) ys)
                    (app_list.List [Label n m (0 : Nat)]),
                  False, m + ((1 : Nat) : Nat))
              else
                if p2 = stackLang.Skip then
                  (app_list.Append
                      (app_list.Append
                        (app_list.List [LabAsm (JumpCmp (negate c) r ri (Lab n m)) (int_of_num (0 : Nat)) [] (0 : Nat)])
                        xs)
                      (app_list.List [Label n m (0 : Nat)]),
                    False, m + ((1 : Nat) : Nat))
                else
                  if nr1 then
                    (app_list.Append
                        (app_list.Append
                          (app_list.Append
                            (app_list.List
                              [LabAsm (JumpCmp (negate c) r ri (Lab n m)) (int_of_num (0 : Nat)) [] (0 : Nat)])
                            xs)
                          (app_list.List [Label n m (0 : Nat)]))
                        ys,
                      nr2, m + ((1 : Nat) : Nat))
                  else
                    if nr2 then
                      (app_list.Append
                          (app_list.Append
                            (app_list.Append
                              (app_list.List [LabAsm (JumpCmp c r ri (Lab n m)) (int_of_num (0 : Nat)) [] (0 : Nat)]) ys)
                            (app_list.List [Label n m (0 : Nat)]))
                          xs,
                        nr1, m + ((1 : Nat) : Nat))
                    else
                      (app_list.Append
                          (app_list.Append
                            (app_list.Append
                              (app_list.Append
                                (app_list.List [LabAsm (JumpCmp c r ri (Lab n m)) (int_of_num (0 : Nat)) [] (0 : Nat)])
                                ys)
                              (app_list.List
                                [LabAsm (Jump (Lab n (m + ((1 : Nat) : Nat)))) (int_of_num (0 : Nat)) [] (0 : Nat),
                                  Label n m (0 : Nat)]))
                            xs)
                          (app_list.List [Label n (m + ((1 : Nat) : Nat)) (0 : Nat)]),
                        nr1 ∧ nr2, m + ((2 : Nat) : Nat)),
          PMATCH_ROW (fun (p1 : prog) => Loop p1) (fun (p1 : prog) => True) fun (p1 : prog) =>
            let cont_lab := m;
            let break_lab := m + ((1 : Nat) : Nat);
            let (xs, (_, m)) := flatten False p1 n (m + ((2 : Nat) : Nat)) (cont_lab :: conts) (break_lab :: breaks);
            (app_list.Append (app_list.Append (app_list.List [Label n cont_lab (0 : Nat)]) xs)
                (app_list.List
                  [LabAsm (Jump (Lab n cont_lab)) (int_of_num (0 : Nat)) [] (0 : Nat), Label n break_lab (0 : Nat)]),
              False, m),
          PMATCH_ROW (fun (r : Nat) => Raise r) (fun (r : Nat) => True) fun (r : Nat) =>
            (app_list.List [Asm (Asmi (JumpReg r)) [] (0 : Nat)], True, m),
          PMATCH_ROW (fun (r : Nat) => Return r) (fun (r : Nat) => True) fun (r : Nat) =>
            (app_list.List [Asm (Asmi (JumpReg r)) [] (0 : Nat)], True, m),
          PMATCH_ROW (fun (k : Nat) => Break k) (fun (k : Nat) => True) fun (k : Nat) =>
            (app_list.List [LabAsm (Jump (Lab n (find_lab k breaks))) (int_of_num (0 : Nat)) [] (0 : Nat)], True, m),
          PMATCH_ROW (fun (k : Nat) => Continue k) (fun (k : Nat) => True) fun (k : Nat) =>
            (app_list.List [LabAsm (Jump (Lab n (find_lab k conts))) (int_of_num (0 : Nat)) [] (0 : Nat)], True, m),
          PMATCH_ROW (fun (n : Nat) => RawCall n) (fun (n : Nat) => True) fun (n : Nat) =>
            (app_list.List [LabAsm (Jump (Lab n (1 : Nat))) (int_of_num (0 : Nat)) [] (0 : Nat)], True, m),
          PMATCH_ROW (fun (dest, handler) => Call none dest handler : (Nat ⊕ Nat) × Option (prog × Nat × Nat) → prog)
            (fun (_, _) => True) fun (dest, _) => (app_list.List [compile_jump dest], True, m),
          PMATCH_ROW
            (fun (p1, (lr, (l1, (l2, (dest, handler))))) => Call (some (p1, lr, l1, l2)) dest handler :
              prog × Nat × Nat × Nat × (Nat ⊕ Nat) × Option (prog × Nat × Nat) → prog)
            (fun (_, (_, (_, (_, (_, _))))) => True) fun (p1, (lr, (l1, (l2, (dest, handler))))) =>
            let (xs, (nr1, m)) := flatten False p1 n m conts breaks;
            let «prefix» :=
              app_list.Append
                (app_list.List
                  [LabAsm (labLang.LocValue lr (Lab l1 l2)) (int_of_num (0 : Nat)) [] (0 : Nat), compile_jump dest,
                    Label l1 l2 (0 : Nat)])
                xs;
            PMATCH handler
              [PMATCH_ROW (fun (_ : Unit) => (none : Option (prog × Nat × Nat))) (fun (_ : Unit) => True)
                  fun (_ : Unit) => («prefix», nr1, m),
                PMATCH_ROW (fun (p2, (k1, k2)) => some (p2, k1, k2) : prog × Nat × Nat → Option (prog × Nat × Nat))
                  (fun (_, (_, _)) => True) fun (p2, (k1, k2)) =>
                  let (ys, (nr2, m)) := flatten False p2 n m conts breaks;
                  (app_list.Append «prefix»
                      (app_list.Append
                        (app_list.Append
                          (app_list.List
                            [LabAsm (Jump (Lab n m)) (int_of_num (0 : Nat)) [] (0 : Nat), Label k1 k2 (0 : Nat)])
                          ys)
                        (app_list.List [Label n m (0 : Nat)])),
                    nr1 ∧ nr2, m + ((1 : Nat) : Nat))],
          PMATCH_ROW (fun (r1, (r2, target)) => JumpLower r1 r2 target : Nat × Nat × Nat → prog) (fun (_, (_, _)) => True)
            fun (r1, (r2, target)) =>
            (app_list.List
                [LabAsm (JumpCmp Lower r1 (Reg r2) (Lab target (0 : Nat))) (int_of_num (0 : Nat)) [] (0 : Nat)],
              False, m),
          PMATCH_ROW
            (fun (ffi_index, (_0, (_1, (_2, (_3, lr))))) => FFI ffi_index _0 _1 _2 _3 lr :
              mlstring × Nat × Nat × Nat × Nat × Nat → prog)
            (fun (_, (_, (_, (_, (_, _))))) => True) fun (ffi_index, (_, (_, (_, (_, lr))))) =>
            (app_list.List
                [LabAsm (labLang.LocValue lr (Lab n m)) (int_of_num (0 : Nat)) [] (0 : Nat),
                  LabAsm (CallFFI ffi_index) (int_of_num (0 : Nat)) [] (0 : Nat), Label n m (0 : Nat)],
              False, m + ((1 : Nat) : Nat)),
          PMATCH_ROW (fun (i, (l1, l2)) => stackLang.LocValue i l1 l2 : Nat × Nat × Nat → prog) (fun (_, (_, _)) => True)
            fun (i, (l1, l2)) =>
            (app_list.List [LabAsm (labLang.LocValue i (Lab l1 l2)) (int_of_num (0 : Nat)) [] (0 : Nat)], False, m),
          PMATCH_ROW
            (fun (_0, (_1, (_2, (_3, (_4, ret))))) => stackLang.Install _0 _1 _2 _3 _4 ret :
              Nat × Nat × Nat × Nat × Nat × Nat → prog)
            (fun (_, (_, (_, (_, (_, _))))) => True) fun (_, (_, (_, (_, (_, ret))))) =>
            (app_list.List
                [LabAsm (labLang.LocValue ret (Lab n m)) (int_of_num (0 : Nat)) [] (0 : Nat),
                  LabAsm labLang.Install (int_of_num (0 : Nat)) [] (0 : Nat), Label n m (0 : Nat)],
              False, m + ((1 : Nat) : Nat)),
          PMATCH_ROW (fun (op, (r, ad)) => ShMemOp op r ad : memop × Nat × addr → prog) (fun (_, (_, _)) => True)
            fun (op, (r, ad)) => (app_list.List [Asm (ShareMem op r ad) [] (0 : Nat)], False, m),
          PMATCH_ROW (fun (_0 : prog) => _0) (fun (_0 : prog) => True) fun (_0 : prog) => (app_list.List [], False, m)] := by
  cases p
  case' Call ret dest exc =>
    rcases ret with _ | ⟨q, lr, l₁, l₂⟩ <;> rcases exc with _ | ⟨r, k₁, k₂⟩
  open Aux.M16PartZD in
    all_goals rw [flatten] <;> simp [PMATCH, PMATCH_ROW, rowCond, noChoice, eqChoice, unitChoice, pairEq, and_assoc]

end stack_to_lab
