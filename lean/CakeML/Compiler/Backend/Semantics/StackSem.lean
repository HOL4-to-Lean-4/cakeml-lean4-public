import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.StackLang
import CakeML.Basis.ListProgSaved

open Classical
noncomputable section
namespace stackSem
open HOL asm wordLang stackLang backend_common wordSem ffi misc

/- HOL4: result = Result ('w word_loc) | Exception ('w word_loc) | Break num |
   Continue num | Halt ('w word_loc) | TimeOut | FinalFFI final_event | Error -/
inductive result (α : Type) where
  | Result : word_loc α → result α
  | Exception : word_loc α → result α
  | Break : Nat → result α
  | Continue : Nat → result α
  | Halt : word_loc α → result α
  | TimeOut
  | FinalFFI : final_event → result α
  | Error
  deriving Inhabited

/- HOL4: result_CASE x f f0 f1 f2 f3 v f4 v0 -/
def result_CASE {α R : Type} (x : result α)
    (f f0 : word_loc α → R) (f1 f2 : Nat → R) (f3 : word_loc α → R)
    (v : R) (f4 : final_event → R) (v0 : R) : R :=
  match x with
  | .Result a => f a
  | .Exception a => f0 a
  | .Break n => f1 n
  | .Continue n => f2 n
  | .Halt a => f3 a
  | .TimeOut => v
  | .FinalFFI e => f4 e
  | .Error => v0

/- HOL4: bit_length w = if w = 0w then 0 else bit_length (w >>> 1) + 1 -/
def bit_length {α : Type} (w : word α) : Nat := if w = 0 then 0 else Nat.log2 (w2n w) + 1

def filter_bitmap {α : Type} : List Bool → List α → Option (List α × List α)
  | [], rs => some ([],rs)
  | false::bs, _::rs => filter_bitmap bs rs
  | true::bs, r::rs => (filter_bitmap bs rs).map (fun p => (r::p.1,p.2))
  | _, _ => none

def map_bitmap {α : Type} : List Bool → List α → List α → Option (List α × List α × List α)
  | [], ts, rs => some ([],ts,rs)
  | false::bs, ts, r::rs => (map_bitmap bs ts rs).map (fun p => (r::p.1,p.2.1,p.2.2))
  | true::bs, t::ts, r::rs => (map_bitmap bs ts rs).map (fun p => (t::p.1,p.2.1,p.2.2))
  | _, _, _ => none

def read_bitmap {α : Type} : List (word α) → Option (List Bool)
  | [] => none
  | w::ws => if word_msb w then (read_bitmap ws).map (fun bs => HOL.GENLIST (fun i => if HOL.fcp_index w i then true else false) (dimindex α - 1) ++ bs)
             else some (HOL.GENLIST (fun i => if HOL.fcp_index w i then true else false) (bit_length w - 1))

/- HOL4: state =
    <| regs : num |-> 'a word_loc
     ; fp_regs : num |-> word64
     ; store : store_name |-> 'a word_loc
     ; stack : ('a word_loc) list
     ; stack_space : num
     ; memory : 'a word -> 'a word_loc
     ; mdomain : ('a word) set
     ; sh_mdomain : ('a word) set
     ; bitmaps : 'a word list
     ; compile : 'c -> (num # stackLang$prog # metadata) list -> (word8 list # 'c) option
     ; compile_oracle : num -> 'c # (num # stackLang$prog # metadata) list # 'a word list
     ; code_buffer : ('a,8) buffer
     ; data_buffer : ('a,'a) buffer
     ; gc_fun : 'a gc_fun_type
     ; use_stack : bool
     ; use_store : bool
     ; use_alloc : bool
     ; clock : num
     ; code : (stackLang$prog # metadata) num_map
     ; ffi : 'ffi ffi_state
     ; ffi_save_regs : num set
     ; be : bool |> -/
structure state (α C F : Type) where
  regs : HOL.fmap Nat (word_loc α)
  fp_regs : HOL.fmap Nat word64
  store : HOL.fmap store_name (word_loc α)
  stack : List (word_loc α)
  stack_space : Nat
  memory : word α → word_loc α
  mdomain : HOL.set (word α)
  sh_mdomain : HOL.set (word α)
  bitmaps : List (word α)
  compile : C → List (Nat × stackLang.prog × metadata) → Option (List word8 × C)
  compile_oracle : Nat → C × List (Nat × stackLang.prog × metadata) × List (word α)
  code_buffer : wordSem.buffer α (Fin 8)
  data_buffer : wordSem.buffer α α
  gc_fun : gc_fun_type α
  use_stack : Bool
  use_store : Bool
  use_alloc : Bool
  clock : Nat
  code : HOL.num_map (stackLang.prog × metadata)
  ffi : ffi_state F
  ffi_save_regs : HOL.set Nat
  be : Bool

instance {α C F : Type} [Nonempty C] [Nonempty F] : Nonempty (state α C F) := by
  obtain ⟨c⟩ := (inferInstance : Nonempty C)
  obtain ⟨f⟩ := (inferInstance : Nonempty F)
  let s : state α C F := {
    regs := HOL.FEMPTY
    fp_regs := HOL.FEMPTY
    store := HOL.FEMPTY
    stack := []
    stack_space := 0
    memory := fun _ => .Loc 0 0
    mdomain := HOL.EMPTY
    sh_mdomain := HOL.EMPTY
    bitmaps := []
    compile := fun _ _ => none
    compile_oracle := fun _ => (c, [], [])
    code_buffer := default
    data_buffer := default
    gc_fun := fun _ => none
    use_stack := false
    use_store := false
    use_alloc := false
    clock := 0
    code := HOL.LN
    ffi := initial_ffi_state (fun _ _ _ _ => .Oracle_final .FFI_failed) f
    ffi_save_regs := HOL.EMPTY
    be := false }
  exact ⟨s⟩

/- HOL4: mem_store -/
def mem_store {α C F : Type} (addr : word α) (w : word_loc α) (s : state α C F) :=
  if s.mdomain addr then some {s with memory := HOL.UPDATE addr w s.memory} else none
def mem_load {α C F : Type} (addr : word α) (s : state α C F) := if s.mdomain addr then some (s.memory addr) else none
def dec_clock {α C F : Type} (s : state α C F) := {s with clock := s.clock - 1}

def get_var {α C F : Type} (v : Nat) (s : state α C F) := HOL.FLOOKUP s.regs v
def get_vars {α C F : Type} : List Nat → state α C F → Option (List (word_loc α))
  | [], _ => some []
  | v::vs, s => match get_var v s, get_vars vs s with | some x, some xs => some (x::xs) | _,_ => none
def get_fp_var {α C F : Type} (v : Nat) (s : state α C F) := HOL.FLOOKUP s.fp_regs v
def set_var {α C F : Type} (v : Nat) (x : word_loc α) (s : state α C F) := {s with regs := HOL.FUPDATE s.regs (v,x)}
def set_fp_var {α C F : Type} (v : Nat) (x : word64) (s : state α C F) := {s with fp_regs := HOL.FUPDATE s.fp_regs (v,x)}
def set_store {α C F : Type} (v : store_name) (x : word_loc α) (s : state α C F) := {s with store := HOL.FUPDATE s.store (v,x)}
def empty_env {α C F : Type} (s : state α C F) := {s with regs := HOL.FEMPTY, stack := []}
def restrict_regs {α : Type} (r : HOL.fmap Nat (word_loc α)) (keep : HOL.set Nat) : HOL.fmap Nat (word_loc α) :=
  HOL.DRESTRICT r keep

def word_exp {α C F : Type} (s : state α C F) : wordLang.exp → Option (word α)
  | .Const i => some (i2w i)
  | .Var v => match get_var v s with | some (.Word w) => some w | _ => none
  | .Lookup n => match HOL.FLOOKUP s.store n with | some (.Word w) => some w | _ => none
  | .Load a => match word_exp s a with | some w => (mem_load w s).bind (fun x => match x with | .Word w => some w | _ => none) | _ => none
  | .Op op es => let xs := es.map (word_exp s); if xs.all Option.isSome then wordSem.word_op op (xs.filterMap id) else none
  | .Shift sh a b => match word_exp s a, word_exp s b with | some w, some n => wordSem.word_sh sh w (w2n n) | _,_ => none

def get_var_imm {α C F : Type} : reg_imm → state α C F → Option (word_loc α)
  | .Reg n, s => get_var n s
  | .Imm w, _ => some (.Word (i2w w))

def set_word {α C F : Type} (r : Nat) (w : word α) (s : state α C F) := set_var r (.Word w) s
def assign {α C F : Type} (reg : Nat) (exp : wordLang.exp) (s : state α C F) := (word_exp s exp).map (fun w => set_word reg w s)

def sh_mem_store {α C F : Type} (r : Nat) (a : word α) (s : state α C F) : Option (result α) × state α C F :=
  match get_var r s with
  | some (.Word w) => if s.sh_mdomain a then match call_FFI s.ffi (SharedMem MappedWrite) [0] (word_to_bytes w False ++ word_to_bytes a False) with | FFI_final e => (some (.FinalFFI e),s) | FFI_return nf _ => (none,{s with ffi := nf}) else (some .Error,s)
  | _ => (some .Error,s)
def sh_mem_load {α C F : Type} (r : Nat) (a : word α) (s : state α C F) : Option (result α) × state α C F :=
  if s.sh_mdomain a then match call_FFI s.ffi (SharedMem MappedRead) [0] (word_to_bytes a False) with | FFI_final e => (some (.FinalFFI e),s) | FFI_return nf bs => (none,{s with regs := HOL.FUPDATE s.regs (r,.Word (word_of_bytes False 0 bs)), ffi := nf}) else (some .Error,s)
def sh_mem_store_byte {α C F : Type} (r : Nat) (a : word α) (s : state α C F) : Option (result α) × state α C F :=
  match get_var r s with
  | some (.Word w) => if s.sh_mdomain (HOL.byte_align a) then
      match call_FFI s.ffi (SharedMem MappedWrite) [1] ([HOL.get_byte 0 w False] ++ HOL.word_to_bytes a False) with
      | FFI_final e => (some (.FinalFFI e),s)
      | FFI_return nf _ => (none,{s with ffi := nf})
    else (some .Error,s)
  | _ => (some .Error,s)
def sh_mem_store16 {α C F : Type} (r : Nat) (a : word α) (s : state α C F) : Option (result α) × state α C F :=
  match get_var r s with
  | some (.Word w) => if s.sh_mdomain (HOL.byte_align a) then
      match call_FFI s.ffi (SharedMem MappedWrite) [2] ((HOL.word_to_bytes w False).take 2 ++ HOL.word_to_bytes a False) with
      | FFI_final e => (some (.FinalFFI e),s)
      | FFI_return nf _ => (none,{s with ffi := nf})
    else (some .Error,s)
  | _ => (some .Error,s)
def sh_mem_store32 {α C F : Type} (r : Nat) (a : word α) (s : state α C F) : Option (result α) × state α C F :=
  match get_var r s with
  | some (.Word w) => if s.sh_mdomain (HOL.byte_align a) then
      match call_FFI s.ffi (SharedMem MappedWrite) [4] ((HOL.word_to_bytes w False).take 4 ++ HOL.word_to_bytes a False) with
      | FFI_final e => (some (.FinalFFI e),s)
      | FFI_return nf _ => (none,{s with ffi := nf})
    else (some .Error,s)
  | _ => (some .Error,s)
def sh_mem_load_byte {α C F : Type} (r : Nat) (a : word α) (s : state α C F) : Option (result α) × state α C F :=
  if s.sh_mdomain (HOL.byte_align a) then
    match call_FFI s.ffi (SharedMem MappedRead) [1] (HOL.word_to_bytes a False) with
    | FFI_final e => (some (result.FinalFFI e),s)
    | FFI_return nf bs => (none,{s with regs := HOL.FUPDATE s.regs (r,.Word (HOL.word_of_bytes False 0 bs)), ffi := nf})
  else (some .Error,s)
def sh_mem_load16 {α C F : Type} (r : Nat) (a : word α) (s : state α C F) : Option (result α) × state α C F :=
  if s.sh_mdomain (HOL.byte_align a) then
    match call_FFI s.ffi (SharedMem MappedRead) [2] (HOL.word_to_bytes a False) with
    | FFI_final e => (some (.FinalFFI e),s)
    | FFI_return nf bs => (none,{s with regs := HOL.FUPDATE s.regs (r,.Word (HOL.word_of_bytes False 0 bs)), ffi := nf})
  else (some .Error,s)
def sh_mem_load32 {α C F : Type} (r : Nat) (a : word α) (s : state α C F) : Option (result α) × state α C F :=
  if s.sh_mdomain (HOL.byte_align a) then
    match call_FFI s.ffi (SharedMem MappedRead) [4] (HOL.word_to_bytes a False) with
    | FFI_final e => (some (.FinalFFI e),s)
    | FFI_return nf bs => (none,{s with regs := HOL.FUPDATE s.regs (r,.Word (HOL.word_of_bytes False 0 bs)), ffi := nf})
  else (some .Error,s)
def sh_mem_op {α C F : Type} : memop → Nat → word α → state α C F → Option (result α) × state α C F
  | .Load,r,a,s => stackSem.sh_mem_load r a s | .Store,r,a,s => stackSem.sh_mem_store r a s | .Load8,r,a,s => stackSem.sh_mem_load_byte r a s | .Store8,r,a,s => stackSem.sh_mem_store_byte r a s | .Load16,r,a,s => stackSem.sh_mem_load16 r a s | .Store16,r,a,s => stackSem.sh_mem_store16 r a s | .Load32,r,a,s => stackSem.sh_mem_load32 r a s | .Store32,r,a,s => stackSem.sh_mem_store32 r a s

/- HOL4: (full_read_bitmap bitmaps (Word w) =
     if w = 0w then NONE
     else read_bitmap (DROP (w2n (w - 1w)) bitmaps)) /\
  (full_read_bitmap bitmaps _ = NONE) -/
def full_read_bitmap {α β : Type} (bitmaps : List (word α)) : word_loc β → Option (List Bool)
  | .Word w => if w = 0 then none else read_bitmap (bitmaps.drop (w2n (w-1)))
  | _ => none

def enc_stack_fuel {α β : Type} : Nat → List (word_loc β) → List (word α) → Option (List (word_loc β))
  | _, [], _ => none
  | 0, _, _ => none
  | fuel+1, w::ws, bm => match w with
    | wordSem.Word x => if x = 0 then if ws=[] then some [] else none else match full_read_bitmap bm w with | none => none | some bs => match filter_bitmap bs ws with | none => none | some (ts,rest) => (enc_stack_fuel fuel rest bm).map (fun rs => ts ++ rs)
    | wordSem.Loc _ _ => none
/- HOL4: (enc_stack bitmaps [] = NONE) /\
  (enc_stack bitmaps (w::ws) =
     if w = Word 0w then (if ws = [] then SOME [] else NONE) else
       case full_read_bitmap bitmaps w of
       | NONE => NONE
       | SOME bs =>
          case filter_bitmap bs ws of
          | NONE => NONE
          | SOME (ts,ws') =>
              case enc_stack bitmaps ws' of
              | NONE => NONE
              | SOME rs => SOME (ts ++ rs)) -/
def enc_stack {α β : Type} (bitmaps : List (word α)) (ws : List (word_loc β)) := enc_stack_fuel (ws.length+1) ws bitmaps

def dec_stack_fuel {α β : Type} : Nat → List (word α) → List (word_loc β) → List (word_loc β) → Option (List (word_loc β))
  | _, _, _, [] => none
  | 0, _, _, _ => none
  | fuel+1, bm, ts, w::ws => match w with
    | wordSem.Word x => if x = 0 then if ts=[] ∧ ws=[] then some [wordSem.Word 0] else none else match full_read_bitmap bm w with | none => none | some bs => match map_bitmap bs ts ws with | none => none | some (hd,ts',ws') => (dec_stack_fuel fuel bm ts' ws').map (fun rest => wordSem.Word x :: hd ++ rest)
    | wordSem.Loc _ _ => none
/- HOL4: (dec_stack bitmaps _ [] = NONE) ∧
  (dec_stack bitmaps ts (w::ws) =
    if w = Word 0w then (if ts = [] ∧ ws = [] then SOME [Word 0w] else NONE) else
     case full_read_bitmap bitmaps w of
     | NONE => NONE
     | SOME bs =>
        case map_bitmap bs ts ws of
        | NONE => NONE
        | SOME (hd,ts',ws') =>
           case dec_stack bitmaps ts' ws' of
           | NONE => NONE
           | SOME rest => SOME ([w] ++ hd ++ rest)) -/
def dec_stack {α β : Type} (bitmaps : List (word α)) (ts : List (word_loc β)) (ws : List (word_loc β)) := dec_stack_fuel (ws.length+1) bitmaps ts ws

def gc {α C F : Type} (s : state α C F) : Option (state α C F) :=
  if s.stack.length < s.stack_space then none else match enc_stack s.bitmaps (s.stack.drop s.stack_space) with | none => none | some wl => match s.gc_fun (wl,s.memory,s.mdomain,s.store) with | none => none | some (wl',m,st) => (dec_stack s.bitmaps wl' (s.stack.drop s.stack_space)).map (fun stck => {s with stack := s.stack.take s.stack_space ++ stck, store := st, regs := HOL.FEMPTY, memory := m})
/- HOL4: has_space wl store =
    case (wl, FLOOKUP store NextFree, FLOOKUP store TriggerGC) of
    | (Word w, SOME (Word n), SOME (Word l)) => SOME (w2n w <= w2n (l - n))
    | _ => NONE -/
def has_space {α β : Type} (wl : word_loc α) (store : HOL.fmap store_name (word_loc β)) : Option Bool :=
  match wl, HOL.FLOOKUP store .NextFree, HOL.FLOOKUP store .TriggerGC with
  | .Word w, some (.Word n), some (.Word l) => some (w2n w ≤ w2n (l - n))
  | _,_,_ => none

def alloc {α C F : Type} (w : word α) (s : state α C F) : Option (result α) × state α C F :=
  match gc (set_store .AllocSize (.Word w) s) with
  | none => (some .Error,s)
  | some s1 => match HOL.FLOOKUP s1.store .AllocSize with
    | none => (some .Error,s1)
    | some w1 => match has_space w1 s1.store with
      | none => (some .Error,s1)
      | some true => (none,s1)
      | some false => (some (.Halt (.Word 1)), empty_env s1)

def inst {α C F : Type} (i : asm.inst) (s : state α C F) : Option (state α C F) :=
  match i with
  | .Skip => some s
  | .Const r w => assign r (.Const w) s
  | .Arith (.Binop .Or r1 r2 (.Reg r3)) =>
      if r2 = r3 then (get_var r2 s).map (fun x => set_var r1 x s)
      else assign r1 (.Op .Or [.Var r2,.Var r3]) s
  | .Arith (.Binop op r1 r2 ri) => assign r1 (.Op op [.Var r2, match ri with | .Reg r => .Var r | .Imm w => .Const w]) s
  | .Arith (.Shift sh r1 r2 ri) => assign r1 (.Shift sh (.Var r2) (match ri with | .Reg r => .Var r | .Imm w => .Const w)) s
  | .Arith (.Div r1 r2 r3) =>
      match get_vars [r3,r2] s with
      | some [.Word q,.Word w2] => if q = 0 then none else some (set_var r1 (.Word (BitVec.sdiv w2 q)) s)
      | _ => none
  | .Arith (.AddCarry r1 r2 r3 r4) =>
      match get_vars [r2,r3,r4] s with
      | some [.Word l,.Word r,.Word c] =>
          let res := w2n l + w2n r + if c = 0 then 0 else 1
          some (set_var r4 (.Word (if HOL.dimword α ≤ res then 1 else 0)) (set_var r1 (.Word (HOL.n2w res)) s))
      | _ => none
  | .Arith (.AddOverflow r1 r2 r3 r4) =>
      match get_vars [r2,r3] s with
      | some [.Word w2,.Word w3] =>
          let z := w2 + w3
          some (set_var r4 (.Word (if HOL.w2i z ≠ HOL.w2i w2 + HOL.w2i w3 then 1 else 0)) (set_var r1 (.Word z) s))
      | _ => none
  | .Arith (.SubOverflow r1 r2 r3 r4) =>
      match get_vars [r2,r3] s with
      | some [.Word w2,.Word w3] =>
          let z := w2 - w3
          some (set_var r4 (.Word (if HOL.w2i z ≠ HOL.w2i w2 - HOL.w2i w3 then 1 else 0)) (set_var r1 (.Word z) s))
      | _ => none
  | .Arith (.LongMul r1 r2 r3 r4) =>
      match get_vars [r3,r4] s with
      | some [.Word w3,.Word w4] =>
          let z := w2n w3 * w2n w4
          some (set_var r2 (.Word (HOL.n2w z)) (set_var r1 (.Word (HOL.n2w (z / HOL.dimword α))) s))
      | _ => none
  | .Arith (.LongDiv r1 r2 r3 r4 r5) =>
      match get_vars [r3,r4,r5] s with
      | some [.Word w3,.Word w4,.Word w5] =>
          let n := w2n w3 * HOL.dimword α + w2n w4
          let d := w2n w5
          if d ≠ 0 ∧ n / d < HOL.dimword α then some (set_var r1 (.Word (HOL.n2w (n/d))) (set_var r2 (.Word (HOL.n2w (n%d))) s)) else none
      | _ => none
  | .Arith (.IMul rd ra rb ro) =>
      match get_vars [ra,rb] s with
      | some [.Word a,.Word b] =>
          let z := a*b
          some (set_var ro (.Word (if HOL.w2i z ≠ HOL.w2i a * HOL.w2i b then 1 else 0)) (set_var rd (.Word z) s))
      | _ => none
  | .Arith (.IDiv rq rr ra rb) =>
      match get_vars [ra,rb] s with
      | some [.Word wa,.Word wb] =>
          let a := HOL.w2i wa
          let b := HOL.w2i wb
          let q := HOL.int_quot a b
          let wq := HOL.i2w q
          if b ≠ 0 ∧ HOL.w2i wq = q then some (set_var rq (.Word wq) (set_var rr (.Word (HOL.i2w (HOL.int_rem a b))) s)) else none
      | _ => none
  | .Mem .Load r (.Addr a off) => (word_exp s (.Op .Add [.Var a,.Const off])).bind (fun w => (mem_load w s).map (fun x => set_var r x s))
  | .Mem .Load8 r (.Addr a off) => (word_exp s (.Op .Add [.Var a,.Const off])).bind (fun w => (wordSem.mem_load_byte_aux s.memory s.mdomain (s.be = true) w).map (fun x => set_var r (.Word (HOL.w2w x)) s))
  | .Mem .Load16 _ _ => none
  | .Mem .Load32 r (.Addr a off) => (word_exp s (.Op .Add [.Var a,.Const off])).bind (fun w => (wordSem.mem_load_32 s.memory s.mdomain (s.be = true) w).map (fun x => set_var r (.Word (HOL.w2w x)) s))
  | .Mem .Store r (.Addr a off) =>
      match word_exp s (.Op .Add [.Var a,.Const off]), get_var r s with
      | some ad, some x => (mem_store ad x s).map id
      | _,_ => none
  | .Mem .Store8 r (.Addr a off) =>
      match word_exp s (.Op .Add [.Var a,.Const off]), get_var r s with
      | some ad, some (.Word w) => (wordSem.mem_store_byte_aux s.memory s.mdomain (s.be = true) ad (HOL.w2w w)).map (fun m => {s with memory := m})
      | _,_ => none
  | .Mem .Store16 _ _ => none
  | .Mem .Store32 r (.Addr a off) =>
      match word_exp s (.Op .Add [.Var a,.Const off]), get_var r s with
      | some ad, some (.Word w) => (wordSem.mem_store_32 s.memory s.mdomain (s.be = true) ad (HOL.w2w w)).map (fun m => {s with memory := m})
      | _,_ => none
  | .FP (.FPLess r d1 d2) => (get_fp_var d1 s).bind (fun f1 => (get_fp_var d2 s).map (fun f2 => set_var r (.Word (if fp64_lessThan f1 f2 then 1 else 0)) s))
  | .FP (.FPLessEqual r d1 d2) => (get_fp_var d1 s).bind (fun f1 => (get_fp_var d2 s).map (fun f2 => set_var r (.Word (if fp64_lessEqual f1 f2 then 1 else 0)) s))
  | .FP (.FPEqual r d1 d2) => (get_fp_var d1 s).bind (fun f1 => (get_fp_var d2 s).map (fun f2 => set_var r (.Word (if fp64_equal f1 f2 then 1 else 0)) s))
  | .FP (.FPMov d1 d2) => (get_fp_var d2 s).map (fun f => set_fp_var d1 f s)
  | .FP (.FPAbs d1 d2) => (get_fp_var d2 s).map (fun f => set_fp_var d1 (fp64_abs f) s)
  | .FP (.FPNeg d1 d2) => (get_fp_var d2 s).map (fun f => set_fp_var d1 (fp64_negate f) s)
  | .FP (.FPSqrt d1 d2) => (get_fp_var d2 s).map (fun f => set_fp_var d1 (fpSem.fix_NaN (fp64_sqrt .roundTiesToEven f)) s)
  | .FP (.FPAdd d1 d2 d3) => (get_fp_var d2 s).bind (fun f1 => (get_fp_var d3 s).map (fun f2 => set_fp_var d1 (fpSem.fix_NaN (fp64_add .roundTiesToEven f1 f2)) s))
  | .FP (.FPSub d1 d2 d3) => (get_fp_var d2 s).bind (fun f1 => (get_fp_var d3 s).map (fun f2 => set_fp_var d1 (fpSem.fix_NaN (fp64_sub .roundTiesToEven f1 f2)) s))
  | .FP (.FPMul d1 d2 d3) => (get_fp_var d2 s).bind (fun f1 => (get_fp_var d3 s).map (fun f2 => set_fp_var d1 (fpSem.fix_NaN (fp64_mul .roundTiesToEven f1 f2)) s))
  | .FP (.FPDiv d1 d2 d3) => (get_fp_var d2 s).bind (fun f1 => (get_fp_var d3 s).map (fun f2 => set_fp_var d1 (fpSem.fix_NaN (fp64_div .roundTiesToEven f1 f2)) s))
  | .FP (.FPFma d1 d2 d3) => (get_fp_var d1 s).bind (fun f1 => (get_fp_var d2 s).bind (fun f2 => (get_fp_var d3 s).map (fun f3 => set_fp_var d1 (fpSem.fpfma f1 f2 f3) s)))
  | .FP (.FPMovToReg r1 r2 d) => (get_fp_var d s).map (fun f => if HOL.dimindex α = 64 then set_var r1 (.Word (HOL.w2w f)) s else set_var r2 (.Word (HOL.word_extract 63 32 f)) (set_var r1 (.Word (HOL.word_extract 31 0 f)) s))
  | .FP (.FPMovFromReg d r1 r2) => if HOL.dimindex α = 64 then (get_var r1 s).bind (fun x => match x with | .Word w => some (set_fp_var d (HOL.w2w w) s) | _ => none) else match get_var r1 s,get_var r2 s with | some (.Word w1),some (.Word w2) => some (set_fp_var d (HOL.w2w (HOL.word_or (HOL.word_lsl (HOL.w2w w2 : HOL.word (Sum α α)) (HOL.dimindex α)) (HOL.w2w w1 : HOL.word (Sum α α)))) s) | _,_ => none
  | .FP (.FPToInt d1 d2) =>
      match get_fp_var d2 s with
      | none => none
      | some f => match fp64_to_int .roundTiesToEven f with
        | none => none
        | some i => let w : word32 := HOL.i2w i
          if HOL.w2i w = i then
            if HOL.dimindex α = 64 then some (set_fp_var d1 (HOL.w2w w) s)
            else (get_fp_var (d1 / 2) s).map (fun f =>
              let hl := if d1 % 2 = 1 then (63,32) else (31,0)
              set_fp_var (d1 / 2) (HOL.bit_field_insert hl.1 hl.2 w f) s)
          else none
  | .FP (.FPFromInt d1 d2) =>
      if HOL.dimindex α = 64 then
        (get_fp_var d2 s).map (fun f =>
          set_fp_var d1 (int_to_fp64 .roundTiesToEven
            (HOL.w2i (HOL.word_extract 31 0 f : word32))) s)
      else
        (get_fp_var (d2 / 2) s).map (fun v =>
          let w : HOL.word α := if d2 % 2 = 1 then HOL.word_extract 63 32 v
                   else HOL.word_extract 31 0 v
          set_fp_var d1 (int_to_fp64 .roundTiesToEven (HOL.w2i w)) s)

/- HOL4: (find_code (INL p) regs code = OPTION_MAP FST (sptree$lookup p code)) /\
  (find_code (INR r) regs code =
     case FLOOKUP regs r of
       SOME (Loc loc 0) => OPTION_MAP FST (lookup loc code)
     | other => NONE) -/
def find_code {α β γ δ : Type} : Sum Nat β → HOL.fmap β (word_loc α) → HOL.num_map (γ × δ) → Option γ
  | .inl p, _, code => (sptree.lookup p code).map Prod.fst
  | .inr r, regs, code => match HOL.FLOOKUP regs r with | some (.Loc l 0) => (sptree.lookup l code).map Prod.fst | _ => none
/- HOL4: fix_clock s (res,s1) = (res,s1 with clock := MIN s.clock s1.clock) -/
def fix_clock {α C F β D G R : Type} (s : state α C F) (x : R × state β D G) := (x.1,{x.2 with clock := min s.clock x.2.clock})
def STOP {α : Type} (x : α) := x
def get_labels : stackLang.prog → HOL.set (Nat × Nat)
  | .Seq p q => HOL.UNION (get_labels p) (get_labels q) | .If _ _ _ p q => HOL.UNION (get_labels p) (get_labels q) | .Loop p => get_labels p
  | .Call ret _ handler =>
      match ret with
      | none => HOL.EMPTY
      | some (r,_,l1,l2) =>
          HOL.UNION (HOL.INSERT (l1,l2) (get_labels r))
            (match handler with
             | none => HOL.EMPTY
             | some (r,l1,l2) => HOL.INSERT (l1,l2) (get_labels r))
  | _ => HOL.EMPTY
/- HOL4: loc_check code (l1,l2) <=>
    (l2 = 0 /\ l1 ∈ domain code) \/
    ?n e. OPTION_MAP FST (lookup n code) = SOME e /\ (l1,l2) IN get_labels e -/
def loc_check {α : Type} (code : HOL.num_map (stackLang.prog × α)) (ls : Nat × Nat) : Prop := (ls.2 = 0 ∧ (sptree.domain code) ls.1) ∨ ∃ n e, (sptree.lookup n code).map Prod.fst = some e ∧ (get_labels e) ls

def copy_words_for_pattern {α : Type} (pattern : word α) (i : Nat) (a off : word α) (bs : List (word α)) (dm : HOL.set (word α)) (m : word α → word_loc α) : Option (Nat × word α × (word α → word_loc α)) :=
  let rec go (fuel : Nat) (pattern : word α) (i : Nat) (a : word α) (m : word α → word_loc α) :=
    if fuel=0 then none else if pattern=0 then none else if pattern=1 then some (i,a,m) else if dm a ∧ i < bs.length then go (fuel-1) (pattern >>> 1) (i+1) (a+bytes_in_word) (HOL.UPDATE a (.Word (if HOL.fcp_index pattern 0 then (HOL.EL i bs)+off else HOL.EL i bs)) m) else none
  go (w2n pattern+2) pattern i a m
def copy_words_fuel {α : Type} : Nat → Nat → word α → word α → List (word α) → HOL.set (word α) → (word α → word_loc α) → Option (word α × (word α → word_loc α))
  | 0, _, _, _, _, _, _ => none
  | fuel+1, i, a, off, bs, dm, m =>
      if bs.length ≤ i then none else
        let pattern := HOL.EL i bs
        match copy_words_for_pattern pattern (i+1) a off bs dm m with
        | none => none
        | some (i1,a1,m1) =>
            if word_msb pattern then copy_words_fuel fuel i1 a1 off bs dm m1 else some (a1,m1)
def copy_words {α : Type} (i : Nat) (a off : word α) (bs : List (word α)) (dm : HOL.set (word α)) (m : word α → word_loc α) : Option (word α × (word α → word_loc α)) :=
  copy_words_fuel (bs.length + 1) i a off bs dm m
def unset_var {α C F : Type} (v : Nat) (s : state α C F) := {s with regs := HOL.fdomsub s.regs v}
def store_const_sem {α β C F : Type} (t1 t2 : Nat) (s : state α C F) : Option (result β) × state α C F :=
  if ¬ List.Pairwise (· ≠ ·) [0,1,2,3,t1,t2] then (some .Error,s) else
    match get_var 1 s, get_var 2 s, get_var 3 s with
    | some (.Word i), some (.Word a), some (.Word off) =>
      match copy_words (w2n i) a off s.bitmaps s.mdomain s.memory with
      | none => (some .Error,s)
      | some (a1,m1) =>
        let s1 := set_var 2 (.Word a1) {s with memory := m1}
        let s2 := set_var 1 (.Word 1) s1
        let s3 := set_var t2 (.Word 1) s2
        let s4 := set_var t1 (.Word 1) s3
        (none, if s.use_alloc then unset_var 0 s4 else s4)
    | _,_,_ => (some .Error,s)
/- HOL4: check_store_consts_opt t1 t2 NONE _ = T ∧
  check_store_consts_opt t1 t2 (SOME n) c =
    (OPTION_MAP FST (lookup n c) = SOME (Seq (StoreConsts t1 t2 NONE) (Return 0))) -/
def check_store_consts_opt {α : Type} (t1 t2 : Nat) : Option Nat → HOL.num_map (stackLang.prog × α) → Prop | none,_ => True | some n,c => (sptree.lookup n c).map Prod.fst = some (.Seq (.StoreConsts t1 t2 none) (.Return 0))
def dest_Seq : stackLang.prog → Option (stackLang.prog × stackLang.prog) | .Seq p q => some (p,q) | _ => none
def bad_fun_return : Option (result α) → Prop | none => True | some (.Break _) => True | some (.Continue _) => True | _ => False
def cont_loop : Option (result α) → Prop | none => True | some (.Continue n) => n=0 | _ => False
def exit_loop : Option (result α) → Option (result α) | some (.Break n) => if n=0 then none else some (.Break (n-1)) | some (.Continue n) => some (.Continue (n-1)) | r => r

/- HOL4: evaluate -/
def evaluate_fuel {α C F : Type} : Nat → stackLang.prog → state α C F → Option (result α) × state α C F
  | 0, _, s => (none,s)
  | fuel+1, p, s => match p with
  | .Skip => (none,s)
  | .Halt v => match get_var v s with | some w => (some (.Halt w),empty_env s) | none => (some .Error,s)
  | .Alloc n => if ¬ s.use_alloc then (some .Error,s) else match get_var n s with | some (.Word w) => alloc w s | _ => (some .Error,s)
  | .StoreConsts t1 t2 stub => if ¬ s.use_store ∨ (¬ s.use_alloc ∧ stub.isSome) ∨ ¬ check_store_consts_opt t1 t2 stub s.code then (some .Error,s) else store_const_sem t1 t2 s
  | .Inst i => match inst i s with | some s1 => (none,s1) | none => (some .Error,s)
  | .Get v name => if ¬ s.use_store then (some .Error,s) else match HOL.FLOOKUP s.store name with | some x => (none,set_var v x s) | none => (some .Error,s)
  | .Set name v => if ¬ s.use_store then (some .Error,s) else match get_var v s with | some x => (none,set_store name x s) | none => (some .Error,s)
  | .OpCurrHeap bop v src => if ¬ s.use_store then (some .Error,s) else match word_exp s (.Op bop [.Var src,.Lookup .CurrHeap]) with | some w => (none,set_var v (.Word w) s) | none => (some .Error,s)
  | .Tick => if s.clock = 0 then (some .TimeOut,empty_env s) else (none,dec_clock s)
  | .Seq c1 c2 => let (r,s1) := fix_clock s (evaluate_fuel fuel c1 s); if r = none then evaluate_fuel fuel c2 s1 else (r,s1)
  | .Return n => match get_var n s with | some (.Loc l1 l2) => (some (.Result (.Loc l1 l2)),s) | _ => (some .Error,s)
  | .Raise n => match get_var n s with | some (.Loc l1 l2) => (some (.Exception (.Loc l1 l2)),s) | _ => (some .Error,s)
  | .Break n => (some (.Break n),s)
  | .Continue n => (some (.Continue n),s)
  | .If c r ri p1 p2 => match get_var r s with | none => (some .Error,s) | some x => match get_var_imm ri s with | none => (some .Error,s) | some y => match wordSem.word_cmp c x y with | some h => if h then evaluate_fuel fuel p1 s else evaluate_fuel fuel p2 s | none => (some .Error,s)
  | .Loop body => let (r,s1) := fix_clock s (evaluate_fuel fuel body s); if cont_loop r then if s1.clock=0 then (some .TimeOut,empty_env s1) else evaluate_fuel fuel (.Loop body) (dec_clock s1) else (exit_loop r,s1)
  | .JumpLower r1 r2 dest =>
      match get_var r1 s,get_var r2 s with
      | some (.Word x),some (.Word y) =>
          if HOL.word_lo x y then
            match find_code (.inl dest) s.regs s.code with
            | some q =>
                if s.clock=0 then (some .TimeOut,empty_env s) else
                  let z := evaluate_fuel fuel q (dec_clock s)
                  if bad_fun_return z.1 then (some .Error,z.2) else z
            | none => (some .Error,s)
          else (none,s)
      | _,_ => (some .Error,s)
  | .RawCall dest =>
      match sptree.lookup dest s.code with
      | none => (some .Error,s)
      | some (q,_) =>
          match dest_Seq q with
          | none => (some .Error,s)
          | some (_,body) =>
              if s.clock=0 then (some .TimeOut,empty_env s) else
                let z := evaluate_fuel fuel body (dec_clock s)
                if bad_fun_return z.1 then (some .Error,z.2) else z
  | .Call ret dest handler =>
      match ret with
      | none =>
          match find_code dest s.regs s.code with
          | none => (some .Error,s)
          | some q =>
              if handler.isSome then (some .Error,s) else
              if s.clock=0 then (some .TimeOut,empty_env s) else
                let s0 := dec_clock s
                let z := fix_clock s0 (evaluate_fuel fuel q s0)
                if bad_fun_return z.1 then (some .Error,z.2) else z
      | some (ret_handler,link_reg,l1,l2) =>
          match find_code dest (HOL.fdomsub s.regs link_reg) s.code with
          | none => (some .Error,s)
          | some q =>
              if s.clock=0 then (some .TimeOut,empty_env s) else
                let s0 := set_var link_reg (.Loc l1 l2) s
                let s1 := dec_clock s0
                let z := fix_clock s1 (evaluate_fuel fuel q s1)
                match z.1 with
                | some (.Result x) =>
                    if x ≠ .Loc l1 l2 then (some .Error,z.2)
                    else evaluate_fuel fuel ret_handler z.2
                | some (.Exception x) =>
                    match handler with
                    | none => (some (.Exception x),z.2)
                    | some (h,hl1,hl2) =>
                        if x ≠ .Loc hl1 hl2 then (some .Error,z.2)
                        else evaluate_fuel fuel h z.2
                | none | some (.Break _) | some (.Continue _) => (some .Error,z.2)
                | r => (r,z.2)
  | .DataBufferWrite r1 r2 =>
      if ¬ s.use_stack then (some .Error,s) else
      match get_var r1 s,get_var r2 s with
      | some (.Word w1),some (.Word w2) =>
          match buffer_write s.data_buffer w1 w2 with
          | some db => (none,{s with data_buffer := db})
          | none => (some .Error,s)
      | _,_ => (some .Error,s)
  | .FFI index ptr len ptr2 len2 _ =>
      match get_var len s,get_var ptr s,get_var len2 s,get_var ptr2 s with
      | some (.Word w),some (.Word w2),some (.Word w3),some (.Word w4) =>
          match misc.read_bytearray w2 (w2n w)
              (wordSem.mem_load_byte_aux s.memory s.mdomain (s.be = true)),
            misc.read_bytearray w4 (w2n w3)
              (wordSem.mem_load_byte_aux s.memory s.mdomain (s.be = true)) with
          | some bytes, some bytes2 =>
              match call_FFI s.ffi (.ExtCall index) bytes bytes2 with
              | .FFI_final outcome => (some (.FinalFFI outcome),s)
              | .FFI_return new_ffi new_bytes =>
                  let m := wordSem.write_bytearray w4 new_bytes s.memory s.mdomain (s.be = true)
                  let regs1 := restrict_regs s.regs s.ffi_save_regs;
                  let s' := {s with memory := m}
                  let s'' := {s' with regs := regs1}
                  let s''' := {s'' with fp_regs := HOL.FEMPTY}
                  (none,{s''' with ffi := new_ffi})
          | _,_ => (some .Error,s)
      | _,_,_,_ => (some .Error,s)
  | .LocValue r l1 l2 =>
      if loc_check s.code (l1,l2) then (none,set_var r (.Loc l1 l2) s)
      else (some .Error,s)
  | .Install ptr len cptr dptr dptr_end _ =>
      match code_buffer_install (get_var ptr s) (get_var len s) (get_var cptr s)
          (wordSem.mem_load_byte_aux s.memory s.mdomain (s.be = true)) s.code_buffer with
      | none => (some .Error,s)
      | some (bytes,cb) =>
          match get_var dptr s, get_var dptr_end s with
          | some (.Word dptrw), some (.Word dptr_endw) =>
              let (cfg,progs,bm) := s.compile_oracle 0
              match (if s.use_stack then buffer_flush s.data_buffer dptrw dptr_endw
                     else some (bm,s.data_buffer)) with
              | none => (some .Error,s)
              | some (data,db) =>
                  let new_oracle := misc.shift_seq 1 s.compile_oracle
                  match s.compile cfg progs, progs with
                  | some (bytes',cfg'), (k,_,_)::_ =>
                      if bytes = bytes' ∧ data = bm ∧ (new_oracle 0).1 = cfg' then
                        let s' := {s with bitmaps := s.bitmaps ++ bm}
                        let s'' := {s' with code_buffer := cb}
                        let s''' := {s'' with data_buffer := db}
                        let code' := sptree.union s'''.code (sptree.fromAList
                          (progs.map (fun (k,p,md) => (k,(p,md)))))
                        let s'''' := {s''' with code := code'}
                        let regs' := HOL.FUPDATE (restrict_regs s''''.regs s.ffi_save_regs) (ptr,wordSem.Loc k 0)
                        let s''''' := {s'''' with regs := regs'}
                        let s'''''' := {s''''' with fp_regs := HOL.FEMPTY}
                        (none,{s'''''' with compile_oracle := new_oracle})
                      else (some .Error,s)
                  | _,_ => (some .Error,s)
          | _,_ => (some .Error,s)
  | .ShMemOp op r (.Addr a off) => match word_exp s (.Op .Add [.Var a,.Const off]) with | some ad => if s.clock=0 then (some .TimeOut,empty_env s) else sh_mem_op op r ad (dec_clock s) | none => (some .Error,s)
  | .StackAlloc n => if ¬ s.use_stack then (some .Error,s) else if s.stack_space < n then (some (.Halt (.Word 2)),empty_env s) else (none,{s with stack_space := s.stack_space-n})
  | .StackFree n => if ¬ s.use_stack then (some .Error,s) else if s.stack.length < s.stack_space+n then (some .Error,empty_env s) else (none,{s with stack_space := s.stack_space+n})
  | .StackLoad r n => if ¬ s.use_stack then (some .Error,s) else let i := s.stack_space+n; if i < s.stack.length then (none,set_var r (HOL.EL i s.stack) s) else (some .Error,empty_env s)
  | .StackLoadAny r rn =>
      if ¬ s.use_stack then (some .Error,s) else
      match get_var rn s with
      | some (.Word w) =>
          let sh := backend_common.word_shift (HOL.dimindex α)
          let i := s.stack_space + w2n (w >>> sh)
          if i < s.stack.length ∧ ((w >>> sh) <<< sh = w) then
            (none,set_var r (HOL.EL i s.stack) s)
          else (some .Error,empty_env s)
      | _ => (some .Error,empty_env s)
  | .StackStore r n => if ¬ s.use_stack then (some .Error,s) else let i := s.stack_space+n; if s.stack.length ≤ i then (some .Error,empty_env s) else match get_var r s with | some x => (none,{s with stack := s.stack.set i x}) | none => (some .Error,empty_env s)
  | .StackStoreAny r rn =>
      if ¬ s.use_stack then (some .Error,s) else
      match get_var r s,get_var rn s with
      | some x, some (.Word w) =>
          let sh := backend_common.word_shift (HOL.dimindex α)
          let i := s.stack_space + w2n (w >>> sh)
          if i < s.stack.length ∧ ((w >>> sh) <<< sh = w) then
            (none,{s with stack := s.stack.set i x})
          else (some .Error,empty_env s)
      | _,_ => (some .Error,empty_env s)
  | .StackGetSize r => if ¬ s.use_stack then (some .Error,s) else (none,set_var r (.Word (HOL.n2w s.stack_space)) s)
  | .StackSetSize r =>
      if ¬ s.use_stack then (some .Error,s) else
      match get_var r s with
      | some (.Word w) =>
          if s.stack.length ≤ w2n w then (some .Error,empty_env s)
          else (none,set_var r (.Word (w <<< backend_common.word_shift (HOL.dimindex α)))
            {s with stack_space := w2n w})
      | _ => (some .Error,s)
  | .BitmapLoad r v => if ¬ s.use_stack ∨ r=v then (some .Error,s) else match get_var v s with | some (.Word w) => if s.bitmaps.length ≤ w2n w then (some .Error,s) else (none,set_var r (.Word (HOL.EL (w2n w) s.bitmaps)) s) | _ => (some .Error,s)

def evaluate_bounded {α C F : Type} (x : stackLang.prog × state α C F) : Option (result α) × state α C F :=
  evaluate_fuel (x.2.clock + sizeOf x.1 + 1) x.1 x.2

private theorem fix_clock_clock {α C F : Type} (s : state α C F) (x : Option (result α) × state α C F) :
    (fix_clock s x).2.clock ≤ s.clock := by
  simp [fix_clock]
  exact Nat.min_le_left _ _

private theorem dec_clock_fix_clock_lt {α C F : Type} (s : state α C F) (x : Option (result α) × state α C F)
    (h : (fix_clock s x).2.clock ≠ 0) : (dec_clock (fix_clock s x).2).clock < s.clock := by
  have hle := fix_clock_clock s x
  simp [dec_clock] at h ⊢
  omega

private theorem dec_clock_lt {α C F : Type} (s : state α C F) (h : s.clock ≠ 0) :
    (dec_clock s).clock < s.clock := by
  simp [dec_clock]
  have hp : 0 < s.clock := Nat.pos_of_ne_zero h
  omega

private theorem fix_clock_lt_of_lt {α C F : Type} (s t : state α C F)
    (x : Option (result α) × state α C F) (h : t.clock < s.clock) :
    (fix_clock t x).2.clock < s.clock := by
  have hle := fix_clock_clock t x
  omega

private theorem lex_of_le_of_lt {a b n m : Nat} (h : a ≤ b) (hn : n < m) :
    Prod.Lex Nat.lt Nat.lt (a,n) (b,m) := by
  by_cases e : a = b
  · subst b
    exact Prod.Lex.right _ hn
  · apply Prod.Lex.left
    exact Nat.lt_of_le_of_ne h e

/- HOL4: evaluate equations for every stackLang instruction -/
def evaluate {α C F : Type} : stackLang.prog × state α C F → Option (result α) × state α C F
  | (p,s) => match p with
  | .Skip => (none,s)
  | .Halt v => match get_var v s with | some w => (some (.Halt w),empty_env s) | none => (some .Error,s)
  | .Alloc n => if ¬ s.use_alloc then (some .Error,s) else match get_var n s with | some (.Word w) => alloc w s | _ => (some .Error,s)
  | .StoreConsts t1 t2 stub => if ¬ s.use_store ∨ (¬ s.use_alloc ∧ stub.isSome) ∨ ¬ check_store_consts_opt t1 t2 stub s.code then (some .Error,s) else store_const_sem t1 t2 s
  | .Inst i => match inst i s with | some s1 => (none,s1) | none => (some .Error,s)
  | .Get v name => if ¬ s.use_store then (some .Error,s) else match HOL.FLOOKUP s.store name with | some x => (none,set_var v x s) | none => (some .Error,s)
  | .Set name v => if ¬ s.use_store then (some .Error,s) else match get_var v s with | some x => (none,set_store name x s) | none => (some .Error,s)
  | .OpCurrHeap bop v src => if ¬ s.use_store then (some .Error,s) else match word_exp s (.Op bop [.Var src,.Lookup .CurrHeap]) with | some w => (none,set_var v (.Word w) s) | none => (some .Error,s)
  | .Tick => if s.clock = 0 then (some .TimeOut,empty_env s) else (none,dec_clock s)
  | .Seq c1 c2 => let z := fix_clock s (evaluate (c1,s)); if z.1 = none then evaluate (c2,z.2) else z
  | .Return n => match get_var n s with | some (.Loc l1 l2) => (some (.Result (.Loc l1 l2)),s) | _ => (some .Error,s)
  | .Raise n => match get_var n s with | some (.Loc l1 l2) => (some (.Exception (.Loc l1 l2)),s) | _ => (some .Error,s)
  | .Break n => (some (.Break n),s)
  | .Continue n => (some (.Continue n),s)
  | .If c r ri p1 p2 => match get_var r s with | none => (some .Error,s) | some x => match get_var_imm ri s with | none => (some .Error,s) | some y => match wordSem.word_cmp c x y with | some h => if h then evaluate (p1,s) else evaluate (p2,s) | none => (some .Error,s)
  | .Loop body => let z := fix_clock s (evaluate (body,s)); if cont_loop z.1 then if z.2.clock=0 then (some .TimeOut,empty_env z.2) else evaluate (.Loop body,dec_clock z.2) else (exit_loop z.1,z.2)
  | .JumpLower r1 r2 dest =>
      match get_var r1 s,get_var r2 s with
      | some (.Word x),some (.Word y) =>
          if HOL.word_lo x y then
            match find_code (.inl dest) s.regs s.code with
            | some q => if s.clock=0 then (some .TimeOut,empty_env s) else
                let z := evaluate (q,dec_clock s)
                if bad_fun_return z.1 then (some .Error,z.2) else z
            | none => (some .Error,s)
          else (none,s)
      | _,_ => (some .Error,s)
  | .RawCall dest =>
      match sptree.lookup dest s.code with
      | none => (some .Error,s)
      | some (q,_) => match dest_Seq q with
          | none => (some .Error,s)
          | some (_,body) => if s.clock=0 then (some .TimeOut,empty_env s) else
                let z := evaluate (body,dec_clock s)
                if bad_fun_return z.1 then (some .Error,z.2) else z
  | .Call ret dest handler =>
      match ret with
      | none =>
          match find_code dest s.regs s.code with
          | none => (some .Error,s)
          | some q => if handler.isSome then (some .Error,s) else
              if s.clock=0 then (some .TimeOut,empty_env s) else
                let s0 := dec_clock s
                let z := fix_clock s0 (evaluate (q,s0))
                if bad_fun_return z.1 then (some .Error,z.2) else z
      | some (ret_handler,link_reg,l1,l2) =>
          match find_code dest (HOL.fdomsub s.regs link_reg) s.code with
          | none => (some .Error,s)
          | some q => if s.clock=0 then (some .TimeOut,empty_env s) else
              let s0 := set_var link_reg (.Loc l1 l2) s
              let s1 := {s0 with clock := s.clock - 1}
              let z := fix_clock s1 (evaluate (q,s1))
              match z.1 with
              | some (.Result x) => if x ≠ .Loc l1 l2 then (some .Error,z.2) else evaluate (ret_handler,z.2)
              | some (.Exception x) => match handler with
                  | none => (some (.Exception x),z.2)
                  | some (h,hl1,hl2) => if x ≠ .Loc hl1 hl2 then (some .Error,z.2) else evaluate (h,z.2)
              | none | some (.Break _) | some (.Continue _) => (some .Error,z.2)
              | r => (r,z.2)
  | .DataBufferWrite r1 r2 =>
      if ¬ s.use_stack then (some .Error,s) else
      match get_var r1 s,get_var r2 s with
      | some (.Word w1),some (.Word w2) => match buffer_write s.data_buffer w1 w2 with | some db => (none,{s with data_buffer := db}) | none => (some .Error,s)
      | _,_ => (some .Error,s)
  | .FFI index ptr len ptr2 len2 _ =>
      match get_var len s,get_var ptr s,get_var len2 s,get_var ptr2 s with
      | some (.Word w),some (.Word w2),some (.Word w3),some (.Word w4) =>
          match misc.read_bytearray w2 (w2n w) (wordSem.mem_load_byte_aux s.memory s.mdomain (s.be = true)), misc.read_bytearray w4 (w2n w3) (wordSem.mem_load_byte_aux s.memory s.mdomain (s.be = true)) with
          | some bytes, some bytes2 => match call_FFI s.ffi (.ExtCall index) bytes bytes2 with
              | .FFI_final outcome => (some (.FinalFFI outcome),s)
              | .FFI_return new_ffi new_bytes => let m := wordSem.write_bytearray w4 new_bytes s.memory s.mdomain (s.be = true); let s' := {s with memory := m}; let s'' := {s' with regs := restrict_regs s.regs s.ffi_save_regs}; let s''' := {s'' with fp_regs := HOL.FEMPTY}; (none,{s''' with ffi := new_ffi})
          | _,_ => (some .Error,s)
      | _,_,_,_ => (some .Error,s)
  | .LocValue r l1 l2 => if loc_check s.code (l1,l2) then (none,set_var r (.Loc l1 l2) s) else (some .Error,s)
  | .Install ptr len cptr dptr dptr_end _ =>
      match code_buffer_install (get_var ptr s) (get_var len s) (get_var cptr s) (wordSem.mem_load_byte_aux s.memory s.mdomain (s.be = true)) s.code_buffer with
      | none => (some .Error,s)
      | some (bytes,cb) => match get_var dptr s,get_var dptr_end s with
          | some (.Word dptrw), some (.Word dptr_endw) =>
              let (cfg,progs,bm) := s.compile_oracle 0
              match (if s.use_stack then buffer_flush s.data_buffer dptrw dptr_endw else some (bm,s.data_buffer)) with
              | none => (some .Error,s)
              | some (data,db) => let new_oracle := misc.shift_seq 1 s.compile_oracle
                  match s.compile cfg progs, progs with
                  | some (bytes',cfg'), (k,_,_)::_ => if bytes = bytes' ∧ data = bm ∧ (new_oracle 0).1 = cfg' then
                      let s' := {s with bitmaps := s.bitmaps ++ bm}; let s'' := {s' with code_buffer := cb}; let s''' := {s'' with data_buffer := db}; let code' := sptree.union s'''.code (sptree.fromAList (progs.map (fun (k,p,md) => (k,(p,md))))); let s'''' := {s''' with code := code'}; let regs' := HOL.FUPDATE (restrict_regs s''''.regs s.ffi_save_regs) (ptr,wordSem.Loc k 0); let s''''' := {s'''' with regs := regs'}; let s'''''' := {s''''' with fp_regs := HOL.FEMPTY}; (none,{s'''''' with compile_oracle := new_oracle})
                    else (some .Error,s)
                  | _,_ => (some .Error,s)
          | _,_ => (some .Error,s)
  | .ShMemOp op r (.Addr a off) => match word_exp s (.Op .Add [.Var a,.Const off]) with | some ad => if s.clock=0 then (some .TimeOut,empty_env s) else sh_mem_op op r ad (dec_clock s) | none => (some .Error,s)
  | .StackAlloc n => if ¬ s.use_stack then (some .Error,s) else if s.stack_space < n then (some (.Halt (.Word 2)),empty_env s) else (none,{s with stack_space := s.stack_space-n})
  | .StackFree n => if ¬ s.use_stack then (some .Error,s) else if s.stack.length < s.stack_space+n then (some .Error,empty_env s) else (none,{s with stack_space := s.stack_space+n})
  | .StackLoad r n => if ¬ s.use_stack then (some .Error,s) else let i := s.stack_space+n; if i < s.stack.length then (none,set_var r (HOL.EL i s.stack) s) else (some .Error,empty_env s)
  | .StackLoadAny r rn => if ¬ s.use_stack then (some .Error,s) else match get_var rn s with | some (.Word w) => let sh := backend_common.word_shift (HOL.dimindex α); let i := s.stack_space + w2n (w >>> sh); if i < s.stack.length ∧ ((w >>> sh) <<< sh = w) then (none,set_var r (HOL.EL i s.stack) s) else (some .Error,empty_env s) | _ => (some .Error,empty_env s)
  | .StackStore r n => if ¬ s.use_stack then (some .Error,s) else let i := s.stack_space+n; if s.stack.length ≤ i then (some .Error,empty_env s) else match get_var r s with | some x => (none,{s with stack := s.stack.set i x}) | none => (some .Error,empty_env s)
  | .StackStoreAny r rn => if ¬ s.use_stack then (some .Error,s) else match get_var r s,get_var rn s with | some x, some (.Word w) => let sh := backend_common.word_shift (HOL.dimindex α); let i := s.stack_space+w2n (w >>> sh); if i < s.stack.length ∧ ((w >>> sh) <<< sh = w) then (none,{s with stack := s.stack.set i x}) else (some .Error,empty_env s) | _,_ => (some .Error,empty_env s)
  | .StackGetSize r => if ¬ s.use_stack then (some .Error,s) else (none,set_var r (.Word (HOL.n2w s.stack_space)) s)
  | .StackSetSize r => if ¬ s.use_stack then (some .Error,s) else match get_var r s with | some (.Word w) => if s.stack.length ≤ w2n w then (some .Error,empty_env s) else (none,set_var r (.Word (w <<< backend_common.word_shift (HOL.dimindex α))) {s with stack_space := w2n w}) | _ => (some .Error,s)
  | .BitmapLoad r v => if ¬ s.use_stack ∨ r=v then (some .Error,s) else match get_var v s with | some (.Word w) => if s.bitmaps.length ≤ w2n w then (some .Error,s) else (none,set_var r (.Word (HOL.EL (w2n w) s.bitmaps)) s) | _ => (some .Error,s)
termination_by x => (x.2.clock, sizeOf x.1)
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | apply lex_of_le_of_lt
      · first | exact fix_clock_clock _ _ | omega
      · omega
    | apply Prod.Lex.left
      first
      | apply fix_clock_lt_of_lt <;> simp [set_var, dec_clock] <;> omega
      | apply dec_clock_fix_clock_lt <;> simp_all [z]
      | apply dec_clock_lt <;> simp_all

def semantics {α C F : Type} (start : Nat) (s : state α C F) : ffi.behaviour :=
  let prog := stackLang.prog.Call none (.inl start) none
  if ∃ k, let res := (evaluate (prog,{s with clock := k})).1
      res ≠ some .TimeOut ∧ res ≠ some (.Result (.Loc 1 0)) ∧
      (∀ w, res ≠ some (.Halt (.Word w))) ∧ (∀ f, res ≠ some (.FinalFFI f)) then
    .Fail
  else
    match HOL.option_some (fun res => ∃ k t r outcome,
      evaluate (prog,{s with clock := k}) = (some r,t) ∧
      (match r with
       | .FinalFFI e => outcome = .FFI_outcome e
       | .Halt w => outcome = if w = .Word 0 then .Success else .Resource_limit_hit
       | .Result _ => outcome = .Success
       | _ => False) ∧ res = .Terminate outcome t.ffi.io_events) with
    | some res => res
    | none => .Diverge (HOL.build_lprefix_lub
        (HOL.IMAGE (fun k => HOL.llist.fromList
          (evaluate (prog,{s with clock := k})).2.ffi.io_events) HOL.UNIV))
def read_stack {α C F : Type} (s : state α C F) := s.stack
def read_stack_space {α C F : Type} (s : state α C F) := s.stack_space

/- HOL4: (∀f0 a0. result_size f0 (Result a0) = 1 + word_loc_size f0 a0) ∧
  (∀f0 a0. result_size f0 (Exception a0) = 1 + word_loc_size f0 a0) ∧
  (∀f0 a0. result_size f0 (Break a0) = 1 + a0) ∧
  (∀f0 a0. result_size f0 (Continue a0) = 1 + a0) ∧
  (∀f0 a0. result_size f0 (Halt a0) = 1 + word_loc_size f0 a0) ∧
  (∀f0. result_size f0 TimeOut = 0) ∧
  (∀f0 a0. result_size f0 (FinalFFI a0) = 1 + final_event_size a0) ∧
  ∀f0. result_size f0 Error = 0 -/
def result_size {α : Type} (f : α → Nat) : result α → Nat
  | .Result w | .Exception w | .Halt w => 1 + wordSem.word_loc_size f w
  | .Break n | .Continue n => 1 + n
  | .FinalFFI e => 1 + ffi.final_event_size e
  | .TimeOut | .Error => 0

/- HOL4: state_size f0 f1 f2
  (state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21) =
  1 + (fmap_size (λk. 0) (λv. 1 + word_loc_size f0 v) a0 +
  (fmap_size (λk. 0) (λv. 1 + w2n v) a1 +
  (fmap_size (λk. 0) (λv. 1 + word_loc_size f0 v) a2 +
  (list_size (word_loc_size f0) a3 + (a4 + (list_size w2n a8 +
  (buffer_size f0 (bit0_size (bit0_size (bit0_size one_size))) a11 +
  (buffer_size f0 f0 a12 + (bool_size a14 + (bool_size a15 +
  (bool_size a16 + (a17 + (spt_size (pair_size prog_size metadata_size) a18 +
  (ffi_state_size f2 a19 + bool_size a21)))))))))))))) -/
def state_size {α C F : Type} (f : α → Nat) (_ : C → Nat) (g : F → Nat)
    (s : state α C F) : Nat :=
  1 + HOL.fmap_size (fun _ => 0) (fun v => 1 + wordSem.word_loc_size f v) s.regs +
    HOL.fmap_size (fun _ => 0) (fun v => 1 + HOL.w2n v) s.fp_regs +
    HOL.fmap_size (fun _ => 0) (fun v => 1 + wordSem.word_loc_size f v) s.store +
    HOL.list_size (wordSem.word_loc_size f) s.stack + s.stack_space +
    HOL.list_size HOL.w2n s.bitmaps +
    wordSem.buffer_size f (fun _ => 0) s.code_buffer + wordSem.buffer_size f f s.data_buffer +
    HOL.bool_size s.use_stack + HOL.bool_size s.use_store + HOL.bool_size s.use_alloc +
    s.clock + sptree.spt_size (HOL.pair_size stackLang.prog_size backend_common.metadata_size) s.code +
    ffi.ffi_state_size g s.ffi + HOL.bool_size s.be

/- HOL4: state_CASE
  (state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21) f =
  f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 -/
def state_CASE {α C F R : Type} (s : state α C F)
    (f : HOL.fmap Nat (word_loc α) → HOL.fmap Nat word64 →
      HOL.fmap store_name (word_loc α) → List (word_loc α) → Nat →
      (word α → word_loc α) → HOL.set (word α) → HOL.set (word α) → List (word α) →
      (C → List (Nat × stackLang.prog × metadata) → Option (List word8 × C)) →
      (Nat → C × List (Nat × stackLang.prog × metadata) × List (word α)) →
      wordSem.buffer α (Fin 8) → wordSem.buffer α α → gc_fun_type α →
      Bool → Bool → Bool → Nat → HOL.num_map (stackLang.prog × metadata) →
      ffi_state F → HOL.set Nat → Bool → R) : R :=
  f s.regs s.fp_regs s.store s.stack s.stack_space s.memory s.mdomain s.sh_mdomain
    s.bitmaps s.compile s.compile_oracle s.code_buffer s.data_buffer s.gc_fun
    s.use_stack s.use_store s.use_alloc s.clock s.code s.ffi s.ffi_save_regs s.be

namespace state
/- HOL4: stackSem$recordtype.state.seldef.regs_fupd; s with regs updated_by f -/
def regs_fupd {α C F : Type} (f : HOL.fmap Nat (word_loc α) → HOL.fmap Nat (word_loc α)) (s : state α C F) := {s with regs := f s.regs}
/- HOL4: stackSem$recordtype.state.seldef.fp_regs_fupd; s with fp_regs updated_by f -/
def fp_regs_fupd {α C F : Type} (f : HOL.fmap Nat word64 → HOL.fmap Nat word64) (s : state α C F) := {s with fp_regs := f s.fp_regs}
/- HOL4: stackSem$recordtype.state.seldef.store_fupd; s with store updated_by f -/
def store_fupd {α C F : Type} (f : HOL.fmap store_name (word_loc α) → HOL.fmap store_name (word_loc α)) (s : state α C F) := {s with store := f s.store}
/- HOL4: stackSem$recordtype.state.seldef.stack_fupd; s with stack updated_by f -/
def stack_fupd {α C F : Type} (f : List (word_loc α) → List (word_loc α)) (s : state α C F) := {s with stack := f s.stack}
/- HOL4: stackSem$recordtype.state.seldef.stack_space_fupd; s with stack_space updated_by f -/
def stack_space_fupd {α C F : Type} (f : Nat → Nat) (s : state α C F) := {s with stack_space := f s.stack_space}
/- HOL4: stackSem$recordtype.state.seldef.memory_fupd; s with memory updated_by f -/
def memory_fupd {α C F : Type} (f : (word α → word_loc α) → (word α → word_loc α)) (s : state α C F) := {s with memory := f s.memory}
/- HOL4: stackSem$recordtype.state.seldef.mdomain_fupd; s with mdomain updated_by f -/
def mdomain_fupd {α C F : Type} (f : HOL.set (word α) → HOL.set (word α)) (s : state α C F) := {s with mdomain := f s.mdomain}
/- HOL4: stackSem$recordtype.state.seldef.sh_mdomain_fupd; s with sh_mdomain updated_by f -/
def sh_mdomain_fupd {α C F : Type} (f : HOL.set (word α) → HOL.set (word α)) (s : state α C F) := {s with sh_mdomain := f s.sh_mdomain}
/- HOL4: stackSem$recordtype.state.seldef.bitmaps_fupd; s with bitmaps updated_by f -/
def bitmaps_fupd {α C F : Type} (f : List (word α) → List (word α)) (s : state α C F) := {s with bitmaps := f s.bitmaps}
/- HOL4: stackSem$recordtype.state.seldef.compile_fupd; s with compile updated_by f -/
def compile_fupd {α C F : Type}
    (f : (C → List (Nat × stackLang.prog × metadata) → Option (List word8 × C)) →
      (C → List (Nat × stackLang.prog × metadata) → Option (List word8 × C)))
    (s : state α C F) := {s with compile := f s.compile}
/- HOL4: stackSem$recordtype.state.seldef.compile_oracle_fupd; s with compile_oracle updated_by f -/
def compile_oracle_fupd {α C F : Type}
    (f : (Nat → C × List (Nat × stackLang.prog × metadata) × List (word α)) →
      (Nat → C × List (Nat × stackLang.prog × metadata) × List (word α)))
    (s : state α C F) := {s with compile_oracle := f s.compile_oracle}
/- HOL4: stackSem$recordtype.state.seldef.code_buffer_fupd; s with code_buffer updated_by f -/
def code_buffer_fupd {α C F : Type} (f : wordSem.buffer α (Fin 8) → wordSem.buffer α (Fin 8)) (s : state α C F) := {s with code_buffer := f s.code_buffer}
/- HOL4: stackSem$recordtype.state.seldef.data_buffer_fupd; s with data_buffer updated_by f -/
def data_buffer_fupd {α C F : Type} (f : wordSem.buffer α α → wordSem.buffer α α) (s : state α C F) := {s with data_buffer := f s.data_buffer}
/- HOL4: stackSem$recordtype.state.seldef.gc_fun_fupd; s with gc_fun updated_by f -/
def gc_fun_fupd {α C F : Type} (f : gc_fun_type α → gc_fun_type α) (s : state α C F) := {s with gc_fun := f s.gc_fun}
/- HOL4: stackSem$recordtype.state.seldef.use_stack_fupd; s with use_stack updated_by f -/
def use_stack_fupd {α C F : Type} (f : Bool → Bool) (s : state α C F) := {s with use_stack := f s.use_stack}
/- HOL4: stackSem$recordtype.state.seldef.use_store_fupd; s with use_store updated_by f -/
def use_store_fupd {α C F : Type} (f : Bool → Bool) (s : state α C F) := {s with use_store := f s.use_store}
/- HOL4: stackSem$recordtype.state.seldef.use_alloc_fupd; s with use_alloc updated_by f -/
def use_alloc_fupd {α C F : Type} (f : Bool → Bool) (s : state α C F) := {s with use_alloc := f s.use_alloc}
/- HOL4: stackSem$recordtype.state.seldef.clock_fupd; s with clock updated_by f -/
def clock_fupd {α C F : Type} (f : Nat → Nat) (s : state α C F) := {s with clock := f s.clock}
/- HOL4: stackSem$recordtype.state.seldef.code_fupd; s with code updated_by f -/
def code_fupd {α C F : Type} (f : HOL.num_map (stackLang.prog × metadata) → HOL.num_map (stackLang.prog × metadata)) (s : state α C F) := {s with code := f s.code}
/- HOL4: stackSem$recordtype.state.seldef.ffi_fupd; s with ffi updated_by f -/
def ffi_fupd {α C F G : Type} (f : ffi_state F → ffi_state G) (s : state α C F) : state α C G :=
  { regs := s.regs, fp_regs := s.fp_regs, store := s.store, stack := s.stack,
    stack_space := s.stack_space, memory := s.memory, mdomain := s.mdomain,
    sh_mdomain := s.sh_mdomain, bitmaps := s.bitmaps, compile := s.compile,
    compile_oracle := s.compile_oracle, code_buffer := s.code_buffer,
    data_buffer := s.data_buffer, gc_fun := s.gc_fun, use_stack := s.use_stack,
    use_store := s.use_store, use_alloc := s.use_alloc, clock := s.clock,
    code := s.code, ffi := f s.ffi, ffi_save_regs := s.ffi_save_regs, be := s.be }
/- HOL4: stackSem$recordtype.state.seldef.ffi_save_regs_fupd; s with ffi_save_regs updated_by f -/
def ffi_save_regs_fupd {α C F : Type} (f : HOL.set Nat → HOL.set Nat) (s : state α C F) := {s with ffi_save_regs := f s.ffi_save_regs}
/- HOL4: stackSem$recordtype.state.seldef.be_fupd; s with be updated_by f -/
def be_fupd {α C F : Type} (f : Bool → Bool) (s : state α C F) := {s with be := f s.be}
end state

private abbrev state_repr (α C F : Type) :=
  HOL.fmap Nat (word_loc α) × HOL.fmap Nat word64 × HOL.fmap store_name (word_loc α) ×
  List (word_loc α) × Nat × (word α → word_loc α) × HOL.set (word α) ×
  HOL.set (word α) × List (word α) ×
  (C → List (Nat × stackLang.prog × metadata) → Option (List word8 × C)) ×
  (Nat → C × List (Nat × stackLang.prog × metadata) × List (word α)) ×
  wordSem.buffer α (Fin 8) × wordSem.buffer α α × gc_fun_type α ×
  Bool × Bool × Bool × Nat × HOL.num_map (stackLang.prog × metadata) × ffi_state F × HOL.set Nat × Bool

/- HOL4: (∀a. state_ABS (state_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ state_REP (state_ABS r) = r -/
opaque state_bij {α C F : Type} : HOL.Aux.DatatypeBijection (state_repr α C F) (state α C F) := {
  abs := fun (a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21) =>
    ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21⟩
  rep := fun s =>
    (s.regs,s.fp_regs,s.store,s.stack,s.stack_space,s.memory,s.mdomain,s.sh_mdomain,
     s.bitmaps,s.compile,s.compile_oracle,s.code_buffer,s.data_buffer,s.gc_fun,
     s.use_stack,s.use_store,s.use_alloc,s.clock,s.code,s.ffi,s.ffi_save_regs,s.be)
  abs_rep := by intro s; cases s; rfl
  rep_abs := by
    intro r
    rcases r with ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21⟩
    rfl
}
/- HOL4: stackSem$state_ABS -/
def state_ABS {α C F : Type} := (state_bij (α := α) (C := C) (F := F)).abs
/- HOL4: stackSem$state_REP -/
def state_REP {α C F : Type} := (state_bij (α := α) (C := C) (F := F)).rep
/- HOL4: state_CONS = state_ABS -/
abbrev state_CONS {α C F : Type} := state_ABS (α := α) (C := C) (F := F)

private abbrev result_repr (α : Type) :=
  Sum (word_loc α) (Sum (word_loc α) (Sum Nat (Sum Nat (Sum (word_loc α) (Sum Unit (Sum final_event Unit))))))

/- HOL4: (∀a. result_ABS (result_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ result_REP (result_ABS r) = r -/
opaque result_bij {α : Type} : HOL.Aux.DatatypeBijection (result_repr α) (result α) := {
  abs := fun r => match r with
    | .inl w => .Result w
    | .inr (.inl w) => .Exception w
    | .inr (.inr (.inl n)) => .Break n
    | .inr (.inr (.inr (.inl n))) => .Continue n
    | .inr (.inr (.inr (.inr (.inl w)))) => .Halt w
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => .TimeOut
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl e)))))) => .FinalFFI e
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => .Error
  rep := fun r => match r with
    | .Result w => .inl w
    | .Exception w => .inr (.inl w)
    | .Break n => .inr (.inr (.inl n))
    | .Continue n => .inr (.inr (.inr (.inl n)))
    | .Halt w => .inr (.inr (.inr (.inr (.inl w))))
    | .TimeOut => .inr (.inr (.inr (.inr (.inr (.inl ())))))
    | .FinalFFI e => .inr (.inr (.inr (.inr (.inr (.inr (.inl e))))))
    | .Error => .inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
  abs_rep := by intro r; cases r <;> rfl
  rep_abs := by
    intro r
    rcases r with _ | (_ | (_ | (_ | (_ | (_ | (_ | _)))))) <;> simp_all
}
/- HOL4: stackSem$result_ABS -/
def result_ABS {α : Type} := (result_bij (α := α)).abs
/- HOL4: stackSem$result_REP -/
def result_REP {α : Type} := (result_bij (α := α)).rep
/- HOL4: result_CONS = result_ABS -/
abbrev result_CONS {α : Type} := result_ABS (α := α)

end stackSem

namespace Aux.M13PartO
open stackSem

theorem get_vars_congr {α C F C' F' : Type} (xs : List Nat) (s : state α C F) (t : state α C' F')
    (h : s.regs = t.regs) : get_vars xs s = get_vars xs t := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [get_vars, get_var, h, ih]

theorem word_exp_congr {α C F C' F' : Type} (s : state α C F) (t : state α C' F')
    (h1 : s.regs = t.regs) (h2 : s.store = t.store) (h3 : s.memory = t.memory)
    (h4 : s.mdomain = t.mdomain) : ∀ e, word_exp s e = word_exp t e
  | .Const _ => by simp only [word_exp]
  | .Var _ => by simp only [word_exp, get_var, h1]
  | .Lookup _ => by simp only [word_exp, h2]
  | .Load a => by
      simp only [word_exp, word_exp_congr s t h1 h2 h3 h4 a, mem_load, h3, h4]
  | .Op op es => by
      have : es.map (word_exp s) = es.map (word_exp t) :=
        List.map_congr_left (fun e he => word_exp_congr s t h1 h2 h3 h4 e)
      simp only [word_exp, this]
  | .Shift sh a b => by
      simp only [word_exp, word_exp_congr s t h1 h2 h3 h4 a, word_exp_congr s t h1 h2 h3 h4 b]
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem he; omega)

/-- The part of the state that `inst` reads. -/
def instN {α C F : Type} (s : state α C F) : state α Unit Unit :=
  { regs := s.regs, fp_regs := s.fp_regs, store := s.store, stack := [], stack_space := 0,
    memory := s.memory, mdomain := s.mdomain, sh_mdomain := HOL.EMPTY, bitmaps := [],
    compile := fun _ _ => none, compile_oracle := fun _ => ((), [], []), code_buffer := default,
    data_buffer := default, gc_fun := fun _ => none, use_stack := false, use_store := false,
    use_alloc := false, clock := 0, code := HOL.LN,
    ffi := ⟨fun _ _ _ _ => .Oracle_final .FFI_failed, (), []⟩, ffi_save_regs := HOL.EMPTY, be := s.be }

/-- Copy to `s` the part of the state that `inst` writes. -/
def instB {α C F C' F' : Type} (s : state α C F) (t : state α C' F') : state α C F :=
  { s with regs := t.regs, fp_regs := t.fp_regs, memory := t.memory }

theorem word_exp_instN {α C F : Type} (s : state α C F) (e : wordLang.exp) :
    word_exp (instN s) e = word_exp s e := word_exp_congr (instN s) s rfl rfl rfl rfl e

theorem get_vars_instN {α C F : Type} (s : state α C F) (xs : List Nat) :
    get_vars xs (instN s) = get_vars xs s := get_vars_congr _ _ _ rfl

theorem get_var_instN {α C F : Type} (s : state α C F) (x : Nat) :
    get_var x (instN s) = get_var x s := rfl

theorem get_fp_var_instN {α C F : Type} (s : state α C F) (x : Nat) :
    get_fp_var x (instN s) = get_fp_var x s := rfl

theorem assign_form {α C F : Type} (r : Nat) (e : wordLang.exp) (s : state α C F) :
    assign r e s = (assign r e (instN s)).map (instB s) := by
  simp only [assign, word_exp_instN]
  cases word_exp s e <;> rfl

theorem inst_form {α C F : Type} (i : asm.inst) (s : state α C F) :
    inst i s = (inst i (instN s)).map (instB s) := by
  cases i with
  | Skip => rfl
  | Const r j => simp only [inst]; exact assign_form _ _ _
  | Arith a =>
    cases a with
    | Binop op r1 r2 ri =>
      cases op <;> cases ri <;> simp only [inst] <;> try exact assign_form _ _ _
      split
      · rw [get_var_instN]; cases get_var r2 s <;> rfl
      · exact assign_form _ _ _
    | Shift => simp only [inst]; exact assign_form _ _ _
    | _ =>
      simp only [inst, get_vars_instN]
      split <;> (try rfl) <;> (try (split <;> (try rfl) <;> (try (split <;> rfl))))
  | Mem m r a =>
    obtain ⟨a, off⟩ := a
    cases m <;> simp only [inst, word_exp_instN, get_var_instN] <;> (try rfl)
    · cases word_exp s (.Op .Add [.Var a, .Const off]) with
      | none => rfl
      | some w =>
        simp only [Option.bind_some, mem_load]
        show _ = ((if s.mdomain w then some (s.memory w) else none).map _).map _
        split <;> rfl
    · cases word_exp s (.Op .Add [.Var a, .Const off]) with
      | none => rfl
      | some w =>
        simp only [Option.bind_some]
        show _ = ((wordSem.mem_load_byte_aux s.memory s.mdomain (s.be = true) w).map _).map _
        cases wordSem.mem_load_byte_aux s.memory s.mdomain (s.be = true) w <;> rfl
    · cases word_exp s (.Op .Add [.Var a, .Const off]) with
      | none => rfl
      | some w =>
        simp only [Option.bind_some]
        show _ = ((wordSem.mem_load_32 s.memory s.mdomain (s.be = true) w).map _).map _
        cases wordSem.mem_load_32 s.memory s.mdomain (s.be = true) w <;> rfl
    · split
      · simp only [mem_store]; rename_i w _ _ _
        show _ = ((if s.mdomain w then _ else none).map _).map _
        split <;> rfl
      · rfl
    · split
      · rename_i ad x _ _
        show _ = ((wordSem.mem_store_byte_aux s.memory s.mdomain (s.be = true) ad (HOL.w2w x)).map _).map _
        cases wordSem.mem_store_byte_aux s.memory s.mdomain (s.be = true) ad (HOL.w2w x) <;> rfl
      · rfl
    · split
      · rename_i ad x _ _
        show _ = ((wordSem.mem_store_32 s.memory s.mdomain (s.be = true) ad (HOL.w2w x)).map _).map _
        cases wordSem.mem_store_32 s.memory s.mdomain (s.be = true) ad (HOL.w2w x) <;> rfl
      · rfl
  | FP f =>
    cases f with
    | FPMovToReg r1 r2 d =>
      simp only [inst, get_fp_var_instN]
      cases get_fp_var d s
      · rfl
      · simp only [Option.map_some]; split <;> rfl
    | FPMovFromReg d r1 r2 =>
      simp only [inst, get_var_instN]
      split
      · cases get_var r1 s with
        | none => rfl
        | some x => cases x <;> rfl
      · split <;> rfl
    | FPToInt d1 d2 =>
      simp only [inst, get_fp_var_instN]
      split
      · rfl
      · split
        · rfl
        · split
          · split
            · rfl
            · cases get_fp_var (d1/2) s <;> rfl
          · rfl
    | FPFromInt d1 d2 =>
      simp only [inst, get_fp_var_instN]
      split
      · cases get_fp_var d2 s <;> rfl
      · cases get_fp_var (d2/2) s <;> rfl
    | FPFma d1 d2 d3 =>
      simp only [inst, get_fp_var_instN]
      cases get_fp_var d1 s <;> cases get_fp_var d2 s <;> cases get_fp_var d3 s <;> rfl
    | FPMov d1 d2 => simp only [inst, get_fp_var_instN]; cases get_fp_var d2 s <;> rfl
    | FPAbs d1 d2 => simp only [inst, get_fp_var_instN]; cases get_fp_var d2 s <;> rfl
    | FPNeg d1 d2 => simp only [inst, get_fp_var_instN]; cases get_fp_var d2 s <;> rfl
    | FPSqrt d1 d2 => simp only [inst, get_fp_var_instN]; cases get_fp_var d2 s <;> rfl
    | FPLess _ d1 d2 => simp only [inst, get_fp_var_instN]; cases get_fp_var d1 s <;> cases get_fp_var d2 s <;> rfl
    | FPLessEqual _ d1 d2 => simp only [inst, get_fp_var_instN]; cases get_fp_var d1 s <;> cases get_fp_var d2 s <;> rfl
    | FPEqual _ d1 d2 => simp only [inst, get_fp_var_instN]; cases get_fp_var d1 s <;> cases get_fp_var d2 s <;> rfl
    | FPAdd _ d1 d2 => simp only [inst, get_fp_var_instN]; cases get_fp_var d1 s <;> cases get_fp_var d2 s <;> rfl
    | FPSub _ d1 d2 => simp only [inst, get_fp_var_instN]; cases get_fp_var d1 s <;> cases get_fp_var d2 s <;> rfl
    | FPMul _ d1 d2 => simp only [inst, get_fp_var_instN]; cases get_fp_var d1 s <;> cases get_fp_var d2 s <;> rfl
    | FPDiv _ d1 d2 => simp only [inst, get_fp_var_instN]; cases get_fp_var d1 s <;> cases get_fp_var d2 s <;> rfl

theorem inst_frame {α C F : Type} {i : asm.inst} {s t : state α C F} (h : inst i s = some t) :
    ∃ r f m, t = {s with regs := r, fp_regs := f, memory := m} := by
  rw [inst_form] at h
  obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨_, _, _, rfl⟩

theorem gc_frame {α C F : Type} {s t : state α C F} (h : gc s = some t) :
    ∃ k st r m, t = {s with stack := k, store := st, regs := r, memory := m} := by
  unfold gc at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.1 h
        exact ⟨_, _, _, _, rfl⟩

theorem alloc_frame {α C F : Type} (w : HOL.word α) (s : state α C F) :
    ∃ k st r m, (alloc w s).2 = {s with stack := k, store := st, regs := r, memory := m} := by
  unfold alloc
  split
  · exact ⟨_, _, _, _, rfl⟩
  · rename_i s1 h
    obtain ⟨k, st, r, m, rfl⟩ := gc_frame h
    split
    · exact ⟨_, _, _, _, rfl⟩
    · split <;> exact ⟨_, _, _, _, rfl⟩

theorem store_const_frame {α β C F : Type} (t1 t2 : Nat) (s : state α C F) :
    ∃ r m, (store_const_sem (β := β) t1 t2 s).2 = {s with regs := r, memory := m} := by
  unfold store_const_sem
  split
  · exact ⟨_, _, rfl⟩
  · split
    · split
      · exact ⟨_, _, rfl⟩
      · dsimp only
        split <;> exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

theorem call_FFI_io {F : Type} {st : ffi.ffi_state F} {n : ffi.ffiname} {c b : List HOL.word8}
    {st' : ffi.ffi_state F} {b' : List HOL.word8} (h : ffi.call_FFI st n c b = .FFI_return st' b') :
    st.io_events <+: st'.io_events := by
  unfold ffi.call_FFI at h
  split at h
  · split at h
    · split at h
      · cases h; exact List.prefix_append _ _
      · cases h
    · cases h
  · cases h; exact List.prefix_refl _

theorem sh_mem_op_frame {α C F : Type} (op : asm.memop) (r : Nat) (a : HOL.word α) (s : state α C F) :
    ∃ g f, (sh_mem_op op r a s).2 = {s with regs := g, ffi := f} ∧ s.ffi.io_events <+: f.io_events := by
  cases op <;>
    simp only [sh_mem_op, sh_mem_load, sh_mem_store, sh_mem_load_byte, sh_mem_store_byte, sh_mem_load16,
      sh_mem_store16, sh_mem_load32, sh_mem_store32] <;>
    repeat' split
  all_goals first
    | exact ⟨_, _, rfl, List.prefix_refl _⟩
    | (rename_i h; exact ⟨_, _, rfl, call_FFI_io h⟩)

/-- How a program can change the state. -/
structure Fr {α C F : Type} (s t : state α C F) : Prop where
  clock : t.clock ≤ s.clock
  consts : t.use_alloc = s.use_alloc ∧ t.use_store = s.use_store ∧
    t.use_stack = s.use_stack ∧ t.be = s.be ∧ t.gc_fun = s.gc_fun ∧ t.mdomain = s.mdomain ∧
    t.sh_mdomain = s.sh_mdomain ∧ t.compile = s.compile
  io : s.ffi.io_events <+: t.ffi.io_events
  code : ∃ n,
      t.compile_oracle = misc.shift_seq n s.compile_oracle ∧
      t.code = HOL.FOLDL sptree.union s.code
        (List.map (fun x => sptree.fromAList x.2.1) (HOL.GENLIST s.compile_oracle n)) ∧
      t.bitmaps = s.bitmaps ++ List.flatten (List.map (fun x => x.2.2) (HOL.GENLIST s.compile_oracle n))

theorem Fr.same {α C F : Type} {s t : state α C F} (hc : t.clock ≤ s.clock)
    (h : t.use_alloc = s.use_alloc ∧ t.use_store = s.use_store ∧
    t.use_stack = s.use_stack ∧ t.be = s.be ∧ t.gc_fun = s.gc_fun ∧ t.mdomain = s.mdomain ∧
    t.sh_mdomain = s.sh_mdomain ∧ t.compile = s.compile) (hi : s.ffi.io_events <+: t.ffi.io_events)
    (h1 : t.compile_oracle = s.compile_oracle) (h2 : t.code = s.code) (h3 : t.bitmaps = s.bitmaps) :
    Fr s t :=
  ⟨hc, h, hi, 0, h1, h2, by rw [h3]; exact (List.append_nil _).symm⟩

theorem Fr.refl {α C F : Type} (s : state α C F) : Fr s s :=
  .same (Nat.le_refl _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (List.prefix_refl _) rfl rfl rfl

theorem gen_add {β : Type} (f : Nat → β) (n m : Nat) :
    HOL.GENLIST f (n + m) = HOL.GENLIST f n ++ HOL.GENLIST (misc.shift_seq n f) m := by
  rw [Aux.GENLIST_eq, Aux.GENLIST_eq, Aux.GENLIST_eq, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [misc.shift_seq, Nat.add_comm]

theorem Fr.trans {α C F : Type} {s t u : state α C F} (h1 : Fr s t) (h2 : Fr t u) : Fr s u := by
  obtain ⟨a1, ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩, c1, n, d1, d2, d3⟩ := h1
  obtain ⟨a1', ⟨b1', b2', b3', b4', b5', b6', b7', b8'⟩, c1', m, d1', d2', d3'⟩ := h2
  refine ⟨Nat.le_trans a1' a1, ⟨b1'.trans b1, b2'.trans b2, b3'.trans b3, b4'.trans b4, b5'.trans b5,
    b6'.trans b6, b7'.trans b7, b8'.trans b8⟩, List.IsPrefix.trans c1 c1', n + m, ?_, ?_, ?_⟩
  · rw [d1', d1]; funext i; simp only [misc.shift_seq]; congr 1; omega
  · rw [d2', d2, d1, gen_add]; simp only [HOL.FOLDL, List.map_append, List.foldl_append]
  · rw [d3', d3, d1, gen_add]; simp only [List.map_append, List.flatten_append, List.append_assoc]

theorem wfind {α C F : Type} {P : stackLang.prog → state α C F → Prop}
    (h : ∀ p s, (∀ q t, (t.clock < s.clock ∨ (t.clock ≤ s.clock ∧ sizeOf q < sizeOf p)) → P q t) → P p s) :
    ∀ p s, P p s := by
  have key : ∀ n m p (s : state α C F), s.clock = n → sizeOf p = m → P p s := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ihn =>
      intro m
      induction m using Nat.strongRecOn with
      | _ m ihm =>
        intro p s hs hp
        apply h
        intro q t hq
        by_cases h' : t.clock < n
        · exact ihn _ h' _ _ _ rfl rfl
        · exact ihm (sizeOf q) (by omega) q t (by omega) rfl
  exact fun p s => key _ _ p s rfl rfl

theorem fix_eq {α C F R : Type} (s t : state α C F) (r : R) (h : t.clock ≤ s.clock) :
    fix_clock s (r, t) = (r, t) := by
  simp only [fix_clock, Nat.min_eq_right h]

theorem fix_eq' {α C F R : Type} (s : state α C F) (z : R × state α C F) (h : z.2.clock ≤ s.clock) :
    fix_clock s z = z := fix_eq s z.2 z.1 h

/-- Closes goals `Fr s t` where `t` is an update of `s` that keeps code, oracle and bitmaps. -/
macro "fr_same" : tactic => `(tactic|
  first
  | exact Fr.refl _
  | exact Fr.same (Nat.le_refl _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (List.prefix_refl _) rfl rfl rfl
  | exact Fr.same (Nat.sub_le _ _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (List.prefix_refl _) rfl rfl rfl)

theorem ev_fr {α C F : Type} (p : stackLang.prog) (s : state α C F) : Fr s (evaluate (p,s)).2 := by
  induction p, s using wfind with
  | _ p s ih =>
  have dec : Fr s (dec_clock s) := by fr_same
  have dlt : s.clock ≠ 0 → (dec_clock s).clock < s.clock := fun h => by
    show s.clock - 1 < s.clock; omega
  rw [evaluate.eq_def]
  cases p with
  | Alloc n =>
    dsimp only
    split
    · fr_same
    · split
      · rename_i w _
        obtain ⟨k, st, r, m, e⟩ := alloc_frame w s
        rw [e]; fr_same
      · fr_same
  | StoreConsts t1 t2 stub =>
    dsimp only
    split
    · fr_same
    · obtain ⟨r, m, e⟩ := store_const_frame (β := α) t1 t2 s
      rw [e]; fr_same
  | Inst i =>
    dsimp only
    split
    · rename_i h
      obtain ⟨r, f, m, rfl⟩ := inst_frame h
      fr_same
    · fr_same
  | Seq c1 c2 =>
    have h1 := ih c1 s (Or.inr ⟨Nat.le_refl _, by simp; omega⟩)
    dsimp only
    rw [fix_eq' _ _ h1.clock]
    split
    · exact h1.trans (ih c2 _ (Or.inr ⟨h1.clock, by simp; omega⟩))
    · exact h1
  | If c r ri p1 p2 =>
    dsimp only
    split
    · fr_same
    · split
      · fr_same
      · split
        · split
          · exact ih _ _ (Or.inr ⟨Nat.le_refl _, by simp; omega⟩)
          · exact ih _ _ (Or.inr ⟨Nat.le_refl _, by simp; omega⟩)
        · fr_same
  | Loop body =>
    have h1 := ih body s (Or.inr ⟨Nat.le_refl _, by simp⟩)
    dsimp only
    rw [fix_eq' _ _ h1.clock]
    split
    · split
      · exact h1.trans (by fr_same)
      · refine (h1.trans (?_ : Fr _ (dec_clock (evaluate (body,s)).2))).trans (ih _ _ (Or.inl ?_))
        · fr_same
        · have := h1.clock
          show (evaluate (body,s)).2.clock - 1 < s.clock
          omega
    · exact h1
  | JumpLower r1 r2 dest =>
    dsimp only
    split
    · split
      · split
        · split
          · fr_same
          · rename_i h0
            split <;> exact dec.trans (ih _ _ (Or.inl (dlt h0)))
        · fr_same
      · fr_same
    · fr_same
  | RawCall dest =>
    dsimp only
    split
    · fr_same
    · split
      · fr_same
      · split
        · fr_same
        · rename_i h0
          split <;> exact dec.trans (ih _ _ (Or.inl (dlt h0)))
  | Call ret dest handler =>
    rcases ret with _ | ⟨rh, lr, l1, l2⟩
    · dsimp only
      split
      · fr_same
      · split
        · fr_same
        · split
          · fr_same
          · rename_i q _ _ h0
            have h1 := ih q (dec_clock s) (Or.inl (dlt h0))
            rw [fix_eq' _ _ h1.clock]
            split <;> exact dec.trans h1
    · dsimp only
      split
      · fr_same
      · split
        · fr_same
        · rename_i q _ h0
          have h1 := ih q ({(set_var lr (.Loc l1 l2) s) with clock := s.clock - 1}) (Or.inl (dlt h0))
          have h2 : Fr s ({(set_var lr (.Loc l1 l2) s) with clock := s.clock - 1}) := by fr_same
          rw [fix_eq' _ _ h1.clock]
          have h3 := h2.trans h1
          have h4 : (evaluate (q,{(set_var lr (.Loc l1 l2) s) with clock := s.clock - 1})).2.clock < s.clock :=
            Nat.lt_of_le_of_lt h1.clock (dlt h0)
          split
          · split
            · exact h3
            · exact h3.trans (ih _ _ (Or.inl h4))
          · split
            · exact h3
            · split
              · exact h3
              · exact h3.trans (ih _ _ (Or.inl h4))
          all_goals exact h3
  | FFI index ptr len ptr2 len2 r =>
    dsimp only
    split
    · split
      · split
        · fr_same
        · rename_i h
          exact Fr.same (Nat.le_refl _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (call_FFI_io h) rfl rfl rfl
      · fr_same
    · fr_same
  | Install ptr len cptr dptr dptr_end r =>
    dsimp only
    split
    · fr_same
    · split
      · split
        · fr_same
        · split
          · split
            · have e : HOL.GENLIST s.compile_oracle 1 = [s.compile_oracle 0] := rfl
              refine ⟨Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, List.prefix_refl _, 1, rfl, ?_, ?_⟩
              · rw [e]
                simp only [List.map_cons, List.map_nil, HOL.FOLDL, List.foldl_cons, List.foldl_nil]
                congr 2
                exact List.map_id _
              · rw [e]
                simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
            · fr_same
          · fr_same
      · fr_same
  | ShMemOp op r ad =>
    obtain ⟨a, off⟩ := ad
    dsimp only
    split
    · rename_i w _
      split
      · fr_same
      · obtain ⟨g, f, e, hio⟩ := sh_mem_op_frame op r w (dec_clock s)
        rw [e]
        exact Fr.same (Nat.sub_le _ _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hio rfl rfl rfl
    · fr_same
  | _ =>
    dsimp only
    repeat' split
    all_goals fr_same

end Aux.M13PartO

namespace stackSem
open HOL asm wordLang stackLang backend_common wordSem ffi misc

/- HOL4: !bs xs x y. (filter_bitmap bs xs = SOME (x,y)) ==> LENGTH y <= LENGTH xs -/
theorem filter_bitmap_LENGTH {α : Type} (bs : List Bool) (xs x y : List α) :
    filter_bitmap bs xs = some (x,y) → y.length ≤ xs.length := by
  induction bs generalizing xs x with
  | nil => intro h; simp [filter_bitmap] at h; rw [h.2]; exact Nat.le_refl _
  | cons b bs ih =>
    intro h
    cases xs with
    | nil => cases b <;> simp [filter_bitmap] at h
    | cons r rs =>
      cases b with
      | false => exact Nat.le_succ_of_le (ih rs x h)
      | true =>
        obtain ⟨⟨u,v⟩, h', e⟩ := Option.map_eq_some_iff.1 h
        cases e
        exact Nat.le_succ_of_le (ih rs u h')

/- HOL4: !t1 t2 t3 x y z. (map_bitmap t1 t2 t3 = SOME (x,y,z)) ==> LENGTH y <= LENGTH t2 /\ LENGTH z <= LENGTH t3 -/
theorem map_bitmap_LENGTH {α : Type} (t1 : List Bool) (t2 t3 x y z : List α) :
    map_bitmap t1 t2 t3 = some (x,y,z) → y.length ≤ t2.length ∧ z.length ≤ t3.length := by
  induction t1 generalizing t2 t3 x with
  | nil => intro h; simp [map_bitmap] at h; rw [h.2.1, h.2.2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons b bs ih =>
    intro h
    cases t3 with
    | nil => cases b <;> cases t2 <;> simp [map_bitmap] at h
    | cons r rs =>
      cases b with
      | false =>
        rw [map_bitmap] at h
        obtain ⟨⟨u,v,w⟩, h', e⟩ := Option.map_eq_some_iff.1 h
        cases e
        have := ih _ _ _ h'
        exact ⟨this.1, Nat.le_succ_of_le this.2⟩
      | true =>
        cases t2 with
        | nil => simp [map_bitmap] at h
        | cons t ts =>
          rw [map_bitmap] at h
          obtain ⟨⟨u,v,w⟩, h', e⟩ := Option.map_eq_some_iff.1 h
          cases e
          have := ih _ _ _ h'
          exact ⟨Nat.le_succ_of_le this.1, Nat.le_succ_of_le this.2⟩

/- HOL4: fix_clock s x = (res,s1) ==> s1.clock <= s.clock -/
theorem fix_clock_IMP {α C F β D G R : Type} (s : state α C F) (x : R × state β D G)
    (res : R) (s1 : state β D G) :
    fix_clock s x = (res,s1) → s1.clock ≤ s.clock := by
  intro h
  cases x with
  | mk r t =>
      simp [fix_clock] at h
      rcases h with ⟨_, hstate⟩
      cases hstate
      exact Nat.min_le_left _ _

/- HOL4: ∀p i a f bs dm m j a1. copy_words_for_pattern p i a f bs dm m = SOME (j,a1) ⇒ i ≤ j -/
theorem copy_words_for_pattern_LESS_EQ {α : Type} (p : word α) (i : Nat) (a f : word α)
    (bs : List (word α)) (dm : HOL.set (word α)) (m : word α → word_loc α)
    (j : Nat) (a1 : word α × (word α → word_loc α)) :
    copy_words_for_pattern p i a f bs dm m = some (j,a1) → i ≤ j := by
  unfold copy_words_for_pattern
  generalize w2n p + 2 = n
  induction n generalizing p i a m with
  | zero => intro h; simp [copy_words_for_pattern.go] at h
  | succ n ih =>
    intro h
    rw [copy_words_for_pattern.go] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; exact Nat.le_refl _
        · split at h
          · exact Nat.le_of_succ_le (ih _ _ _ _ h)
          · cases h

/- HOL4: !s1 s2. (gc s1 = SOME s2) ==> s2.clock <= s1.clock -/
theorem gc_clock {α C F : Type} (s1 s2 : state α C F) :
    gc s1 = some s2 → s2.clock ≤ s1.clock := by
  intro h
  obtain ⟨_, _, _, _, rfl⟩ := _root_.Aux.M13PartO.gc_frame h
  exact Nat.le_refl _

/- HOL4: !xs s1 vs s2. (alloc x s1 = (vs,s2)) ==> s2.clock <= s1.clock -/
theorem alloc_clock {α C F δ : Type} (xs : δ) (x : word α) (s1 s2 : state α C F) (vs : Option (result α)) :
    alloc x s1 = (vs,s2) → s2.clock ≤ s1.clock := by
  intro h
  obtain ⟨_, _, _, _, e⟩ := _root_.Aux.M13PartO.alloc_frame x s1
  rw [h] at e
  dsimp only at e
  rw [e]
  exact Nat.le_refl _

/- HOL4: ∀s1 v s2. (store_const_sem t1 t2 s1 = (v,s2)) ==> s2.clock <= s1.clock -/
theorem store_const_sem_clock {α β C F : Type} (t1 t2 : Nat) (s1 s2 : state α C F) (v : Option (result β)) :
    store_const_sem t1 t2 s1 = (v,s2) → s2.clock ≤ s1.clock := by
  intro h
  obtain ⟨_, _, e⟩ := _root_.Aux.M13PartO.store_const_frame (β := β) t1 t2 s1
  rw [h] at e
  dsimp only at e
  rw [e]
  exact Nat.le_refl _

/- HOL4: inst i s = SOME s2 ==> s2.clock <= s.clock -/
theorem inst_clock {α C F : Type} (i : asm.inst) (s s2 : state α C F) :
    inst i s = some s2 → s2.clock ≤ s.clock := by
  intro h
  obtain ⟨_, _, _, rfl⟩ := _root_.Aux.M13PartO.inst_frame h
  exact Nat.le_refl _

/- HOL4: sh_mem_op op r a s = (res, s') ⇒ s'. clock ≤ s.clock -/
theorem sh_mem_op_clock {α C F : Type} (op : memop) (r : Nat) (a : word α) (s s' : state α C F)
    (res : Option (result α)) :
    sh_mem_op op r a s = (res,s') → s'.clock ≤ s.clock := by
  intro h
  obtain ⟨_, _, e, _⟩ := _root_.Aux.M13PartO.sh_mem_op_frame op r a s
  rw [h] at e
  dsimp only at e
  rw [e]
  exact Nat.le_refl _

/- HOL4: !xs s1 vs s2. (evaluate (xs,s1) = (vs,s2)) ==> s2.clock <= s1.clock -/
theorem evaluate_clock {α C F : Type} (xs : stackLang.prog) (s1 s2 : state α C F) (vs : Option (result α)) :
    evaluate (xs,s1) = (vs,s2) → s2.clock ≤ s1.clock := by
  intro h
  have := (_root_.Aux.M13PartO.ev_fr xs s1).clock
  rw [h] at this
  exact this

/- HOL4: fix_clock s (evaluate (xs,s)) = evaluate (xs,s) -/
theorem fix_clock_evaluate {α C F : Type} (xs : stackLang.prog) (s : state α C F) :
    fix_clock s (evaluate (xs,s)) = evaluate (xs,s) := by
  cases h : evaluate (xs,s) with
  | mk r s1 =>
      simp [fix_clock, h, Nat.min_eq_right (evaluate_clock xs s s1 r (by simpa [h]))]

/- HOL4: evaluate_def[compute,allow_rebind] = REWRITE_RULE [fix_clock_evaluate] evaluate_def -/
theorem evaluate_def {α C F : Type} : ∀ (p : stackLang.prog) (s : state α C F),
    evaluate (p,s) = match p with
    | .Skip => (none,s)
    | .Halt v => match get_var v s with | some w => (some (.Halt w),empty_env s) | none => (some .Error,s)
    | .Alloc n => if ¬ s.use_alloc then (some .Error,s) else match get_var n s with | some (.Word w) => alloc w s | _ => (some .Error,s)
    | .StoreConsts t1 t2 stub => if ¬ s.use_store ∨ (¬ s.use_alloc ∧ stub.isSome) ∨ ¬ check_store_consts_opt t1 t2 stub s.code then (some .Error,s) else store_const_sem t1 t2 s
    | .Inst i => match inst i s with | some s1 => (none,s1) | none => (some .Error,s)
    | .Get v name => if ¬ s.use_store then (some .Error,s) else match HOL.FLOOKUP s.store name with | some x => (none,set_var v x s) | none => (some .Error,s)
    | .Set name v => if ¬ s.use_store then (some .Error,s) else match get_var v s with | some x => (none,set_store name x s) | none => (some .Error,s)
    | .OpCurrHeap bop v src => if ¬ s.use_store then (some .Error,s) else match word_exp s (.Op bop [.Var src,.Lookup .CurrHeap]) with | some w => (none,set_var v (.Word w) s) | none => (some .Error,s)
    | .Tick => if s.clock = 0 then (some .TimeOut,empty_env s) else (none,dec_clock s)
    | .Seq c1 c2 => let z := evaluate (c1,s); if z.1 = none then evaluate (c2,z.2) else z
    | .Return n => match get_var n s with | some (.Loc l1 l2) => (some (.Result (.Loc l1 l2)),s) | _ => (some .Error,s)
    | .Raise n => match get_var n s with | some (.Loc l1 l2) => (some (.Exception (.Loc l1 l2)),s) | _ => (some .Error,s)
    | .Break n => (some (.Break n),s)
    | .Continue n => (some (.Continue n),s)
    | .If c r ri p1 p2 => match get_var r s with | none => (some .Error,s) | some x => match get_var_imm ri s with | none => (some .Error,s) | some y => match wordSem.word_cmp c x y with | some h => if h then evaluate (p1,s) else evaluate (p2,s) | none => (some .Error,s)
    | .Loop body => let z := evaluate (body,s); if cont_loop z.1 then if z.2.clock=0 then (some .TimeOut,empty_env z.2) else evaluate (.Loop body,dec_clock z.2) else (exit_loop z.1,z.2)
    | .JumpLower r1 r2 dest =>
        match get_var r1 s,get_var r2 s with
        | some (.Word x),some (.Word y) => if HOL.word_lo x y then
            match find_code (.inl dest) s.regs s.code with
            | some q => if s.clock=0 then (some .TimeOut,empty_env s) else let z := evaluate (q,dec_clock s); if bad_fun_return z.1 then (some .Error,z.2) else z
            | none => (some .Error,s)
          else (none,s)
        | _,_ => (some .Error,s)
    | .RawCall dest =>
        match sptree.lookup dest s.code with
        | none => (some .Error,s)
        | some (q,_) => match dest_Seq q with
          | none => (some .Error,s)
          | some (_,body) => if s.clock=0 then (some .TimeOut,empty_env s) else let z := evaluate (body,dec_clock s); if bad_fun_return z.1 then (some .Error,z.2) else z
    | .Call ret dest handler =>
        match ret with
        | none => match find_code dest s.regs s.code with
          | none => (some .Error,s)
          | some q => if handler.isSome then (some .Error,s) else if s.clock=0 then (some .TimeOut,empty_env s) else
              let s0 := dec_clock s; let z := evaluate (q,s0); if bad_fun_return z.1 then (some .Error,z.2) else z
        | some (ret_handler,link_reg,l1,l2) => match find_code dest (HOL.fdomsub s.regs link_reg) s.code with
          | none => (some .Error,s)
          | some q => if s.clock=0 then (some .TimeOut,empty_env s) else
              let s0 := set_var link_reg (.Loc l1 l2) s; let s1 := {s0 with clock := s.clock - 1}; let z := evaluate (q,s1)
              match z.1 with
              | some (.Result x) => if x ≠ .Loc l1 l2 then (some .Error,z.2) else evaluate (ret_handler,z.2)
              | some (.Exception x) => match handler with | none => (some (.Exception x),z.2) | some (h,hl1,hl2) => if x ≠ .Loc hl1 hl2 then (some .Error,z.2) else evaluate (h,z.2)
              | none | some (.Break _) | some (.Continue _) => (some .Error,z.2)
              | r => (r,z.2)
    | .DataBufferWrite r1 r2 => if ¬ s.use_stack then (some .Error,s) else match get_var r1 s,get_var r2 s with
      | some (.Word w1),some (.Word w2) => match buffer_write s.data_buffer w1 w2 with | some db => (none,{s with data_buffer := db}) | none => (some .Error,s)
      | _,_ => (some .Error,s)
    | .FFI index ptr len ptr2 len2 _ => match get_var len s,get_var ptr s,get_var len2 s,get_var ptr2 s with
      | some (.Word w),some (.Word w2),some (.Word w3),some (.Word w4) =>
          match misc.read_bytearray w2 (w2n w) (wordSem.mem_load_byte_aux s.memory s.mdomain (s.be = true)), misc.read_bytearray w4 (w2n w3) (wordSem.mem_load_byte_aux s.memory s.mdomain (s.be = true)) with
          | some bytes, some bytes2 => match call_FFI s.ffi (.ExtCall index) bytes bytes2 with
            | .FFI_final outcome => (some (.FinalFFI outcome),s)
            | .FFI_return new_ffi new_bytes => let m := wordSem.write_bytearray w4 new_bytes s.memory s.mdomain (s.be = true); let s' := {s with memory := m}; let s'' := {s' with regs := restrict_regs s.regs s.ffi_save_regs}; let s''' := {s'' with fp_regs := HOL.FEMPTY}; (none,{s''' with ffi := new_ffi})
          | _,_ => (some .Error,s)
      | _,_,_,_ => (some .Error,s)
    | .LocValue r l1 l2 => if loc_check s.code (l1,l2) then (none,set_var r (.Loc l1 l2) s) else (some .Error,s)
    | .Install ptr len cptr dptr dptr_end _ =>
        match code_buffer_install (get_var ptr s) (get_var len s) (get_var cptr s) (wordSem.mem_load_byte_aux s.memory s.mdomain (s.be = true)) s.code_buffer with
        | none => (some .Error,s)
        | some (bytes,cb) => match get_var dptr s,get_var dptr_end s with
          | some (.Word dptrw), some (.Word dptr_endw) =>
              let (cfg,progs,bm) := s.compile_oracle 0
              match (if s.use_stack then buffer_flush s.data_buffer dptrw dptr_endw else some (bm,s.data_buffer)) with
              | none => (some .Error,s)
              | some (data,db) => let new_oracle := misc.shift_seq 1 s.compile_oracle
                  match s.compile cfg progs, progs with
                  | some (bytes',cfg'), (k,_,_)::_ => if bytes = bytes' ∧ data = bm ∧ (new_oracle 0).1 = cfg' then
                      let s' := {s with bitmaps := s.bitmaps ++ bm}; let s'' := {s' with code_buffer := cb}; let s''' := {s'' with data_buffer := db}; let code' := sptree.union s'''.code (sptree.fromAList (progs.map (fun (k,p,md) => (k,(p,md))))); let s'''' := {s''' with code := code'}; let regs' := HOL.FUPDATE (restrict_regs s''''.regs s.ffi_save_regs) (ptr,wordSem.Loc k 0); let s''''' := {s'''' with regs := regs'}; let s'''''' := {s''''' with fp_regs := HOL.FEMPTY}; (none,{s'''''' with compile_oracle := new_oracle})
                    else (some .Error,s)
                  | _,_ => (some .Error,s)
          | _,_ => (some .Error,s)
    | .ShMemOp op r (.Addr a off) => match word_exp s (.Op .Add [.Var a,.Const off]) with | some ad => if s.clock=0 then (some .TimeOut,empty_env s) else sh_mem_op op r ad (dec_clock s) | none => (some .Error,s)
    | .StackAlloc n => if ¬ s.use_stack then (some .Error,s) else if s.stack_space < n then (some (.Halt (.Word 2)),empty_env s) else (none,{s with stack_space := s.stack_space-n})
    | .StackFree n => if ¬ s.use_stack then (some .Error,s) else if s.stack.length < s.stack_space+n then (some .Error,empty_env s) else (none,{s with stack_space := s.stack_space+n})
    | .StackLoad r n => if ¬ s.use_stack then (some .Error,s) else let i := s.stack_space+n; if i < s.stack.length then (none,set_var r (HOL.EL i s.stack) s) else (some .Error,empty_env s)
    | .StackLoadAny r rn => if ¬ s.use_stack then (some .Error,s) else match get_var rn s with | some (.Word w) => let sh := backend_common.word_shift (HOL.dimindex α); let i := s.stack_space + w2n (w >>> sh); if i < s.stack.length ∧ ((w >>> sh) <<< sh = w) then (none,set_var r (HOL.EL i s.stack) s) else (some .Error,empty_env s) | _ => (some .Error,empty_env s)
    | .StackStore r n => if ¬ s.use_stack then (some .Error,s) else let i := s.stack_space+n; if s.stack.length ≤ i then (some .Error,empty_env s) else match get_var r s with | some x => (none,{s with stack := s.stack.set i x}) | none => (some .Error,empty_env s)
    | .StackStoreAny r rn => if ¬ s.use_stack then (some .Error,s) else match get_var r s,get_var rn s with | some x, some (.Word w) => let sh := backend_common.word_shift (HOL.dimindex α); let i := s.stack_space+w2n (w >>> sh); if i < s.stack.length ∧ ((w >>> sh) <<< sh = w) then (none,{s with stack := s.stack.set i x}) else (some .Error,empty_env s) | _,_ => (some .Error,empty_env s)
    | .StackGetSize r => if ¬ s.use_stack then (some .Error,s) else (none,set_var r (.Word (HOL.n2w s.stack_space)) s)
    | .StackSetSize r => if ¬ s.use_stack then (some .Error,s) else match get_var r s with | some (.Word w) => if s.stack.length ≤ w2n w then (some .Error,empty_env s) else (none,set_var r (.Word (w <<< backend_common.word_shift (HOL.dimindex α))) {s with stack_space := w2n w}) | _ => (some .Error,s)
    | .BitmapLoad r v => if ¬ s.use_stack ∨ r=v then (some .Error,s) else match get_var v s with | some (.Word w) => if s.bitmaps.length ≤ w2n w then (some .Error,s) else (none,set_var r (.Word (HOL.EL (w2n w) s.bitmaps)) s) | _ => (some .Error,s) := by
  intro p s
  rw [evaluate.eq_def]
  cases p <;> first | rfl | simp only [fix_clock_evaluate]

/- HOL4: evaluate_ind[allow_rebind] = REWRITE_RULE [fix_clock_evaluate] evaluate_ind -/
theorem evaluate_ind {α C F : Type} : ∀ (P : stackLang.prog × state α C F → Prop),
    (∀ s, P (.Skip,s)) ∧
    (∀ v s, P (.Halt v,s)) ∧
    (∀ n s, P (.Alloc n,s)) ∧
    (∀ t1 t2 stub_opt s, P (.StoreConsts t1 t2 stub_opt,s)) ∧
    (∀ i s, P (.Inst i,s)) ∧
    (∀ v name s, P (.Get v name,s)) ∧
    (∀ name v s, P (.Set name v,s)) ∧
    (∀ binop v src s, P (.OpCurrHeap binop v src,s)) ∧
    (∀ s, P (.Tick,s)) ∧
    (∀ c1 c2 s,
      ((∀ res s1, (res,s1) = evaluate (c1,s) ∧ res = none → P (c2,s1)) ∧ P (c1,s)) →
      P (.Seq c1 c2,s)) ∧
    (∀ n s, P (.Return n,s)) ∧
    (∀ n s, P (.Raise n,s)) ∧
    (∀ n s, P (.Break n,s)) ∧
    (∀ n s, P (.Continue n,s)) ∧
    (∀ cmp r1 ri c1 c2 s,
      ((∀ v3 v4 x y v,
        (get_var r1 s,get_var_imm ri s) = (v3,v4) ∧ v3 = some x ∧ v4 = some y ∧
          wordSem.word_cmp cmp x y = some v ∧ v → P (c1,s)) ∧
      (∀ v3 v4 x y v,
        (get_var r1 s,get_var_imm ri s) = (v3,v4) ∧ v3 = some x ∧ v4 = some y ∧
          wordSem.word_cmp cmp x y = some v ∧ ¬v → P (c2,s))) →
      P (.If cmp r1 ri c1 c2,s)) ∧
    (∀ c1 s,
      ((∀ res s1, (res,s1) = evaluate (c1,s) ∧ cont_loop res ∧ s1.clock ≠ 0 →
          P (STOP (.Loop c1),dec_clock s1)) ∧ P (c1,s)) →
      P (.Loop c1,s)) ∧
    (∀ r1 r2 dest s,
      (∀ v2 v3 v5 x v13 y prog,
        (get_var r1 s,get_var r2 s) = (v2,v3) ∧ v2 = some v5 ∧ v5 = .Word x ∧
          v3 = some v13 ∧ v13 = .Word y ∧ HOL.word_lo x y ∧
          find_code (.inl dest) s.regs s.code = some prog ∧ s.clock ≠ 0 →
          P (prog,dec_clock s)) →
      P (.JumpLower r1 r2 dest,s)) ∧
    (∀ dest s,
      (∀ v2 prog md v1 v4 body,
        sptree.lookup dest s.code = some v2 ∧ v2 = (prog,md) ∧ dest_Seq prog = some v1 ∧
          v1 = (v4,body) ∧ s.clock ≠ 0 → P (body,dec_clock s)) →
      P (.RawCall dest,s)) ∧
    (∀ ret dest handler s,
      (∀ v3 ret_handler v6 link_reg v8 l1 l2 prog v1 s2 v5 x' v h v2 l1' l2',
        ret = some v3 ∧ v3 = (ret_handler,v6) ∧ v6 = (link_reg,v8) ∧ v8 = (l1,l2) ∧
          find_code dest (HOL.fdomsub s.regs link_reg) s.code = some prog ∧ s.clock ≠ 0 ∧
          evaluate (prog,dec_clock (set_var link_reg (.Loc l1 l2) s)) = (v1,s2) ∧
          v1 = some v5 ∧ v5 = .Exception x' ∧ handler = some v ∧ v = (h,v2) ∧
          v2 = (l1',l2') ∧ x' = .Loc l1' l2' → P (h,s2)) ∧
      (∀ v3 ret_handler v6 link_reg v8 l1 l2 prog v1 s2 v5 x,
        ret = some v3 ∧ v3 = (ret_handler,v6) ∧ v6 = (link_reg,v8) ∧ v8 = (l1,l2) ∧
          find_code dest (HOL.fdomsub s.regs link_reg) s.code = some prog ∧ s.clock ≠ 0 ∧
          evaluate (prog,dec_clock (set_var link_reg (.Loc l1 l2) s)) = (v1,s2) ∧
          v1 = some v5 ∧ v5 = .Result x ∧ x = .Loc l1 l2 → P (ret_handler,s2)) ∧
      (∀ v3 ret_handler v6 link_reg v8 l1 l2 prog,
        ret = some v3 ∧ v3 = (ret_handler,v6) ∧ v6 = (link_reg,v8) ∧ v8 = (l1,l2) ∧
          find_code dest (HOL.fdomsub s.regs link_reg) s.code = some prog ∧ s.clock ≠ 0 →
          P (prog,dec_clock (set_var link_reg (.Loc l1 l2) s))) ∧
      (∀ prog, ret = none ∧ find_code dest s.regs s.code = some prog ∧ handler = none ∧ s.clock ≠ 0 →
        P (prog,dec_clock s)) →
      P (.Call ret dest handler,s)) ∧
    (∀ ptr len cptr dptr dptr_end ret s, P (.Install ptr len cptr dptr dptr_end ret,s)) ∧
    (∀ op r a w s, P (.ShMemOp op r (.Addr a w),s)) ∧
    (∀ r1 r2 s, P (.DataBufferWrite r1 r2,s)) ∧
    (∀ ffi_index ptr len ptr2 len2 ret s, P (.FFI ffi_index ptr len ptr2 len2 ret,s)) ∧
    (∀ r l1 l2 s, P (.LocValue r l1 l2,s)) ∧
    (∀ n s, P (.StackAlloc n,s)) ∧
    (∀ n s, P (.StackFree n,s)) ∧
    (∀ r n s, P (.StackLoad r n,s)) ∧
    (∀ r rn s, P (.StackLoadAny r rn,s)) ∧
    (∀ r n s, P (.StackStore r n,s)) ∧
    (∀ r rn s, P (.StackStoreAny r rn,s)) ∧
    (∀ r s, P (.StackGetSize r,s)) ∧
    (∀ r s, P (.StackSetSize r,s)) ∧
    (∀ r v s, P (.BitmapLoad r v,s)) →
    ∀ v v1, P (v,v1) := by
  rintro P ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,hSeq,h11,h12,h13,h14,hIf,hLoop,hJump,hRaw,hCall,h20,h21,h22,h23,
    h24,h25,h26,h27,h28,h29,h30,h31,h32,h33⟩ p s
  have ck : ∀ (q : stackLang.prog) (t : state α C F), (evaluate (q,t)).2.clock ≤ t.clock :=
    fun q t => evaluate_clock q t _ _ rfl
  refine _root_.Aux.M13PartO.wfind (P := fun p s => P (p,s)) ?_ p s
  intro p s ih
  have dlt : s.clock ≠ 0 → (dec_clock s).clock < s.clock := fun h => by
    show s.clock - 1 < s.clock; omega
  cases p with
  | Seq c1 c2 =>
    refine hSeq _ _ _ ⟨?_, ih _ _ (Or.inr ⟨Nat.le_refl _, by simp; omega⟩)⟩
    rintro res s1 ⟨e, _⟩
    exact ih _ _ (Or.inr ⟨evaluate_clock _ _ _ _ e.symm, by simp; omega⟩)
  | If c r ri p1 p2 =>
    refine hIf _ _ _ _ _ _ ⟨?_, ?_⟩
    · intros; exact ih _ _ (Or.inr ⟨Nat.le_refl _, by simp; omega⟩)
    · intros; exact ih _ _ (Or.inr ⟨Nat.le_refl _, by simp; omega⟩)
  | Loop body =>
    refine hLoop _ _ ⟨?_, ih _ _ (Or.inr ⟨Nat.le_refl _, by simp⟩)⟩
    rintro res s1 ⟨e, _, h0⟩
    have := evaluate_clock _ _ _ _ e.symm
    exact ih _ _ (Or.inl (by show s1.clock - 1 < s.clock; omega))
  | JumpLower r1 r2 dest =>
    refine hJump _ _ _ _ ?_
    rintro _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, h0⟩
    exact ih _ _ (Or.inl (dlt h0))
  | RawCall dest =>
    refine hRaw _ _ ?_
    rintro _ _ _ _ _ _ ⟨_, _, _, _, h0⟩
    exact ih _ _ (Or.inl (dlt h0))
  | Call ret dest handler =>
    refine hCall _ _ _ _ ⟨?_, ?_, ?_, ?_⟩
    · rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, h0, e, _⟩
      exact ih _ _ (Or.inl (Nat.lt_of_le_of_lt (evaluate_clock _ _ _ _ e) (dlt h0)))
    · rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, h0, e, _⟩
      exact ih _ _ (Or.inl (Nat.lt_of_le_of_lt (evaluate_clock _ _ _ _ e) (dlt h0)))
    · rintro _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, h0⟩
      exact ih _ _ (Or.inl (dlt h0))
    · rintro _ ⟨_, _, _, h0⟩
      exact ih _ _ (Or.inl (dlt h0))
  | ShMemOp op r ad => obtain ⟨a, w⟩ := ad; exact h21 _ _ _ _ _
  | _ => simp only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h11,h12,h13,h14,h20,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33]

end stackSem
