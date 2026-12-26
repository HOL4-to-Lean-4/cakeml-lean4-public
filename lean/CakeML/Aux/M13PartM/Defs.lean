/-
  Verbatim copies of the relations defined at the start of
  `WordToStackProof.lean`.  That file imports the helper files, so they cannot mention its
  definitions; the copies are definitionally equal to them, and every theorem about a copy is
  used there through that equality.
-/
import CakeML.Aux.M13PartM.Basics
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.Semantics.WordProps

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

def index_list {α : Type} : List α → Nat → List (Nat × α)
  | [], _ => []
  | x :: xs, n => (n + xs.length, x) :: index_list xs n

def bitmap_chunk_bits {α : Type} : List (Prop × Int) → HOL.word α
  | [] => 1
  | (b, _) :: ws => let res := bitmap_chunk_bits ws <<< 1; if b then res + 1 else res

def bitmap_chunk {α : Type} (ws : List (Prop × Int)) : List (HOL.word α) :=
  bitmap_chunk_bits ws :: ws.map (fun p => HOL.i2w p.2)

def bitmap_consts {α : Type} (ws : List (Prop × Int)) (ws_len : Nat) : List (HOL.word α) :=
  let d := HOL.dimindex α - 1
  if ws_len < d ∨ d = 0 then bitmap_chunk ws
  else bitmap_chunk (ws.take d) ++ bitmap_consts (ws.drop d) (ws_len - d)
termination_by ws_len
decreasing_by simp_wf; omega

def MAP_FST {α β γ : Type} (f : α → β) (xs : List (α × γ)) : List (β × γ) :=
  xs.map (fun p => (f p.1, p.2))

def adjust_names (n : Nat) : Nat := n / 2

def handler_val {α β γ : Type} : List (Option α × β × List γ) → Nat
  | [] => 1
  | (none, _, frame) :: stack => 1 + frame.length + handler_val stack
  | (some _, _, frame) :: stack => 4 + frame.length + handler_val stack

def is_handler_frame {α : Type} : wordSem.stack_frame α → Bool
  | .StackFrame _ _ _ none => false
  | _ => true

def abs_stack {α β : Type} : List (HOL.word α) → List (wordSem.stack_frame β) → List (wordSem.word_loc α) → List Nat → Option (List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α)))
  | _, [], stack, [] => if stack = [wordSem.Word 0] then some [] else none
  | bm, .StackFrame _ _ _ none :: xs, w :: stack, len :: lens =>
      match stackSem.full_read_bitmap bm w with
      | none => none
      | some bits => if bits.length != len || stack.length < len then none else
          (abs_stack bm xs (stack.drop len) lens).map (fun ys => (none, bits, stack.take len) :: ys)
  | bm, .StackFrame _ _ _ (some _) :: xs, w :: stack, len :: lens =>
      if w != wordSem.Word 1 then none else
      match stack with
      | loc :: hv :: w :: rest =>
        match stackSem.full_read_bitmap bm w with
        | none => none
        | some bits => if bits.length != len || rest.length < len then none else
            (abs_stack bm xs (rest.drop len) lens).map (fun ys => (some (loc, hv), bits, rest.take len) :: ys)
      | _ => none
  | _, _, _, _ => none
termination_by bm frames stack lens => frames.length
decreasing_by simp_wf; simp

def sorted_env {α : Type} : wordSem.stack_frame α → Prop
  | .StackFrame _ _ l _ => HOL.SORTED (fun x y : Nat × wordSem.word_loc α => x.1 > y.1) l

def stack_rel_aux {α β γ : Type} (k len : Nat) : List (wordSem.stack_frame α) → List (Option (wordSem.word_loc β × wordSem.word_loc γ) × List Bool × List (wordSem.word_loc α)) → Prop
  | [], [] => True
  | .StackFrame n l0 l none :: xs, (none, bits, frame) :: stack =>
      (∀ x v, HOL.ALOOKUP l0 x = some v ∧ HOL.ALOOKUP l x = none →
        adjust_names x < k + bits.length ∧ HOL.oEL (k + bits.length - (adjust_names x + 1)) bits = some false ∧
        HOL.ALOOKUP (index_list frame k) (x / 2) = some v) ∧
      stackSem.filter_bitmap bits (index_list frame k) = some (MAP_FST adjust_names l, []) ∧
      n.getD (frame.length + 1) = frame.length + 1 ∧ stack_rel_aux k len xs stack
  | .StackFrame n l0 l (some (h1, l1, l2)) :: xs, (some (loc, hv), bits, frame) :: stack =>
      (h1 < stack.length ∧ is_handler_frame (HOL.EL (stack.length - (h1 + 1)) xs) = true → hv = wordSem.Word (HOL.n2w (len - handler_val (HOL.LASTN (h1 + 1) stack)))) ∧
      loc = wordSem.Loc l1 l2 ∧
      (∀ x v, HOL.ALOOKUP l0 x = some v ∧ HOL.ALOOKUP l x = none →
        adjust_names x < k + bits.length ∧ HOL.oEL (k + bits.length - (adjust_names x + 1)) bits = some false ∧
        HOL.ALOOKUP (index_list frame k) (x / 2) = some v) ∧
      stackSem.filter_bitmap bits (index_list frame k) = some (MAP_FST adjust_names l, []) ∧
      n.getD (frame.length + 1) = frame.length + 1 ∧ stack_rel_aux k len xs stack
  | _, _ => False

def stack_rel {α β : Type} (k s_handler : Nat) (s_stack : List (wordSem.stack_frame α))
    (t_handler : Option (wordSem.word_loc β)) (rest : List (wordSem.word_loc α))
    (stack_length : Nat) (bitmaps : List (HOL.word α)) (lens : List Nat) : Prop :=
  (∀ f ∈ s_stack, sorted_env f) ∧ ∃ stack,
    abs_stack bitmaps s_stack rest lens = some stack ∧
  (s_handler < s_stack.length ∧ is_handler_frame (HOL.EL (s_stack.length - (s_handler + 1)) s_stack) = true →
      t_handler = some (wordSem.Word (HOL.n2w (stack_length - handler_val (HOL.LASTN (s_handler + 1) stack))))) ∧
    stack_rel_aux k stack_length s_stack stack

def stack_size_rel {α β : Type} (f : Nat) (locals_size : Option Nat)
    (stack_limit : Nat) (stack_max : Option Nat)
    (s_stack : List (wordSem.stack_frame α)) (t_stack : List β)
    (t_stack_space extra : Nat) : Prop :=
  (f ≠ 0 → locals_size.getD f = f) ∧ stack_limit = t_stack.length ∧
  (∀ sm, stack_max = some sm →
    t_stack.length - t_stack_space - f - extra ≤ sm ∧
    locals_size.isSome ∧
    ∃ ss, wordSem.stack_size s_stack = some ss ∧
      ss = t_stack.length - t_stack_space - f - extra)

def state_rel {α C F : Type} (ac : asm.asm_config) (k f f' : Nat)
    (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F)
    (lens : List Nat) (extra : Nat) : Prop :=
  s.clock = t.clock ∧
  s.gc_fun = t.gc_fun ∧
  s.permute = (fun _ n => n) ∧
  t.ffi = s.ffi ∧
  t.use_stack = true ∧ t.use_store = true ∧ t.use_alloc = true ∧
  t.memory = s.memory ∧ t.mdomain = s.mdomain ∧ 4 < k ∧
  t.sh_mdomain = s.sh_mdomain ∧
  s.store = HOL.fdomsub t.store stackLang.Handler ∧
  wordProps.gc_fun_ok t.gc_fun ∧ s.termdep = 0 ∧
  (t.be = true ↔ s.be) ∧ t.ffi = s.ffi ∧
  HOL.FDOM t.store stackLang.Handler ∧
  t.fp_regs = s.fp_regs ∧ t.data_buffer = s.data_buffer ∧
  t.code_buffer = s.code_buffer ∧
  s.compile = (fun (bm0cfg : Nat × C)
      (progs : List (Nat × Nat × wordLang.prog × metadata)) =>
    let (qs, _fs, bm) :=
      word_to_stack.compile_word_to_stack ac false k progs
        (misc.app_list.Nil, bm0cfg.1)
    (t.compile bm0cfg.2 qs).map (fun bc =>
      (bc.1, (misc.append bm.1).map (fun n => HOL.n2w n), (bm.2, bc.2)))) ∧
  t.compile_oracle = (fun n =>
    let ((bm0, cfg), progs) := s.compile_oracle n
    let (qs, _fs, bm) :=
      word_to_stack.compile_word_to_stack ac false k progs
        (misc.app_list.Nil, bm0)
    (cfg, qs, (misc.append bm.1).map (fun x => HOL.n2w x))) ∧
  (∀ n,
    let ((bm0, _cfg), progs) := s.compile_oracle n
    (∀ p ∈ progs,
      wordConvs.post_alloc_conventions (HOL.dimindex α) k p.2.2.1) ∧
    (∀ p ∈ progs, wordConvs.flat_exp_conventions p.2.2.1) ∧
    (∀ p ∈ progs,
      p.1 ≠ wordLang.raise_stub_location ∧
      p.1 ≠ wordLang.store_consts_stub_location) ∧
    (n = 0 → bm0 = t.bitmaps.length)) ∧
  sptree.domain t.code =
    HOL.INSERT wordLang.raise_stub_location
      (HOL.INSERT wordLang.store_consts_stub_location (sptree.domain s.code)) ∧
  (∀ n word_prog arg_count md,
    sptree.lookup n s.code = some (arg_count, word_prog, md) →
      wordConvs.post_alloc_conventions (HOL.dimindex α) k word_prog ∧
      wordConvs.flat_exp_conventions word_prog ∧
      ∃ bs i bs2 i2 f0 stack_prog,
        word_to_stack.compile_prog ac false word_prog arg_count k (bs, i) =
          (stack_prog, f0, (bs2, i2)) ∧
        (misc.append bs).length ≤ i ∧
        i - (misc.append bs).length ≤ t.bitmaps.length ∧
        HOL.isPREFIX ((misc.append bs2).map (fun x => HOL.n2w x))
          (t.bitmaps.drop (i - (misc.append bs).length)) ∧
        (∃ md', sptree.lookup n t.code = some (stack_prog, md')) ∧
        (sptree.lookup n s.stack_size).getD f0 = f0) ∧
  (∃ md, sptree.lookup wordLang.raise_stub_location t.code =
      some (word_to_stack.raise_stub false k, md)) ∧
  (∃ md, sptree.lookup wordLang.store_consts_stub_location t.code =
      some (word_to_stack.store_consts_stub k, md)) ∧
  misc.good_dimindex α ∧ asm.isa_bits ac = HOL.dimindex α ∧
  8 ≤ HOL.dimindex α ∧
  t.bitmaps.length + s.data_buffer.buffer.length +
      s.data_buffer.space_left + 1 < HOL.dimword α ∧
  1 ≤ t.bitmaps.length ∧ HOL.HD t.bitmaps = HOL.n2w 4 ∧
  t.stack_space + f ≤ t.stack.length ∧
  t.stack.length < HOL.dimword α ∧
  (if f' = 0 then f = 0 else f = f' + 1) ∧
  sptree.wf s.locals ∧
  stack_size_rel f s.locals_size s.stack_limit s.stack_max s.stack
    t.stack t.stack_space extra ∧
  (let stack := t.stack.drop (t.stack_space + extra)
   let current_frame := stack.take f
   let rest_of_stack := stack.drop f
   stack_rel k s.handler s.stack (HOL.FLOOKUP t.store stackLang.Handler)
     rest_of_stack t.stack.length t.bitmaps lens ∧
   (∀ n v, sptree.lookup n s.locals = some v →
      EVEN n ∧
      (if n / 2 < k then
         HOL.FLOOKUP t.regs (n / 2) = some v
       else
         misc.LLOOKUP current_frame (f - 1 - (n / 2 - k)) = some v ∧
           n / 2 < k + f'))) ∧
  s.ptr_eq_oracle = none

def compile_result {α : Type} : wordSem.result α → stackSem.result α
  | .Result w _ => .Result w
  | .Exception w _ => .Exception w
  | .TimeOut => .TimeOut
  | .NotEnoughSpace => .Halt (wordSem.Word 1)
  | .FinalFFI f => .FinalFFI f
  | .Break k => .Break k
  | .Continue k => .Continue k
  | .Error => .Error

def push_locals {α C F : Type} (l0 l : List (Nat × wordSem.word_loc α)) (s : wordSem.state α C F) :=
  let s1 := { s with locals := HOL.LN }
  let s2 := { s1 with locals_size := some 0 }
  { s2 with stack := (.StackFrame s.locals_size l0 l none) :: s.stack }

end Aux.M13PartM
