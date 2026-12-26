import CakeML.Compiler.Backend.WordToStack
import CakeML.Compiler.Backend.Semantics.StackSem
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Basis.Pure.Mllist
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.RegAlloc.Parmove
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Prelude.List
import CakeML.Prelude.FiniteMap
import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Aux.M13PartK.Bitmaps
import CakeML.Aux.M13PartL.Maps
import CakeML.Aux.M13PartL.Frames
import CakeML.Aux.M13PartL.Alloc
import CakeML.Aux.M13PartL.Moves
import CakeML.Aux.M13PartL.Live
import CakeML.Aux.M13PartM.Rel
import CakeML.Aux.M13PartM.Bitmap
import CakeML.Aux.M13PartM.PtrEq
import CakeML.Aux.M13PartM.Regs
import CakeML.Aux.M13PartM.Share
import CakeML.Aux.M13PartM.Inst
import CakeML.Aux.M13PartM.Push
import CakeML.Aux.M13PartM.CompAll
import CakeML.Aux.M13PartN.Programs
import CakeML.Aux.M13PartN.Cut
import CakeML.Aux.M13PartN.Init
import CakeML.Aux.M13PartN.Sem

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common


open Classical
noncomputable section

namespace word_to_stackProof

/- HOL4: Type state[pp] = “:(α,β,γ)wordSem$state” -/
abbrev state (α β γ : Type) := wordSem.state α β γ

/- HOL4: Overload word_cmp[local] = “wordSem$word_cmp”; -/
local notation "word_cmp" => wordSem.word_cmp

/- HOL4: index_list [] n = [] /\ index_list (x::xs) n = (n + LENGTH xs,x) :: index_list xs n -/
def index_list {α : Type} : List α → Nat → List (Nat × α)
  | [], _ => []
  | x :: xs, n => (n + xs.length, x) :: index_list xs n

/- HOL4: list_LUPDATE [] n ys = ys /\ list_LUPDATE (x::xs) n ys = list_LUPDATE xs (n+1) (LUPDATE x n ys) -/
def list_LUPDATE {α : Type} : List α → Nat → List α → List α
  | [], _, ys => ys
  | x :: xs, n, ys => list_LUPDATE xs (n + 1) (HOL.LUPDATE x n ys)

/- HOL4: bitmap_word [] = 0w /\ bitmap_word (T::xs) = bitmap_word xs << 1 || 1w /\ bitmap_word (F::xs) = bitmap_word xs << 1 -/
def bitmap_word {α : Type} : List Bool → HOL.word α
  | [] => 0
  | true :: xs => (bitmap_word xs <<< 1) ||| 1
  | false :: xs => bitmap_word xs <<< 1

/- HOL4: bitmap_words xs d = if LENGTH xs <= d \/ d = 0 then [bitmap_word xs] else bitmap_word (TAKE d xs ++ [T]) :: bitmap_words (DROP d xs) d -/
def bitmap_words {α : Type} (xs : List Bool) (d : Nat) : List (HOL.word α) :=
  if xs.length ≤ d ∨ d = 0 then [bitmap_word xs]
  else bitmap_word (xs.take d ++ [true]) :: bitmap_words (xs.drop d) d
termination_by xs.length
decreasing_by simp_wf; omega

/- HOL4: bitmap_chunk_bits [] = 1w /\ bitmap_chunk_bits ((b,w)::ws) = let res = bitmap_chunk_bits ws << 1 in if b then res + 1w else res -/
def bitmap_chunk_bits {α : Type} : List (Prop × Int) → HOL.word α
  | [] => 1
  | (b, _) :: ws => let res := bitmap_chunk_bits ws <<< 1; if b then res + 1 else res

/- HOL4: bitmap_chunk ws = bitmap_chunk_bits ws :: MAP (i2w o SND) ws -/
def bitmap_chunk {α : Type} (ws : List (Prop × Int)) : List (HOL.word α) :=
  bitmap_chunk_bits ws :: ws.map (fun p => HOL.i2w p.2)

/- HOL4:
  (bitmap_consts (ws:(bool # int) list) (ws_len:num):α word list) =
    if ws_len < (dimindex (:'a) - 1) ∨ (dimindex (:'a) - 1) = 0
    then bitmap_chunk ws
    else
      let h = TAKE (dimindex (:'a) - 1) ws in
      let t = DROP (dimindex (:'a) - 1) ws in
        bitmap_chunk h ++ bitmap_consts t (ws_len - (dimindex (:'a) - 1))
-/
def bitmap_consts {α : Type} (ws : List (Prop × Int)) (ws_len : Nat) : List (HOL.word α) :=
  let d := HOL.dimindex α - 1
  if ws_len < d ∨ d = 0 then bitmap_chunk ws
  else bitmap_chunk (ws.take d) ++ bitmap_consts (ws.drop d) (ws_len - d)
termination_by ws_len
decreasing_by simp_wf; omega

/- HOL4: MAP_FST f xs = MAP (\(x,y). (f x, y)) xs -/
def MAP_FST {α β γ : Type} (f : α → β) (xs : List (α × γ)) : List (β × γ) :=
  xs.map (fun p => (f p.1, p.2))

/- HOL4: adjust_names n = n DIV 2 -/
def adjust_names (n : Nat) : Nat := n / 2

/- HOL4: handler_val [] = 1 /\ handler_val ((NONE,_,frame)::stack) = 1+LENGTH frame+handler_val stack /\ handler_val ((SOME _,_,frame)::stack) = 4+LENGTH frame+handler_val stack -/
def handler_val {α β γ : Type} : List (Option α × β × List γ) → Nat
  | [] => 1
  | (none, _, frame) :: stack => 1 + frame.length + handler_val stack
  | (some _, _, frame) :: stack => 4 + frame.length + handler_val stack

/- HOL4: is_handler_frame (StackFrame n l0 l NONE) = F /\ is_handler_frame _ = T -/
def is_handler_frame {α : Type} : wordSem.stack_frame α → Bool
  | .StackFrame _ _ _ none => false
  | _ => true

/- HOL4:
  (abs_stack (bitmaps:'a word list) [] stack [] =
    if stack = [Word (0w:'a word)] then SOME [] else NONE) ∧
  (abs_stack bitmaps ((StackFrame n l0 l NONE)::xs) (w::stack) (len::lens) =
    case full_read_bitmap bitmaps w of
    | NONE => NONE
    | SOME bits =>
        if LENGTH bits ≠ len then NONE else
        if LENGTH stack < len then NONE else
          let frame = TAKE len stack in
          let rest = DROP len stack in
            case abs_stack bitmaps xs rest lens of
            | NONE => NONE
            | SOME ys => SOME ((NONE,bits,frame)::ys)) ∧
  (abs_stack bitmaps ((StackFrame n l0 l (SOME _))::xs) (w::stack) (len::lens) =
    if w ≠ Word 1w then NONE
    else
      (case stack of
      | loc::hv::w::stack =>
         (case full_read_bitmap bitmaps w of
          | NONE => NONE
          | SOME bits =>
              if LENGTH bits ≠ len then NONE else
              if LENGTH stack < len then NONE else
                let frame = TAKE len stack in
                let rest = DROP len stack in
                  case abs_stack bitmaps xs rest lens of
                  | NONE => NONE
                  | SOME ys => SOME ((SOME(loc,hv),bits,frame)::ys))
      | _ => NONE)) ∧
  (abs_stack bitmaps _ _ _ = NONE)
-/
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

/- HOL4: MAP_FST and adjust_names definitions above -/
def sorted_env {α : Type} : wordSem.stack_frame α → Prop
  | .StackFrame _ _ l _ => HOL.SORTED (fun x y : Nat × wordSem.word_loc α => x.1 > y.1) l

/- HOL4:
  (stack_rel_aux k len [] [] ⇔ T) ∧
  (stack_rel_aux k len ((StackFrame n l0 l NONE)::xs) ((NONE,bits,frame)::stack) ⇔
    (∀n v.
      ALOOKUP l0 n = SOME v ∧ ALOOKUP l n = NONE ⇒
      adjust_names n < k + LENGTH bits ∧
      oEL (k + LENGTH bits - (adjust_names n + 1)) bits = SOME F ∧
      ALOOKUP (index_list frame k) (n DIV 2) = SOME v) ∧
    filter_bitmap bits (index_list frame k) = SOME (MAP_FST adjust_names l,[]) ∧
    the (LENGTH frame + 1) n = LENGTH frame + 1 ∧
    stack_rel_aux k len xs stack) ∧
  (stack_rel_aux k len ((StackFrame n l0 l (SOME (h1,l1,l2)))::xs) ((SOME(loc,hv),bits,frame)::stack) ⇔
    (h1 < LENGTH stack ∧
    is_handler_frame (EL (LENGTH stack - (h1+1)) xs) ⇒
    hv = Word (n2w (len - handler_val (LASTN (h1+1) stack)))) ∧
    loc = Loc l1 l2 ∧
    (∀n v.
      ALOOKUP l0 n = SOME v ∧ ALOOKUP l n = NONE ⇒
      adjust_names n < k + LENGTH bits ∧
      oEL (k + LENGTH bits - (adjust_names n + 1)) bits = SOME F ∧
      ALOOKUP (index_list frame k) (n DIV 2) = SOME v) ∧
    filter_bitmap bits (index_list frame k) = SOME (MAP_FST adjust_names l,[]) ∧
    the (LENGTH frame + 1) n = LENGTH frame + 1 ∧
    stack_rel_aux k len xs stack) ∧
  (stack_rel_aux k len _ _ = F)
-/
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

/- HOL4:
  stack_rel k s_handler s_stack t_handler t_rest_of_stack t_stack_length t_bitmaps lens <=>
    EVERY sorted_env s_stack /\
    ∃stack.
      abs_stack t_bitmaps s_stack t_rest_of_stack lens = SOME stack ∧
      (s_handler < LENGTH s_stack ∧
      is_handler_frame (EL (LENGTH s_stack - (s_handler+1)) s_stack)
      ⇒
      t_handler = SOME(Word (n2w (t_stack_length - handler_val (LASTN (s_handler+1) stack))))) ∧
      stack_rel_aux k t_stack_length s_stack stack
-/
def stack_rel {α β : Type} (k s_handler : Nat) (s_stack : List (wordSem.stack_frame α))
    (t_handler : Option (wordSem.word_loc β)) (rest : List (wordSem.word_loc α))
    (stack_length : Nat) (bitmaps : List (HOL.word α)) (lens : List Nat) : Prop :=
  (∀ f ∈ s_stack, sorted_env f) ∧ ∃ stack,
    abs_stack bitmaps s_stack rest lens = some stack ∧
  (s_handler < s_stack.length ∧ is_handler_frame (HOL.EL (s_stack.length - (s_handler + 1)) s_stack) = true →
      t_handler = some (wordSem.Word (HOL.n2w (stack_length - handler_val (HOL.LASTN (s_handler + 1) stack))))) ∧
    stack_rel_aux k stack_length s_stack stack

/- HOL4:
  stack_size_rel f s_locals_size s_stack_limit s_stack_max s_stack
    t_stack t_stack_space (extra : num) ⇔
    (f ≠ 0 ==> the f s_locals_size = f) ∧
    s_stack_limit = LENGTH t_stack ∧
    ∀sm. s_stack_max = SOME sm ⇒
      LENGTH t_stack - t_stack_space - f - extra ≤ sm ∧
      IS_SOME s_locals_size ∧
      (?ss. stack_size s_stack = SOME ss ∧
        ss = LENGTH t_stack - t_stack_space - f - extra)
-/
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

/- HOL4: Definition state_rel_def:
  state_rel (ac:asm_config) k f f' (s:('a,num # 'c,'ffi) wordSem$state)
    (t:('a,'c,'ffi) stackSem$state) lens extra ⇔
    (s.clock = t.clock) /\ (s.gc_fun = t.gc_fun) /\ (s.permute = K I) /\
    (t.ffi = s.ffi) /\ t.use_stack /\ t.use_store /\ t.use_alloc /\
    (t.memory = s.memory) /\ (t.mdomain = s.mdomain) /\ 4 < k /\
    (t.sh_mdomain = s.sh_mdomain) /\ (s.store = t.store \\ Handler) /\
    gc_fun_ok t.gc_fun /\ s.termdep = 0 /\ (t.be ⇔ s.be) /\
    Handler ∈ FDOM t.store /\ t.fp_regs = s.fp_regs /\
    t.data_buffer = s.data_buffer /\ t.code_buffer = s.code_buffer /\
    s.compile = (λ(bm0,cfg) progs.
      let (progs,fs,bm) = compile_word_to_stack ac F k progs (Nil,bm0) in
      OPTION_MAP (λ(bytes,cfg). (bytes,MAP n2w (append (FST bm)),(SND bm,cfg)))
        (t.compile cfg progs)) /\
    t.compile_oracle = (λn.
      let ((bm0,cfg),progs) = s.compile_oracle n in
      let (progs,fs,bm) = compile_word_to_stack ac F k progs (Nil,bm0) in
        (cfg,progs,MAP n2w (append (FST bm)))) /\
    (∀n. let ((bm0,cfg),progs) = s.compile_oracle n in
      EVERY (post_alloc_conventions (dimindex (:α)) k o FST o SND o SND) progs /\
      EVERY (flat_exp_conventions o FST o SND o SND) progs /\
      EVERY ((<>) raise_stub_location o FST) progs /\
      EVERY ((<>) store_consts_stub_location o FST) progs /\
      (n = 0 ⇒ bm0 = LENGTH t.bitmaps)) /\
    domain t.code = raise_stub_location INSERT store_consts_stub_location INSERT domain s.code /\
    (!n word_prog arg_count md.
      (lookup n s.code = SOME (arg_count,word_prog,md)) ⇒
      post_alloc_conventions (dimindex (:α)) k word_prog /\ flat_exp_conventions word_prog /\
      ?bs i bs2 i2 f stack_prog.
        compile_prog ac F word_prog arg_count k (bs,i) = (stack_prog,f,bs2,i2) /\
        LENGTH (append bs) ≤ i /\ i - LENGTH (append bs) ≤ LENGTH t.bitmaps /\
        MAP n2w (append bs2) ≼ DROP (i - LENGTH (append bs)) t.bitmaps /\
        (?md. lookup n t.code = SOME (stack_prog,md)) /\ the f (lookup n s.stack_size) = f) /\
    (?md. lookup raise_stub_location t.code = SOME (raise_stub F k,md)) /\
    (?md. lookup store_consts_stub_location t.code = SOME (store_consts_stub k,md)) /\
    good_dimindex (:α) /\ isa_bits ac = dimindex (:α) /\ 8 ≤ dimindex (:α) /\
    LENGTH t.bitmaps + LENGTH s.data_buffer.buffer + s.data_buffer.space_left + 1 < dimword (:α) /\
    1 ≤ LENGTH t.bitmaps /\ HD t.bitmaps = 4w /\ t.stack_space + f ≤ LENGTH t.stack /\
    LENGTH t.stack < dimword (:α) /\ (if f' = 0 then f = 0 else f = f' + 1) /\ wf s.locals /\
    stack_size_rel f s.locals_size s.stack_limit s.stack_max s.stack t.stack t.stack_space extra /\
    (let stack = DROP (t.stack_space + extra) t.stack in
      let current_frame = TAKE f stack in
      let rest_of_stack = DROP f stack in
      stack_rel k s.handler s.stack (FLOOKUP t.store Handler) rest_of_stack
        (LENGTH t.stack) t.bitmaps lens /\
      (!n v. lookup n s.locals = SOME v ⇒
        EVEN n /\ if n DIV 2 < k then FLOOKUP t.regs (n DIV 2) = SOME v
        else LLOOKUP current_frame (f - 1 - (n DIV 2 - k)) = SOME v /\ n DIV 2 < k + f')) /\
    s.ptr_eq_oracle = NONE
-/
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

/- HOL4: Definition make_init_def:
  make_init (ac:asm_config) k t code coracle pe_rel =
    <| locals := insert 0 (Loc 1 0) LN; fp_regs := t.fp_regs;
       store := t.store \\ Handler; stack := []; memory := t.memory;
       mdomain := t.mdomain; sh_mdomain := t.sh_mdomain; permute := K I;
       gc_fun := t.gc_fun; handler := 0; clock := t.clock; code := code;
       data_buffer := t.data_buffer; code_buffer := t.code_buffer;
       compile := (λ(bm0,cfg) progs.
         let (progs,fs,bm) = compile_word_to_stack ac F k progs (Nil,bm0) in
         OPTION_MAP (λ(bytes,cfg).
           (bytes,MAP n2w (append (FST bm)),(SND bm,cfg)))
           (t.compile cfg progs));
       compile_oracle := coracle; be := t.be; ffi := t.ffi; termdep := 0;
       stack_limit := LENGTH t.stack; stack_max := stack_size ([]:'a stack_frame list);
       stack_size := mapi (λn (arg_count,prog,md).
         FST (SND (compile_prog ac F prog arg_count k (Nil:num app_list,0)))) code;
       locals_size := SOME 0; ptr_eq_oracle := NONE; ptr_eq_rel := pe_rel|>
-/
def make_init {α C F : Type} (ac : asm.asm_config) (k : Nat)
    (t : stackSem.state α C F)
    (code : HOL.num_map (Nat × wordLang.prog × metadata))
    (coracle : Nat → (Nat × C) × List (Nat × Nat × wordLang.prog × metadata))
    (pe_rel : (HOL.word α → wordSem.word_loc α) → HOL.set (HOL.word α) →
      HOL.fmap stackLang.store_name (wordSem.word_loc α) →
      HOL.word α → HOL.word α → Prop) : wordSem.state α (Nat × C) F :=
  { locals := sptree.insert 0 (wordSem.Loc 1 0) HOL.LN
    locals_size := some 0
    fp_regs := t.fp_regs
    store := HOL.fdomsub t.store stackLang.Handler
    stack := []
    stack_limit := t.stack.length
    stack_max := wordSem.stack_size ([] : List (wordSem.stack_frame α))
    stack_size := sptree.mapi
      (fun _ p =>
        (word_to_stack.compile_prog ac false p.2.1 p.1 k
          (misc.app_list.Nil, 0)).2.1) code
    memory := t.memory
    mdomain := t.mdomain
    sh_mdomain := t.sh_mdomain
    permute := fun _ n => n
    compile := (fun (bm0cfg : Nat × C)
        (progs : List (Nat × Nat × wordLang.prog × metadata)) =>
      let (qs, _fs, bm) :=
        word_to_stack.compile_word_to_stack ac false k progs
          (misc.app_list.Nil, bm0cfg.1)
      (t.compile bm0cfg.2 qs).map (fun bc =>
        (bc.1, (misc.append bm.1).map (fun n => HOL.n2w n), (bm.2, bc.2))))
    compile_oracle := coracle
    code_buffer := t.code_buffer
    data_buffer := t.data_buffer
    gc_fun := t.gc_fun
    handler := 0
    clock := t.clock
    termdep := 0
    code := code
    be := t.be = true
    ptr_eq_oracle := none
    ptr_eq_rel := pe_rel
    ffi := t.ffi }

/- HOL4: abs_frame_eq p q ⇔ FST p = FST q ∧ FST (SND p) = FST (SND q) ∧ LENGTH (SND (SND p)) = LENGTH (SND (SND q)) -/
def abs_frame_eq {α β γ δ : Type} (p : α × β × List γ) (q : α × β × List δ) : Prop :=
  p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.length = q.2.2.length

/- HOL4: Type result = ``:'a wordSem$result`` -/
abbrev result (α : Type) := wordSem.result α

/- HOL4: compile_result maps Result and Exception payloads, converts NotEnoughSpace to Halt (Word 1w), and preserves the other outcomes -/
def compile_result {α : Type} : wordSem.result α → stackSem.result α
  | .Result w _ => .Result w
  | .Exception w _ => .Exception w
  | .TimeOut => .TimeOut
  | .NotEnoughSpace => .Halt (wordSem.Word 1)
  | .FinalFFI f => .FinalFFI f
  | .Break k => .Break k
  | .Continue k => .Continue k
  | .Error => .Error

/- HOL4: push_locals l0 l s = s with <| locals := LN; locals_size := SOME 0; stack := StackFrame s.locals_size l0 l NONE :: s.stack |> -/
def push_locals {α C F : Type} (l0 l : List (Nat × wordSem.word_loc α)) (s : wordSem.state α C F) :=
  let s1 := { s with locals := HOL.LN }
  let s2 := { s1 with locals_size := some 0 }
  { s2 with stack := (.StackFrame s.locals_size l0 l none) :: s.stack }

/- HOL4: map_var f (Var num) = Var (f num); recursive cases map variables in expressions -/
def map_var (f : Nat → Nat) : wordLang.exp → wordLang.exp
  | .Var n => .Var (f n)
  | .Load e => .Load (map_var f e)
  | .Op op es => .Op op (es.map (map_var f))
  | .Shift sh e1 e2 => .Shift sh (map_var f e1) (map_var f e2)
  | .Const c => .Const c
  | .Lookup v => .Lookup v

/- HOL4: init_state_ok ac k t coracle ⇔ the stack state and its compile oracle satisfy the initial stack invariants -/
def init_state_ok {α C F : Type} (ac : asm.asm_config) (k : Nat)
    (t : stackSem.state α C F)
    (coracle : Nat → (Nat × C) × List (Nat × Nat × wordLang.prog × metadata)) : Prop :=
  4 < k ∧ misc.good_dimindex α ∧ asm.isa_bits ac = HOL.dimindex α ∧ 8 ≤ HOL.dimindex α ∧
  t.use_stack = true ∧ t.use_store = true ∧ t.use_alloc = true ∧ wordProps.gc_fun_ok t.gc_fun ∧
  t.stack_space ≤ t.stack.length ∧ HOL.FLOOKUP t.regs 0 = some (wordSem.Loc 1 0) ∧
  t.bitmaps.length + 1 < HOL.dimword α ∧ ([4] : List (HOL.word α)) <+: t.bitmaps ∧
  t.stack.length < HOL.dimword α ∧ t.stack.drop t.stack_space = [wordSem.Word 0] ∧
  HOL.FLOOKUP t.store stackLang.Handler ≠ none ∧
  t.bitmaps.length + t.data_buffer.buffer.length + t.data_buffer.space_left + 1 < HOL.dimword α ∧
  t.compile_oracle = (fun n =>
    let ((bm0, cfg), progs) := coracle n
    let (qs, _, bm) := word_to_stack.compile_word_to_stack ac false k progs (misc.app_list.Nil, bm0)
    (cfg, qs, (misc.append bm.1).map HOL.n2w)) ∧
  ∀ n, let ((bm0, _cfg), progs) := coracle n
       (∀ p ∈ progs, wordConvs.post_alloc_conventions (HOL.dimindex α) k p.2.2.1) ∧
       (∀ p ∈ progs, wordConvs.flat_exp_conventions p.2.2.1) ∧
       (∀ p ∈ progs, p.1 ≠ wordLang.raise_stub_location ∧ p.1 ≠ wordLang.store_consts_stub_location) ∧
       (n = 0 → bm0 = t.bitmaps.length)




/- HOL4: s.use_stack /\ s.stack_space <= LENGTH s.stack ==> evaluate (SeqStackFree f p,s) = evaluate (Seq (StackFree f) p,s) -/
theorem evaluate_SeqStackFree_local {α C F : Type} (t : stackSem.state α C F) (f : Nat) (p : stackLang.prog) :
    t.use_stack = true ∧ t.stack_space ≤ t.stack.length →
      stackSem.evaluate (word_to_stack.SeqStackFree f p,t) =
        stackSem.evaluate (stackLang.Seq (.StackFree f) p,t) := by
  rintro ⟨hu, hs⟩
  unfold word_to_stack.SeqStackFree
  by_cases hf : f = 0
  · subst hf
    rw [if_pos rfl]
    conv => rhs; rw [stackSem.evaluate]
    have h : stackSem.evaluate (stackLang.prog.StackFree 0, t) = (none, t) := by
      rw [stackSem.evaluate]
      simp [hu, Nat.not_lt.2 hs]
      cases t
      simp only at hu
      subst hu
      rfl
    rw [h]
    simp [stackSem.fix_clock]
  · rw [if_neg hf]

/- HOL4: StackHandlerArgs F dest arg_count (k,f,f') = StackArgs dest arg_count (k, f + 3, f' + 3) -/
theorem StackHandlerArgs_F :
    StackHandlerArgs false dest arg_count (k, f, f') = StackArgs dest arg_count (k, f + 3, f' + 3) := by
  rfl

/- HOL4: PushHandler F l1 l2 (k,f,f') = Seq (StackAlloc 3) (Seq (Inst (Const k 1)) (Seq (StackStore k 0) (Seq (LocValue k l1 l2) (Seq (StackStore k 1) (Seq (Get k Handler) (Seq (StackStore k 2) (Seq Skip (Seq (StackGetSize k) (Set Handler k))))))))) -/
theorem PushHandler_F :
    PushHandler false l1 l2 (k, f, f') =
      stackLang.Seq (.StackAlloc 3) (stackLang.Seq (.Inst (.Const k 1)) (stackLang.Seq (.StackStore k 0)
        (stackLang.Seq (.LocValue k l1 l2) (stackLang.Seq (.StackStore k 1) (stackLang.Seq (.Get k .Handler)
          (stackLang.Seq (.StackStore k 2) (stackLang.Seq .Skip (stackLang.Seq (.StackGetSize k) (.Set .Handler k))))))))) := by
  rfl

/- HOL4: PopHandler F (k,f,f') prog = Seq (StackLoad k 2) (Seq (Set Handler k) (Seq (StackFree 3) prog)) -/
theorem PopHandler_F :
    ∀ (k f f' : Nat) (prog : stackLang.prog),
      word_to_stack.PopHandler false (k, f, f') prog =
        stackLang.Seq (.StackLoad k 2) (stackLang.Seq (.Set stackLang.Handler k) (stackLang.Seq (.StackFree 3) prog)) := by
  simp [word_to_stack.PopHandler, word_to_stack.handler_slots]

/- HOL4: raise_stub F k = Seq (Get k Handler) (Seq (StackSetSize k) (Seq Skip (Seq (StackLoad k 2) (Seq (Set Handler k) (Seq (StackLoad k 1) (Seq (StackFree 3) (Raise k))))))) -/
theorem raise_stub_F :
    raise_stub false k = stackLang.Seq (.Get k .Handler) (stackLang.Seq (.StackSetSize k) (stackLang.Seq .Skip
      (stackLang.Seq (.StackLoad k 2) (stackLang.Seq (.Set .Handler k) (stackLang.Seq (.StackLoad k 1) (stackLang.Seq (.StackFree 3) (.Raise k))))))) := by
  rfl

/- HOL4: copy_ret F is_handle (k,f,f') vs kont = let n = num_stack_ret k vs in if n = 0 then kont else Seq (copy_ret_aux k (if is_handle then f + 3 else f) n) (SeqStackFree n kont) -/
theorem copy_ret_F :
    copy_ret false is_handle (k, f, f') vs kont =
      let n := num_stack_ret k vs
      if n = 0 then kont else stackLang.Seq (copy_ret_aux k (if is_handle then f + 3 else f) n) (SeqStackFree n kont) := by
  rfl

/- HOL4: a ≠ a' ⇒ stackSem$set_var a b (set_var a' b' c) = set_var a' b' (set_var a b c) -/
theorem set_var_swap :
    a ≠ a' → stackSem.set_var a b (stackSem.set_var a' b' c) = stackSem.set_var a' b' (stackSem.set_var a b c) := by
  intro h
  cases c
  simp only [stackSem.set_var]
  congr 1
  apply Aux.fmap_ext
  intro x
  by_cases hx : x = a <;> by_cases hx' : x = a' <;>
    simp [HOL.FLOOKUP, HOL.FUPDATE, hx, hx', h, Ne.symm h]

/- HOL4: a ≠ a' ⇒ wordSem$set_var a b (set_var a' b' c) = set_var a' b' (set_var a b c) -/
theorem set_var_swap_word :
    a ≠ a' → wordSem.set_var a b (wordSem.set_var a' b' c) = wordSem.set_var a' b' (wordSem.set_var a b c) := by
  intro h
  cases c
  simp only [wordSem.set_var]
  congr 1
  exact Aux.insert_comm b b' a a' _ h

/- HOL4: stackSem$set_var a b (set_var a b' t) = set_var a b t -/
theorem set_var_cancel :
    stackSem.set_var a b (stackSem.set_var a b' t) = stackSem.set_var a b t := by
  cases t
  simp only [stackSem.set_var]
  congr 1
  apply Aux.fmap_ext
  intro x
  by_cases hx : x = a <;> simp [HOL.FLOOKUP, HOL.FUPDATE, hx]

/- HOL4: wordSem$set_var a b (set_var a b' s) = set_var a b s -/
theorem set_var_cancel_word :
    wordSem.set_var a b (wordSem.set_var a b' s) = wordSem.set_var a b s := by
  simp only [wordSem.set_var, _root_.Aux.M13PartK.insert_insert]

/- HOL4: stackSem$get_var k (set_var k v st) = SOME v -/
theorem get_var_set_var :
    stackSem.get_var k (stackSem.set_var k v st) = some v := by
  simp [stackSem.get_var, stackSem.set_var, HOL.FLOOKUP, HOL.FUPDATE]

/- HOL4: (t with clock := t.clock) = ^t -/
theorem state_with_const {α C F : Type} (t : stackSem.state α C F) :
    ({t with clock := t.clock}) = t := by
  rfl

/- HOL4: stackSem$set_store a b (set_var c d e) = set_var c d (set_store a b e) -/
theorem set_store_set_var :
    stackSem.set_store a b (stackSem.set_var c d e) = stackSem.set_var c d (stackSem.set_store a b e) := by
  rfl

/- HOL4: !n m xs. DROP m (DROP n xs) = DROP (m + n) xs -/
theorem DROP_DROP_EQ :
    ∀ {α : Type} (n m : Nat) (xs : List α), DROP m (DROP n xs) = DROP (m + n) xs := by
  intro α n m xs
  simpa [Nat.add_comm] using (List.drop_drop (i := m) (j := n) (l := xs))

/- HOL4: !xs m n. TAKE n (TAKE m xs) = TAKE (MIN m n) xs -/
theorem TAKE_TAKE_MIN :
    ∀ {α : Type} (xs : List α) (m n : Nat), TAKE n (TAKE m xs) = TAKE (MIN m n) xs := by
  intro α xs m n
  have hm : MIN m n = min n m := by
    by_cases h : m < n
    · rw [HOL.MIN, if_pos h, Nat.min_eq_right (Nat.le_of_lt h)]
    · have hn : n ≤ m := Nat.le_of_not_gt h
      rw [HOL.MIN, if_neg h, Nat.min_eq_left hn]
  rw [hm]
  exact List.take_take

/- HOL4: !xs n m. TAKE m (DROP n xs) = DROP n (TAKE (m + n) xs) -/
theorem TAKE_DROP_EQ :
    ∀ {α : Type} (xs : List α) (n m : Nat), TAKE m (DROP n xs) = DROP n (TAKE (m + n) xs) := by
  intro α xs n m
  simpa [Nat.add_comm] using (List.take_drop (i := m) (j := n) (l := xs))

/- HOL4: DROP n (TAKE n xs) = [] -/
theorem DROP_TAKE_NIL :
    ∀ {α : Type} (n : Nat) (xs : List α), DROP n (TAKE n xs) = [] := by
  intro α n xs
  simpa using (show List.drop n (List.take n xs) = List.take (n - n) (List.drop n xs) by
    exact List.drop_take)

/- HOL4: ∀n. MAX_LIST (GENLIST (λx. 2*x) n) = 2*(n-1) -/
theorem MAX_LIST_GENLIST_evens :
    ∀ n, MAX_LIST (GENLIST (fun x => 2 * x) n) = 2 * (n - 1) := by
  intro n
  induction n with
  | zero => simp [GENLIST, MAX_LIST]
  | succ n ih =>
      have hs : ∀ (x : Nat) (l : List Nat), MAX_LIST (SNOC x l) = max x (MAX_LIST l) := by
        intro x l
        induction l with
        | nil =>
            change HOL.MAX x 0 = max x 0
            have hmax : HOL.MAX x 0 = max x 0 := by
              rw [HOL.MAX]
              split <;> rename_i h
              · exact (Nat.max_eq_right (Nat.le_of_lt h)).symm
              · exact (Nat.max_eq_left (Nat.le_of_not_gt h)).symm
            exact hmax
        | cons y l ihl =>
            change HOL.MAX y (MAX_LIST (SNOC x l)) = max x (HOL.MAX y (MAX_LIST l))
            rw [ihl]
            have hmax : ∀ a b : Nat, HOL.MAX a b = max a b := by
              intro a b
              rw [HOL.MAX]
              split <;> rename_i h
              · exact (Nat.max_eq_right (Nat.le_of_lt h)).symm
              · exact (Nat.max_eq_left (Nat.le_of_not_gt h)).symm
            simp only [hmax]
            rw [← Nat.max_assoc, Nat.max_comm y x, Nat.max_assoc]
      rw [GENLIST, hs, ih]
      omega

/- HOL4: ∀n. MAX_LIST (GENLIST (λx. 2*(x+1)) n) = 2*n -/
theorem MAX_LIST_GENLIST_evens2 :
    ∀ n, MAX_LIST (GENLIST (fun x => 2 * (x + 1)) n) = 2 * n := by
  intro n
  induction n with
  | zero => simp [GENLIST, MAX_LIST]
  | succ n ih =>
      have hs : ∀ (x : Nat) (l : List Nat), MAX_LIST (SNOC x l) = max x (MAX_LIST l) := by
        intro x l
        induction l with
        | nil =>
            change HOL.MAX x 0 = max x 0
            have hmax : HOL.MAX x 0 = max x 0 := by
              rw [HOL.MAX]
              split <;> rename_i h
              · exact (Nat.max_eq_right (Nat.le_of_lt h)).symm
              · exact (Nat.max_eq_left (Nat.le_of_not_gt h)).symm
            exact hmax
        | cons y l ihl =>
            change HOL.MAX y (MAX_LIST (SNOC x l)) = max x (HOL.MAX y (MAX_LIST l))
            rw [ihl]
            have hmax : ∀ a b : Nat, HOL.MAX a b = max a b := by
              intro a b
              rw [HOL.MAX]
              split <;> rename_i h
              · exact (Nat.max_eq_right (Nat.le_of_lt h)).symm
              · exact (Nat.max_eq_left (Nat.le_of_not_gt h)).symm
            simp only [hmax]
            rw [← Nat.max_assoc, Nat.max_comm y x, Nat.max_assoc]
      rw [GENLIST, hs, ih]
      omega

/- HOL4: ((w || v) = 0w) <=> (w = 0w) /\ (v = 0w) -/
theorem word_or_eq_0 {α : Type} (w v : HOL.word α) :
    (w ||| v = 0) ↔ (w = 0 ∧ v = 0) := by
  simp [HOL.word_or]

/- HOL4: ~(word_msb w) ==> (w ≪ 1 ⋙ 1 = w) -/
theorem shift_shift_lemma {α : Type} (w : HOL.word α) :
    ¬ word_msb w → (w <<< 1 >>> 1 = w) := by
  intro h
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases htop : i + 1 < dimindex α
  · have hlt : 1 + i < dimindex α := by omega
    simp [hlt, BitVec.getLsbD_eq_getElem?_getD, hi]
  · have hi' : i = dimindex α - 1 := by omega
    subst i
    have hm : w.getLsbD (dimindex α - 1) = false := by
      unfold word_msb fcp_index at h
      simp [show dimindex α - 1 < dimindex α by omega] at h
      exact h
    have hd : ¬ 1 + (dimindex α - 1) < dimindex α := by omega
    have hm' : w[dimindex α - 1] = false := by
      rw [BitVec.getElem_eq_testBit_toNat _ _ (by omega)]
      simpa [BitVec.getLsbD] using hm
    simp [hd, hm']

/- HOL4: (n ≪ 1) ‖ 1w = (n ≪ 1) + 1w -/
theorem word_shift_or_1 {α : Type} (n : HOL.word α) :
    (n <<< 1) ||| 1 = (n <<< 1) + 1 := by
  exact _root_.Aux.M13PartK.shift_or_one n

/- HOL4: push_env env ^nn (set_store AllocSize (Word c) s) = set_store AllocSize (Word c) (push_env env ^nn s) -/
theorem push_env_set_store {α C F : Type} (env : HOL.num_map (wordSem.word_loc α) × HOL.num_map (wordSem.word_loc α)) (c : HOL.word α)
    (s : wordSem.state α C F) :
    wordSem.push_env env none (wordSem.set_store stackLang.AllocSize (wordSem.Word c) s) =
      wordSem.set_store stackLang.AllocSize (wordSem.Word c)
        (wordSem.push_env env none s) := by
  rfl

/- HOL4: ∀stack x. (x+1 = LENGTH stack) ⇒ LASTN (x+1) stack = HD stack::LASTN x stack -/
theorem LASTN_LENGTH_ID2 :
    ∀ {α : Type} [Nonempty α] (stack : List α) (x : Nat), x + 1 = LENGTH stack → LASTN (x + 1) stack = HOL.HD stack :: LASTN x stack := by
  intro α inst stack x h
  cases stack with
  | nil => simp at h
  | cons a t =>
      have hx : x = t.length := by simp at h; omega
      subst x
      rw [HOL.LASTN, List.reverse_cons]
      have ht : List.take (t.length + 1) (t.reverse ++ [a]) = t.reverse ++ [a] := by
        apply List.take_of_length_le
        simp
      rw [ht, List.reverse_append, List.reverse_singleton, List.reverse_reverse]
      simp [HOL.HD]
      rw [HOL.LASTN, List.reverse_cons]
      have ht2 : List.take t.length t.reverse = t.reverse := by
        apply List.take_of_length_le
        simp
      rw [List.take_append_of_le_length (by simp), ht2, List.reverse_reverse]

/- HOL4: ∀ls n. ¬(n < LENGTH ls) ⇒ LASTN n ls = ls -/
theorem LASTN_MORE :
    ∀ {α : Type} (ls : List α) (n : Nat), ¬ (n < LENGTH ls) → LASTN n ls = ls := by
  intro α ls n h
  have hh : ls.reverse.length ≤ n := by simpa using (Nat.le_of_not_gt h)
  rw [HOL.LASTN, List.take_of_length_le hh, List.reverse_reverse]

/- HOL4: ∀n ls. let xs = LASTN n ls in LENGTH xs ≤ n ∧ LENGTH xs ≤ LENGTH ls -/
theorem LASTN_LENGTH_BOUNDS :
    ∀ {α : Type} (n : Nat) (ls : List α), (let xs := LASTN n ls; LENGTH xs ≤ n ∧ LENGTH xs ≤ LENGTH ls) := by
  intro α n ls
  simp only [HOL.LASTN, List.length_reverse, List.length_take]
  exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/- HOL4: n = LENGTH ls ⇒ LASTN (SUC n) (frame::ls) = (frame::ls) -/
theorem LASTN_CONS_ID :
    ∀ {α : Type} (n : Nat) (ls : List α) (frame : α), n = LENGTH ls → LASTN (n + 1) (frame :: ls) = frame :: ls := by
  intro α n ls frame h
  rw [HOL.LASTN]
  rw [List.reverse_cons]
  have ht : List.take (n + 1) (ls.reverse ++ [frame]) = ls.reverse ++ [frame] := by
    apply List.take_of_length_le
    simp [h]
  rw [ht, List.reverse_append, List.reverse_singleton, List.reverse_reverse]
  simp

/- HOL4: ∀l n. LASTN n l = DROP (LENGTH l -n) l -/
theorem LASTN_DROP2 :
    ∀ {α : Type} (l : List α) (n : Nat), LASTN n l = DROP (LENGTH l - n) l := by
  intro α l n
  rw [HOL.LASTN, List.take_reverse, List.reverse_reverse]

/- HOL4: !xs ys P. EVERY P xs /\ LASTN n xs = ys ==> EVERY P ys -/
theorem EVERY_IMP_EVERY_LASTN :
    ∀ {α : Type} (xs ys : List α) (P : α → Prop) (n : Nat), EVERY P xs ∧ LASTN n xs = ys → EVERY P ys := by
  intro α xs ys P n
  rintro ⟨h, rfl⟩
  induction xs generalizing n with
  | nil => simp [HOL.LASTN, HOL.EVERY]
  | cons x xs ih =>
    by_cases hn : n ≤ xs.length
    · rw [HOL.LASTN, List.reverse_cons]
      rw [List.take_append_of_le_length (by simpa using hn)]
      change EVERY P ((List.take n xs.reverse).reverse)
      rw [← HOL.LASTN]
      exact ih n h.2
    · rw [HOL.LASTN, List.reverse_cons]
      have hh : (xs.reverse ++ [x]).length ≤ n := by simp; omega
      rw [List.take_of_length_le hh, List.reverse_append, List.reverse_singleton, List.reverse_reverse]
      exact h

/- HOL4: ∀ls x. x ≤ LENGTH ls ⇒ HD (LASTN x ls) = EL (LENGTH ls - x) ls -/
theorem LASTN_HD {α : Type} [Nonempty α] :
    ∀ (ls : List α) (x : Nat), x ≤ LENGTH ls → HOL.HD (LASTN x ls) = HOL.EL (LENGTH ls - x) ls := by
  have key : ∀ (k : Nat) (l : List α), HOL.HD (l.drop k) = HOL.EL k l := by
    intro k
    induction k with
    | zero => intro l; rfl
    | succ k ih =>
      intro l
      cases l with
      | nil => simpa [HOL.EL, HOL.TL] using ih []
      | cons a l => simpa [HOL.EL, HOL.TL] using ih l
  intro ls x _
  rw [LASTN_DROP2]
  exact key _ _

/- HOL4: n < f ==> LLOOKUP (TAKE f xs) (n) = LLOOKUP xs (n) -/
theorem LLOOKUP_TAKE :
    ∀ {α : Type} (xs : List α) (n f : Nat), n < f → misc.LLOOKUP (TAKE f xs) n = misc.LLOOKUP xs n := by
  intro α xs n f h
  simp [misc.LLOOKUP, Aux.oEL_eq, List.getElem?_take, h]

/- HOL4: !l n. LENGTH (index_list l n) = LENGTH l -/
theorem LENGTH_index_list :
    ∀ {α : Type} (l : List α) (n : Nat), LENGTH (index_list l n) = LENGTH l := by
  intro α l n
  induction l with
  | nil => rfl
  | cons x xs ih => simp [index_list, ih]

/- HOL4: !xs i. i < LENGTH xs ==> (EL i (index_list xs k) = (k + LENGTH xs - i - 1, EL i xs)) -/
theorem EL_index_list {α : Type} [Nonempty α] :
    ∀ (xs : List α) (i k : Nat), i < LENGTH xs → HOL.EL i (index_list xs k) = (k + LENGTH xs - i - 1, HOL.EL i xs) := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro i k h
    cases i with
    | zero => simp [index_list, HOL.EL, HOL.HD]
    | succ i =>
      simp only [index_list, HOL.EL, HOL.TL]
      have hi : i < LENGTH xs := by simp at h; omega
      rw [ih i k hi]
      have hle : i + 1 ≤ LENGTH xs := by omega
      congr 1
      simp only [LENGTH, List.length_cons]
      have hs : xs.length + 1 = Nat.succ xs.length := by omega
      have hi' : i + 1 = Nat.succ i := by omega
      rw [hs, hi']
      omega

/- HOL4: ∀xs i. i < LENGTH xs ==> (EL i (index_list xs k) = (k + LENGTH xs - (i+1), EL i xs)) -/
theorem EL_index_list2 {α : Type} [Nonempty α] :
    ∀ (xs : List α) (i k : Nat), i < LENGTH xs → HOL.EL i (index_list xs k) = (k + LENGTH xs - (i + 1), HOL.EL i xs) := by
  intro xs i k h
  rw [EL_index_list xs i k h]
  congr 1 <;> omega

/- HOL4: !xs k. MAP SND (index_list xs k) = xs -/
theorem MAP_SND_index_list :
    ∀ {α : Type} (xs : List α) (k : Nat), MAP Prod.snd (index_list xs k) = xs := by
  intro α xs k
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [index_list, ih]

/- HOL4: ∀xs k. MAP FST (index_list xs k) = REVERSE (MAP ($+ k) (COUNT_LIST (LENGTH xs))) -/
theorem MAP_FST_index_list :
    ∀ {α : Type} (xs : List α) (k : Nat), MAP Prod.fst (index_list xs k) = REVERSE (MAP (fun x => x + k) (COUNT_LIST (LENGTH xs))) := by
  intro α xs k
  simp only [_root_.Aux.COUNT_LIST_eq]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [index_list, List.map_cons, ih, List.length_cons, List.range_succ, List.map_append,
      List.reverse_append]
    simp [Nat.add_comm]

/- HOL4: index_list xs k = ZIP(REVERSE(MAP($+ k)(COUNT_LIST (LENGTH xs))),xs) -/
theorem index_list_eq_ZIP :
    ∀ {α : Type} (xs : List α) (k : Nat), index_list xs k = ZIP (REVERSE (MAP (fun x => x + k) (COUNT_LIST (LENGTH xs))), xs) := by
  intro α xs k
  rw [← MAP_FST_index_list]
  induction xs with
  | nil => simp [index_list, HOL.ZIP]
  | cons x xs ih =>
    simp only [index_list, List.map_cons, HOL.ZIP]
    rw [← ih]

/- HOL4: ∀ls n v k. MEM (n,v) (index_list ls k) ⇒ n-k < LENGTH ls -/
theorem MEM_index_list_LIM :
    ∀ {α : Type} (ls : List α) (n k : Nat) (v : α), MEM (n, v) (index_list ls k) → n - k < LENGTH ls := by
  intro α ls n k v h
  induction ls with
  | nil => simp [index_list] at h
  | cons x xs ih =>
    simp only [index_list, List.mem_cons, Prod.mk.injEq] at h
    simp only [List.length_cons]
    rcases h with ⟨h, _⟩ | h
    · omega
    · have := ih h
      simp only [LENGTH] at this
      omega

/- HOL4: ∀ls n v. MEM (n,v) (index_list ls k) ⇒ EL (LENGTH ls - (n-k+1)) ls = v -/
theorem MEM_index_list_EL {α : Type} [Nonempty α] :
    ∀ (ls : List α) (n k : Nat) (v : α), MEM (n, v) (index_list ls k) → HOL.EL (LENGTH ls - (n - k + 1)) ls = v := by
  intro ls n k v h
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  have hi' : i < LENGTH ls := by rw [← LENGTH_index_list ls k]; exact hi
  have h1 := EL_index_list ls i k hi'
  rw [_root_.Aux.EL_eq i _ hi, he] at h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨hn, hv⟩ := h1
  rw [hv]
  congr 1
  simp only [LENGTH] at *
  omega

/- HOL4: ∀ls n. n < LENGTH ls + k ⇒ ALOOKUP (index_list ls k) n = LLOOKUP ls ((LENGTH ls + k) - (n+1)) -/
theorem ALOOKUP_index_list :
    ∀ {α : Type} (ls : List α) (n k : Nat), n < LENGTH ls + k → HOL.ALOOKUP (index_list ls k) n = misc.LLOOKUP ls ((LENGTH ls + k) - (n + 1)) := by
  intro α ls n k h
  simp only [misc.LLOOKUP, _root_.Aux.oEL_eq, LENGTH] at *
  induction ls with
  | nil => simp [index_list, HOL.ALOOKUP]
  | cons x xs ih =>
    simp only [List.length_cons] at h ⊢
    simp only [index_list, HOL.ALOOKUP]
    by_cases hn : k + xs.length = n
    · rw [if_pos hn, show xs.length + 1 + k - (n + 1) = 0 by omega]
      rfl
    · rw [if_neg hn, ih (by omega),
        show xs.length + 1 + k - (n + 1) = (xs.length + k - (n + 1)) + 1 by omega]
      rfl

/- HOL4: !xs ys zs. (LENGTH xs = LENGTH ys) /\ zs = MAP FST (FILTER SND (ZIP (ys, xs))) ==> (filter_bitmap xs ys = SOME (zs,[])) -/
theorem IMP_filter_bitmap_EQ_SOME_NIL {α : Type} :
    ∀ (xs : List Bool) (ys : List α) (zs : List α),
      LENGTH xs = LENGTH ys ∧ zs = MAP Prod.fst (FILTER (fun p : α × Bool => p.2 = true) (ZIP (ys, xs))) →
      stackSem.filter_bitmap xs ys = some (zs, []) := by
  rintro xs ys zs ⟨h, rfl⟩
  exact _root_.Aux.M13PartK.filter_zip xs ys h

/- HOL4: ∀bs ls xs ys. filter_bitmap bs ls = SOME(xs,ys) ⇒ LENGTH xs ≤ LENGTH bs -/
theorem filter_bitmap_length {α : Type} :
    ∀ (bs : List Bool) (ls xs ys : List α), stackSem.filter_bitmap bs ls = some (xs, ys) → LENGTH xs ≤ LENGTH bs := by
  exact _root_.Aux.M13PartK.filter_length

/- HOL4: ∀xs ys ls. filter_bitmap xs ys = SOME ls ⇒ LENGTH xs ≤ LENGTH ys -/
theorem filter_bitmap_length_input {α : Type} :
    ∀ (xs : List Bool) (ys : List α) (ls : List α × List α), stackSem.filter_bitmap xs ys = some ls → LENGTH xs ≤ LENGTH ys := by
  rintro xs ys ⟨a, b⟩ h
  exact ((_root_.Aux.M13PartK.filter_split xs ys a b).1 h).1

/- HOL4: ∀ys xs l. filter_bitmap ys (MAP SND xs) = SOME (MAP SND l,[]) /\ filter_bitmap ys (MAP FST xs) = SOME (MAP FST l,[]) ⇒ filter_bitmap ys xs = SOME (l,[]) -/
theorem filter_bitmap_MAP_IMP {α β : Type} :
    ∀ (ys : List Bool) (xs : List (α × β)) (l : List (α × β)),
      stackSem.filter_bitmap ys (MAP Prod.snd xs) = some (MAP Prod.snd l, []) ∧
      stackSem.filter_bitmap ys (MAP Prod.fst xs) = some (MAP Prod.fst l, []) →
      stackSem.filter_bitmap ys xs = some (l, []) := by
  rintro ys xs l ⟨h1, h2⟩
  simp only [MAP, _root_.Aux.M13PartK.filter_map] at h1 h2
  rcases hf : stackSem.filter_bitmap ys xs with _ | ⟨a, b⟩
  · simp [hf] at h1
  · simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.map_eq_nil_iff] at h1 h2
    obtain ⟨h1, rfl⟩ := h1
    rw [_root_.Aux.M13PartK.pair_list_ext a l h2.1 h1]

/- HOL4: !ys xs l. filter_bitmap ys xs = SOME (l,[]) ==> filter_bitmap ys (MAP SND xs) = SOME (MAP SND l,[]) -/
theorem filter_bitmap_IMP_MAP_SND {α β : Type} :
    ∀ (ys : List Bool) (xs : List (α × β)) (l : List (α × β)),
      stackSem.filter_bitmap ys xs = some (l, []) →
      stackSem.filter_bitmap ys (MAP Prod.snd xs) = some (MAP Prod.snd l, []) := by
  intro ys xs l h
  simp only [MAP, _root_.Aux.M13PartK.filter_map, h]
  rfl

/- HOL4: !ys xs l. filter_bitmap ys xs = SOME (l,[]) ==> filter_bitmap ys (MAP FST xs) = SOME (MAP FST l,[]) -/
theorem filter_bitmap_IMP_MAP_FST {α β : Type} :
    ∀ (ys : List Bool) (xs l : List (α × β)), stackSem.filter_bitmap ys xs = some (l, []) →
      stackSem.filter_bitmap ys (MAP Prod.fst xs) = some (MAP Prod.fst l, []) := by
  intro ys xs l h
  simp only [MAP, _root_.Aux.M13PartK.filter_map, h]
  rfl

/- HOL4: !h5 x4 l. filter_bitmap h5 (TAKE (LENGTH h5) x4) = SOME (MAP SND l,[]) ==> filter_bitmap h5 x4 = SOME (MAP SND l,DROP (LENGTH h5) x4) -/
theorem filter_bitmap_TAKE_LENGTH_IMP {α β : Type} :
    ∀ (h5 : List Bool) (x4 : List β) (l : List (α × β)),
      stackSem.filter_bitmap h5 (TAKE (LENGTH h5) x4) = some (MAP Prod.snd l, []) →
      stackSem.filter_bitmap h5 x4 = some (MAP Prod.snd l, DROP (LENGTH h5) x4) := by
  intro h5 x4 l h
  have hl := filter_bitmap_length_input _ _ _ h
  simp only [LENGTH, TAKE, List.length_take] at hl
  exact (_root_.Aux.M13PartK.filter_split h5 x4 _ _).2 ⟨by omega, h, rfl⟩

/- HOL4: filter_bitmap h5 (index_list (TAKE (LENGTH h5) x4) k) = SOME (l,[]) ==> filter_bitmap h5 x4 = SOME (MAP SND l, DROP (LENGTH h5) x4) -/
theorem filter_bitmap_lemma {α : Type} :
    ∀ (h5 : List Bool) (x4 : List α) (k : Nat) (l : List (Nat × α)),
      stackSem.filter_bitmap h5 (index_list (TAKE (LENGTH h5) x4) k) = some (l, []) →
      stackSem.filter_bitmap h5 x4 = some (MAP Prod.snd l, DROP (LENGTH h5) x4) := by
  intro h5 x4 k l h
  have h1 := filter_bitmap_IMP_MAP_SND _ _ _ h
  rw [MAP_SND_index_list] at h1
  exact filter_bitmap_TAKE_LENGTH_IMP h5 x4 l h1

/- HOL4: ∀b ls ls' x. filter_bitmap b ls = SOME (ls',[]) /\ MEM x ls' ⇒ MEM x ls -/
theorem filter_bitmap_MEM {α : Type} :
    ∀ (b : List Bool) (ls ls' : List α) (x : α),
      stackSem.filter_bitmap b ls = some (ls', []) ∧ MEM x ls' → MEM x ls := by
  rintro b ls ls' x ⟨h, hx⟩
  exact _root_.Aux.M13PartK.filter_mem b ls ls' [] x h hx

/- HOL4: !xs n x i. TAKE n (LUPDATE x i xs) = LUPDATE x i (TAKE n xs) -/
theorem TAKE_LUPDATE {α : Type} :
    ∀ (xs : List α) (n : Nat) (x : α) (i : Nat), TAKE n (HOL.LUPDATE x i xs) = HOL.LUPDATE x i (TAKE n xs) := by
  intro xs n x i
  simp only [HOL.TAKE, Aux.LUPDATE_eq, List.take_set]

/- HOL4: !xs n m h. n <= m ==> DROP n (LUPDATE h m xs) = LUPDATE h (m - n) (DROP n xs) -/
theorem DROP_LUPDATE_lemma1 {α : Type} :
    ∀ (xs : List α) (n m : Nat) (h : α), n ≤ m → DROP n (HOL.LUPDATE h m xs) = HOL.LUPDATE h (m - n) (DROP n xs) := by
  intro xs n m h hm
  simp only [HOL.DROP, Aux.LUPDATE_eq, List.drop_set]
  rw [if_neg]
  omega

/- HOL4: !xs n m h. m < n ==> DROP n (LUPDATE h m xs) = DROP n xs -/
theorem DROP_LUPDATE_lemma2 {α : Type} :
    ∀ (xs : List α) (n m : Nat) (h : α), m < n → DROP n (HOL.LUPDATE h m xs) = DROP n xs := by
  intro xs n m h hm
  simp only [HOL.DROP, Aux.LUPDATE_eq, List.drop_set]
  rw [if_pos hm]

/- HOL4: !n h m xs. DROP n (LUPDATE h m xs) = if m < n then DROP n xs else LUPDATE h (m - n) (DROP n xs) -/
theorem DROP_LUPDATE {α : Type} :
    ∀ (n : Nat) (h : α) (m : Nat) (xs : List α), DROP n (HOL.LUPDATE h m xs) =
      if m < n then DROP n xs else HOL.LUPDATE h (m - n) (DROP n xs) := by
  intro n h m xs
  by_cases hm : m < n
  · rw [if_pos hm, DROP_LUPDATE_lemma2 xs n m h hm]
  · rw [if_neg hm, DROP_LUPDATE_lemma1 xs n m h (Nat.le_of_not_gt hm)]

/- HOL4: MIN m1 m2 + n = MIN (m1 + n) (m2 + n) -/
theorem MIN_ADD :
    ∀ m1 m2 n : Nat, MIN m1 m2 + n = MIN (m1 + n) (m2 + n) := by
  intro m1 m2 n
  by_cases h : m1 < m2
  · simp [HOL.MIN, h, Nat.min_eq_right (Nat.le_of_lt h)]
  · have hn : m2 ≤ m1 := Nat.le_of_not_gt h
    simp [HOL.MIN, h, hn, Nat.min_eq_left hn]

/- HOL4: !xs n ys. LENGTH (list_LUPDATE xs n ys) = LENGTH ys -/
theorem LENGTH_list_LUPDATE {α : Type} :
    ∀ (xs ys : List α) (n : Nat), LENGTH (list_LUPDATE xs n ys) = LENGTH ys := by
  intro xs
  induction xs with
  | nil => intro ys n; rfl
  | cons x xs ih =>
      intro ys n
      have hl : ∀ (j : Nat) (z : List α), LENGTH (HOL.LUPDATE x j z) = LENGTH z := by
        intro j z
        induction j generalizing z <;> cases z <;> simp [HOL.LUPDATE, *]
      simp [list_LUPDATE, ih, hl]

/- HOL4: !ys xs n i. TAKE n (list_LUPDATE ys i xs) = list_LUPDATE ys i (TAKE n xs) -/
theorem TAKE_list_LUPDATE {α : Type} :
    ∀ (ys xs : List α) (n i : Nat), TAKE n (list_LUPDATE ys i xs) = list_LUPDATE ys i (TAKE n xs) := by
  intro ys
  induction ys with
  | nil => simp [list_LUPDATE]
  | cons y ys ih =>
    intro xs n i
    simp only [list_LUPDATE]
    rw [ih]
    rw [TAKE_LUPDATE]

/- HOL4: !xs i n ys. i + LENGTH xs <= n ==> LLOOKUP (list_LUPDATE xs i ys) n = LLOOKUP ys n -/
theorem LLOOKUP_list_LUPDATE_IGNORE {α : Type} :
    ∀ (xs ys : List α) (i n : Nat), i + LENGTH xs ≤ n →
      misc.LLOOKUP (list_LUPDATE xs i ys) n = misc.LLOOKUP ys n := by
  intro xs
  induction xs with
  | nil => intro ys i n h; rfl
  | cons x xs ih =>
    intro ys i n h
    simp only [LENGTH, List.length_cons] at h
    simp only [list_LUPDATE]
    rw [ih (ys := HOL.LUPDATE x i ys) (i := i + 1) (n := n)
      (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h)]
    rw [misc.LLOOKUP_LUPDATE]
    by_cases he : i = n
    · omega
    · simp [he]

/- HOL4: !ys n m xs. n <= m ==> DROP n (list_LUPDATE ys m xs) = list_LUPDATE ys (m - n) (DROP n xs) -/
theorem DROP_list_LUPDATE {α : Type} :
    ∀ (ys xs : List α) (n m : Nat), n ≤ m →
      DROP n (list_LUPDATE ys m xs) = list_LUPDATE ys (m - n) (DROP n xs) := by
  intro ys
  induction ys with
  | nil => intro xs n m h; rfl
  | cons y ys ih =>
    intro xs n m h
    simp only [list_LUPDATE]
    rw [ih (xs := HOL.LUPDATE y m xs) (n := n) (m := m + 1) (by omega)]
    rw [DROP_LUPDATE_lemma1 xs n m y h]
    congr 1
    omega

/- HOL4: !xs i ys n. LENGTH xs + i <= n ==> DROP n (list_LUPDATE xs i ys) = DROP n ys -/
theorem DROP_list_LUPDATE_IGNORE {α : Type} :
    ∀ (xs ys : List α) (i n : Nat), LENGTH xs + i ≤ n → DROP n (list_LUPDATE xs i ys) = DROP n ys := by
  intro xs
  induction xs with
  | nil => intro ys i n h; rfl
  | cons x xs ih =>
    intro ys i n h
    simp only [LENGTH, List.length_cons] at h
    simp only [list_LUPDATE]
    rw [ih (ys := HOL.LUPDATE x i ys) (i := i + 1) (n := n)
      (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h)]
    rw [DROP_LUPDATE_lemma2 ys n i x]
    omega

/- HOL4: !xs i. list_LUPDATE xs i [] = [] -/
theorem list_LUPDATE_NIL {α : Type} :
    ∀ (xs : List α) (i : Nat), list_LUPDATE xs i [] = [] := by
  intro xs
  induction xs with
  | nil => intro i; rfl
  | cons x xs ih => intro i; simp [list_LUPDATE, Aux.LUPDATE_eq, ih]

/- HOL4: !xs n w. LUPDATE w n xs = TAKE n xs ++ LUPDATE w 0 (DROP n xs) -/
theorem LUPDATE_TAKE_LEMMA {α : Type} :
    ∀ (xs : List α) (n : Nat) (w : α), HOL.LUPDATE w n xs = TAKE n xs ++ HOL.LUPDATE w 0 (DROP n xs) := by
  intro xs
  induction xs with
  | nil => intro n w; cases n <;> rfl
  | cons x xs ih =>
    intro n w
    cases n with
    | zero => rfl
    | succ n =>
      simp only [HOL.LUPDATE, HOL.TAKE, HOL.DROP, List.take_succ_cons, List.drop_succ_cons]
      rw [ih n w]
      simp

/- HOL4: !xs (ys:'a list) n. list_LUPDATE xs n ys = TAKE n ys ++ list_LUPDATE xs 0 (DROP n ys) -/
theorem list_LUPDATE_TAKE_DROP {α : Type} :
    ∀ (xs ys : List α) (n : Nat), list_LUPDATE xs n ys = TAKE n ys ++ list_LUPDATE xs 0 (DROP n ys) := by
  have key : ∀ (xs ys : List α) (n m : Nat), n ≤ m → TAKE n (list_LUPDATE xs m ys) = TAKE n ys := by
    intro xs
    induction xs with
    | nil => intro ys n m _; rfl
    | cons x xs ih =>
      intro ys n m h
      simp only [list_LUPDATE]
      rw [ih _ n (m + 1) (by omega), TAKE_LUPDATE, _root_.Aux.LUPDATE_eq]
      apply List.set_eq_of_length_le
      simp only [List.length_take]
      omega
  intro xs ys n
  have h1 := key xs ys n n (Nat.le_refl n)
  have h2 := DROP_list_LUPDATE xs ys n n (Nat.le_refl n)
  rw [Nat.sub_self] at h2
  rw [← h1, ← h2]
  exact (List.take_append_drop n _).symm

/- HOL4: !xs x ys y. list_LUPDATE (x::xs) 0 (y::ys) = x :: list_LUPDATE xs 0 ys -/
theorem list_LUPDATE_0_CONS {α : Type} :
    ∀ (xs ys : List α) (x y : α), list_LUPDATE (x :: xs) 0 (y :: ys) = x :: list_LUPDATE xs 0 ys := by
  intro xs ys x y
  show list_LUPDATE xs 1 (x :: ys) = _
  rw [list_LUPDATE_TAKE_DROP]
  rfl

/- HOL4: !xs ys zs. LENGTH xs = LENGTH ys ==> (list_LUPDATE xs 0 (ys ++ zs) = xs ++ zs) -/
theorem list_LUPDATE_APPEND {α : Type} :
    ∀ (xs ys zs : List α), LENGTH xs = LENGTH ys → list_LUPDATE xs 0 (ys ++ zs) = xs ++ zs := by
  intro xs
  induction xs with
  | nil =>
    intro ys zs h
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    intro ys zs h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.cons_append]
      rw [list_LUPDATE_0_CONS, ih ys zs (by simpa using h)]

/- HOL4: 0 < d ==> (m DIV d + 1 = (m + d) DIV d) -/
theorem DIV_ADD_1 :
    ∀ m d : Nat, 0 < d → (m / d + 1 = (m + d) / d) := by
  intro m d h
  exact (Nat.add_div_right m h).symm


/- HOL4: ∀bs. n2w (bits_to_word bs) = bitmap_word bs -/
theorem n2w_bits_to_word {α : Type} :
    ∀ bs, (n2w (bits_to_word bs) : word α) = bitmap_word bs := by
  intro bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => rw [bits_to_word, bitmap_word, _root_.Aux.M13PartK.n2w_double, ih]
    | true =>
      rw [bits_to_word, bitmap_word, _root_.Aux.M13PartK.n2w_double_one, ih]
      exact (word_shift_or_1 _).symm
/- HOL4: ∀xs d. MAP n2w (word_list xs d) = bitmap_words xs d -/
theorem MAP_n2w_word_list {α : Type} :
    ∀ xs d, MAP (n2w (α := α)) (word_list xs d) = bitmap_words xs d := by
  intro xs d
  have key : ∀ (n : Nat) (xs : List Bool), xs.length ≤ n →
      MAP (n2w (α := α)) (word_list xs d) = bitmap_words xs d := by
    intro n
    induction n with
    | zero =>
      intro xs h
      rw [_root_.Aux.M13PartK.word_list_eq, bitmap_words, if_pos (Or.inl (by omega)),
        if_pos (Or.inl (by omega))]
      simp only [MAP, List.map_cons, List.map_nil, n2w_bits_to_word]
    | succ n ih =>
      intro xs h
      rw [_root_.Aux.M13PartK.word_list_eq, bitmap_words]
      by_cases hc : xs.length ≤ d ∨ d = 0
      · rw [if_pos hc, if_pos hc]
        simp only [MAP, List.map_cons, List.map_nil, n2w_bits_to_word]
      · rw [if_neg hc, if_neg hc, ← ih _ (by simp; omega)]
        simp only [MAP, List.map_cons, n2w_bits_to_word]
  exact key _ xs (Nat.le_refl _)
/- HOL4: ∀ws. n2w (chunk_to_bits ws) = bitmap_chunk_bits ws -/
theorem n2w_chunk_to_bits {α : Type} :
    ∀ (ws : List (Prop × Int)), (n2w (chunk_to_bits ws) : word α) = bitmap_chunk_bits ws := by
  intro ws
  induction ws with
  | nil => rfl
  | cons p ws ih =>
    obtain ⟨b, w⟩ := p
    by_cases hb : b
    · simp only [chunk_to_bits, bitmap_chunk_bits, hb, if_true]
      rw [_root_.Aux.M13PartK.n2w_double_one, ih]
    · simp only [chunk_to_bits, bitmap_chunk_bits, hb, if_false]
      rw [_root_.Aux.M13PartK.n2w_double, ih]
/- HOL4: n2w (Num (w % &(2 ** dimindex (:α)))) = (i2w w:α word) -/
theorem n2w_Num_int_mod {α : Type} (w : Int) :
    (n2w (Int.toNat (HOL.int_mod w (Int.ofNat (2 ^ dimindex α))))) = (i2w w : word α) := by
  have hp : 0 < 2 ^ dimindex α := Nat.two_pow_pos _
  have h0 : ¬ (Int.ofNat (2 ^ dimindex α) = 0) := by
    intro e
    have h2 : 2 ^ dimindex α = 0 := Int.ofNat.inj e
    exact absurd h2 (Nat.ne_of_gt hp)
  have h1 : Int.fmod w (Int.ofNat (2 ^ dimindex α)) = w % Int.ofNat (2 ^ dimindex α) :=
    Int.fmod_eq_emod_of_nonneg w (Int.natCast_nonneg _)
  rw [HOL.int_mod, if_neg h0, h1]
  exact _root_.Aux.M13PartK.n2w_toNat_emod w
/- HOL4: MAP n2w (chunk_to_bitmap (dimindex (:α)) ws) = (bitmap_chunk ws:α word list) -/
theorem MAP_n2w_chunk_to_bitmap {α : Type} (ws : List (Prop × Int)) :
    MAP (n2w (α := α)) (chunk_to_bitmap (dimindex α) ws) = bitmap_chunk ws := by
  unfold chunk_to_bitmap bitmap_chunk
  simp only [MAP]
  rw [List.map_cons, n2w_chunk_to_bits, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  exact _root_.Aux.M13PartK.n2w_Num_emod p.2
/- HOL4: ∀ws n. MAP n2w (const_words_to_bitmap (dimindex (:α)) ws n) = (bitmap_consts ws n:α word list) -/
theorem MAP_n2w_const_words_to_bitmap {α : Type} :
    ∀ (ws : List (Prop × Int)) n,
      MAP (n2w (α := α)) (const_words_to_bitmap (dimindex α) ws n) = bitmap_consts ws n := by
  intro ws n
  induction n using Nat.strongRecOn generalizing ws with
  | ind n ih =>
    rw [const_words_to_bitmap, bitmap_consts]
    by_cases hc : n < dimindex α - 1 ∨ dimindex α - 1 = 0
    · simp only [hc, if_true]
      exact MAP_n2w_chunk_to_bitmap ws
    · simp only [hc, if_false]
      have h1 := MAP_n2w_chunk_to_bitmap (α := α) (ws.take (dimindex α - 1))
      have h2 := ih (n - (dimindex α - 1)) (by omega) (ws.drop (dimindex α - 1))
      simp only [MAP] at h1 h2 ⊢
      rw [List.map_append, h1, h2]
/- HOL4: !xs d. 0 < d ==> (LENGTH (word_list xs d) = (LENGTH xs - 1) DIV d + 1) -/
theorem LENGTH_word_list_lemma :
    ∀ xs d, 0 < d → LENGTH (word_list xs d) = (LENGTH xs - 1) / d + 1 := by
  intro xs d hd
  exact _root_.Aux.M13PartK.length_word_list d hd _ xs (Nat.le_refl _)
/- HOL4: !xs d. LENGTH (word_list xs d) = if d = 0 then 1 else (LENGTH xs - 1) DIV d + 1 -/
theorem LENGTH_word_list :
    ∀ xs d, LENGTH (word_list xs d) = if d = 0 then 1 else (LENGTH xs - 1) / d + 1 := by
  intro xs d
  by_cases hd : d = 0
  · rw [if_pos hd, _root_.Aux.M13PartK.word_list_eq, if_pos (Or.inr hd)]
    rfl
  · rw [if_neg hd]
    exact LENGTH_word_list_lemma xs d (by omega)
/- HOL4: (list_rearrange I = I) -/
theorem list_rearrange_I {α : Type} [Nonempty α] :
    (wordSem.list_rearrange (fun n => n) : List α → List α) = (fun xs => xs) := by
  funext xs
  unfold wordSem.list_rearrange
  split
  · rw [_root_.Aux.GENLIST_eq]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact _root_.Aux.EL_eq i xs h2
  · rfl
/- HOL4: ∀l1 l2 bits. read_bitmap l1 = SOME bits ⇒ read_bitmap (l1 ++ l2) = SOME bits -/
theorem read_bitmap_append_extra {α : Type} :
    ∀ (l1 l2 : List (word α)) bits, read_bitmap l1 = some bits → read_bitmap (l1 ++ l2) = some bits := by
  exact _root_.Aux.M13PartK.read_bitmap_append
/- HOL4: ∀bitmaps w bits more_bitmaps. full_read_bitmap bitmaps w = SOME bits ⇒ full_read_bitmap (bitmaps ++ more_bitmaps) w = SOME bits -/
theorem full_read_bitmap_append {α β : Type} :
    ∀ (bitmaps : List (word α)) (w : wordSem.word_loc β) bits more_bitmaps,
      full_read_bitmap bitmaps w = some bits → full_read_bitmap (bitmaps ++ more_bitmaps) w = some bits := by
  intro bitmaps w bits more h
  cases w with
  | Loc a b => simp [full_read_bitmap] at h
  | Word w =>
    simp only [full_read_bitmap] at h ⊢
    by_cases hw : w = 0
    · simp [hw] at h
    · rw [if_neg hw] at h ⊢
      rw [List.drop_append]
      exact read_bitmap_append_extra _ _ _ h
/- HOL4: ∀bitmaps frames stack lens more_bitmaps result. abs_stack bitmaps frames stack lens = SOME result ⇒ abs_stack (bitmaps ++ more_bitmaps) frames stack lens = SOME result -/
theorem abs_stack_bitmaps_prefix {α β : Type} :
    ∀ (bitmaps : List (word α)) (frames : List (wordSem.stack_frame β)) stack lens more_bitmaps result,
      abs_stack bitmaps frames stack lens = some result → abs_stack (bitmaps ++ more_bitmaps) frames stack lens = some result := by
  intro bm frames
  induction frames with
  | nil =>
    intro stack lens more result h
    cases lens with
    | nil => rw [abs_stack] at h ⊢; exact h
    | cons len lens => simp [abs_stack] at h
  | cons fr xs ih =>
    intro stack lens more result h
    obtain ⟨n, l0, l, hh⟩ := fr
    cases stack with
    | nil => cases hh <;> cases lens <;> simp [abs_stack] at h
    | cons w stack =>
      cases lens with
      | nil => cases hh <;> simp [abs_stack] at h
      | cons len lens =>
        cases hh with
        | none =>
          simp only [abs_stack] at h ⊢
          cases hb : full_read_bitmap bm w with
          | none => simp [hb] at h
          | some bits =>
            rw [full_read_bitmap_append _ _ _ more hb]
            simp only [hb] at h ⊢
            split at h
            · cases h
            · rename_i hc
              rw [if_neg hc]
              obtain ⟨ys, h1, h2⟩ := Option.map_eq_some_iff.1 h
              rw [ih _ _ more _ h1, Option.map_some, h2]
        | some hh =>
          rw [abs_stack.eq_def] at h ⊢
          dsimp only at h ⊢
          split at h
          · cases h
          · rename_i hw
            rw [if_neg hw]
            rcases stack with _ | ⟨loc, _ | ⟨hv, _ | ⟨w', rest⟩⟩⟩
            · cases h
            · cases h
            · cases h
            · simp only at h ⊢
              cases hb : full_read_bitmap bm w' with
              | none => simp [hb] at h
              | some bits =>
                rw [full_read_bitmap_append _ _ _ more hb]
                simp only [hb] at h ⊢
                split at h
                · cases h
                · rename_i hc
                  rw [if_neg hc]
                  obtain ⟨ys, h1, h2⟩ := Option.map_eq_some_iff.1 h
                  rw [ih _ _ more _ h1, Option.map_some, h2]
/- HOL4: !xs f. MAP SND (MAP_FST f xs) = MAP SND xs -/
theorem MAP_SND_MAP_FST {α β γ : Type} :
    ∀ (xs : List (α × β)) (f : α → γ), MAP Prod.snd (MAP_FST f xs) = MAP Prod.snd xs := by
  intro xs f
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [MAP_FST, ih]
/- HOL4: stack_size_rel f s_locals_size s_stack_limit s_stack_max s_stack t_stack t_stack_space extra ⇔ (f <> 0 ==> the f s_locals_size = f) /\ s_stack_limit = LENGTH t_stack /\ LENGTH t_stack - t_stack_space - f - extra <= the (LENGTH t_stack - t_stack_space - f - extra) s_stack_max /\ (IS_SOME s_stack_max ==> IS_SOME (stack_size s_stack)) /\ (IS_SOME s_stack_max ==> IS_SOME s_locals_size) /\ (IS_SOME s_stack_max ==> the (LENGTH t_stack - t_stack_space - f - extra) (stack_size s_stack) = LENGTH t_stack - t_stack_space - f - extra) -/
theorem stack_size_rel_iff {α β : Type} (f : Nat) (s_locals_size : Option Nat) (s_stack_limit : Nat)
    (s_stack_max : Option Nat) (s_stack : List (wordSem.stack_frame α)) (t_stack : List β) (t_stack_space extra : Nat) :
    stack_size_rel f s_locals_size s_stack_limit s_stack_max s_stack t_stack t_stack_space extra ↔
      (f ≠ 0 → s_locals_size.getD f = f) ∧ s_stack_limit = LENGTH t_stack ∧
      LENGTH t_stack - t_stack_space - f - extra ≤ s_stack_max.getD (LENGTH t_stack - t_stack_space - f - extra) ∧
      (s_stack_max.isSome → (wordSem.stack_size s_stack).isSome) ∧
      (s_stack_max.isSome → s_locals_size.isSome) ∧
      (s_stack_max.isSome → (wordSem.stack_size s_stack).getD (LENGTH t_stack - t_stack_space - f - extra) = LENGTH t_stack - t_stack_space - f - extra) := by
  unfold stack_size_rel
  cases s_stack_max with
  | none => simp
  | some m =>
    cases hz : wordSem.stack_size s_stack with
    | none => simp
    | some z =>
      simp only [Option.some.injEq, forall_eq', Option.getD_some, Option.isSome_some, true_implies,
        exists_eq_left', true_and]
/- HOL4: DROP n (list_LUPDATE ys n xs) = list_LUPDATE ys 0 (DROP n xs) -/
theorem DROP_list_LUPDATE_lemma {α : Type} (n : Nat) (xs ys : List α) :
    DROP n (list_LUPDATE ys n xs) = list_LUPDATE ys 0 (DROP n xs) := by
  simpa using (DROP_list_LUPDATE ys xs n n (Nat.le_refl n))
/- HOL4: !bs i. i < dimindex (:'a) /\ i < LENGTH bs ==> ((bitmap_word bs:'a word) ' i = EL i bs) -/
theorem bitmap_word_bit {α : Type} :
    ∀ bs i, i < dimindex α ∧ i < LENGTH bs → (fcp_index (bitmap_word bs : word α) i ↔ HOL.EL i bs = true) := by
  rintro bs i ⟨h1, h2⟩
  rw [← n2w_bits_to_word, _root_.Aux.M13PartK.fcp_bits bs i h1, List.getElem?_eq_getElem h2,
    Option.getD_some, _root_.Aux.EL_eq i bs h2]
/- HOL4: !bs i. i < dimindex (:'a) /\ LENGTH bs <= i ==> ~((bitmap_word bs:'a word) ' i) -/
theorem bitmap_word_miss {α : Type} :
    ∀ bs i, i < dimindex α ∧ LENGTH bs ≤ i → ¬ fcp_index (bitmap_word bs : word α) i := by
  rintro bs i ⟨h1, h2⟩
  rw [← n2w_bits_to_word, _root_.Aux.M13PartK.fcp_bits bs i h1, List.getElem?_eq_none h2]
  simp
/- HOL4: !bs b. bitmap_word (SNOC b bs) = (if b then 1w else 0w) ≪ (LENGTH bs) ‖ (bitmap_word bs) -/
theorem bitmap_word_SNOC {α : Type} :
    ∀ bs b, (bitmap_word (SNOC b bs) : word α) =
      ((if b then (1 : word α) else (0 : word α)) <<< LENGTH bs) ||| bitmap_word bs := by
  intro bs b
  induction bs with
  | nil => cases b <;> simp [HOL.SNOC, bitmap_word]
  | cons c bs ih =>
    cases c <;>
      simp only [HOL.SNOC, bitmap_word, ih, BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add,
        LENGTH, List.length_cons, BitVec.or_assoc]
/- HOL4: 8 <= dimindex (:'a) ==> (list_LUPDATE (MAP Word (MAP n2w (write_bitmap (dimindex (:α)) names k f'))) 0 xs <> [Word (0w:'a word)]) -/
theorem list_LUPDATE_write_bitmap_NOT_NIL {α : Type} (names : HOL.num_set) (k f' : Nat) (xs : List (word_loc α)) :
    8 ≤ dimindex α → list_LUPDATE (MAP wordSem.Word (MAP n2w (write_bitmap (dimindex α) names k f'))) 0 xs ≠ [wordSem.Word (0 : word α)] := by
  intro h8 e
  unfold write_bitmap at e
  obtain ⟨w, ws, hw, hne⟩ := _root_.Aux.M13PartK.word_list_head (α := α) (by omega)
    (HOL.GENLIST (fun x => if x ∈ (sptree.toAList names).map (fun p => f'-1-(p.1/2-k)) then true else false) f')
  rw [hw] at e
  simp only [MAP, List.map_cons] at e
  cases xs with
  | nil => rw [list_LUPDATE_NIL] at e; cases e
  | cons x xs =>
    rw [list_LUPDATE_0_CONS] at e
    simp only [List.cons.injEq, wordSem.word_loc.Word.injEq] at e
    exact hne e.1
/- HOL4: !qs. LENGTH qs + 1 < dimindex (:'a) ==> bit_length (bitmap_word (qs ++ [T]):'a word) = LENGTH qs + 1 -/
theorem bit_length_bitmap_word {α : Type} :
    ∀ qs, LENGTH qs + 1 < dimindex α → bit_length (bitmap_word (qs ++ [true]) : word α) = LENGTH qs + 1 := by
  intro qs h
  rw [← n2w_bits_to_word]
  exact _root_.Aux.M13PartK.bit_length_bits qs (Nat.le_of_lt h)
/- HOL4: (bitmap_word xs:'a word) = bitstring$v2w (REVERSE xs) -/
theorem bits_to_word_bitstring_reverse {α : Type} (xs : List Bool) :
    (bitmap_word xs : word α) = HOL.v2w (MAP (fun b => b = true) (REVERSE xs)) := by
  rw [_root_.Aux.M13PartK.v2w_bits, n2w_bits_to_word]
/- HOL4: LENGTH (xs ++ ys) <= dimindex (:'a) ==> GENLIST (\i. (bitmap_word (xs ++ ys):'a word) ' i) (LENGTH xs) = xs -/
theorem GENLIST_bitmap_word_alt {α : Type} (xs ys : List Bool) :
    LENGTH (xs ++ ys) ≤ dimindex α → GENLIST (fun i => decide (fcp_index (bitmap_word (xs ++ ys) : word α) i)) (LENGTH xs) = xs := by
  intro h
  rw [← n2w_bits_to_word]
  have hl : xs.length ≤ dimindex α := by
    simp only [LENGTH, List.length_append] at h
    omega
  refine Eq.trans ?_ (_root_.Aux.M13PartK.genlist_bits (α := α) xs ys hl)
  congr 1
/- HOL4: LENGTH qs' + 1 < dimindex (:'a) ==> GENLIST (\i. (bitmap_word (qs' ++ [T]):'a word) ' i) (LENGTH qs') = qs' -/
theorem GENLIST_bitmap_word {α : Type} (qs' : List Bool) :
    LENGTH qs' + 1 < dimindex α → GENLIST (fun i => decide (fcp_index (bitmap_word (qs' ++ [true]) : word α) i)) (LENGTH qs') = qs' := by
  intro h
  apply GENLIST_bitmap_word_alt
  simp only [LENGTH, List.length_append, List.length_singleton]
  exact Nat.le_of_lt h
/- HOL4: 8 <= dimindex (:'a) ==> read_bitmap ((bitmap_words (qs ++ [T]) (dimindex (:'a) - 1)) ++ (xs:'a word list)) = SOME qs -/
theorem read_bitmap_bitmap_words {α : Type} (qs : List Bool) (xs : List (word α)) :
    8 ≤ dimindex α → read_bitmap (bitmap_words (qs ++ [true]) (dimindex α - 1) ++ xs) = some qs := by
  intro h
  rw [← MAP_n2w_word_list]
  exact _root_.Aux.M13PartK.read_bitmap_word_list (by omega) xs _ qs (Nat.le_refl _)
/- HOL4: n1 + n2 + n3 <= LENGTH xs ==> ?xs2 xs3. (DROP n1 xs = xs2 ++ xs3) /\ n2 = LENGTH xs2 -/
theorem APPEND_LEMMA {α : Type} (n1 n2 n3 : Nat) (xs : List α) :
    n1 + n2 + n3 ≤ LENGTH xs → ∃ xs2 xs3, DROP n1 xs = xs2 ++ xs3 ∧ n2 = LENGTH xs2 := by
  intro h
  refine ⟨(xs.drop n1).take n2, (xs.drop n1).drop n2, (List.take_append_drop _ _).symm, ?_⟩
  simp only [LENGTH, List.length_take, List.length_drop] at *
  omega
/- HOL4: 8 ≤ dimindex (:α) ⇒ read_bitmap (MAP n2w (write_bitmap (dimindex (:α)) names k f'):α word list) = SOME (GENLIST (λx. MEM x (MAP (λ(r,y). f' - 1 - (r DIV 2 - k)) (toAList names))) f') -/
theorem read_bitmap_write_bitmap {α : Type} (names : HOL.num_set) (k f' : Nat) :
    8 ≤ dimindex α → read_bitmap (MAP n2w (write_bitmap (dimindex α) names k f') : List (word α)) =
      some (GENLIST (fun x => decide (MEM x (MAP (fun p => f' - 1 - (p.1 / 2 - k)) (sptree.toAList names)))) f') := by
  intro h
  unfold write_bitmap
  have h1 := _root_.Aux.M13PartK.read_bitmap_word_list (α := α) (by omega) [] _
    (HOL.GENLIST (fun x => if x ∈ (sptree.toAList names).map (fun p => f'-1-(p.1/2-k)) then true else false) f')
    (Nat.le_refl _)
  rw [List.append_nil] at h1
  rw [h1]
  congr 2
/- HOL4: ∀bs n bs' n' i (cur:α word list). i < dimword (:α) ∧ IS_SOME (read_bitmap (MAP n2w bm:α word list)) ∧ n = LENGTH cur + LENGTH (append bs) ∧ insert_bitmap bm (bs, n) = ((bs',n'),i) ⇒ read_bitmap (DROP (i MOD dimword (:α)) (cur++MAP n2w (append bs'))) = read_bitmap (MAP n2w bm:α word list) -/
theorem read_bitmap_insert_bitmap {α : Type} (bm : List Nat) :
    ∀ bs n bs' n' i (cur : List (word α)), i < dimword α ∧ (read_bitmap (MAP n2w bm : List (word α))).isSome ∧
      n = LENGTH cur + LENGTH (misc.append bs) ∧ insert_bitmap bm (bs, n) = ((bs', n'), i) →
      read_bitmap (DROP (i % dimword α) (cur ++ MAP n2w (misc.append bs'))) = read_bitmap (MAP n2w bm : List (word α)) := by
  rintro bs n bs' n' i cur ⟨hi, _, hn, h⟩
  simp only [insert_bitmap, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, _⟩, rfl⟩ := h
  rw [Nat.mod_eq_of_lt hi, _root_.Aux.M13PartK.append_snoc_list]
  simp only [MAP, DROP]
  rw [List.map_append, ← List.append_assoc, List.drop_left' (by simp [hn])]
/- HOL4: ∀bs wstack sstack lens stack. abs_stack bs wstack sstack lens = SOME stack ⇒ LENGTH stack = LENGTH wstack ∧ LENGTH lens = LENGTH wstack -/
theorem abs_stack_IMP_LENGTH {α β : Type} :
    ∀ (bs : List (word α)) (wstack : List (wordSem.stack_frame β)) sstack lens stack, abs_stack bs wstack sstack lens = some stack →
      LENGTH stack = LENGTH wstack ∧ LENGTH lens = LENGTH wstack := by
  intro bs wstack
  induction wstack with
  | nil =>
    intro sstack lens stack h
    cases lens with
    | nil =>
      rw [abs_stack] at h
      split at h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
    | cons len lens => simp [abs_stack] at h
  | cons fr xs ih =>
    intro sstack lens stack h
    obtain ⟨n, l0, l, hh⟩ := fr
    cases sstack with
    | nil => cases hh <;> cases lens <;> simp [abs_stack] at h
    | cons w sstack =>
      cases lens with
      | nil => cases hh <;> simp [abs_stack] at h
      | cons len lens =>
        cases hh with
        | none =>
          simp only [abs_stack] at h
          split at h
          · cases h
          · split at h
            · cases h
            · obtain ⟨ys, h1, rfl⟩ := Option.map_eq_some_iff.1 h
              have := ih _ _ _ h1
              simp only [LENGTH, List.length_cons] at *
              omega
        | some hh =>
          rw [abs_stack.eq_def] at h
          dsimp only at h
          split at h
          · cases h
          · split at h
            · split at h
              · cases h
              · split at h
                · cases h
                · obtain ⟨ys, h1, rfl⟩ := Option.map_eq_some_iff.1 h
                  have := ih _ _ _ h1
                  simp only [LENGTH, List.length_cons] at *
                  omega
            · cases h
/- HOL4: !xs x. SORTED (\x y. FST x > FST y:num) (x::xs) ==> SORTED (\x y. FST x > FST y) xs /\ ~(MEM x xs) /\ (!y. MEM y xs ==> FST x > FST y) -/
theorem SORTED_FST_LESS_IMP {α : Type} {x : Nat × α} {xs : List (Nat × α)} :
    HOL.SORTED (fun x y : Nat × α => x.1 > y.1) (x :: xs) →
      HOL.SORTED (fun x y : Nat × α => x.1 > y.1) xs ∧ ¬ MEM x xs ∧
      (∀ y, MEM y xs → x.1 > y.1) := by
  intro h
  obtain ⟨h1, h2⟩ := _root_.Aux.M13PartK.sorted_cons xs x h
  exact ⟨h1, fun hx => Nat.lt_irrefl _ (h2 x hx), h2⟩
/- HOL4: !xs ys. SORTED (\x y. FST x > FST y:num) ys /\ SORTED (\x y. FST x > FST y) xs /\ (!x. MEM x ys <=> MEM x xs) ==> (xs = ys) -/
theorem SORTED_IMP_EQ_LISTS {α : Type} (xs ys : List (Nat × α)) :
    HOL.SORTED (fun x y : Nat × α => x.1 > y.1) ys ∧
      HOL.SORTED (fun x y : Nat × α => x.1 > y.1) xs ∧
      (∀ x, MEM x ys ↔ MEM x xs) → xs = ys := by
  rintro ⟨h1, h2, h3⟩
  exact _root_.Aux.M13PartK.sorted_ext xs ys h2 h1 h3
/- HOL4: transitive key_val_compare -/
theorem transitive_key_val_compare {α : Type} : HOL.transitive (@wordSem.key_val_compare α) := by
  exact _root_.Aux.M13PartK.key_val_trans
/- HOL4: total key_val_compare -/
theorem total_key_val_compare {α : Type} : HOL.total (@wordSem.key_val_compare α) := by
  intro x y
  unfold wordSem.key_val_compare
  rcases x with ⟨xk, xv⟩
  rcases y with ⟨yk, yv⟩
  by_cases hxy : xk > yk
  · exact Or.inl (Or.inl hxy)
  by_cases hyx : yk > xk
  · exact Or.inr (Or.inl hyx)
  have heq : xk = yk := by omega
  subst yk
  have hword : ∀ (a b : HOL.word α), HOL.word_le a b ∨ HOL.word_le b a := by
    intro a b
    unfold HOL.word_le
    by_cases h : HOL.word_msb a = HOL.word_msb b
    · simp only [if_pos h, if_pos h.symm]
      exact Nat.le_total _ _
    · by_cases ha : HOL.word_msb a <;> by_cases hb : HOL.word_msb b <;> simp [h, ha, hb] <;> omega
  cases xv with
  | Word a =>
      cases yv with
      | Word b =>
          rcases hword a b with hab | hba
          · exact Or.inl (Or.inr ⟨rfl, hab⟩)
          · exact Or.inr (Or.inr ⟨rfl, hba⟩)
      | Loc c d => exact Or.inl (Or.inr ⟨rfl, by simp⟩)
  | Loc a b =>
      cases yv with
      | Word c => exact Or.inr (Or.inr ⟨rfl, by simp⟩)
      | Loc c d =>
          by_cases hac : a > c
          · exact Or.inl (Or.inr ⟨rfl, Or.inl hac⟩)
          by_cases hca : c > a
          · exact Or.inr (Or.inr ⟨rfl, Or.inl hca⟩)
          have hae : a = c := by omega
          subst c
          by_cases hbd : b ≥ d
          · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨rfl, hbd⟩⟩)
          · have hdb : d ≥ b := by omega
            exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, hdb⟩⟩)
/- HOL4: SORTS sort key_val_compare -/
theorem SORTS_SORT_key_val_compare {α : Type} :
    HOL.SORTS (@mllist.sort (Nat × wordSem.word_loc α)) (@wordSem.key_val_compare α) := by
  intro l
  exact ⟨mllist.sort_PERM _ _, mllist.sort_SORTED _ _ ⟨Aux.M13PartL.kvc_trans, total_key_val_compare⟩⟩
/- HOL4: ∀ls. SORTED R ls ∧ ALL_DISTINCT ls ∧ (∀x y. MEM x ls ∧ MEM y ls ∧ x ≠ y ∧ R x y ⇒ R' x y) ⇒ SORTED R' ls -/
theorem SORTED_weaken2 {α : Type} (R R' : α → α → Prop) (ls : List α) :
    HOL.SORTED R ls ∧ HOL.ALL_DISTINCT ls ∧
      (∀ x y, MEM x ls ∧ MEM y ls ∧ x ≠ y ∧ R x y → R' x y) → HOL.SORTED R' ls := by
  intro h
  induction ls with
  | nil => simp [HOL.SORTED]
  | cons x xs ih =>
      rcases h with ⟨hs, hd, hw⟩
      cases xs with
      | nil => simp [HOL.SORTED]
      | cons y ys =>
          simp only [HOL.SORTED] at hs ⊢
          refine ⟨?_, ?_⟩
          · apply hw x y
            exact ⟨by simp, by simp, by
              intro e; subst e; exact hd.1 (by simp), hs.1⟩
          · apply ih
            exact ⟨hs.2, hd.2, by
              intro a b hab
              exact hw a b ⟨by simp [hab.1], by simp [hab.2.1], hab.2.2.1, hab.2.2.2⟩⟩
/- HOL4: ∀a b. EVEN a ∧ EVEN b ∧ a > b ⇒ a DIV 2 > b DIV 2 -/
theorem EVEN_GT (a b : Nat) : HOL.EVEN a ∧ HOL.EVEN b ∧ a > b → a / 2 > b / 2 := by
  intro h
  rcases h with ⟨ha, hb, hab⟩
  rw [Aux.EVEN_iff] at ha hb
  simp at hab ⊢
  have ha' : a % 2 = 0 := ha
  have hb' : b % 2 = 0 := hb
  omega
/- HOL4: transitive ($> : (num->num->bool)) -/
theorem transitive_GT : HOL.transitive (fun x y : Nat => x > y) := by
  intro x y z hxy hyz
  omega
/- HOL4: !env l oracle. env_to_list env (K I) = (l,oracle) ==> SORTED (\x y. FST x > FST y) l /\ oracle = K I /\ PERM (toAList env) l -/
theorem env_to_list_K_I_IMP {α : Type} (env : HOL.num_map (wordSem.word_loc α))
    (l : List (Nat × wordSem.word_loc α)) (oracle : Nat → Nat → Nat) :
    wordSem.env_to_list env (fun _ n => n) = (l, oracle) →
      HOL.SORTED (fun x y : Nat × wordSem.word_loc α => x.1 > y.1) l ∧
      oracle = (fun _ n => n) ∧ HOL.PERM (sptree.toAList env) l := by
  intro h
  have hs := Aux.M13PartL.e2l_id_sorted env
  have hp := Aux.M12PartC.e2l_perm env (fun _ n => n)
  have ho := congrArg Prod.snd (Aux.M13PartL.e2l_id env)
  rw [h] at hs hp ho
  exact ⟨hs, ho, (Aux.PERM_iff _ _).2 hp.symm⟩
/- HOL4: ∀s t i. isPREFIX s t ⇒ isPREFIX (DROP i s) (DROP i t) -/
theorem isPREFIX_DROP {α : Type} (s t : List α) (i : Nat) :
    HOL.isPREFIX s t → HOL.isPREFIX (DROP i s) (DROP i t) := by
  intro h
  induction i generalizing s t with
  | zero => simpa
  | succ i ih =>
      cases s <;> cases t <;> simp_all [HOL.isPREFIX]
/- HOL4: xs ≼ DROP n ys ⇒ TAKE n ys ++ xs ≼ ys -/
theorem isPREFIX_TAKE_APPEND {α : Type} (xs ys : List α) (n : Nat) :
    HOL.isPREFIX xs (DROP n ys) → HOL.isPREFIX (TAKE n ys ++ xs) ys := by
  intro h
  rw [Aux.isPREFIX_iff] at h ⊢
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  calc
    TAKE n ys ++ xs ++ z = TAKE n ys ++ DROP n ys := by rw [List.append_assoc, hz]
    _ = ys := List.take_append_drop n ys
/- HOL4: m < n ⇒ LLOOKUP (h::xs) (n - m) = LLOOKUP xs (n - (m+1)) -/
theorem LLOOKUP_cons_SUC {α : Type} (h : α) (xs : List α) (m n : Nat) :
    m < n → misc.LLOOKUP (h :: xs) (n - m) = misc.LLOOKUP xs (n - (m + 1)) := by
  intro hm
  have hn : n - m ≠ 0 := by omega
  change HOL.oEL (n - m) (h :: xs) = HOL.oEL (n - (m + 1)) xs
  rw [show n - (m + 1) = (n - m) - 1 by omega]
  cases hq : n - m with
  | zero => contradiction
  | succ q => simp [HOL.oEL, hq]
/- HOL4: EVEN x ∧ EVEN y ∧ DIV2 x = DIV2 y ⇒ x = y -/
theorem EVEN_DIV2_INJ (x y : Nat) : HOL.EVEN x ∧ HOL.EVEN y ∧ x / 2 = y / 2 → x = y := by
  intro h
  rcases h with ⟨hx, hy, hxy⟩
  rw [Aux.EVEN_iff] at hx hy
  omega
/- HOL4: wLive (isa_bits ac) names (bs,n) (k,f,f') = (wlive_prog,(bs',n')) /\ (∀x. x ∈ domain (FST names) ⇒ EVEN x /\ k ≤ x DIV 2) /\ (∀x. x ∈ domain (SND names) ⇒ EVEN x /\ k ≤ x DIV 2) /\ state_rel ac k f f' (s:('a,num # 'c,'ffi) wordSem$state) t lens 0 /\ 1 <= f /\ (cut_envs names s.locals = SOME envs) /\ LENGTH (append bs) ≤ n ∧ n - LENGTH (append bs) ≤ LENGTH t.bitmaps ∧ isPREFIX (MAP n2w (append bs')) (DROP (n - LENGTH (append bs)) t.bitmaps) ==> ?t5:('a,'c,'ffi) stackSem$state bs5. (evaluate (wlive_prog,t) = (NONE,t5)) /\ state_rel ac k 0 0 (push_env envs ^nn s with <|locals := LN; locals_size := SOME 0|>) t5 (f'::lens) 0 /\ state_rel ac k f f' s t5 lens 0 /\ LENGTH t5.stack = LENGTH t.stack /\ t5.stack_space = t.stack_space /\ !i. i ≠ k ==> get_var i t5 = get_var i t -/
theorem evaluate_wLive {α C F : Type} (ac : asm.asm_config) (names : wordLang.cutsets)
    (bs bs' : misc.app_list Nat) (n n' k f f' : Nat) (wlive_prog : stackLang.prog)
    (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) (lens : List Nat)
    (envs : HOL.num_map (wordSem.word_loc α) × HOL.num_map (wordSem.word_loc α)) :
    word_to_stack.wLive (asm.isa_bits ac) names (bs,n) (k,f,f') = (wlive_prog,(bs',n')) ∧
    (∀ x, HOL.IN x (sptree.domain names.1) → HOL.EVEN x ∧ k ≤ x / 2) ∧
    (∀ x, HOL.IN x (sptree.domain names.2) → HOL.EVEN x ∧ k ≤ x / 2) ∧
    state_rel ac k f f' s t lens 0 ∧ 1 ≤ f ∧ wordSem.cut_envs names s.locals = some envs ∧
    (misc.append bs).length ≤ n ∧ n - (misc.append bs).length ≤ t.bitmaps.length ∧
    HOL.isPREFIX (MAP n2w (misc.append bs')) (DROP (n - (misc.append bs).length) t.bitmaps) →
    ∃ t5 : stackSem.state α C F, stackSem.evaluate (wlive_prog,t) = (none,t5) ∧
      state_rel ac k 0 0 {wordSem.push_env envs none s with locals := HOL.LN, locals_size := some 0} t5 (f' :: lens) 0 ∧
      state_rel ac k f f' s t5 lens 0 ∧ t5.stack.length = t.stack.length ∧ t5.stack_space = t.stack_space ∧
      ∀ i, i ≠ k → stackSem.get_var i t5 = stackSem.get_var i t := by
  have hvE : ∀ (l : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))),
      handler_val l = Aux.M13PartL.hval l := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih => obtain ⟨o, b, c⟩ := p; cases o <;> simp only [handler_val, Aux.M13PartL.hval, ih]
  have ixE : ∀ (l : List (wordSem.word_loc α)) (n : Nat), index_list l n = Aux.M13PartL.ixl l n := by
    intro l n
    induction l with
    | nil => rfl
    | cons p l ih => simp only [index_list, Aux.M13PartL.ixl, ih]
  have lenE : ∀ (st : Nat) (fs : List (wordSem.stack_frame α))
      (stack : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))),
      stack_rel_aux k st fs stack → fs.length = stack.length := by
    intro st fs
    induction fs with
    | nil =>
      intro stack hr
      cases stack with
      | nil => rfl
      | cons p q => simp only [stack_rel_aux] at hr
    | cons g fs ih =>
      intro stack hr
      obtain ⟨m, l0, l, o⟩ := g
      rcases stack with _ | ⟨⟨o', bits, frame⟩, ys⟩
      · rcases o with _ | ⟨a, b, c⟩ <;> simp only [stack_rel_aux] at hr
      · rcases o with _ | ⟨a, b, c⟩ <;> rcases o' with _ | ⟨d, e⟩ <;> simp only [stack_rel_aux] at hr
        · rw [List.length_cons, List.length_cons, ih _ hr.2.2.2]
        · rw [List.length_cons, List.length_cons, ih _ hr.2.2.2.2.2]
  rintro ⟨hw, hn1, hn2, h, hf1, hcut, hbl, hbt, hpre⟩
  have hsr := h
  unfold state_rel at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
    h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := h
  have hf : f = f' + 1 := by
    split at h36
    · omega
    · exact h36
  -- the program and the bitmap
  obtain ⟨bits, hbe, hbl', hbits⟩ := Aux.M13PartL.write_bitmap_bits (asm.isa_bits ac) names.2 k f'
  unfold word_to_stack.wLive at hw
  dsimp only at hw
  rw [if_neg (by omega), hbe, h29] at hw
  simp only [word_to_stack.insert_bitmap] at hw
  cases hw
  rw [Aux.isPREFIX_iff, Aux.M13PartL.app_append, Aux.M13PartL.app_list] at hpre
  obtain ⟨rest, hrest⟩ := hpre
  replace hrest : (misc.append bs ++ word_to_stack.word_list (bits ++ [true]) (dimindex α - 1)).map
      (HOL.n2w (α := α)) ++ rest = t.bitmaps.drop (n - (misc.append bs).length) := hrest
  rw [List.map_append] at hrest
  have hdrop : t.bitmaps.drop n =
      (word_to_stack.word_list (bits ++ [true]) (dimindex α - 1)).map (HOL.n2w (α := α)) ++ rest := by
    have := congrArg (List.drop (misc.append bs).length) hrest
    rw [List.append_assoc, List.drop_left' (by simp), List.drop_drop,
      show n - (misc.append bs).length + (misc.append bs).length = n by omega] at this
    exact this.symm
  have hread : stackSem.read_bitmap (t.bitmaps.drop n) = some bits := by
    rw [hdrop]
    exact Aux.M13PartL.read_word_list (by omega) rest bits
  have hnlt : n < t.bitmaps.length := by
    rcases Nat.lt_or_ge n t.bitmaps.length with hc | hc
    · exact hc
    · rw [List.drop_eq_nil_of_le hc] at hread; cases hread
  have hfull : stackSem.full_read_bitmap t.bitmaps
      (wordSem.Word (HOL.i2w (Int.ofNat (n + 1)) : HOL.word α)) = some bits :=
    Aux.M13PartL.full_read t.bitmaps n bits hread (by omega)
  generalize hWd : (wordSem.Word (HOL.i2w (Int.ofNat (n + 1)) : HOL.word α)) = W at hfull
  have hsl : (t.stack.set t.stack_space W).length = t.stack.length := List.length_set ..
  have hcons : (t.stack.set t.stack_space W).drop t.stack_space = W :: t.stack.drop (t.stack_space + 1) := by
    rw [List.drop_eq_getElem_cons (by omega), List.getElem_set_self, List.drop_set_of_lt (by omega)]
  -- the final state
  refine ⟨{stackSem.set_var k W t with stack := t.stack.set t.stack_space W}, ?_, ?_, ?_, hsl, rfl, ?_⟩
  · rw [Aux.M13PartL.eval_seq (Aux.M13PartL.eval_const t k _) (Nat.le_refl _), hWd]
    exact Aux.M13PartL.eval_store (s := stackSem.set_var k W t) (r := k) (n := 0) h5
      (by show t.stack_space + 0 < t.stack.length; omega)
      (by show HOL.FLOOKUP (HOL.FUPDATE t.regs _) _ = _
          rw [Aux.M13PartL.fl_upd, if_pos rfl])
  · obtain ⟨⟨hso, stack, hab, hha, hra⟩, hloc⟩ := h39
    have hcuts : wordSem.cut_names names.1 s.locals = some envs.1 ∧
        wordSem.cut_names names.2 s.locals = some envs.2 := by
      unfold wordSem.cut_envs at hcut
      cases c1 : wordSem.cut_names names.1 s.locals with
      | none => simp [c1] at hcut
      | some a =>
        cases c2 : wordSem.cut_names names.2 s.locals with
        | none => simp [c1, c2] at hcut
        | some b =>
          simp only [c1, c2, Option.some.injEq] at hcut
          subst hcut
          exact ⟨rfl, rfl⟩
    have hfl : ((t.stack.drop (t.stack_space + 1)).take f').length = f' := by
      rw [List.length_take, List.length_drop]; omega
    have hfok := Aux.M13PartL.live_frame k f' names s.locals envs hcuts.1 hcuts.2
      (fun x hx => (hn1 x hx).2) (fun x hx => (hn2 x hx).2)
      ((t.stack.drop (t.stack_space + 1)).take f') hfl (by
        intro x v hx
        have hx1 := hloc x v hx
        refine ⟨(Aux.EVEN_iff _).1 hx1.1, fun hk => ?_⟩
        have hx2 := hx1.2
        rw [if_neg (by omega)] at hx2
        obtain ⟨hx3, hx4⟩ := hx2
        refine ⟨hx4, ?_⟩
        simp only [misc.LLOOKUP, Aux.oEL_eq] at hx3
        rw [Aux.M13PartL.frame_get _ _ _ _ (by omega)] at hx3 ⊢
        rw [← hx3]
        congr 1
        omega)
      s.locals_size (by rw [← hf]; exact h38.1 (by omega)) bits hbl' hbits
    have hprm : wordSem.env_to_list envs.2 s.permute = wordSem.env_to_list envs.2 (fun _ n => n) := by rw [h3]
    have hlen := lenE _ _ _ hra
    unfold state_rel
    refine ⟨h1,h2,?_,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
      h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,?_,?_,?_,trivial,?_,⟨⟨?_,?_⟩,?_⟩,h40⟩
    · show (wordSem.env_to_list envs.2 s.permute).2 = _
      rw [hprm, Aux.M13PartL.e2l_id]
    · show t.stack_space + 0 ≤ (t.stack.set t.stack_space W).length
      omega
    · show (t.stack.set t.stack_space W).length < _
      omega
    · rw [if_pos rfl]
    · refine ⟨fun hc => absurd rfl hc, h38.2.1.trans hsl.symm, ?_⟩
      intro sm hsm
      have hsm' : HOL.OPTION_MAP2 max s.stack_max (wordSem.stack_size (wordSem.stack_frame.StackFrame
          s.locals_size (sptree.toAList envs.1) (wordSem.env_to_list envs.2 s.permute).1 none :: s.stack)) =
            some sm := hsm
      show (t.stack.set t.stack_space W).length - t.stack_space - 0 - 0 ≤ sm ∧ _ ∧
        ∃ ss, wordSem.stack_size (wordSem.stack_frame.StackFrame
          s.locals_size (sptree.toAList envs.1) (wordSem.env_to_list envs.2 s.permute).1 none :: s.stack) = some ss ∧
          ss = (t.stack.set t.stack_space W).length - t.stack_space - 0 - 0
      rw [Aux.M12PartC.ssize_cons] at hsm' ⊢
      cases hm : s.stack_max with
      | none => rw [hm] at hsm'; cases hsm'
      | some m0 =>
        obtain ⟨a1, a2, ss, a3, a4⟩ := h38.2.2 m0 hm
        cases hls : s.locals_size with
        | none => rw [hls] at a2; cases a2
        | some ls =>
          have hlf : ls = f := by
            have := h38.1 (by omega)
            rw [hls] at this
            exact this
          rw [hm, a3, hls] at hsm'
          rw [a3]
          have hsm2 : max m0 (ls + ss) = sm := Option.some.inj hsm'
          refine ⟨by omega, rfl, ls + ss, rfl, by omega⟩
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · show HOL.SORTED _ (wordSem.env_to_list envs.2 s.permute).1
        rw [hprm]
        exact Aux.M13PartL.e2l_id_sorted envs.2
      · exact hso g hg
    · refine ⟨(none, bits, (t.stack.drop (t.stack_space + 1)).take f') :: stack, ?_, ?_, ?_⟩
      · show abs_stack t.bitmaps (wordSem.stack_frame.StackFrame s.locals_size (sptree.toAList envs.1)
          (wordSem.env_to_list envs.2 s.permute).1 none :: s.stack)
          (((t.stack.set t.stack_space W).drop (t.stack_space + 0)).drop 0) (f' :: lens) = _
        rw [Nat.add_zero, List.drop_zero, hcons]
        simp only [abs_stack]
        rw [hfull]
        dsimp only
        rw [if_neg (by simp only [hbl', List.length_drop, bne_self_eq_false, Bool.false_or,
          decide_eq_true_eq, false_or, Bool.false_eq_true]; omega)]
        rw [List.drop_drop]
        have hd2 : (t.stack.drop (t.stack_space + 0)).drop f = t.stack.drop (t.stack_space + 1 + f') := by
          rw [List.drop_drop]; congr 1; omega
        rw [hd2] at hab
        rw [hab]
        rfl
      · rintro ⟨hh1, hh2⟩
        have hh1' : s.handler < s.stack.length + 1 := hh1
        have hh2' : is_handler_frame (HOL.EL (s.stack.length + 1 - (s.handler + 1))
          (wordSem.stack_frame.StackFrame s.locals_size (sptree.toAList envs.1)
            (wordSem.env_to_list envs.2 s.permute).1 none :: s.stack)) = true := hh2
        show HOL.FLOOKUP t.store _ = some (wordSem.Word (HOL.n2w ((t.stack.set t.stack_space W).length -
          handler_val (HOL.LASTN (s.handler + 1) _))))
        by_cases he : s.handler = s.stack.length
        · rw [show s.stack.length + 1 - (s.handler + 1) = 0 by omega] at hh2'
          cases hh2'
        · rw [hsl, Aux.M13PartL.lastn_cons_le _ _ _ (by omega)]
          apply hha
          refine ⟨by omega, ?_⟩
          rw [show s.stack.length + 1 - (s.handler + 1) = (s.stack.length - (s.handler + 1)) + 1 by omega] at hh2'
          exact hh2'
      · show stack_rel_aux k (t.stack.set t.stack_space W).length (wordSem.stack_frame.StackFrame s.locals_size
          (sptree.toAList envs.1) (wordSem.env_to_list envs.2 s.permute).1 none :: s.stack) _
        rw [hsl, hprm]
        simp only [stack_rel_aux]
        rw [ixE]
        exact ⟨hfok.1, hfok.2.1, hfok.2.2, hra⟩
    · intro m v hv
      have hv' : sptree.lookup m (HOL.LN : HOL.num_map (wordSem.word_loc α)) = some v := hv
      rw [Aux.lookup_LN] at hv'
      cases hv'
  · unfold state_rel
    refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
      h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,?_,?_,h36,h37,?_,⟨?_,?_⟩,h40⟩
    · show t.stack_space + f ≤ (t.stack.set t.stack_space W).length
      omega
    · show (t.stack.set t.stack_space W).length < _
      omega
    · unfold stack_size_rel at h38 ⊢
      dsimp only
      rw [hsl]
      exact h38
    · show stack_rel k s.handler s.stack (HOL.FLOOKUP t.store stackLang.Handler)
        (((t.stack.set t.stack_space W).drop (t.stack_space + 0)).drop f)
        (t.stack.set t.stack_space W).length t.bitmaps lens
      rw [hsl, List.drop_drop, List.drop_set_of_lt (by omega), ← List.drop_drop]
      exact h39.1
    · intro m v hv
      have hm := h39.2 m v hv
      refine ⟨hm.1, ?_⟩
      have hm2 := hm.2
      by_cases hc : m / 2 < k
      · rw [if_pos hc] at hm2 ⊢
        show HOL.FLOOKUP (HOL.FUPDATE t.regs _) _ = _
        rw [Aux.M13PartL.fl_upd, if_neg (by show ¬ m / 2 = k; omega)]
        exact hm2
      · rw [if_neg hc] at hm2 ⊢
        refine ⟨?_, hm2.2⟩
        have h' := hm2.1
        simp only [misc.LLOOKUP, Aux.oEL_eq] at h' ⊢
        rw [Aux.M13PartL.frame_get _ _ _ _ (by omega)] at h' ⊢
        show (t.stack.set t.stack_space W)[t.stack_space + 0 + (f - 1 - (m / 2 - k))]? = some v
        rw [List.getElem?_set_ne (by omega)]
        exact h'
  · intro i hi
    show HOL.FLOOKUP (HOL.FUPDATE t.regs _) _ = HOL.FLOOKUP t.regs _
    rw [Aux.M13PartL.fl_upd, if_neg hi]
/- HOL4: state_rel ac k 0 0 s5 t5 len extra ⇒ state_rel ac k 0 0 (set_store AllocSize w s5) (set_store AllocSize w t5) len extra -/
theorem state_rel_set_store_0 {α C F : Type} (ac : asm.asm_config) (k : Nat)
    (s5 : wordSem.state α (Nat × C) F) (t5 : stackSem.state α C F) (len : List Nat) (extra : Nat) (w : wordSem.word_loc α) :
    state_rel ac k 0 0 s5 t5 len extra →
      state_rel ac k 0 0 (wordSem.set_store stackLang.AllocSize w s5)
        (stackSem.set_store stackLang.AllocSize w t5) len extra := by
  intro h
  unfold state_rel at h ⊢
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
    h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := h
  have hne : stackLang.AllocSize ≠ stackLang.Handler := by intro h; cases h
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,?_,h13,h14,h15,h16,?_,h18,h19,h20,
    h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,⟨?_,h39.2⟩,h40⟩
  · show HOL.FUPDATE s5.store _ = HOL.fdomsub (HOL.FUPDATE t5.store _) _
    rw [h12]
    exact Aux.M13PartL.fupd_domsub _ _ _ _ hne
  · exact Aux.M13PartL.fdom_upd _ _ _ _ h17
  · have he : HOL.FLOOKUP (stackSem.set_store stackLang.AllocSize w t5).store stackLang.Handler =
        HOL.FLOOKUP t5.store stackLang.Handler := by
      show HOL.FLOOKUP (HOL.FUPDATE t5.store _) _ = _
      rw [Aux.M13PartL.fl_upd, if_neg (Ne.symm hne)]
    rw [he]
    exact h39.1
/- HOL4: read_bitmap stack = SOME a ⇒ stack ≠ [] -/
theorem read_bitmap_not_empty {α : Type} (stack : List (HOL.word α)) (a : List Bool) :
    stackSem.read_bitmap stack = some a → stack ≠ [] := by
  cases stack <;> simp [stackSem.read_bitmap]
/- HOL4: n < dimword (:'a) ==> n2w n >>> 1 = (n2w (n DIV 2)):'a word -/
theorem n2w_lsr_1 {α : Type} (n : Nat) :
    n < HOL.dimword α → (HOL.n2w n : HOL.word α) >>> 1 = (HOL.n2w (n / 2) : HOL.word α) :=
  Aux.M13PartL.n2w_lsr_1 n
/- HOL4: good_dimindex(:'a) ⇒ read_bitmap ((4w:'a word)::stack) = SOME [F;F] -/
theorem handler_bitmap_props {α : Type} (stack : List (HOL.word α)) :
    misc.good_dimindex α → stackSem.read_bitmap ((4 : HOL.word α) :: stack) = some [false, false] :=
  Aux.M13PartL.read_bitmap_4 stack
/- HOL4: ∀bs (wstack:'a stack_frame list) sstack lens astack bs'. good_dimindex(:'a) ∧ LENGTH bs + 1 < dimword (:'a) ∧ abs_stack bs wstack sstack lens = SOME astack ∧   1 ≤ LENGTH bs ∧ HD bs = 4w ∧ stack_rel_aux k len wstack astack ⇒ enc_stack bs sstack = SOME (enc_stack wstack) -/
theorem enc_stack_lemma {α : Type} (bs : List (HOL.word α)) (wstack : List (wordSem.stack_frame α))
    (sstack : List (wordSem.word_loc α)) (lens : List Nat) (astack : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))) :
    misc.good_dimindex α ∧ bs.length + 1 < HOL.dimword α ∧ abs_stack bs wstack sstack lens = some astack ∧
      1 ≤ bs.length ∧ HOL.HD bs = (4 : HOL.word α) ∧ stack_rel_aux k len wstack astack →
      stackSem.enc_stack bs sstack = some (wordSem.enc_stack wstack) := by
  have hvE : ∀ (l : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))),
      handler_val l = Aux.M13PartL.hval l := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih => obtain ⟨o, b, c⟩ := p; cases o <;> simp only [handler_val, Aux.M13PartL.hval, ih]
  have ixE : ∀ (l : List (wordSem.word_loc α)) (n : Nat), index_list l n = Aux.M13PartL.ixl l n := by
    intro l n
    induction l with
    | nil => rfl
    | cons p l ih => simp only [index_list, Aux.M13PartL.ixl, ih]
  have asE : ∀ (fs : List (wordSem.stack_frame α)) (st : List (wordSem.word_loc α)) (lens : List Nat),
      abs_stack bs fs st lens = Aux.M13PartL.absS bs fs st lens := by
    intro fs
    induction fs with
    | nil => intro st lens; cases lens <;> simp only [abs_stack, Aux.M13PartL.absS]
    | cons f fs ih =>
      intro st lens
      obtain ⟨n, l0, l, _ | o⟩ := f
      · rcases st with _ | ⟨w, st⟩ <;> rcases lens with _ | ⟨len, lens⟩ <;>
          simp only [abs_stack, Aux.M13PartL.absS, ih] <;> rfl
      · rcases st with _ | ⟨w, _ | ⟨a, _ | ⟨b, _ | ⟨c, st⟩⟩⟩⟩ <;> rcases lens with _ | ⟨len, lens⟩ <;>
          simp only [abs_stack, Aux.M13PartL.absS, ih] <;> rfl
  have srE : ∀ (fs : List (wordSem.stack_frame α))
      (ys : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))),
      stack_rel_aux k len fs ys ↔ Aux.M13PartL.sra k len fs ys := by
    intro fs
    induction fs with
    | nil => intro ys; cases ys <;> simp only [stack_rel_aux, Aux.M13PartL.sra]
    | cons f fs ih =>
      intro ys
      obtain ⟨n, l0, l, o⟩ := f
      rcases ys with _ | ⟨⟨o', bits, frame⟩, ys⟩
      · rcases o with _ | ⟨a, b, c⟩ <;> simp only [stack_rel_aux, Aux.M13PartL.sra]
      · rcases o with _ | ⟨a, b, c⟩ <;> rcases o' with _ | ⟨d, e⟩ <;>
          simp only [stack_rel_aux, Aux.M13PartL.sra, Aux.M13PartL.fOK, ih, and_assoc, ixE, hvE] <;> exact Iff.rfl
  rintro ⟨h1, _, h2, h3, h4, h5⟩
  rw [asE] at h2
  exact Aux.M13PartL.enc_lem bs k len h1 h3 h4 wstack sstack lens astack h2 ((srE _ _).1 h5)
/- HOL4: state_rel ac k 0 0 s1 t1 lens 0 ==> (enc_stack t1.bitmaps (DROP t1.stack_space t1.stack) = SOME (enc_stack s1.stack)) -/
theorem IMP_enc_stack {α C F : Type} (ac : asm.asm_config) (k : Nat)
    (s1 : wordSem.state α (Nat × C) F) (t1 : stackSem.state α C F) (lens : List Nat) :
    state_rel ac k 0 0 s1 t1 lens 0 →
      stackSem.enc_stack t1.bitmaps (DROP t1.stack_space t1.stack) =
        some (wordSem.enc_stack s1.stack) := by
  intro h
  unfold state_rel at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
    h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := h
  obtain ⟨⟨_, stack, ha, _, hr⟩, _⟩ := h39
  exact enc_stack_lemma (k := k) (len := t1.stack.length) t1.bitmaps s1.stack _ lens stack
    ⟨h28, by omega, ha, h32, h33, hr⟩
/- HOL4: ∀bs stack a b ls. filter_bitmap bs stack = SOME(a,b) ∧ LENGTH ls = LENGTH a ⇒ ∃x z. map_bitmap bs ls stack = SOME(x,[],DROP (LENGTH bs) stack) ∧ filter_bitmap bs x = SOME(ls,[]) -/
theorem map_bitmap_success {α : Type} (bs : List Bool) (stack a b ls : List α) :
    stackSem.filter_bitmap bs stack = some (a,b) ∧ ls.length = a.length →
      ∃ x, stackSem.map_bitmap bs ls stack = some (x,[],DROP bs.length stack) ∧ stackSem.filter_bitmap bs x = some (ls,[]) := by
  rintro ⟨h, hl⟩
  obtain ⟨x, h1, h2, _⟩ := Aux.M13PartL.map_bitmap_success bs stack a b ls h hl
  exact ⟨x, h1, h2⟩
/- HOL4: ∀bs ls stack n a c ls'. map_bitmap bs ls stack = SOME(a,[],c) ⇒ map_bitmap bs (ls++ls') stack = SOME(a,ls',c) -/
theorem map_bitmap_more {α : Type} (bs : List Bool) (ls stack a c ls' : List α) :
    stackSem.map_bitmap bs ls stack = some (a,[],c) →
      stackSem.map_bitmap bs (ls ++ ls') stack = some (a,ls',c) := by
  intro h
  induction bs generalizing ls stack a c with
  | nil => simp [stackSem.map_bitmap] at h ⊢; simpa [h]
  | cons b bs ih =>
      cases b with
      | false =>
          cases stack with
          | nil => simp [stackSem.map_bitmap] at h
          | cons r rs =>
              simp only [stackSem.map_bitmap] at h ⊢
              cases hh : stackSem.map_bitmap bs ls rs with
              | none => simp [hh] at h
              | some p =>
                  simp [hh] at h
                  rcases p with ⟨p1,p2,p3⟩
                  rcases h with ⟨ha,hb,hc⟩
                  have hb' : p2 = [] := by simpa using hb
                  subst p2
                  have hbase : stackSem.map_bitmap bs ls rs = some (p1,[],p3) := by simpa using hh
                  have hi := ih (ls := ls) (stack := rs) (a := p1) (c := p3) hbase
                  simpa [hh, hi, ha, hc]
      | true =>
          cases ls with
          | nil => simp [stackSem.map_bitmap] at h
          | cons t ts =>
              cases stack with
              | nil => simp [stackSem.map_bitmap] at h
              | cons r rs =>
                  simp only [stackSem.map_bitmap] at h ⊢
                  cases hh : stackSem.map_bitmap bs ts rs with
                  | none => simp [hh] at h
                  | some p =>
                      simp [hh] at h
                      rcases p with ⟨p1,p2,p3⟩
                      rcases h with ⟨ha,hb,hc⟩
                      have hb' : p2 = [] := by simpa using hb
                      subst p2
                      have hbase : stackSem.map_bitmap bs ts rs = some (p1,[],p3) := by simpa using hh
                      have hi := ih (ls := ts) (stack := rs) (a := p1) (c := p3) hbase
                      simpa [stackSem.map_bitmap, hh, hi, ha, hc]
/- HOL4: map_bitmap bs (TAKE (LENGTH l) ls) stack = SOME (a,[],c) ⇒ map_bitmap bs ls stack = SOME (a,DROP (LENGTH l) ls,c) -/
theorem map_bitmap_more_simp {α β : Type} (bs : List Bool) (l : List β) (ls stack a c : List α) :
    stackSem.map_bitmap bs (TAKE l.length ls) stack = some (a,[],c) →
      stackSem.map_bitmap bs ls stack = some (a,DROP l.length ls,c) := by
  intro h
  have hh := map_bitmap_more bs (TAKE l.length ls) stack a c (DROP l.length ls) h
  simpa [List.take_append_drop] using hh
/- HOL4: ∀bm ls stack n res ls1 stack1. LLOOKUP bm n = SOME F ∧ map_bitmap bm ls stack = SOME (res,ls1,stack1) ⇒ ∃v. LLOOKUP res n = SOME v ∧ LLOOKUP stack n = SOME v -/
theorem map_bitmap_LLOOKUP_F {α : Type} (bm : List Bool) (ls stack res ls1 stack1 : List α) (n : Nat) :
    misc.LLOOKUP bm n = some false ∧ stackSem.map_bitmap bm ls stack = some (res,ls1,stack1) →
      ∃ v, misc.LLOOKUP res n = some v ∧ misc.LLOOKUP stack n = some v := by
  rintro ⟨h, h'⟩
  simp only [misc.LLOOKUP, Aux.oEL_eq] at h ⊢
  exact Aux.M13PartL.map_bitmap_F bm ls stack res ls1 stack1 n h h'
/- HOL4: ∀ls wstack res n. dec_stack ls wstack = SOME res ∧ n < LENGTH wstack ⇒ (is_handler_frame (EL n wstack) ⇔ is_handler_frame (EL n res)) -/
theorem word_stack_dec_stack_shape {α : Type} (ls : List (wordSem.word_loc α))
    (wstack res : List (wordSem.stack_frame α)) (n : Nat) :
    wordSem.dec_stack ls wstack = some res ∧ n < wstack.length →
      (is_handler_frame (HOL.EL n wstack) = is_handler_frame (HOL.EL n res)) := by
  rintro ⟨h, hn⟩
  have hk := Aux.M12PartC.dec_kS _ _ _ h
  clear h
  induction wstack generalizing res n with
  | nil => simp at hn
  | cons f st ih =>
    cases res with
    | nil => exact hk.elim
    | cons f' st' =>
      obtain ⟨h1, h2⟩ := hk
      cases n with
      | zero =>
        obtain ⟨n, l0, l, o⟩ := f
        obtain ⟨n', l0', l', o'⟩ := f'
        obtain ⟨_, _, _, rfl⟩ := h1
        show is_handler_frame (.StackFrame n l0 l o) = is_handler_frame (.StackFrame n' l0' l' o)
        cases o <;> rfl
      | succ n => exact ih st' n (by simpa using hn) h2
/- HOL4: ∀l:(num,'a word_loc) alist ls:'a word_loc list x n. sorted_env (StackFrame n l0 l x) ∧ LENGTH ls = LENGTH l ⇒ sorted_env (StackFrame n l0 (ZIP (MAP FST l, ls)) x) -/
theorem sorted_env_zip {α : Type}
    (l0 l : List (Nat × wordSem.word_loc α)) (ls : List (wordSem.word_loc α))
    (x : Option (Nat × Nat × Nat)) (n : Option Nat) :
    sorted_env (.StackFrame n l0 l x) ∧ ls.length = l.length →
      sorted_env (.StackFrame n l0 (HOL.ZIP ((MAP Prod.fst l),ls)) x) := by
  rintro ⟨h, hl⟩
  unfold sorted_env at h ⊢
  rw [Aux.ZIP_eq]
  exact Aux.M13PartL.sorted_zip l ls hl h
/- HOL4: ∀(ls:'a word_loc list) (wstack:'a stack_frame list) res. dec_stack ls wstack = SOME res ∧ EVERY sorted_env wstack ⇒ EVERY sorted_env res -/
theorem word_stack_dec_stack_sorted {α : Type} (ls : List (wordSem.word_loc α))
    (wstack res : List (wordSem.stack_frame α)) :
    wordSem.dec_stack ls wstack = some res ∧ EVERY sorted_env wstack → EVERY sorted_env res := by
  rintro ⟨h, hs⟩
  induction wstack generalizing ls res with
  | nil =>
    rw [Aux.M12PartC.dec_nil] at h
    split at h
    · cases h; trivial
    · cases h
  | cons f st ih =>
    obtain ⟨n, l0, l, o⟩ := f
    rw [Aux.M12PartC.dec_cons] at h
    split at h
    · cases h
    · rename_i hl
      rw [Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      refine ⟨?_, ih _ _ hr hs.2⟩
      have := sorted_env_zip l0 l (ls.take l.length) o n ⟨hs.1, by simp; omega⟩
      rwa [Aux.ZIP_eq] at this
/- HOL4: ∀bs ls stack lens. abs_stack bs [] ls lens = SOME stack ⇒ ls = [Word 0w] ∧ lens = [] -/
theorem abs_stack_empty {α β : Type} (bs : List (HOL.word α)) (ls : List (wordSem.word_loc α)) (lens : List Nat) (stack : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))) :
    abs_stack bs ([] : List (wordSem.stack_frame β)) ls lens = some stack → ls = [wordSem.Word 0] ∧ lens = [] := by
  cases ls <;> cases lens <;> simp [abs_stack]
  all_goals intro h1 h2 h3; exact ⟨h1, h2⟩
/- HOL4: ∀xs ys. LIST_REL abs_frame_eq xs ys ⇒ handler_val xs = handler_val ys -/
theorem LIST_REL_abs_frame_eq_handler_val {α β γ δ : Type} :
    ∀ (xs : List (Option α × β × List γ)) (ys : List (Option α × β × List δ)),
      HOL.LIST_REL abs_frame_eq xs ys → handler_val xs = handler_val ys := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys with
      | nil => simp [handler_val]
      | cons y ys => exact False.elim (by simpa [HOL.LIST_REL] using h)
  | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => simp [HOL.LIST_REL] at h
      | cons y ys =>
          simp only [HOL.LIST_REL] at h
          rcases h with ⟨hxy, hrest⟩
          simp [handler_val, abs_frame_eq] at hxy
          rcases x with ⟨xo, xb, xf⟩
          rcases y with ⟨yo, yb, yf⟩
          have hi := ih ys hrest
          cases xo <;> cases yo <;> simp_all [handler_val, abs_frame_eq]
/- HOL4: ∀bs (wstack:'a stack_frame list) sstack lens astack wdec ls. good_dimindex(:'a) ∧ 1 ≤ LENGTH bs ∧ HD bs = 4w ∧   abs_stack bs wstack sstack lens = SOME astack ∧ stack_rel_aux k len wstack astack ∧   dec_stack ls wstack = SOME wdec ⇒ ∃sdec bstack.   dec_stack bs ls sstack = SOME sdec ∧ abs_stack bs wdec sdec lens = SOME bstack ∧ stack_rel_aux k len wdec bstack ∧   LIST_REL abs_frame_eq astack bstack -/
theorem dec_stack_lemma1 {α : Type} (bs : List (HOL.word α)) (wstack : List (wordSem.stack_frame α))
    (sstack : List (wordSem.word_loc α)) (lens : List Nat) (astack : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α)))
    (wdec : List (wordSem.stack_frame α)) (ls : List (wordSem.word_loc α)) (k len : Nat) :
    misc.good_dimindex α ∧ 1 ≤ bs.length ∧ HOL.HD bs = (4 : HOL.word α) ∧
    abs_stack bs wstack sstack lens = some astack ∧ stack_rel_aux k len wstack astack ∧
    wordSem.dec_stack ls wstack = some wdec →
      ∃ sdec bstack,
        stackSem.dec_stack bs ls sstack = some sdec ∧
        abs_stack bs wdec sdec lens = some bstack ∧
        stack_rel_aux k len wdec bstack ∧ HOL.LIST_REL abs_frame_eq astack bstack := by
  have hvE : ∀ (l : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))),
      handler_val l = Aux.M13PartL.hval l := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih => obtain ⟨o, b, c⟩ := p; cases o <;> simp only [handler_val, Aux.M13PartL.hval, ih]
  have ixE : ∀ (l : List (wordSem.word_loc α)) (n : Nat), index_list l n = Aux.M13PartL.ixl l n := by
    intro l n
    induction l with
    | nil => rfl
    | cons p l ih => simp only [index_list, Aux.M13PartL.ixl, ih]
  have asE : ∀ (fs : List (wordSem.stack_frame α)) (st : List (wordSem.word_loc α)) (lens : List Nat),
      abs_stack bs fs st lens = Aux.M13PartL.absS bs fs st lens := by
    intro fs
    induction fs with
    | nil => intro st lens; cases lens <;> simp only [abs_stack, Aux.M13PartL.absS]
    | cons f fs ih =>
      intro st lens
      obtain ⟨n, l0, l, _ | o⟩ := f
      · rcases st with _ | ⟨w, st⟩ <;> rcases lens with _ | ⟨len, lens⟩ <;>
          simp only [abs_stack, Aux.M13PartL.absS, ih] <;> rfl
      · rcases st with _ | ⟨w, _ | ⟨a, _ | ⟨b, _ | ⟨c, st⟩⟩⟩⟩ <;> rcases lens with _ | ⟨len, lens⟩ <;>
          simp only [abs_stack, Aux.M13PartL.absS, ih] <;> rfl
  have srE : ∀ (fs : List (wordSem.stack_frame α))
      (ys : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))),
      stack_rel_aux k len fs ys ↔ Aux.M13PartL.sra k len fs ys := by
    intro fs
    induction fs with
    | nil => intro ys; cases ys <;> simp only [stack_rel_aux, Aux.M13PartL.sra]
    | cons f fs ih =>
      intro ys
      obtain ⟨n, l0, l, o⟩ := f
      rcases ys with _ | ⟨⟨o', bits, frame⟩, ys⟩
      · rcases o with _ | ⟨a, b, c⟩ <;> simp only [stack_rel_aux, Aux.M13PartL.sra]
      · rcases o with _ | ⟨a, b, c⟩ <;> rcases o' with _ | ⟨d, e⟩ <;>
          simp only [stack_rel_aux, Aux.M13PartL.sra, Aux.M13PartL.fOK, ih, and_assoc, ixE, hvE] <;> exact Iff.rfl
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  rw [asE] at h4
  obtain ⟨sd, rd, d1, d2, d3, d4⟩ :=
    Aux.M13PartL.dec_lem bs k len h1 h2 h3 wstack sstack lens astack ls wdec h4 ((srE _ _).1 h5) h6
  refine ⟨sd, rd, d1, by rw [asE]; exact d2, (srE _ _).2 d3, ?_⟩
  have he : (abs_frame_eq : Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α) →
      Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α) → Prop) =
      Aux.M13PartL.afe := by
    funext p q; rfl
  rw [he]
  exact d4
/- HOL4: good_dimindex(:'a) ∧ 1 ≤ LENGTH t1.bitmaps ∧ HD t1.bitmaps = 4w ∧ (t1:('a,'c,'ffi) stackSem$state).stack_space ≤ LENGTH t1.stack ∧ enc_stack t1.bitmaps (DROP t1.stack_space t1.stack) = SOME (enc_stack s1.stack) /\ (dec_stack x0 (s1:('a,num # 'c,'ffi) wordSem$state).stack = SOME x) /\ stack_rel k s1.handler s1.stack (SOME (t1.store ' Handler)) (DROP t1.stack_space t1.stack) (LENGTH t1.stack) t1.bitmaps lens /\ (LENGTH (enc_stack s1.stack) = LENGTH x0) ==> ?yy:'a word_loc list. dec_stack t1.bitmaps x0 (DROP t1.stack_space t1.stack) = SOME yy /\ (t1.stack_space + LENGTH yy = LENGTH t1.stack) /\ stack_rel k s1.handler x (SOME (t1.store ' Handler)) yy (LENGTH t1.stack) t1.bitmaps lens -/
theorem dec_stack_lemma {α C F : Type}
    (t1 : stackSem.state α C F) (s1 : wordSem.state α (Nat × C) F)
    (x0 : List (wordSem.word_loc α)) (x : List (wordSem.stack_frame α)) (lens : List Nat) (k : Nat) :
    misc.good_dimindex α ∧ 1 ≤ t1.bitmaps.length ∧ HOL.HD t1.bitmaps = (4 : HOL.word α) ∧
    t1.stack_space ≤ t1.stack.length ∧
    stackSem.enc_stack t1.bitmaps (DROP t1.stack_space t1.stack) = some (wordSem.enc_stack s1.stack) ∧
    wordSem.dec_stack x0 s1.stack = some x ∧
    stack_rel k s1.handler s1.stack (some (HOL.FAPPLY t1.store stackLang.Handler))
      (DROP t1.stack_space t1.stack) t1.stack.length t1.bitmaps lens ∧
    (wordSem.enc_stack s1.stack).length = x0.length →
      ∃ yy : List (wordSem.word_loc α),
        stackSem.dec_stack t1.bitmaps x0 (DROP t1.stack_space t1.stack) = some yy ∧
        t1.stack_space + yy.length = t1.stack.length ∧
        stack_rel k s1.handler x (some (HOL.FAPPLY t1.store stackLang.Handler)) yy
          t1.stack.length t1.bitmaps lens := by
  rintro ⟨h1, h2, h3, h4, _, h6, ⟨hs, stack, ha, hh, hr⟩, _⟩
  obtain ⟨sd, bstack, d1, d2, d3, d4⟩ := dec_stack_lemma1 t1.bitmaps s1.stack _ lens stack x x0 k
    t1.stack.length ⟨h1, h2, h3, ha, hr, h6⟩
  have hlen := Aux.M13PartL.dec_len _ _ _ _ d1
  have hl : s1.stack.length = x.length := Aux.M12PartC.lr_length (Aux.M12PartC.dec_kS _ _ _ h6)
  refine ⟨sd, d1, ?_, ?_, bstack, d2, ?_, d3⟩
  · rw [hlen]; simp only [DROP, List.length_drop]; omega
  · have := word_stack_dec_stack_sorted x0 s1.stack x ⟨h6, (Aux.EVERY_iff _ _).2 hs⟩
    exact (Aux.EVERY_iff _ _).1 this
  · rintro ⟨i1, i2⟩
    rw [← LIST_REL_abs_frame_eq_handler_val _ _ (Aux.M12PartC.lr_lastn (s1.handler + 1) d4)]
    apply hh
    refine ⟨by omega, ?_⟩
    rw [word_stack_dec_stack_shape x0 s1.stack x _ ⟨h6, by omega⟩, hl]
    exact i2
/- HOL4: !xs st st'. dec_stack xs st = SOME st' ==> stack_size st = stack_size st' -/
theorem dec_stack_stack_size {α : Type} (xs : List (wordSem.word_loc α))
    (st st' : List (wordSem.stack_frame α)) :
    wordSem.dec_stack xs st = some st' → wordSem.stack_size st = wordSem.stack_size st' := by
  intro h
  exact wordProps.s_key_eq_stack_size st st' (wordProps.dec_stack_stack_key_eq xs st st' h)
/- HOL4: gc (s1:('a,num # 'c,'ffi) wordSem$state) = SOME s2 /\ state_rel ac k 0 0 s1 (t1:('a,'c,'ffi) stackSem$state) lens 0 ⇒ ?(t2:('a,'c,'ffi) stackSem$state). gc t1 = SOME t2 /\ state_rel ac k 0 0 (s2 with locals:= LN) t2 lens 0 /\ LENGTH t2.stack = LENGTH t1.stack /\ t2.stack_space = t1.stack_space -/
theorem gc_state_rel {α C F : Type}
    (s1 s2 : wordSem.state α (Nat × C) F) (t1 : stackSem.state α C F)
    (ac : asm.asm_config) (k : Nat) (lens : List Nat) :
    wordSem.gc s1 = some s2 ∧ state_rel ac k 0 0 s1 t1 lens 0 →
      ∃ t2,
        stackSem.gc t1 = some t2 ∧
        state_rel ac k 0 0 {s2 with locals := HOL.LN} t2 lens 0 ∧
        t2.stack.length = t1.stack.length ∧ t2.stack_space = t1.stack_space := by
  rintro ⟨hg, h⟩
  have henc := IMP_enc_stack ac k s1 t1 lens h
  unfold state_rel at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
    h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := h
  rw [Aux.M12PartC.gc_eq] at hg
  cases hf : s1.gc_fun (wordSem.enc_stack s1.stack, s1.memory, s1.mdomain, s1.store) with
  | none => rw [hf] at hg; cases hg
  | some p =>
    obtain ⟨wl, m, st⟩ := p
    rw [hf] at hg
    dsimp only at hg
    rw [Option.map_eq_some_iff] at hg
    obtain ⟨stk, hd, rfl⟩ := hg
    rw [h2, h12] at hf
    obtain ⟨g1, g2, g3⟩ := h13 _ _ _ _ _ _ _ h17 hf
    have hH : HOL.FLOOKUP t1.store stackLang.Handler = some (HOL.FAPPLY t1.store stackLang.Handler) := by
      cases hx : HOL.FLOOKUP t1.store stackLang.Handler with
      | none =>
        exfalso
        have h17' := (Aux.FDOM_iff _ _).1 h17
        obtain ⟨v, hv⟩ := h17'
        have hx' : t1.store.look stackLang.Handler = none := hx
        rw [hx'] at hv
        cases hv
      | some v =>
        have hx' : t1.store.look stackLang.Handler = some v := hx
        unfold HOL.FAPPLY
        simp [hx']
    have hsr := h39.1
    rw [hH] at hsr
    obtain ⟨yy, y1, y2, y3⟩ := dec_stack_lemma t1 s1 wl stk lens k
      ⟨h28, h32, h33, h34, henc, hd, hsr, g1⟩
    have hle : t1.stack_space ≤ t1.stack.length := h34
    have hlen : (List.take t1.stack_space t1.stack ++ yy).length = t1.stack.length := by
      simp; omega
    refine ⟨{t1 with
        stack := t1.stack.take t1.stack_space ++ yy
        store := HOL.FUPDATE st (stackLang.Handler, HOL.FAPPLY t1.store stackLang.Handler)
        regs := HOL.FEMPTY
        memory := m}, ?_, ?_, hlen, rfl⟩
    · unfold stackSem.gc
      rw [if_neg (by omega)]
      have henc' : stackSem.enc_stack t1.bitmaps (List.drop t1.stack_space t1.stack) =
        some (wordSem.enc_stack s1.stack) := henc
      have y1' : stackSem.dec_stack t1.bitmaps wl (List.drop t1.stack_space t1.stack) = some yy := y1
      rw [henc']
      dsimp only
      rw [← h8, ← h9] at g3
      rw [g3]
      dsimp only
      rw [y1']
      rfl
    · unfold state_rel
      refine ⟨h1,h2,h3,h4,h5,h6,h7,rfl,h9,h10,h11,?_,h13,h14,h15,h16,?_,h18,h19,h20,
        h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,?_,?_,h36,trivial,?_,⟨?_,?_⟩,h40⟩
      · show st = HOL.fdomsub (HOL.FUPDATE st _) stackLang.Handler
        apply Aux.M13PartL.fmap_eq
        intro x
        rw [Aux.M13PartL.fl_domsub, Aux.M13PartL.fl_upd]
        by_cases hx : x = stackLang.Handler
        · rw [if_pos hx, hx]
          cases hy : HOL.FLOOKUP st stackLang.Handler with
          | none => rfl
          | some v => exact absurd ((Aux.FDOM_iff _ _).2 ⟨v, hy⟩) g2
        · rw [if_neg hx, if_neg hx]
      · exact (Aux.FDOM_iff _ _).2 ⟨_, by rw [Aux.look_FUPDATE]; exact if_pos rfl⟩
      · show t1.stack_space + 0 ≤ (List.take t1.stack_space t1.stack ++ yy).length
        rw [hlen]; exact h34
      · show (List.take t1.stack_space t1.stack ++ yy).length < _
        rw [hlen]; exact h35
      · show stack_size_rel 0 s1.locals_size s1.stack_limit s1.stack_max stk
          (List.take t1.stack_space t1.stack ++ yy) t1.stack_space 0
        unfold stack_size_rel at h38 ⊢
        rw [hlen, ← dec_stack_stack_size _ _ _ hd]
        exact h38
      · show stack_rel k s1.handler stk (HOL.FLOOKUP (HOL.FUPDATE st _) _)
          (List.drop (t1.stack_space + 0) (List.take t1.stack_space t1.stack ++ yy))
          (List.take t1.stack_space t1.stack ++ yy).length t1.bitmaps lens
        rw [hlen, Aux.M13PartL.fl_upd, if_pos rfl]
        have he : List.drop (t1.stack_space + 0) (List.take t1.stack_space t1.stack ++ yy) = yy := by
          apply List.drop_left'
          simp; omega
        rw [he]
        exact y3
      · intro n v hv
        exact absurd (Eq.trans (Aux.lookup_LN n).symm hv) (by simp)
/- HOL4: FST (alloc c names (s:('a,num # 'c,'ffi) wordSem$state)) <> SOME (Error:'a wordSem$result) ==> (alloc c names (s:('a,num # 'c,'ffi) wordSem$state) = case cut_envs names s.locals of NONE => (SOME Error,s) | SOME env => case gc (set_store AllocSize (Word c) (push_env env ^nn s with <|locals := LN; locals_size := SOME 0|>)) of NONE => (SOME Error,s) | SOME s' => case pop_env s' of NONE => (SOME Error,s') | SOME s' => case get_store AllocSize s' of NONE => (SOME Error,s') | SOME w => case has_space w s' of NONE => (SOME Error,s') | SOME T => (NONE,s') | SOME F => (SOME NotEnoughSpace, flush_state T s')) -/
theorem alloc_alt {α C F : Type}
    (c : HOL.word α) (names : wordLang.cutsets) (s : wordSem.state α (Nat × C) F) :
    (wordSem.alloc c names s).1 ≠ some .Error →
      wordSem.alloc c names s =
        match wordSem.cut_envs names s.locals with
        | none => (some .Error,s)
        | some env =>
          match wordSem.gc (wordSem.set_store stackLang.AllocSize (wordSem.Word c)
              {wordSem.push_env env none s with locals := HOL.LN, locals_size := some 0}) with
          | none => (some .Error,s)
          | some s' =>
            match wordSem.pop_env s' with
            | none => (some .Error,s')
            | some s' =>
              match wordSem.get_store stackLang.AllocSize s' with
              | none => (some .Error,s')
              | some w =>
                match wordSem.has_space w s' with
                | none => (some .Error,s')
                | some h => if h then (none,s')
                            else (some .NotEnoughSpace, wordSem.flush_state true s') := by
  intro hne
  unfold wordSem.alloc at hne ⊢
  cases hc : wordSem.cut_envs names s.locals with
  | none => rw [hc] at hne; exact absurd rfl hne
  | some env =>
    rw [hc] at hne
    dsimp only at hne ⊢
    have hg : wordSem.gc (wordSem.set_store stackLang.AllocSize (wordSem.Word c)
              {wordSem.push_env env none s with locals := HOL.LN, locals_size := some 0}) =
        (wordSem.gc (wordSem.push_env env none (wordSem.set_store stackLang.AllocSize (wordSem.Word c) s))).map
          (fun x => {x with locals := HOL.LN, locals_size := some 0}) :=
      Aux.M13PartL.gc_locals
        (wordSem.push_env env none (wordSem.set_store stackLang.AllocSize (wordSem.Word c) s)) HOL.LN (some 0)
    rw [hg]
    cases hx : wordSem.gc (wordSem.push_env env none (wordSem.set_store stackLang.AllocSize (wordSem.Word c) s)) with
    | none => rw [hx] at hne; exact absurd rfl hne
    | some x =>
      rw [hx] at hne
      dsimp only [Option.map] at hne ⊢
      rw [Aux.M13PartL.pop_locals x HOL.LN (some 0)]
      cases hp : wordSem.pop_env x with
      | none => rw [hp] at hne; exact absurd rfl hne
      | some y =>
        rw [hp] at hne
        dsimp only at hne ⊢
        cases hw : wordSem.get_store stackLang.AllocSize y with
        | none => rfl
        | some w =>
          dsimp only
          cases hh : wordSem.has_space w y with
          | none => rfl
          | some h => simp
/- HOL4: !stack stack'. s_key_eq stack stack' ==> stack_size stack = stack_size stack' -/
theorem s_key_eq_stack_size {α : Type} (stack stack' : List (wordSem.stack_frame α)) :
    wordProps.s_key_eq stack stack' → wordSem.stack_size stack = wordSem.stack_size stack' := by
  exact wordProps.s_key_eq_stack_size stack stack'
/- HOL4: s_key_eq (push_env env opt1 s).stack (StackFrame n l0 l opt2::stack') ==> n = s.locals_size /\ stack_size s.stack = stack_size stack' -/
theorem s_key_eq_push_env_locals_size {α C F : Type} (env : HOL.num_map (wordSem.word_loc α) × HOL.num_map (wordSem.word_loc α))
    (opt1 : Option (Nat × wordLang.prog × Nat × Nat)) (s : wordSem.state α C F)
    (n : Option Nat) (l0 : List (Nat × wordSem.word_loc α)) (l : List (Nat × wordSem.word_loc α))
    (opt2 : Option (Nat × Nat × Nat)) (stack' : List (wordSem.stack_frame α)) :
    wordProps.s_key_eq (wordSem.push_env env opt1 s).stack (.StackFrame n l0 l opt2 :: stack') →
      n = s.locals_size ∧ wordSem.stack_size s.stack = wordSem.stack_size stack' := by
  intro h
  rw [Aux.M12PartC.push_stack] at h
  exact ⟨h.1.2.2.1.symm, s_key_eq_stack_size _ _ h.2⟩
/- HOL4: (wordSem$alloc c names (s:('a,num # 'c,'ffi) wordSem$state) = (res:'a result option,s1)) /\ (∀x. x ∈ domain (FST names) ⇒ EVEN x /\ k ≤ x DIV 2) /\ (∀x. x ∈ domain (SND names) ⇒ EVEN x /\ k ≤ x DIV 2) /\ 1 ≤ f /\ state_rel ac k f f' s t5 lens 0 /\ state_rel ac k 0 0 (push_env envs ^nn s with <|locals := LN; locals_size := SOME 0|>) t5 (f'::lens) 0 /\ (cut_envs names s.locals = SOME envs) /\ res <> SOME Error ==> ?t1:('a,'c,'ffi) stackSem$state res1. (stackSem$alloc c t5 = (res1:'a stackSem$result option,t1)) /\ if res = NONE then res1 = NONE /\ state_rel ac k f f' s1 t1 lens 0 /\ LENGTH t1.stack = LENGTH t5.stack /\ t1.stack_space = t5.stack_space else res = SOME NotEnoughSpace /\ res1 = SOME (Halt (Word 1w)) /\ s1.clock = t1.clock /\ s1.ffi = t1.ffi -/
theorem alloc_IMP_alloc {α C F : Type} (ac : asm.asm_config) (k f f' : Nat) (c : HOL.word α)
    (names : wordLang.cutsets) (s s1 : wordSem.state α (Nat × C) F) (t5 : stackSem.state α C F)
    (res : Option (wordSem.result α))
    (envs : HOL.num_map (wordSem.word_loc α) × HOL.num_map (wordSem.word_loc α)) (lens : List Nat) :
    wordSem.alloc c names s = (res,s1) ∧
    (∀ x, HOL.IN x (sptree.domain names.1) → HOL.EVEN x ∧ k ≤ x / 2) ∧
    (∀ x, HOL.IN x (sptree.domain names.2) → HOL.EVEN x ∧ k ≤ x / 2) ∧ 1 ≤ f ∧
    state_rel ac k f f' s t5 lens 0 ∧ state_rel ac k 0 0
      {wordSem.push_env envs none s with locals := HOL.LN, locals_size := some 0} t5 (f' :: lens) 0 ∧
    wordSem.cut_envs names s.locals = some envs ∧ res ≠ some .Error →
      ∃ t1 res1,
        stackSem.alloc c t5 = (res1,t1) ∧
        (res = none → res1 = none ∧ state_rel ac k f f' s1 t1 lens 0 ∧ t1.stack.length = t5.stack.length ∧ t1.stack_space = t5.stack_space) ∧
        (res ≠ none → res = some .NotEnoughSpace ∧ res1 = some (.Halt (wordSem.Word 1)) ∧ s1.clock = t1.clock ∧ s1.ffi = t1.ffi) := by
  rintro ⟨hal, hn1, hn2, hf, hr, hr0, hcut, hne⟩
  have halt := alloc_alt c names s (by rw [hal]; exact hne)
  rw [hal, hcut] at halt
  dsimp only at halt
  have hr1 := state_rel_set_store_0 ac k _ t5 (f'::lens) 0 (wordSem.Word c) hr0
  cases hg : wordSem.gc (wordSem.set_store stackLang.AllocSize (wordSem.Word c)
      {wordSem.push_env envs none s with locals := HOL.LN, locals_size := some 0}) with
  | none => rw [hg] at halt; exact absurd (congrArg Prod.fst halt) hne
  | some x =>
    rw [hg] at halt
    dsimp only at halt
    obtain ⟨t2, g1, g2, g3, g4⟩ := gc_state_rel _ x _ ac k _ ⟨hg, hr1⟩
    obtain ⟨stk, st, m, rfl, hk⟩ := Aux.M12PartC.gc_inv hg
    obtain ⟨l, ls, p1, p2, p3, p4⟩ := Aux.M12PartC.push_pop envs none s
      {wordSem.set_store stackLang.AllocSize (wordSem.Word c)
        {wordSem.push_env envs none s with locals := HOL.LN, locals_size := some 0} with
        stack := stk, store := st, memory := m} hk
    have p1 : stk = .StackFrame s.locals_size (sptree.toAList envs.1) l none :: ls := p1
    subst p1
    obtain ⟨y, hyd⟩ : ∃ y, y = Aux.M12PartC.popF
        (.StackFrame s.locals_size (sptree.toAList envs.1) l none) ls
        {wordSem.set_store stackLang.AllocSize (wordSem.Word c)
          {wordSem.push_env envs none s with locals := HOL.LN, locals_size := some 0} with
          stack := .StackFrame s.locals_size (sptree.toAList envs.1) l none :: ls, store := st, memory := m} :=
      ⟨_, rfl⟩
    have p4 := p4.trans (congrArg some hyd.symm)
    rw [p4] at halt
    dsimp only at halt
    have hkeys : (∀ x ∈ l.map Prod.fst, HOL.EVEN x ∧ k ≤ x / 2) ∧
        (∀ x ∈ (sptree.toAList envs.1).map Prod.fst, HOL.EVEN x ∧ k ≤ x / 2) := by
      unfold wordSem.cut_envs wordSem.cut_names at hcut
      have hin : ∀ (e : HOL.num_map (wordSem.word_loc α)) (n : HOL.num_map Unit) (x : Nat),
          sptree.domain (sptree.inter e n) x → sptree.domain n x := by
        intro e n x hx
        rw [Aux.domain_iff] at hx ⊢
        obtain ⟨v, hv⟩ := hx
        rw [Aux.lookup_inter] at hv
        cases h2 : sptree.lookup x n with
        | none => rw [h2] at hv; cases h1 : sptree.lookup x e <;> rw [h1] at hv <;> cases hv
        | some u => exact ⟨u, rfl⟩
      split at hcut
      · rename_i a b ha hb
        cases hcut
        split at ha
        · cases ha
          split at hb
          · cases hb
            constructor
            · intro x hx
              rw [← p2] at hx
              exact hn2 x (hin _ _ _ ((Aux.M12PartC.mem_keys_e2l _ _ _).1 hx))
            · intro x hx
              exact hn1 x (hin _ _ _ ((Aux.M12PartC.mem_keys _ _).1 hx))
          · cases hb
        · cases ha
      · cases hcut
    have hvE : ∀ (l : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))),
        handler_val l = Aux.M13PartL.hval l := by
      intro l
      induction l with
      | nil => rfl
      | cons p l ih => obtain ⟨o, b, c⟩ := p; cases o <;> simp only [handler_val, Aux.M13PartL.hval, ih]
    have ixE : ∀ (l : List (wordSem.word_loc α)) (n : Nat), index_list l n = Aux.M13PartL.ixl l n := by
      intro l n
      induction l with
      | nil => rfl
      | cons p l ih => simp only [index_list, Aux.M13PartL.ixl, ih]
    have asE : ∀ (fs : List (wordSem.stack_frame α)) (st : List (wordSem.word_loc α)) (lens : List Nat),
        abs_stack t2.bitmaps fs st lens = Aux.M13PartL.absS t2.bitmaps fs st lens := by
      intro fs
      induction fs with
      | nil => intro st lens; cases lens <;> simp only [abs_stack, Aux.M13PartL.absS]
      | cons f fs ih =>
        intro st lens
        obtain ⟨n, l0, l, _ | o⟩ := f
        · rcases st with _ | ⟨w, st⟩ <;> rcases lens with _ | ⟨len, lens⟩ <;>
            simp only [abs_stack, Aux.M13PartL.absS, ih] <;> rfl
        · rcases st with _ | ⟨w, _ | ⟨a, _ | ⟨b, _ | ⟨c, st⟩⟩⟩⟩ <;> rcases lens with _ | ⟨len, lens⟩ <;>
            simp only [abs_stack, Aux.M13PartL.absS, ih] <;> rfl
    have hy : state_rel ac k f f' y t2 lens 0 := by
      rw [hyd]
      unfold state_rel at hr g2 ⊢
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
        _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r36,_,r38,_,_⟩ := hr
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
        h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := g2
      obtain ⟨⟨hso, stack, ha, hh, hsr⟩, _⟩ := h39
      dsimp only at ha hh hsr hso
      rw [asE] at ha
      obtain ⟨w, bits, frame, rest, lens', ys, e1, e2, b1, b2, b3, rfl⟩ :=
        (Aux.M13PartL.absS_none ..).1 ha
      have e1 : List.drop (t2.stack_space + 0) t2.stack = w :: (frame ++ rest) := e1
      obtain ⟨rfl, rfl⟩ : f' = frame.length ∧ lens = lens' := by
        simpa using e2
      have hff : f = frame.length + 1 := by
        by_cases hz : frame.length = 0
        · rw [if_pos hz] at r36; omega
        · rw [if_neg hz] at r36; exact r36
      have hlen := congrArg List.length e1
      simp only [List.length_drop, List.length_cons, List.length_append] at hlen
      simp only [stack_rel_aux] at hsr
      obtain ⟨c1, c2, c3, c4⟩ := hsr
      have hyl : ls.length = ys.length := (Aux.M13PartL.absS_len _ _ _ _ _ b3).2.1
      refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
        h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,by omega,h35,r36,?_,?_,?_,h40⟩
      · exact Aux.M12PartA.wf_union _ _ (Aux.M12PartC.wf_fromAList _) (Aux.M12PartC.wf_fromAList _)
      · obtain ⟨_, q2, q3⟩ := h38
        refine ⟨r38.1, q2, ?_⟩
        intro sm hsm
        obtain ⟨a1, _, ss, a3, a4⟩ := q3 sm hsm
        have a3 : wordSem.stack_size (.StackFrame s.locals_size (sptree.toAList envs.1) l none :: ls) = some ss := a3
        rw [Aux.M12PartC.ssize_cons] at a3
        have r1 := r38.1 (by omega)
        show _ ∧ s.locals_size.isSome = true ∧ ∃ ss, wordSem.stack_size ls = some ss ∧ _
        cases hls : s.locals_size with
        | none => rw [hls] at a3; cases a3
        | some a =>
          rw [hls] at a3 r1
          have r1 : a = f := r1
          cases hst : wordSem.stack_size ls with
          | none => rw [hst] at a3; cases a3
          | some b =>
            rw [hst] at a3
            have a3 : a + b = ss := Option.some.inj a3
            exact ⟨by omega, rfl, b, rfl, by omega⟩
      · refine ⟨⟨fun f hf => hso f (List.mem_cons_of_mem _ hf), ys, ?_, ?_, c4⟩, ?_⟩
        · show abs_stack t2.bitmaps ls (List.drop f (List.drop (t2.stack_space + 0) t2.stack)) lens = some ys
          rw [e1, hff, asE, List.drop_succ_cons, List.drop_left]
          exact b3
        · rintro ⟨i1, i2⟩
          have i1 : s.handler < ls.length := i1
          have i2 : is_handler_frame (HOL.EL (ls.length - (s.handler + 1)) ls) = true := i2
          have := hh ⟨by show s.handler < ls.length + 1; omega, by
            show is_handler_frame (HOL.EL (ls.length + 1 - (s.handler + 1))
              (.StackFrame s.locals_size (sptree.toAList envs.1) l none :: ls)) = true
            rw [show ls.length + 1 - (s.handler + 1) = (ls.length - (s.handler + 1)) + 1 by omega]
            exact i2⟩
          rw [this]
          show some (wordSem.Word (HOL.n2w (t2.stack.length - handler_val (HOL.LASTN (s.handler + 1) _)))) = _
          rw [Aux.M13PartL.lastn_cons_le _ _ _ (by omega)]
          rfl
        · intro i v hv
          have hfok : Aux.M13PartL.fOK k s.locals_size (sptree.toAList envs.1) l bits frame :=
            ⟨fun x v hx => by have := c1 x v hx; rw [ixE] at this; exact this,
              by rw [ixE] at c2; exact c2, c3⟩
          obtain ⟨j1, j2, j3, j4⟩ := Aux.M13PartL.frame_locals hfok b2 hkeys.1 hkeys.2 i v hv
          refine ⟨j1, ?_⟩
          rw [if_neg (by omega)]
          refine ⟨?_, j3⟩
          show misc.LLOOKUP (List.take f (List.drop (t2.stack_space + 0) t2.stack)) _ = _
          rw [e1, hff, List.take_succ_cons, List.take_left]
          simp only [misc.LLOOKUP, Aux.oEL_eq]
          rw [show frame.length + 1 - 1 - (i / 2 - k) = (k + frame.length - (i / 2 + 1)) + 1 by omega]
          exact j4
    have hyC := hy
    unfold state_rel at hyC
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩ := hyC
    obtain ⟨t1, res1, k1, k2, k3⟩ := Aux.M13PartL.alloc_fin c t5 t2 y s1 res g1 h12 h1 h4
      (fun hw => by rw [hw] at halt; exact congrArg Prod.fst halt)
      (fun w hw hh => by rw [hw] at halt; dsimp only at halt; rw [hh] at halt; exact congrArg Prod.fst halt)
      (fun w h hw hh => by
        rw [hw] at halt; dsimp only at halt; rw [hh] at halt
        rw [halt]; simp)
      hne
    refine ⟨t1, res1, k1, ?_, k3⟩
    intro hres
    obtain ⟨rfl, rfl, rfl⟩ := k2 hres
    exact ⟨rfl, hy, g3, g4⟩
/- HOL4: gc (s with stack:= (StackFrame n [] [] NONE::s.stack)) = SOME x ∧ pop_env x = SOME y ⇒ y.locals = LN ∧ gc s = SOME (y with <|locals:=s.locals; locals_size:=s.locals_size|>) -/
theorem word_gc_empty_frame {α C F : Type} (n : Option Nat) (s x y : wordSem.state α C F) :
    wordSem.gc {s with stack := .StackFrame n [] [] none :: s.stack} = some x ∧ wordSem.pop_env x = some y →
      y.locals = HOL.LN ∧ wordSem.gc s = some {y with locals := s.locals, locals_size := s.locals_size} := by
  rintro ⟨hg, hp⟩
  obtain ⟨h1, _, h2⟩ := Aux.M13PartL.gc_empty_frame n s x y hg hp
  exact ⟨h1, h2⟩
/- HOL4: domain t = {} ⇒ inter s t = LN -/
theorem inter_eq_empty_2 {α β : Type} (s : HOL.num_map α) (t : HOL.num_map β) :
    sptree.domain t = HOL.EMPTY → sptree.inter s t = HOL.LN := by
  intro h
  apply (Aux.inter_eq_LN s t).mpr
  intro k
  right
  exact (Aux.domain_empty_iff t).mp h k
/- HOL4: (wordSem$alloc c names (s:('a,num # 'c,'ffi) wordSem$state) = (res:'a result option,s1)) ∧ state_rel ac k 0 0 s t lens 0 ∧ domain (FST names) = {} ∧ domain (SND names) = {} ∧ res ≠ SOME Error ⇒ ∃(t1:('a,'c,'ffi) stackSem$state) res1. (stackSem$alloc c t = (res1:'a stackSem$result option,t1)) ∧ if res = NONE then res1 = NONE ∧ state_rel ac k 0 0 s1 t1 lens 0 /\ LENGTH t1.stack = LENGTH t.stack /\ t1.stack_space = t.stack_space else res = SOME NotEnoughSpace /\ res1 = SOME (Halt (Word 1w)) ∧ s1.clock = t1.clock /\ s1.ffi = t1.ffi -/
theorem alloc_IMP_alloc2 {α C F : Type} (ac : asm.asm_config) (k : Nat) (c : HOL.word α)
    (names : wordLang.cutsets) (s s1 : wordSem.state α (Nat × C) F) (t : stackSem.state α C F)
    (res : Option (wordSem.result α)) (lens : List Nat) :
    wordSem.alloc c names s = (res,s1) ∧ state_rel ac k 0 0 s t lens 0 ∧
    sptree.domain names.1 = HOL.EMPTY ∧ sptree.domain names.2 = HOL.EMPTY ∧ res ≠ some .Error →
      ∃ t1 res1, stackSem.alloc c t = (res1,t1) ∧
        (res = none → res1 = none ∧ state_rel ac k 0 0 s1 t1 lens 0 ∧ t1.stack.length = t.stack.length ∧ t1.stack_space = t.stack_space) ∧
        (res ≠ none → res = some .NotEnoughSpace ∧ res1 = some (.Halt (wordSem.Word 1)) ∧ s1.clock = t1.clock ∧ s1.ffi = t1.ffi) := by
  rintro ⟨hal, hr, hn1, hn2, hne⟩
  have hcut : wordSem.cut_envs names s.locals = some (HOL.LN, HOL.LN) := by
    cases hc : wordSem.cut_envs names s.locals with
    | none =>
      exfalso
      unfold wordSem.alloc at hal
      rw [hc] at hal
      exact hne (congrArg Prod.fst hal).symm
    | some e =>
      unfold wordSem.cut_envs wordSem.cut_names at hc
      rw [inter_eq_empty_2 _ _ hn1, inter_eq_empty_2 _ _ hn2] at hc
      split at hc
      · rename_i a b ha hb
        split at ha
        · split at hb
          · cases ha; cases hb; exact hc.symm
          · cases hb
        · cases ha
      · cases hc
  unfold wordSem.alloc at hal
  rw [hcut] at hal
  dsimp only at hal
  have e1 : sptree.toAList (HOL.LN : HOL.num_map (wordSem.word_loc α)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    rintro ⟨i, v⟩ hm
    have := (Aux.M12PartC.mem_toAList _ _ _).1 hm
    rw [Aux.lookup_LN] at this
    cases this
  have e2 : (wordSem.env_to_list (HOL.LN : HOL.num_map (wordSem.word_loc α)) s.permute).1 = [] := by
    have := Aux.M12PartC.e2l_perm (HOL.LN : HOL.num_map (wordSem.word_loc α)) s.permute
    rw [e1] at this
    exact this.eq_nil
  obtain ⟨S0, hS0⟩ : ∃ S0 : wordSem.state α (Nat × C) F, S0 =
      {wordSem.set_store stackLang.AllocSize (wordSem.Word c) s with
        stack_max := (wordSem.push_env (HOL.LN, HOL.LN) none (wordSem.set_store stackLang.AllocSize (wordSem.Word c) s)).stack_max
        permute := fun n => s.permute (n + 1)} := ⟨_, rfl⟩
  have hP : wordSem.push_env (HOL.LN, HOL.LN) none (wordSem.set_store stackLang.AllocSize (wordSem.Word c) s) =
      {S0 with stack := .StackFrame s.locals_size [] [] none :: S0.stack} := by
    have : ∀ l0 l : List (Nat × wordSem.word_loc α), l0 = [] → l = [] →
        ({S0 with stack := .StackFrame s.locals_size l0 l none :: S0.stack} : wordSem.state α (Nat × C) F) =
        {S0 with stack := .StackFrame s.locals_size [] [] none :: S0.stack} := by
      rintro _ _ rfl rfl; rfl
    rw [← this _ _ e1 e2, hS0]
    rfl
  have hr0 : state_rel ac k 0 0 S0 (stackSem.set_store stackLang.AllocSize (wordSem.Word c) t) lens 0 := by
    have h := state_rel_set_store_0 ac k s t lens 0 (wordSem.Word c) hr
    rw [hS0]
    unfold state_rel at h ⊢
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
      h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := h
    refine ⟨h1,h2,?_,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
      h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,⟨h38.1,h38.2.1,?_⟩,h39,h40⟩
    · show (fun n => s.permute (n + 1)) = _
      rw [show s.permute = _ from h3]
    · intro sm hsm
      have hsm : HOL.OPTION_MAP2 max s.stack_max (wordSem.stack_size (_ :: s.stack)) = some sm := hsm
      cases hm : s.stack_max with
      | none => rw [hm] at hsm; cases hsm
      | some a =>
        rw [hm] at hsm
        obtain ⟨b1, b2⟩ := h38.2.2 a hm
        refine ⟨Nat.le_trans b1 ?_, b2⟩
        revert hsm
        cases wordSem.stack_size (_ :: s.stack) with
        | none => intro hsm; cases hsm
        | some b =>
          intro hsm
          have : max a b = sm := Option.some.inj hsm
          omega
  cases hg : wordSem.gc (wordSem.push_env (HOL.LN, HOL.LN) none (wordSem.set_store stackLang.AllocSize (wordSem.Word c) s)) with
  | none => rw [hg] at hal; exact absurd (congrArg Prod.fst hal).symm hne
  | some x =>
    rw [hg] at hal
    dsimp only at hal
    cases hp : wordSem.pop_env x with
    | none => rw [hp] at hal; exact absurd (congrArg Prod.fst hal).symm hne
    | some y =>
      rw [hp] at hal
      dsimp only at hal
      rw [hP] at hg
      obtain ⟨y1, y2, y3⟩ := Aux.M13PartL.gc_empty_frame _ S0 x y hg hp
      obtain ⟨t2, g1, g2, g3, g4⟩ := gc_state_rel S0 _ _ ac k lens ⟨y3, hr0⟩
      have hye : ∀ l n, y.locals = l → y.locals_size = n → {y with locals := l, locals_size := n} = y := by
        rintro _ _ rfl rfl; rfl
      have hls : S0.locals_size = s.locals_size := by rw [hS0]; rfl
      have hy : state_rel ac k 0 0 y t2 lens 0 := by
        have h := hye HOL.LN S0.locals_size y1 (y2.trans hls.symm)
        rw [← h]
        exact g2
      have hyC := hy
      unfold state_rel at hyC
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩ := hyC
      obtain ⟨t1, res1, k1, k2, k3⟩ := Aux.M13PartL.alloc_fin c t t2 y s1 res g1 h12 h1 h4
        (fun hw => by rw [hw] at hal; exact (congrArg Prod.fst hal).symm)
        (fun w hw hh => by rw [hw] at hal; dsimp only at hal; rw [hh] at hal; exact (congrArg Prod.fst hal).symm)
        (fun w h hw hh => by
          rw [hw] at hal; dsimp only at hal; rw [hh] at hal
          exact hal.symm)
        hne
      refine ⟨t1, res1, k1, ?_, k3⟩
      intro hres
      obtain ⟨rfl, rfl, rfl⟩ := k2 hres
      exact ⟨rfl, hy, g3, g4⟩
/- HOL4: (Halt (Word 1w) = compile_result z <=> z = NotEnoughSpace) /\ (good_dimindex (:'a) ==> Halt (Word (2w:'a word)) <> compile_result z) -/
theorem Halt_EQ_compile_result {α : Type} (z : wordSem.result α) :
    ((.Halt (wordSem.Word 1) : stackSem.result α) = compile_result z ↔ z = .NotEnoughSpace) ∧
      (misc.good_dimindex α → (.Halt (wordSem.Word 2) : stackSem.result α) ≠ compile_result z) := by
  cases z <;> simp [compile_result]
  intro gd he
  rcases gd with h | h
  · have hw := congrArg HOL.w2n he
    simpa [HOL.w2n, HOL.n2w, h] using hw
  · have hw := congrArg HOL.w2n he
    simpa [HOL.w2n, HOL.n2w, h] using hw
/- HOL4: ∀k len xs ys. stack_rel_aux k len xs ys ⇒ LENGTH xs = LENGTH ys -/
theorem stack_rel_aux_LENGTH {α β γ : Type} (k len : Nat)
    (xs : List (wordSem.stack_frame α)) (ys : List (Option (wordSem.word_loc β × wordSem.word_loc γ) × List Bool × List (wordSem.word_loc α))) :
    stack_rel_aux k len xs ys → xs.length = ys.length := by
  intro h
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [stack_rel_aux]
  | cons x xs ih =>
      cases ys with
      | nil => simp_all [stack_rel_aux]
      | cons y ys =>
          cases x with
          | StackFrame n l0 l opt =>
              rcases y with ⟨yo, bits, frame⟩
              cases opt <;> cases yo <;> simp only [stack_rel_aux] at h
              all_goals try contradiction
              all_goals simp only [List.length_cons]
              all_goals first | simpa using (ih ys h.2.2.2) | simpa using (ih ys h.2.2.2.2.2)
/- HOL4: ∀k len xs ys n. stack_rel_aux k len xs ys ⇒ stack_rel_aux k len (LASTN n xs) (LASTN n ys) -/
theorem stack_rel_aux_LASTN {α β γ : Type} (k len n : Nat)
    (xs : List (wordSem.stack_frame α)) (ys : List (Option (wordSem.word_loc β × wordSem.word_loc γ) × List Bool × List (wordSem.word_loc α))) :
    stack_rel_aux k len xs ys → stack_rel_aux k len (HOL.LASTN n xs) (HOL.LASTN n ys) := by
  intro h
  induction xs generalizing ys with
  | nil =>
    have hl := stack_rel_aux_LENGTH _ _ _ _ h
    rw [Aux.M13PartL.lastn_all n _ (Nat.zero_le _), Aux.M13PartL.lastn_all n ys (by rw [← hl]; exact Nat.zero_le _)]
    exact h
  | cons x xs ih =>
    have hl := stack_rel_aux_LENGTH _ _ _ _ h
    by_cases hn : n ≤ xs.length
    · cases ys with
      | nil => simp at hl
      | cons y ys =>
        have hl' : xs.length = ys.length := by simpa using hl
        rw [Aux.M13PartL.lastn_cons_le _ _ _ hn, Aux.M13PartL.lastn_cons_le _ _ _ (by omega)]
        apply ih
        obtain ⟨m, l0, l, o⟩ := x
        obtain ⟨o', bits, frame⟩ := y
        rcases o with _ | ⟨a, b, c⟩ <;> rcases o' with _ | ⟨d, e⟩ <;> simp only [stack_rel_aux] at h
        · exact h.2.2.2
        · exact h.2.2.2.2.2
    · rw [Aux.M13PartL.lastn_all n _ (by simp; omega), Aux.M13PartL.lastn_all n ys (by rw [← hl]; simp; omega)]
      exact h
/- HOL4: ∀bs wstack sstack lens stack. abs_stack bs wstack sstack lens = SOME stack ⇒ handler_val stack = LENGTH sstack -/
theorem abs_stack_to_stack_LENGTH {α β : Type} (bs : List (HOL.word α))
    (wstack : List (wordSem.stack_frame β)) (sstack : List (wordSem.word_loc α)) (lens : List Nat)
    (stack : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))) :
    abs_stack bs wstack sstack lens = some stack → handler_val stack = sstack.length := by
  have hvE : ∀ (l : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))),
      handler_val l = Aux.M13PartL.hval l := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih => obtain ⟨o, b, c⟩ := p; cases o <;> simp only [handler_val, Aux.M13PartL.hval, ih]
  have asE : ∀ (fs : List (wordSem.stack_frame β)) (st : List (wordSem.word_loc α)) (lens : List Nat),
      abs_stack bs fs st lens = Aux.M13PartL.absS bs fs st lens := by
    intro fs
    induction fs with
    | nil => intro st lens; cases lens <;> simp only [abs_stack, Aux.M13PartL.absS]
    | cons f fs ih =>
      intro st lens
      obtain ⟨n, l0, l, _ | o⟩ := f
      · rcases st with _ | ⟨w, st⟩ <;> rcases lens with _ | ⟨len, lens⟩ <;>
          simp only [abs_stack, Aux.M13PartL.absS, ih] <;> rfl
      · rcases st with _ | ⟨w, _ | ⟨a, _ | ⟨b, _ | ⟨c, st⟩⟩⟩⟩ <;> rcases lens with _ | ⟨len, lens⟩ <;>
          simp only [abs_stack, Aux.M13PartL.absS, ih] <;> rfl
  intro h
  rw [asE] at h
  rw [hvE]
  exact (Aux.M13PartL.absS_len _ _ _ _ _ h).1
/- HOL4: ∀bs wstack sstack lens stack h wrest k len. h ≤ LENGTH wstack ∧ LASTN h wstack = wrest ∧ abs_stack bs wstack sstack lens = SOME stack ∧ stack_rel_aux k len wstack stack ⇒ let rest = LASTN h stack in let lrest = LASTN h lens in let srest = LASTN (handler_val rest) sstack in abs_stack bs wrest srest lrest = SOME rest ∧ stack_rel_aux k len wrest rest -/
theorem abs_stack_prefix_drop {α : Type} (bs : List (HOL.word α))
    (wstack wrest : List (wordSem.stack_frame α)) (sstack : List (wordSem.word_loc α)) (lens : List Nat)
    (stack : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))) (h k len : Nat) :
    h ≤ wstack.length ∧ HOL.LASTN h wstack = wrest ∧ abs_stack bs wstack sstack lens = some stack ∧ stack_rel_aux k len wstack stack →
      let rest := HOL.LASTN h stack
      let lrest := HOL.LASTN h lens
      let srest := HOL.LASTN (handler_val rest) sstack
      abs_stack bs wrest srest lrest = some rest ∧ stack_rel_aux k len wrest rest := by
  have hvE : ∀ (l : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))),
      handler_val l = Aux.M13PartL.hval l := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih => obtain ⟨o, b, c⟩ := p; cases o <;> simp only [handler_val, Aux.M13PartL.hval, ih]
  have asE : ∀ (fs : List (wordSem.stack_frame α)) (st : List (wordSem.word_loc α)) (lens : List Nat),
      abs_stack bs fs st lens = Aux.M13PartL.absS bs fs st lens := by
    intro fs
    induction fs with
    | nil => intro st lens; cases lens <;> simp only [abs_stack, Aux.M13PartL.absS]
    | cons f fs ih =>
      intro st lens
      obtain ⟨n, l0, l, _ | o⟩ := f
      · rcases st with _ | ⟨w, st⟩ <;> rcases lens with _ | ⟨len, lens⟩ <;>
          simp only [abs_stack, Aux.M13PartL.absS, ih] <;> rfl
      · rcases st with _ | ⟨w, _ | ⟨a, _ | ⟨b, _ | ⟨c, st⟩⟩⟩⟩ <;> rcases lens with _ | ⟨len, lens⟩ <;>
          simp only [abs_stack, Aux.M13PartL.absS, ih] <;> rfl
  rintro ⟨_, rfl, ha, hr⟩
  refine ⟨?_, stack_rel_aux_LASTN k len h wstack stack hr⟩
  rw [asE] at ha ⊢
  rw [hvE]
  exact Aux.M13PartL.absS_drop bs h _ _ _ _ ha
/- HOL4: ∀bs wstack sstack lens stack handler. abs_stack bs wstack sstack lens = SOME stack ⇒ handler_val (LASTN handler stack) ≤ LENGTH sstack -/
theorem abs_stack_len {α β : Type} (bs : List (HOL.word α)) (wstack : List (wordSem.stack_frame β))
    (sstack : List (wordSem.word_loc α)) (lens : List Nat)
    (stack : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))) (handler : Nat) :
    abs_stack bs wstack sstack lens = some stack → handler_val (HOL.LASTN handler stack) ≤ sstack.length := by
  have hvE : ∀ (l : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))),
      handler_val l = Aux.M13PartL.hval l := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih => obtain ⟨o, b, c⟩ := p; cases o <;> simp only [handler_val, Aux.M13PartL.hval, ih]
  intro h
  rw [← abs_stack_to_stack_LENGTH _ _ _ _ _ h, hvE, hvE]
  exact Aux.M13PartL.hval_lastn _ _
/- HOL4: ∀l n k. n < LENGTH l ∧ k < n ⇒ EL (LENGTH l - n + k) l = EL (n-k -1) (REVERSE l) -/
theorem EL_REVERSE_REWRITE {α : Type} [Nonempty α] (l : List α) (n k : Nat) :
    n < l.length ∧ k < n → HOL.EL (l.length - n + k) l = HOL.EL (n - k - 1) (REVERSE l) := by
  intro h
  have hl : l.length - n + k < l.length := by omega
  have hr : n - k - 1 < l.length := by omega
  rw [Aux.EL_eq _ _ hl]
  rw [Aux.EL_eq _ _ (by simpa [HOL.REVERSE] using hr)]
  simp [HOL.REVERSE, List.getElem_reverse]
  have he : l.length - n + k = l.length - 1 - (n - k - 1) := by omega
  congr 1
/- HOL4: ∀ls n x xs. n+1 ≤ LENGTH ls ∧ LASTN (n+1) ls = x::xs ⇒ LASTN n ls = xs -/
theorem LASTN_LESS {α : Type} (ls : List α) (n : Nat) (x : α) (xs : List α) :
    n + 1 ≤ ls.length ∧ HOL.LASTN (n + 1) ls = x :: xs → HOL.LASTN n ls = xs := by
  intro h
  rw [Aux.M13PartL.lastn_drop] at h ⊢
  have he : ls.length - n = (ls.length - (n + 1)) + 1 := by omega
  rw [he, ← List.drop_drop, h.2]
  rfl
/- HOL4: ALL_DISTINCT (MAP FST l) ==> (ALOOKUP l q = SOME r <=> MEM (q,r) l) -/
theorem ALOOKUP_IFF_MEM {α β : Type} (l : List (α × β)) (q : α) (r : β) :
    HOL.ALL_DISTINCT (MAP Prod.fst l) → (HOL.ALOOKUP l q = some r ↔ MEM (q,r) l) := by
  intro hd
  induction l with
  | nil => simp [HOL.ALOOKUP]
  | cons p l ih =>
      simp only [HOL.ALL_DISTINCT, List.map_cons] at hd
      by_cases hq : q = p.1
      · subst q
        simp only [HOL.ALOOKUP, if_pos, List.mem_cons]
        constructor
        · intro e; exact Or.inl (by cases p; simp_all)
        · intro e
          cases e with
          | inl e => cases p; simp_all
          | inr e =>
              exfalso
              exact hd.1 (List.mem_map.mpr ⟨(p.1,r), e, rfl⟩)
      · simp only [HOL.ALOOKUP, if_neg (Ne.symm hq), List.mem_cons]
        rw [ih hd.2]
        have hp : (q,r) ≠ p := by
          intro e
          apply hq
          exact congrArg Prod.fst e
        simp [hp]
/- HOL4: SORTED (\x y. FST x > (FST y):num) (h::t) ==> ~(MEM h t) /\ SORTED (\x y. FST x > FST y) t /\ !x. MEM x t ==> FST h > FST x -/
theorem SORTED_CONS_IMP {α : Type} (h : Nat × α) (t : List (Nat × α)) :
    HOL.SORTED (fun x y : Nat × α => x.1 > y.1) (h :: t) →
      ¬ MEM h t ∧ HOL.SORTED (fun x y : Nat × α => x.1 > y.1) t ∧
      (∀ x, MEM x t → h.1 > x.1) := by
  intro hs
  have hp := List.pairwise_cons.1 ((Aux.M13PartL.sorted_pw _).1 hs)
  exact ⟨fun hm => Nat.lt_irrefl _ (hp.1 h hm), (Aux.M13PartL.sorted_pw _).2 hp.2, hp.1⟩
/- HOL4: !l. SORTED (\x y. FST x > (FST y):num) l ==> ALL_DISTINCT (MAP FST l) -/
theorem SORTED_IMP_ALL_DISTINCT_LEMMA {α : Type} (l : List (Nat × α)) :
    HOL.SORTED (fun x y : Nat × α => x.1 > y.1) l → HOL.ALL_DISTINCT (MAP Prod.fst l) := by
  induction l with
  | nil => simp [HOL.ALL_DISTINCT]
  | cons h t ih =>
      intro hs
      have hc := SORTED_CONS_IMP h t hs
      simp only [HOL.ALL_DISTINCT, List.map_cons]
      refine ⟨?_, ih hc.2.1⟩
      intro hx
      rcases List.mem_map.mp hx with ⟨y, hy, heq⟩
      exact (by omega : ¬ h.1 > y.1) (hc.2.2 y hy)
/- HOL4: SORTED (\x y. FST x > (FST y):num) l ==> MEM a (toAList (fromAList l)) = MEM a l -/
theorem MEM_toAList_fromAList {α : Type} (l : List (Nat × α)) (a : Nat × α) :
    HOL.SORTED (fun x y : Nat × α => x.1 > y.1) l →
      (MEM a (sptree.toAList (sptree.fromAList l)) ↔ MEM a l) := by
  intro h
  obtain ⟨k, v⟩ := a
  show (k, v) ∈ sptree.toAList (sptree.fromAList l) ↔ (k, v) ∈ l
  rw [Aux.M12PartC.mem_toAList,Aux.lookup_fromAList,
    Aux.M12PartC.alookup_mem (Aux.M13PartL.pw_nodup ((Aux.M13PartL.sorted_pw l).1 h))]
/- HOL4: SORTED (\x y. FST x > FST y) l /\ SORTED (\x y. FST x > FST y) q /\ PERM (toAList (fromAList l)) q ==> q = l -/
theorem SORTED_FST_PERM_IMP_ALIST_EQ {α : Type} (l q : List (Nat × α)) :
    HOL.SORTED (fun x y : Nat × α => x.1 > y.1) l ∧ HOL.SORTED (fun x y : Nat × α => x.1 > y.1) q ∧
      HOL.PERM (sptree.toAList (sptree.fromAList l)) q → q = l := by
  rintro ⟨hl, hq, hp⟩
  have hl' := (Aux.M13PartL.sorted_pw l).1 hl
  apply Aux.M13PartL.pw_perm_eq ((Aux.M13PartL.sorted_pw q).1 hq) hl'
  refine ((Aux.PERM_iff _ _).1 hp).symm.trans ?_
  apply (List.perm_ext_iff_of_nodup
    (Aux.M13PartL.nodup_of_fst (Aux.M12PartC.toAList_nodup (sptree.fromAList l)))
    (Aux.M13PartL.nodup_of_fst (Aux.M13PartL.pw_nodup hl'))).2
  intro a
  exact MEM_toAList_fromAList l a hl
/- HOL4: wf s ⇒ inter (union s t) s = s -/
theorem inter_union_left {α : Type} (s t : HOL.num_map α) :
    sptree.wf s → sptree.inter (sptree.union s t) s = s := by
  intro h
  apply Aux.M3PartA.tree_eq_of_lookup (Aux.M12PartC.wf_inter _ _) h
  intro k
  rw [Aux.lookup_inter, Aux.lookup_union]
  cases sptree.lookup k s <;> rfl
/- HOL4: n ≤ LENGTH sstack /\ handler+1 ≤ LENGTH wstack /\ SORTED (\x y. FST x > FST y) l /\ LASTN (handler + 1) wstack = StackFrame m l0 l (SOME (h1,l3,l4))::rest /\ abs_stack bs wstack (DROP n sstack) lens = SOME stack /\ stack_rel_aux k (LENGTH sstack) wstack stack ==> ?ex payload. LASTN (handler+1) stack = (SOME ex,payload) :: LASTN handler stack /\ 3 <= LENGTH sstack /\ 3 <= handler_val (LASTN (handler+1) stack) /\ EL (LENGTH sstack - handler_val (LASTN (handler+1) stack) + 1) sstack = Loc l3 l4 /\ ((h1 < LENGTH rest /\ is_handler_frame (EL (LENGTH rest - (h1+1)) rest) ⇒ EL (LENGTH sstack − handler_val (LASTN (handler+1) stack) + 2) sstack = Word (n2w (LENGTH sstack - handler_val (LASTN (h1+1) (LASTN (handler+1) stack)))))) /\ stack_rel_aux k (LENGTH sstack) (StackFrame m l0 (FST (env_to_list (fromAList l) (K I))) NONE::rest) ((NONE,payload) :: LASTN handler stack) /\ abs_stack bs (StackFrame m l0 (FST (env_to_list (fromAList l) (K I))) NONE::rest) (DROP (LENGTH sstack - handler_val (LASTN (handler+1) stack) + 3) sstack) (LASTN (handler+1) lens) = SOME ((NONE,payload) :: LASTN handler stack) -/
theorem stack_rel_raise {α : Type}
    (n handler k : Nat) (sstack : List (wordSem.word_loc α))
    (wstack : List (wordSem.stack_frame α)) (l l0 : List (Nat × wordSem.word_loc α))
    (m : Option Nat) (h1 l3 l4 : Nat) (rest : List (wordSem.stack_frame α))
    (bs : List (HOL.word α)) (lens : List Nat)
    (stack : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))) :
    n ≤ sstack.length ∧ handler + 1 ≤ wstack.length ∧
    HOL.SORTED (fun x y : Nat × wordSem.word_loc α => x.1 > y.1) l ∧
    HOL.LASTN (handler + 1) wstack = .StackFrame m l0 l (some (h1,l3,l4)) :: rest ∧
    abs_stack bs wstack (DROP n sstack) lens = some stack ∧
    stack_rel_aux k sstack.length wstack stack →
      ∃ (ex : wordSem.word_loc α × wordSem.word_loc α)
        (payload : List Bool × List (wordSem.word_loc α)),
        HOL.LASTN (handler + 1) stack = (some ex,payload) :: HOL.LASTN handler stack ∧
        3 ≤ sstack.length ∧ 3 ≤ handler_val (HOL.LASTN (handler + 1) stack) ∧
        HOL.EL (sstack.length - handler_val (HOL.LASTN (handler + 1) stack) + 1) sstack =
          wordSem.Loc l3 l4 ∧
        (h1 < rest.length ∧ is_handler_frame (HOL.EL (rest.length - (h1 + 1)) rest) = true →
          HOL.EL (sstack.length - handler_val (HOL.LASTN (handler + 1) stack) + 2) sstack =
            wordSem.Word (HOL.n2w (sstack.length - handler_val
              (HOL.LASTN (h1 + 1) (HOL.LASTN (handler + 1) stack))))) ∧
        stack_rel_aux k sstack.length
          (.StackFrame m l0
            (Prod.fst (wordSem.env_to_list (sptree.fromAList l) (fun _ n => n))) none :: rest)
          ((none,payload) :: HOL.LASTN handler stack) ∧
        abs_stack bs
          (.StackFrame m l0
            (Prod.fst (wordSem.env_to_list (sptree.fromAList l) (fun _ n => n))) none :: rest)
          (DROP (sstack.length - handler_val (HOL.LASTN (handler + 1) stack) + 3) sstack)
          (HOL.LASTN (handler + 1) lens) = some ((none,payload) :: HOL.LASTN handler stack) := by
  have hvE : ∀ (l : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))),
      handler_val l = Aux.M13PartL.hval l := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih => obtain ⟨o, b, c⟩ := p; cases o <;> simp only [handler_val, Aux.M13PartL.hval, ih]
  have ixE : ∀ (l : List (wordSem.word_loc α)) (n : Nat), index_list l n = Aux.M13PartL.ixl l n := by
    intro l n
    induction l with
    | nil => rfl
    | cons p l ih => simp only [index_list, Aux.M13PartL.ixl, ih]
  have asE : ∀ (fs : List (wordSem.stack_frame α)) (st : List (wordSem.word_loc α)) (lens : List Nat),
      abs_stack bs fs st lens = Aux.M13PartL.absS bs fs st lens := by
    intro fs
    induction fs with
    | nil => intro st lens; cases lens <;> simp only [abs_stack, Aux.M13PartL.absS]
    | cons f fs ih =>
      intro st lens
      obtain ⟨n, l0, l, _ | o⟩ := f
      · rcases st with _ | ⟨w, st⟩ <;> rcases lens with _ | ⟨len, lens⟩ <;>
          simp only [abs_stack, Aux.M13PartL.absS, ih] <;> rfl
      · rcases st with _ | ⟨w, _ | ⟨a, _ | ⟨b, _ | ⟨c, st⟩⟩⟩⟩ <;> rcases lens with _ | ⟨len, lens⟩ <;>
          simp only [abs_stack, Aux.M13PartL.absS, ih] <;> rfl
  have srE : ∀ (fs : List (wordSem.stack_frame α))
      (ys : List (Option (wordSem.word_loc α × wordSem.word_loc α) × List Bool × List (wordSem.word_loc α))),
      stack_rel_aux k sstack.length fs ys ↔ Aux.M13PartL.sra k sstack.length fs ys := by
    intro fs
    induction fs with
    | nil => intro ys; cases ys <;> simp only [stack_rel_aux, Aux.M13PartL.sra]
    | cons f fs ih =>
      intro ys
      obtain ⟨n, l0, l, o⟩ := f
      rcases ys with _ | ⟨⟨o', bits, frame⟩, ys⟩
      · rcases o with _ | ⟨a, b, c⟩ <;> simp only [stack_rel_aux, Aux.M13PartL.sra]
      · rcases o with _ | ⟨a, b, c⟩ <;> rcases o' with _ | ⟨d, e⟩ <;>
          simp only [stack_rel_aux, Aux.M13PartL.sra, Aux.M13PartL.fOK, ih, and_assoc, ixE, hvE] <;> exact Iff.rfl
  rintro ⟨_, hh, hs, hw, ha, hr⟩
  rw [asE] at ha
  obtain ⟨ex, payload, r1, r2, r3, r4, r5, r6, r7⟩ :=
    Aux.M13PartL.raise_lem n handler k sstack wstack l l0 m h1 l3 l4 rest bs lens stack hh hs hw ha ((srE _ _).1 hr)
  refine ⟨ex, payload, r1, r2, ?_, ?_, ?_, (srE _ _).2 r6, ?_⟩
  · rw [hvE]; exact r3
  · rw [hvE]; exact r4
  · rw [hvE, hvE]; exact r5
  · rw [asE, hvE]; exact r7
/- HOL4: ∀bs bs' i. insert_bitmap bm bs = (bs',i) ⇒ append (FST bs) ≼ append (FST bs') -/
theorem insert_bitmap_isPREFIX (bm : List Nat) (bs bs' : misc.app_list Nat × Nat) (i : Nat) :
    word_to_stack.insert_bitmap bm bs = (bs',i) → HOL.isPREFIX (misc.append bs.1) (misc.append bs'.1) := by
  intro h
  rw [Aux.isPREFIX_iff]
  have := Aux.M13PartL.insert_pre bm bs
  rwa [h] at this
/- HOL4: ∀a bs c q bs'. wLive bits a bs c = (q,bs') ⇒ append (FST bs) ≼ append (FST bs') -/
theorem wLive_isPREFIX (bits : Nat) (a : wordLang.cutsets) (bs bs' : misc.app_list Nat × Nat)
    (c : Nat × Nat × Nat) (q : stackLang.prog) :
    word_to_stack.wLive bits a bs c = (q,bs') → HOL.isPREFIX (misc.append bs.1) (misc.append bs'.1) := by
  intro h
  rw [Aux.isPREFIX_iff]
  have := Aux.M13PartL.wLive_pre bits a bs c
  rwa [h] at this
/- HOL4: ∀ac perf c1 bs r q1 bs'. comp ac perf c1 bs r = (q1,bs') ==> append (FST bs) ≼ append (FST bs') -/
theorem comp_IMP_isPREFIX (ac : asm.asm_config) (perf : Bool) (c1 : wordLang.prog)
    (bs bs' : misc.app_list Nat × Nat) (r : Nat × Nat × Nat) (q1 : stackLang.prog) :
    word_to_stack.comp ac perf c1 bs r = (q1,bs') → HOL.isPREFIX (misc.append bs.1) (misc.append bs'.1) := by
  intro h
  rw [Aux.isPREFIX_iff]
  have := Aux.M13PartL.comp_pre ac perf c1 bs r
  rwa [h] at this
/- HOL4: compile_prog ac perf x y k bs = (prog,fs,bs1) ==> append (FST bs) ≼ append (FST bs1) -/
theorem compile_prog_isPREFIX (ac : asm.asm_config) (perf : Bool) (x : wordLang.prog) (y k : Nat)
    (bs bs1 : misc.app_list Nat × Nat) (prog : stackLang.prog) (fs : Nat) :
    word_to_stack.compile_prog ac perf x y k bs = (prog,fs,bs1) → HOL.isPREFIX (misc.append bs.1) (misc.append bs1.1) := by
  intro h
  rw [Aux.isPREFIX_iff]
  have := Aux.M13PartL.prog_pre ac perf x y k bs
  rwa [h] at this
/- HOL4: ∀code k bs progs1 fs1 bs1. compile_word_to_stack ac perf k code bs = (progs1,fs1,bs1) ==> append (FST bs) ≼ append (FST bs1) -/
theorem compile_word_to_stack_isPREFIX (ac : asm.asm_config) (perf : Bool) (k : Nat)
    (code : List (Nat × Nat × wordLang.prog × metadata)) (bs bs1 : misc.app_list Nat × Nat)
    (progs1 : List (Nat × stackLang.prog × metadata)) (fs : List Nat) :
    word_to_stack.compile_word_to_stack ac perf k code bs = (progs1,fs,bs1) → HOL.isPREFIX (misc.append bs.1) (misc.append bs1.1) := by
  intro h
  rw [Aux.isPREFIX_iff]
  have := Aux.M13PartL.wts_pre ac perf k code bs
  rwa [h] at this
/- HOL4: comp ac perf p bs kf = (q,bs') ⇒ MAP (n2w:num -> α word) (append (FST bs)) ≼ MAP n2w (append (FST bs')) -/
theorem comp_IMP_isPREFIX_words {α : Type} (ac : asm.asm_config) (perf : Bool) (p : wordLang.prog)
    (bs bs' : misc.app_list Nat × Nat) (kf : Nat × Nat × Nat) (q : stackLang.prog) :
    word_to_stack.comp ac perf p bs kf = (q,bs') →
      HOL.isPREFIX (MAP (n2w : Nat → HOL.word α) (misc.append bs.1)) (MAP n2w (misc.append bs'.1)) := by
  intro h
  rw [Aux.isPREFIX_iff]
  have := Aux.M13PartL.comp_pre ac perf p bs kf
  rw [h] at this
  exact this.map _
/- HOL4: compile_word_to_stack ac perf k ps bs = (qs,fs,bs') ⇒ MAP (n2w:num -> α word) (append (FST bs)) ≼ MAP n2w (append (FST bs')) -/
theorem compile_word_to_stack_isPREFIX_words {α : Type} (ac : asm.asm_config) (perf : Bool) (k : Nat)
    (ps : List (Nat × Nat × wordLang.prog × metadata)) (bs bs' : misc.app_list Nat × Nat)
    (qs : List (Nat × stackLang.prog × metadata)) (fs : List Nat) :
    word_to_stack.compile_word_to_stack ac perf k ps bs = (qs,fs,bs') →
      HOL.isPREFIX (MAP (n2w : Nat → HOL.word α) (misc.append bs.1)) (MAP n2w (misc.append bs'.1)) := by
  intro h
  rw [Aux.isPREFIX_iff]
  have := Aux.M13PartL.wts_pre ac perf k ps bs
  rw [h] at this
  exact this.map _
/- HOL4: evaluate (wMoveAux [] kf,s) = (NONE,s) ∧ evaluate (wMoveAux (x::xs) kf,s) = evaluate (Seq (wMoveSingle x kf) (wMoveAux xs kf), s) -/
theorem wMoveAux_thm {α C F : Type} (x : Sum Nat Nat × Sum Nat Nat)
    (xs : List (Sum Nat Nat × Sum Nat Nat)) (kf : Nat × Nat × Nat)
    (s : stackSem.state α C F) :
    stackSem.evaluate (word_to_stack.wMoveAux [] kf,s) = (none,s) ∧
    stackSem.evaluate (word_to_stack.wMoveAux (x :: xs) kf,s) =
      stackSem.evaluate (stackLang.Seq (word_to_stack.wMoveSingle x kf)
        (word_to_stack.wMoveAux xs kf),s) :=
  ⟨Aux.M13PartL.eval_skip s, Aux.M13PartL.moveAux_cons x xs kf s⟩
/- HOL4: state_rel ac k f f' s t lens extra ∧ get_var (2 * x) s = SOME v ∧ x < k ⇒ FLOOKUP t.regs x = SOME v -/
theorem state_rel_get_var_imp {α C F : Type} (ac : asm.asm_config) (k f f' x : Nat)
    (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F)
    (lens : List Nat) (extra : Nat) (v : wordSem.word_loc α) :
    state_rel ac k f f' s t lens extra ∧ wordSem.get_var (2*x) s = some v ∧ x < k →
      HOL.FLOOKUP t.regs x = some v := by
  rintro ⟨h, hv, hx⟩
  unfold state_rel at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
    h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := h
  have := (h39.2 _ _ hv).2
  rwa [show 2 * x / 2 = x by omega, if_pos hx] at this
/- HOL4: state_rel ac k f f' s t lens extra ∧ get_var n s = SOME v ∧ EVEN n /\ (n DIV 2) < k ⇒ get_var (n DIV 2) t = SOME v -/
theorem state_rel_get_var_imp' {α C F : Type} (ac : asm.asm_config) (k f f' n : Nat)
    (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) (lens : List Nat) (extra : Nat) (v : wordSem.word_loc α) :
    state_rel ac k f f' s t lens extra ∧ wordSem.get_var n s = some v ∧ HOL.EVEN n ∧ n / 2 < k →
      stackSem.get_var (n / 2) t = some v := by
  rintro ⟨h, hv, hn, hx⟩
  rw [Aux.EVEN_iff] at hn
  refine state_rel_get_var_imp ac k f f' (n / 2) s t lens extra v ⟨h, ?_, hx⟩
  rwa [show 2 * (n / 2) = n by omega]
/- HOL4: state_rel ac k f f' s t lens 0 ∧ get_var (2 * x) s = SOME v ∧ ¬(x < k) ⇒ (EL (t.stack_space + (f + k - (x + 1))) t.stack = v) -/
theorem state_rel_get_var_imp2 {α C F : Type} (ac : asm.asm_config) (k f f' x : Nat)
    (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) (lens : List Nat) (v : wordSem.word_loc α) :
    state_rel ac k f f' s t lens 0 ∧ wordSem.get_var (2*x) s = some v ∧ ¬ x < k →
      HOL.EL (t.stack_space + (f + k - (x + 1))) t.stack = v := by
  rintro ⟨h, hv, hx⟩
  unfold state_rel at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
    h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := h
  have := (h39.2 _ _ hv).2
  rw [show 2 * x / 2 = x by omega, if_neg hx] at this
  obtain ⟨hl, hx'⟩ := this
  have hf : f = f' + 1 := by
    split at h36
    · omega
    · exact h36
  simp only [misc.LLOOKUP, Aux.oEL_eq] at hl
  rw [Aux.M13PartL.frame_get _ _ _ _ (by omega)] at hl
  apply Aux.M13PartL.el_some
  rw [← hl]
  congr 1
  omega
/- HOL4: (state_rel ac k f f' s (set_var (k+1) v t) lens extra ⇔ state_rel ac k f f' s t lens extra) ∧ (state_rel ac k f f' s (set_var k v t) lens extra ⇔ state_rel ac k f f' s t lens extra) -/
theorem state_rel_set_var_k {α C F : Type} (ac : asm.asm_config) (k f f' : Nat)
    (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) (lens : List Nat) (extra : Nat) (v : wordSem.word_loc α) :
    (state_rel ac k f f' s (stackSem.set_var (k+1) v t) lens extra ↔ state_rel ac k f f' s t lens extra) ∧
    (state_rel ac k f f' s (stackSem.set_var k v t) lens extra ↔ state_rel ac k f f' s t lens extra) := by
  have key : ∀ r, k ≤ r →
      (state_rel ac k f f' s (stackSem.set_var r v t) lens extra ↔ state_rel ac k f f' s t lens extra) := by
    intro r hr
    have hl : ∀ x, x < k → HOL.FLOOKUP (stackSem.set_var r v t).regs x = HOL.FLOOKUP t.regs x := by
      intro x hx
      show HOL.FLOOKUP (HOL.FUPDATE t.regs _) _ = _
      rw [Aux.M13PartL.fl_upd, if_neg (by show ¬ x = r; omega)]
    unfold state_rel
    constructor
    · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
        h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩
      refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
        h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,⟨h39.1,?_⟩,h40⟩
      intro n w hw
      refine ⟨(h39.2 n w hw).1, ?_⟩
      have := (h39.2 n w hw).2
      split
      · rename_i hn
        rw [if_pos hn, hl _ hn] at this
        exact this
      · rename_i hn
        rw [if_neg hn] at this
        exact this
    · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
        h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩
      refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
        h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,⟨h39.1,?_⟩,h40⟩
      intro n w hw
      refine ⟨(h39.2 n w hw).1, ?_⟩
      have := (h39.2 n w hw).2
      split
      · rename_i hn
        rw [if_pos hn] at this
        rw [hl _ hn]
        exact this
      · rename_i hn
        rw [if_neg hn] at this
        exact this
  exact ⟨key _ (by omega), key _ (Nat.le_refl _)⟩
/- HOL4: state_rel ac k f f' s t lens extra ∧ x < k ⇒ state_rel ac k f f' (set_var (2*x) v s) (set_var x v t) lens extra -/
theorem state_rel_set_var {α C F : Type} (ac : asm.asm_config) (k f f' x : Nat)
    (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) (lens : List Nat) (extra : Nat) (v : wordSem.word_loc α) :
    state_rel ac k f f' s t lens extra ∧ x < k →
      state_rel ac k f f' (wordSem.set_var (2*x) v s) (stackSem.set_var x v t) lens extra := by
  rintro ⟨h, hx⟩
  unfold state_rel at h ⊢
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
    h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := h
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
    h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,
    Aux.M3PartA.wf_insert _ _ _ h37,h38,⟨h39.1,?_⟩,h40⟩
  intro n w hw
  have hw' : sptree.lookup n (sptree.insert (2*x) v s.locals) = some w := hw
  rw [Aux.lookup_insert] at hw'
  show _ ∧ if _ then HOL.FLOOKUP (HOL.FUPDATE t.regs (x,v)) (n/2) = some w else _
  rw [Aux.M13PartL.fl_upd]
  by_cases hn : n = 2 * x
  · subst hn
    rw [if_pos rfl] at hw'
    rw [show 2 * x / 2 = x by omega, if_pos hx, if_pos rfl]
    exact ⟨(Aux.EVEN_iff _).2 (by omega), hw'⟩
  · rw [if_neg hn] at hw'
    have := h39.2 n w hw'
    have he := (Aux.EVEN_iff _).1 this.1
    rw [if_neg (show ¬ n / 2 = x by omega)]
    exact this
/- HOL4: state_rel ac k f f' s t lens extra ∧ x < k ∧ y = x * 2 ⇒ state_rel ac k f f' (set_var y v s) (set_var x v t) lens extra -/
theorem state_rel_set_var' {α C F : Type} (ac : asm.asm_config) (k f f' x y : Nat)
    (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) (lens : List Nat) (extra : Nat) (v : wordSem.word_loc α) :
    state_rel ac k f f' s t lens extra ∧ x < k ∧ y = x * 2 →
      state_rel ac k f f' (wordSem.set_var y v s) (stackSem.set_var x v t) lens extra := by
  rintro ⟨h, hx, rfl⟩
  rw [Nat.mul_comm]
  exact state_rel_set_var ac k f f' x s t lens extra v ⟨h, hx⟩
/- HOL4: state_rel ac k f f' s t lens 0 ∧ ¬(x < k) ∧ x < f' + k ∧ st = t.stack ∧ sp = t.stack_space ⇒ state_rel ac k f f' (set_var (2*x) v s) (t with stack := LUPDATE v (sp + (f + k − (x + 1))) st) lens 0 -/
theorem state_rel_set_var2 {α C F : Type} (ac : asm.asm_config) (k f f' x sp : Nat)
    (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) (lens : List Nat) (v : wordSem.word_loc α) (st : List (wordSem.word_loc α)) :
    state_rel ac k f f' s t lens 0 ∧ ¬ x < k ∧ x < f' + k ∧ st = t.stack ∧ sp = t.stack_space →
      state_rel ac k f f' (wordSem.set_var (2*x) v s) {t with stack := HOL.LUPDATE v (sp + (f + k - (x + 1))) st} lens 0 := by
  rintro ⟨h, hx, hx', rfl, rfl⟩
  rw [Aux.LUPDATE_eq]
  unfold state_rel at h ⊢
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
    h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := h
  have hf : f = f' + 1 := by
    split at h36
    · omega
    · exact h36
  have hsl : (t.stack.set (t.stack_space + (f + k - (x + 1))) v).length = t.stack.length :=
    List.length_set ..
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
    h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,by rw [hsl]; exact h34,
    by rw [hsl]; exact h35,h36,
    Aux.M3PartA.wf_insert _ _ _ h37,?_,⟨?_,?_⟩,h40⟩
  · unfold stack_size_rel at h38 ⊢
    dsimp only
    rw [hsl]
    exact h38
  · dsimp only
    rw [hsl, List.drop_drop, List.drop_set_of_lt (by omega), ← List.drop_drop]
    exact h39.1
  · intro n w hw
    have hw' : sptree.lookup n (sptree.insert (2*x) v s.locals) = some w := hw
    rw [Aux.lookup_insert] at hw'
    simp only [misc.LLOOKUP, Aux.oEL_eq] at h39 ⊢
    by_cases hn : n = 2 * x
    · subst hn
      rw [if_pos rfl] at hw'
      rw [show 2 * x / 2 = x by omega, if_neg hx]
      refine ⟨(Aux.EVEN_iff _).2 (by omega), ?_, by omega⟩
      rw [Aux.M13PartL.frame_get _ _ _ _ (by omega),
        show t.stack_space + 0 + (f - 1 - (x - k)) = t.stack_space + (f + k - (x + 1)) by omega,
        List.getElem?_set_self (by omega)]
      exact hw'
    · rw [if_neg hn] at hw'
      have := h39.2 n w hw'
      have he := (Aux.EVEN_iff _).1 this.1
      refine ⟨this.1, ?_⟩
      have := this.2
      split
      · rename_i hc
        rw [if_pos hc] at this
        exact this
      · rename_i hc
        rw [if_neg hc] at this
        refine ⟨?_, this.2⟩
        have h' := this.1
        rw [Aux.M13PartL.frame_get _ _ _ _ (by omega)] at h' ⊢
        rw [List.getElem?_set_ne (by omega)]
        exact h'
/- HOL4: state_rel ac k f f' s t lens 0 ∧ (case x of NONE => get_var (k+1) t = SOME v | SOME x => get_var (x * 2) s = SOME v ) ∧ (case y of SOME x => x < f' + k | _ => T) ⇒ ∃t'. evaluate (wMoveSingle (format_var k y,format_var k x) (k,f,f'), t) = (NONE,t') ∧ state_rel ac k f f' (case y of NONE => s | SOME y => set_var (y*2) v s) t' lens 0 ∧ (y = NONE ⇒ get_var (k+1) t' = SOME v) ∧ (y ≠ NONE ⇒ get_var (k+1) t' = get_var (k+1) t) /\ LENGTH t'.stack = LENGTH t.stack /\ t'.stack_space = t.stack_space -/
theorem wMoveSingle_thm {α C F : Type} (x y : Option Nat) (v : wordSem.word_loc α)
    (ac : asm.asm_config) (k f f' : Nat) (s : wordSem.state α (Nat × C) F)
    (t : stackSem.state α C F) (lens : List Nat) :
    state_rel ac k f f' s t lens 0 ∧
    (match x with
     | none => stackSem.get_var (k+1) t = some v
     | some x => wordSem.get_var (x*2) s = some v) ∧
    (match y with | some x => x < f' + k | none => True) →
      ∃ t',
        stackSem.evaluate
            (word_to_stack.wMoveSingle
              (word_to_stack.format_var k y, word_to_stack.format_var k x) (k,f,f'),t) = (none,t') ∧
        state_rel ac k f f'
          (match y with | none => s | some y => wordSem.set_var (y*2) v s) t' lens 0 ∧
        (y = none → stackSem.get_var (k+1) t' = some v) ∧
        (y ≠ none → stackSem.get_var (k+1) t' = stackSem.get_var (k+1) t) ∧
        t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space := by
  rintro ⟨h, hx, hy⟩
  have facts : t.use_stack = true ∧ t.stack_space + f ≤ t.stack.length ∧
      (if f' = 0 then f = 0 else f = f' + 1) ∧
      ∀ n w, sptree.lookup n s.locals = some w → ¬ n / 2 < k → n / 2 < k + f' := by
    unfold state_rel at h
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
      h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := h
    refine ⟨h5, h34, h36, ?_⟩
    intro n w hn hk
    have := (h39.2 n w hn).2
    rw [if_neg hk] at this
    exact this.2
  obtain ⟨hus, hsp, hff, hlt⟩ := facts
  have hsum : ∀ z, ¬ z < k → z < f' + k → f = f' + 1 := by
    intro z h1 h2
    split at hff
    · omega
    · exact hff
  -- storing to a stack slot
  have store : ∀ (r z : Nat) (t0 : stackSem.state α C F), state_rel ac k f f' s t0 lens 0 →
      t0.use_stack = true → t0.stack = t.stack → t0.stack_space = t.stack_space →
      ¬ z < k → z < f' + k → stackSem.get_var r t0 = some v →
      ∃ t', stackSem.evaluate (stackLang.prog.StackStore r (f - 1 - (z - k)),t0) = (none,t') ∧
        state_rel ac k f f' (wordSem.set_var (z*2) v s) t' lens 0 ∧ t'.regs = t0.regs ∧
        t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space ∧ t'.clock = t0.clock := by
    intro r z t0 h0 hu hs1 hs2 hz hz' hg
    have hf := hsum z hz hz'
    refine ⟨_, Aux.M13PartL.eval_store hu (by rw [hs1, hs2]; omega) hg, ?_, rfl, ?_, hs2, rfl⟩
    · have := state_rel_set_var2 ac k f f' z t0.stack_space s t0 lens v t0.stack ⟨h0, hz, hz', rfl, rfl⟩
      rw [Aux.LUPDATE_eq, show f + k - (z + 1) = f - 1 - (z - k) by omega, Nat.mul_comm] at this
      exact this
    · show (t0.stack.set _ _).length = _
      rw [List.length_set, hs1]
  -- loading from a stack slot
  have load : ∀ (r z : Nat), wordSem.get_var (z*2) s = some v → ¬ z < k →
      stackSem.evaluate (stackLang.prog.StackLoad r (f - 1 - (z - k)),t) =
        (none,stackSem.set_var r v t) := by
    intro r z hg hz
    have h1 := hlt _ _ hg
    rw [show z * 2 / 2 = z by omega] at h1
    have hf := hsum z hz (by have := h1 hz; omega)
    have hz' := h1 hz
    rw [Aux.M13PartL.eval_load hus (by omega)]
    have := state_rel_get_var_imp2 ac k f f' z s t lens v ⟨h, by rwa [Nat.mul_comm], hz⟩
    rw [show f + k - (z + 1) = f - 1 - (z - k) by omega] at this
    rw [this]
  -- the source in a register
  have src : ∀ z, wordSem.get_var (z*2) s = some v → z < k → stackSem.get_var z t = some v := by
    intro z hg hz
    exact state_rel_get_var_imp ac k f f' z s t lens 0 v ⟨h, by rwa [Nat.mul_comm], hz⟩
  have hself : ∀ r, stackSem.get_var r (stackSem.set_var r v t) = some v := by
    intro r
    show HOL.FLOOKUP (HOL.FUPDATE t.regs _) _ = _
    rw [Aux.M13PartL.fl_upd, if_pos rfl]
  have hother : ∀ r r', r ≠ r' → stackSem.get_var r' (stackSem.set_var r v t) = stackSem.get_var r' t := by
    intro r r' hr
    show HOL.FLOOKUP (HOL.FUPDATE t.regs _) _ = _
    rw [Aux.M13PartL.fl_upd, if_neg (Ne.symm hr)]
    rfl
  -- writing a register
  have reg : ∀ p, stackSem.evaluate (p,t) = (none,stackSem.set_var (k+1) v t) → y = none →
      ∃ t', stackSem.evaluate (p,t) = (none,t') ∧
        state_rel ac k f f' (match y with | none => s | some y => wordSem.set_var (y*2) v s) t' lens 0 ∧
        (y = none → stackSem.get_var (k+1) t' = some v) ∧
        (y ≠ none → stackSem.get_var (k+1) t' = stackSem.get_var (k+1) t) ∧
        t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space := by
    intro p hp hy0
    subst hy0
    exact ⟨_, hp, (state_rel_set_var_k ac k f f' s t lens 0 v).1.2 h, fun _ => hself _,
      fun h => absurd rfl h, rfl, rfl⟩
  have reg2 : ∀ p z, stackSem.evaluate (p,t) = (none,stackSem.set_var z v t) → y = some z → z < k →
      ∃ t', stackSem.evaluate (p,t) = (none,t') ∧
        state_rel ac k f f' (match y with | none => s | some y => wordSem.set_var (y*2) v s) t' lens 0 ∧
        (y = none → stackSem.get_var (k+1) t' = some v) ∧
        (y ≠ none → stackSem.get_var (k+1) t' = stackSem.get_var (k+1) t) ∧
        t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space := by
    intro p z hp hy0 hz
    subst hy0
    exact ⟨_, hp, state_rel_set_var' ac k f f' z _ s t lens 0 v ⟨h, hz, rfl⟩, fun h => by simp at h,
      fun _ => hother _ _ (by omega), rfl, rfl⟩
  cases y with
  | none =>
    cases x with
    | none => exact reg _ (Aux.M13PartL.eval_mv hx) rfl
    | some x =>
      by_cases hxk : x < k
      · rw [show word_to_stack.format_var k (some x) = .inl x from if_pos hxk]
        exact reg _ (Aux.M13PartL.eval_mv (src x hx hxk)) rfl
      · rw [show word_to_stack.format_var k (some x) = .inr x from if_neg hxk]
        exact reg _ (load _ _ hx hxk) rfl
  | some y =>
    by_cases hyk : y < k
    · simp only [word_to_stack.format_var, if_pos hyk]
      cases x with
      | none => exact reg2 _ y (Aux.M13PartL.eval_mv hx) rfl hyk
      | some x =>
        by_cases hxk : x < k
        · simp only [if_pos hxk]
          exact reg2 _ y (Aux.M13PartL.eval_mv (src x hx hxk)) rfl hyk
        · simp only [if_neg hxk]
          exact reg2 _ y (load _ _ hx hxk) rfl hyk
    · simp only [word_to_stack.format_var, if_neg hyk]
      cases x with
      | none =>
        obtain ⟨t', h1, h2, h3, h4, h5, _⟩ := store (k+1) y t h hus rfl rfl hyk hy hx
        exact ⟨t', h1, h2, fun h => by simp at h, fun _ => by unfold stackSem.get_var; rw [h3], h4, h5⟩
      | some x =>
        by_cases hxk : x < k
        · simp only [if_pos hxk]
          obtain ⟨t', h1, h2, h3, h4, h5, _⟩ := store x y t h hus rfl rfl hyk hy (src x hx hxk)
          exact ⟨t', h1, h2, fun h => by simp at h, fun _ => by unfold stackSem.get_var; rw [h3], h4, h5⟩
        · simp only [if_neg hxk]
          obtain ⟨t', h1, h2, h3, h4, h5, _⟩ := store k y (stackSem.set_var k v t)
            ((state_rel_set_var_k ac k f f' s t lens 0 v).2.2 h) hus rfl rfl hyk hy (hself k)
          refine ⟨t', ?_, h2, fun h => by simp at h, fun _ => ?_, h4, h5⟩
          · simp only [word_to_stack.wMoveSingle]
            rw [Aux.M13PartL.eval_seq (load k x hx hxk) (Nat.le_refl _)]
            exact h1
          · unfold stackSem.get_var
            rw [h3]
            exact hother _ _ (by omega)
/- HOL4: ∀ls s. IS_SOME (wordSem$get_vars ls s) ⇒ IS_SOME (get_vars ls (set_var k v s)) -/
theorem IS_SOME_get_vars_set_var {α C F : Type} (ls : List Nat) (s : wordSem.state α C F) (k : Nat) (v : wordSem.word_loc α) :
    HOL.IS_SOME (wordSem.get_vars ls s) → HOL.IS_SOME (wordSem.get_vars ls (wordSem.set_var k v s)) := by
  induction ls with
  | nil => exact fun h => h
  | cons x xs ih =>
    intro h
    have hg : wordSem.get_var x (wordSem.set_var k v s) = if x = k then some v else wordSem.get_var x s :=
      Aux.lookup_insert ..
    simp only [wordSem.get_vars] at h ⊢
    rw [hg]
    cases h1 : wordSem.get_var x s with
    | none => simp [h1, HOL.IS_SOME] at h
    | some a =>
      cases h2 : wordSem.get_vars xs s with
      | none => simp [h1, h2, HOL.IS_SOME] at h
      | some b =>
        have := ih (by rw [h2]; simp [HOL.IS_SOME])
        cases h3 : wordSem.get_vars xs (wordSem.set_var k v s) with
        | none => rw [h3] at this; simp [HOL.IS_SOME] at this
        | some c => by_cases hx : x = k <;> simp [hx, HOL.IS_SOME]
/- HOL4: ∀xs s. IS_SOME (wordSem$get_vars xs s) ⇔ EVERY (λx. IS_SOME (get_var x s)) xs -/
theorem IS_SOME_get_vars_EVERY {α C F : Type} (xs : List Nat) (s : wordSem.state α C F) :
    HOL.IS_SOME (wordSem.get_vars xs s) ↔ EVERY (fun x => HOL.IS_SOME (wordSem.get_var x s)) xs := by
  induction xs with
  | nil => simp [wordSem.get_vars, HOL.IS_SOME, HOL.EVERY]
  | cons x xs ih =>
      cases h1 : wordSem.get_var x s <;> cases h2 : wordSem.get_vars xs s <;>
        simp_all [wordSem.get_vars, HOL.IS_SOME, HOL.EVERY, ih]
/- HOL4: EQT_ELIM(SIMP_CONV(srw_ss())[state_component_equality]``s with locals := s.locals = (s:('a,'b,'c) wordSem$state)``) -/
theorem with_same_locals {α C F : Type} (s : wordSem.state α C F) :
    {s with locals := s.locals} = s := by cases s <;> rfl
/- HOL4: ∀ms s t r. state_rel ac k f f' s t lens 0 ∧ (∀i v. r (SOME i) = SOME v ⇔ get_var (2*i) s = SOME v) ∧ (∀v. r NONE = SOME v ⇒ get_var (k+1) t = SOME v) ∧ IS_SOME (get_vars (MAP ($* 2 o THE) (FILTER IS_SOME (MAP SND ms))) s) ∧ (case find_index NONE (MAP SND ms) 0 of | NONE => T | SOME i => case find_index NONE (MAP FST ms) 0 of | NONE => IS_SOME (r NONE) | SOME j => i ≤ j ⇒ IS_SOME (r NONE)) ∧ EVERY (λ(x,y). ∀a. (x = SOME a ∨ y = SOME a) ⇒ a < f' + k) ms ∧ ALL_DISTINCT (FILTER IS_SOME (MAP FST ms)) ⇒ ∃t'. evaluate (wMoveAux (MAP (format_var k ## format_var k) ms) (k,f,f'),t) = (NONE,t') ∧ state_rel ac k f f' (set_vars (MAP ($* 2 o THE) (FILTER IS_SOME (MAP FST (REVERSE ms)))) (MAP THE (MAP (seqsem ms r) (FILTER IS_SOME (MAP FST (REVERSE ms))))) s) t' lens 0 /\ LENGTH t'.stack = LENGTH t.stack /\ t'.stack_space = t.stack_space -/
theorem evaluate_wMoveAux_seqsem {α C F : Type} (ms : List (Option Nat × Option Nat))
    (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) (r : Option Nat → Option (wordSem.word_loc α))
    (ac : asm.asm_config) (k f f' : Nat) (lens : List Nat) :
    state_rel ac k f f' s t lens 0 ∧
    (∀ i v, r (some i) = some v ↔ wordSem.get_var (2*i) s = some v) ∧
    (∀ v, r none = some v → stackSem.get_var (k+1) t = some v) ∧
    HOL.IS_SOME (wordSem.get_vars
      (MAP (fun x => 2 * HOL.THE x)
        (FILTER HOL.IS_SOME (MAP Prod.snd ms))) s) ∧
    (match misc.find_index none (MAP Prod.snd ms) 0 with
     | none => True
     | some i =>
       match misc.find_index none (MAP Prod.fst ms) 0 with
       | none => HOL.IS_SOME (r none)
       | some j => i ≤ j → HOL.IS_SOME (r none)) ∧
    EVERY (fun p => ∀ a, (p.1 = some a ∨ p.2 = some a) → a < f' + k) ms ∧
    HOL.ALL_DISTINCT (FILTER HOL.IS_SOME (MAP Prod.fst ms)) →
      ∃ t', stackSem.evaluate (word_to_stack.wMoveAux (MAP (fun p => (word_to_stack.format_var k p.1, word_to_stack.format_var k p.2)) ms) (k,f,f'),t) = (none,t') ∧
        state_rel ac k f f'
          (wordSem.set_vars
            (MAP (fun x => 2 * HOL.THE x)
              (FILTER HOL.IS_SOME (MAP Prod.fst (REVERSE ms))))
            (MAP HOL.THE
              (MAP (parmove.seqsem ms r)
                (FILTER HOL.IS_SOME (MAP Prod.fst (REVERSE ms))))) s)
          t' lens 0 ∧
        t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space := by
  induction ms generalizing s t r with
  | nil =>
    rintro ⟨h, _⟩
    exact ⟨t, (wMoveAux_thm (.inl 0,.inl 0) [] (k,f,f') t).1, h, rfl, rfl⟩
  | cons m ms ih =>
    obtain ⟨d, z⟩ := m
    rintro ⟨h, hr, hrn, hgs, hfi, hb, hd⟩
    rw [Aux.EVERY_iff] at hb
    have hbm := hb _ (List.mem_cons_self ..)
    -- the value moved
    have hv : ∃ v, r z = some v := by
      cases z with
      | none =>
        have : HOL.IS_SOME (r none) := by
          simp only [List.map_cons, misc.find_index, if_true] at hfi
          split at hfi
          · exact hfi
          · exact hfi (Nat.zero_le _)
        cases hz : r none with
        | none => rw [hz] at this; exact this.elim
        | some v => exact ⟨v, rfl⟩
      | some i =>
        simp only [List.map_cons, FILTER, HOL.IS_SOME, if_true, HOL.THE, wordSem.get_vars] at hgs
        cases hz : wordSem.get_var (2 * i) s with
        | none => simp [hz] at hgs
        | some v => exact ⟨v, (hr i v).2 hz⟩
    obtain ⟨v, hv⟩ := hv
    have hgs' : HOL.IS_SOME (wordSem.get_vars (MAP (fun x => 2 * HOL.THE x)
        (FILTER HOL.IS_SOME (MAP Prod.snd ms))) s) := by
      cases z with
      | none => simpa only [List.map_cons, FILTER, HOL.IS_SOME, if_false] using hgs
      | some i =>
        simp only [List.map_cons, FILTER, HOL.IS_SOME, if_true, wordSem.get_vars] at hgs
        cases hz : wordSem.get_vars (MAP (fun x => 2 * HOL.THE x)
          (FILTER HOL.IS_SOME (MAP Prod.snd ms))) s with
        | none =>
          rw [hz] at hgs
          cases hq : wordSem.get_var (2 * HOL.THE (some i)) s <;>
            (rw [hq] at hgs; exact (hgs : False).elim)
        | some v => trivial
    obtain ⟨t1, e1, h1, g1, g2, l1, l2⟩ := wMoveSingle_thm z d v ac k f f' s t lens ⟨h, by
      cases z with
      | none => exact hrn v hv
      | some i =>
        show wordSem.get_var (i * 2) s = some v
        rw [Nat.mul_comm]
        exact (hr i v).1 hv, by
      cases d with
      | none => trivial
      | some a => exact hbm a (.inl rfl)⟩
    have hd' : HOL.ALL_DISTINCT (FILTER HOL.IS_SOME (MAP Prod.fst ms)) := by
      rw [Aux.ALL_DISTINCT_iff] at hd ⊢
      cases d with
      | none => simpa only [List.map_cons, FILTER, HOL.IS_SOME, if_false] using hd
      | some a =>
        simp only [List.map_cons, FILTER, HOL.IS_SOME, if_true, List.nodup_cons] at hd
        exact hd.2
    have hget : ∀ a i, wordSem.get_var (2*i) (wordSem.set_var (a*2) v s) =
        if i = a then some v else wordSem.get_var (2*i) s := by
      intro a i
      show sptree.lookup _ (sptree.insert _ _ _) = _
      rw [Aux.lookup_insert]
      by_cases hia : i = a
      · rw [if_pos hia, if_pos (by omega)]
      · rw [if_neg hia, if_neg (by omega)]; rfl
    obtain ⟨t2, e2, h2, l3, l4⟩ := ih
      (match (generalizing := false) (d : Option Nat) with | none => s | some y => wordSem.set_var (y*2) v s) t1
      (UPDATE d (r z) r) ⟨h1, by
        intro i w
        cases d with
        | none => simpa [UPDATE] using hr i w
        | some a =>
          dsimp only
          rw [hget]
          unfold UPDATE
          by_cases hia : i = a
          · subst hia; rw [if_pos rfl, if_pos rfl, hv]
          · rw [if_neg (by intro hc; exact hia (Option.some.inj hc).symm), if_neg hia]
            exact hr i w, by
        intro w hw
        cases d with
        | none =>
          rw [g1 rfl, ← hv]
          simpa [UPDATE] using hw
        | some a =>
          rw [g2 (by simp)]
          exact hrn w (by simpa [UPDATE] using hw), by
        cases d with
        | none => exact hgs'
        | some a => exact IS_SOME_get_vars_set_var _ _ _ _ hgs', by
        cases d with
        | none =>
          have : HOL.IS_SOME (UPDATE none (r z) r none) := by
            simp [UPDATE, hv, HOL.IS_SOME]
          split
          · trivial
          · split
            · exact this
            · exact fun _ => this
        | some a =>
          have hu : UPDATE (some a) (r z) r none = r none := by simp [UPDATE]
          rw [hu]
          cases z with
          | none =>
            have : HOL.IS_SOME (r none) := by rw [hv]; trivial
            split
            · trivial
            · split
              · exact this
              · exact fun _ => this
          | some i =>
            simp only [List.map_cons, misc.find_index, reduceCtorEq, if_false,
              Aux.M13PartL.find_index_shift] at hfi
            cases hi : misc.find_index none (MAP Prod.snd ms) 0 with
            | none => trivial
            | some i0 =>
              cases hj : misc.find_index none (MAP Prod.fst ms) 0 with
              | none => simpa only [hi, hj, Option.map] using hfi
              | some j0 =>
                simp only [hi, hj, Option.map] at hfi
                exact fun hle => hfi (by omega), by
        rw [Aux.EVERY_iff]
        exact fun x hx => hb x (List.mem_cons_of_mem _ hx), hd'⟩
    refine ⟨t2, ?_, ?_, l3.trans l1, l4.trans l2⟩
    · simp only [List.map_cons]
      rw [(wMoveAux_thm _ _ _ _).2]
      have hck : t1.clock ≤ t.clock := by
        have a1 : s.clock = t.clock := by unfold state_rel at h; exact h.1
        have a2 : (match (generalizing := false) (d : Option Nat) with | none => s | some y => wordSem.set_var (y*2) v s).clock =
          t1.clock := by unfold state_rel at h1; exact h1.1
        have a3 : (match (generalizing := false) (d : Option Nat) with | none => s | some y => wordSem.set_var (y*2) v s).clock =
          s.clock := by cases d <;> rfl
        omega
      rw [Aux.M13PartL.eval_seq e1 hck]
      exact e2
    · have hrev : MAP Prod.fst (REVERSE ((d,z) :: ms)) = MAP Prod.fst (REVERSE ms) ++ [d] := by simp
      rw [hrev, Aux.M13PartL.filter_append]
      have hsq : parmove.seqsem ((d,z) :: ms) r = parmove.seqsem ms (UPDATE d (r z) r) := rfl
      rw [hsq]
      cases d with
      | none =>
        simp only [FILTER, HOL.IS_SOME, if_false, List.append_nil]
        exact h2
      | some a =>
        have hu : parmove.seqsem ms (UPDATE (some a) (r z) r) (some a) = some v := by
          rw [Aux.M13PartL.seqsem_untouched]
          · simp [UPDATE, hv]
          · rw [Aux.ALL_DISTINCT_iff] at hd
            simp only [List.map_cons, FILTER, HOL.IS_SOME, if_true, List.nodup_cons] at hd
            intro hc
            apply hd.1
            rw [Aux.FILTER_eq, List.mem_filter]
            exact ⟨hc, by simp [HOL.IS_SOME]⟩
        simp only [FILTER, HOL.IS_SOME, if_true, List.map_append, List.map_cons, List.map_nil, hu]
        unfold wordSem.set_vars
        rw [Aux.M13PartL.alist_insert_snoc _ _ _ _ _ (by simp), show 2 * HOL.THE (some a) = a * 2 from Nat.mul_comm ..]
        exact h2
/- HOL4: s.use_stack /\ s.stack_space <= LENGTH s.stack ==> evaluate (SeqStackFree n p,s) = evaluate (Seq (StackFree n) p,s) -/
theorem evaluate_SeqStackFree {α C F : Type} (s : stackSem.state α C F) (n : Nat) (p : stackLang.prog) :
    s.use_stack = true ∧ s.stack_space ≤ s.stack.length →
      stackSem.evaluate (word_to_stack.SeqStackFree n p,s) = stackSem.evaluate (stackLang.Seq (.StackFree n) p,s) :=
  fun h => Aux.M13PartL.eval_seqStackFree s n p h.1 h.2
/- HOL4: ∀ls z. get_vars ls st = SOME z ⇒ let lookups = MAP (\x. lookup x st.locals) ls in EVERY IS_SOME lookups ∧ z = MAP THE lookups -/
theorem get_vars_eq {α C F : Type} (ls : List Nat) (z : List (wordSem.word_loc α))
    (st : wordSem.state α C F) :
    wordSem.get_vars ls st = some z →
      let lookups := MAP (fun x => sptree.lookup x st.locals) ls
      HOL.EVERY HOL.IS_SOME lookups ∧ z = MAP HOL.THE lookups := by
  induction ls generalizing z with
  | nil => simp [wordSem.get_vars, HOL.EVERY]
  | cons v vs ih =>
      simp only [wordSem.get_vars, wordSem.get_var]
      cases h1 : sptree.lookup v st.locals <;>
        cases h2 : wordSem.get_vars vs st <;> simp_all [HOL.EVERY, HOL.IS_SOME, HOL.THE]
/- HOL4: args' ≠ [] ⇒ LAST (add_ret_loc ret args') = LAST args' -/
theorem LAST_add_ret_loc {α β γ δ : Type} (ret : Option (β × γ × δ × Nat × Nat))
    (args' : List (wordSem.word_loc α)) :
    args' ≠ [] → HOL.LAST (wordSem.add_ret_loc ret args') = HOL.LAST args' := by
  cases ret <;> cases args' with
  | nil => simp
  | cons h t => simp [wordSem.add_ret_loc, HOL.LAST]
/- HOL4: ¬bad_dest_args dest args /\ state_rel ac k f f' (s:('a,num # 'c,'ffi) state) t lens 0 /\ call_dest dest args (k,f,f') = (q0,dest') /\ get_vars args s = SOME args' ==> ?t4:('a,'c,'ffi) stackSem$state. evaluate (q0,t) = (NONE,t4) /\ state_rel ac k f f' s t4 lens 0 /\ LENGTH t4.stack = LENGTH t.stack /\ t4.stack_space = t.stack_space /\ !real_args prog ssize. find_code dest (add_ret_loc (ret:(num list # (cutsets) # wordLang$prog#num#num)option) args':'a word_loc list) s.code s.stack_size = SOME (real_args,prog,ssize) ==> ?bs i bs2 i2 fs stack_prog. compile_prog ac F prog (LENGTH real_args) k (bs,i) = (stack_prog,fs,(bs2,i2)) ∧ LENGTH (append bs) ≤ i ∧ i - LENGTH (append bs) ≤ LENGTH t.bitmaps /\ isPREFIX (MAP n2w (append bs2)) (DROP (i - LENGTH (append bs)) t.bitmaps) ∧ the fs ssize = fs ∧ find_code dest' t4.regs t4.code = SOME stack_prog -/
theorem call_dest_lemma {α C F : Type}
    (ac : asm.asm_config) (k f f' : Nat) (dest : Option Nat) (args : List Nat)
    (ret : Option (List Nat × wordLang.cutsets × wordLang.prog × Nat × Nat))
    (q0 : stackLang.prog) (dest' : Sum Nat Nat)
    (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F)
    (lens : List Nat) (args' : List (wordSem.word_loc α)) :
    ¬ wordSem.bad_dest_args dest args ∧ state_rel ac k f f' s t lens 0 ∧
    word_to_stack.call_dest dest args (k,f,f') = (q0,dest') ∧
    wordSem.get_vars args s = some args' →
      ∃ t4,
        stackSem.evaluate (q0,t) = (none,t4) ∧
        state_rel ac k f f' s t4 lens 0 ∧
        t4.stack.length = t.stack.length ∧ t4.stack_space = t.stack_space ∧
        ∀ real_args prog ssize,
          wordSem.find_code dest (wordSem.add_ret_loc ret args') s.code s.stack_size =
            some (real_args,prog,ssize) →
          ∃ bs i bs2 i2 fs stack_prog,
            word_to_stack.compile_prog ac false prog real_args.length k (bs,i) =
              (stack_prog,fs,(bs2,i2)) ∧
            (misc.append bs).length ≤ i ∧ i - (misc.append bs).length ≤ t.bitmaps.length ∧
            HOL.isPREFIX (MAP (HOL.n2w : Nat → HOL.word α) (misc.append bs2))
              (DROP (i - (misc.append bs).length) t.bitmaps) ∧
            ssize.getD fs = fs ∧
              stackSem.find_code (α := α) (β := Nat) (γ := stackLang.prog) (δ := metadata)
                dest' t4.regs t4.code = some stack_prog := by
  rintro ⟨hbad, h, hcd, hga⟩
  have hsr := h
  unfold state_rel at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
    h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := h
  -- what the code relation gives for a looked-up program
  have code : ∀ p arity prog md, sptree.lookup p s.code = some (arity,prog,md) →
      ∃ bs i bs2 i2 fs stack_prog,
        word_to_stack.compile_prog ac false prog arity k (bs,i) = (stack_prog,fs,(bs2,i2)) ∧
        (misc.append bs).length ≤ i ∧ i - (misc.append bs).length ≤ t.bitmaps.length ∧
        HOL.isPREFIX (MAP (HOL.n2w : Nat → HOL.word α) (misc.append bs2))
          (DROP (i - (misc.append bs).length) t.bitmaps) ∧
        (sptree.lookup p s.stack_size).getD fs = fs ∧
        (sptree.lookup p t.code).map Prod.fst = some stack_prog := by
    intro p arity prog md hp
    obtain ⟨_, _, bs, i, bs2, i2, fs, sp, a1, a2, a3, a4, ⟨md', a5⟩, a6⟩ := h25 p prog arity md hp
    exact ⟨bs, i, bs2, i2, fs, sp, a1, a2, a3, a4, a6, by rw [a5]; rfl⟩
  cases dest with
  | some p =>
    cases hcd
    refine ⟨t, Aux.M13PartL.eval_skip t, hsr, rfl, rfl, ?_⟩
    intro real_args prog ssize hf
    unfold wordSem.find_code at hf
    cases hp : sptree.lookup p s.code with
    | none => simp [hp] at hf
    | some q =>
      obtain ⟨arity, prog', md⟩ := q
      simp only [hp] at hf
      split at hf
      · rename_i hlen
        cases hf
        rw [hlen]
        exact code p arity _ md hp
      · cases hf
  | none =>
    have hne : args ≠ [] := fun he => hbad ⟨rfl, he⟩
    cases hl : args.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 hl) hne
    | some x =>
    obtain ⟨v, hv, hlast⟩ := Aux.M13PartL.get_vars_last s args args' x hga hl
    -- the code found through the register `r`
    have fin : ∀ (r : Nat) (t4 : stackSem.state α C F), HOL.FLOOKUP t4.regs r = some v → t4.code = t.code →
        ∀ real_args prog ssize,
          wordSem.find_code none (wordSem.add_ret_loc ret args') s.code s.stack_size =
            some (real_args,prog,ssize) →
          ∃ bs i bs2 i2 fs stack_prog,
            word_to_stack.compile_prog ac false prog real_args.length k (bs,i) =
              (stack_prog,fs,(bs2,i2)) ∧
            (misc.append bs).length ≤ i ∧ i - (misc.append bs).length ≤ t.bitmaps.length ∧
            HOL.isPREFIX (MAP (HOL.n2w : Nat → HOL.word α) (misc.append bs2))
              (DROP (i - (misc.append bs).length) t.bitmaps) ∧
            ssize.getD fs = fs ∧
              stackSem.find_code (α := α) (β := Nat) (γ := stackLang.prog) (δ := metadata)
                (.inr r) t4.regs t4.code = some stack_prog := by
      intro r t4 hr hcode real_args prog ssize hf
      have hlast' : (wordSem.add_ret_loc ret args').getLast? = some v := by
        rcases ret with _ | ⟨a, b, c, l1, l2⟩
        · exact hlast
        · simp only [wordSem.add_ret_loc]
          rw [List.getLast?_cons, hlast]
          rfl
      unfold wordSem.find_code at hf
      dsimp only at hf
      split at hf
      · cases hf
      rw [hlast'] at hf
      split at hf
      · rename_i loc hvl
        cases hvl
        cases hp : sptree.lookup loc s.code with
        | none => simp [hp] at hf
        | some q =>
          obtain ⟨arity, prog', md⟩ := q
          simp only [hp] at hf
          split at hf
          · rename_i hlen
            cases hf
            rw [Aux.M13PartL.front_length, hlen, Nat.add_sub_cancel]
            obtain ⟨bs, i, bs2, i2, fs, sp, a1, a2, a3, a4, a5, a6⟩ := code loc arity _ md hp
            refine ⟨bs, i, bs2, i2, fs, sp, a1, a2, a3, a4, a5, ?_⟩
            unfold stackSem.find_code
            dsimp only
            rw [hr, hcode]
            exact a6
          · cases hf
      · cases hf
    have hev := (Aux.EVEN_iff _).1 (h39.2 x v hv).1
    unfold word_to_stack.call_dest at hcd
    dsimp only at hcd
    rw [hl] at hcd
    unfold word_to_stack.wReg2 at hcd
    dsimp only at hcd
    by_cases hx : x / 2 < k
    · rw [if_pos hx] at hcd
      cases hcd
      refine ⟨t, Aux.M13PartL.eval_skip t, hsr, rfl, rfl, ?_⟩
      exact fin _ t (state_rel_get_var_imp' ac k f f' x s t lens 0 v
        ⟨hsr, hv, (Aux.EVEN_iff _).2 hev, hx⟩) rfl
    · rw [if_neg hx] at hcd
      cases hcd
      have hb := (h39.2 x v hv).2
      rw [if_neg hx] at hb
      have hb := hb.2
      have hf : f = f' + 1 := by
        split at h36
        · omega
        · exact h36
      have hel := state_rel_get_var_imp2 ac k f f' (x/2) s t lens v
        ⟨hsr, by rwa [show 2 * (x / 2) = x by omega], hx⟩
      rw [show f + k - (x / 2 + 1) = f - 1 - (x / 2 - k) by omega] at hel
      refine ⟨stackSem.set_var (k+1) v t, ?_, (state_rel_set_var_k ac k f f' s t lens 0 v).1.2 hsr,
        rfl, rfl, ?_⟩
      · simp only [word_to_stack.wStackLoad]
        rw [Aux.M13PartL.eval_seq (Aux.M13PartL.eval_load h5 (by omega)) (Nat.le_refl _), hel,
          Aux.M13PartL.eval_skip]
      · apply fin (k+1) (stackSem.set_var (k+1) v t) _ rfl
        show HOL.FLOOKUP (HOL.FUPDATE t.regs _) _ = _
        rw [Aux.M13PartL.fl_upd, if_pos rfl]
/- HOL4: good_dimindex (:'a) ==> compile_result x ≠ Halt (Word (2w:'a word)) -/
theorem compile_result_NOT_2 {α : Type} (x : wordSem.result α) :
    misc.good_dimindex α → compile_result x ≠ .Halt (wordSem.Word (2 : HOL.word α)) := by
  intro gd h
  cases x with
  | NotEnoughSpace =>
      have hh : (wordSem.Word (1 : HOL.word α)) = wordSem.Word 2 := by
        simpa [compile_result] using h
      injection hh with hh
      have hw := congrArg HOL.w2n hh
      rcases gd with hd | hd <;> simpa [compile_result, HOL.w2n, HOL.n2w, hd] using hw
  | _ => simp [compile_result] at h
/- HOL4: MAP (f o THE) (FILTER IS_SOME ls) = MAP (THE o OPTION_MAP f) (FILTER IS_SOME ls) -/
theorem MAP_o_THE_FILTER_IS_SOME {α β : Type} [Nonempty α] [Nonempty β] (f : α → β) (ls : List (Option α)) :
      MAP (fun x => f (HOL.THE x)) (FILTER HOL.IS_SOME ls) =
      MAP (fun x => HOL.THE (Option.map f x)) (FILTER HOL.IS_SOME ls) := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
      cases a with
      | none =>
          simp only [HOL.FILTER, HOL.IS_SOME, Bool.false_eq_true, ↓reduceIte]
          exact ih
      | some v =>
          simp only [HOL.FILTER, HOL.IS_SOME, ↓reduceIte, List.map_cons]
          simp only [HOL.THE, Option.map]
          simpa using ih
/- HOL4: MAP (OPTION_MAP (f:α->α)) (FILTER IS_SOME ls) = FILTER IS_SOME (MAP (OPTION_MAP f) ls) -/
theorem MAP_OPTION_MAP_FILTER_IS_SOME {α : Type} (f : α → α) (ls : List (Option α)) :
    MAP (Option.map f) (FILTER HOL.IS_SOME ls) = FILTER HOL.IS_SOME (MAP (Option.map f) ls) := by
  induction ls with
  | nil => simp [HOL.FILTER]
  | cons a ls ih => cases a <;> simp [HOL.FILTER, HOL.IS_SOME, ih]
/- HOL4: MAP f (FILTER IS_SOME ls) = MAP (f o SOME o THE) (FILTER IS_SOME ls) -/
theorem MAP_FILTER_IS_SOME {α β : Type} [Nonempty α]
    (f : Option α → β) (ls : List (Option α)) :
      MAP f (FILTER HOL.IS_SOME ls) =
      MAP (fun x => f (some (HOL.THE x))) (FILTER HOL.IS_SOME ls) := by
  induction ls with
  | nil => simp [HOL.FILTER]
  | cons a ls ih => cases a <;> simp [HOL.FILTER, HOL.IS_SOME, HOL.THE, ih]
/- HOL4: windmill moves ∧ EVERY EVEN (MAP FST moves) ∧ EVERY EVEN (MAP SND moves) ⇒ MAP ($* 2 o THE) (FILTER IS_SOME (MAP FST (parmove (MAP (DIV2 ## DIV2) moves)))) = MAP THE (FILTER IS_SOME (MAP FST (parmove moves))) -/
theorem TIMES2_DIV2_lemma (moves : List (Nat × Nat)) :
    parmove.windmill moves ∧ EVERY HOL.EVEN (MAP Prod.fst moves) ∧ EVERY HOL.EVEN (MAP Prod.snd moves) →
      MAP (fun x => 2 * HOL.THE (α := Nat) x) (FILTER HOL.IS_SOME (MAP Prod.fst (parmove.parmove (MAP (fun p => (p.1/2,p.2/2)) moves)))) =
      MAP (HOL.THE (α := Nat)) (FILTER HOL.IS_SOME (MAP Prod.fst (parmove.parmove moves))) := by
  rintro ⟨_, h1, h2⟩
  obtain ⟨e, hP⟩ := Aux.M13PartL.parmove_div2 moves h1 h2
  rw [e]
  exact Aux.M13PartL.times2_div2 _ hP
/- HOL4: (SOME ## SOME) o (f ## g) = (OPTION_MAP f ## OPTION_MAP g) o (SOME ## SOME) -/
theorem PAIR_MAP_SOME_SWAP {α β γ δ : Type} (f : α → γ) (g : β → δ) :
    (fun p : α × β => (some (f p.1), some (g p.2))) =
      (fun p : α × β => (Option.map f (some p.1), Option.map g (some p.2))) := by
  funext p
  simp
/- HOL4: IS_SOME o OPTION_MAP f = IS_SOME -/
theorem IS_SOME_o_OPTION_MAP {α β : Type} (f : α → β) :
    (fun x => HOL.IS_SOME (Option.map f x)) = HOL.IS_SOME := by
  funext x
  cases x <;> simp [HOL.IS_SOME]
/- HOL4: windmill moves ∧ EVERY EVEN (MAP FST moves) ∧ EVERY EVEN (MAP SND moves) ⇒ MAP (parsem (MAP (SOME ## SOME) (MAP (DIV2 ## DIV2) moves)) r) (FILTER IS_SOME (MAP FST (parmove (MAP (DIV2 ## DIV2) moves)))) = (MAP (parsem (MAP (SOME ## SOME) moves) (r o OPTION_MAP DIV2)) (FILTER IS_SOME (MAP FST (parmove moves)))) -/
theorem parsem_parmove_DIV2_lemma {β : Type} (moves : List (Nat × Nat)) (r : Option Nat → β) :
    parmove.windmill moves ∧ EVERY HOL.EVEN (MAP Prod.fst moves) ∧ EVERY HOL.EVEN (MAP Prod.snd moves) →
      MAP (parmove.parsem (MAP (fun p => (some p.1, some p.2)) (MAP (fun p => (p.1/2,p.2/2)) moves)) r)
        (FILTER HOL.IS_SOME (MAP Prod.fst (parmove.parmove (MAP (fun p => (p.1/2,p.2/2)) moves)))) =
      MAP (parmove.parsem (MAP (fun p => (some p.1, some p.2)) moves) (fun x => r (Option.map (fun n => n/2) x)))
        (FILTER HOL.IS_SOME (MAP Prod.fst (parmove.parmove moves))) := by
  rintro ⟨_, h1, h2⟩
  obtain ⟨e, hP⟩ := Aux.M13PartL.parmove_div2 moves h1 h2
  rw [e]
  rw [Aux.EVERY_iff] at h1
  exact Aux.M13PartL.filter_fst_map _ _ _ (Aux.M13PartL.parsem_div2 r moves
    (fun x hx => (Aux.EVEN_iff _).1 (h1 _ (List.mem_map_of_mem hx)))) hP
/- HOL4: ∀f k h ls a x. (INJ k (a INSERT (set (MAP FST ls))) UNIV) ∧ (∀x y. MEM (x,y) ls ⇒ f (x,y) = (k x, h (k x) y)) ∧ k a = x ⇒ ALOOKUP (MAP f ls) x = OPTION_MAP (h x) (ALOOKUP ls a) -/
theorem ALOOKUP_MAP_any {α β γ δ : Type} (f : α × β → γ × δ) (k : α → γ) (h : γ → β → δ)
    (ls : List (α × β)) (a : α) (x : γ) :
    HOL.INJ k (HOL.INSERT a (LIST_TO_SET (MAP Prod.fst ls))) HOL.UNIV ∧
      (∀ x y, MEM (x,y) ls → f (x,y) = (k x, h (k x) y)) ∧ k a = x →
      HOL.ALOOKUP (MAP f ls) x = Option.map (h x) (HOL.ALOOKUP ls a) := by
  rintro ⟨hi, hf, rfl⟩
  apply Aux.M13PartL.alookup_map_any f k h a ls _ hf
  intro y hy he
  exact hi.2 y a (Or.inr hy) (Or.inl rfl) he
/- HOL4: ∀xs ys z. wf z ⇒ wf (alist_insert xs ys z) -/
theorem wf_alist_insert {α : Type} (xs : List Nat) (ys : List α) (z : HOL.spt α) :
    sptree.wf z → sptree.wf (sptree.alist_insert xs ys z) :=
  Aux.M13PartL.wf_alist_insert xs ys z
/- HOL4: ∀ls f x k. INJ (FST o f) (x INSERT set ls) UNIV ∧ FST (f x) = k ⇒ ALOOKUP (MAP f ls) k = ALOOKUP (MAP (λx. (x, SND(f x))) ls) x -/
theorem ALOOKUP_MAP_INJ_FST {α β γ : Type} (ls : List α) (f : α → γ × β)
    (x : α) (k : γ) :
    HOL.INJ (fun y => (f y).1) (HOL.INSERT x (LIST_TO_SET ls)) HOL.UNIV ∧
    (f x).1 = k →
      HOL.ALOOKUP (MAP f ls) k =
        HOL.ALOOKUP (MAP (fun y => (y,(f y).2)) ls) x := by
  rintro ⟨hi, rfl⟩
  apply Aux.M13PartL.alookup_map_fst f x ls
  intro y hy he
  exact hi.2 y x (Or.inr hy) (Or.inl rfl) he
/- HOL4: ∀moves s x ls. ALL_DISTINCT (MAP FST moves) ∧ get_vars (MAP SND moves) s = SOME x ∧ ALL_DISTINCT (FILTER IS_SOME ls) ∧ wf s.locals ∧ (∀x. MEM (SOME x) ls ⇒ MEM x (MAP FST moves)) ∧ (∀x y. MEM (x,y) moves ∧ x ≠ y ⇒ MEM (SOME x) ls) ⇒ alist_insert (MAP THE (FILTER IS_SOME ls)) (MAP (λx. THE (get_var (THE (ALOOKUP moves (THE x))) s)) (FILTER IS_SOME ls)) s.locals = alist_insert (MAP FST moves) x s.locals -/
theorem alist_insert_get_vars {α C F : Type} (moves : List (Nat × Nat)) (s : wordSem.state α C F)
    (x : List (wordSem.word_loc α)) (ls : List (Option Nat)) :
    HOL.ALL_DISTINCT (MAP Prod.fst moves) ∧ wordSem.get_vars (MAP Prod.snd moves) s = some x ∧
    HOL.ALL_DISTINCT (FILTER HOL.IS_SOME ls) ∧ sptree.wf s.locals ∧
    (∀ x, MEM (some x) ls → MEM x (MAP Prod.fst moves)) ∧
    (∀ x y, MEM (x,y) moves ∧ x ≠ y → MEM (some x) ls) →
      sptree.alist_insert (MAP HOL.THE (FILTER HOL.IS_SOME ls))
        (MAP (fun x => HOL.THE (wordSem.get_var (HOL.THE (HOL.ALOOKUP moves (HOL.THE x))) s)) (FILTER HOL.IS_SOME ls)) s.locals =
      sptree.alist_insert (MAP Prod.fst moves) x s.locals := by
  rintro ⟨_, hg, _, hwf, hsub, hne⟩
  obtain ⟨l, hl, hmem⟩ := Aux.M13PartL.filter_some ls
  obtain ⟨hs, rfl⟩ := Aux.M13PartL.get_vars_vals s _ _ hg
  rw [hl]
  apply Aux.M3PartA.tree_eq_of_lookup (Aux.M13PartL.wf_alist_insert _ _ _ hwf)
    (Aux.M13PartL.wf_alist_insert _ _ _ hwf)
  intro k
  rw [Aux.M13PartL.lookup_alist_insert, Aux.M13PartL.lookup_alist_insert]
  have e1 : ALOOKUP (((l.map some).map HOL.THE).zip
      ((l.map some).map (fun x => HOL.THE (wordSem.get_var (HOL.THE (HOL.ALOOKUP moves (HOL.THE x))) s)))) k =
      if k ∈ l then some (HOL.THE (wordSem.get_var (HOL.THE (HOL.ALOOKUP moves k)) s)) else none := by
    have : (l.map some).map HOL.THE = l := by
      rw [List.map_map]
      exact List.map_id'' (fun x => rfl) l
    rw [this, List.map_map]
    have hz := Aux.M13PartL.alookup_zip_map (γ := Nat)
      (fun x => HOL.THE (wordSem.get_var (HOL.THE (HOL.ALOOKUP moves x)) s)) l k
    by_cases hkl : k ∈ l
    · rw [if_pos hkl] at hz ⊢; exact hz
    · rw [if_neg hkl] at hz ⊢; exact hz
  have e2 : ALOOKUP ((moves.map Prod.fst).zip
      ((moves.map Prod.snd).map (fun n => HOL.THE (wordSem.get_var n s)))) k =
      (ALOOKUP moves k).map (fun n => HOL.THE (wordSem.get_var n s)) := by
    rw [List.map_map, Aux.M13PartL.zip_map_map]
    exact Aux.M13PartL.alookup_map_snd (fun n => HOL.THE (wordSem.get_var n s)) k moves
  rw [e1, e2]
  cases hk : ALOOKUP moves k with
  | none =>
    have := (Aux.ALOOKUP_none_iff moves k).1 hk
    rw [if_neg (fun h => this (hsub k ((hmem k).1 h)))]
    rfl
  | some y =>
    have hy := Aux.ALOOKUP_some_mem moves k y hk
    by_cases hkl : k ∈ l
    · rw [if_pos hkl]; rfl
    · rw [if_neg hkl]
      have : k = y := by
        apply Classical.byContradiction
        intro hc
        exact hkl ((hmem k).2 (hne k y ⟨hy, hc⟩))
      subst this
      obtain ⟨v, hv⟩ := hs k (List.mem_map.2 ⟨_, hy, rfl⟩)
      show sptree.lookup k s.locals = some (HOL.THE (wordSem.get_var k s))
      rw [hv]
      exact hv
/- HOL4: ∀ls. wf(fromList2 ls) -/
theorem wf_fromList2 {α : Type} (ls : List α) : sptree.wf (misc.fromList2 ls) := by
  unfold misc.fromList2
  have aux : ∀ (xs : List α) (i : Nat) (t : HOL.spt α), sptree.wf t →
      sptree.wf (HOL.FOLDL (fun (p : Nat × HOL.spt α) a => (p.1 + 2, sptree.insert p.1 a p.2)) (i,t) xs).2 := by
    intro xs
    induction xs with
    | nil => intro i t ht; simpa [HOL.FOLDL] using ht
    | cons a xs ih =>
        intro i t ht
        simp only [HOL.FOLDL, List.foldl]
        apply ih
        exact Aux.M3PartA.wf_insert a i t ht
  exact aux ls 0 HOL.LN trivial
/- HOL4: wStackLoad (l1 ++ l2) = wStackLoad l1 o (wStackLoad l2) -/
theorem wStackLoad_append (l1 l2 : List (Nat × Nat)) :
    word_to_stack.wStackLoad (l1 ++ l2) =
      word_to_stack.wStackLoad l1 ∘ word_to_stack.wStackLoad l2 := by
  funext p
  induction l1 with
  | nil => rfl
  | cons h t ih => simp [word_to_stack.wStackLoad, ih]
/- HOL4: state_rel ac k f f' s t lens 0 ∧ m < f' + k ∧ (∀n.  n ≤ k ⇒ evaluate (kont n, t) = (NONE, set_var n v t)) ⇒ ∃t'. evaluate (wRegWrite1 kont (2 * m) (k,f,f'), t) = (NONE, t') ∧ state_rel ac k f f' (set_var (2 * m) v s) t' lens 0 /\ LENGTH t'.stack = LENGTH t.stack /\ t'.stack_space = t.stack_space -/
theorem wRegWrite1_thm1 {α C F : Type} (ac : asm.asm_config) (k f f' m : Nat) (v : wordSem.word_loc α)
    (kont : Nat → stackLang.prog) (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) (lens : List Nat) :
    state_rel ac k f f' s t lens 0 ∧ m < f' + k ∧ (∀ n, n ≤ k → stackSem.evaluate (kont n,t) = (none,stackSem.set_var n v t)) →
      ∃ t', stackSem.evaluate (word_to_stack.wRegWrite1 kont (2*m) (k,f,f'),t) = (none,t') ∧
        state_rel ac k f f' (wordSem.set_var (2*m) v s) t' lens 0 ∧ t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space := by
  rintro ⟨h, hm, hk⟩
  unfold word_to_stack.wRegWrite1
  simp only [show 2 * m / 2 = m by omega]
  by_cases hmk : m < k
  · rw [if_pos hmk]
    exact ⟨_, hk m (by omega), state_rel_set_var ac k f f' m s t lens 0 v ⟨h, hmk⟩, rfl, rfl⟩
  · rw [if_neg hmk, Aux.M13PartL.eval_seq (hk k (Nat.le_refl _)) (Nat.le_refl _)]
    have h' := (state_rel_set_var_k ac k f f' s t lens 0 v).2.2 h
    have facts : t.use_stack = true ∧ t.stack_space + f ≤ t.stack.length ∧
        (if f' = 0 then f = 0 else f = f' + 1) := by
      unfold state_rel at h
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
        h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := h
      exact ⟨h5, h34, h36⟩
    obtain ⟨hus, hsp, hff⟩ := facts
    have hf : f = f' + 1 := by
      split at hff
      · omega
      · exact hff
    have hg : stackSem.get_var k (stackSem.set_var k v t) = some v := by
      show HOL.FLOOKUP (HOL.FUPDATE t.regs _) _ = _
      rw [Aux.M13PartL.fl_upd, if_pos rfl]
    refine ⟨_, Aux.M13PartL.eval_store hus ?_ hg, ?_, ?_, rfl⟩
    · show t.stack_space + _ < t.stack.length
      omega
    · have := state_rel_set_var2 ac k f f' m t.stack_space s _ lens v t.stack ⟨h', hmk, hm, rfl, rfl⟩
      rw [Aux.LUPDATE_eq, show f + k - (m + 1) = f - 1 - (m - k) by omega] at this
      exact this
    · exact List.length_set ..
/- HOL4: state_rel ac k f f' s t lens 0 ∧ m < f' + k ∧ (∀n.  n ≤ k ⇒ evaluate (kont n, t) = (NONE, set_var n v t)) ⇒ ∃t'. evaluate (wRegWrite1 kont (2 * m) (k,f,f'), t) = (NONE, t') ∧ state_rel ac k f f' (set_var (2 * m) v s) t' lens 0 -/
theorem wRegWrite1_thm1_weak {α C F : Type} (ac : asm.asm_config) (k f f' m : Nat) (v : wordSem.word_loc α)
    (kont : Nat → stackLang.prog) (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) (lens : List Nat) :
    state_rel ac k f f' s t lens 0 ∧ m < f' + k ∧ (∀ n, n ≤ k → stackSem.evaluate (kont n,t) = (none,stackSem.set_var n v t)) →
      ∃ t', stackSem.evaluate (word_to_stack.wRegWrite1 kont (2*m) (k,f,f'),t) = (none,t') ∧
        state_rel ac k f f' (wordSem.set_var (2*m) v s) t' lens 0 := by
  intro h
  obtain ⟨t', h1, h2, _⟩ := wRegWrite1_thm1 ac k f f' m v kont s t lens h
  exact ⟨t', h1, h2⟩
/- HOL4: state_rel ac k f f' s t lens 0 ∧ m < f' + k ∧ (∀n.  n ≤ k ⇒ evaluate (kont n, t) = (NONE, set_var 0 v' (set_var n v t))) ⇒ ∃t'. evaluate (wRegWrite1 kont (2 * m) (k,f,f'), t) = (NONE, t') ∧ state_rel ac k f f' (set_var 0 v' (set_var (2 * m) v s)) t' lens 0 /\ LENGTH t'.stack = LENGTH t.stack /\ t'.stack_space = t.stack_space -/
theorem wRegWrite1_thm2 {α C F : Type} (ac : asm.asm_config) (k f f' m : Nat) (v v' : wordSem.word_loc α)
    (kont : Nat → stackLang.prog) (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) (lens : List Nat) :
    state_rel ac k f f' s t lens 0 ∧ m < f' + k ∧
      (∀ n, n ≤ k → stackSem.evaluate (kont n,t) = (none,stackSem.set_var 0 v' (stackSem.set_var n v t))) →
      ∃ t', stackSem.evaluate (word_to_stack.wRegWrite1 kont (2*m) (k,f,f'),t) = (none,t') ∧
        state_rel ac k f f' (wordSem.set_var 0 v' (wordSem.set_var (2*m) v s)) t' lens 0 ∧
        t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space := by
  rintro ⟨h, hm, hk⟩
  have facts : t.use_stack = true ∧ t.stack_space + f ≤ t.stack.length ∧
      (if f' = 0 then f = 0 else f = f' + 1) ∧ 4 < k := by
    unfold state_rel at h
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
      h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := h
    exact ⟨h5, h34, h36, h10⟩
  obtain ⟨hus, hsp, hff, hk4⟩ := facts
  unfold word_to_stack.wRegWrite1
  simp only [show 2 * m / 2 = m by omega]
  by_cases hmk : m < k
  · rw [if_pos hmk]
    refine ⟨_, hk m (by omega), ?_, rfl, rfl⟩
    exact state_rel_set_var ac k f f' 0 _ _ lens 0 v'
      ⟨state_rel_set_var ac k f f' m s t lens 0 v ⟨h, hmk⟩, by omega⟩
  · rw [if_neg hmk, Aux.M13PartL.eval_seq (hk k (Nat.le_refl _)) (Nat.le_refl _)]
    have h' := (state_rel_set_var_k ac k f f' s t lens 0 v).2.2 h
    have hf : f = f' + 1 := by
      split at hff
      · omega
      · exact hff
    have hg : stackSem.get_var k (stackSem.set_var 0 v' (stackSem.set_var k v t)) = some v := by
      show HOL.FLOOKUP (HOL.FUPDATE (HOL.FUPDATE t.regs _) _) _ = _
      rw [Aux.M13PartL.fl_upd, if_neg (by show ¬ k = 0; omega), Aux.M13PartL.fl_upd, if_pos rfl]
    refine ⟨_, Aux.M13PartL.eval_store hus ?_ hg, ?_, ?_, rfl⟩
    · show t.stack_space + _ < t.stack.length
      omega
    · have := state_rel_set_var2 ac k f f' m t.stack_space s _ lens v t.stack ⟨h', hmk, hm, rfl, rfl⟩
      rw [Aux.LUPDATE_eq, show f + k - (m + 1) = f - 1 - (m - k) by omega] at this
      exact state_rel_set_var ac k f f' 0 _ _ lens 0 v' ⟨this, by omega⟩
    · exact List.length_set ..
/- HOL4: state_rel ac k f f' s t lens 0 ∧ m < f' + k ∧ (∀n.  n ≤ k+1 ⇒ evaluate (kont n, t) = (NONE, set_var n v t)) ⇒ ∃t'. evaluate (wRegWrite2 kont (2 * m) (k,f,f'), t) = (NONE, t') ∧ state_rel ac k f f' (set_var (2 * m) v s) t' lens 0 -/
theorem wRegWrite2_thm1 {α C F : Type} (ac : asm.asm_config) (k f f' m : Nat) (v : wordSem.word_loc α)
    (kont : Nat → stackLang.prog) (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) (lens : List Nat) :
    state_rel ac k f f' s t lens 0 ∧ m < f' + k ∧ (∀ n, n ≤ k+1 → stackSem.evaluate (kont n,t) = (none,stackSem.set_var n v t)) →
      ∃ t', stackSem.evaluate (word_to_stack.wRegWrite2 kont (2*m) (k,f,f'),t) = (none,t') ∧
        state_rel ac k f f' (wordSem.set_var (2*m) v s) t' lens 0 := by
  rintro ⟨h, hm, hk⟩
  unfold word_to_stack.wRegWrite2
  simp only [show 2 * m / 2 = m by omega]
  by_cases hmk : m < k
  · rw [if_pos hmk]
    exact ⟨_, hk m (by omega), state_rel_set_var ac k f f' m s t lens 0 v ⟨h, hmk⟩⟩
  · rw [if_neg hmk, Aux.M13PartL.eval_seq (hk (k+1) (Nat.le_refl _)) (Nat.le_refl _)]
    have h' := (state_rel_set_var_k ac k f f' s t lens 0 v).1.2 h
    have facts : t.use_stack = true ∧ t.stack_space + f ≤ t.stack.length ∧
        (if f' = 0 then f = 0 else f = f' + 1) := by
      unfold state_rel at h
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
        h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := h
      exact ⟨h5, h34, h36⟩
    obtain ⟨hus, hsp, hff⟩ := facts
    have hf : f = f' + 1 := by
      split at hff
      · omega
      · exact hff
    have hg : stackSem.get_var (k+1) (stackSem.set_var (k+1) v t) = some v := by
      show HOL.FLOOKUP (HOL.FUPDATE t.regs _) _ = _
      rw [Aux.M13PartL.fl_upd, if_pos rfl]
    refine ⟨_, Aux.M13PartL.eval_store hus ?_ hg, ?_⟩
    · show t.stack_space + _ < t.stack.length
      omega
    · have := state_rel_set_var2 ac k f f' m t.stack_space s _ lens v t.stack ⟨h', hmk, hm, rfl, rfl⟩
      rw [Aux.LUPDATE_eq, show f + k - (m + 1) = f - 1 - (m - k) by omega] at this
      exact this
/- HOL4: state_rel ac k f f' s t lens extra ∧ mem_store a b s = SOME s' ⇒ ∃t'. mem_store a b t = SOME t' ∧ state_rel ac k f f' s' t' lens extra -/
theorem state_rel_mem_store {α C F : Type} (ac : asm.asm_config) (k f f' : Nat)
    (s s' : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) (lens : List Nat) (extra : Nat)
    (a : HOL.word α) (b : wordSem.word_loc α) :
    state_rel ac k f f' s t lens extra ∧ wordSem.mem_store a b s = some s' →
      ∃ t', stackSem.mem_store a b t = some t' ∧ state_rel ac k f f' s' t' lens extra := by
  rintro ⟨h, hm⟩
  unfold state_rel at h ⊢
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
    h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩ := h
  unfold wordSem.mem_store at hm
  unfold stackSem.mem_store
  split at hm
  · rename_i hd
    cases hm
    rw [if_pos (by rw [h9]; exact hd)]
    refine ⟨_, rfl, h1,h2,h3,h4,h5,h6,h7,?_,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,
      h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40⟩
    show HOL.UPDATE a b t.memory = HOL.UPDATE a b s.memory
    rw [h8]
  · cases hm



section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s : wordSem.state α (Nat × C) F} {t : stackSem.state α C F}

/- HOL4: ∀ls x. the_words ls = SOME x ⇒ ∀a. MEM a ls ⇒ ∃w. a = SOME (Word w) -/
theorem the_words_EVERY_IS_SOME_Word {α : Type} : ∀ (ls : List (Option (wordSem.word_loc α))) (x : List (HOL.word α)), wordSem.the_words ls = some x → ∀ a, MEM a ls → ∃ w, a = some (wordSem.Word w) := by
  intro ls
  induction ls with
  | nil => intro x h a ha; simp at ha
  | cons a ls ih =>
      intro x h z hz
      simp only [wordSem.the_words] at h
      cases a with
      | none => simp at h
      | some v =>
          cases v with
          | Word w =>
              cases hh : wordSem.the_words ls with
              | none => simp [hh] at h
              | some ys =>
                  simp [hh] at h
                  have hz' : z = some (wordSem.Word w) ∨ z ∈ ls := by simpa using hz
                  rcases hz' with hz' | hz'
                  · exact ⟨w, hz'⟩
                  · exact ih ys (by simpa [hh] using h) z hz'
          | Loc n m => simp at h

/- HOL4: ∀ls x. the_words ls = SOME x ⇒ x = MAP (λx. case x of SOME (Word y) => y) ls -/
theorem the_words_SOME_eq {α : Type} : ∀ (ls : List (Option (wordSem.word_loc α))) (x : List (HOL.word α)), wordSem.the_words ls = some x → x = MAP (fun z => match z with | some (wordSem.Word y) => y | _ => HOL.ARB) ls := by
  intro ls
  induction ls with
  | nil =>
      intro x h
      simp [wordSem.the_words] at h
      subst x
      rfl
  | cons a ls ih =>
      intro x h
      cases a with
      | none => simp [wordSem.the_words] at h
      | some loc =>
          cases loc with
          | Loc p q => simp [wordSem.the_words] at h
          | Word w =>
              simp only [wordSem.the_words] at h
              cases h' : wordSem.the_words ls with
              | none => simp [h'] at h
              | some xs =>
                  simp [h'] at h
                  subst x
                  have ihx := ih xs h'
                  simp [HOL.MAP, ihx]

/- HOL4: ∀ls x a f. the_words (MAP f ls) = SOME x ∧ MEM a ls ⇒ ∃w. f a = SOME (Word w) -/
theorem the_words_MAP_exists {α β : Type} : ∀ (ls : List β) (x : List (HOL.word α)) (a : β) (f : β → Option (wordSem.word_loc α)), wordSem.the_words (MAP f ls) = some x ∧ MEM a ls → ∃ w, f a = some (wordSem.Word w) := by
  intro ls
  induction ls with
  | nil => simp
  | cons b ls ih =>
      intro x a f h
      by_cases hab : a = b
      · subst a
        cases hf : f b with
        | none => simp [HOL.MAP, wordSem.the_words, hf] at h
        | some loc =>
            cases loc with
            | Loc p q => simp [HOL.MAP, wordSem.the_words, hf] at h
            | Word w => exact ⟨w, rfl⟩
      · have hm : MEM a ls := by simpa [MEM, hab] using h.2
        cases hf : f b with
        | none =>
            cases ht : wordSem.the_words (MAP f ls) with
            | none => simp [HOL.MAP, wordSem.the_words, hf, ht] at h
            | some ys =>
                simp [HOL.MAP, wordSem.the_words, hf, ht] at h
        | some loc =>
            cases loc with
            | Loc p q => simp [HOL.MAP, wordSem.the_words, hf] at h
            | Word w =>
                cases ht : wordSem.the_words (MAP f ls) with
                | none => simp [HOL.MAP, wordSem.the_words, hf, ht] at h
                | some ys =>
                    simp [HOL.MAP, wordSem.the_words, hf, ht] at h
                    exact ih ys a f ⟨ht, hm⟩

/- HOL4: state_rel ac k f f' s t lens extra ⇒ state_rel ac k f f' (s with memory := m) (t with memory := m) lens extra -/
theorem state_rel_with_memory : state_rel ac k f f' s t lens extra → state_rel ac k f f' ({s with memory := m}) ({t with memory := m}) lens extra := by
  intro h
  rcases h with ⟨hclock, hgc, hperm, hffi, hu1, hu2, hu3, _, htail⟩
  exact ⟨hclock, hgc, hperm, hffi, hu1, hu2, hu3, rfl, htail⟩

/- HOL4: word_exp s (Op op wexps) = SOME x ⇒ ∃w. x = Word w -/
theorem word_exp_Op_SOME_Word : ∀ (s : wordSem.state α C F) (op : asm.binop) (wexps : List wordLang.exp) (x : wordSem.word_loc α), wordSem.word_exp s (Op op wexps) = some x → ∃ w, x = wordSem.Word w := by
  intro s op wexps x h
  cases x with
  | Loc p q =>
      generalize he : wordSem.the_words (wexps.map (wordSem.word_exp s)) = z at h
      cases z with
      | none => simp [wordSem.word_exp, he] at h
      | some ws =>
          cases ho : wordSem.word_op op ws with
          | none => simp [wordSem.word_exp, he, ho] at h
          | some w => simp [wordSem.word_exp, he, ho] at h
  | Word w => exact ⟨w, rfl⟩

/- HOL4: state_rel ac k f f' s t lens extra ⇒ get_fp_var n s = get_fp_var n t -/
theorem state_rel_get_fp_var : state_rel ac k f f' s t lens extra → wordSem.get_fp_var n s = stackSem.get_fp_var n t := by
  intro h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfp, _⟩
  simpa [wordSem.get_fp_var, stackSem.get_fp_var] using congrArg (fun r => HOL.FLOOKUP r n) hfp.symm

/- HOL4: state_rel ac k f f' s t lens extra ⇒ state_rel ac k f f' (set_fp_var n v s) (set_fp_var n v t) lens extra -/
theorem state_rel_set_fp_var : state_rel ac k f f' s t lens extra → state_rel ac k f f' (wordSem.set_fp_var n v s) (stackSem.set_fp_var n v t) lens extra := by
  intro h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hfp, htail⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, ?_, ?_⟩
  · simp [wordSem.set_fp_var, stackSem.set_fp_var, hfp]
  · simpa [wordSem.set_fp_var, stackSem.set_fp_var] using htail

/- HOL4: wReg1 r (k,f,f') = (x ,r') ∧ EVEN r ∧ get_var r (s:('a,num # 'c,'ffi)state) = SOME c ∧ state_rel ac k f f' s t lens 0 ⇒ ∃t':('a,'c,'ffi) stackSem$state. evaluate(wStackLoad x Skip,t) = (NONE,t') ∧ t.clock = t'.clock ∧ state_rel ac k f f' s t' lens 0 ∧ LENGTH t'.stack = LENGTH t.stack /\ t'.stack_space = t.stack_space /\ t'.bitmaps = t.bitmaps /\ (∀r. r ≠ k ⇒ get_var r t' = get_var r t) ∧ r' ≠ k+1 ∧ get_var r' t' = SOME c -/
theorem evaluate_wStackLoad_wReg1 :
    wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧ wordSem.get_var r s = some c ∧ state_rel ac k f f' s t lens 0 →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (wStackLoad x stackLang.Skip,t) = (none,t') ∧ t.clock = t'.clock ∧
      state_rel ac k f f' s t' lens 0 ∧ t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space ∧
      t'.bitmaps = t.bitmaps ∧ (∀ r, r ≠ k → stackSem.get_var r t' = stackSem.get_var r t) ∧
      r' ≠ k+1 ∧ stackSem.get_var r' t' = some c := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.evaluate_wStackLoad_wReg1

/- HOL4: wReg1 r (k,f,f') = (x ,r') ∧ EVEN r ∧ word_exp (s:('a,num # 'c,'ffi)state) (Op Add [Var r;Const c]) = SOME ( Word w) ∧ state_rel ac k f f' s t lens 0 ⇒ ∃t':('a,'c,'ffi) stackSem$state. evaluate(wStackLoad x Skip,t) = (NONE,t') ∧ t.clock = t'.clock ∧ state_rel ac k f f' s t' lens 0 ∧ LENGTH t'.stack = LENGTH t.stack /\ t'.stack_space = t.stack_space /\ r' ≠ k+1 ∧ (stackSem$word_exp t' (Op Add [Var r';Const c])) = SOME (w) -/
theorem evaluate_wStackLoad_wReg1_with_const :
    wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧
      wordSem.word_exp s (.Op .Add [.Var r,.Const c]) = some (.Word w) ∧ state_rel ac k f f' s t lens 0 →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (wStackLoad x stackLang.Skip,t) = (none,t') ∧ t.clock = t'.clock ∧
      state_rel ac k f f' s t' lens 0 ∧ t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space ∧
      r' ≠ k+1 ∧ stackSem.word_exp t' (.Op .Add [.Var r',.Const c]) = some w := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.evaluate_wStackLoad_wReg1_with_const

/- HOL4: ∀x t. evaluate(wStackLoad x Skip,t with clock:= clk) = (I ## (\s. s with clock := clk)) (evaluate(wStackLoad x Skip,t)) -/
theorem evaluate_wStackLoad_clock : ∀ x (t : stackSem.state α C F),
    stackSem.evaluate (wStackLoad x stackLang.Skip,{t with clock := clk}) =
      HOL.PAIR_MAP HOL.I (fun s => {s with clock := clk}) (stackSem.evaluate (wStackLoad x stackLang.Skip,t)) :=
  fun x t => Aux.M13PartM.clkFree_wStackLoad x Aux.M13PartM.clkFree_Skip t clk

/- HOL4: wReg2 r (k,f,f') = (x ,r') ∧ EVEN r ∧ get_var r (s:('a,num # 'c,'ffi)state) = SOME c ∧ state_rel ac k f f' s t lens 0 ⇒ ∃t':('a,'c,'ffi) stackSem$state. evaluate(wStackLoad x Skip,t) = (NONE,t') ∧ t.clock = t'.clock ∧ t.bitmaps = t'.bitmaps /\ state_rel ac k f f' s t' lens 0 ∧ LENGTH t'.stack = LENGTH t.stack /\ t'.stack_space = t.stack_space /\ (∀r. r ≠ k+1 ⇒ get_var r t' = get_var r t) ∧ (∀r c. r ≠ k + 1 ⇒ word_exp t' (Op Add [Var r;Const c]) = word_exp t (Op Add [Var r; Const c])) /\ get_var r' t' = SOME c -/
theorem evaluate_wStackLoad_wReg2 :
    wReg2 r (k,f,f') = (x,r') ∧ EVEN r ∧ wordSem.get_var r s = some c ∧ state_rel ac k f f' s t lens 0 →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (wStackLoad x stackLang.Skip,t) = (none,t') ∧ t.clock = t'.clock ∧ t.bitmaps = t'.bitmaps ∧
      state_rel ac k f f' s t' lens 0 ∧ t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space ∧
      (∀ r, r ≠ k+1 → stackSem.get_var r t' = stackSem.get_var r t) ∧
      (∀ r c, r ≠ k+1 → stackSem.word_exp t' (.Op .Add [.Var r,.Const c]) = stackSem.word_exp t (.Op .Add [.Var r,.Const c])) ∧
      stackSem.get_var r' t' = some c := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.evaluate_wStackLoad_wReg2

/- HOL4: ∀ls prog s. evaluate(wStackLoad ls prog,s) = evaluate (Seq (wStackLoad ls Skip) prog,s) -/
theorem evaluate_wStackLoad_seq : ∀ ls prog (s : stackSem.state α C F),
    stackSem.evaluate (wStackLoad ls prog,s) = stackSem.evaluate (.Seq (wStackLoad ls .Skip) prog,s) :=
  Aux.M13PartM.ev_wStackLoad_seq

/- HOL4: wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧ r < 2 * f' + 2 * k ∧ state_rel ac k f f' ^s ^t lens 0 ∧ LENGTH t.stack = LENGTH_t_stack ∧ t.stack_space = t_stack_space ⇒ ∃t':('a,'c,'ffi) stackSem$state. evaluate(wStackStore x Skip,(set_var r' c t)) = (NONE,t') ∧ state_rel ac k f f' (set_var r c s) t' lens 0 ∧ LENGTH t'.stack = LENGTH_t_stack /\ t'.stack_space = t_stack_space -/
theorem evaluate_wStackStore_wReg1 :
    wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧ r < 2*f'+2*k ∧ state_rel ac k f f' s t lens 0 ∧
      t.stack.length = LENGTH_t_stack ∧ t.stack_space = t_stack_space →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (wStackStore x .Skip,stackSem.set_var r' c t) = (none,t') ∧
      state_rel ac k f f' (wordSem.set_var r c s) t' lens 0 ∧
      t'.stack.length = LENGTH_t_stack ∧ t'.stack_space = t_stack_space := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.evaluate_wStackStore_wReg1

/- HOL4: wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧ r < 2 * f' + 2 * k ∧ state_rel ac k f f' ^s ^t lens 0 ⇒ ∃t':('a,'c,'ffi) stackSem$state. evaluate(wStackStore x Skip,(set_var r' c t)) = (NONE,set_var r' c t') ∧ state_rel ac k f f' (set_var r c s) (set_var r' c t') lens 0 ∧ LENGTH t'.stack = LENGTH t.stack /\ t'.stack_space = t.stack_space -/
theorem evaluate_wStackStore_wReg1_strong :
    wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧ r < 2*f'+2*k ∧ state_rel ac k f f' s t lens 0 →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (wStackStore x .Skip,stackSem.set_var r' c t) = (none,stackSem.set_var r' c t') ∧
      state_rel ac k f f' (wordSem.set_var r c s) (stackSem.set_var r' c t') lens 0 ∧
      t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.evaluate_wStackStore_wReg1_strong

/- HOL4: wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧ r < 2 * f' + 2 * k ∧ (?t'. evaluate (kont,t) = (NONE,set_var r' c t') /\ state_rel ac k f f' s t' lens 0 /\ LENGTH t'.stack = LENGTH_t_stack ∧ t'.stack_space = t_stack_space) ⇒ ∃t':('a,'c,'ffi) stackSem$state. evaluate(Seq kont (wStackStore x Skip),t) = (NONE,t') ∧ state_rel ac k f f' (set_var r c s) t' lens 0 ∧ LENGTH t'.stack = LENGTH_t_stack /\ t'.stack_space = t_stack_space -/
theorem evaluate_wStackStore_wReg1_new :
    wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧ r < 2*f'+2*k ∧
      (∃ t', stackSem.evaluate (kont,t) = (none,stackSem.set_var r' c t') ∧
        state_rel ac k f f' s t' lens 0 ∧ t'.stack.length = LENGTH_t_stack ∧ t'.stack_space = t_stack_space) →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (.Seq kont (wStackStore x .Skip),t) = (none,t') ∧
      state_rel ac k f f' (wordSem.set_var r c s) t' lens 0 ∧
      t'.stack.length = LENGTH_t_stack ∧ t'.stack_space = t_stack_space := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.evaluate_wStackStore_wReg1_new

/- HOL4: wReg2 r (k,f,f') = (x,r') ∧ EVEN r ∧ r < 2 * f' + 2 * k ∧ (?t'. evaluate (kont,t) = (NONE,set_var r' c t') /\ state_rel ac k f f' s t' lens 0 /\ LENGTH t'.stack = LENGTH_t_stack ∧ t'.stack_space = t_stack_space) ⇒ ∃t':('a,'c,'ffi) stackSem$state. evaluate(Seq kont (wStackStore x Skip),t) = (NONE,t') ∧ state_rel ac k f f' (set_var r c s) t' lens 0 ∧ LENGTH t'.stack = LENGTH_t_stack /\ t'.stack_space = t_stack_space -/
theorem evaluate_wStackStore_wReg2_new :
    wReg2 r (k,f,f') = (x,r') ∧ EVEN r ∧ r < 2*f'+2*k ∧
      (∃ t', stackSem.evaluate (kont,t) = (none,stackSem.set_var r' c t') ∧
        state_rel ac k f f' s t' lens 0 ∧ t'.stack.length = LENGTH_t_stack ∧ t'.stack_space = t_stack_space) →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (.Seq kont (wStackStore x .Skip),t) = (none,t') ∧
      state_rel ac k f f' (wordSem.set_var r c s) t' lens 0 ∧
      t'.stack.length = LENGTH_t_stack ∧ t'.stack_space = t_stack_space := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.evaluate_wStackStore_wReg2_new

/- HOL4: wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧ r < 2 * f' + 2 * k ∧ state_rel ac k f f' ^s ^t lens 0 ∧ LENGTH t.stack = LENGTH_t_stack ∧ t.stack_space = t_stack_space ⇒ ∃t':('a,'c,'ffi) stackSem$state. evaluate(wStackStore x Skip,(set_var 0 c1 (set_var r' c t))) = (NONE,t') ∧ state_rel ac k f f' (set_var 0 c1 (set_var r c s)) t' lens 0 ∧ LENGTH t'.stack = LENGTH_t_stack /\ t'.stack_space = t_stack_space -/
theorem evaluate_wStackStore_wReg1_0 :
    wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧ r < 2*f'+2*k ∧ state_rel ac k f f' s t lens 0 ∧
      t.stack.length = LENGTH_t_stack ∧ t.stack_space = t_stack_space →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (wStackStore x .Skip,stackSem.set_var 0 c1 (stackSem.set_var r' c t)) = (none,t') ∧
      state_rel ac k f f' (wordSem.set_var 0 c1 (wordSem.set_var r c s)) t' lens 0 ∧
      t'.stack.length = LENGTH_t_stack ∧ t'.stack_space = t_stack_space := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.evaluate_wStackStore_wReg1_0

/- HOL4: evaluate (wRegWrite1 g r (k,f,f'),t) = (let (l,n) = wReg1 r (k,f,f') in evaluate ((Seq (g n) (wStackStore l Skip)),t)) -/
theorem evaluate_wRegWrite1_seq (t : stackSem.state α C F) :
    stackSem.evaluate (wRegWrite1 g r (k,f,f'),t) =
      (let (l,n) := wReg1 r (k,f,f'); stackSem.evaluate (.Seq (g n) (wStackStore l .Skip),t)) :=
  Aux.M13PartM.ev_wRegWrite1_seq g r (k,f,f') t

/- HOL4: evaluate (wRegWrite2 g r (k,f,f'),t) = (let (l,n) = wReg2 r (k,f,f') in evaluate ((Seq (g n) (wStackStore l Skip)),t)) -/
theorem evaluate_wRegWrite2_seq (t : stackSem.state α C F) :
    stackSem.evaluate (wRegWrite2 g r (k,f,f'),t) =
      (let (l,n) := wReg2 r (k,f,f'); stackSem.evaluate (.Seq (g n) (wStackStore l .Skip),t)) :=
  Aux.M13PartM.ev_wRegWrite2_seq g r (k,f,f') t

/- HOL4: ∀i (s:(α,num # γ,'ffi) wordSem$state) t s'. inst i s = SOME s' ∧ every_var_inst (dimindex (:α)) is_phy_var i ∧ max_var_inst (dimindex (:α)) i < 2 * f' + 2 * k ∧ inst_arg_convention i ∧ state_rel ac k f f' s t lens 0 ⇒ ∃t'. evaluate (wInst (arch_wordsize ac.ISA) i (k,f,f'), t) = (NONE,t') ∧ state_rel ac k f f' s' t' lens 0 /\ LENGTH t'.stack = LENGTH t.stack /\ t'.stack_space = t.stack_space -/
theorem evaluate_wInst : ∀ i (s : wordSem.state α (Nat × C) F) t s',
    wordSem.inst i s = some s' ∧ wordLang.every_var_inst (dimindex α) reg_alloc.is_phy_var i ∧
      wordLang.max_var_inst (dimindex α) i < 2*f'+2*k ∧ wordConvs.inst_arg_convention i ∧ state_rel ac k f f' s t lens 0 →
    ∃ t', stackSem.evaluate (wInst (arch_wordsize ac.ISA) i (k,f,f'),t) = (none,t') ∧
      state_rel ac k f f' s' t' lens 0 ∧ t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.evaluate_wInst

/- HOL4: state_rel ac k f f' s t lens extra ∧ v ≠ Handler ⇒ state_rel ac k f f' (set_store v x s) (set_store v x t) lens extra -/
theorem state_rel_set_store : state_rel ac k f f' s t lens extra ∧ v ≠ stackLang.Handler →
    state_rel ac k f f' (wordSem.set_store v x s) (stackSem.set_store v x t) lens extra := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.state_rel_set_store

/- HOL4: get_vars (GENLIST (λx. 2*x) (LENGTH args)) s = SOME x ∧ lookup n (fromList2 x) = SOME y ⇒ lookup n s.locals = SOME y -/
theorem get_vars_fromList2_eq {β : Type} (args : List β) (s : wordSem.state α C F) :
    wordSem.get_vars (GENLIST (fun x => 2*x) args.length) s = some x ∧ sptree.lookup n (misc.fromList2 x) = some y →
    sptree.lookup n s.locals = some y :=
  Aux.M13PartM.get_vars_fromList2_eq args s

/- HOL4: get_vars (GENLIST (λx. 2*(x+1)) (LENGTH args)) s = SOME x ∧ lookup n (fromList2 (Loc x3 x4::x)) = SOME y ∧ n ≠ 0 ⇒ lookup n s.locals = SOME y -/
theorem get_vars_fromList2_eq_cons {β : Type} (args : List β) (s : wordSem.state α C F) :
    wordSem.get_vars (GENLIST (fun x => 2*(x+1)) args.length) s = some x ∧
      sptree.lookup n (misc.fromList2 (wordSem.Loc x3 x4 :: x)) = some y ∧ n ≠ 0 →
    sptree.lookup n s.locals = some y :=
  Aux.M13PartM.get_vars_fromList2_eq_cons args s

/- HOL4: ∀x z y. IS_PREFIX z x ∧ lookup n (fromList2 x) = SOME y ⇒ lookup n (fromList2 z) = SOME y -/
theorem lookup_fromList2_prefix {β : Type} {n : Nat} : ∀ (x z : List β) y,
    HOL.IS_PREFIX z x ∧ sptree.lookup n (misc.fromList2 x) = some y →
    sptree.lookup n (misc.fromList2 z) = some y :=
  Aux.M13PartM.lookup_fromList2_prefix

/- HOL4: call_dest dest args (k,f,f') = (q0,dest') ⇒ evaluate(q0,t with clock := clk) = (I ## (\t. t with clock := clk)) (evaluate(q0,t:('a,'c,'ffi)stackSem$state)) -/
theorem evaluate_call_dest_clock : call_dest dest args (k,f,f') = (q0,dest') →
    stackSem.evaluate (q0,{t with clock := clk}) =
      HOL.PAIR_MAP HOL.I (fun t => {t with clock := clk}) (stackSem.evaluate (q0,t)) := by
  intro h
  have h2 := Aux.M13PartM.clkFree_call_dest (α := α) (C := C) (F := F) dest args (k,f,f') t clk
  rw [h] at h2; exact h2

/- HOL4: ∀x t q bs bs'. wLive bits x bs kf = (q,bs') ⇒ evaluate(q, t with clock:= clk) = (FST (evaluate(q,t:('a,'c,'ffi)stackSem$state)), (SND (evaluate(q,t)) with clock:=clk)) -/
theorem evaluate_wLive_clock : ∀ x (t : stackSem.state α C F) q bs bs',
    wLive bits x bs kf = (q,bs') → stackSem.evaluate (q,{t with clock := clk}) =
      ((stackSem.evaluate (q,t)).1,{(stackSem.evaluate (q,t)).2 with clock := clk}) := by
  intro x t q bs bs' h
  have h2 := Aux.M13PartM.clkFree_wLive (α := α) (C := C) (F := F) bits x bs kf t clk
  rw [h] at h2; exact h2

/- HOL4: state_rel ac k f f' s t lens extra ⇒ LENGTH lens = LENGTH s.stack -/
theorem state_rel_IMP_LENGTH : state_rel ac k f f' s t lens extra → lens.length = s.stack.length := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.state_rel_IMP_LENGTH

/- HOL4: ∀n tar t offset. t.use_stack ∧ t.stack_space + tar + n + offset ≤ LENGTH t.stack ∧ n ≤ offset ⇒ ∃t'. evaluate(stack_move n tar offset k Skip, t) = (NONE,t') ∧ ?t'_stack t'_regs. t' = t with <|stack:=t'_stack; regs:=t'_regs|> ∧ (*All regs fixed except k*) (∀i. i ≠ k ⇒ get_var i t' = get_var i t) ∧ (*Unnecessary*) LENGTH t.stack = LENGTH t'_stack ∧ t'.stack_space = t.stack_space ∧ (*Rest of stack is unchanged*) DROP (t'.stack_space+tar+n) t'_stack = DROP (t.stack_space+tar+n) t.stack ∧ (*Copying the first frame*) let stack' = DROP (t'.stack_space + tar) t'_stack in let stack = DROP (t.stack_space + tar) t.stack in ∀x. x < n ⇒ EL (x + offset) stack = EL (x) stack' -/
theorem evaluate_stack_move : ∀ n tar (t : stackSem.state α C F) offset,
    t.use_stack = true ∧ t.stack_space + tar + n + offset ≤ t.stack.length ∧ n ≤ offset →
    ∃ t', stackSem.evaluate (stack_move n tar offset k .Skip,t) = (none,t') ∧
      ∃ t'_stack t'_regs, t' = {t with stack := t'_stack, regs := t'_regs} ∧
        (∀ i, i ≠ k → stackSem.get_var i t' = stackSem.get_var i t) ∧
        t.stack.length = t'_stack.length ∧ t'.stack_space = t.stack_space ∧
        DROP (t'.stack_space+tar+n) t'_stack = DROP (t.stack_space+tar+n) t.stack ∧
        (let stack' := DROP (t'.stack_space+tar) t'_stack
         let stack := DROP (t.stack_space+tar) t.stack
         ∀ x, x < n → EL (x+offset) stack = EL x stack') :=
  Aux.M13PartM.evaluate_stack_move

/- HOL4: ∀a b c d prog (t:('a,'c,'ffi)stackSem$state). evaluate (stack_move a b c d prog,t) = evaluate (Seq prog (stack_move a b c d Skip),t) -/
theorem evaluate_stack_move_seq : ∀ a b c d prog (t : stackSem.state α C F),
    stackSem.evaluate (stack_move a b c d prog,t) = stackSem.evaluate (.Seq prog (stack_move a b c d .Skip),t) :=
  Aux.M13PartM.ev_stack_move_seq

/- HOL4: pop_env s = SOME s' ⇒ s.ffi = s'.ffi -/
theorem pop_env_ffi (s s' : wordSem.state α C F) : wordSem.pop_env s = some s' → s.ffi = s'.ffi := by
  intro h
  unfold wordSem.pop_env at h
  cases hs : s.stack with
  | nil => simp [hs] at h
  | cons fr xs =>
      cases fr with
      | StackFrame m e0 e handler =>
          cases handler <;> simp [hs] at h
          all_goals cases h; rfl

/- HOL4: stack_rel k whandler (StackFrame n l0 l NONE::wstack) shandler sstack len bs (f'::lens) ⇒ stack_rel k whandler wstack shandler (DROP (f'+1) sstack) len bs lens -/
theorem stack_rel_DROP_NONE {wstack : List (wordSem.stack_frame α)} :
    stack_rel k whandler (.StackFrame n l0 l none :: wstack) shandler sstack len bs (f'::lens) →
    stack_rel k whandler wstack shandler (DROP (f'+1) sstack) len bs lens := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.stack_rel_DROP_NONE

/- HOL4: stack_rel k whandler (StackFrame n l0 l (SOME (whandler',b,c))::wstack) shandler sstack len bs (f'::lens) ⇒ stack_rel k whandler' wstack (SOME(EL 2 sstack)) (DROP (f'+4) sstack) len bs lens -/
theorem stack_rel_DROP_SOME {wstack : List (wordSem.stack_frame α)} :
    stack_rel k whandler (.StackFrame n l0 l (some (whandler',b,c)) :: wstack) shandler sstack len bs (f'::lens) →
    stack_rel k whandler' wstack (some (EL 2 sstack)) (DROP (f'+4) sstack) len bs lens := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.stack_rel_DROP_SOME

/- HOL4: n ≠ 0 ⇒ let reg = LAST (GENLIST (λx. 2 * (x+1)) n) in reg ≠ 0 ∧ EVEN reg -/
theorem LAST_GENLIST_evens {n : Nat} : n ≠ 0 →
    (let reg := LAST (GENLIST (fun x => 2*(x+1)) n); reg ≠ 0 ∧ EVEN reg) := by
  intro hn
  induction n with
  | zero => contradiction
  | succ n ih =>
      have hs : ∀ (l : List Nat) (x : Nat), LAST (SNOC x l) = x := by
        intro l
        induction l with
        | nil => intro x; rfl
        | cons y ys ih =>
            intro x
            cases ys with
            | nil => rfl
            | cons z zs => simpa [SNOC, LAST] using ih x
      dsimp
      rw [GENLIST, hs]
      have he : ∀ m : Nat, HOL.EVEN (2*m) := by
        intro m
        induction m with
        | zero => simp [HOL.EVEN]
        | succ m ih =>
            simpa [Nat.mul_succ, HOL.EVEN] using ih
      constructor
      · omega
      · apply he

/- HOL4: stack_rel k whandler (StackFrame n l0 l NONE::wstack) shandler sstack len bs (f'::lens) ⇒ f'+1 ≤ LENGTH sstack -/
theorem stack_rel_cons_LEN_NONE {wstack : List (wordSem.stack_frame α)} :
    stack_rel k whandler (.StackFrame n l0 l none :: wstack) shandler sstack len bs (f'::lens) →
    f'+1 ≤ sstack.length := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.stack_rel_cons_LEN_NONE

/- HOL4: stack_rel k whandler (StackFrame n l0 l (SOME(a,b,c))::wstack) shandler sstack len bs (f'::lens) ⇒ f'+4 ≤ LENGTH sstack -/
theorem stack_rel_cons_LEN_SOME {wstack : List (wordSem.stack_frame α)} :
    stack_rel k whandler (.StackFrame n l0 l (some (a,b,c)) :: wstack) shandler sstack len bs (f'::lens) →
    f'+4 ≤ sstack.length := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.stack_rel_cons_LEN_SOME

/- HOL4: stack_rel k whandler (StackFrame n l0 l opt::t'') shandler rest_of_stack len bitmaps (f'::lens) ==> the (f' + 1) n = (f' + 1) -/
theorem stack_rel_cons_locals_size {t'' : List (wordSem.stack_frame α)} :
    stack_rel k whandler (.StackFrame n l0 l opt :: t'') shandler rest_of_stack len bitmaps (f'::lens) →
    n.getD (f'+1) = f'+1 := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.stack_rel_cons_locals_size

/- HOL4: IS_SOME (OPTION_MAP2 f A B) <=> (IS_SOME A /\ IS_SOME B) -/
theorem IS_SOME_OPTION_MAP2_EQ {β γ δ : Type} (f : β → γ → δ) (A : Option β) (B : Option γ) :
    IS_SOME (OPTION_MAP2 f A B) ↔ IS_SOME A ∧ IS_SOME B := by
  cases A <;> cases B <;> simp [OPTION_MAP2, IS_SOME]

/- HOL4: a ≤ LENGTH ls ∧ b ≤ a ⇒ DROP (a-b) ls = (DROP(a-b) (TAKE a ls))++ DROP a ls -/
theorem DROP_SUB {β : Type} {a b : Nat} {ls : List β} :
    a ≤ ls.length ∧ b ≤ a → DROP (a-b) ls = DROP (a-b) (TAKE a ls) ++ DROP a ls := by
  intro h
  calc
    DROP (a-b) ls = DROP (a-b) (TAKE a ls ++ DROP a ls) := by rw [List.take_append_drop]
    _ = DROP (a-b) (TAKE a ls) ++ DROP a ls := by
      change List.drop (a-b) (List.take a ls ++ List.drop a ls) = _
      rw [List.drop_append, List.length_take_of_le h.1]
      simp [Nat.sub_eq_zero_of_le h.2]

/- HOL4: ∀a ls b. b ≤ a ∧ a = LENGTH ls ⇒ ∃rest. DROP (a-b) ls = rest ∧ LENGTH rest = b -/
theorem DROP_SUB2 {β : Type} : ∀ a (ls : List β) b,
    b ≤ a ∧ a = ls.length → ∃ rest, DROP (a-b) ls = rest ∧ rest.length = b := by
  intro a ls b h
  have ha : a = ls.length := h.2
  rw [ha]
  refine ⟨DROP (ls.length-b) ls, rfl, ?_⟩
  rw [List.length_drop]
  exact Nat.sub_sub_self (by omega)

/- HOL4: 3 ≤ t.stack_space ∧ state_rel ac k 0 0 (push_env x' NONE s with <|locals:=LN; locals_size:=SOME 0|>) t (f'::lens) 0 ∧ loc_check t.code (x''2,x''3) ⇒ ∃t':('a,'c,'ffi)stackSem$state. evaluate(PushHandler F (x''2:num) (x''3:num) (k,f:num,f'),t) = (NONE,t') ∧ t' = t with <|stack_space:=t'.stack_space; regs:=t'.regs;stack:=t'.stack;store:=t'.store|> ∧ (∀n. n < LENGTH t.stack - t.stack_space ⇒ EL n (DROP t.stack_space t.stack) = EL (n+3) (DROP t'.stack_space t'.stack)) ∧ (∀i. i ≠ k ⇒ get_var i t' = get_var i t) ∧ t'.stack_space +3 = t.stack_space ∧ LENGTH t'.stack = LENGTH t.stack ∧ state_rel ac k 0 0 (push_env x' (SOME (x''0,x''1:wordLang$prog,x''2,x''3)) s with <|locals:=LN; locals_size:=SOME 0|>) t' (f'::lens) 0 -/
theorem evaluate_PushHandler :
    3 ≤ t.stack_space ∧
      state_rel ac k 0 0 {wordSem.push_env x' none s with locals := LN, locals_size := some 0} t (f'::lens) 0 ∧
      stackSem.loc_check (α := metadata) t.code (x''2,x''3) →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (PushHandler false x''2 x''3 (k,f,f'),t) = (none,t') ∧
      t' = {t with stack_space := t'.stack_space, regs := t'.regs, stack := t'.stack, store := t'.store} ∧
      (∀ n, n < t.stack.length - t.stack_space → EL n (DROP t.stack_space t.stack) = EL (n+3) (DROP t'.stack_space t'.stack)) ∧
      (∀ i, i ≠ k → stackSem.get_var i t' = stackSem.get_var i t) ∧
      t'.stack_space+3 = t.stack_space ∧ t'.stack.length = t.stack.length ∧
      state_rel ac k 0 0 {wordSem.push_env x' (some (x''0,x''1,x''2,x''3)) s with locals := LN, locals_size := some 0} t' (f'::lens) 0 := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.evaluate_PushHandler

/- HOL4: ∀(t:('a,'c,'ffi)stackSem$state). evaluate (PushHandler F a b (k,f:num,f':num),t with clock:=clk) = (FST (evaluate(PushHandler F a b (k,f:num,f':num),t:('a,'c,'ffi)stackSem$state)), (SND (evaluate(PushHandler F a b (k,f:num,f':num),t)) with clock:=clk)) -/
theorem evaluate_PushHandler_clock : ∀ (t : stackSem.state α C F),
    stackSem.evaluate (PushHandler false a b (k,f,f'),{t with clock := clk}) =
      ((stackSem.evaluate (PushHandler false a b (k,f,f'),t)).1,
       {(stackSem.evaluate (PushHandler false a b (k,f,f'),t)).2 with clock := clk}) :=
  fun t => Aux.M13PartM.clkFree_PushHandler a b (k,f,f') t clk

/- HOL4: ∀(t:('a,'c,'ffi)stackSem$state). let prog = PopHandler F (k,f:num,f':num) Skip in evaluate (prog,t with clock:=clk) = (FST (evaluate(prog,t:('a,'c,'ffi)stackSem$state)), (SND (evaluate(prog,t)) with clock:=clk)) -/
theorem evaluate_PopHandler_clock : ∀ (t : stackSem.state α C F),
    let prog := PopHandler false (k,f,f') .Skip
    stackSem.evaluate (prog,{t with clock := clk}) =
      ((stackSem.evaluate (prog,t)).1,{(stackSem.evaluate (prog,t)).2 with clock := clk}) :=
  fun t => Aux.M13PartM.clkFree_PopHandler (k,f,f') Aux.M13PartM.clkFree_Skip t clk

/- HOL4: ∀prog (t:('a,'c,'ffi)stackSem$state). evaluate (PopHandler F (k,f,f') prog,t) = evaluate (Seq (PopHandler F (k,f,f') Skip) prog,t) -/
theorem evaluate_PopHandler_seq : ∀ prog (t : stackSem.state α C F),
    stackSem.evaluate (PopHandler false (k,f,f') prog,t) = stackSem.evaluate (.Seq (PopHandler false (k,f,f') .Skip) prog,t) :=
  Aux.M13PartM.ev_PopHandler_seq (k,f,f')

/- HOL4: ALL_DISTINCT (MAP FST ls) ⇒ (MEM x (toAList (fromAList ls)) ⇔ MEM x ls) -/
theorem ALL_DISTINCT_MEM_toAList_fromAList {β : Type} {ls : List (Nat × β)} {x : Nat × β} :
    ALL_DISTINCT (MAP Prod.fst ls) → (MEM x (sptree.toAList (sptree.fromAList ls)) ↔ MEM x ls) :=
  Aux.M13PartM.ALL_DISTINCT_MEM_toAList_fromAList

/- HOL4: state_rel ac k f f' s t lens extra ⇒ domain s.code ⊆ domain t.code -/
theorem state_rel_code_domain : state_rel ac k f f' s t lens extra → SUBSET (sptree.domain s.code) (sptree.domain t.code) := by
  intro h
  unfold state_rel at h
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,hd,_⟩
  intro n hn
  rw [hd]
  simp [HOL.INSERT, hn]

/- HOL4: !xs p. get_labels (wStackLoad xs p) = get_labels p -/
theorem get_labels_wStackLoad : ∀ xs p, stackSem.get_labels (wStackLoad xs p) = stackSem.get_labels p := by
  intro xs
  induction xs with
  | nil => intro p; rfl
  | cons x xs ih =>
      intro p
      funext z
      change (stackSem.get_labels (.Seq (.StackLoad x.1 x.2) (wStackLoad xs p))) z = (stackSem.get_labels p) z
      simp only [stackSem.get_labels, HOL.UNION]
      change (False ∨ get_labels (wStackLoad xs p) z) = get_labels p z
      apply propext
      constructor
      · intro hz
        rcases hz with ⟨⟩ | hz
        · contradiction
        · exact (congrArg (fun q => q z) (ih p)).mp hz
      · intro hz
        exact Or.inr ((congrArg (fun q => q z) (ih p)).mpr hz)

/- HOL4: subspt s t ⇒ loc_check s ⊆ loc_check t -/
theorem loc_check_SUBSET {β : Type} {s t : HOL.num_map (stackLang.prog × β)} :
    sptree.subspt s t → SUBSET (stackSem.loc_check s)
      (stackSem.loc_check t) :=
  Aux.M13PartM.loc_check_SUBSET

/- HOL4: ∀ac perf k ps bm ps' bm'. compile_word_to_stack ac perf k ps bm = (ps',bm') ⇒ MAP FST ps' = MAP FST ps -/
theorem MAP_FST_compile_word_to_stack : ∀ ac perf k ps bm ps' bm',
    compile_word_to_stack ac perf k ps bm = (ps',bm') → MAP Prod.fst ps' = MAP Prod.fst ps :=
  Aux.M13PartM.MAP_FST_compile_word_to_stack

/- HOL4: ∀a bs c q bs'. wLive bits a bs c = (q,bs')  ∧ LENGTH (append (FST bs)) ≤ SND bs ⇒ LENGTH (append (FST bs')) ≤ SND bs' ∧ SND bs - LENGTH (append (FST bs)) = SND bs' - LENGTH (append (FST bs')) -/
theorem wLive_LENGTH : ∀ a bs c q bs',
    wLive bits a bs c = (q,bs') ∧ (misc.append bs.1).length ≤ bs.2 →
    (misc.append bs'.1).length ≤ bs'.2 ∧ bs.2 - (misc.append bs.1).length = bs'.2 - (misc.append bs'.1).length :=
  Aux.M13PartM.wLive_LENGTH

/- HOL4: ∀ac perf c1 bs r q1 bs'. comp ac perf c1 bs r = (q1,bs') ∧ LENGTH (append (FST bs)) ≤ SND bs ⇒ LENGTH (append (FST bs')) ≤ SND bs' ∧ SND bs - LENGTH (append (FST bs)) = SND bs' - LENGTH (append (FST bs')) -/
theorem comp_IMP_LENGTH : ∀ ac perf c1 bs r q1 bs',
    comp ac perf c1 bs r = (q1,bs') ∧ (misc.append bs.1).length ≤ bs.2 →
    (misc.append bs'.1).length ≤ bs'.2 ∧ bs.2 - (misc.append bs.1).length = bs'.2 - (misc.append bs'.1).length :=
  Aux.M13PartM.comp_IMP_LENGTH

/- HOL4: compile_prog ac perf prog arg reg (bm,i) = (prog',fs',bm',i') ∧ LENGTH (append bm) ≤ i ⇒ LENGTH (append bm') ≤ i' ∧ i - LENGTH (append bm) = i' - LENGTH (append bm') -/
theorem compile_prog_LENGTH {prog : wordLang.prog} {reg : Nat} : compile_prog ac perf prog arg reg (bm,i) = (prog',fs',bm',i') ∧ (misc.append bm).length ≤ i →
    (misc.append bm').length ≤ i' ∧ i - (misc.append bm).length = i' - (misc.append bm').length :=
  Aux.M13PartM.compile_prog_LENGTH

/- HOL4: !code k bm i progs fs bm' i'. compile_word_to_stack ac perf k code (bm,i) = (progs,fs,bm',i') /\ LENGTH (append bm) ≤ i ⇒ LENGTH (append bm') ≤ i' ∧ i - LENGTH (append bm) = i' - LENGTH (append bm') -/
theorem compile_word_to_stack_IMP_LENGTH : ∀ code k bm i progs fs bm' i',
    compile_word_to_stack ac perf k code (bm,i) = (progs,fs,bm',i') ∧ (misc.append bm).length ≤ i →
    (misc.append bm').length ≤ i' ∧ i - (misc.append bm).length = i' - (misc.append bm').length :=
  Aux.M13PartM.compile_word_to_stack_IMP_LENGTH

/- HOL4: word_to_stack$compile c F p = (bitmaps,c2,prog1) ==> (case bitmaps of [] => F | h::v1 => 4n = h) ∧ c2.bitmaps_length = LENGTH bitmaps -/
theorem compile_word_to_stack_bitmaps : word_to_stack.compile c false p = (bitmaps,c2,prog1) →
    (match bitmaps with | [] => False | h::_ => 4 = h) ∧ c2.bitmaps_length = bitmaps.length :=
  Aux.M13PartM.compile_word_to_stack_bitmaps

/- HOL4: !code k bs i progs fs bs' i' n arg_count word_prog md x. compile_word_to_stack ac perf k code (bs,i) = (progs,fs,bs',i') /\ ALOOKUP code n = SOME (arg_count,word_prog,md) /\ LENGTH (append bs) ≤ i ∧ i - LENGTH (append bs) ≤ LENGTH x ∧ isPREFIX (MAP n2w (append bs')) (DROP (i - LENGTH (append bs)) x) ⇒ ∃bs i bs2 i2 f stack_prog. compile_prog ac perf word_prog arg_count k (bs,i) = (stack_prog,f,(bs2,i2)) ∧ LENGTH (append bs) ≤ i ∧ i - LENGTH (append bs) ≤ LENGTH x ∧ isPREFIX (MAP n2w (append bs2)) (DROP (i - LENGTH (append bs)) x) ∧ ALOOKUP progs n = SOME (stack_prog,md) -/
theorem compile_word_to_stack_IMP_ALOOKUP : ∀ code k bs i progs fs bs' i' n arg_count word_prog md (x : List (word α)),
    compile_word_to_stack ac perf k code (bs,i) = (progs,fs,bs',i') ∧
      ALOOKUP code n = some (arg_count,word_prog,md) ∧ (misc.append bs).length ≤ i ∧
      i - (misc.append bs).length ≤ x.length ∧
      isPREFIX (MAP n2w (misc.append bs')) (DROP (i - (misc.append bs).length) x) →
    ∃ bs i bs2 i2 f stack_prog,
      compile_prog ac perf word_prog arg_count k (bs,i) = (stack_prog,f,(bs2,i2)) ∧
      (misc.append bs).length ≤ i ∧ i - (misc.append bs).length ≤ x.length ∧
      isPREFIX (MAP n2w (misc.append bs2)) (DROP (i - (misc.append bs).length) x) ∧
      ALOOKUP progs n = some (stack_prog,md) :=
  Aux.M13PartM.compile_word_to_stack_IMP_ALOOKUP

/- HOL4: FST (comp c perf (PtrEq dst v1 v2 tw fw) bs (k,f,f')) = let r1 = v1 DIV 2; r2 = v2 DIV 2; d = dst DIV 2; x1 = (if r1 < k then r1 else k); x2 = (if r2 < k then r2 else k + 1); g = (λd. If Equal x1 (Reg x2) (const_inst d tw) (const_inst d fw)) in wStackLoad ((if r1 < k then [] else [(k,f-1-(r1-k))]) ++ (if r2 < k then [] else [(k+1,f-1-(r2-k))])) (if d < k then g d else Seq (g k) (StackStore k (f-1-(d-k)))) -/
theorem comp_PtrEq_eq : (comp c perf (.PtrEq dst v1 v2 tw fw) bs (k,f,f')).1 =
    (let r1 := v1 / 2
     let r2 := v2 / 2
     let d := dst / 2
     let x1 := if r1 < k then r1 else k
     let x2 := if r2 < k then r2 else k+1
     let g := fun d => stackLang.If .Equal x1 (.Reg x2) (const_inst d tw) (const_inst d fw)
     wStackLoad ((if r1 < k then [] else [(k,f-1-(r1-k))]) ++ (if r2 < k then [] else [(k+1,f-1-(r2-k))]))
       (if d < k then g d else .Seq (g k) (.StackStore k (f-1-(d-k))))) :=
  Aux.M13PartM.comp_PtrEq_eq

/- HOL4: FST kf + 1 < c.reg_count - LENGTH c.avoid_regs ⇒ stack_asm_name c (FST (comp c perf (PtrEq dst v1 v2 tw fw) bs kf)) -/
theorem comp_PtrEq_stack_asm_name {c : asm_config} {kf : Nat × Nat × Nat} : kf.1+1 < c.reg_count - c.avoid_regs.length →
    stackProps.stack_asm_name c (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 :=
  Aux.M13PartM.comp_PtrEq_stack_asm_name

/- HOL4: FST kf + 1 < c.reg_count - LENGTH c.avoid_regs ⇒ stack_asm_remove c (FST (comp c perf (PtrEq dst v1 v2 tw fw) bs kf)) -/
theorem comp_PtrEq_stack_asm_remove {c : asm_config} {kf : Nat × Nat × Nat} : kf.1+1 < c.reg_count - c.avoid_regs.length →
    stackProps.stack_asm_remove c (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 :=
  Aux.M13PartM.comp_PtrEq_stack_asm_remove

/- HOL4: alloc_arg (FST (comp c perf (PtrEq dst v1 v2 tw fw) bs kf)) -/
theorem comp_PtrEq_alloc_arg : stackProps.alloc_arg (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 :=
  Aux.M13PartM.comp_PtrEq_alloc_arg

/- HOL4: reg_bound (FST (comp c perf (PtrEq dst v1 v2 tw fw) bs kf)) (FST kf + 2) -/
theorem comp_PtrEq_reg_bound {kf : Nat × Nat × Nat} : stackProps.reg_bound (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 (kf.1+2) :=
  Aux.M13PartM.comp_PtrEq_reg_bound

/- HOL4: call_args (FST (comp c perf (PtrEq dst v1 v2 tw fw) bs kf)) a b d e g -/
theorem comp_PtrEq_call_args : stackProps.call_args (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 a b d e g :=
  Aux.M13PartM.comp_PtrEq_call_args

/- HOL4: get_code_labels (FST (comp c perf (PtrEq dst v1 v2 tw fw) bs kf)) = {} -/
theorem comp_PtrEq_get_code_labels : stackProps.get_code_labels (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 = EMPTY :=
  Aux.M13PartM.comp_PtrEq_get_code_labels

/- HOL4: stackProps$no_install (FST (comp c perf (PtrEq dst v1 v2 tw fw) bs kf)) -/
theorem comp_PtrEq_no_install : stackProps.no_install (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 :=
  Aux.M13PartM.comp_PtrEq_no_install

/- HOL4: no_shmemop (FST (comp c perf (PtrEq dst v1 v2 tw fw) bs kf)) -/
theorem comp_PtrEq_no_shmemop : stackProps.no_shmemop (comp c perf (.PtrEq dst v1 v2 tw fw) bs kf).1 :=
  Aux.M13PartM.comp_PtrEq_no_shmemop

/- HOL4: ∀v v1 k f f' res s1 t bs n bs' n' sprog lens.
    evaluate (v,v1) = (res,s1) ∧ res ≠ SOME Error ∧ state_rel ac k f f' v1 t lens 0 ∧
    post_alloc_conventions (dimindex (:α)) k v ∧ flat_exp_conventions v ∧ comp ac F v (bs,n) (k,f,f') = (sprog,bs',n') ∧
    LENGTH (append bs) ≤ n ∧ n − LENGTH (append bs) ≤ LENGTH t.bitmaps ∧
    MAP n2w (append bs') ≼ DROP (n − LENGTH (append bs)) t.bitmaps ∧ get_labels sprog ⊆ loc_check t.code ∧
    max_var (dimindex (:α)) v < 2 * f' + 2 * k ⇒
    ∃ck t1 res1. evaluate (sprog,t with clock := t.clock + ck) = (res1,t1) ∧
      if OPTION_MAP compile_result res ≠ res1 then
        res1 = SOME (Halt (Word 2w)) ∧ t1.ffi.io_events ≼ s1.ffi.io_events ∧ the (s1.stack_limit + 1) s1.stack_max > s1.stack_limit
      else case res of
        NONE => state_rel ac k f f' s1 t1 lens 0
      | SOME (Result v8 ys) => state_rel ac k 0 0 s1 t1 lens (LENGTH ys − (k − 1)) ∧
          ∀i. i < LENGTH ys ⇒ if i + 1 < k then FLOOKUP t1.regs (i + 1) = SOME ys❲i❳
          else LLOOKUP (DROP t1.stack_space t1.stack) (LENGTH ys − (i + 1)) = SOME ys❲i❳
      | SOME (Exception v10 y) => ∃l0 l. state_rel ac k 0 0 (push_locals l0 l s1) t1 (LASTN (v1.handler + 1) lens) 0 ∧
          s1.locals = union (fromAList l) (fromAList l0) ∧ FLOOKUP t1.regs 1 = SOME y
      | SOME (Break v12) => state_rel ac k f f' s1 t1 lens 0
      | SOME (Continue v13) => state_rel ac k f f' s1 t1 lens 0
      | SOME TimeOut => s1.ffi = t1.ffi ∧ s1.clock = t1.clock
      | SOME NotEnoughSpace => s1.ffi = t1.ffi ∧ s1.clock = t1.clock
      | SOME (FinalFFI v14) => s1.ffi = t1.ffi ∧ s1.clock = t1.clock
      | SOME Error => s1.ffi = t1.ffi ∧ s1.clock = t1.clock -/
theorem comp_correct : ∀ v (v1 : wordSem.state α (Nat × C) F) k f f' res s1 t bs n bs' n' sprog lens,
    wordSem.evaluate (v,v1) = (res,s1) ∧ res ≠ some .Error ∧ state_rel ac k f f' v1 t lens 0 ∧
      wordConvs.post_alloc_conventions (dimindex α) k v ∧ wordConvs.flat_exp_conventions v ∧
      comp ac false v (bs,n) (k,f,f') = (sprog,bs',n') ∧ (misc.append bs).length ≤ n ∧
      n - (misc.append bs).length ≤ t.bitmaps.length ∧
      isPREFIX (MAP n2w (misc.append bs')) (DROP (n - (misc.append bs).length) t.bitmaps) ∧
      SUBSET (stackSem.get_labels sprog) (stackSem.loc_check (α := metadata) t.code) ∧
      wordLang.max_var (dimindex α) v < 2*f'+2*k →
    ∃ ck t1 res1, stackSem.evaluate (sprog,{t with clock := t.clock+ck}) = (res1,t1) ∧
      (if OPTION_MAP compile_result res ≠ res1 then
        res1 = some (.Halt (.Word 2)) ∧ isPREFIX t1.ffi.io_events s1.ffi.io_events ∧
          s1.stack_max.getD (s1.stack_limit+1) > s1.stack_limit
       else match res with
        | none => state_rel ac k f f' s1 t1 lens 0
        | some (.Result _ ys) => state_rel ac k 0 0 s1 t1 lens (ys.length-(k-1)) ∧
            ∀ i, i < ys.length → if i+1 < k then HOL.FLOOKUP t1.regs (i+1) = some (EL i ys)
              else misc.LLOOKUP (DROP t1.stack_space t1.stack) (ys.length-(i+1)) = some (EL i ys)
        | some (.Exception _ y) => ∃ l0 l, state_rel ac k 0 0 (push_locals l0 l s1) t1 (LASTN (v1.handler+1) lens) 0 ∧
            s1.locals = sptree.union (sptree.fromAList l) (sptree.fromAList l0) ∧ HOL.FLOOKUP t1.regs 1 = some y
        | some (.Break _) => state_rel ac k f f' s1 t1 lens 0
        | some (.Continue _) => state_rel ac k f f' s1 t1 lens 0
        | some .TimeOut | some .NotEnoughSpace | some (.FinalFFI _) | some .Error => s1.ffi = t1.ffi ∧ s1.clock = t1.clock) := by
  have hy : Aux.M13PartM.Hyps α C F := by
    refine ⟨?_, ?_, ?_⟩
    · set_option smartUnfolding false in with_unfolding_all exact evaluate_wLive
    · set_option smartUnfolding false in with_unfolding_all exact alloc_IMP_alloc
    · set_option smartUnfolding false in with_unfolding_all exact alloc_IMP_alloc2
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.comp_correct hy

/- HOL4: ∀ws. LENGTH ws < dimindex (:α) ⇒ (bitmap_chunk_bits ws : 'a word) ' (LENGTH ws) ∧ ∀i. LENGTH ws < i ∧ i < dimindex (:'a) ⇒ ~(bitmap_chunk_bits ws : 'a word) ' i -/
theorem chunk_to_bits_bound : ∀ ws, ws.length < dimindex α →
    fcp_index (bitmap_chunk_bits (α := α) ws) ws.length ∧
    ∀ i, ws.length < i ∧ i < dimindex α → ¬ fcp_index (bitmap_chunk_bits (α := α) ws) i := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.chunk_to_bits_bound

/- HOL4: bitmap_chunk_bits ((b,w)::words) ' 0 ⇔ b -/
theorem chunk_to_bits_0 : fcp_index (bitmap_chunk_bits (α := α) ((b,w)::words)) 0 ↔ b = true := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.chunk_to_bits_0 (w := w)

/- HOL4: ∀words xs a off ys dm m. LENGTH words < dimindex (:α) ∧ const_addresses a words dm ⇒ copy_words_for_pattern (bitmap_chunk_bits words) (LENGTH xs) (a:'a word) off (xs ++ MAP (i2w o SND) words ++ ys) dm m = SOME (LENGTH xs + LENGTH words, a + bytes_in_word * n2w (LENGTH words), const_writes a off (MAP (λ(b,i). (b,i2w i)) words) m) -/
theorem copy_words_for_pattern_thm : ∀ words xs (a off : word α) ys dm m,
    words.length < dimindex α ∧ wordSem.const_addresses a words dm →
    stackSem.copy_words_for_pattern (bitmap_chunk_bits words) xs.length a off (xs ++ MAP (i2w ∘ Prod.snd) words ++ ys) dm m =
      some (xs.length + words.length, a + bytes_in_word * n2w words.length,
        wordSem.const_writes a off (MAP (fun (b,i) => (b = true,i2w i)) words) m) := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.copy_words_for_pattern_thm

/- HOL4: LENGTH words < dimindex (:α) ∧ good_dimindex (:α) ⇒ word_msb (bitmap_chunk_bits words : 'a word) = (LENGTH words = dimindex (:α) − 1) -/
theorem word_msb_bitmap_chunk_bits : words.length < dimindex α ∧ misc.good_dimindex α →
    (word_msb (bitmap_chunk_bits (α := α) words) ↔ words.length = dimindex α - 1) := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.word_msb_bitmap_chunk_bits

/- HOL4: const_addresses a words dm ∧ good_dimindex (:α) ∧ LENGTH words < dimindex (:α) ⇒ copy_words (LENGTH xs) a off (xs ++ bitmap_chunk words ++ ys) dm m = if LENGTH words = dimindex (:α) - 1 then copy_words (LENGTH xs + (LENGTH words + 1)) (a + bytes_in_word * n2w (LENGTH words)) off (xs ++ bitmap_chunk words ++ ys) dm (const_writes a off (MAP (λ(b,i). (b,i2w i)) words) m) else SOME (a + bytes_in_word * n2w (LENGTH words), const_writes (a:'a word) off (MAP (λ(b,i). (b,i2w i)) words) m) -/
theorem copy_words {words : List (Prop × Int)} {a off : word α} :
    wordSem.const_addresses a words dm ∧ misc.good_dimindex α ∧ words.length < dimindex α →
    stackSem.copy_words xs.length a off (xs ++ bitmap_chunk words ++ ys) dm m =
      (if words.length = dimindex α - 1 then
        stackSem.copy_words (xs.length + (words.length+1)) (a + bytes_in_word*n2w words.length) off
          (xs ++ bitmap_chunk words ++ ys) dm (wordSem.const_writes a off (MAP (fun (b,i) => (b,i2w i)) words) m)
       else some (a + bytes_in_word*n2w words.length, wordSem.const_writes a off (MAP (fun (b,i) => (b,i2w i)) words) m)) := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.copy_words

/- HOL4: ∀h t a off m. const_writes a off (h ++ t) m = const_writes (a + bytes_in_word * n2w (LENGTH h)) off t (const_writes a off h m) -/
theorem const_writes_append : ∀ h t (a off : word α) m,
    wordSem.const_writes a off (h++t) m = wordSem.const_writes (a+bytes_in_word*n2w h.length) off t (wordSem.const_writes a off h m) :=
  Aux.M13PartM.const_writes_append

/- HOL4: ∀xs ys dm a. const_addresses a (xs ++ ys) dm ⇔ const_addresses a xs dm ∧ const_addresses (a + bytes_in_word * n2w (LENGTH xs)) ys dm -/
theorem const_addresses_append {β : Type} : ∀ (xs ys : List β) dm (a : word α),
    wordSem.const_addresses a (xs++ys) dm ↔ wordSem.const_addresses a xs dm ∧ wordSem.const_addresses (a+bytes_in_word*n2w xs.length) ys dm :=
  Aux.M13PartM.const_addresses_append

/- HOL4: ∀words xs ys a off dm m. const_addresses a words dm ∧ good_dimindex (:'a) ⇒ copy_words (LENGTH xs) (a:'a word) off (xs ++ bitmap_consts words (LENGTH words) ++ ys) dm m = SOME (a + bytes_in_word * n2w (LENGTH words), const_writes a off (MAP (λ(b,i). (b,i2w i)) words) m) -/
theorem copy_words_correct : ∀ words xs ys (a off : word α) dm m,
    wordSem.const_addresses a words dm ∧ misc.good_dimindex α →
    stackSem.copy_words xs.length a off (xs ++ bitmap_consts words words.length ++ ys) dm m =
      some (a+bytes_in_word*n2w words.length, wordSem.const_writes a off (MAP (fun (b,i) => (b = true,i2w i)) words) m) := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.copy_words_correct

/- HOL4: !len k frame bits. stack_rel_aux len k frame bits ==> the (handler_val bits) (stack_size frame) = handler_val bits -/
theorem stack_rel_aux_stack_size {α β γ : Type} :
    ∀ len k (frame : List (wordSem.stack_frame α))
      (bits : List (Option (wordSem.word_loc β × wordSem.word_loc γ) × List Bool × List (wordSem.word_loc α))),
    stack_rel_aux len k frame bits → (wordSem.stack_size frame).getD (handler_val bits) = handler_val bits := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.stack_rel_aux_stack_size

/- HOL4: abs_stack bm (x::rest) [] l = NONE -/
theorem abs_stack_CONS_NIL {bm : List (word α)} : abs_stack bm (x::rest) [] l = none := by
  cases x <;> simp [abs_stack]

/- HOL4: a <= b ==> a + (b - a:num) = b -/
theorem SUB_ADD_EQ {a b : Nat} : a ≤ b → a + (b-a) = b := by omega

/- HOL4: !bitmaps wstack tstack lens astack. abs_stack bitmaps wstack tstack lens = SOME astack ==> handler_val astack = LENGTH tstack -/
theorem abs_stack_LENGTH {α β : Type} : ∀ (bitmaps : List (word α)) (wstack : List (wordSem.stack_frame β)) tstack lens astack,
    abs_stack bitmaps wstack tstack lens = some astack → handler_val astack = tstack.length := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.abs_stack_LENGTH

/- HOL4: abs_stack bs xs [] lens = SOME stack <=> F -/
theorem abs_stack_empty' {bs : List (word α)} : abs_stack bs xs [] lens = some stack ↔ False := by
  cases xs with
  | nil => cases lens <;> simp [abs_stack]
  | cons x xs => simp [abs_stack]

/- HOL4: state_rel ac k f f' s t lens extra  ⇒ ∃t':('a,'c,'ffi) stackSem$state. evaluate(const_inst (k + 1) i,t) = (NONE,t') ∧ t.clock = t'.clock ∧ state_rel ac k f f' s t' lens extra∧ LENGTH t'.stack = LENGTH t.stack /\ t'.stack_space = t.stack_space /\ stackSem$get_var (k + 1) t' = (SOME (Word (i2w i))) -/
theorem evaluate_const_inst : state_rel ac k f f' s t lens extra → ∃ t' : stackSem.state α C F,
    stackSem.evaluate (const_inst (k+1) i,t) = (none,t') ∧ t.clock = t'.clock ∧ state_rel ac k f f' s t' lens extra ∧
      t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space ∧ stackSem.get_var (k+1) t' = some (.Word (i2w i)) := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.evaluate_const_inst

/- HOL4: evaluate(const_inst k i,t with clock:= clk) = (I ## (\t. t with clock := clk)) (evaluate(const_inst k i,t)) -/
theorem evaluate_const_inst_clock (t : stackSem.state α C F) : stackSem.evaluate (const_inst k i,{t with clock := clk}) =
    HOL.PAIR_MAP HOL.I (fun t => {t with clock := clk}) (stackSem.evaluate (const_inst k i,t)) :=
  Aux.M13PartM.clkFree_const k i t clk

/- HOL4: ((?x. !y . (Abbrev (y = P)) ==> Q x y) <=> (!y. (Abbrev (y = P)) ==> ?x. Q x y)) -/
theorem EXISTS_PULL_FORALL1 {β γ : Type} (P : γ) (Q : β → γ → Prop) :
    (∃ x, ∀ y, Abbrev (y = P) → Q x y) ↔ (∀ y, Abbrev (y = P) → ∃ x, Q x y) := by
  simp [Abbrev]

/- HOL4: ((?x. !y z. P = (y, z) ==> Q x y z) <=> (!y z. P = (y, z) ==> ?x. Q x y z)) -/
theorem EXISTS_PULL_FORALL2 {β γ δ : Type} (P : γ × δ) (Q : β → γ → δ → Prop) :
    (∃ x, ∀ y z, P = (y,z) → Q x y z) ↔ (∀ y z, P = (y,z) → ∃ x, Q x y z) := by
  rcases P with ⟨p,q⟩
  simp

/- HOL4: ((?x. !y z a. P = (y, z, a) ==> Q x y z a) <=> (!y z a. P = (y, z, a) ==> ?x. Q x y z a)) -/
theorem EXISTS_PULL_FORALL3 {β γ δ ε : Type} (P : γ × δ × ε) (Q : β → γ → δ → ε → Prop) :
    (∃ x, ∀ y z a, P = (y,z,a) → Q x y z a) ↔ (∀ y z a, P = (y,z,a) → ∃ x, Q x y z a) := by
  rcases P with ⟨p,q,r⟩
  simp

/- HOL4: flat_exp_conventions (ShareInst op v exp) ==> (?ad.exp = Var ad) \/ (?ad offset. exp = Op Add [Var ad; Const offset]) -/
theorem flat_exp_conventions_ShareInst_exp_simp {exp : wordLang.exp} : wordConvs.flat_exp_conventions (.ShareInst op v exp) →
    (∃ ad, exp = .Var ad) ∨ (∃ ad offset, exp = .Op .Add [.Var ad,.Const offset]) := by
  intro h
  cases exp with
  | Var ad => exact Or.inl ⟨ad, rfl⟩
  | Const i => simp [wordConvs.flat_exp_conventions] at h
  | Lookup n => simp [wordConvs.flat_exp_conventions] at h
  | Load e => simp [wordConvs.flat_exp_conventions] at h
  | Op bop es =>
      cases bop with
      | Add =>
          cases es with
          | nil => simp [wordConvs.flat_exp_conventions] at h
          | cons head tail =>
              cases tail with
              | nil => simp [wordConvs.flat_exp_conventions] at h
              | cons second rest =>
                  cases rest with
                  | nil =>
                      cases head <;> cases second <;> simp [wordConvs.flat_exp_conventions] at h ⊢
                  | cons z zs => simp [wordConvs.flat_exp_conventions] at h
      | Sub => simp [wordConvs.flat_exp_conventions] at h
      | And => simp [wordConvs.flat_exp_conventions] at h
      | Or => simp [wordConvs.flat_exp_conventions] at h
      | Xor => simp [wordConvs.flat_exp_conventions] at h
  | Shift sh e1 e2 => simp [wordConvs.flat_exp_conventions] at h

/- HOL4: wordSem$word_exp s exp = SOME $ Word x <=> word_exp s (Op Add [exp;Const 0]) = SOME $ Word x -/
theorem word_exp_Op_Add_0 (s : wordSem.state α C F) (exp : wordLang.exp) :
    wordSem.word_exp s exp = some (.Word x) ↔ wordSem.word_exp s (.Op .Add [exp,.Const 0]) = some (.Word x) :=
  Aux.M13PartM.word_exp_Op_Add_0 s exp

/- HOL4: wordSem$evaluate (ShareInst op v (Var ad),s) = evaluate (ShareInst op v (Op Add [Var ad;Const 0]),s) -/
theorem evaluate_ShareInst_Var_eq_Op_Add (s : wordSem.state α C F) :
    wordSem.evaluate (.ShareInst op v (.Var ad),s) = wordSem.evaluate (.ShareInst op v (.Op .Add [.Var ad,.Const 0]),s) :=
  Aux.M13PartM.evaluate_ShareInst_Var_eq_Op_Add s

/- HOL4: share_inst op (2 * v) ad' s = (res,s1) /\ state_rel ac k f f' s t lens 0 /\ v < f' + k /\ k <= v /\ (op = Load \/ op = Load8 \/ op = Load16 \/ op = Load32) /\ res <> SOME Error ==> ?t1. sh_mem_op op k ad' t = (OPTION_MAP compile_result res, t1) /\ (((?f. (res = SOME $ wordSem$FinalFFI f) /\ (s1.ffi = t1.ffi) /\ (s1.clock = t1.clock))) \/ (res = NONE /\ state_rel ac k f f' s1 (t1 with stack := (LUPDATE (THE $ FLOOKUP t1.regs k) (t1.stack_space + (f + k - (v + 1))) t1.stack)) lens 0 /\ (?x. FLOOKUP t1.regs k = SOME x) /\ (t1.stack_space = t.stack_space) /\ (LENGTH t1.stack = LENGTH t.stack))) -/
theorem share_load_lemma1 {s1 : wordSem.state α (Nat × C) F} :
    wordSem.share_inst op (2*v) ad' s = (res,s1) ∧ state_rel ac k f f' s t lens 0 ∧ v < f'+k ∧ k ≤ v ∧
      (op = .Load ∨ op = .Load8 ∨ op = .Load16 ∨ op = .Load32) ∧ res ≠ some .Error →
    ∃ t1, stackSem.sh_mem_op op k ad' t = (OPTION_MAP compile_result res,t1) ∧
      ((∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock) ∨
         (res = none ∧ state_rel ac k f f' s1
         {t1 with stack := LUPDATE (THE (HOL.FLOOKUP t1.regs k)) (t1.stack_space+(f+k-(v+1))) t1.stack} lens 0 ∧
         (∃ x, HOL.FLOOKUP t1.regs k = some x) ∧ t1.stack_space = t.stack_space ∧ t1.stack.length = t.stack.length)) := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.share_load_lemma1

/- HOL4: share_inst op (2 * v) ad' s = (res,s1) /\ state_rel ac k f f' s t lens 0 /\ v < k /\ (op = Load \/ op = Load8 \/ op = Load16 \/ op = Load32) /\ res <> SOME Error ==> ?t1. sh_mem_op op v ad' t = (OPTION_MAP compile_result res, t1) /\ ((?f. (res = SOME $ wordSem$FinalFFI f) /\ (s1.ffi = t1.ffi) /\ (s1.clock = t1.clock)) \/ (res = NONE /\ state_rel ac k f f' s1 t1 lens 0)) -/
theorem share_load_lemma2 {s1 : wordSem.state α (Nat × C) F} :
    wordSem.share_inst op (2*v) ad' s = (res,s1) ∧ state_rel ac k f f' s t lens 0 ∧ v < k ∧
      (op = .Load ∨ op = .Load8 ∨ op = .Load16 ∨ op = .Load32) ∧ res ≠ some .Error →
    ∃ t1, stackSem.sh_mem_op op v ad' t = (OPTION_MAP compile_result res,t1) ∧
      ((∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock) ∨
       (res = none ∧ state_rel ac k f f' s1 t1 lens 0)) := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.share_load_lemma2

/- HOL4: share_inst op (2 * v) ad' s = (res,s1) /\ state_rel ac k f f' s t lens 0 /\ ~(v < k) /\ (op = Store \/ op = Store8 \/ op = Store16 \/ op = Store32) /\ res <> SOME Error ==> ?t1. sh_mem_op op (k + 1) ad' (t with regs := t.regs |+ (k+1,EL (t.stack_space + (f + k - (v + 1))) t.stack)) = (OPTION_MAP compile_result res,t1) /\ ((?fv. (res = SOME $ wordSem$FinalFFI fv) /\ (s1.ffi = t1.ffi) /\ (s1.clock = t1.clock)) \/ (res = NONE /\ state_rel ac k f f' s1 t1 lens 0)) -/
theorem share_store_lemma1 {s1 : wordSem.state α (Nat × C) F} :
    wordSem.share_inst op (2*v) ad' s = (res,s1) ∧ state_rel ac k f f' s t lens 0 ∧ ¬ v < k ∧
      (op = .Store ∨ op = .Store8 ∨ op = .Store16 ∨ op = .Store32) ∧ res ≠ some .Error →
    ∃ t1, stackSem.sh_mem_op op (k+1) ad'
      {t with regs := HOL.FUPDATE t.regs (k+1, EL (t.stack_space+(f+k-(v+1))) t.stack)} = (OPTION_MAP compile_result res,t1) ∧
      ((∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock) ∨
       (res = none ∧ state_rel ac k f f' s1 t1 lens 0)) := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.share_store_lemma1

/- HOL4: share_inst op (2 * v) ad' s = (res,s1) /\ state_rel ac k f f' s t lens 0 /\ v < k /\ (op = Store \/ op = Store8 \/ op = Store16 \/ op = Store32) /\ res <> SOME Error ==> ?t1. sh_mem_op op v ad' t = (OPTION_MAP compile_result res, t1) /\ ((?fv. (res = SOME $ wordSem$FinalFFI fv) /\ (s1.ffi = t1.ffi) /\ (s1.clock = t1.clock)) \/ (res = NONE /\ state_rel ac k f f' s1 t1 lens 0)) -/
theorem share_store_lemma2 {s1 : wordSem.state α (Nat × C) F} :
    wordSem.share_inst op (2*v) ad' s = (res,s1) ∧ state_rel ac k f f' s t lens 0 ∧ v < k ∧
      (op = .Store ∨ op = .Store8 ∨ op = .Store16 ∨ op = .Store32) ∧ res ≠ some .Error →
    ∃ t1, stackSem.sh_mem_op op v ad' t = (OPTION_MAP compile_result res,t1) ∧
      ((∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock) ∨
       (res = none ∧ state_rel ac k f f' s1 t1 lens 0)) := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.share_store_lemma2

/- HOL4: evaluate (ShareInst op (2 * v) (Op Add [Var (2 * ad);Const offset]),s) = (res,s1) /\ res <> SOME Error /\ state_rel ac k f f' s t lens 0 /\ v < f' + k /\ ad < f' + k /\ (op = Load \/ op = Load8 \/ op = Load16 \/ op = Load32) ==> ?ck t1. evaluate (wShareInst op (2 * v) (Addr (2 * ad) offset) (k,f,f'), t with clock := ck + t.clock) = (OPTION_MAP compile_result res,t1) /\ ((?fv. res = SOME (FinalFFI fv) /\ s1.ffi = t1.ffi /\ s1.clock = t1.clock) \/ (res = NONE /\ state_rel ac k f f' s1 t1 lens 0)) -/
theorem evaluate_ShareInst_Load :
    wordSem.evaluate (.ShareInst op (2*v) (.Op .Add [.Var (2*ad),.Const offset]),s) = (res,s1) ∧
      res ≠ some .Error ∧ state_rel ac k f f' s t lens 0 ∧ v < f'+k ∧ ad < f'+k ∧
      (op = .Load ∨ op = .Load8 ∨ op = .Load16 ∨ op = .Load32) →
    ∃ ck t1, stackSem.evaluate (wShareInst op (2*v) (.Addr (2*ad) offset) (k,f,f'),{t with clock := ck+t.clock}) =
      (OPTION_MAP compile_result res,t1) ∧
      ((∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock) ∨
       (res = none ∧ state_rel ac k f f' s1 t1 lens 0)) := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.evaluate_ShareInst_Load

/- HOL4: evaluate (ShareInst op (2 * v) (Op Add [Var (2 * ad);Const offset]),s) = (res,s1) /\ state_rel ac k f f' s t lens 0 /\ v < f' + k /\ ad < f' + k /\ res <> SOME Error /\ (op = Store \/ op = Store8 \/ op = Store16 \/ op = Store32) ==> ?ck t1. evaluate (wShareInst op (2 * v) (Addr (2 * ad) offset) (k,f,f'), t with clock := ck + t.clock) = (OPTION_MAP compile_result res,t1) /\ ((?fv. res = SOME (FinalFFI fv) /\ s1.ffi = t1.ffi /\ s1.clock = t1.clock) \/ (res = NONE /\ state_rel ac k f f' s1 t1 lens 0)) -/
theorem evaluate_ShareInst_Store :
    wordSem.evaluate (.ShareInst op (2*v) (.Op .Add [.Var (2*ad),.Const offset]),s) = (res,s1) ∧
      state_rel ac k f f' s t lens 0 ∧ v < f'+k ∧ ad < f'+k ∧ res ≠ some .Error ∧
      (op = .Store ∨ op = .Store8 ∨ op = .Store16 ∨ op = .Store32) →
    ∃ ck t1, stackSem.evaluate (wShareInst op (2*v) (.Addr (2*ad) offset) (k,f,f'),{t with clock := ck+t.clock}) =
      (OPTION_MAP compile_result res,t1) ∧
      ((∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock) ∨
       (res = none ∧ state_rel ac k f f' s1 t1 lens 0)) := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.evaluate_ShareInst_Store

/- HOL4: evaluate (ShareInst op (2 * v) (Op Add [Var (2 * ad);Const offset]),s) = (res,s1) /\ res <> SOME Error /\ state_rel ac k f f' s t lens 0 /\ v < f' + k /\ ad < f' + k ==> ?ck t1. evaluate (wShareInst op (2 * v) (Addr (2 * ad) offset) (k,f,f'), t with clock := ck + t.clock) = (OPTION_MAP compile_result res,t1) /\ ((res = NONE /\ state_rel ac k f f' s1 t1 lens 0) \/ (?fv. res = SOME (FinalFFI fv) /\ s1.ffi = t1.ffi /\ s1.clock = t1.clock)) -/
theorem evaluate_ShareInst_correct_lemma :
    wordSem.evaluate (.ShareInst op (2*v) (.Op .Add [.Var (2*ad),.Const offset]),s) = (res,s1) ∧
      res ≠ some .Error ∧ state_rel ac k f f' s t lens 0 ∧ v < f'+k ∧ ad < f'+k →
    ∃ ck t1, stackSem.evaluate (wShareInst op (2*v) (.Addr (2*ad) offset) (k,f,f'),{t with clock := ck+t.clock}) =
      (OPTION_MAP compile_result res,t1) ∧
      ((res = none ∧ state_rel ac k f f' s1 t1 lens 0) ∨
       (∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock)) := by
  set_option smartUnfolding false in with_unfolding_all exact Aux.M13PartM.evaluate_ShareInst_correct_lemma

/- HOL4: compile_prog ac perf word_prog x k bs = (stack_prog,fs,bs2) ==> x - k <= fs -/
theorem compile_prog_stack_size : compile_prog ac perf word_prog x k bs = (stack_prog,fs,bs2) → x-k ≤ fs :=
  Aux.M13PartM.compile_prog_stack_size

/- HOL4: a - b - (c - b) = a - MAX b c -/
theorem SUB_SUB_SUB_MAX {a b c : Nat} : a-b-(c-b) = a - max b c := by omega

/- HOL4: a <= b ==> MAX a b = b -/
theorem MAX_LE {a b : Nat} : a ≤ b → max a b = b := by
  intro h
  exact Nat.max_eq_right h

/- HOL4: (copy_ret_aux k f 0 = Skip) /\ (copy_ret_aux k f (SUC n) = list_Seq [StackLoad k n; StackStore k (n + f); copy_ret_aux k f n]) -/
theorem copy_ret_aux_thm : copy_ret_aux k f 0 = stackLang.Skip ∧
    copy_ret_aux k f (n+1) = stackLang.list_Seq [.StackLoad k n,.StackStore k (n+f),copy_ret_aux k f n] := by
  simp [copy_ret_aux, stackLang.list_Seq]

/- HOL4: evaluate (copy_ret perf b kf vs k0,t) = evaluate (Seq (copy_ret perf b kf vs Skip) k0,t) -/
theorem evaluate_copy_ret_Seq (t : stackSem.state α C F) : stackSem.evaluate (copy_ret perf b kf vs k0,t) =
    stackSem.evaluate (.Seq (copy_ret perf b kf vs .Skip) k0,t) :=
  _root_.Aux.M13PartN.ev_copy_ret _ _ _ _ _ t

/- HOL4: evaluate (copy_ret F is_handle (k,f,f') vs k0,t) = let n = num_stack_ret k vs in evaluate (Seq (copy_ret_aux k (if is_handle then f + 3 else f) n) (SeqStackFree n k0),t) -/
theorem evaluate_copy_ret_Seq' (t : stackSem.state α C F) : stackSem.evaluate (copy_ret false is_handle (k,f,f') vs k0,t) =
    (let n := num_stack_ret k vs
     stackSem.evaluate (.Seq (copy_ret_aux k (if is_handle then f+3 else f) n) (SeqStackFree n k0),t)) :=
  _root_.Aux.M13PartN.ev_copy_ret' _ _ _ _ _ _ t

/- HOL4: get_labels (copy_ret perf is_handle kf vs q) = get_labels q -/
theorem get_labels_copy_ret : stackSem.get_labels (copy_ret perf is_handle kf vs q) = stackSem.get_labels q :=
  _root_.Aux.M13PartN.labels_copy_ret _ _ _ _ _

/- HOL4: !k f n t. t.use_stack /\ f <> 0 /\ f <= LENGTH t.stack - (t.stack_space + n)  ==> ?t'. evaluate (copy_ret_aux k f n,t) = (NONE,t') /\ ?t'_stack t'_regs. t' = t with <| stack := t'_stack; regs := t'_regs|> /\ LENGTH t'_stack = LENGTH t.stack /\ t'.stack_space = t.stack_space /\ DROP (f + n + t'.stack_space) t'_stack = DROP (f + n + t.stack_space) t.stack /\ (!i. i <> k ==> get_var i t' = get_var i t) /\ (!m. m < f - n ==> EL m (DROP (n + t'.stack_space) t'_stack) = EL m (DROP (n + t.stack_space) t.stack)) /\ (let stack' = DROP (t'.stack_space) t'_stack; stack  = DROP (t.stack_space) t.stack; in ∀x. x < n ⇒ EL (x + f) stack' = EL x stack) -/
theorem evaluate_copy_ret_aux : ∀ k f n (t : stackSem.state α C F),
    t.use_stack = true ∧ f ≠ 0 ∧ f ≤ t.stack.length - (t.stack_space+n) →
    ∃ t', stackSem.evaluate (copy_ret_aux k f n,t) = (none,t') ∧
      ∃ t'_stack t'_regs, t' = {t with stack := t'_stack, regs := t'_regs} ∧
        t'_stack.length = t.stack.length ∧ t'.stack_space = t.stack_space ∧
        DROP (f+n+t'.stack_space) t'_stack = DROP (f+n+t.stack_space) t.stack ∧
        (∀ i, i ≠ k → stackSem.get_var i t' = stackSem.get_var i t) ∧
        (∀ m, m < f-n → EL m (DROP (n+t'.stack_space) t'_stack) = EL m (DROP (n+t.stack_space) t.stack)) ∧
        (let stack' := DROP t'.stack_space t'_stack
         let stack := DROP t.stack_space t.stack
         ∀ x, x < n → EL (x+f) stack' = EL x stack) := by
  rintro k f n t ⟨hu, hf, hl⟩
  obtain ⟨st, rg, e, h1, h2, h3, h4, h5⟩ := _root_.Aux.M13PartN.ev_aux_ok k f n t hu hf (by omega)
  refine ⟨_, e, st, rg, rfl, h1, rfl, h2, h3, ?_, ?_⟩
  · intro m hm
    exact (_root_.Aux.M13PartN.el_drop _ _ _).trans
      ((h4 m hm).trans (_root_.Aux.M13PartN.el_drop _ _ _).symm)
  · intro stack' stack x hx
    exact (_root_.Aux.M13PartN.el_drop _ _ _).trans
      ((h5 x hx).trans (_root_.Aux.M13PartN.el_drop _ _ _).symm)

/- HOL4: !t. evaluate (copy_ret_aux k f n,t with clock := clk) = (I ## (\t. t with clock := clk)) (evaluate (copy_ret_aux k f n,t)) -/
theorem evaluate_copy_ret_aux_clock : ∀ (t : stackSem.state α C F),
    stackSem.evaluate (copy_ret_aux k f n,{t with clock := clk}) =
      HOL.PAIR_MAP HOL.I (fun t => {t with clock := clk}) (stackSem.evaluate (copy_ret_aux k f n,t)) :=
  fun t => _root_.Aux.M13PartN.ev_aux_clock k f clk n t

/- HOL4: evaluate (c,s) = (res,s1) ∧ cont_loop res ⇒ s1.handler = s.handler -/
theorem evaluate_cont_loop_handler (s : wordSem.state α C F) :
    wordSem.evaluate (c,s) = (res,s1) ∧ wordSem.cont_loop res → s1.handler = s.handler :=
  fun h => _root_.Aux.M13PartN.cont_handler c s res s1 h.1 h.2

/- HOL4: get_labels p ⊆ loc_check c1 ∧ subspt c1 c2 ⇒ get_labels p ⊆ loc_check c2 -/
theorem get_labels_loc_check_subspt {β : Type} {p : stackLang.prog}
    {c1 c2 : HOL.num_map (stackLang.prog × β)} :
    SUBSET (stackSem.get_labels p) (stackSem.loc_check (α := β) c1) ∧ sptree.subspt c1 c2 →
    SUBSET (stackSem.get_labels p) (stackSem.loc_check (α := β) c2) := by
  intro h x hx
  exact (loc_check_SUBSET h.2) x (h.1 x hx)

/- HOL4: state_rel ac k f f' s t lens extra ⇒ state_rel ac k f f' (dec_clock s) (dec_clock t) lens extra -/
theorem state_rel_dec_clock : state_rel ac k f f' s t lens extra →
    state_rel ac k f f' (wordSem.dec_clock s) (stackSem.dec_clock t) lens extra := by
  intro h
  rcases h with ⟨hc, hr⟩
  have hc' : s.clock - 1 = t.clock - 1 := by omega
  simpa [state_rel, wordSem.dec_clock, stackSem.dec_clock] using (And.intro hc' hr)

/- HOL4: state_rel ac k f f' s t lens 0 ∧ cut_state (names, LN) s = SOME s' ⇒ state_rel ac k f f' s' t lens 0 -/
theorem state_rel_cut_state : state_rel ac k f f' s t lens 0 ∧ wordSem.cut_state (names,LN) s = some s' →
    state_rel ac k f f' s' t lens 0 := by
  rintro ⟨h, hc⟩
  obtain ⟨e, rfl, hw, hl⟩ := _root_.Aux.M13PartN.cut_state_sub hc
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, _, a38, a39, a40⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, hw, a38,
    ⟨a39.1, fun n v hv => a39.2 n v (hl n v hv)⟩, a40⟩

/- HOL4: stackSem$evaluate (Seq Skip p,s) = evaluate (p,s) -/
theorem evaluate_Seq_Skip (s : stackSem.state α C F) : stackSem.evaluate (.Seq .Skip p,s) = stackSem.evaluate (p,s) := by
  simp [stackSem.evaluate, stackSem.fix_clock]

/- HOL4: ∀start (s:('a,num # 'c,'ffi) wordSem$state) k res s1 t lens. evaluate (Call NONE (SOME start) [0] NONE,s) = (res,s1) /\ res ≠ SOME Error /\ state_rel ac k 0 0 s t lens 0 ⇒ ∃ck t1:(α,'c,'ffi)stackSem$state res1. evaluate (Call NONE (INL start) NONE,t with clock := t.clock + ck) = (res1,t1) /\ 1w <> (0w:'a word) /\ 2w <> (0w:'a word) /\ if OPTION_MAP compile_result res = res1 then s1.ffi = t1.ffi /\ s1.clock = t1.clock else res1 = SOME (Halt (Word 2w)) /\ t1.ffi.io_events ≼ s1.ffi.io_events /\ the (s1.stack_limit + 1) s1.stack_max > s1.stack_limit -/
theorem comp_Call : ∀ start (s : wordSem.state α (Nat × C) F) k res s1 t lens,
    wordSem.evaluate (.Call none (some start) [0] none,s) = (res,s1) ∧ res ≠ some .Error ∧ state_rel ac k 0 0 s t lens 0 →
    ∃ ck, ∃ t1 : stackSem.state α C F, ∃ res1,
      stackSem.evaluate (.Call none (.inl start) none,{t with clock := t.clock+ck}) = (res1,t1) ∧
      (1 : word α) ≠ 0 ∧ (2 : word α) ≠ 0 ∧
      (if OPTION_MAP compile_result res = res1 then s1.ffi = t1.ffi ∧ s1.clock = t1.clock else
        res1 = some (.Halt (.Word 2)) ∧ isPREFIX t1.ffi.io_events s1.ffi.io_events ∧
          s1.stack_max.getD (s1.stack_limit+1) > s1.stack_limit) := by
  rintro start s k res s1 t lens ⟨he, hr, h⟩
  have h0 := h
  obtain ⟨_, _, _, _, _, _, _, _, _, a10, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, a30, _, _, _, _, _, _, _, _, _, _⟩ := h0
  have hc : comp ac false (.Call none (some start) [0] none) (misc.app_list.Nil,0) (k,0,0) =
      (.Seq .Skip (.Call none (.inl start) none), misc.app_list.Nil, 0) := by
    simp [comp, call_dest, SeqStackFree, stack_free]
  obtain ⟨ck, t1, res1, e, hx⟩ := comp_correct _ s k 0 0 res s1 t misc.app_list.Nil 0 misc.app_list.Nil 0 _ lens
    ⟨he, hr, h, by
        simp [wordConvs.post_alloc_conventions, wordLang.every_var, wordLang.every_stack_var,
          wordConvs.call_arg_convention, HOL.GENLIST, HOL.EVERY, HOL.SNOC, reg_alloc.is_phy_var],
      by simp [wordConvs.flat_exp_conventions], hc, by simp [misc.append, misc.append_aux], by omega,
      by simp [misc.append, misc.append_aux, HOL.isPREFIX],
      by intro x hx; simp [stackSem.get_labels, HOL.UNION, HOL.EMPTY] at hx,
      by simp [wordLang.max_var, HOL.MAX_LIST, HOL.MAX]; omega⟩
  rw [_root_.Aux.M13PartN.ev_skip_seq] at e
  have ne := _root_.Aux.M13PartN.one_two_ne a30
  refine ⟨ck, t1, res1, e, ne.1, ne.2, ?_⟩
  by_cases hq : OPTION_MAP compile_result res = res1
  · rw [if_pos hq]
    rw [if_neg (not_not_intro hq)] at hx
    have nb := _root_.Aux.M13PartN.word_call_none _ _ _ s res s1 he
    rcases res with _ | r
    · exact ⟨hx.2.2.2.1.symm, hx.1⟩
    · cases r with
      | Result => exact ⟨hx.1.2.2.2.1.symm, hx.1.1⟩
      | Exception =>
        obtain ⟨l0, l, hs, _⟩ := hx
        exact ⟨hs.2.2.2.1.symm, hs.1⟩
      | Break => exact (nb trivial).elim
      | Continue => exact (nb trivial).elim
      | TimeOut => exact hx
      | NotEnoughSpace => exact hx
      | FinalFFI => exact hx
      | Error => exact hx
  · rw [if_neg hq]
    rw [if_pos hq] at hx
    exact hx

/- HOL4: state_rel ac a 0 0 s t lens extra ⇒ state_rel ac a 0 0 (s with clock := k) (t with clock := k) lens extra -/
theorem state_rel_with_clock : state_rel ac a 0 0 s t lens extra →
    state_rel ac a 0 0 {s with clock := k} {t with clock := k} lens extra := by
  simpa [state_rel]

/- HOL4: wordSem$evaluate (Call NONE dest args handler, s) = (res, s') ⇒ (∀n. res ≠ SOME (Break n)) ∧ (∀n. res ≠ SOME (Continue n)) -/
theorem word_Call_NONE_not_Break_Continue (s : wordSem.state α C F) :
    wordSem.evaluate (.Call none dest args handler,s) = (res,s') →
    (∀ n, res ≠ some (.Break n)) ∧ (∀ n, res ≠ some (.Continue n)) := by
  intro h
  have := _root_.Aux.M13PartN.word_call_none dest args handler s res s' h
  constructor <;> rintro n rfl <;> exact this trivial

/- HOL4: stackSem$evaluate (Call NONE dest handler, s) = (res, s') ⇒ (∀n. res ≠ SOME (Break n)) ∧ (∀n. res ≠ SOME (Continue n)) -/
theorem stack_Call_NONE_not_Break_Continue (s : stackSem.state α C F) :
    stackSem.evaluate (.Call none dest handler,s) = (res,s') →
    (∀ n, res ≠ some (.Break n)) ∧ (∀ n, res ≠ some (.Continue n)) := by
  intro h
  have := _root_.Aux.M13PartN.stack_call_none dest handler s res s' h
  constructor <;> rintro n rfl <;> exact this trivial

/- HOL4: state_rel ac k 0 0 ^s ^t lens 0 /\ semantics s start <> Fail ==> semantics start t IN extend_with_resource_limit { semantics s start } -/
theorem state_rel_IMP_semantics : state_rel ac k 0 0 s t lens 0 ∧ wordSem.semantics s start ≠ ffi.Fail →
    semanticsProps.extend_with_resource_limit (INSERT (wordSem.semantics s start) EMPTY) (stackSem.semantics start t) := by
  rintro ⟨h, nf⟩
  have hc : (compile_result (α := α)) = _root_.Aux.M13PartN.cres := by funext r; cases r <;> rfl
  have hd : 8 ≤ dimindex α := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, a30, _⟩ := h
    exact a30
  rcases _root_.Aux.M13PartN.sem_glue (t := t) hd (fun n hn => by
    obtain ⟨ck, t1, res1, e, _, _, hx⟩ := comp_Call start _ k _ _ _ lens
      ⟨rfl, hn, state_rel_with_clock (k := n) h⟩
    refine ⟨ck, ?_⟩
    have e' : _root_.Aux.M13PartN.sev t start (n+ck) = (res1, t1) := e
    rw [e']
    rw [hc] at hx
    split at hx
    next hq => exact (if_pos hq).symm ▸ hx.1
    next hq => exact (if_neg hq).symm ▸ hx) nf with e | ⟨_, e⟩
  · rw [e]
    exact .inl (.inl (.inl rfl))
  · exact e

/- HOL4: t1 = t2 with compile_oracle := co ⇒ make_init ac k t1 code coracle pe_rel = make_init ac k t2 code coracle' pe_rel with compile_oracle := coracle -/
theorem make_init_oracle_cong {t1 t2 : stackSem.state α C F} : t1 = {t2 with compile_oracle := co} →
    make_init ac k t1 code coracle pe_rel = {make_init ac k t2 code coracle' pe_rel with compile_oracle := coracle} := by
  intro h
  subst t1
  simp [make_init]

/- HOL4: (?md. lookup raise_stub_location t.code = SOME (raise_stub F k,md)) /\ (?md. lookup store_consts_stub_location t.code = SOME (store_consts_stub k,md)) /\ (!n word_prog arg_count md. (lookup n code = SOME (arg_count,word_prog,md)) ==> post_alloc_conventions (dimindex (:α)) k word_prog /\ flat_exp_conventions word_prog /\ ?bs i bs2 i2 f stack_prog. word_to_stack$compile_prog ac F word_prog arg_count k (bs,i) = (stack_prog,f,(bs2,i2)) /\ LENGTH (append bs) ≤ i ∧ i - LENGTH (append bs) ≤ LENGTH t.bitmaps /\ isPREFIX (MAP n2w (append bs2)) (DROP (i - LENGTH (append bs)) t.bitmaps) /\ (lookup n t.code = SOME (stack_prog,md))) /\ domain t.code = raise_stub_location INSERT store_consts_stub_location INSERT domain code ∧ init_state_ok ac k t coracle ==> state_rel ac k 0 0 (make_init ac k t code coracle pe_rel) (t:('a,'c,'ffi)stackSem$state) [] 0 -/
theorem init_state_ok_IMP_state_rel :
    (∃ md, sptree.lookup wordLang.raise_stub_location t.code = some (raise_stub false k,md)) ∧
    (∃ md, sptree.lookup wordLang.store_consts_stub_location t.code = some (store_consts_stub k,md)) ∧
    (∀ n word_prog arg_count md, sptree.lookup n code = some (arg_count,word_prog,md) →
      wordConvs.post_alloc_conventions (dimindex α) k word_prog ∧ wordConvs.flat_exp_conventions word_prog ∧
      ∃ bs i bs2 i2 f stack_prog, compile_prog ac false word_prog arg_count k (bs,i) = (stack_prog,f,(bs2,i2)) ∧
        (misc.append bs).length ≤ i ∧ i - (misc.append bs).length ≤ t.bitmaps.length ∧
        isPREFIX (MAP n2w (misc.append bs2)) (DROP (i - (misc.append bs).length) t.bitmaps) ∧
        sptree.lookup n t.code = some (stack_prog,md)) ∧
    sptree.domain t.code = INSERT wordLang.raise_stub_location (INSERT wordLang.store_consts_stub_location (sptree.domain code)) ∧
    init_state_ok ac k t coracle → state_rel ac k 0 0 (make_init ac k t code coracle pe_rel) t [] 0 := by
  rintro ⟨hr, hs, hcode, hdom, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18⟩
  have hlen : t.stack.length - t.stack_space = 1 := by
    have := congrArg List.length i14
    simpa using this
  obtain ⟨bt, hbt⟩ := i12
  refine ⟨rfl, rfl, rfl, rfl, i5, i6, i7, rfl, rfl, i1, rfl, rfl, i8, rfl, Iff.rfl, rfl, ?_, rfl, rfl, rfl, rfl, i17,
    i18, hdom, ?_, hr, hs, i2, i3, i4, i16, ?_, ?_, i9, i13, rfl, ?_, ?_, ⟨⟨?_, [], ?_, ?_, ?_⟩, ?_⟩, rfl⟩
  · exact Option.isSome_iff_ne_none.mpr i15
  · intro n p a md h
    obtain ⟨h1, h2, bs, i, bs2, j2, f, sp, h3, h4, h5, h6, h7⟩ := hcode n p a md h
    change sptree.lookup n code = _ at h
    refine ⟨h1, h2, bs, i, bs2, j2, f, sp, h3, h4, h5, h6, ⟨md, h7⟩, ?_⟩
    have hf : (compile_prog ac false p a k (misc.app_list.Nil, 0)).2.1 = f :=
      (_root_.Aux.M13PartN.prog_size ac false p a k _ (bs,i)).trans (by rw [h3])
    change (sptree.lookup n (sptree.mapi _ code)).getD f = f
    rw [_root_.Aux.M13PartN.lookup_mapi (fun p : Nat × wordLang.prog × metadata =>
      (compile_prog ac false p.2.1 p.1 k (misc.app_list.Nil, 0)).2.1), h]
    exact hf
  · rw [← hbt]; simp
  · rw [← hbt]; rfl
  · exact _root_.Aux.M3PartA.wf_insert _ _ _ trivial
  · refine ⟨fun h => (h rfl).elim, rfl, ?_⟩
    intro sm h
    have : 1 = sm := Option.some.inj h
    exact ⟨by omega, rfl, 1, rfl, by omega⟩
  · intro f hf
    cases hf
  · change abs_stack t.bitmaps ([] : List (wordSem.stack_frame α)) (t.stack.drop (t.stack_space+0)) [] = _
    rw [Nat.add_zero, i14]
    simp [abs_stack]
  · intro h
    exact (Nat.not_lt_zero _ h.1).elim
  · simp [stack_rel_aux, make_init]
  · intro n v h
    change sptree.lookup n (sptree.insert 0 _ LN) = _ at h
    rw [_root_.Aux.lookup_insert] at h
    by_cases h0 : n = 0
    · subst h0
      rw [if_pos rfl] at h
      cases h
      refine ⟨by simp [EVEN], ?_⟩
      rw [if_pos (by omega)]
      exact i10
    · rw [if_neg h0] at h
      simp [sptree.lookup] at h

/- HOL4: state_rel ac k 0 0 ^s ^t lens 0 /\ semantics s start <> Fail /\ word_lang_safe_for_space ^s start ==> semantics start t = semantics s start -/
theorem state_rel_IMP_semantics' : state_rel ac k 0 0 s t lens 0 ∧ wordSem.semantics s start ≠ ffi.Fail ∧
    wordSem.word_lang_safe_for_space s start → stackSem.semantics start t = wordSem.semantics s start := by
  rintro ⟨h, nf, safe⟩
  have hc : (compile_result (α := α)) = _root_.Aux.M13PartN.cres := by funext r; cases r <;> rfl
  have hd : 8 ≤ dimindex α := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, a30, _⟩ := h
    exact a30
  rcases _root_.Aux.M13PartN.sem_glue (t := t) hd (fun n hn => by
    obtain ⟨ck, t1, res1, e, _, _, hx⟩ := comp_Call start _ k _ _ _ lens
      ⟨rfl, hn, state_rel_with_clock (k := n) h⟩
    refine ⟨ck, ?_⟩
    have e' : _root_.Aux.M13PartN.sev t start (n+ck) = (res1, t1) := e
    rw [e']
    rw [hc] at hx
    split at hx
    next hq => exact (if_pos hq).symm ▸ hx.1
    next hq => exact (if_neg hq).symm ▸ hx) nf with e | ⟨⟨n, hb⟩, _⟩
  · exact e
  · obtain ⟨m, hm, hl⟩ := safe n _ _ rfl
    exfalso
    have hm' : (_root_.Aux.M13PartN.wev s start n).2.stack_max = some m := hm
    have hl' : m ≤ (_root_.Aux.M13PartN.wev s start n).2.stack_limit := hl
    rw [hm'] at hb
    exact absurd hb (Nat.not_lt.mpr hl')

/- HOL4: ^t.code = fromAList (SND (SND (SND (compile asm_conf F code : num list # word_to_stack$config # num list # (num # stackLang$prog # metadata) list)))) /\ k = (asm_conf.reg_count - (5 + LENGTH asm_conf.avoid_regs)) /\ init_state_ok asm_conf k t coracle /\ (ALOOKUP code raise_stub_location = NONE) /\ (ALOOKUP code store_consts_stub_location = NONE) /\ MAP n2w (FST (compile asm_conf F code)) ≼ t.bitmaps /\ EVERY (λ(n,m,prog,md). flat_exp_conventions prog /\ post_alloc_conventions (dimindex (:α)) (asm_conf.reg_count - (5 + LENGTH asm_conf.avoid_regs)) prog) code /\ semantics (make_init asm_conf k t (fromAList code) coracle pe_rel) start <> Fail ==> semantics start t IN extend_with_resource_limit' (word_lang_safe_for_space (make_init asm_conf k t (fromAList code) coracle pe_rel) start) {semantics (make_init asm_conf k t (fromAList code) coracle pe_rel) start} -/
theorem compile_semantics :
    t.code = sptree.fromAList (word_to_stack.compile asm_conf false code).2.2.2 ∧
    k = asm_conf.reg_count - (5+asm_conf.avoid_regs.length) ∧ init_state_ok asm_conf k t coracle ∧
    ALOOKUP code wordLang.raise_stub_location = none ∧ ALOOKUP code wordLang.store_consts_stub_location = none ∧
    isPREFIX (MAP n2w (word_to_stack.compile asm_conf false code).1) t.bitmaps ∧
    EVERY (fun (n,m,pp,md) => wordConvs.flat_exp_conventions pp ∧
      wordConvs.post_alloc_conventions (dimindex α) (asm_conf.reg_count-(5+asm_conf.avoid_regs.length)) pp) code ∧
    wordSem.semantics (make_init asm_conf k t (sptree.fromAList code) coracle pe_rel) start ≠ ffi.Fail →
    semanticsProps.extend_with_resource_limit'
      (wordSem.word_lang_safe_for_space (make_init asm_conf k t (sptree.fromAList code) coracle pe_rel) start)
      (INSERT (wordSem.semantics (make_init asm_conf k t (sptree.fromAList code) coracle pe_rel) start) EMPTY)
      (stackSem.semantics start t) := by
  rintro ⟨hc, rfl, hi, hn1, hn2, hp, hev, nf⟩
  have rel : state_rel asm_conf (asm_conf.reg_count - (5+asm_conf.avoid_regs.length)) 0 0
      (make_init asm_conf (asm_conf.reg_count - (5+asm_conf.avoid_regs.length)) t (sptree.fromAList code) coracle pe_rel)
      t [] 0 := by
    apply init_state_ok_IMP_state_rel
    generalize hk : asm_conf.reg_count - (5+asm_conf.avoid_regs.length) = k at *
    rcases hw : compile_word_to_stack asm_conf false k code (misc.app_list.List [4],1) with ⟨qs, fs, bm, j⟩
    have fstq : List.map Prod.fst qs = List.map Prod.fst code := by
      have := _root_.Aux.M13PartN.cws_fst asm_conf false k code (misc.app_list.List [4],1)
      rwa [hw] at this
    have hcomp : word_to_stack.compile asm_conf false code = (misc.append bm, config.mk j
        (sptree.fromAList ((qs.zip fs).map (fun p => (p.1.1,p.2)))), 0 :: fs,
        (wordLang.raise_stub_location,raise_stub false k,metadata.Metadata (mlstring.mlit "_Raise") [.Stub]) ::
        (wordLang.store_consts_stub_location,store_consts_stub k,metadata.Metadata (mlstring.mlit "_StoreConsts") [.Stub]) :: qs) := by
      unfold word_to_stack.compile
      simp only [hk, hw, Bool.false_eq_true, if_false]
    rw [hcomp] at hc hp
    dsimp only at hc hp
    have ne12 : wordLang.raise_stub_location ≠ wordLang.store_consts_stub_location := by decide
    refine ⟨⟨metadata.Metadata (mlstring.mlit "_Raise") [.Stub], ?_⟩,
      ⟨metadata.Metadata (mlstring.mlit "_StoreConsts") [.Stub], ?_⟩, ?_, ?_, hi⟩
    · rw [hc, _root_.Aux.lookup_fromAList, ALOOKUP, if_pos rfl]
    · rw [hc, _root_.Aux.lookup_fromAList, ALOOKUP, if_neg ne12, ALOOKUP, if_pos rfl]
    · intro n p a md h
      rw [_root_.Aux.lookup_fromAList] at h
      have hm := _root_.Aux.M13PartN.every_mem.mp hev _ (_root_.Aux.M13PartN.alookup_in _ _ _ h)
      refine ⟨hm.2, hm.1, ?_⟩
      obtain ⟨bs, i, bs2, i2, f, sp, h1, h2, h3, h4, h5⟩ := compile_word_to_stack_IMP_ALOOKUP code k
        (misc.app_list.List [4]) 1 qs fs bm j n a p md t.bitmaps
        ⟨hw, h, by simp [misc.append, misc.append_aux], by simp [misc.append, misc.append_aux],
          by simpa [misc.append, misc.append_aux] using hp⟩
      refine ⟨bs, i, bs2, i2, f, sp, h1, h2, h3, h4, ?_⟩
      rw [hc, _root_.Aux.lookup_fromAList, ALOOKUP, if_neg, ALOOKUP, if_neg, h5]
      · rintro rfl; rw [hn2] at h; cases h
      · rintro rfl; rw [hn1] at h; cases h
    · funext n
      apply propext
      rw [hc, _root_.Aux.M12PartC.domain_fromAList]
      unfold INSERT
      rw [_root_.Aux.M12PartC.domain_fromAList, List.map_cons, List.map_cons, List.mem_cons, List.mem_cons, fstq]
  unfold semanticsProps.extend_with_resource_limit'
  split
  next safe => exact .inl (state_rel_IMP_semantics' ⟨rel, nf, safe⟩)
  next => exact state_rel_IMP_semantics ⟨rel, nf⟩

/- HOL4: ∀n a b c p. extract_labels p = [] ⇒ extract_labels (stack_move n a b c p) = [] -/
theorem stack_move_no_labs : ∀ n a b c p, stackProps.extract_labels p = [] →
    stackProps.extract_labels (stack_move n a b c p) = [] := by
  intro n
  induction n with
  | zero => simp [stack_move]
  | succ n ih => intro a b c p hp; simp [stack_move, stackProps.extract_labels, ih (a+1) b c p hp]

/- HOL4: ∀k f n. extract_labels (copy_ret_aux k f n) = [] -/
theorem extract_labels_copy_ret_aux : ∀ k f n, stackProps.extract_labels (copy_ret_aux k f n) = [] := by
  intro k f n
  induction n with
  | zero => rfl
  | succ n ih => simp [copy_ret_aux, stackLang.list_Seq, stackProps.extract_labels, ih]

/- HOL4: extract_labels (copy_ret perf b kf vs kont) = extract_labels kont -/
theorem extract_labels_copy_ret : stackProps.extract_labels (copy_ret perf b kf vs kont) = stackProps.extract_labels kont := by
  by_cases h : num_stack_ret kf.1 vs = 0 <;>
    simp [copy_ret, h, SeqStackFree, stackProps.extract_labels, extract_labels_copy_ret_aux]

/- HOL4: extract_labels (wStackLoad xs Skip) = [] -/
theorem extract_labels_wStackLoad_Skip : stackProps.extract_labels (wStackLoad xs .Skip) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [wStackLoad, stackProps.extract_labels, ih]

/- HOL4: ∀n start offset i. extract_labels (stack_move n start offset i (StackAlloc k)) = [] -/
theorem extract_labels_stack_move_StackAlloc : ∀ n start offset i,
    stackProps.extract_labels (stack_move n start offset i (.StackAlloc k)) = [] := by
  intro n start offset i
  apply stack_move_no_labs n start offset i (.StackAlloc k)
  rfl

/- HOL4: ∀ac perf p bs kf. extract_labels p = extract_labels (FST (comp ac perf p bs kf)) -/
theorem word_to_stack_lab_pres : ∀ ac perf p bs kf,
    wordConvs.extract_labels p = stackProps.extract_labels (comp ac perf p bs kf).1 :=
  fun ac perf p bs kf => (_root_.Aux.M13PartN.comp_lab ac perf p bs kf).symm

/- HOL4: EVERY (λ(n,m,p,md). let labs = extract_labels p in EVERY (λ(l1,l2).l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) labs ∧ ALL_DISTINCT labs) prog ⇒ let (bytes,c,f,p) = compile asm_conf F prog in MAP FST p = (raise_stub_location::store_consts_stub_location::MAP FST prog) ∧ EVERY (λ(n,p,md). let labs = extract_labels p in EVERY (λ(l1,l2).l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) labs ∧ ALL_DISTINCT labs) p -/
theorem word_to_stack_compile_lab_pres {prog : List (Nat × Nat × wordLang.prog × metadata)} :
    EVERY (fun (n,m,p,md) => let labs := wordConvs.extract_labels p
      EVERY (fun (l1,l2) => l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) labs ∧ ALL_DISTINCT labs) prog →
    (let (bytes,c,f,p) := word_to_stack.compile asm_conf false prog
     MAP Prod.fst p = wordLang.raise_stub_location :: wordLang.store_consts_stub_location :: MAP Prod.fst prog ∧
       EVERY (fun (n,p,md) => let labs := stackProps.extract_labels p
         EVERY (fun (l1,l2) => l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) labs ∧ ALL_DISTINCT labs) p) := by
  intro h
  suffices key : ∀ x ∈ (word_to_stack.compile asm_conf false prog).2.2.2,
      EVERY (fun (l1,l2) => l1 = x.1 ∧ l2 ≠ 0 ∧ l2 ≠ 1) (stackProps.extract_labels x.2.1) ∧
        ALL_DISTINCT (stackProps.extract_labels x.2.1) from
    ⟨_root_.Aux.M13PartN.compile_fst asm_conf false prog, _root_.Aux.M13PartN.every_mem.mpr key⟩
  obtain ⟨bs, m1, m2, e⟩ := _root_.Aux.M13PartN.compile_list asm_conf false prog
  rw [e]
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · dsimp only; rw [_root_.Aux.M13PartN.raise_lab]; exact ⟨trivial, trivial⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · dsimp only; rw [_root_.Aux.M13PartN.store_lab]; exact ⟨trivial, trivial⟩
  obtain ⟨y, hy, e1, e2⟩ := _root_.Aux.M13PartN.cws_lab x hx
  have := _root_.Aux.M13PartN.every_mem.mp h y hy
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  dsimp only at e1 e2 this ⊢
  rw [e2, e1]; exact this

/- HOL4: ∀p perf b q r. compile_word_to_stack ac perf k p b = (q,r) ∧ EVERY (λ(l,m,e,md). EVERY (λ(l1,l2). (l1 = l) ∧ (l2 ≠ 0) ∧ (l2 ≠ 1)) (extract_labels e) ∧ ALL_DISTINCT (extract_labels e)) p ⇒ EVERY (λ(l,e,md). EVERY (λ(l1,l2). (l1 = l) ∧ (l2 ≠ 0) ∧ (l2 ≠ 1)) (extract_labels e) ∧ ALL_DISTINCT (extract_labels e)) q -/
theorem compile_word_to_stack_lab_pres : ∀ p perf b q r,
    compile_word_to_stack ac perf k p b = (q,r) ∧
      EVERY (fun (l,m,e,md) => EVERY (fun (l1,l2) => l1 = l ∧ l2 ≠ 0 ∧ l2 ≠ 1) (wordConvs.extract_labels e) ∧
        ALL_DISTINCT (wordConvs.extract_labels e)) p →
    EVERY (fun (l,e,md) => EVERY (fun (l1,l2) => l1 = l ∧ l2 ≠ 0 ∧ l2 ≠ 1) (stackProps.extract_labels e) ∧
      ALL_DISTINCT (stackProps.extract_labels e)) q := by
  rintro p perf b q r ⟨hq, h⟩
  have hq' : (compile_word_to_stack ac perf k p b).1 = q := by rw [hq]
  subst hq'
  refine _root_.Aux.M13PartN.every_mem.mpr ?_
  intro x hx
  obtain ⟨y, hy, e1, e2⟩ := _root_.Aux.M13PartN.cws_lab x hx
  have := _root_.Aux.M13PartN.every_mem.mp h y hy
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  dsimp only at e1 e2 this ⊢
  rw [e2, e1]; exact this

/- HOL4: a MOD 2 = 0 ∧ b MOD 2 = 0 ⇒ (a ≠ b ⇒ a DIV 2 ≠ b DIV 2) ∧ (a ≠ 0 ⇒ a DIV 2 ≠ 0) -/
theorem EVEN_DIV_2_props {a b : Nat} : a % 2 = 0 ∧ b % 2 = 0 →
    (a ≠ b → a / 2 ≠ b / 2) ∧ (a ≠ 0 → a / 2 ≠ 0) := by
  intro h
  have ha : 2 * (a / 2) = a := by simpa [h.1] using (Nat.mod_add_div a 2)
  have hb : 2 * (b / 2) = b := by simpa [h.2] using (Nat.mod_add_div b 2)
  constructor
  · intro hab heq
    apply hab
    calc
      a = 2 * (a / 2) := ha.symm
      _ = 2 * (b / 2) := by rw [heq]
      _ = b := hb
  · intro ha0 hz
    have : a = 0 := by
      calc
        a = 2 * (a / 2) := ha.symm
        _ = 0 := by simp [hz]
    exact ha0 this

/- HOL4: call_dest d a k = (q0,d') ⇒ stack_asm_name c q0 ∧ case d' of INR r => r ≤ (FST k)+1 | INL l => T -/
theorem call_dest_stack_asm_name {kf : Nat × Nat × Nat} : call_dest d a kf = (q0,d') →
    stackProps.stack_asm_name c q0 ∧ (match d' with | .inr r => r ≤ kf.1+1 | .inl _ => True) := by
  intro h
  obtain ⟨h1, h2⟩ := _root_.Aux.M13PartN.cdest_name (c := c) h
  refine ⟨h1, ?_⟩
  cases d' with
  | inl _ => trivial
  | inr r => exact h2 r rfl

/- HOL4: (FST kf)+1 < c.reg_count - LENGTH c.avoid_regs ∧ wLive bits q bs kf = (q1,bs') ⇒ stack_asm_name c q1 -/
theorem wLive_stack_asm_name {c : asm_config} {kf : Nat × Nat × Nat} :
    kf.1+1 < c.reg_count - c.avoid_regs.length ∧ wLive bits q bs kf = (q1,bs') → stackProps.stack_asm_name c q1 := by
  rintro ⟨hk, h⟩
  have := (_root_.Aux.M13PartN.live_name (bits := bits) (q := q) (bs := bs) hk).1
  rw [h] at this; exact this

/- HOL4: ∀n start offset i p. stack_asm_name c (stack_move n start offset i p) ⇔ stack_asm_name c p -/
theorem stack_move_stack_asm_name : ∀ n start offset i p,
    stackProps.stack_asm_name c (stack_move n start offset i p) ↔ stackProps.stack_asm_name c p := by
  intro n
  induction n with
  | zero => simp [stack_move]
  | succ n ih => simp [stack_move, stackProps.stack_asm_name, ih]

/- HOL4: ∀k f n. stack_asm_name c (copy_ret_aux k f n) -/
theorem copy_ret_aux_stack_asm_name : ∀ k f n, stackProps.stack_asm_name c (copy_ret_aux k f n) := by
  intro k f n
  induction n with
  | zero => simp [copy_ret_aux, stackProps.stack_asm_name]
  | succ n ih => simp [copy_ret_aux, stackLang.list_Seq, stackProps.stack_asm_name, ih]

/- HOL4: stack_asm_name c (copy_ret perf b kf vs kont) ⇔ stack_asm_name c kont -/
theorem copy_ret_stack_asm_name : stackProps.stack_asm_name c (copy_ret perf b kf vs kont) ↔ stackProps.stack_asm_name c kont := by
  by_cases h : num_stack_ret kf.1 vs = 0 <;>
    simp [copy_ret, h, SeqStackFree, stackProps.stack_asm_name, copy_ret_aux_stack_asm_name]

/- HOL4: ∀c perf (p:wordLang$prog) bs kf. isa_bits c = dimindex (:'a) ∧ perf = F ∧ post_alloc_conventions (dimindex (:α)) (FST kf) p ∧ full_inst_ok_less c p ∧ (c.two_reg_arith ⇒ every_inst two_reg_inst p) ∧ (no_share_inst p ∨ c.ISA ≠ Ag32) ∧ (FST kf)+1 < c.reg_count - LENGTH c.avoid_regs ∧ 4 < (FST kf) ⇒ stack_asm_name c (FST (comp c perf p bs kf)) -/
theorem word_to_stack_stack_asm_name_lem : ∀ c perf (p : wordLang.prog) bs (kf : Nat × Nat × Nat),
    isa_bits c = dimindex α ∧ perf = false ∧ wordConvs.post_alloc_conventions (dimindex α) kf.1 p ∧
      wordConvs.full_inst_ok_less c p ∧ (c.two_reg_arith → wordConvs.every_inst wordConvs.two_reg_inst p) ∧
      (wordConvs.no_share_inst p ∨ c.ISA ≠ .Ag32) ∧ kf.1+1 < c.reg_count-c.avoid_regs.length ∧ 4 < kf.1 →
    stackProps.stack_asm_name c (comp c perf p bs kf).1 := by
  rintro c perf p bs kf ⟨hb, hp, ⟨h1, -, h2⟩, h3, h4, h5, hr, hk⟩
  exact _root_.Aux.M13PartN.comp_name hb hp h1 h2 h3 h4 h5 hr hk

/- HOL4: (FST k)+1 < c.reg_count - LENGTH c.avoid_regs ∧ call_dest d a k = (q0,d') ⇒ stack_asm_remove c q0 ∧ case d' of INR r => r ≤ (FST k)+1 | INL l => T -/
theorem call_dest_stack_asm_remove {c : asm_config} {kf : Nat × Nat × Nat} :
    kf.1+1 < c.reg_count-c.avoid_regs.length ∧ call_dest d a kf = (q0,d') →
    stackProps.stack_asm_remove c q0 ∧ (match d' with | .inr r => r ≤ kf.1+1 | .inl _ => True) := by
  rintro ⟨hk, h⟩
  obtain ⟨h1, h2⟩ := _root_.Aux.M13PartN.cdest_remove hk h
  refine ⟨h1, ?_⟩
  cases d' with
  | inl _ => trivial
  | inr r => exact h2 r rfl

/- HOL4: (FST kf)+1 < c.reg_count - LENGTH c.avoid_regs ∧ wLive bits q bs kf = (q1,bs') ⇒ stack_asm_remove c q1 -/
theorem wLive_stack_asm_remove {c : asm_config} {kf : Nat × Nat × Nat} :
    kf.1+1 < c.reg_count-c.avoid_regs.length ∧ wLive bits q bs kf = (q1,bs') → stackProps.stack_asm_remove c q1 := by
  rintro ⟨hk, h⟩
  have := (_root_.Aux.M13PartN.live_name (bits := bits) (q := q) (bs := bs) hk).2
  rw [h] at this; exact this

/- HOL4: ∀n start offset i p. reg_name i c ⇒ (stack_asm_remove c (stack_move n start offset i p) ⇔ stack_asm_remove c p) -/
theorem stack_move_stack_asm_remove : ∀ n start offset i p, stackProps.reg_name i c →
    (stackProps.stack_asm_remove c (stack_move n start offset i p) ↔ stackProps.stack_asm_remove c p) := by
  intro n
  induction n with
  | zero => simp [stack_move]
  | succ n ih => intro st off i p hk; simp [stack_move, stackProps.stack_asm_remove, hk, ih (st+1) off i p hk]

/- HOL4: ∀k f n. reg_name k c ⇒ stack_asm_remove c (copy_ret_aux k f n) -/
theorem copy_ret_aux_stack_asm_remove : ∀ k f n, stackProps.reg_name k c → stackProps.stack_asm_remove c (copy_ret_aux k f n) := by
  intro k f n hk
  induction n with
  | zero => simp [copy_ret_aux, stackProps.stack_asm_remove]
  | succ n ih => simp [copy_ret_aux, stackLang.list_Seq, stackProps.stack_asm_remove, ih, hk]

/- HOL4: reg_name (FST kf) c ⇒ (stack_asm_remove c (copy_ret F b kf vs kont) ⇔ stack_asm_remove c kont) -/
theorem copy_ret_stack_asm_remove {kf : Nat × Nat × Nat} : stackProps.reg_name kf.1 c →
    (stackProps.stack_asm_remove c (copy_ret false b kf vs kont) ↔ stackProps.stack_asm_remove c kont) := by
  intro hk
  by_cases h : num_stack_ret kf.1 vs = 0 <;>
    simp [copy_ret, h, SeqStackFree, stackProps.stack_asm_remove,
      copy_ret_aux_stack_asm_remove, hk]

/- HOL4: ∀(c:asm_config) perf (p:wordLang$prog) bs kf. (FST kf)+1 < c.reg_count - LENGTH c.avoid_regs ∧ perf = F ⇒ stack_asm_remove c (FST (comp c perf p bs kf)) -/
theorem word_to_stack_stack_asm_remove_lem : ∀ (c : asm_config) perf (p : wordLang.prog) bs (kf : Nat × Nat × Nat),
    kf.1+1 < c.reg_count-c.avoid_regs.length ∧ perf = false → stackProps.stack_asm_remove c (comp c perf p bs kf).1 :=
  fun _ _ _ _ _ h => _root_.Aux.M13PartN.comp_remove h.1

/- HOL4: isa_bits c = dimindex (:'a) ∧ EVERY (λ(n,m,p:wordLang$prog,md). full_inst_ok_less c p ∧ (c.two_reg_arith ⇒ every_inst two_reg_inst p) ∧ (no_share_inst p ∨ c.ISA ≠ Ag32) ∧ post_alloc_conventions (dimindex (:α)) (c.reg_count - (LENGTH c.avoid_regs +5)) p) progs ∧ 4 < (c.reg_count - (LENGTH c.avoid_regs +5)) ⇒ EVERY (λ(n,p,md). stack_asm_name c p ∧ stack_asm_remove c p) (SND(SND(SND(compile c F progs)))) -/
theorem word_to_stack_stack_asm_convs {c : asm_config} :
    isa_bits c = dimindex α ∧ EVERY (fun (n,m,p,md) =>
      wordConvs.full_inst_ok_less c p ∧ (c.two_reg_arith → wordConvs.every_inst wordConvs.two_reg_inst p) ∧
      (wordConvs.no_share_inst p ∨ c.ISA ≠ .Ag32) ∧
      wordConvs.post_alloc_conventions (dimindex α) (c.reg_count-(c.avoid_regs.length+5)) p) progs ∧
      4 < c.reg_count-(c.avoid_regs.length+5) →
    EVERY (fun (n,p,md) => stackProps.stack_asm_name c p ∧ stackProps.stack_asm_remove c p)
      (word_to_stack.compile c false progs).2.2.2 := by
  rintro ⟨hb, h, hk⟩
  have e5 : c.reg_count - (c.avoid_regs.length+5) = c.reg_count - (5+c.avoid_regs.length) := by omega
  rw [e5] at h hk
  have hr : c.reg_count - (5+c.avoid_regs.length) + 1 < c.reg_count - c.avoid_regs.length := by omega
  refine _root_.Aux.M13PartN.every_mem.mpr ?_
  exact _root_.Aux.M13PartN.compile_all
    (P := fun q => stackProps.stack_asm_name c q ∧ stackProps.stack_asm_remove c q)
    (W := fun p => wordConvs.full_inst_ok_less c p ∧
      (c.two_reg_arith → wordConvs.every_inst wordConvs.two_reg_inst p) ∧
      (wordConvs.no_share_inst p ∨ c.ISA ≠ .Ag32) ∧
      wordConvs.post_alloc_conventions (dimindex α) (c.reg_count-(5+c.avoid_regs.length)) p)
    (_root_.Aux.M13PartN.raise_convs hr) (_root_.Aux.M13PartN.store_convs hr)
    (fun a p bs kf hkf hp => by
      have := _root_.Aux.M13PartN.all_convs (a := a) (bs := bs) hkf hb hp hk hr
      exact ⟨this.1, this.2.1⟩)
    (_root_.Aux.M13PartN.every_mem.mp h)

/- HOL4: ∀n st off i p. alloc_arg p ⇒ alloc_arg (stack_move n st off i p) -/
theorem stack_move_alloc_arg : ∀ n st off i p, stackProps.alloc_arg p → stackProps.alloc_arg (stack_move n st off i p) := by
  intro n
  induction n with
  | zero => simp [stack_move]
  | succ n ih => intro st off i p hp; simp [stack_move, stackProps.alloc_arg, hp, ih (st+1) off i p hp]

/- HOL4: ∀k f n. alloc_arg (copy_ret_aux k f n) -/
theorem alloc_arg_copy_ret_aux : ∀ k f n, stackProps.alloc_arg (copy_ret_aux k f n) := by
  intro k f n
  induction n with
  | zero => simp [copy_ret_aux, stackLang.list_Seq, stackProps.alloc_arg]
  | succ n ih => simp [copy_ret_aux, stackLang.list_Seq, stackProps.alloc_arg, ih]

/- HOL4: (alloc_arg (copy_ret perf b kf vs kont) ⇔ alloc_arg kont) -/
theorem alloc_arg_copy_ret : stackProps.alloc_arg (copy_ret perf b kf vs kont) ↔ stackProps.alloc_arg kont := by
  by_cases h : num_stack_ret kf.1 vs = 0 <;>
    simp [copy_ret, h, SeqStackFree, stackProps.alloc_arg, alloc_arg_copy_ret_aux]

/- HOL4: ∀c perf p n args. perf = F ⇒ alloc_arg (FST(word_to_stack$comp c perf p n args)) -/
theorem word_to_stack_alloc_arg : ∀ c perf p n args, perf = false → stackProps.alloc_arg (comp c perf p n args).1 :=
  fun _ _ _ _ _ _ => _root_.Aux.M13PartN.comp_alloc

/- HOL4: ∀n st off i p k. i < k ∧ reg_bound p k ⇒ reg_bound (stack_move n st off i p) k -/
theorem stack_move_reg_bound : ∀ n st off i p k, i < k ∧ stackProps.reg_bound p k → stackProps.reg_bound (stack_move n st off i p) k := by
  intro n
  induction n with
  | zero => simp [stack_move]
  | succ n ih => intro st off i p k h; simp [stack_move, stackProps.reg_bound, h.1, ih (st+1) off i p k h]

/- HOL4: ∀k f n. reg_bound (copy_ret_aux k f n) (k+2) -/
theorem copy_ret_aux_reg_bound : ∀ k f n, stackProps.reg_bound (copy_ret_aux k f n) (k+2) := by
  intro k f n
  induction n with
  | zero => simp [copy_ret_aux, stackProps.reg_bound]
  | succ n ih => simp [copy_ret_aux, stackLang.list_Seq, stackProps.reg_bound, ih]

/- HOL4: reg_bound kont (k + 2) ⇒ (reg_bound (copy_ret perf b (k,f,f') vs kont) (k + 2)) -/
theorem copy_ret_reg_bound : stackProps.reg_bound kont (k+2) → stackProps.reg_bound (copy_ret perf b (k,f,f') vs kont) (k+2) := by
  intro hk
  by_cases h : num_stack_ret k vs = 0 <;>
    simp [copy_ret, h, SeqStackFree, stackProps.reg_bound, copy_ret_aux_reg_bound, hk]

/- HOL4: ∀c perf (p:wordLang$prog) n args. isa_bits c = dimindex (:'a) ∧ post_alloc_conventions (dimindex (:α)) (FST args) p ∧ 4 ≤ FST args ∧ perf = F ⇒ reg_bound (FST(word_to_stack$comp c perf p n args)) (FST args+2) -/
theorem word_to_stack_reg_bound : ∀ c perf (p : wordLang.prog) n (args : Nat × Nat × Nat),
    isa_bits c = dimindex α ∧ wordConvs.post_alloc_conventions (dimindex α) args.1 p ∧ 4 ≤ args.1 ∧ perf = false →
    stackProps.reg_bound (comp c perf p n args).1 (args.1+2) :=
  fun _ _ _ _ _ h => _root_.Aux.M13PartN.comp_bound h.2.1.2.2 h.2.2.1 h.2.2.2

/- HOL4: ∀n st off i p. call_args p 1 2 3 4 0 ⇒ call_args (stack_move n st off i p) 1 2 3 4 0 -/
theorem stack_move_call_args : ∀ n st off i p, stackProps.call_args p 1 2 3 4 0 → stackProps.call_args (stack_move n st off i p) 1 2 3 4 0 := by
  intro n
  induction n with
  | zero => simp [stack_move]
  | succ n ih => intro st off i p hp; simp [stack_move, stackProps.call_args, hp, ih (st+1) off i p hp]

/- HOL4: ∀k f n. call_args (copy_ret_aux k f n) 1 2 3 4 0 -/
theorem copy_ret_aux_call_args : ∀ k f n, stackProps.call_args (copy_ret_aux k f n) 1 2 3 4 0 := by
  intro k f n
  induction n with
  | zero => simp [copy_ret_aux, stackProps.call_args]
  | succ n ih => simp [copy_ret_aux, stackLang.list_Seq, stackProps.call_args, ih]

/- HOL4: call_args (copy_ret perf b kf vs kont)  1 2 3 4 0 ⇔ call_args kont 1 2 3 4 0 -/
theorem copy_ret_call_args : stackProps.call_args (copy_ret perf b kf vs kont) 1 2 3 4 0 ↔ stackProps.call_args kont 1 2 3 4 0 := by
  by_cases h : num_stack_ret kf.1 vs = 0 <;>
    simp [copy_ret, h, SeqStackFree, stackProps.call_args, copy_ret_aux_call_args]

/- HOL4: ∀c perf p n args. post_alloc_conventions (dimindex (:α)) (FST args) p ∧ perf = F ⇒ call_args (FST(word_to_stack$comp c perf p n args)) 1 2 3 4 0 -/
theorem word_to_stack_call_args : ∀ c perf p n (args : Nat × Nat × Nat),
    wordConvs.post_alloc_conventions (dimindex α) args.1 p ∧ perf = false → stackProps.call_args (comp c perf p n args).1 1 2 3 4 0 :=
  fun _ _ _ _ _ h => _root_.Aux.M13PartN.comp_callargs h.1.2.2

/- HOL4: ∀p k k'. reg_bound p k ∧ k ≤ k' ⇒ reg_bound p k' -/
theorem reg_bound_mono : ∀ p k k', stackProps.reg_bound p k ∧ k ≤ k' → stackProps.reg_bound p k' :=
  fun p k k' h => _root_.Aux.M13PartN.reg_bound_mono' p k k' h.1 h.2

/- HOL4: word_to_stack$compile (ac:asm_config) F (p:(num # num # wordLang$prog # metadata) list) = (bytes,c',f', p') ∧ isa_bits ac = dimindex (:'a) ∧ EVERY (post_alloc_conventions (dimindex (:α)) k) (MAP (FST o SND o SND) p) ∧ k = (ac.reg_count- (5 +LENGTH ac.avoid_regs)) ∧ 4 ≤ k ⇒ EVERY alloc_arg (MAP (FST o SND) p') ∧ EVERY (λp. reg_bound p (k+2)) (MAP (FST o SND) p') ∧ EVERY (λp. call_args p 1 2 3 4 0) (MAP (FST o SND) p') -/
theorem word_to_stack_stack_convs {p : List (Nat × Nat × wordLang.prog × metadata)} :
    word_to_stack.compile ac false p = (bytes,c',fs',p') ∧ isa_bits ac = dimindex α ∧
      EVERY (wordConvs.post_alloc_conventions (dimindex α) k) (MAP (fun p => p.2.2.1) p) ∧
      k = ac.reg_count-(5+ac.avoid_regs.length) ∧ 4 ≤ k →
    EVERY stackProps.alloc_arg (MAP (fun p => p.2.1) p') ∧
      EVERY (fun p => stackProps.reg_bound p (k+2)) (MAP (fun p => p.2.1) p') ∧
      EVERY (fun p => stackProps.call_args p 1 2 3 4 0) (MAP (fun p => p.2.1) p') := by
  rintro ⟨hc, hb, h, rfl, hk⟩
  have hp' : (word_to_stack.compile ac false p).2.2.2 = p' := by rw [hc]
  subst hp'
  have key := _root_.Aux.M13PartN.compile_all (ac := ac) (perf := false) (ps := p)
    (P := fun q => stackProps.alloc_arg q ∧
      stackProps.reg_bound q (ac.reg_count-(5+ac.avoid_regs.length)+2) ∧ stackProps.call_args q 1 2 3 4 0)
    (W := wordConvs.post_alloc_conventions (dimindex α) (ac.reg_count-(5+ac.avoid_regs.length)))
    (_root_.Aux.M13PartN.raise_convs2 _) (_root_.Aux.M13PartN.store_convs2 _ hk)
    (fun a p bs kf hkf hp => ⟨⟨trivial, _root_.Aux.M13PartN.comp_alloc⟩,
      ⟨trivial, by rw [← hkf]; exact _root_.Aux.M13PartN.comp_bound hp.2.2 (by omega) rfl⟩,
      ⟨trivial, _root_.Aux.M13PartN.comp_callargs hp.2.2⟩⟩)
    (fun y hy => _root_.Aux.M13PartN.every_mem.mp h _ (List.mem_map.mpr ⟨y, hy, rfl⟩))
  refine ⟨?_, ?_, ?_⟩ <;> refine _root_.Aux.M13PartN.every_mem.mpr ?_ <;> intro q hq <;>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  · exact (key x hx).1
  · exact (key x hx).2.1
  · exact (key x hx).2.2

/- HOL4: ∀(p:(num # num # wordLang$prog # metadata) list) bm q bm'. compile_word_to_stack c F k p bm = (q,bm') ∧ isa_bits c = dimindex (:'a) ∧ EVERY (λ(n,m,p,md). full_inst_ok_less c p ∧ (c.two_reg_arith ⇒ every_inst two_reg_inst p) ∧ (no_share_inst p ∨ c.ISA ≠ Ag32) ∧ post_alloc_conventions (dimindex (:α)) k p) p ∧ 4 < k ∧ k + 1 < c.reg_count - LENGTH c.avoid_regs ⇒ EVERY (λ(x,y,md). stack_asm_name c y ∧ stack_asm_remove c y ∧ alloc_arg y ∧ reg_bound y (k+2) ∧ call_args y 1 2 3 4 0) q -/
theorem compile_word_to_stack_convs : ∀ (p : List (Nat × Nat × wordLang.prog × metadata)) bm q bm',
    compile_word_to_stack c false k p bm = (q,bm') ∧ isa_bits c = dimindex α ∧
      EVERY (fun (n,m,p,md) => wordConvs.full_inst_ok_less c p ∧
        (c.two_reg_arith → wordConvs.every_inst wordConvs.two_reg_inst p) ∧
        (wordConvs.no_share_inst p ∨ c.ISA ≠ .Ag32) ∧ wordConvs.post_alloc_conventions (dimindex α) k p) p ∧
      4 < k ∧ k+1 < c.reg_count-c.avoid_regs.length →
    EVERY (fun (x,y,md) => stackProps.stack_asm_name c y ∧ stackProps.stack_asm_remove c y ∧
      stackProps.alloc_arg y ∧ stackProps.reg_bound y (k+2) ∧ stackProps.call_args y 1 2 3 4 0) q := by
  rintro p bm q bm' ⟨hq, hb, h, hk, hr⟩
  have hq' : (compile_word_to_stack c false k p bm).1 = q := by rw [hq]
  subst hq'
  refine _root_.Aux.M13PartN.every_mem.mpr ?_
  exact _root_.Aux.M13PartN.cws_all
    (P := fun y => stackProps.stack_asm_name c y ∧ stackProps.stack_asm_remove c y ∧
      stackProps.alloc_arg y ∧ stackProps.reg_bound y (k+2) ∧ stackProps.call_args y 1 2 3 4 0)
    (fun a p bs kf hkf hp => _root_.Aux.M13PartN.all_convs (a := a) (bs := bs) hkf hb hp hk hr)
    (_root_.Aux.M13PartN.every_mem.mp h)

/- HOL4: ∀ls. get_code_labels (wStackLoad ls x) = get_code_labels x ∧ stack_get_handler_labels n (wStackLoad ls x) = stack_get_handler_labels n x -/
theorem get_code_handler_labels_wStackLoad : ∀ ls,
    stackProps.get_code_labels (wStackLoad ls x) = stackProps.get_code_labels x ∧
      stackProps.stack_get_handler_labels n (wStackLoad ls x) = stackProps.stack_get_handler_labels n x := by
  intro ls
  induction ls with
  | nil => simp [wStackLoad, stackProps.get_code_labels, stackProps.stack_get_handler_labels]
  | cons z zs ih =>
      simp [wStackLoad, stackProps.get_code_labels, stackProps.stack_get_handler_labels, ih]
      constructor <;> funext x <;> simp [HOL.UNION, HOL.EMPTY]

/- HOL4: wLive bits q bs kf = (q',bs') ⇒ get_code_labels q' = {} -/
theorem wLive_code_labels : wLive bits q bs kf = (q',bs') → stackProps.get_code_labels q' = EMPTY := by
  intro h
  have := _root_.Aux.M13PartN.meas_code.live bits q bs kf
  rw [h] at this; exact this

/- HOL4: ∀a b c d e. get_code_labels (stack_move a b c d e) = get_code_labels e -/
theorem stack_move_code_labels : ∀ a b c d e, stackProps.get_code_labels (stack_move a b c d e) = stackProps.get_code_labels e := by
  intro a
  induction a with
  | zero => simp [stack_move, stackProps.get_code_labels]
  | succ a ih =>
      simp [stack_move, stackProps.get_code_labels, ih]
      intro e; funext x
      simp [HOL.UNION, HOL.EMPTY]

/- HOL4: ∀k f n. get_code_labels (copy_ret_aux k f n) = {} ∧ stack_get_handler_labels m (copy_ret_aux k f n) = {} -/
theorem get_code_handler_labels_copy_ret_aux : ∀ k f n, stackProps.get_code_labels (copy_ret_aux k f n) = EMPTY ∧
    stackProps.stack_get_handler_labels m (copy_ret_aux k f n) = EMPTY := by
  intro k f n
  induction n with
  | zero => constructor <;> funext x <;> simp [copy_ret_aux, stackProps.get_code_labels, stackProps.stack_get_handler_labels, HOL.UNION, HOL.EMPTY]
  | succ n ih =>
      simp [copy_ret_aux, stackLang.list_Seq, stackProps.get_code_labels, stackProps.stack_get_handler_labels, ih]
      funext x; simp [HOL.UNION, HOL.EMPTY]

/- HOL4: get_code_labels (copy_ret perf b kf vs kont) = get_code_labels kont ∧ stack_get_handler_labels m (copy_ret perf b kf vs kont) = stack_get_handler_labels m kont -/
theorem get_code_handler_labels_copy_ret : stackProps.get_code_labels (copy_ret perf b kf vs kont) = stackProps.get_code_labels kont ∧
    stackProps.stack_get_handler_labels m (copy_ret perf b kf vs kont) = stackProps.stack_get_handler_labels m kont := by
  by_cases h : num_stack_ret kf.1 vs = 0
  · simp [copy_ret, h, SeqStackFree, stackProps.get_code_labels, stackProps.stack_get_handler_labels]
  · simp [copy_ret, h, SeqStackFree, stackProps.get_code_labels, stackProps.stack_get_handler_labels]
    have ha := get_code_handler_labels_copy_ret_aux (m:=m) kf.1 (if b then kf.2.1 + handler_slots perf else kf.2.1) (num_stack_ret kf.1 vs)
    rw [ha.1, ha.2]
    constructor <;> funext x <;> simp [HOL.UNION, HOL.EMPTY]

/- HOL4: ∀c perf prog bs kf n. good_handlers n prog ∧ perf = F ⇒ get_code_labels (FST (comp c perf prog bs kf)) ⊆ (raise_stub_location,0n) INSERT (store_consts_stub_location,0n) INSERT ((IMAGE (λn.(n,0)) (get_code_labels prog)) ∪ stack_get_handler_labels n (FST (comp c perf prog bs kf))) -/
theorem word_to_stack_comp_code_labels : ∀ c perf prog bs kf n,
    wordConvs.good_handlers n prog ∧ perf = false →
    SUBSET (stackProps.get_code_labels (comp c perf prog bs kf).1)
      (INSERT (wordLang.raise_stub_location,0) (INSERT (wordLang.store_consts_stub_location,0)
        (UNION (IMAGE (fun n => (n,0)) (wordConvs.get_code_labels prog))
          (stackProps.stack_get_handler_labels n (comp c perf prog bs kf).1)))) := by
  rintro c perf prog bs kf n ⟨hg, hp⟩ x hx
  rcases _root_.Aux.M13PartN.comp_code c perf prog bs kf n hp hg x hx with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/- HOL4: ∀ac perf k p bs p' bs'. EVERY (λ(n,m,pp,md). good_handlers n pp) p ∧ perf = F ∧ compile_word_to_stack ac perf k p bs = (p',bs') ⇒ (* every label in the compiled code *) BIGUNION (IMAGE get_code_labels (set (MAP (FST o SND) p'))) ⊆ (raise_stub_location,0n) INSERT (store_consts_stub_location,0n) INSERT (* either came from wordLang *) IMAGE (\n.(n,0n)) (BIGUNION (set (MAP (λ(n,m,pp,md). (get_code_labels pp)) p))) UNION (* or has been introduced into the handler labels *) BIGUNION (set (MAP (λ(n,pp,md). (stack_get_handler_labels n pp)) p')) -/
theorem compile_word_to_stack_code_labels : ∀ ac perf k p bs p' bs',
    EVERY (fun (n,m,pp,md) => wordConvs.good_handlers n pp) p ∧ perf = false ∧ compile_word_to_stack ac perf k p bs = (p',bs') →
    SUBSET (BIGUNION (IMAGE stackProps.get_code_labels (LIST_TO_SET (MAP (fun p => p.2.1) p'))))
        (INSERT (wordLang.raise_stub_location,0) (INSERT (wordLang.store_consts_stub_location,0)
        (UNION (IMAGE (fun n => (n,0)) (BIGUNION (LIST_TO_SET (MAP (fun (n,m,pp,md) => wordConvs.get_code_labels pp) p))))
          (BIGUNION (LIST_TO_SET (MAP (fun (n,pp,md) => stackProps.stack_get_handler_labels n pp) p')))))) := by
  rintro ac perf k p bs p' bs' ⟨hg, rfl, hq⟩
  have hq' : (compile_word_to_stack ac false k p bs).1 = p' := by rw [hq]
  subst hq'
  rintro l ⟨_, ⟨q, rfl, hq⟩, hl⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  rcases _root_.Aux.M13PartN.cws_code (_root_.Aux.M13PartN.every_mem.mp hg) x hx l hl with
    h | h | ⟨m, h, y, hy, h'⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨m, h, _, List.mem_map.mpr ⟨y, hy, rfl⟩, h'⟩))
  · exact .inr (.inr (.inr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, h⟩))

/- HOL4: compile (asm_conf:asm_config) F (progs:(num # num # wordLang$prog # metadata) list) = (bytes,bs,fs,prog') ∧ good_code_labels progs elabs ⇒ stack_good_code_labels prog' elabs -/
theorem word_to_stack_good_code_labels : word_to_stack.compile asm_conf false progs = (bytes,bs,fs,prog') ∧
    wordConvs.good_code_labels progs elabs → stackProps.stack_good_code_labels prog' elabs := by
  rintro ⟨hc, h⟩
  have := _root_.Aux.M13PartN.good_code_compile (ac := asm_conf) h
  rw [hc] at this; exact this

/- HOL4: raise_stub_location ∈ elabs ∧ store_consts_stub_location ∈ elabs ∧ compile_word_to_stack (ac:asm_config) F k (prog:(num # num # wordLang$prog # metadata) list) bs = (prog',fs', bs') ⇒ good_code_labels prog elabs ⇒ stack_good_code_labels prog' elabs -/
theorem word_to_stack_good_code_labels_incr {prog : List (Nat × Nat × wordLang.prog × metadata)} :
    elabs wordLang.raise_stub_location ∧ elabs wordLang.store_consts_stub_location ∧
      compile_word_to_stack ac false k prog bs = (prog',fs',bs') →
    wordConvs.good_code_labels prog elabs → stackProps.stack_good_code_labels prog' elabs := by
  rintro ⟨h1, h2, hc⟩ h
  have := _root_.Aux.M13PartN.good_code_cws (ac := ac) (k := k) (bs := bs) h1 h2 h
  rw [hc] at this; exact this

/- HOL4: x SUBSET y ==> x SUBSET y UNION z -/
theorem sub_union_lemma {β : Type} {x y z : HOL.set β} : SUBSET x y → SUBSET x (UNION y z) := by
  intro h a ha
  exact Or.inl (h a ha)

/- HOL4: EVERY (λ(n,m,pp,md). good_handlers n pp) (prog:(num # num # wordLang$prog # metadata) list) ⇒ compile (asm_conf:asm_config) F prog = (bytes,bs,fs,prog') ⇒ stack_good_handler_labels prog' -/
theorem word_to_stack_good_handler_labels {prog : List (Nat × Nat × wordLang.prog × metadata)} :
    EVERY (fun (n,m,pp,md) => wordConvs.good_handlers n pp) prog →
    word_to_stack.compile asm_conf false prog = (bytes,bs,fs,prog') → stackProps.stack_good_handler_labels prog' := by
  intro hg hc
  have := _root_.Aux.M13PartN.good_hand_compile (ac := asm_conf) (_root_.Aux.M13PartN.every_mem.mp hg)
  rw [hc] at this; exact this

/- HOL4: EVERY (λ(n,m,pp,md). good_handlers n pp) (prog:(num # num # wordLang$prog # metadata) list) ⇒ compile_word_to_stack (ac:asm_config) F k prog bs = (prog',fs', bs') ⇒ stack_good_handler_labels prog' -/
theorem word_to_stack_good_handler_labels_incr {prog : List (Nat × Nat × wordLang.prog × metadata)} :
    EVERY (fun (n,m,pp,md) => wordConvs.good_handlers n pp) prog →
    compile_word_to_stack ac false k prog bs = (prog',fs',bs') → stackProps.stack_good_handler_labels prog' := by
  intro hg hc
  have := _root_.Aux.M13PartN.good_hand_cws (ac := ac) (k := k) (bs := bs) (_root_.Aux.M13PartN.every_mem.mp hg)
  rw [hc] at this; exact this

/- HOL4: !xs kf. no_install $ wMoveAux xs kf -/
theorem wMoveAux_no_install_lem : ∀ xs kf, stackProps.no_install (wMoveAux xs kf) :=
  fun xs kf => _root_.Aux.M13PartN.noi_moveAux' kf xs

/- HOL4: !l prog. no_install (wStackLoad l prog) = no_install prog -/
theorem wStackLoad_no_install_lem : ∀ l prog, stackProps.no_install (wStackLoad l prog) ↔ stackProps.no_install prog := by
  intro l
  induction l with
  | nil => simp [wStackLoad]
  | cons x xs ih => simp [wStackLoad, stackProps.no_install, ih]

/- HOL4: (!reg. no_install $ prog reg) ==> no_install (wRegWrite1 prog r kf) -/
theorem wRegWrite1_no_install_lem {prog : Nat → stackLang.prog} : (∀ reg, stackProps.no_install (prog reg)) →
    stackProps.no_install (wRegWrite1 prog r kf) :=
  fun h => (_root_.Aux.M13PartN.base_noi kf.1).write1 (fun _ => h _) (fun _ => h _)

/- HOL4: (!reg. no_install $ prog reg) ==> no_install (wRegWrite2 prog r kf) -/
theorem wRegWrite2_no_install_lem {prog : Nat → stackLang.prog} : (∀ reg, stackProps.no_install (prog reg)) →
    stackProps.no_install (wRegWrite2 prog r kf) :=
  fun h => (_root_.Aux.M13PartN.base_noi kf.1).write2 (fun _ => h _) (fun _ => h _)

/- HOL4: no_install $ FST (wLive bits live bs kf) -/
theorem wLive_no_install_lem : stackProps.no_install (wLive bits live bs kf).1 :=
  _root_.Aux.M13PartN.noi_live' _ _ _ _

/- HOL4: !n start offset i p. no_install (stack_move n start offset i p) = no_install p -/
theorem stack_move_no_install_lem : ∀ n start offset i p,
    stackProps.no_install (stack_move n start offset i p) ↔ stackProps.no_install p := by
  intro n
  induction n with
  | zero => simp [stack_move]
  | succ n ih => simp [stack_move, stackProps.no_install, ih]

/- HOL4: ∀k f n. no_install (copy_ret_aux k f n) -/
theorem copy_ret_aux_no_install : ∀ k f n, stackProps.no_install (copy_ret_aux k f n) := by
  intro k f n
  induction n with
  | zero => simp [copy_ret_aux, stackLang.list_Seq, stackProps.no_install]
  | succ n ih => simp [copy_ret_aux, stackLang.list_Seq, stackProps.no_install, ih]

/- HOL4: no_install (copy_ret perf b kf vs kont) ⇔ no_install kont -/
theorem copy_ret_no_install : stackProps.no_install (copy_ret perf b kf vs kont) ↔ stackProps.no_install kont := by
  by_cases h : num_stack_ret kf.1 vs = 0 <;>
    simp [copy_ret, h, SeqStackFree, stackProps.no_install, copy_ret_aux_no_install]

/- HOL4: !ac perf prog bs kf prog' bs'. wordConvs$no_install prog /\ comp ac perf prog bs kf = (prog',bs') ∧ perf = F ==> stackProps$no_install prog' -/
theorem comp_no_install : ∀ ac perf prog bs kf prog' bs',
    wordConvs.no_install prog ∧ comp ac perf prog bs kf = (prog',bs') ∧ perf = false → stackProps.no_install prog' := by
  rintro ac perf prog bs kf prog' bs' ⟨h, hc, -⟩
  have := _root_.Aux.M13PartN.comp_noi (conf := ac) (perf := perf) (bs := bs) (kf := kf) h
  rw [hc] at this; exact this

/- HOL4: !ac perf k prog bs prog' fs' bs'. EVERY (\(n,m,pp,md). wordConvs$no_install pp) prog /\ compile_word_to_stack ac perf k prog bs = (prog',fs', bs') ∧ perf = F ⇒ EVERY (\(a,p,md). no_install p) prog' -/
theorem compile_word_to_stack_no_install : ∀ ac perf k prog bs prog' fs' bs',
    EVERY (fun (n,m,pp,md) => wordConvs.no_install pp) prog ∧ compile_word_to_stack ac perf k prog bs = (prog',fs',bs') ∧
      perf = false → EVERY (fun (a,p,md) => stackProps.no_install p) prog' := by
  rintro ac perf k prog bs prog' fs' bs' ⟨h, hc, -⟩
  have hq' : (compile_word_to_stack ac perf k prog bs).1 = prog' := by rw [hc]
  subst hq'
  exact _root_.Aux.M13PartN.every_mem.mpr (_root_.Aux.M13PartN.cws_all
    (P := stackProps.no_install) (W := wordConvs.no_install)
    (fun a p bs kf _ hp => ⟨trivial, _root_.Aux.M13PartN.comp_noi hp⟩)
    (_root_.Aux.M13PartN.every_mem.mp h))

/- HOL4: !xs kf. no_shmemop $ wMoveAux xs kf -/
theorem wMoveAux_no_shmemop_lem : ∀ xs kf, stackProps.no_shmemop (wMoveAux xs kf) :=
  fun xs kf => _root_.Aux.M13PartN.nos_moveAux kf xs

/- HOL4: !l prog. no_shmemop (wStackLoad l prog) = no_shmemop prog -/
theorem wStackLoad_no_shmemop_lem : ∀ l prog, stackProps.no_shmemop (wStackLoad l prog) ↔ stackProps.no_shmemop prog := by
  intro l
  induction l with
  | nil => simp [wStackLoad]
  | cons x xs ih => simp [wStackLoad, stackProps.no_shmemop, ih]

/- HOL4: (!reg. no_shmemop $ prog reg) ==> no_shmemop (wRegWrite1 prog r kf) -/
theorem wRegWrite1_no_shmemop_lem {prog : Nat → stackLang.prog} : (∀ reg, stackProps.no_shmemop (prog reg)) →
    stackProps.no_shmemop (wRegWrite1 prog r kf) :=
  fun h => (_root_.Aux.M13PartN.base_nos kf.1).write1 (fun _ => h _) (fun _ => h _)

/- HOL4: (!reg. no_shmemop $ prog reg) ==> no_shmemop (wRegWrite2 prog r kf) -/
theorem wRegWrite2_no_shmemop_lem {prog : Nat → stackLang.prog} : (∀ reg, stackProps.no_shmemop (prog reg)) →
    stackProps.no_shmemop (wRegWrite2 prog r kf) :=
  fun h => (_root_.Aux.M13PartN.base_nos kf.1).write2 (fun _ => h _) (fun _ => h _)

/- HOL4: no_shmemop $ FST (wLive bits live bs kf) -/
theorem wLive_no_shmemop_lem : stackProps.no_shmemop (wLive bits live bs kf).1 :=
  _root_.Aux.M13PartN.nos_live _ _ _ _

/- HOL4: !n start offset i p. no_shmemop (stack_move n start offset i p) = no_shmemop p -/
theorem stack_move_no_shmemop_lem : ∀ n start offset i p,
    stackProps.no_shmemop (stack_move n start offset i p) ↔ stackProps.no_shmemop p := by
  intro n
  induction n with
  | zero => simp [stack_move]
  | succ n ih => simp [stack_move, stackProps.no_shmemop, ih]

/- HOL4: ∀k f n. no_shmemop (copy_ret_aux k f n) -/
theorem copy_ret_aux_no_shmemop : ∀ k f n, stackProps.no_shmemop (copy_ret_aux k f n) := by
  intro k f n
  induction n with
  | zero => simp [copy_ret_aux, stackLang.list_Seq, stackProps.no_shmemop]
  | succ n ih => simp [copy_ret_aux, stackLang.list_Seq, stackProps.no_shmemop, ih]

/- HOL4: no_shmemop (copy_ret perf b kf vs kont) ⇔ no_shmemop kont -/
theorem copy_ret_no_shmemop : stackProps.no_shmemop (copy_ret perf b kf vs kont) ↔ stackProps.no_shmemop kont := by
  by_cases h : num_stack_ret kf.1 vs = 0 <;>
    simp [copy_ret, h, SeqStackFree, stackProps.no_shmemop, copy_ret_aux_no_shmemop]

/- HOL4: no_shmemop (perf_call_prefix l1 l2 kf0) -/
theorem perf_call_prefix_no_shmemop : stackProps.no_shmemop (perf_call_prefix l1 l2 kf0) := by simp [perf_call_prefix, stackLang.list_Seq, stackProps.no_shmemop]

/- HOL4: no_shmemop perf_call_suffix -/
theorem perf_call_suffix_no_shmemop : stackProps.no_shmemop perf_call_suffix := by simp [perf_call_suffix, stackLang.list_Seq, stackProps.no_shmemop]

/- HOL4: no_shmemop (PushHandler perf l1 l2 kff) -/
theorem PushHandler_no_shmemop : stackProps.no_shmemop (PushHandler perf l1 l2 kff) := by
  cases perf <;> simp [PushHandler, stackProps.no_shmemop, stackLang.list_Seq]

/- HOL4: no_shmemop (PopHandler perf kff prog) ⇔ no_shmemop prog -/
theorem PopHandler_no_shmemop {prog : stackLang.prog} : stackProps.no_shmemop (PopHandler perf kff prog) ↔ stackProps.no_shmemop prog := by
  simp [PopHandler, stackProps.no_shmemop]

/- HOL4: no_shmemop (StackHandlerArgs perf dest arg_count kff) -/
theorem StackHandlerArgs_no_shmemop : stackProps.no_shmemop (StackHandlerArgs perf dest arg_count kff) := by
  simp [StackHandlerArgs, StackArgs]
  rw [stack_move_no_shmemop_lem]
  simp [stackProps.no_shmemop]

/- HOL4: !ac perf prog bs kf prog' bs'. no_share_inst prog /\ comp ac perf prog bs kf = (prog',bs') ==> no_shmemop prog' -/
theorem comp_no_shmemop : ∀ ac perf prog bs kf prog' bs',
    wordConvs.no_share_inst prog ∧ comp ac perf prog bs kf = (prog',bs') → stackProps.no_shmemop prog' := by
  rintro ac perf prog bs kf prog' bs' ⟨h, hc⟩
  have := _root_.Aux.M13PartN.comp_nos (conf := ac) (perf := perf) (bs := bs) (kf := kf) h
  rw [hc] at this; exact this

/- HOL4: !ac perf k prog bs prog' fs' bs'. EVERY (\(n,m,pp,md). no_share_inst pp) prog /\ compile_word_to_stack ac perf k prog bs = (prog',fs', bs') ⇒ EVERY (\(a,p,md). no_shmemop p) prog' -/
theorem compile_word_to_stack_no_share_inst : ∀ ac perf k prog bs prog' fs' bs',
    EVERY (fun (n,m,pp,md) => wordConvs.no_share_inst pp) prog ∧ compile_word_to_stack ac perf k prog bs = (prog',fs',bs') →
    EVERY (fun (a,p,md) => stackProps.no_shmemop p) prog' := by
  rintro ac perf k prog bs prog' fs' bs' ⟨h, hc⟩
  have hq' : (compile_word_to_stack ac perf k prog bs).1 = prog' := by rw [hc]
  subst hq'
  exact _root_.Aux.M13PartN.every_mem.mpr (_root_.Aux.M13PartN.cws_all
    (P := stackProps.no_shmemop) (W := wordConvs.no_share_inst)
    (fun a p bs kf _ hp => ⟨trivial, _root_.Aux.M13PartN.comp_nos hp⟩)
    (_root_.Aux.M13PartN.every_mem.mp h))

/- HOL4: compile (cf:asm_config) F (prog:(num # num # wordLang$prog # metadata) list) = (bs,fs,ns,prog') /\ EVERY (\(n,m,pp,md). no_share_inst pp) prog ==> EVERY (\(a,p,md). no_shmemop p) prog' -/
theorem compile_no_shmemop {prog : List (Nat × Nat × wordLang.prog × metadata)} :
    word_to_stack.compile cf false prog = (bs,fs,ns,prog') ∧ EVERY (fun (n,m,pp,md) => wordConvs.no_share_inst pp) prog →
    EVERY (fun (a,p,md) => stackProps.no_shmemop p) prog' := by
  rintro ⟨hc, h⟩
  have hq' : (word_to_stack.compile cf false prog).2.2.2 = prog' := by rw [hc]
  subst hq'
  exact _root_.Aux.M13PartN.every_mem.mpr (_root_.Aux.M13PartN.compile_all
    (P := stackProps.no_shmemop) (W := wordConvs.no_share_inst)
    (_root_.Aux.M13PartN.raise_noi _).2 (_root_.Aux.M13PartN.store_noi _).2
    (fun a p bs kf _ hp => ⟨trivial, _root_.Aux.M13PartN.comp_nos hp⟩)
    (_root_.Aux.M13PartN.every_mem.mp h))

/- HOL4: ALL_DISTINCT (MAP FST prog) ∧ no_install_code (fromAList prog) ∧ word_to_stack$compile (ac:asm_config) F (prog:(num # num # wordLang$prog # metadata) list) = (bm, c, fs, p) ⇒ EVERY (λ(n,x,md). no_install x) p -/
theorem word_to_stack_compile_no_install {prog : List (Nat × Nat × wordLang.prog × metadata)} :
    ALL_DISTINCT (MAP Prod.fst prog) ∧ wordProps.no_install_code (sptree.fromAList prog) ∧
      word_to_stack.compile ac false prog = (bm,c,fs,p) → EVERY (fun (n,x,md) => stackProps.no_install x) p := by
  rintro ⟨hd, h, hc⟩
  have hq' : (word_to_stack.compile ac false prog).2.2.2 = p := by rw [hc]
  subst hq'
  exact _root_.Aux.M13PartN.every_mem.mpr (_root_.Aux.M13PartN.compile_all
    (P := stackProps.no_install) (W := wordConvs.no_install)
    (_root_.Aux.M13PartN.raise_noi _).1 (_root_.Aux.M13PartN.store_noi _).1
    (fun a p bs kf _ hp => ⟨trivial, _root_.Aux.M13PartN.comp_noi hp⟩)
    (_root_.Aux.M13PartN.no_install_of_code hd h))


end
end word_to_stackProof

