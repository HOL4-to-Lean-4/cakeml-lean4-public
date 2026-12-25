import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Semantics.Ffi.Ffi
import CakeML.Misc.Misc
import CakeML.Prelude.PrefixLub
import CakeML.Prelude.IeeeConversions
import CakeML.Semantics.FpSem
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.BackendMetadataSizes
import CakeML.Aux.M12PartF.Bytes

open Classical
noncomputable section
namespace wordSem
open HOL wordLang asm stackLang backend_common ffi


/- HOL4: word_op op (ws:('a word) list) = case (op,ws) of ... -/
def word_op {α : Type} (op : binop) (ws : List (HOL.word α)) : Option (HOL.word α) :=
  match op, ws with
  | .And, xs => some (xs.foldr HOL.word_and (HOL.n2w 0 - 1))
  | .Add, xs => some (xs.foldr HOL.word_add (HOL.n2w 0))
  | .Or, xs => some (xs.foldr HOL.word_or (HOL.n2w 0))
  | .Xor, xs => some (xs.foldr HOL.word_xor (HOL.n2w 0))
  | .Sub, [x, y] => some (x - y)
  | _, _ => none

/- HOL4: word_sh sh (w:'a word) n = if n <> 0 /\ n >= dimindex(:α) then NONE else ... -/
def word_sh {α : Type} (sh : ast.shift) (w : HOL.word α) (n : Nat) : Option (HOL.word α) :=
  if n ≠ 0 ∧ n ≥ HOL.dimindex α then none else some (match sh with
    | .Lsl => HOL.word_lsl w n | .Lsr => HOL.word_lsr w n | .Asr => HOL.word_asr w n | .Ror => HOL.word_ror w n)

/- HOL4: upper_w2w w = if dimindex(:'a) = 32 then w2w w << 32 else (w2w w):word64 -/
def upper_w2w {α : Type} (w : HOL.word α) : word64 :=
  if HOL.dimindex α = 32 then (HOL.w2w w <<< 32) else HOL.w2w w

/- HOL4: word_add_carry l r c = let res = w2n l + w2n r + (if c = 0w then 0 else 1) in (n2w res,if dimword(:α) ≤ res then 1w else 0w) -/
def word_add_carry {α : Type} (l r c : HOL.word α) : HOL.word α × HOL.word α :=
  let res := HOL.w2n l + HOL.w2n r + (if c = HOL.n2w 0 then 0 else 1)
  (HOL.n2w res, if HOL.dimword α ≤ res then HOL.n2w 1 else HOL.n2w 0)

/- HOL4: word_loc = Word ('a word) | Loc num num -/
inductive word_loc (α : Type) where
  | Word : HOL.word α → word_loc α
  | Loc : Nat → Nat → word_loc α
  deriving Inhabited
export word_loc (Word Loc)

/- HOL4: buffer = <| position : 'a word; buffer : 'b word list; space_left : num |> -/
structure buffer (α β : Type) where
  position : HOL.word α
  buffer : List (HOL.word β)
  space_left : Nat
  deriving Inhabited

/- HOL4: buffer_flush cb w1 w2 = ... -/
def buffer_flush {α β γ : Type} (cb : buffer α β) (w1 w2 : HOL.word α) : Option (List (HOL.word β) × buffer α γ) :=
  if cb.position = w1 ∧ cb.position + HOL.n2w (HOL.dimindex β / 8) * HOL.n2w cb.buffer.length = w2 then
    some (cb.buffer, { position := w2, buffer := [], space_left := cb.space_left }) else none

/- HOL4: buffer_write cb w b = ... -/
def buffer_write {α β : Type} (cb : buffer α β) (w : HOL.word α) (b : HOL.word β) : Option (buffer α β) :=
  if cb.position + HOL.n2w (HOL.dimindex β / 8) * HOL.n2w cb.buffer.length = w ∧ 0 < cb.space_left then
    some { cb with buffer := cb.buffer ++ [b], space_left := cb.space_left - 1 } else none

/- HOL4: is_fwd_ptr (Word w) = ((w && 3w) = 0w); is_fwd_ptr _ = F -/
def is_fwd_ptr {α : Type} : word_loc α → Prop | .Word w => (w &&& HOL.n2w 3) = HOL.n2w 0 | .Loc _ _ => False
/- HOL4: theWord (Word w) = w -/
opaque theWord_unspecified {α : Type} (v1 v2 : Nat) : HOL.word α
def theWord {α : Type} : word_loc α → HOL.word α
  | .Word w => w
  | .Loc v1 v2 => theWord_unspecified v1 v2
/- HOL4: isWord (Word a) = T; isWord _ = F -/
def isWord {α : Type} : word_loc α → Prop | .Word _ => True | .Loc _ _ => False

/- HOL4: word_cmp equations -/
def word_cmp {α : Type} : cmp → word_loc α → word_loc α → Option Prop
  | .Equal, .Word x, .Word y => some (x = y)
  | .Less, .Word x, .Word y => some (HOL.word_lt x y)
  | .Lower, .Word x, .Word y => some (HOL.word_lo x y)
  | .Test, .Word x, .Word y => some ((x &&& y) = HOL.n2w 0)
  | .Test, .Loc _ n, .Word y => if n ≠ 0 then none else if y = HOL.n2w 1 then some True else none
  | .NotEqual, .Word x, .Word y => some (x ≠ y)
  | .NotLess, .Word x, .Word y => some (¬ HOL.word_lt x y)
  | .NotLower, .Word x, .Word y => some (¬ HOL.word_lo x y)
  | .NotTest, .Word x, .Word y => some ((x &&& y) ≠ HOL.n2w 0)
  | .NotTest, .Loc _ n, .Word y => if n ≠ 0 then none else if y = HOL.n2w 1 then some False else none
  | _, _, _ => none

def mem_load_32 {α : Type} (m : HOL.word α → word_loc α) (dm : HOL.set (HOL.word α)) (be : Prop) (w : HOL.word α) : Option word32 :=
  if HOL.aligned 2 w then match m (HOL.byte_align w) with
    | .Loc _ _ => none
    | .Word v => if dm (HOL.byte_align w) then some (HOL.word_of_bytes be (HOL.n2w 0) [HOL.get_byte w v be, HOL.get_byte (w+1) v be, HOL.get_byte (w+2) v be, HOL.get_byte (w+3) v be]) else none
  else none
def mem_store_32 {α : Type} (m : HOL.word α → word_loc α) (dm : HOL.set (HOL.word α)) (be : Prop) (w : HOL.word α) (hw : word32) : Option (HOL.word α → word_loc α) :=
  if HOL.aligned 2 w then match m (HOL.byte_align w) with
    | .Word v => if dm (HOL.byte_align w) then let v0 := HOL.set_byte w (HOL.get_byte (HOL.n2w 0) hw be) v be; let v1 := HOL.set_byte (w+1) (HOL.get_byte (HOL.n2w 1) hw be) v0 be; let v2 := HOL.set_byte (w+2) (HOL.get_byte (HOL.n2w 2) hw be) v1 be; let v3 := HOL.set_byte (w+3) (HOL.get_byte (HOL.n2w 3) hw be) v2 be; some (HOL.UPDATE (HOL.byte_align w) (.Word v3) m) else none
    | _ => none
  else none
def mem_load_byte_aux {α : Type} (m : HOL.word α → word_loc α) (dm : HOL.set (HOL.word α)) (be : Prop) (w : HOL.word α) : Option word8 :=
  match m (HOL.byte_align w) with | .Loc _ _ => none | .Word v => if dm (HOL.byte_align w) then some (HOL.get_byte w v be) else none
def mem_store_byte_aux {α : Type} (m : HOL.word α → word_loc α) (dm : HOL.set (HOL.word α)) (be : Prop) (w : HOL.word α) (b : word8) : Option (HOL.word α → word_loc α) :=
  match m (HOL.byte_align w) with | .Word v => if dm (HOL.byte_align w) then some (HOL.UPDATE (HOL.byte_align w) (.Word (HOL.set_byte w b v be)) m) else none | _ => none
def write_bytearray {α : Type} (a : HOL.word α) : List word8 → (HOL.word α → word_loc α) → HOL.set (HOL.word α) → Prop → (HOL.word α → word_loc α)
  | [], m, _, _ => m
  | b :: bs, m, dm, be => match mem_store_byte_aux (write_bytearray (a+1) bs m dm be) dm be a b with | some m' => m' | none => m

/- HOL4: stack_frame = StackFrame (num option) ((num # word_loc) list) ((num # word_loc) list) ((num # num # num) option) -/
inductive stack_frame (α : Type) where
  | StackFrame : Option Nat → List (Nat × word_loc α) → List (Nat × word_loc α) → Option (Nat × Nat × Nat) → stack_frame α
  deriving Inhabited
export stack_frame (StackFrame)
/- HOL4: Type gc_fun_type =
  ``: ('a word_loc list) # (('a word) -> ('a word_loc)) # ('a word) set #
      (store_name |-> 'a word_loc) ->
      (('a word_loc list) # (('a word) -> ('a word_loc)) #
      (store_name |-> 'a word_loc)) option`` -/
/- The optional parameter allows a second explicit type argument, while the
   finite-map key remains the fixed HOL4 store_name type. -/
abbrev gc_fun_type (α : Type) (_store : Type := store_name) :=
  (List (word_loc α) × (HOL.word α → word_loc α) × HOL.set (HOL.word α) × HOL.fmap store_name (word_loc α)) →
    Option (List (word_loc α) × (HOL.word α → word_loc α) × HOL.fmap store_name (word_loc α))
/- HOL4: gc_bij_ok seq' = !n. BIJ (seq' n) UNIV UNIV -/
def gc_bij_ok (seq' : Nat → Nat → Nat) : Prop := ∀ n, HOL.BIJ (seq' n) HOL.UNIV HOL.UNIV

/- HOL4: state record -/
structure state (α C F : Type) where
  locals : HOL.num_map (word_loc α)
  locals_size : Option Nat
  fp_regs : HOL.fmap Nat word64
  store : HOL.fmap store_name (word_loc α)
  stack : List (stack_frame α)
  stack_limit : Nat
  stack_max : Option Nat
  stack_size : HOL.num_map Nat
  memory : HOL.word α → word_loc α
  mdomain : HOL.set (HOL.word α)
  sh_mdomain : HOL.set (HOL.word α)
  permute : Nat → Nat → Nat
  compile : C → List (Nat × Nat × wordLang.prog × metadata) → Option (List word8 × List (HOL.word α) × C)
  compile_oracle : Nat → C × List (Nat × Nat × wordLang.prog × metadata)
  code_buffer : buffer α (Fin 8)
  data_buffer : buffer α α
  gc_fun : gc_fun_type α store_name
  handler : Nat
  clock : Nat
  termdep : Nat
  code : HOL.num_map (Nat × wordLang.prog × metadata)
  be : Prop
  ptr_eq_oracle : Option (Nat → Nat → Prop)
  ptr_eq_rel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop
  ffi : ffi_state F

/- HOL4: state = <| locals; locals_size; fp_regs; store; stack; stack_limit;
  stack_max; stack_size; memory; mdomain; sh_mdomain; permute; compile;
  compile_oracle; code_buffer; data_buffer; gc_fun; handler; clock; termdep;
  code; be; ptr_eq_oracle; ptr_eq_rel; ffi |> -/
instance {α C F : Type} [Nonempty C] [Nonempty F] : Nonempty (state α C F) :=
  ⟨{ locals := HOL.LN, locals_size := none, fp_regs := HOL.FEMPTY,
     store := HOL.FEMPTY, stack := [], stack_limit := 0, stack_max := none,
     stack_size := HOL.LN, memory := fun _ => .Loc 0 0, mdomain := HOL.EMPTY,
     sh_mdomain := HOL.EMPTY, permute := fun _ n => n, compile := fun _ _ => none,
     compile_oracle := fun _ => (HOL.ARB, []), code_buffer := default,
     data_buffer := default, gc_fun := fun _ => none, handler := 0, clock := 0,
     termdep := 0, code := HOL.LN, be := False, ptr_eq_oracle := none,
     ptr_eq_rel := fun _ _ _ _ _ => False,
     ffi := ⟨fun _ _ _ _ => .Oracle_final .FFI_failed, HOL.ARB, []⟩ }⟩

def stack_size_frame {α : Type} : stack_frame α → Option Nat | .StackFrame n _ _ none => n | .StackFrame n _ _ (some _) => n.map (·+3)
def stack_size {α : Type} : List (stack_frame α) → Option Nat := List.foldr (fun f z => match stack_size_frame f, z with | some a, some b => some (a+b) | _,_ => none) (some 1)

/- HOL4: result = Result word_loc (word_loc list) | Exception word_loc word_loc | ... -/
inductive result (α : Type) where
  | Result : word_loc α → List (word_loc α) → result α | Exception : word_loc α → word_loc α → result α | Break : Nat → result α | Continue : Nat → result α | TimeOut | NotEnoughSpace | FinalFFI : final_event → result α | Error
  deriving Inhabited
export result (Result Exception Break Continue TimeOut NotEnoughSpace FinalFFI Error)
def isResult {α : Type} : result α → Prop | .Result _ _ => True | _ => False
def isException {α : Type} : result α → Prop | .Exception _ _ => True | _ => False
def dec_clock {α C F : Type} (s : state α C F) := { s with clock := s.clock - 1 }
def fix_clock {α C F β D G R : Type} (old : state α C F) (x : R × state β D G) := (x.1, { x.2 with clock := min old.clock x.2.clock, termdep := old.termdep })
def is_word {α : Type} : word_loc α → Prop | .Word _ => True | _ => False
/- HOL4: get_word (Word w) = w -/
opaque get_word_unspecified {α : Type} (v1 v2 : Nat) : HOL.word α
def get_word {α : Type} : word_loc α → HOL.word α
  | .Word w => w
  | .Loc v1 v2 => get_word_unspecified v1 v2
def mem_store {α C F : Type} (a : HOL.word α) (w : word_loc α) (s : state α C F) := if s.mdomain a then some { s with memory := HOL.UPDATE a w s.memory } else none
def mem_load {α C F : Type} (a : HOL.word α) (s : state α C F) := if s.mdomain a then some (s.memory a) else none
def the_words {α : Type} : List (Option (word_loc α)) → Option (List (HOL.word α)) | [] => some [] | x::xs => match x, the_words xs with | some (.Word w), some ys => some (w::ys) | _,_ => none
def get_var {α C F : Type} (v : Nat) (s : state α C F) := sptree.lookup v s.locals
def get_vars {α C F : Type} : List Nat → state α C F → Option (List (word_loc α)) | [],_ => some [] | v::vs,s => match get_var v s, get_vars vs s with | some x,some xs => some (x::xs) | _,_ => none
def set_var {α C F : Type} (v : Nat) (x : word_loc α) (s : state α C F) := { s with locals := sptree.insert v x s.locals }
def unset_var {α C F : Type} (v : Nat) (s : state α C F) := { s with locals := sptree.delete v s.locals }
def set_vars {α C F : Type} (vs : List Nat) (xs : List (word_loc α)) (s : state α C F) := { s with locals := sptree.alist_insert vs xs s.locals }
def get_store {α C F : Type} (v : store_name) (s : state α C F) := HOL.FLOOKUP s.store v
def set_store {α C F : Type} (v : store_name) (x : word_loc α) (s : state α C F) := { s with store := HOL.FUPDATE s.store (v,x) }
def word_exp {α C F : Type} : state α C F → wordLang.exp → Option (word_loc α)
  | s,.Const i => some (.Word (HOL.i2w i)) | s,.Var v => get_var v s | s,.Lookup n => get_store n s
  | s,.Load a => match word_exp s a with | some (.Word w) => mem_load w s | _ => none
  | s,.Op op es => match the_words (es.map (word_exp s)) with | some ws => (word_op op ws).map Word | none => none
  | s,.Shift sh a b => match (word_exp s a, word_exp s b) with | (some (.Word w),some (.Word n)) => (word_sh sh w (HOL.w2n n)).map Word | _ => none
def flush_state {α C F : Type} (all : Prop) (s : state α C F) := if all then { s with locals := HOL.LN, stack := [], store := HOL.FEMPTY, locals_size := some 0 } else { s with locals := HOL.LN, locals_size := some 0 }
/- HOL4: sh_mem_store a w s performs a mapped shared-memory write through call_FFI. -/
def sh_mem_store {α β C F : Type} (a w : HOL.word α) (s : state α C F) : Option (result β) × state α C F :=
  if s.sh_mdomain a then
    match ffi.call_FFI s.ffi (ffi.ffiname.SharedMem ffi.shmem_op.MappedWrite) [HOL.n2w 0] (HOL.word_to_bytes w False ++ HOL.word_to_bytes a False) with
    | ffi.ffi_result.FFI_final outcome => (some (.FinalFFI outcome), flush_state True s)
    | ffi.ffi_result.FFI_return new_ffi _ => (none, {s with ffi := new_ffi})
  else (some .Error, s)
/- HOL4: sh_mem_load a s = if a IN s.sh_mdomain then SOME (call_FFI ... MappedRead ...) else NONE -/
def sh_mem_load {α C F : Type} (a : HOL.word α) (s : state α C F) : Option (ffi_result F) :=
  if s.sh_mdomain a then some (ffi.call_FFI s.ffi (ffi.ffiname.SharedMem ffi.shmem_op.MappedRead) [HOL.n2w 0] (HOL.word_to_bytes a False)) else none
def sh_mem_store_byte {α β C F : Type} (a w : HOL.word α) (s : state α C F) : Option (result β) × state α C F :=
  if s.sh_mdomain (HOL.byte_align a) then
    match ffi.call_FFI s.ffi (ffi.ffiname.SharedMem ffi.shmem_op.MappedWrite) [HOL.n2w 1] ([HOL.get_byte (HOL.n2w 0) w False] ++ HOL.word_to_bytes a False) with
    | ffi.ffi_result.FFI_final outcome => (some (.FinalFFI outcome), flush_state True s)
    | ffi.ffi_result.FFI_return new_ffi _ => (none, {s with ffi := new_ffi})
  else (some .Error, s)
def sh_mem_store16 {α β C F : Type} (a w : HOL.word α) (s : state α C F) : Option (result β) × state α C F :=
  if s.sh_mdomain (HOL.byte_align a) then
    match ffi.call_FFI s.ffi (ffi.ffiname.SharedMem ffi.shmem_op.MappedWrite) [HOL.n2w 2] ((HOL.word_to_bytes w False).take 2 ++ HOL.word_to_bytes a False) with
    | ffi.ffi_result.FFI_final outcome => (some (.FinalFFI outcome), flush_state True s)
    | ffi.ffi_result.FFI_return new_ffi _ => (none, {s with ffi := new_ffi})
  else (some .Error, s)
def sh_mem_store32 {α β C F : Type} (a w : HOL.word α) (s : state α C F) : Option (result β) × state α C F :=
  if s.sh_mdomain (HOL.byte_align a) then
    match ffi.call_FFI s.ffi (ffi.ffiname.SharedMem ffi.shmem_op.MappedWrite) [HOL.n2w 4] ((HOL.word_to_bytes w False).take 4 ++ HOL.word_to_bytes a False) with
    | ffi.ffi_result.FFI_final outcome => (some (.FinalFFI outcome), flush_state True s)
    | ffi.ffi_result.FFI_return new_ffi _ => (none, {s with ffi := new_ffi})
  else (some .Error, s)
def sh_mem_load_byte {α C F : Type} (a : HOL.word α) (s : state α C F) : Option (ffi_result F) :=
  if s.sh_mdomain (HOL.byte_align a) then some (ffi.call_FFI s.ffi (ffi.ffiname.SharedMem ffi.shmem_op.MappedRead) [HOL.n2w 1] (HOL.word_to_bytes a False)) else none
def sh_mem_load16 {α C F : Type} (a : HOL.word α) (s : state α C F) : Option (ffi_result F) :=
  if s.sh_mdomain (HOL.byte_align a) then some (ffi.call_FFI s.ffi (ffi.ffiname.SharedMem ffi.shmem_op.MappedRead) [HOL.n2w 2] (HOL.word_to_bytes a False)) else none
def sh_mem_load32 {α C F : Type} (a : HOL.word α) (s : state α C F) : Option (ffi_result F) :=
  if s.sh_mdomain (HOL.byte_align a) then some (ffi.call_FFI s.ffi (ffi.ffiname.SharedMem ffi.shmem_op.MappedRead) [HOL.n2w 4] (HOL.word_to_bytes a False)) else none
def sh_mem_set_var {α β C F : Type} : Option (ffi_result F) → Nat → state α C F → Option (result β) × state α C F
  | some (ffi.ffi_result.FFI_final outcome), _, s => (some (.FinalFFI outcome), flush_state True s)
  | some (ffi.ffi_result.FFI_return new_ffi bytes), v, s => (none, set_var v (.Word (HOL.word_of_bytes False (HOL.n2w 0) bytes)) {s with ffi := new_ffi})
  | _, _, s => (some .Error, s)
def share_inst {α β C F : Type} : memop → Nat → HOL.word α → state α C F → Option (result β) × state α C F
  | .Load, v, ad, s => sh_mem_set_var (sh_mem_load ad s) v s
  | .Load8, v, ad, s => sh_mem_set_var (sh_mem_load_byte ad s) v s
  | .Load16, v, ad, s => sh_mem_set_var (sh_mem_load16 ad s) v s
  | .Load32, v, ad, s => sh_mem_set_var (sh_mem_load32 ad s) v s
  | .Store, v, ad, s => match get_var v s with | some (.Word w) => sh_mem_store ad w s | _ => (some .Error,s)
  | .Store8, v, ad, s => match get_var v s with | some (.Word w) => sh_mem_store_byte ad w s | _ => (some .Error,s)
  | .Store16, v, ad, s => match get_var v s with | some (.Word w) => sh_mem_store16 ad w s | _ => (some .Error,s)
  | .Store32, v, ad, s => match get_var v s with | some (.Word w) => sh_mem_store32 ad w s | _ => (some .Error,s)
/- HOL4: call_env args size s = s with locals := fromList2 args; locals_size := size; stack_max := OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 (+) (stack_size s.stack) size) -/
def call_env {α C F : Type} (args : List (word_loc α)) (size : Option Nat) (s : state α C F) :=
  { { { s with locals := misc.fromList2 args } with locals_size := size } with
    stack_max := HOL.OPTION_MAP2 max s.stack_max (HOL.OPTION_MAP2 (· + ·) (stack_size s.stack) size) }

/- HOL4: list_rearrange mover xs = if mover PERMUTES count (LENGTH xs) then GENLIST (λi. xs❲mover i❳) (LENGTH xs) else xs -/
def list_rearrange {β : Type} [Nonempty β] (mover : Nat → Nat) (xs : List β) :=
  if HOL.BIJ mover (HOL.count xs.length) (HOL.count xs.length) then HOL.GENLIST (fun i => HOL.EL (mover i) xs) xs.length else xs

/- HOL4: key_val_compare x y ⇔ a > a' ∨ a = a' ∧ case b of Word x => (case b' of Word y => x ≤ y | Loc _ _ => T) | Loc a b => case b' of Word _ => F | Loc a' b' => a > a' ∨ a = a' ∧ b ≥ b' -/
def key_val_compare {α : Type} (x y : Nat × word_loc α) : Prop :=
  x.1 > y.1 ∨ x.1 = y.1 ∧ match x.2, y.2 with
    | .Word a, .Word b => HOL.word_le a b
    | .Word _, .Loc _ _ => True
    | .Loc a b, .Word _ => False
    | .Loc a b, .Loc c d => a > c ∨ (a = c ∧ b ≥ d)

/- HOL4: env_to_list env bij_seq = let mover = bij_seq 0; permute n = bij_seq (n+1); l = sort key_val_compare (toAList env); l = list_rearrange mover l in (l,permute) -/
def env_to_list {α : Type} (env : HOL.num_map (word_loc α)) (bij_seq : Nat → Nat → Nat) : List (Nat × word_loc α) × (Nat → Nat → Nat) :=
  let mover := bij_seq 0
  let permute := fun n => bij_seq (n + 1)
  let l := mllist.sort key_val_compare (sptree.toAList env)
  (list_rearrange mover l, permute)

/- HOL4: push_env envs NONE s and push_env envs (SOME (w,h,l1,l2)) s -/
def push_env {α C F : Type} (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (handler_info : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F) : state α C F :=
  let l0 := sptree.toAList envs.1
  let lp := env_to_list envs.2 s.permute
  let frame := stack_frame.StackFrame s.locals_size l0 lp.1 (handler_info.map (fun h => (s.handler,h.2.2.1,h.2.2.2)))
  let st := frame :: s.stack
  { { { { s with stack := st } with stack_max := HOL.OPTION_MAP2 max s.stack_max (stack_size st) } with permute := lp.2 } with
    handler := match handler_info with | none => s.handler | some _ => s.stack.length }

/- HOL4: pop_env s restores the two saved environments and handler. -/
def pop_env {α C F : Type} (s : state α C F) : Option (state α C F) :=
  match s.stack with
  | .StackFrame m e0 e none :: xs => some { s with locals := sptree.union (sptree.fromAList e) (sptree.fromAList e0), stack := xs, locals_size := m }
  | .StackFrame m e0 e (some (n,_,_)) :: xs => some { s with locals := sptree.union (sptree.fromAList e) (sptree.fromAList e0), stack := xs, locals_size := m, handler := n }
  | _ => none
/- HOL4: jump_exc s = if s.handler < LENGTH s.stack then case LASTN (s.handler+1) s.stack of StackFrame ... (SOME (n,l1,l2)) :: xs => SOME (...) else NONE -/
def jump_exc {α C F : Type} (s : state α C F) : Option (state α C F × Nat × Nat) :=
  if s.handler < s.stack.length then
    match HOL.LASTN (s.handler + 1) s.stack with
    | .StackFrame m e0 e (some (n,l1,l2)) :: xs =>
      some ({ { { { s with handler := n } with locals := sptree.union (sptree.fromAList e) (sptree.fromAList e0) } with stack := xs } with locals_size := m }, l1, l2)
    | _ => none
  else none
/- HOL4: cut_names name_set env =
      if domain name_set SUBSET domain env
      then SOME (inter env name_set)
      else NONE -/
def cut_names {α β : Type} (ns : HOL.num_map α) (env : HOL.num_map β) :=
  if HOL.SUBSET (sptree.domain ns) (sptree.domain env) then some (sptree.inter env ns) else none
/- HOL4: cut_envs (name_sets:cutsets) env =
    case cut_names (FST name_sets) env, cut_names (SND name_sets) env of
    | (SOME e1, SOME e2) => SOME (e1, e2)
    | _ => NONE -/
def cut_envs {α : Type} (ns : wordLang.cutsets) (env : HOL.num_map α) :=
  match cut_names ns.1 env, cut_names ns.2 env with
  | some a, some b => some (a,b)
  | _, _ => none
/- HOL4: cut_env (name_sets:cutsets) env =
    case cut_envs name_sets env of
    | SOME (e1, e2) => SOME (union e2 e1)
    | _ => NONE -/
def cut_env {α : Type} (ns : wordLang.cutsets) (env : HOL.num_map α) :=
  (cut_envs ns env).map (fun p => sptree.union p.2 p.1)
/- HOL4: cut_state names ^s =
    case cut_env names s.locals of
    | NONE => NONE
    | SOME env => SOME (s with locals := env) -/
def cut_state {α C F : Type} (ns : wordLang.cutsets) (s : state α C F) : Option (state α C F) :=
  (cut_env ns s.locals).map (fun e => { s with locals := e })
/- HOL4: cut_state_opt names ^s = case names of NONE => SOME s | SOME names => cut_state names s -/
def cut_state_opt {α C F : Type} (names : Option wordLang.cutsets) (s : state α C F) : Option (state α C F) :=
  match names with
  | none => some s
  | some ns => cut_state ns s
/- HOL4: find_code (SOME p) args code ssize = case lookup p code of SOME (arity,exp,md) => if LENGTH args = arity then SOME (args,exp,lookup p ssize) else NONE; NONE uses a trailing Loc label. -/
def find_code {α β γ δ : Type} : Option Nat → List (word_loc α) → HOL.num_map (Nat × β × γ) → HOL.num_map δ → Option (List (word_loc α) × β × Option δ)
  | some p, args, code, ssize =>
      match sptree.lookup p code with
      | some (arity, exp, _) => if args.length = arity then some (args, exp, sptree.lookup p ssize) else none
      | none => none
  | none, args, code, ssize =>
      if args = [] then none else
        match args.getLast? with
        | some (.Loc loc 0) =>
          match sptree.lookup loc code with
          | some (arity, exp, _) => if args.length = arity + 1 then some (HOL.FRONT args, exp, sptree.lookup loc ssize) else none
          | none => none
        | _ => none
def enc_stack {α : Type} : List (stack_frame α) → List (word_loc α) | [] => [] | .StackFrame _ _ l _::xs => l.map Prod.snd ++ enc_stack xs
/- HOL4:
  (dec_stack [] [] = SOME []) /\
  (dec_stack xs ((StackFrame n l0 l handler :: st)) =
     if LENGTH xs < LENGTH l then NONE else
       case dec_stack (DROP (LENGTH l) xs) st of
       | NONE => NONE
       | SOME s => SOME (StackFrame n l0
           (ZIP (MAP FST l,TAKE (LENGTH l) xs)) handler :: s)) /\
  (dec_stack _ _ = NONE) -/
def dec_stack {α : Type} : List (word_loc α) → List (stack_frame α) → Option (List (stack_frame α))
  | [], [] => some []
  | xs, .StackFrame n l0 l handler :: st =>
      if xs.length < l.length then none else
        (dec_stack (xs.drop l.length) st).map (fun s =>
          .StackFrame n l0 (l.map Prod.fst |>.zip (xs.take l.length)) handler :: s)
  | _, [] => none
/- HOL4: gc runs gc_fun on the encoded stack, memory, domain and store and decodes the returned stack. -/
def gc {α C F : Type} (s : state α C F) : Option (state α C F) :=
  match s.gc_fun (enc_stack s.stack, s.memory, s.mdomain, s.store) with
  | none => none
  | some (wl, m, st) =>
    match dec_stack wl s.stack with
    | none => none
    | some stack => some { { { s with stack := stack } with store := st } with memory := m }
/- HOL4: has_space wl s = case (wl,get_store NextFree s,get_store TriggerGC s) of (Word w,SOME (Word n),SOME (Word l)) => SOME (w2n w ≤ w2n (l-n)) | _ => NONE -/
def has_space {α β C F : Type} (wl : word_loc β) (s : state α C F) : Option Prop :=
  match wl, get_store store_name.NextFree s, get_store store_name.TriggerGC s with
  | .Word w, some (.Word n), some (.Word l) => some (HOL.w2n w ≤ HOL.w2n (l - n))
  | _, _, _ => none
/- HOL4: alloc (w:'a word) names ^s =
    case cut_envs names s.locals of
    | NONE => (SOME (Error:'a result),flush_state T s)
    | SOME envs =>
     (case gc (push_env envs (NONE:(num # wordLang$prog # num # num) option) (set_store AllocSize (Word w) s)) of
      | NONE => (SOME Error,flush_state T s)
      | SOME s =>
       (case pop_env s of
        | NONE => (SOME Error, flush_state T s)
        | SOME s =>
         (case get_store AllocSize s of
          | NONE => (SOME Error, s)
          | SOME w =>
           (case has_space w s of
            | NONE => (SOME Error, s)
            | SOME T => (NONE,s)
            | SOME F => (SOME NotEnoughSpace,flush_state T s))))) -/
def alloc {α C F : Type} (w : HOL.word α) (names : wordLang.cutsets) (s : state α C F) : Option (result α) × state α C F :=
  match cut_envs names s.locals with
  | none => (some .Error, flush_state True s)
  | some envs =>
    match gc (push_env envs none (set_store store_name.AllocSize (.Word w) s)) with
    | none => (some .Error, flush_state True s)
    | some s1 =>
        match pop_env s1 with
        | none => (some .Error, flush_state True s1)
        | some s2 =>
          match get_store store_name.AllocSize s2 with
          | some alloc_w => match has_space alloc_w s2 with
            | some h => if h then (none, s2) else (some .NotEnoughSpace, flush_state True s2)
            | none => (some .Error, s2)
          | none => (some .Error, s2)
def assign {α C F : Type} (reg : Nat) (e : wordLang.exp) (s : state α C F) := (word_exp s e).map (fun w => set_var reg w s)
def get_fp_var {α C F : Type} (v : Nat) (s : state α C F) := HOL.FLOOKUP s.fp_regs v
def set_fp_var {α C F : Type} (v : Nat) (x : word64) (s : state α C F) := { s with fp_regs := HOL.FUPDATE s.fp_regs (v,x) }
/- HOL4: inst i s executes the arithmetic, memory and floating point instruction cases. -/
def inst {α C F : Type} : asm.inst → state α C F → Option (state α C F)
  | .Skip, s => some s
  | .Const r j, s => assign r (.Const j) s
  | .Arith (.Binop bop r1 r2 ri), s => assign r1 (.Op bop [.Var r2, match ri with | .Reg r => .Var r | .Imm i => .Const i]) s
  | .Arith (.Shift sh r1 r2 ri), s => assign r1 (.Shift sh (.Var r2) (match ri with | .Reg r => .Var r | .Imm i => .Const i)) s
  | .Arith (.Div r1 r2 r3), s => match get_vars [r3,r2] s with
      | some [.Word q,.Word w] => if q = HOL.n2w 0 then none else some (set_var r1 (.Word (BitVec.sdiv w q)) s)
      | _ => none
  | .Arith (.AddCarry r1 r2 r3 r4), s => match get_vars [r2,r3,r4] s with
      | some [.Word l,.Word r,.Word c] => let rc := word_add_carry l r c; some (set_var r4 (.Word rc.2) (set_var r1 (.Word rc.1) s))
      | _ => none
  | .Arith (.AddOverflow r1 r2 r3 r4), s => match get_vars [r2,r3] s with
      | some [.Word a,.Word b] => let x := a + b; some (set_var r4 (.Word (if HOL.w2i x ≠ HOL.w2i a + HOL.w2i b then HOL.n2w 1 else HOL.n2w 0)) (set_var r1 (.Word x) s))
      | _ => none
  | .Arith (.SubOverflow r1 r2 r3 r4), s => match get_vars [r2,r3] s with
      | some [.Word a,.Word b] => let x := a - b; some (set_var r4 (.Word (if HOL.w2i x ≠ HOL.w2i a - HOL.w2i b then HOL.n2w 1 else HOL.n2w 0)) (set_var r1 (.Word x) s))
      | _ => none
  | .Arith (.LongMul r1 r2 r3 r4), s => match get_vars [r3,r4] s with
      | some [.Word a,.Word b] => let n := HOL.w2n a * HOL.w2n b; some (set_var r2 (.Word (HOL.n2w n)) (set_var r1 (.Word (HOL.n2w (n / HOL.dimword α))) s))
      | _ => none
  | .Arith (.LongDiv r1 r2 r3 r4 r5), s => match get_vars [r3,r4,r5] s with
      | some [.Word a,.Word b,.Word d] => let n := HOL.w2n a * HOL.dimword α + HOL.w2n b; let q := HOL.w2n d; if q = 0 ∨ n / q ≥ HOL.dimword α then none else some (set_var r1 (.Word (HOL.n2w (n/q))) (set_var r2 (.Word (HOL.n2w (n%q))) s))
      | _ => none
  | .Arith (.IMul rd ra rb ro), s => match get_vars [ra,rb] s with
      | some [.Word a,.Word b] => let x := a*b; some (set_var ro (.Word (if HOL.w2i x ≠ HOL.w2i a * HOL.w2i b then HOL.n2w 1 else HOL.n2w 0)) (set_var rd (.Word x) s))
      | _ => none
  | .Arith (.IDiv rq rr ra rb), s => match get_vars [ra,rb] s with
      | some [.Word a,.Word b] => let ia := HOL.w2i a; let ib := HOL.w2i b; if ib = 0 then none else let q := HOL.int_quot ia ib; let wq := HOL.i2w q; if HOL.w2i wq = q then some (set_var rq (.Word wq) (set_var rr (.Word (HOL.i2w (HOL.int_rem ia ib))) s)) else none
      | _ => none
  | .Mem .Load r (.Addr a off), s => match word_exp s (.Op .Add [.Var a,.Const off]) with | some (.Word w) => (mem_load w s).map (fun x => set_var r x s) | _ => none
  | .Mem .Load8 r (.Addr a off), s => match word_exp s (.Op .Add [.Var a,.Const off]) with | some (.Word w) => (mem_load_byte_aux s.memory s.mdomain s.be w).map (fun x => set_var r (.Word (HOL.w2w x)) s) | _ => none
  | .Mem .Load32 r (.Addr a off), s => match word_exp s (.Op .Add [.Var a,.Const off]) with | some (.Word w) => (mem_load_32 s.memory s.mdomain s.be w).map (fun x => set_var r (.Word (HOL.w2w x)) s) | _ => none
  | .Mem .Store r (.Addr a off), s => match word_exp s (.Op .Add [.Var a,.Const off]), get_var r s with | some (.Word ad), some x => mem_store ad x s | _, _ => none
  | .Mem .Store8 r (.Addr a off), s => match word_exp s (.Op .Add [.Var a,.Const off]), get_var r s with | some (.Word ad), some (.Word x) => (mem_store_byte_aux s.memory s.mdomain s.be ad (HOL.w2w x)).map (fun m => {s with memory := m}) | _, _ => none
  | .Mem .Store32 r (.Addr a off), s => match word_exp s (.Op .Add [.Var a,.Const off]), get_var r s with | some (.Word ad), some (.Word x) => (mem_store_32 s.memory s.mdomain s.be ad (HOL.w2w x)).map (fun m => {s with memory := m}) | _, _ => none
  | .FP (.FPLess r d1 d2), s =>
      match get_fp_var d1 s, get_fp_var d2 s with
      | some f1, some f2 => some (set_var r (.Word (if HOL.fp64_lessThan f1 f2 then 1 else 0)) s)
      | _, _ => none
  | .FP (.FPLessEqual r d1 d2), s =>
      match get_fp_var d1 s, get_fp_var d2 s with
      | some f1, some f2 => some (set_var r (.Word (if HOL.fp64_lessEqual f1 f2 then 1 else 0)) s)
      | _, _ => none
  | .FP (.FPEqual r d1 d2), s =>
      match get_fp_var d1 s, get_fp_var d2 s with
      | some f1, some f2 => some (set_var r (.Word (if HOL.fp64_equal f1 f2 then 1 else 0)) s)
      | _, _ => none
  | .FP (.FPMov d1 d2), s => (get_fp_var d2 s).map (fun f => set_fp_var d1 f s)
  | .FP (.FPAbs d1 d2), s => (get_fp_var d2 s).map (fun f => set_fp_var d1 (HOL.fp64_abs f) s)
  | .FP (.FPNeg d1 d2), s => (get_fp_var d2 s).map (fun f => set_fp_var d1 (HOL.fp64_negate f) s)
  | .FP (.FPSqrt d1 d2), s =>
      (get_fp_var d2 s).map (fun f => set_fp_var d1 (fpSem.fix_NaN (HOL.fp64_sqrt .roundTiesToEven f)) s)
  | .FP (.FPAdd d1 d2 d3), s =>
      match get_fp_var d2 s, get_fp_var d3 s with
      | some f1, some f2 => some (set_fp_var d1 (fpSem.fix_NaN (HOL.fp64_add .roundTiesToEven f1 f2)) s)
      | _, _ => none
  | .FP (.FPSub d1 d2 d3), s =>
      match get_fp_var d2 s, get_fp_var d3 s with
      | some f1, some f2 => some (set_fp_var d1 (fpSem.fix_NaN (HOL.fp64_sub .roundTiesToEven f1 f2)) s)
      | _, _ => none
  | .FP (.FPMul d1 d2 d3), s =>
      match get_fp_var d2 s, get_fp_var d3 s with
      | some f1, some f2 => some (set_fp_var d1 (fpSem.fix_NaN (HOL.fp64_mul .roundTiesToEven f1 f2)) s)
      | _, _ => none
  | .FP (.FPDiv d1 d2 d3), s =>
      match get_fp_var d2 s, get_fp_var d3 s with
      | some f1, some f2 => some (set_fp_var d1 (fpSem.fix_NaN (HOL.fp64_div .roundTiesToEven f1 f2)) s)
      | _, _ => none
  | .FP (.FPFma d1 d2 d3), s =>
      match get_fp_var d1 s, get_fp_var d2 s, get_fp_var d3 s with
      | some f1, some f2, some f3 => some (set_fp_var d1 (fpSem.fpfma f1 f2 f3) s)
      | _, _, _ => none
  | .FP (.FPMovToReg r1 r2 d), s =>
      (get_fp_var d s).map (fun v =>
        if HOL.dimindex α = 64 then set_var r1 (.Word (HOL.w2w v)) s
        else set_var r2 (.Word (HOL.word_extract 63 32 v))
          (set_var r1 (.Word (HOL.word_extract 31 0 v)) s))
  | .FP (.FPMovFromReg d r1 r2), s =>
      if HOL.dimindex α = 64 then
        match get_var r1 s with
        | some (.Word w1) => some (set_fp_var d (HOL.w2w w1) s)
        | _ => none
      else
        match get_var r1 s, get_var r2 s with
        | some (.Word w1), some (.Word w2) =>
            some (set_fp_var d
              (HOL.w2w (HOL.word_or
                (HOL.word_lsl (HOL.w2w w2 : HOL.word (Sum α α)) (HOL.dimindex α))
                (HOL.w2w w1 : HOL.word (Sum α α)))) s)
        | _, _ => none
  | .FP (.FPToInt d1 d2), s =>
      match get_fp_var d2 s with
      | none => none
      | some f =>
          match HOL.fp64_to_int .roundTiesToEven f with
          | none => none
          | some i =>
              let w : word32 := HOL.i2w i
              if HOL.w2i w = i then
                if HOL.dimindex α = 64 then some (set_fp_var d1 (HOL.w2w w) s)
                else (get_fp_var (d1 / 2) s).map (fun f =>
                  let (h,l) := if d1 % 2 = 1 then (63,32) else (31,0)
                  set_fp_var (d1 / 2) (HOL.bit_field_insert h l w f) s)
              else none
  | .FP (.FPFromInt d1 d2), s =>
      if HOL.dimindex α = 64 then
        (get_fp_var d2 s).map (fun f =>
          let i := HOL.w2i (HOL.word_extract 31 0 f : word32)
          set_fp_var d1 (HOL.int_to_fp64 .roundTiesToEven i) s)
      else
        (get_fp_var (d2 / 2) s).map (fun v =>
          let i := HOL.w2i (if d2 % 2 = 1 then HOL.word_extract 63 32 v else HOL.word_extract 31 0 v : HOL.word α)
          set_fp_var d1 (HOL.int_to_fp64 .roundTiesToEven i) s)
  | _, _ => none
def get_var_imm {α C F : Type} : reg_imm → state α C F → Option (word_loc α) | .Reg n,s => get_var n s | .Imm w,_ => some (.Word (HOL.i2w w))
/- HOL4:
  (add_ret_loc NONE args = args) /\
  (add_ret_loc (SOME (n,names,ret_handler,l1,l2)) args = Loc l1 l2::args) -/
def add_ret_loc {α β γ δ : Type} : Option (β × γ × δ × Nat × Nat) → List (word_loc α) → List (word_loc α)
  | none, xs => xs
  | some (_,_,_,l1,l2), xs => .Loc l1 l2 :: xs
def bad_dest_args {α β : Type} (dest : Option α) (args : List β) : Prop := dest = none ∧ args = []
def MustTerminate_limit (α : Type) := 2 * HOL.dimword α + HOL.dimword α * HOL.dimword α + HOL.dimword α ^ HOL.dimword α + HOL.dimword α ^ HOL.dimword α ^ HOL.dimword α
def const_addresses {α β : Type} : HOL.word α → List β → HOL.set (HOL.word α) → Prop | _,[],_ => True | a,_::xs,d => d a ∧ const_addresses (a+HOL.bytes_in_word) xs d
def const_writes {α : Type} (a off : HOL.word α) : List (Prop × HOL.word α) → (HOL.word α → word_loc α) → (HOL.word α → word_loc α) | [],m => m | (b,x)::xs,m => const_writes (a+HOL.bytes_in_word) off xs (HOL.UPDATE a (.Word (if b then x+off else x)) m)
def STOP {α : Type} (x : α) := x
def bad_fun_return {α : Type} : Option (result α) → Prop | none | some (.Break _) | some (.Continue _) => True | _ => False
def cont_loop {α : Type} : Option (result α) → Prop | none => True | some (.Continue n) => n = 0 | _ => False
def exit_loop {α : Type} : Option (result α) → Option (result α) | some (.Break n) => some (.Break (n-1)) | some (.Continue n) => some (.Continue (n-1)) | r => r
/- HOL4: code_buffer_install ptr len cptr mem_read cb reads len bytes and updates the code buffer when it is empty and has space. -/
def code_buffer_install {α β γ δ ε : Type} (ptr : Option (word_loc α)) (len cptr : Option (word_loc β)) (mem_read : HOL.word α → Option γ) (cb : buffer β δ) : Option (List γ × buffer β ε) :=
  match ptr, len, cptr with
  | some (.Word ptrw), some (.Word lenw), some (.Word cptrw) =>
    match misc.read_bytearray ptrw (HOL.w2n lenw) mem_read with
    | some bytes => if cb.buffer = [] ∧ cb.position = cptrw ∧ bytes.length ≤ cb.space_left then some (bytes, {position := cptrw + lenw, buffer := [], space_left := cb.space_left - HOL.w2n lenw}) else none
    | none => none
  | _, _, _ => none

namespace Aux

private theorem fix_clock_bounds {α C F : Type} (s : state α C F)
    (r : Option (result α) × state α C F) (res : Option (result α)) (t : state α C F)
    (h : fix_clock s r = (res,t)) : t.clock ≤ s.clock ∧ t.termdep = s.termdep := by
  obtain ⟨r,u⟩ := r
  cases h
  exact ⟨Nat.min_le_left _ _, rfl⟩

private theorem pop_env_clocks {α C F : Type} (s t : state α C F)
    (h : pop_env s = some t) : t.clock = s.clock ∧ t.termdep = s.termdep := by
  unfold pop_env at h
  split at h
  all_goals try { cases h; exact ⟨rfl,rfl⟩ }
  cases h

end Aux

/- HOL4: evaluate (Skip:wordLang$prog,^s) = (NONE,s) -/
def evaluate {α C F : Type} (x : wordLang.prog × state α C F) : Option (result α) × state α C F :=
  match x with
  | (.Skip, s) => (none, s)
  | (.Alloc n names, s) =>
      match get_var n s with
      | some (.Word w) => alloc w names s
      | _ => (some .Error, s)
  | (.StoreConsts t1 t2 addr offset words, s) =>
      match get_var addr s, get_var offset s with
      | some (.Word a), some (.Word off) =>
          if ¬ const_addresses a words s.mdomain then (some .Error,s) else
          let s := {s with memory := const_writes a off (words.map (fun (b,i) => (b,HOL.i2w i))) s.memory}
          let s := set_var offset (.Word off) (unset_var t1 (unset_var t2 s))
          (none, set_var addr (.Word (a + HOL.bytes_in_word * HOL.n2w words.length)) s)
      | _, _ => (some .Error,s)
  | (.Move _ moves, s) =>
      if HOL.ALL_DISTINCT (moves.map Prod.fst) then
        match get_vars (moves.map Prod.snd) s with
        | some xs => (none,set_vars (moves.map Prod.fst) xs s)
        | none => (some .Error,s)
      else (some .Error,s)
  | (.Inst i, s) => match inst i s with | some s1 => (none,s1) | none => (some .Error,s)
  | (.Assign v e, s) => match word_exp s e with | some w => (none,set_var v w s) | none => (some .Error,s)
  | (.Get v name, s) => match get_store name s with | some w => (none,set_var v w s) | none => (some .Error,s)
  | (.Set name e, s) =>
      if name = store_name.Handler ∨ name = store_name.BitmapBase then (some .Error,s) else
      match word_exp s e with | some w => (none,set_store name w s) | none => (some .Error,s)
  | (.OpCurrHeap b dst src, s) =>
      match word_exp s (.Op b [.Var src,.Lookup .CurrHeap]) with
      | some w => (none,set_var dst w s)
      | none => (some .Error,s)
  | (.Store e v, s) =>
      match word_exp s e, get_var v s with
      | some (.Word a), some w =>
          match mem_store a w s with | some s1 => (none,s1) | none => (some .Error,s)
      | _, _ => (some .Error,s)
  | (.Tick, s) => if s.clock = 0 then (some .TimeOut,flush_state True s) else (none,dec_clock s)
  | (.MustTerminate p, s) =>
      if s.termdep = 0 then (some .Error,s) else
      let (res,s1) := evaluate (p,{s with clock := MustTerminate_limit α, termdep := s.termdep - 1})
      if res = some .TimeOut then (some .Error,s)
      else (res,{s1 with clock := s.clock, termdep := s.termdep})
  | (.Seq p q, s) =>
      let r := fix_clock s (evaluate (p,s))
      if r.1 = none then evaluate (q,r.2) else r
  | (.Return n ms, s) =>
      match get_var n s, get_vars ms s with
      | some (.Loc l1 l2), some ys => (some (.Result (.Loc l1 l2) ys),flush_state False s)
      | _, _ => (some .Error,s)
  | (.Raise n, s) =>
      match get_var n s with
      | none => (some .Error,s)
      | some w =>
          match jump_exc s with
          | some (s1,l1,l2) => (some (.Exception (.Loc l1 l2) w),s1)
          | none => (some .Error,s)
  | (.Break k, s) => (some (.Break k),s)
  | (.Continue k, s) => (some (.Continue k),s)
  | (.If c r ri p q, s) =>
      match get_var r s, get_var_imm ri s with
      | some a, some b =>
          match word_cmp c a b with
          | some h => if h then evaluate (p,s) else evaluate (q,s)
          | none => (some .Error,s)
      | _, _ => (some .Error,s)
  | (.Loop names body exits, s) =>
      match cut_env (names,HOL.LN) s.locals with
      | none => (some .Error,s)
      | some env =>
          let s := {s with locals := env}
          let r := fix_clock s (evaluate (body,s))
          if cont_loop r.1 then
            if r.2.clock = 0 then (some .TimeOut,flush_state True r.2)
            else evaluate (.Loop names body exits,dec_clock r.2)
          else if r.1 = some (.Break 0) then
            match cut_state (exits,HOL.LN) r.2 with
            | none => (some .Error,r.2)
            | some s2 => (none,s2)
          else (exit_loop r.1,r.2)
  | (.LocValue r l, s) =>
      if sptree.domain s.code l then (none,set_var r (.Loc l 0) s) else (some .Error,s)
  | (.Install ptr len cptr dptr dptr_end names, s) =>
      match cut_env names s.locals with
      | none => (some .Error,s)
      | some env =>
          match code_buffer_install (get_var ptr s) (get_var len s) (get_var cptr s)
              (mem_load_byte_aux s.memory s.mdomain s.be) s.code_buffer with
          | none => (some .Error,s)
          | some (bytes,cb) =>
              match get_var dptr s, get_var dptr_end s with
              | some (.Word dptrw), some (.Word dptr_endw) =>
                  let (cfg,progs) := s.compile_oracle 0
                  match buffer_flush s.data_buffer dptrw dptr_endw with
                  | none => (some .Error,s)
                  | some (data,db) =>
                      let new_oracle := misc.shift_seq 1 s.compile_oracle
                      match s.compile cfg progs, progs with
                      | some (bytes',data',cfg'), (k,_) :: _ =>
                          if bytes = bytes' ∧ data = data' ∧ (new_oracle 0).1 = cfg' then
                            (none,{s with code_buffer := cb, data_buffer := db
                                          code := sptree.union s.code (sptree.fromAList progs)
                                          locals := sptree.insert ptr (.Loc k 0) env
                                          fp_regs := HOL.FEMPTY
                                          compile_oracle := new_oracle
                                          ptr_eq_oracle := s.ptr_eq_oracle.map (misc.shift_seq 1)
                                          stack_max := none, stack_size := HOL.LN})
                          else (some .Error,s)
                      | _, _ => (some .Error,s)
              | _, _ => (some .Error,s)
  | (.DataBufferWrite r1 r2, s) =>
      match get_var r1 s, get_var r2 s with
      | some (.Word w1), some (.Word w2) =>
          match buffer_write s.data_buffer w1 w2 with
          | some db => (none,{s with data_buffer := db})
          | none => (some .Error,s)
      | _, _ => (some .Error,s)
  | (.FFI index ptr1 len1 ptr2 len2 names, s) =>
      match get_var len1 s, get_var ptr1 s, get_var len2 s, get_var ptr2 s with
      | some (.Word w), some (.Word w2), some (.Word w3), some (.Word w4) =>
          match cut_env names s.locals with
          | none => (some .Error,s)
          | some env =>
              match misc.read_bytearray w2 (HOL.w2n w) (mem_load_byte_aux s.memory s.mdomain s.be),
                  misc.read_bytearray w4 (HOL.w2n w3) (mem_load_byte_aux s.memory s.mdomain s.be) with
              | some bytes, some bytes2 =>
                  match ffi.call_FFI s.ffi (.ExtCall index) bytes bytes2 with
                  | .FFI_final outcome => (some (.FinalFFI outcome),flush_state True s)
                  | .FFI_return new_ffi new_bytes =>
                      (none,{s with memory := write_bytearray w4 new_bytes s.memory s.mdomain s.be
                                    locals := env, fp_regs := HOL.FEMPTY, ffi := new_ffi})
              | _, _ => (some .Error,s)
      | _, _, _, _ => (some .Error,s)
  | (.ShareInst op v e, s) =>
      match word_exp s e with | some (.Word a) => share_inst op v a s | _ => (some .Error,s)
  | (.Call ret dest args handler, s) =>
      match get_vars args s with
      | none => (some .Error,s)
      | some xs =>
          if bad_dest_args dest args then (some .Error,s) else
          match find_code dest (add_ret_loc ret xs) s.code s.stack_size with
          | none => (some .Error,s)
          | some (args1,callee,ss) =>
              match ret with
              | none =>
                  if handler = none then
                    if s.clock = 0 then (some .TimeOut,flush_state True s) else
                    let (res,s1) := evaluate (callee,call_env args1 ss (dec_clock s))
                    if bad_fun_return res then (some .Error,s1) else (res,s1)
                  else (some .Error,s)
              | some (ns,names,ret_handler,l1,l2) =>
                  if sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT ns then (some .Error,s) else
                  match cut_envs names s.locals with
                  | none => (some .Error,s)
                  | some envs =>
                      if s.clock = 0 then
                        (some .TimeOut,flush_state True {s with stack := [], stack_max := (call_env args1 ss (push_env envs handler s)).stack_max})
                      else
                        let cs := call_env args1 ss (push_env envs handler (dec_clock s))
                        match hb : fix_clock cs (evaluate (callee,cs)) with
                        | (some (.Result v ys),s2) =>
                            if v ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length then (some .Error,s2) else
                            match hp : pop_env s2 with
                            | none => (some .Error,s2)
                            | some s1 =>
                                if sptree.domain s1.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then
                                  evaluate (ret_handler,set_vars ns ys s1)
                                else (some .Error,s1)
                        | (some (.Exception v w),s2) =>
                            match handler with
                            | none => (some (.Exception v w),s2)
                            | some (n,h,l1,l2) =>
                                if v ≠ .Loc l1 l2 then (some .Error,s2) else
                                if sptree.domain s2.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then
                                  evaluate (h,set_var n w s2)
                                else (some .Error,s2)
                        | (none,s1) | (some (.Break _),s1) | (some (.Continue _),s1) => (some .Error,s1)
                        | r => r
  | (.PtrEq dst v1 v2 t f, s) =>
      match get_var v1 s, get_var v2 s with
      | some (.Word w1), some (.Word w2) =>
          match s.ptr_eq_oracle with
          | none => (none,set_var dst (.Word (HOL.i2w (if w1 = w2 then t else f))) s)
          | some po =>
              let r := s.ptr_eq_rel s.memory s.mdomain s.store w1 w2 ∧ po 0 0
              let s1 := {s with ptr_eq_oracle := some (HOL.UPDATE 0 (misc.shift_seq 1 (po 0)) po)}
              (none,set_var dst (.Word (HOL.i2w (if r then t else f))) s1)
      | _, _ => (some .Error,s)
termination_by (x.2.termdep,x.2.clock,sizeOf x.1)
decreasing_by
  all_goals simp_wf
  all_goals try { simp_all +zetaDelta [Prod.lex_def, fix_clock, dec_clock, call_env, push_env, set_vars, set_var, sizeOf] <;> omega }
  all_goals
    have hb' := Aux.fix_clock_bounds _ _ _ _ hb
    try have hp' := Aux.pop_env_clocks _ _ hp
    simp_all +zetaDelta [Prod.lex_def, dec_clock, call_env, push_env, set_vars, set_var]
    omega
/- HOL4: semantics ^s start =
  let prog = Call NONE (SOME start) [0] NONE in
  if ∃k. case FST(evaluate (prog,s with clock := k)) of
         | SOME (Exception _ _) => T
         | SOME (Result ret _) => ret <> Loc 1 0
         | SOME Error => T
         | NONE => T
         | _ => F
  then Fail
  else
    case some res.
      ∃k t r outcome.
        evaluate (prog, s with clock := k) = (r,t) ∧
        (case r of
         | (SOME (FinalFFI e)) => outcome = FFI_outcome e
         | (SOME (Result _ _)) => outcome = Success
         | (SOME NotEnoughSpace) => outcome = Resource_limit_hit
         | _ => F) ∧
        res = Terminate outcome t.ffi.io_events
      of
    | SOME res => res
    | NONE =>
      Diverge
         (build_lprefix_lub
           (IMAGE (λk. fromList
              (SND (evaluate (prog,s with clock := k))).ffi.io_events) UNIV)) -/
def semantics {α C F : Type} (s : state α C F) (start : Nat) : ffi.behaviour :=
  let prog := wordLang.prog.Call none (some start) [0] none
  if ∃ k, match (evaluate (prog, { s with clock := k })).1 with
      | some (.Exception _ _) => True
      | some (.Result ret _) => ret ≠ .Loc 1 0
      | some .Error | none => True
      | _ => False then ffi.Fail
  else
    match HOL.option_some (fun res => ∃ (k : Nat) (t : state α C F) (r : Option (result α)) (oc : ffi.outcome),
      evaluate (prog, { s with clock := k }) = (r,t) ∧
      (match r with
       | some (.FinalFFI e) => oc = ffi.FFI_outcome e
       | some (.Result _ _) => oc = ffi.Success
       | some .NotEnoughSpace => oc = ffi.Resource_limit_hit
       | _ => False) ∧ res = ffi.Terminate oc t.ffi.io_events) with
    | some res => res
    | none => ffi.Diverge (HOL.build_lprefix_lub
        (HOL.IMAGE (fun k => HOL.llist.fromList (evaluate (prog, { s with clock := k })).2.ffi.io_events) HOL.UNIV))

/- HOL4: word_lang_safe_for_space (s:('a,'c,'ffi) wordSem$state) start =
    let prog = Call NONE (SOME start) [0] NONE in
      (∀k res t. wordSem$evaluate (prog, s with clock := k) = (res,t) ==>
        ∃max. t.stack_max = SOME max /\ max <= t.stack_limit) -/
def word_lang_safe_for_space {α C F : Type} (s : state α C F) (start : Nat) : Prop :=
  let prog := wordLang.prog.Call none (some start) [0] none
  ∀ k res t, evaluate (prog, { s with clock := k }) = (res,t) →
    ∃ m, t.stack_max = some m ∧ m ≤ t.stack_limit
def word_loc_CASE {α R : Type} (x : word_loc α) (f : HOL.word α → R) (g : Nat → Nat → R) := match x with | .Word w => f w | .Loc a b => g a b
def stack_frame_CASE {α R : Type} (x : stack_frame α) (f : Option Nat → List (Nat × word_loc α) → List (Nat × word_loc α) → Option (Nat × Nat × Nat) → R) := match x with | .StackFrame a b c d => f a b c d
def result_CASE {α R : Type} (x : result α) (r : word_loc α → List (word_loc α) → R) (e : word_loc α → word_loc α → R) (b c : Nat → R) (to ne : R) (ff : final_event → R) (er : R) := match x with | .Result a b => r a b | .Exception a b => e a b | .Break n => b n | .Continue n => c n | .TimeOut => to | .NotEnoughSpace => ne | .FinalFFI x => ff x | .Error => er

/- HOL4: word_loc_size f0 (Word a0) = 1 + w2n a0 ∧
  word_loc_size f0 (Loc a0 a1) = 1 + (a0 + a1) -/
def word_loc_size {α : Type} (_ : α → Nat) : word_loc α → Nat
  | .Word w => 1 + HOL.w2n w
  | .Loc a b => 1 + (a + b)

/- HOL4: buffer_size f0 f1 (buffer a0 a1 a2) =
  1 + (w2n a0 + (list_size w2n a1 + a2)) -/
def buffer_size {α β : Type} (_ : α → Nat) (_ : β → Nat) (b : buffer α β) : Nat :=
  1 + (HOL.w2n b.position + (HOL.list_size HOL.w2n b.buffer + b.space_left))

/- HOL4: stack_frame_size f0 (StackFrame a0 a1 a2 a3) =
  1 + (option_size (λx. x) a0 +
    (list_size (pair_size (λx. x) (word_loc_size f0)) a1 +
     (list_size (pair_size (λx. x) (word_loc_size f0)) a2 +
      option_size (pair_size (λx. x) (pair_size (λx. x) (λx. x))) a3))) -/
def stack_frame_size {α : Type} (f : α → Nat) : stack_frame α → Nat
  | .StackFrame a b c d => 1 + (HOL.option_size id a +
      (HOL.list_size (HOL.pair_size id (word_loc_size f)) b +
       (HOL.list_size (HOL.pair_size id (word_loc_size f)) c +
        HOL.option_size (HOL.pair_size id (HOL.pair_size id id)) d)))

/- HOL4: result_size f0 (Result a0 a1) =
  1 + (word_loc_size f0 a0 + list_size (word_loc_size f0) a1) ∧
  result_size f0 (Exception a0 a1) = 1 + (word_loc_size f0 a0 + word_loc_size f0 a1) ∧
  result_size f0 (Break a0) = 1 + a0 ∧ result_size f0 (Continue a0) = 1 + a0 ∧
  result_size f0 TimeOut = 0 ∧ result_size f0 NotEnoughSpace = 0 ∧
  result_size f0 (FinalFFI a0) = 1 + final_event_size a0 ∧ result_size f0 Error = 0 -/
def result_size {α : Type} (f : α → Nat) : result α → Nat
  | .Result a b => 1 + (word_loc_size f a + HOL.list_size (word_loc_size f) b)
  | .Exception a b => 1 + (word_loc_size f a + word_loc_size f b)
  | .Break n | .Continue n => 1 + n
  | .FinalFFI e => 1 + ffi.final_event_size e
  | .TimeOut | .NotEnoughSpace | .Error => 0

/- HOL4: state_size f0 f1 f2
  (state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24) =
  1 + (spt_size (word_loc_size f0) a0 + (option_size (λx. x) a1 +
  (fmap_size (λk. 0) (λv. 1 + w2n v) a2 +
  (fmap_size (λk. 0) (λv. 1 + word_loc_size f0 v) a3 +
  (list_size (stack_frame_size f0) a4 + (a5 + (option_size (λx. x) a6 +
  (spt_size (λx. x) a7 +
  (buffer_size f0 (bit0_size (bit0_size (bit0_size one_size))) a14 +
  (buffer_size f0 f0 a15 + (a17 + (a18 + (a19 +
  (spt_size (pair_size (λx. x) (pair_size prog_size metadata_size)) a20 +
  (bool_size a21 + (option_size (λv. 0) a22 + ffi_state_size f2 a24)))))))))))))))) -/
def state_size {α C F : Type} (f : α → Nat) (_ : C → Nat) (g : F → Nat)
    (s : state α C F) : Nat :=
  1 + (sptree.spt_size (word_loc_size f) s.locals +
    (HOL.option_size id s.locals_size +
    (HOL.fmap_size (fun _ => 0) (fun v => 1 + HOL.w2n v) s.fp_regs +
    (HOL.fmap_size (fun _ => 0) (fun v => 1 + word_loc_size f v) s.store +
    (HOL.list_size (stack_frame_size f) s.stack + (s.stack_limit +
    (HOL.option_size id s.stack_max + (sptree.spt_size id s.stack_size +
    (buffer_size f (fun _ => 0) s.code_buffer + (buffer_size f f s.data_buffer +
    (s.handler + (s.clock + (s.termdep +
    (sptree.spt_size (HOL.pair_size id (HOL.pair_size wordLang.prog_size backend_common.metadata_size)) s.code +
    (HOL.bool_size s.be + (HOL.option_size (fun _ => 0) s.ptr_eq_oracle + ffi.ffi_state_size g s.ffi))))))))))))))))

/- HOL4: buffer_CASE (buffer a0 a1 a2) f = f a0 a1 a2 -/
def buffer_CASE {α β R : Type} (b : buffer α β)
    (f : HOL.word α → List (HOL.word β) → Nat → R) : R :=
  f b.position b.buffer b.space_left

/- HOL4: state_CASE
  (state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24) f =
  f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 -/
def state_CASE {α C F R : Type} (s : state α C F)
    (f : HOL.num_map (word_loc α) → Option Nat → HOL.fmap Nat word64 →
      HOL.fmap store_name (word_loc α) → List (stack_frame α) → Nat → Option Nat →
      HOL.num_map Nat → (HOL.word α → word_loc α) → HOL.set (HOL.word α) →
      HOL.set (HOL.word α) → (Nat → Nat → Nat) →
      (C → List (Nat × Nat × wordLang.prog × metadata) → Option (List word8 × List (HOL.word α) × C)) →
      (Nat → C × List (Nat × Nat × wordLang.prog × metadata)) → buffer α (Fin 8) →
      buffer α α → gc_fun_type α store_name → Nat → Nat → Nat →
      HOL.num_map (Nat × wordLang.prog × metadata) → Prop → Option (Nat → Nat → Prop) →
      ((HOL.word α → word_loc α) → HOL.set (HOL.word α) →
        HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) → ffi_state F → R) : R :=
  f s.locals s.locals_size s.fp_regs s.store s.stack s.stack_limit s.stack_max
    s.stack_size s.memory s.mdomain s.sh_mdomain s.permute s.compile s.compile_oracle
    s.code_buffer s.data_buffer s.gc_fun s.handler s.clock s.termdep s.code s.be
    s.ptr_eq_oracle s.ptr_eq_rel s.ffi

namespace state
/- HOL4: state with locals updated_by f -/
def locals_fupd {α C F : Type} (f : HOL.num_map (word_loc α) → HOL.num_map (word_loc α)) (s : state α C F) := {s with locals := f s.locals}
/- HOL4: state with locals_size updated_by f -/
def locals_size_fupd {α C F : Type} (f : Option Nat → Option Nat) (s : state α C F) := {s with locals_size := f s.locals_size}
/- HOL4: state with fp_regs updated_by f -/
def fp_regs_fupd {α C F : Type} (f : HOL.fmap Nat word64 → HOL.fmap Nat word64) (s : state α C F) := {s with fp_regs := f s.fp_regs}
/- HOL4: state with store updated_by f -/
def store_fupd {α C F : Type} (f : HOL.fmap store_name (word_loc α) → HOL.fmap store_name (word_loc α)) (s : state α C F) := {s with store := f s.store}
/- HOL4: state with stack updated_by f -/
def stack_fupd {α C F : Type} (f : List (stack_frame α) → List (stack_frame α)) (s : state α C F) := {s with stack := f s.stack}
/- HOL4: state with stack_limit updated_by f -/
def stack_limit_fupd {α C F : Type} (f : Nat → Nat) (s : state α C F) := {s with stack_limit := f s.stack_limit}
/- HOL4: state with stack_max updated_by f -/
def stack_max_fupd {α C F : Type} (f : Option Nat → Option Nat) (s : state α C F) := {s with stack_max := f s.stack_max}
/- HOL4: state with stack_size updated_by f -/
def stack_size_fupd {α C F : Type} (f : HOL.num_map Nat → HOL.num_map Nat) (s : state α C F) := {s with stack_size := f s.stack_size}
/- HOL4: state with memory updated_by f -/
def memory_fupd {α C F : Type} (f : (HOL.word α → word_loc α) → (HOL.word α → word_loc α)) (s : state α C F) := {s with memory := f s.memory}
/- HOL4: state with mdomain updated_by f -/
def mdomain_fupd {α C F : Type} (f : HOL.set (HOL.word α) → HOL.set (HOL.word α)) (s : state α C F) := {s with mdomain := f s.mdomain}
/- HOL4: state with sh_mdomain updated_by f -/
def sh_mdomain_fupd {α C F : Type} (f : HOL.set (HOL.word α) → HOL.set (HOL.word α)) (s : state α C F) := {s with sh_mdomain := f s.sh_mdomain}
/- HOL4: state with permute updated_by f -/
def permute_fupd {α C F : Type} (f : (Nat → Nat → Nat) → (Nat → Nat → Nat)) (s : state α C F) := {s with permute := f s.permute}
/- HOL4: state with compile updated_by f -/
def compile_fupd {α C F : Type}
    (f : (C → List (Nat × Nat × wordLang.prog × metadata) → Option (List word8 × List (HOL.word α) × C)) →
      (C → List (Nat × Nat × wordLang.prog × metadata) → Option (List word8 × List (HOL.word α) × C)))
    (s : state α C F) := {s with compile := f s.compile}
/- HOL4: state with compile_oracle updated_by f -/
def compile_oracle_fupd {α C F : Type}
    (f : (Nat → C × List (Nat × Nat × wordLang.prog × metadata)) →
      (Nat → C × List (Nat × Nat × wordLang.prog × metadata)))
    (s : state α C F) := {s with compile_oracle := f s.compile_oracle}
/- HOL4: state with code_buffer updated_by f -/
def code_buffer_fupd {α C F : Type} (f : buffer α (Fin 8) → buffer α (Fin 8)) (s : state α C F) := {s with code_buffer := f s.code_buffer}
/- HOL4: state with data_buffer updated_by f -/
def data_buffer_fupd {α C F : Type} (f : buffer α α → buffer α α) (s : state α C F) := {s with data_buffer := f s.data_buffer}
/- HOL4: state with gc_fun updated_by f -/
def gc_fun_fupd {α C F : Type} (f : gc_fun_type α store_name → gc_fun_type α store_name) (s : state α C F) := {s with gc_fun := f s.gc_fun}
/- HOL4: state with handler updated_by f -/
def handler_fupd {α C F : Type} (f : Nat → Nat) (s : state α C F) := {s with handler := f s.handler}
/- HOL4: state with clock updated_by f -/
def clock_fupd {α C F : Type} (f : Nat → Nat) (s : state α C F) := {s with clock := f s.clock}
/- HOL4: state with termdep updated_by f -/
def termdep_fupd {α C F : Type} (f : Nat → Nat) (s : state α C F) := {s with termdep := f s.termdep}
/- HOL4: state with code updated_by f -/
def code_fupd {α C F : Type} (f : HOL.num_map (Nat × wordLang.prog × metadata) → HOL.num_map (Nat × wordLang.prog × metadata)) (s : state α C F) := {s with code := f s.code}
/- HOL4: state with be updated_by f -/
def be_fupd {α C F : Type} (f : Prop → Prop) (s : state α C F) := {s with be := f s.be}
/- HOL4: state with ptr_eq_oracle updated_by f -/
def ptr_eq_oracle_fupd {α C F : Type} (f : Option (Nat → Nat → Prop) → Option (Nat → Nat → Prop)) (s : state α C F) := {s with ptr_eq_oracle := f s.ptr_eq_oracle}
/- HOL4: state with ptr_eq_rel updated_by f -/
def ptr_eq_rel_fupd {α C F : Type}
    (f : ((HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) →
      ((HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop))
    (s : state α C F) := {s with ptr_eq_rel := f s.ptr_eq_rel}
/- HOL4: state with ffi updated_by f -/
def ffi_fupd {α C F G : Type} (f : ffi_state F → ffi_state G) (s : state α C F) : state α C G :=
  { locals := s.locals, locals_size := s.locals_size, fp_regs := s.fp_regs,
    store := s.store, stack := s.stack, stack_limit := s.stack_limit,
    stack_max := s.stack_max, stack_size := s.stack_size, memory := s.memory,
    mdomain := s.mdomain, sh_mdomain := s.sh_mdomain, permute := s.permute,
    compile := s.compile, compile_oracle := s.compile_oracle, code_buffer := s.code_buffer,
    data_buffer := s.data_buffer, gc_fun := s.gc_fun, handler := s.handler,
    clock := s.clock, termdep := s.termdep, code := s.code, be := s.be,
    ptr_eq_oracle := s.ptr_eq_oracle, ptr_eq_rel := s.ptr_eq_rel, ffi := f s.ffi }
end state

namespace buffer
/- HOL4: buffer with position updated_by f -/
def position_fupd {α β γ : Type} (f : HOL.word α → HOL.word γ) (b : wordSem.buffer α β) : wordSem.buffer γ β :=
  ⟨f b.position, b.buffer, b.space_left⟩
/- HOL4: buffer with buffer updated_by f -/
def buffer_fupd {α β γ : Type} (f : List (HOL.word β) → List (HOL.word γ)) (b : wordSem.buffer α β) : wordSem.buffer α γ :=
  ⟨b.position, f b.buffer, b.space_left⟩
/- HOL4: buffer with space_left updated_by f -/
def space_left_fupd {α β : Type} (f : Nat → Nat) (b : wordSem.buffer α β) := {b with space_left := f b.space_left}
end buffer

private abbrev word_loc_repr (α : Type) := Sum (HOL.word α) (Nat × Nat)
/- HOL4: (∀a. word_loc_ABS (word_loc_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ word_loc_REP (word_loc_ABS r) = r -/
opaque word_loc_bij {α : Type} : HOL.Aux.DatatypeBijection (word_loc_repr α) (word_loc α) := {
  abs := fun r => match r with | .inl w => .Word w | .inr (a,b) => .Loc a b
  rep := fun r => match r with | .Word w => .inl w | .Loc a b => .inr (a,b)
  abs_rep := by intro r; cases r <;> rfl
  rep_abs := by intro r; rcases r with w | ⟨a,b⟩ <;> rfl
}
/- HOL4: wordSem$word_loc_ABS -/
def word_loc_ABS {α : Type} := (word_loc_bij (α := α)).abs
/- HOL4: wordSem$word_loc_REP -/
def word_loc_REP {α : Type} := (word_loc_bij (α := α)).rep
/- HOL4: word_loc_CONS = word_loc_ABS -/
abbrev word_loc_CONS {α : Type} := word_loc_ABS (α := α)

private abbrev buffer_repr (α β : Type) := HOL.word α × List (HOL.word β) × Nat
/- HOL4: (∀a. buffer_ABS (buffer_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ buffer_REP (buffer_ABS r) = r -/
opaque buffer_bij {α β : Type} : HOL.Aux.DatatypeBijection (buffer_repr α β) (buffer α β) := {
  abs := fun (a,b,c) => ⟨a,b,c⟩
  rep := fun b => (b.position,b.buffer,b.space_left)
  abs_rep := by intro b; cases b; rfl
  rep_abs := by intro r; rcases r with ⟨a,b,c⟩; rfl
}
/- HOL4: wordSem$buffer_ABS -/
def buffer_ABS {α β : Type} := (buffer_bij (α := α) (β := β)).abs
/- HOL4: wordSem$buffer_REP -/
def buffer_REP {α β : Type} := (buffer_bij (α := α) (β := β)).rep
/- HOL4: buffer_CONS = buffer_ABS -/
abbrev buffer_CONS {α β : Type} := buffer_ABS (α := α) (β := β)

private abbrev stack_frame_repr (α : Type) := Option Nat ×
  List (Nat × word_loc α) × List (Nat × word_loc α) × Option (Nat × Nat × Nat)
/- HOL4: (∀a. stack_frame_ABS (stack_frame_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ stack_frame_REP (stack_frame_ABS r) = r -/
opaque stack_frame_bij {α : Type} : HOL.Aux.DatatypeBijection (stack_frame_repr α) (stack_frame α) := {
  abs := fun (a,b,c,d) => .StackFrame a b c d
  rep := fun r => match r with | .StackFrame a b c d => (a,b,c,d)
  abs_rep := by intro r; cases r; rfl
  rep_abs := by intro r; rcases r with ⟨a,b,c,d⟩; rfl
}
/- HOL4: wordSem$stack_frame_ABS -/
def stack_frame_ABS {α : Type} := (stack_frame_bij (α := α)).abs
/- HOL4: wordSem$stack_frame_REP -/
def stack_frame_REP {α : Type} := (stack_frame_bij (α := α)).rep
/- HOL4: stack_frame_CONS = stack_frame_ABS -/
abbrev stack_frame_CONS {α : Type} := stack_frame_ABS (α := α)

private abbrev state_repr (α C F : Type) :=
  HOL.num_map (word_loc α) × Option Nat × HOL.fmap Nat word64 ×
  HOL.fmap store_name (word_loc α) × List (stack_frame α) × Nat × Option Nat ×
  HOL.num_map Nat × (HOL.word α → word_loc α) × HOL.set (HOL.word α) ×
  HOL.set (HOL.word α) × (Nat → Nat → Nat) ×
  (C → List (Nat × Nat × wordLang.prog × metadata) → Option (List word8 × List (HOL.word α) × C)) ×
  (Nat → C × List (Nat × Nat × wordLang.prog × metadata)) × buffer α (Fin 8) ×
  buffer α α × gc_fun_type α store_name × Nat × Nat × Nat ×
  HOL.num_map (Nat × wordLang.prog × metadata) × Prop × Option (Nat → Nat → Prop) ×
  ((HOL.word α → word_loc α) → HOL.set (HOL.word α) →
    HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) × ffi_state F
/- HOL4: (∀a. state_ABS (state_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ state_REP (state_ABS r) = r -/
opaque state_bij {α C F : Type} : HOL.Aux.DatatypeBijection (state_repr α C F) (state α C F) := {
  abs := fun (a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24) =>
    ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24⟩
  rep := fun s =>
    (s.locals,s.locals_size,s.fp_regs,s.store,s.stack,s.stack_limit,s.stack_max,
     s.stack_size,s.memory,s.mdomain,s.sh_mdomain,s.permute,s.compile,s.compile_oracle,
     s.code_buffer,s.data_buffer,s.gc_fun,s.handler,s.clock,s.termdep,s.code,s.be,
     s.ptr_eq_oracle,s.ptr_eq_rel,s.ffi)
  abs_rep := by intro s; cases s; rfl
  rep_abs := by
    intro r
    rcases r with ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24⟩
    rfl
}
/- HOL4: wordSem$state_ABS -/
def state_ABS {α C F : Type} := (state_bij (α := α) (C := C) (F := F)).abs
/- HOL4: wordSem$state_REP -/
def state_REP {α C F : Type} := (state_bij (α := α) (C := C) (F := F)).rep
/- HOL4: state_CONS = state_ABS -/
abbrev state_CONS {α C F : Type} := state_ABS (α := α) (C := C) (F := F)

private abbrev result_repr (α : Type) :=
  Sum (word_loc α × List (word_loc α))
    (Sum (word_loc α × word_loc α) (Sum Nat (Sum Nat (Sum Unit (Sum Unit (Sum final_event Unit))))))
/- HOL4: (∀a. result_ABS (result_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ result_REP (result_ABS r) = r -/
opaque result_bij {α : Type} : HOL.Aux.DatatypeBijection (result_repr α) (result α) := {
  abs := fun r => match r with
    | .inl (a,b) => .Result a b
    | .inr (.inl (a,b)) => .Exception a b
    | .inr (.inr (.inl n)) => .Break n
    | .inr (.inr (.inr (.inl n))) => .Continue n
    | .inr (.inr (.inr (.inr (.inl _)))) => .TimeOut
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => .NotEnoughSpace
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl e)))))) => .FinalFFI e
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => .Error
  rep := fun r => match r with
    | .Result a b => .inl (a,b)
    | .Exception a b => .inr (.inl (a,b))
    | .Break n => .inr (.inr (.inl n))
    | .Continue n => .inr (.inr (.inr (.inl n)))
    | .TimeOut => .inr (.inr (.inr (.inr (.inl ()))))
    | .NotEnoughSpace => .inr (.inr (.inr (.inr (.inr (.inl ())))))
    | .FinalFFI e => .inr (.inr (.inr (.inr (.inr (.inr (.inl e))))))
    | .Error => .inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
  abs_rep := by intro r; cases r <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨a,b⟩ | (⟨a,b⟩ | (n | (n | (u | (u | (e | u)))))) <;>
      first | rfl | cases u; rfl
}
/- HOL4: wordSem$result_ABS -/
def result_ABS {α : Type} := (result_bij (α := α)).abs
/- HOL4: wordSem$result_REP -/
def result_REP {α : Type} := (result_bij (α := α)).rep
/- HOL4: result_CONS = result_ABS -/
abbrev result_CONS {α : Type} := result_ABS (α := α)

/- HOL4: isWord x ⇔ ∃w. x = Word w -/
theorem isWord_exists {α : Type} (x : word_loc α) : isWord x ↔ ∃ w, x = .Word w := by
  cases x <;> simp [isWord]

/- HOL4: mem_load_32 m dm be w = if aligned 2 w then case m (byte_align w) of Word v => if byte_align w IN dm then SOME (word_of_bytes be 0w [...]) else NONE | Loc _ _ => NONE else NONE -/
theorem mem_load_32_alt {α : Type} (m : HOL.word α → word_loc α) (dm : HOL.set (HOL.word α)) (be : Prop) (w : HOL.word α) :
    mem_load_32 m dm be w = if HOL.aligned 2 w then match m (HOL.byte_align w) with
      | .Loc _ _ => none
      | .Word v => if dm (HOL.byte_align w) then
          (let b0 : word32 := HOL.w2w (HOL.get_byte w v be)
           let b1 : word32 := HOL.w2w (HOL.get_byte (w+1) v be)
           let b2 : word32 := HOL.w2w (HOL.get_byte (w+2) v be)
           let b3 : word32 := HOL.w2w (HOL.get_byte (w+3) v be)
           some (if be then HOL.word_lsl b0 24 ||| HOL.word_lsl b1 16 ||| HOL.word_lsl b2 8 ||| b3
                 else b0 ||| HOL.word_lsl b1 8 ||| HOL.word_lsl b2 16 ||| HOL.word_lsl b3 24)) else none
      else none := by
  simp only [mem_load_32, _root_.Aux.M12PartF.word_of_four_bytes]

/- HOL4: mem_store_32 m dm be w hw = if aligned 2 w then case m (byte_align w) of Word v => if byte_align w IN dm then updated Word value else NONE | Loc _ _ => NONE else NONE -/
theorem mem_store_32_alt {α : Type} (m : HOL.word α → word_loc α) (dm : HOL.set (HOL.word α)) (be : Prop) (w : HOL.word α) (hw : word32) :
    mem_store_32 m dm be w hw = if HOL.aligned 2 w then match m (HOL.byte_align w) with
      | .Word v => if dm (HOL.byte_align w) then
          (if be then
            (let v0 := HOL.set_byte w (HOL.w2w (HOL.word_lsr hw 24)) v be
             let v1 := HOL.set_byte (w+1) (HOL.w2w (HOL.word_lsr hw 16)) v0 be
             let v2 := HOL.set_byte (w+2) (HOL.w2w (HOL.word_lsr hw 8)) v1 be
             let v3 := HOL.set_byte (w+3) (HOL.w2w hw) v2 be
             some (HOL.UPDATE (HOL.byte_align w) (.Word v3) m))
           else
            (let v0 := HOL.set_byte w (HOL.w2w hw) v be
             let v1 := HOL.set_byte (w+1) (HOL.w2w (HOL.word_lsr hw 8)) v0 be
             let v2 := HOL.set_byte (w+2) (HOL.w2w (HOL.word_lsr hw 16)) v1 be
             let v3 := HOL.set_byte (w+3) (HOL.w2w (HOL.word_lsr hw 24)) v2 be
             some (HOL.UPDATE (HOL.byte_align w) (.Word v3) m))) else none
      | .Loc _ _ => none
      else none := by
  simp only [mem_store_32, _root_.Aux.M12PartF.get_byte0, _root_.Aux.M12PartF.get_byte1,
    _root_.Aux.M12PartF.get_byte2, _root_.Aux.M12PartF.get_byte3]
  split
  · cases m (HOL.byte_align w)
    · by_cases hb : be
      · simp only [hb, ↓reduceIte]
      · simp only [hb, ↓reduceIte]
    · rfl
  · rfl

/- HOL4: (push_env env b ^s).clock = s.clock -/
theorem push_env_clock {α C F : Type} (env : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (b : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F) : (push_env env b s).clock = s.clock := by
  rfl
/- HOL4: pop_env ^s = SOME s1 ==> s1.clock = s.clock -/
theorem pop_env_clock {α C F : Type} (s s1 : state α C F) : pop_env s = some s1 → s1.clock = s.clock := by
  intro h
  unfold pop_env at h
  split at h <;> cases h <;> rfl
/- HOL4: ((call_env p ss ^s).termdep = s.termdep) /\ ((dec_clock s).termdep = s.termdep) /\ ((set_var n v s).termdep = s.termdep) -/
theorem termdep_rw {α C F : Type} (p : List (word_loc α)) (ss : Option Nat) (s : state α C F) (n : Nat) (v : word_loc α) :
    (call_env p ss s).termdep = s.termdep ∧ (dec_clock s).termdep = s.termdep ∧ (set_var n v s).termdep = s.termdep := by
  exact ⟨rfl, rfl, rfl⟩
/- HOL4: fix_clock ^s x = (res,s1) ==> s1.clock <= s.clock /\ s1.termdep = s.termdep -/
theorem fix_clock_IMP_LESS_EQ {α C F β D G R : Type} (s : state α C F) (x : R × state β D G) :
    (fix_clock s x).2.clock ≤ s.clock ∧ (fix_clock s x).2.termdep = s.termdep := by
  exact ⟨Nat.min_le_left _ _, rfl⟩
/- HOL4: code_buffer_install ptr len cptr mr cb = SOME (bytes,cb') ⇔ ∃ptrw lenw cptrw. ... -/
theorem code_buffer_install_SOME {α β γ δ ε : Type} (ptr : Option (word_loc α)) (len cptr : Option (word_loc β)) (mr : HOL.word α → Option γ) (cb : buffer β δ) (bytes : List γ) (cb' : buffer β ε) :
    code_buffer_install ptr len cptr mr cb = some (bytes, cb') ↔ ∃ ptrw lenw cptrw, ptr = some (.Word ptrw) ∧ len = some (.Word lenw) ∧ cptr = some (.Word cptrw) ∧ misc.read_bytearray ptrw (HOL.w2n lenw) mr = some bytes ∧ cb.buffer = [] ∧ cb.position = cptrw ∧ bytes.length ≤ cb.space_left ∧ cb' = { position := cptrw + lenw, buffer := [], space_left := cb.space_left - HOL.w2n lenw } := by
  rcases ptr with _ | (ptrw | ⟨a,b⟩) <;>
    rcases len with _ | (lenw | ⟨c,d⟩) <;>
    rcases cptr with _ | (cptrw | ⟨e,f⟩) <;>
    simp [code_buffer_install]
  split <;> simp_all
  grind only
/- HOL4: successful code_buffer_install yields empty buffer, updated position and space bound -/
theorem code_buffer_install_result {α β γ δ ε : Type} (ptr : Option (word_loc α)) (len cptr : Option (word_loc β)) (mr : HOL.word α → Option γ) (cb : buffer β δ) (bytes : List γ) (cb' : buffer β ε) :
    code_buffer_install ptr len cptr mr cb = some (bytes, cb') → cb'.buffer = [] ∧ cb'.position = cb.position + HOL.n2w bytes.length ∧ cb'.space_left = cb.space_left - bytes.length ∧ bytes.length ≤ cb.space_left := by
  intro h
  obtain ⟨pw,lw,cw,hp,hl,hc,hr,hbuf,hpos,hspace,rfl⟩ :=
    code_buffer_install_SOME ptr len cptr mr cb bytes cb' |>.mp h
  have hlength := misc.read_bytearray_LENGTH (HOL.w2n lw) pw mr bytes hr
  simpa [hpos, hlength] using hspace
/- HOL4: gc s1 = SOME s2 ==> s2.clock <= s1.clock /\ s2.termdep = s1.termdep -/
theorem gc_clock {α C F : Type} (s1 s2 : state α C F) : gc s1 = some s2 → s2.clock ≤ s1.clock ∧ s2.termdep = s1.termdep := by
  intro h
  unfold gc at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      exact ⟨Nat.le_refl _, rfl⟩
/- HOL4: alloc x names s1 = (vs,s2) ==> s2.clock <= s1.clock /\ s2.termdep = s1.termdep -/
theorem alloc_clock {α C F : Type} (x : HOL.word α) (names : wordLang.cutsets) (s1 : state α C F) (vs : Option (result α) × state α C F) : alloc x names s1 = vs → vs.2.clock ≤ s1.clock ∧ vs.2.termdep = s1.termdep := by
  intro h
  subst vs
  unfold alloc
  split
  · simp [flush_state]
  · rename_i envs henv
    split
    · simp [flush_state]
    · rename_i t hgc
      have hg := gc_clock _ _ hgc
      change t.clock ≤ s1.clock ∧ t.termdep = s1.termdep at hg
      split
      · simpa [flush_state] using hg
      · rename_i u hpop
        have hp := Aux.pop_env_clocks t u hpop
        have hu : u.clock ≤ s1.clock ∧ u.termdep = s1.termdep :=
          ⟨hp.1 ▸ hg.1, hp.2.trans hg.2⟩
        split
        · split
          · split <;> simpa [flush_state] using hu
          · exact hu
        · exact hu
/- HOL4: sh_mem_set_var res v s1 = (v2,s2) ==> s2.clock <= s1.clock /\ s2.termdep = s1.termdep -/
theorem sh_mem_set_var_clock {α β C F : Type} (res : Option (ffi_result F)) (v : Nat) (s1 : state α C F) (v2 : Option (result β)) (s2 : state α C F) : sh_mem_set_var res v s1 = (v2,s2) → s2.clock ≤ s1.clock ∧ s2.termdep = s1.termdep := by
  intro h
  unfold sh_mem_set_var at h
  split at h <;> cases h <;> simp [flush_state, set_var]
/- HOL4: share_inst op v ad s1 = (v2,s2) ==> s2.clock <= s1.clock /\ s2.termdep = s1.termdep -/
theorem share_inst_clock {α β C F : Type} (op : memop) (v : Nat) (ad : HOL.word α) (s1 : state α C F) (v2 : Option (result β)) (s2 : state α C F) : share_inst op v ad s1 = (v2,s2) → s2.clock ≤ s1.clock ∧ s2.termdep = s1.termdep := by
  intro h
  cases op <;> simp only [share_inst] at h
  all_goals try exact sh_mem_set_var_clock _ _ _ _ _ h
  all_goals
    split at h
    · simp only [sh_mem_store, sh_mem_store_byte, sh_mem_store16, sh_mem_store32] at h
      split at h
      · split at h <;> cases h <;> simp [flush_state]
      · cases h
        exact ⟨Nat.le_refl _, rfl⟩
    · cases h
      exact ⟨Nat.le_refl _, rfl⟩
/- HOL4: inst i s = SOME s2 ==> s2.clock <= s.clock /\ s2.termdep = s.termdep -/
theorem inst_clock {α C F : Type} (i : asm.inst) (s s2 : state α C F) : inst i s = some s2 → s2.clock ≤ s.clock ∧ s2.termdep = s.termdep := by
  intro h
  unfold inst at h
  simp only [assign] at h
  all_goals
    repeat' first
      | split at h
      | (rw [Option.map_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h)
  all_goals try { cases h <;> exact ⟨Nat.le_refl _, rfl⟩ }
  all_goals
    unfold mem_store at h
    split at h <;> cases h
    exact ⟨Nat.le_refl _, rfl⟩
/- HOL4: evaluate (xs,s1) = (vs,s2) ==> s2.clock <= s1.clock /\ s2.termdep = s1.termdep -/
set_option maxHeartbeats 2000000 in
theorem evaluate_clock {α C F : Type} (xs : wordLang.prog) (s1 : state α C F) (vs : Option (result α)) (s2 : state α C F) : evaluate (xs,s1) = (vs,s2) → s2.clock ≤ s1.clock ∧ s2.termdep = s1.termdep := by
  let rec go (p : wordLang.prog) (s : state α C F) (r : Option (result α)) (t : state α C F)
      (he : evaluate (p,s) = (r,t)) : t.clock ≤ s.clock ∧ t.termdep = s.termdep := by
    cases p <;> rw [evaluate] at he
    all_goals repeat' first
      | split at he
      | (dsimp only at he; split at he)
      | (cases he; exact ⟨Nat.le_refl _, rfl⟩)
      | (cases he; simp [flush_state, dec_clock]; done)
      | (cases he; exact ⟨Nat.min_le_left _ _, rfl⟩)
      | (cases he; exact ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _), rfl⟩)
      | exact alloc_clock _ _ _ _ he
      | exact share_inst_clock _ _ _ _ _ _ he
      | exact go _ _ _ _ he
    all_goals try
      (cases he
       rename_i hi
       exact inst_clock _ _ _ hi)
    all_goals try
      (cases he
       rename_i hm
       unfold mem_store at hm
       split at hm <;> cases hm <;> exact ⟨Nat.le_refl _, rfl⟩)
    all_goals try
      (have hbound := Aux.fix_clock_bounds _ _ _ _ (by assumption)
       simp only [call_env, push_env, dec_clock] at hbound)
    all_goals try
      (have hpop := Aux.pop_env_clocks _ _ (by assumption))
    all_goals try
      (have hi := go _ _ _ _ he
       simp only [set_vars, set_var, fix_clock, dec_clock, call_env, push_env] at hi
       omega)
    all_goals try
      (have hrec := go _ _ _ _ (by assumption)
       simp only [call_env, dec_clock] at hrec
       cases he
       omega)
    all_goals try
      (cases he
       omega)
    all_goals try
      (cases he
       first
       | exact Nat.min_le_left _ _
       | exact ⟨Nat.min_le_left _ _, rfl⟩
       | exact ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _), rfl⟩)
    all_goals try
      (cases he
       rename_i hj
       unfold jump_exc at hj
       repeat' first | split at hj | (cases hj; exact ⟨Nat.le_refl _, rfl⟩) | cases hj)
    all_goals try
      (cases he
       simp only [flush_state, ↓reduceIte]
       exact ⟨Nat.min_le_left _ _, rfl⟩)
    all_goals
      (rename_i hc
       unfold cut_state at hc
       obtain ⟨env, _, ht⟩ := Option.map_eq_some_iff.mp hc
       cases ht
       cases he
       exact ⟨Nat.min_le_left _ _, rfl⟩)
  termination_by (s.termdep,s.clock,sizeOf p)
  decreasing_by
    all_goals simp_wf
    all_goals simp_all +zetaDelta [Prod.lex_def, fix_clock, dec_clock, call_env, push_env, set_vars, set_var, sizeOf, wordLang.prog._sizeOf_1]
    all_goals omega
  intro h
  exact go xs s1 vs s2 h
/- HOL4: fix_clock s (evaluate (c1,s)) = evaluate (c1,s) -/
theorem fix_clock_evaluate {α C F : Type} (s : state α C F) (c1 : wordLang.prog) : fix_clock s (evaluate (c1,s)) = evaluate (c1,s) := by
  generalize he : evaluate (c1,s) = rt
  obtain ⟨r,t⟩ := rt
  have h := evaluate_clock c1 s r t he
  simp only [fix_clock, Nat.min_eq_right h.1, ← h.2]
/- HOL4: evaluate_ind -/
theorem evaluate_ind {α C F : Type} (P : wordLang.prog × state α C F → Prop) :
    (∀ s, P (.Skip,s)) ∧
    (∀ n names s, P (.Alloc n names,s)) ∧
    (∀ t1 t2 addr offset words s, P (.StoreConsts t1 t2 addr offset words,s)) ∧
    (∀ pri moves s, P (.Move pri moves,s)) ∧
    (∀ i s, P (.Inst i,s)) ∧
    (∀ v exp s, P (.Assign v exp,s)) ∧
    (∀ v name s, P (.Get v name,s)) ∧
    (∀ v exp s, P (.Set v exp,s)) ∧
    (∀ b dst src s, P (.OpCurrHeap b dst src,s)) ∧
    (∀ exp v s, P (.Store exp v,s)) ∧
    (∀ s, P (.Tick,s)) ∧
    (∀ p s, (s.termdep ≠ 0 → P (p,{s with clock := MustTerminate_limit α, termdep := s.termdep - 1})) → P (.MustTerminate p,s)) ∧
    (∀ c1 c2 s,
      (∀ res s1, (res,s1) = evaluate (c1,s) ∧ res = none → P (c2,s1)) ∧ P (c1,s) →
      P (.Seq c1 c2,s)) ∧
    (∀ n ms s, P (.Return n ms,s)) ∧
    (∀ n s, P (.Raise n,s)) ∧
    (∀ k s, P (.Break k,s)) ∧
    (∀ k s, P (.Continue k,s)) ∧
    (∀ cmp r1 ri c1 c2 s,
      (∀ v3 v4 x y v,
        (get_var r1 s,get_var_imm ri s) = (v3,v4) ∧ v3 = some x ∧ v4 = some y ∧ word_cmp cmp x y = some v ∧ v → P (c1,s)) ∧
      (∀ v3 v4 x y v,
        (get_var r1 s,get_var_imm ri s) = (v3,v4) ∧ v3 = some x ∧ v4 = some y ∧ word_cmp cmp x y = some v ∧ ¬v → P (c2,s)) →
      P (.If cmp r1 ri c1 c2,s)) ∧
    (∀ names c exit_names s,
      (∀ v res s1,
        cut_state (names,HOL.LN) s = some v ∧ (res,s1) = evaluate (c,v) ∧ cont_loop res ∧ s1.clock ≠ 0 →
          P (STOP (.Loop names c exit_names),dec_clock s1)) ∧
      (∀ v, cut_state (names,HOL.LN) s = some v → P (c,v)) →
      P (.Loop names c exit_names,s)) ∧
    (∀ r l1 s, P (.LocValue r l1,s)) ∧
    (∀ ptr len cptr dptr dptr_end names s, P (.Install ptr len cptr dptr dptr_end names,s)) ∧
    (∀ r1 r2 s, P (.DataBufferWrite r1 r2,s)) ∧
    (∀ ffi_index ptr1 len1 ptr2 len2 names s, P (.FFI ffi_index ptr1 len1 ptr2 len2 names,s)) ∧
    (∀ op v exp s, P (.ShareInst op v exp,s)) ∧
    (∀ ret dest args handler s,
      (∀ xs v3 args1 v10 prog ss v1 n v6 names v9 ret_handler v11 l1 l2 envs v5 s2 v8 x ys s1,
        get_vars args s = some xs ∧ ¬ bad_dest_args dest args ∧
        find_code dest (add_ret_loc ret xs) s.code s.stack_size = some v3 ∧ v3 = (args1,v10) ∧ v10 = (prog,ss) ∧
        ret = some v1 ∧ v1 = (n,v6) ∧ v6 = (names,v9) ∧ v9 = (ret_handler,v11) ∧ v11 = (l1,l2) ∧
        ¬ (sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT n) ∧ cut_envs names s.locals = some envs ∧ s.clock ≠ 0 ∧
        evaluate (prog,call_env args1 ss (push_env envs handler (dec_clock s))) = (v5,s2) ∧ v5 = some v8 ∧
        v8 = .Result x ys ∧ ¬ (x ≠ .Loc l1 l2 ∨ ys.length ≠ n.length) ∧ pop_env s2 = some s1 ∧
        sptree.domain s1.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) →
        P (ret_handler,set_vars n ys s1)) ∧
      (∀ xs v3 args1 v10 prog ss v1 n v6 names v9 ret_handler v11 l1 l2 envs v5 s2 v8 x' y v n' v2 h v4 l1' l2',
        get_vars args s = some xs ∧ ¬ bad_dest_args dest args ∧
        find_code dest (add_ret_loc ret xs) s.code s.stack_size = some v3 ∧ v3 = (args1,v10) ∧ v10 = (prog,ss) ∧
        ret = some v1 ∧ v1 = (n,v6) ∧ v6 = (names,v9) ∧ v9 = (ret_handler,v11) ∧ v11 = (l1,l2) ∧
        ¬ (sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT n) ∧ cut_envs names s.locals = some envs ∧ s.clock ≠ 0 ∧
        evaluate (prog,call_env args1 ss (push_env envs handler (dec_clock s))) = (v5,s2) ∧ v5 = some v8 ∧
        v8 = .Exception x' y ∧ handler = some v ∧ v = (n',v2) ∧ v2 = (h,v4) ∧ v4 = (l1',l2') ∧
        x' = .Loc l1' l2' ∧ sptree.domain s2.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) →
        P (h,set_var n' y s2)) ∧
      (∀ xs v3 args1 v10 prog ss v1 n v6 names v9 ret_handler v11 l1 l2 envs,
        get_vars args s = some xs ∧ ¬ bad_dest_args dest args ∧
        find_code dest (add_ret_loc ret xs) s.code s.stack_size = some v3 ∧ v3 = (args1,v10) ∧ v10 = (prog,ss) ∧
        ret = some v1 ∧ v1 = (n,v6) ∧ v6 = (names,v9) ∧ v9 = (ret_handler,v11) ∧ v11 = (l1,l2) ∧
        ¬ (sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT n) ∧ cut_envs names s.locals = some envs ∧ s.clock ≠ 0 →
        P (prog,call_env args1 ss (push_env envs handler (dec_clock s)))) ∧
      (∀ xs v3 args1 v10 prog ss,
        get_vars args s = some xs ∧ ¬ bad_dest_args dest args ∧
        find_code dest (add_ret_loc ret xs) s.code s.stack_size = some v3 ∧ v3 = (args1,v10) ∧ v10 = (prog,ss) ∧
        ret = none ∧ handler = none ∧ s.clock ≠ 0 →
        P (prog,call_env args1 ss (dec_clock s))) →
      P (.Call ret dest args handler,s)) ∧
    (∀ dst v1 v2 t f s, P (.PtrEq dst v1 v2 t f,s)) →
    ∀ v v1, P (v,v1) := by
  rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25⟩
  let rec go (p : wordLang.prog) (s : state α C F) : P (p,s) := by
    cases p with
    | Skip => exact h0 s
    | Alloc n ns => exact h1 n ns s
    | StoreConsts a b c d ws => exact h2 a b c d ws s
    | Move pri ms => exact h3 pri ms s
    | Inst i => exact h4 i s
    | Assign v e => exact h5 v e s
    | Get v n => exact h6 v n s
    | Set n e => exact h7 n e s
    | OpCurrHeap b d r => exact h8 b d r s
    | Store e v => exact h9 e v s
    | Tick => exact h10 s
    | MustTerminate p =>
        apply h11 p s
        intro hn
        exact go _ _
    | Seq p q =>
        apply h12 p q s
        constructor
        · rintro r t ⟨he,hr⟩
          have hb := evaluate_clock p s r t he.symm
          exact go q t
        · exact go p s
    | Return n ms => exact h13 n ms s
    | Raise n => exact h14 n s
    | Break n => exact h15 n s
    | Continue n => exact h16 n s
    | If c r ri p q =>
        apply h17 c r ri p q s
        constructor <;> intros <;> exact go _ s
    | Loop ns p es =>
        apply h18 ns p es s
        constructor
        · rintro v r t ⟨hc,he,hcont,hn⟩
          have hb := evaluate_clock p v r t he.symm
          have hv : v.clock = s.clock ∧ v.termdep = s.termdep := by
            unfold cut_state at hc
            obtain ⟨env,_,ht⟩ := Option.map_eq_some_iff.mp hc
            cases ht
            exact ⟨rfl,rfl⟩
          exact go _ _
        · intro v hc
          unfold cut_state at hc
          obtain ⟨env,_,ht⟩ := Option.map_eq_some_iff.mp hc
          cases ht
          exact go p _
    | LocValue r l => exact h19 r l s
    | Install a b c d e ns => exact h20 a b c d e ns s
    | DataBufferWrite a b => exact h21 a b s
    | FFI i a b c d ns => exact h22 i a b c d ns s
    | ShareInst op v e => exact h23 op v e s
    | Call ret dest args handler =>
        apply h24 ret dest args handler s
        refine ⟨?_,?_,?_,?_⟩
        · intros xs v3 args1 v10 prog ss v1 n v6 names v9 rh v11 l1 l2 envs v5 s2 v8 x ys s1 hh
          rcases hh with ⟨_,_,_,_,_,_,_,_,_,_,_,_,hn,he,_,_,_,hp,_⟩
          have hb := evaluate_clock prog (call_env args1 ss (push_env envs handler (dec_clock s))) v5 s2 he
          have hs := Aux.pop_env_clocks _ _ hp
          exact go rh _
        · intros xs v3 args1 v10 prog ss v1 n v6 names v9 rh v11 l1 l2 envs v5 s2 v8 x y v n' v2 h v4 l1' l2' hh
          rcases hh with ⟨_,_,_,_,_,_,_,_,_,_,_,_,hn,he,_,_,_,_,_,_,_,_⟩
          have hb := evaluate_clock prog (call_env args1 ss (push_env envs handler (dec_clock s))) v5 s2 he
          exact go h _
        · intros xs v3 args1 v10 prog ss v1 n v6 names v9 rh v11 l1 l2 envs hh
          rcases hh with ⟨_,_,_,_,_,_,_,_,_,_,_,_,hn⟩
          exact go prog _
        · intros xs v3 args1 v10 prog ss hh
          rcases hh with ⟨_,_,_,_,_,_,_,hn⟩
          exact go prog _
    | PtrEq d v1 v2 t f => exact h25 d v1 v2 t f s
  termination_by (s.termdep,s.clock,sizeOf p)
  decreasing_by
    all_goals simp_wf
    all_goals clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
    all_goals simp only [Prod.lex_def, dec_clock, call_env, push_env, set_vars, set_var, sizeOf, STOP,
      Nat.lt_irrefl, eq_self, true_and, false_or, and_true] at *
    all_goals omega
  exact go
/- HOL4: evaluate_def -/
theorem evaluate_def {α C F : Type} :
    (∀ (s : state α C F), evaluate (.Skip,s) = (none,s)) ∧
    (∀ (s : state α C F) (names : wordLang.cutsets) (n : Nat),
      evaluate (.Alloc n names,s) =
        match get_var n s with
        | none => (some (.Error : result α),s)
        | some (.Word w) => alloc w names s
        | some (.Loc _ _) => (some .Error,s)) ∧
    (∀ (words : List (Prop × Int)) (t2 t1 : Nat) (s : state α C F) (offset addr : Nat),
      evaluate (.StoreConsts t1 t2 addr offset words,s) =
        match get_var addr s, get_var offset s with
        | none, _ => (some .Error,s)
        | some (.Word a), none => (some .Error,s)
        | some (.Word a), some (.Word off) =>
            if ¬ const_addresses a words s.mdomain then (some .Error,s) else
            let s := {s with memory := const_writes a off (words.map (fun (b,i) => (b,HOL.i2w i))) s.memory}
            let s := set_var offset (.Word off) (unset_var t1 (unset_var t2 s))
            (none,set_var addr (.Word (a + HOL.bytes_in_word * HOL.n2w words.length)) s)
        | some (.Word _), some (.Loc _ _) => (some .Error,s)
        | some (.Loc _ _), _ => (some .Error,s)) ∧
    (∀ (s : state α C F) (pri : Nat) (moves : List (Nat × Nat)),
      evaluate (.Move pri moves,s) =
        if HOL.ALL_DISTINCT (moves.map Prod.fst) then
          match get_vars (moves.map Prod.snd) s with
          | none => (some (.Error : result α),s)
          | some vs => (none,set_vars (moves.map Prod.fst) vs s)
        else (some .Error,s)) ∧
    (∀ (s : state α C F) (i : asm.inst), evaluate (.Inst i,s) =
      match inst i s with | none => (some (.Error : result α),s) | some s1 => (none,s1)) ∧
    (∀ (v : Nat) (s : state α C F) (exp : wordLang.exp), evaluate (.Assign v exp,s) = match word_exp s exp with | none => (some (.Error : result α),s) | some w => (none,set_var v w s)) ∧
    (∀ (v : Nat) (s : state α C F) (name : store_name), evaluate (.Get v name,s) = match get_store name s with | none => (some (.Error : result α),s) | some x => (none,set_var v x s)) ∧
    (∀ (v : store_name) (s : state α C F) (exp : wordLang.exp),
      evaluate (.Set v exp,s) =
        if v = store_name.Handler ∨ v = store_name.BitmapBase then (some .Error,s)
        else match word_exp s exp with | none => (some .Error,s) | some w => (none,set_store v w s)) ∧
    (∀ (src : Nat) (s : state α C F) (dst : Nat) (b : asm.binop),
      evaluate (.OpCurrHeap b dst src,s) =
        match word_exp s (.Op b [.Var src,.Lookup .CurrHeap]) with
        | none => (some .Error,s) | some w => (none,set_var dst w s)) ∧
    (∀ (v : Nat) (s : state α C F) (exp : wordLang.exp),
      evaluate (.Store exp v,s) =
        match word_exp s exp, get_var v s with
        | none, _ => (some .Error,s)
        | some (.Word a), none => (some .Error,s)
        | some (.Word a), some w => match mem_store a w s with | none => (some .Error,s) | some s1 => (none,s1)
        | some (.Loc _ _), _ => (some .Error,s)) ∧
    (∀ (s : state α C F), evaluate (.Tick,s) = if s.clock = 0 then (some .TimeOut,flush_state True s) else (none,dec_clock s)) ∧
    (∀ (s : state α C F) (p : wordLang.prog),
      evaluate (.MustTerminate p,s) =
        if s.termdep = 0 then (some .Error,s) else
        let (res,s1) := evaluate (p,{s with clock := MustTerminate_limit α, termdep := s.termdep - 1})
        if res = some (.TimeOut : result α) then (some .Error,s) else (res,{s1 with clock := s.clock, termdep := s.termdep})) ∧
    (∀ (s : state α C F) (c2 c1 : wordLang.prog),
      evaluate (.Seq c1 c2,s) =
        let (res,s1) := evaluate (c1,s)
        if res = none then evaluate (c2,s1) else (res,s1)) ∧
    (∀ (s : state α C F) (n : Nat) (ms : List Nat),
      evaluate (.Return n ms,s) =
        match get_var n s, get_vars ms s with
        | none, _ => (some .Error,s)
        | some (.Word _), _ => (some .Error,s)
        | some (.Loc _ _), none => (some .Error,s)
        | some (.Loc l1 l2), some ys => (some (.Result (.Loc l1 l2) ys),flush_state False s)) ∧
    (∀ (s : state α C F) (n : Nat),
      evaluate (.Raise n,s) =
        match get_var n s with
        | none => (some .Error,s)
        | some w => match jump_exc s with
          | none => (some .Error,s)
          | some (s1,l1,l2) => (some (.Exception (.Loc l1 l2) w),s1)) ∧
    (∀ (s : state α C F) (k : Nat), evaluate (.Break k,s) = (some (.Break k),s)) ∧
    (∀ (s : state α C F) (k : Nat), evaluate (.Continue k,s) = (some (.Continue k),s)) ∧
    (∀ (s : state α C F) (ri : asm.reg_imm) (r1 : Nat) (cmp : asm.cmp) (c2 c1 : wordLang.prog),
      evaluate (.If cmp r1 ri c1 c2,s) =
        match get_var r1 s, get_var_imm ri s with
        | none, _ => (some .Error,s)
        | some _, none => (some .Error,s)
        | some x, some y => match word_cmp cmp x y with | none => (some .Error,s) | some v => if v then evaluate (c1,s) else evaluate (c2,s)) ∧
    (∀ (s : state α C F) (names exit_names : HOL.num_set) (c : wordLang.prog),
      evaluate (.Loop names c exit_names,s) =
        match cut_state (names,HOL.LN) s with
        | none => (some .Error,s)
        | some v =>
          let (res,s1) := evaluate (c,v)
          if cont_loop res then
            if s1.clock = 0 then (some .TimeOut,flush_state True s1)
            else evaluate (STOP (.Loop names c exit_names),dec_clock s1)
          else if res = some (.Break 0 : result α) then
            match cut_state (exit_names,HOL.LN) s1 with | none => (some .Error,s1) | some s2 => (none,s2)
          else (exit_loop res,s1)) ∧
    (∀ (s : state α C F) (r l1 : Nat), evaluate (.LocValue r l1,s) = if sptree.domain s.code l1 then (none,set_var r (.Loc l1 0) s) else (some .Error,s)) ∧
    (∀ (s : state α C F) (ptr : Nat) (names : wordLang.cutsets) (len dptr_end dptr cptr : Nat),
      evaluate (.Install ptr len cptr dptr dptr_end names,s) =
        match cut_env names s.locals with
        | none => (some .Error,s)
        | some env =>
          match code_buffer_install (get_var ptr s) (get_var len s) (get_var cptr s)
              (mem_load_byte_aux s.memory s.mdomain s.be) s.code_buffer with
          | none => (some .Error,s)
          | some (bytes,cb) =>
            match get_var dptr s, get_var dptr_end s with
            | none, _ => (some .Error,s)
            | some (.Word dptrw), none => (some .Error,s)
            | some (.Word dptrw), some (.Word dptr_endw) =>
              let (cfg,progs) := s.compile_oracle 0
              match buffer_flush s.data_buffer dptrw dptr_endw with
              | none => (some .Error,s)
              | some (data,db) =>
                let new_oracle := misc.shift_seq 1 s.compile_oracle
                match s.compile cfg progs, progs with
                | _, [] => (some .Error,s)
                | none, _ :: _ => (some .Error,s)
                | some (bytes',data',cfg'), (k,_,_) :: _ =>
                  if bytes = bytes' ∧ data = data' ∧ (new_oracle 0).1 = cfg' then
                    let s' := {s with code_buffer := cb}
                    let s' := {s' with data_buffer := db}
                    let s' := {s' with code := sptree.union s.code (sptree.fromAList progs)}
                    let s' := {s' with locals := sptree.insert ptr (.Loc k 0) env}
                    let s' := {s' with fp_regs := HOL.FEMPTY}
                    let s' := {s' with compile_oracle := new_oracle}
                    let s' := {s' with ptr_eq_oracle := s.ptr_eq_oracle.map (misc.shift_seq 1)}
                    let s' := {s' with stack_max := none}
                    let s' := {s' with stack_size := HOL.LN}
                    (none,s')
                  else (some .Error,s)
            | some (.Word _), some (.Loc _ _) => (some .Error,s)
            | some (.Loc _ _), _ => (some .Error,s)) ∧
    (∀ (s : state α C F) (r2 r1 : Nat),
      evaluate (.DataBufferWrite r1 r2,s) =
        match get_var r1 s, get_var r2 s with
        | none, _ => (some .Error,s)
        | some (.Word w1), none => (some .Error,s)
        | some (.Word w1), some (.Word w2) => match buffer_write s.data_buffer w1 w2 with | none => (some .Error,s) | some new_db => (none,{s with data_buffer := new_db})
        | some (.Word _), some (.Loc _ _) => (some .Error,s)
        | some (.Loc _ _), _ => (some .Error,s)) ∧
    (∀ (s : state α C F) (ptr2 ptr1 : Nat) (names : wordLang.cutsets) (len2 len1 : Nat) (ffi_index : mlstring.mlstring),
      evaluate (.FFI ffi_index ptr1 len1 ptr2 len2 names,s) =
        match get_var len1 s, get_var ptr1 s, get_var len2 s, get_var ptr2 s with
        | none, _, _, _ => (some .Error,s)
        | some (.Word _), none, _, _ => (some .Error,s)
        | some (.Word w), some (.Word w2), none, _ => (some .Error,s)
        | some (.Word w), some (.Word w2), some (.Word w3), none => (some .Error,s)
        | some (.Word w), some (.Word w2), some (.Word w3), some (.Word w4) =>
          match cut_env names s.locals with
          | none => (some .Error,s)
          | some env =>
            match misc.read_bytearray w2 (HOL.w2n w) (mem_load_byte_aux s.memory s.mdomain s.be),
              misc.read_bytearray w4 (HOL.w2n w3) (mem_load_byte_aux s.memory s.mdomain s.be) with
            | none, _ => (some .Error,s)
            | some bytes, none => (some .Error,s)
            | some bytes, some bytes2 =>
              match ffi.call_FFI s.ffi (.ExtCall ffi_index) bytes bytes2 with
              | .FFI_return new_ffi new_bytes =>
                let s' := {s with memory := write_bytearray w4 new_bytes s.memory s.mdomain s.be}
                let s' := {s' with locals := env}
                let s' := {s' with fp_regs := HOL.FEMPTY}
                (none,{s' with ffi := new_ffi})
              | .FFI_final outcome => (some (.FinalFFI outcome),flush_state True s)
        | some (.Word _), some (.Word _), some (.Word _), some (.Loc _ _) => (some .Error,s)
        | some (.Word _), some (.Word _), some (.Loc _ _), _ => (some .Error,s)
        | some (.Word _), some (.Loc _ _), _, _ => (some .Error,s)
        | some (.Loc _ _), _, _, _ => (some .Error,s)) ∧
    (∀ (v : Nat) (s : state α C F) (op : asm.memop) (exp : wordLang.exp),
      evaluate (.ShareInst op v exp,s) =
        match word_exp s exp with | none => (some .Error,s) | some (.Word ad) => share_inst op v ad s | some (.Loc _ _) => (some .Error,s)) ∧
    (∀ (s : state α C F) (ret : Option (List Nat × wordLang.cutsets × wordLang.prog × Nat × Nat)) (handler : Option (Nat × wordLang.prog × Nat × Nat)) (dest : Option Nat) (args : List Nat),
      evaluate (.Call ret dest args handler,s) =
        match get_vars args s with
        | none => (some .Error,s)
        | some xs =>
          if bad_dest_args dest args then (some .Error,s) else
          match find_code dest (add_ret_loc ret xs) s.code s.stack_size with
          | none => (some .Error,s)
          | some (args1,callee,ss) =>
            match ret with
            | none =>
              if handler = none then
                if s.clock = 0 then (some .TimeOut,flush_state True s) else
                let (res,s') := evaluate (callee,call_env args1 ss (dec_clock s))
                if bad_fun_return res then (some .Error,s') else (res,s')
              else (some .Error,s)
            | some (n,names,ret_handler,l1,l2) =>
              if sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT n then (some .Error,s) else
              match cut_envs names s.locals with
              | none => (some .Error,s)
              | some envs =>
                if s.clock = 0 then
                  (some .TimeOut,flush_state True {s with stack := [], stack_max := (call_env args1 ss (push_env envs handler s)).stack_max})
                else
                  let (res,s2) := evaluate (callee,call_env args1 ss (push_env envs handler (dec_clock s)))
                  match res with
                  | none => (some .Error,s2)
                  | some (.Result x ys) =>
                    if x ≠ (word_loc.Loc l1 l2 : word_loc α) ∨ ys.length ≠ n.length then (some .Error,s2) else
                    match pop_env s2 with
                    | none => (some .Error,s2)
                    | some s1 => if sptree.domain s1.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then evaluate (ret_handler,set_vars n ys s1) else (some .Error,s1)
                  | some (.Exception x' y) =>
                    match handler with
                    | none => (some (.Exception x' y),s2)
                    | some (n',h,l1',l2') => if x' ≠ (word_loc.Loc l1' l2' : word_loc α) then (some .Error,s2) else if sptree.domain s2.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then evaluate (h,set_var n' y s2) else (some .Error,s2)
                  | some (.Break _) => (some .Error,s2)
                  | some (.Continue _) => (some .Error,s2)
                  | some .TimeOut => (some .TimeOut,s2)
                  | some .NotEnoughSpace => (some .NotEnoughSpace,s2)
                  | some (.FinalFFI e) => (some (.FinalFFI e),s2)
                  | some .Error => (some .Error,s2)) ∧
    (∀ (v2 v1 : Nat) (t : Int) (s : state α C F) (f : Int) (dst : Nat),
      evaluate (.PtrEq dst v1 v2 t f,s) =
        match get_var v1 s, get_var v2 s with
        | none, _ => (some .Error,s)
        | some (.Word w1), none => (some .Error,s)
        | some (.Word w1), some (.Word w2) =>
          match s.ptr_eq_oracle with
          | none => (none,set_var dst (.Word (HOL.i2w (if w1 = w2 then t else f))) s)
          | some po =>
            let r := s.ptr_eq_rel s.memory s.mdomain s.store w1 w2 ∧ po 0 0
            let s1 := {s with ptr_eq_oracle := some (HOL.UPDATE 0 (misc.shift_seq 1 (po 0)) po)}
            (none,set_var dst (.Word (HOL.i2w (if r then t else f))) s1)
        | some (.Word _), some (.Loc _ _) => (some .Error,s)
        | some (.Loc _ _), _ => (some .Error,s)) := by
  repeat' apply And.intro
  all_goals intros
  all_goals rw [evaluate]
  all_goals try simp only [fix_clock_evaluate]
  all_goals try rfl
  all_goals try (simp only [cut_state, Option.map]; split <;> simp only [fix_clock_evaluate, STOP])
  all_goals repeat' first | rfl | (split <;> try simp_all only [fix_clock_evaluate, STOP])
  all_goals try simp_all [Prod.ext_iff]
  all_goals grind only
end wordSem
