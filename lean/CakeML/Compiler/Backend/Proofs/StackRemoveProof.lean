import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackRemove
import CakeML.Prelude.M16Library
import CakeML.Aux.M20PartG.Basic
import CakeML.Aux.M20PartG.Memory
import CakeML.Aux.M20PartG.Allocation
import CakeML.Aux.M20PartH.Basic
import CakeML.Aux.M20PartH.Inst
import CakeML.Aux.M20PartH.Copy
import CakeML.Aux.M20PartI.Memory
import CakeML.Aux.M20PartI.Store
import CakeML.Aux.M20PartI.Semantics
import CakeML.Aux.M20PartI.Simulation
import CakeML.Aux.M20PartJ.Memory
import CakeML.Aux.M20PartJ.Semantics
import CakeML.Aux.M20PartJ.Names
import CakeML.Aux.M20PartJ.Structure

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace stack_removeProof
open HOL
open asm (arch_width arch_width_bits)
open backend_common (metadata stack_num_stubs word_shift)
open ffi (ffi_state)
open misc (good_dimindex word_list word_list_exists)
open set_sep (STAR emp fun2set one)
open sptree (domain fromAList lookup)
open stackLang (AllocSize BitmapBase BitmapBuffer BitmapBufferEnd Call CodeBuffer CodeBufferEnd CurrHeap EndOfHeap GenStart GlobReal Globals Handler HeapLength NextFree OtherHeap ProgStart TriggerGC prog store_name)
open stackProps (reg_bound)
open stackSem (evaluate result state)
open stack_remove (comp compile halt_inst init_code max_stack_alloc prog_comp stack_err_lab store_init store_list)
open wordSem (Loc Word buffer theWord word_loc)

/- HOL4: ∀m dm. memory m dm = (λs. s = fun2set (m,dm)) -/
def memory {α β : Type} (m : α → β) (dm : α → Prop) : (α × β → Prop) → Prop := fun s => s = fun2set (m, dm)

/- HOL4: (∀a. word_list_rev a [] = emp) ∧
  ∀a x xs. word_list_rev a (x::xs) = one (a − bytes_in_word,x) * word_list_rev (a − bytes_in_word) xs -/
def word_list_rev {α β : Type} : word α → List β → (word α × β → Prop) → Prop
  | a, [] => emp
  | a, x :: xs => STAR (one (word_sub a bytes_in_word, x)) (word_list_rev (word_sub a bytes_in_word) xs)

/- HOL4: ∀base store.
    word_store base store =
    word_list_rev base (MAP (λname. case FLOOKUP store name of NONE => Word 0w | SOME x => x) store_list) -/
def word_store {α β : Type} (base : word α) (store : fmap store_name (word_loc β)) : (word α × word_loc β → Prop) → Prop :=
  word_list_rev base
    (MAP
      (fun name =>
        match FLOOKUP store name with
        | none => Word (n2w 0)
        | some x => x)
      store_list)

/- HOL4: ∀aw jump off k code1 code2.
    code_rel aw jump off k code1 code2 ⇔
    (∀n x. lookup n code1 = SOME x ⇒ reg_bound (FST x) k ∧ lookup n code2 = SOME (comp aw jump off k (FST x),SND x)) ∧
    domain code2 = domain code1 ∪ {0; 1; 2} -/
def code_rel {α : Type} (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (code1 : spt (prog × α)) (code2 : spt (prog × α)) : Prop :=
  (∀ (n : Nat) (x : prog × α),
      lookup n code1 = some x →
        reg_bound (Prod.fst x) k ∧ lookup n code2 = some (comp aw jump off k (Prod.fst x), Prod.snd x)) ∧
    domain code2 = UNION (domain code1) (INSERT 0 (INSERT 1 (INSERT 2 EMPTY)))

/- HOL4: (is_SOME_Word (SOME (Word w)) ⇔ T) ∧ (is_SOME_Word NONE ⇔ F) ∧ (is_SOME_Word (SOME (Loc v3 v4)) ⇔ F) -/
def is_SOME_Word {α : Type} : Option (word_loc α) → Prop
  | some (Word w) => True
  | none => False
  | some (Loc v3 v4) => False

/- HOL4: the_SOME_Word (SOME (Word w)) = w -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque the_SOME_Word_unspecified {α : Type} [Nonempty α] : Option (word_loc α) → word α
def the_SOME_Word {α : Type} [Nonempty α] : Option (word_loc α) → word α
  | some (Word w) => w
  | x1 => the_SOME_Word_unspecified x1

/- HOL4: ∀aw jump off k s1 s2.
    state_rel aw jump off k s1 s2 ⇔
    s1.use_stack ∧ s1.use_store ∧ ¬s2.use_stack ∧ ¬s2.use_store ∧ ¬s2.use_alloc ∧ ¬s1.use_alloc ∧ (s2.be ⇔ s1.be) ∧
    s2.gc_fun = s1.gc_fun ∧ s2.clock = s1.clock ∧ s2.ffi = s1.ffi ∧ s2.ffi_save_regs = s1.ffi_save_regs ∧
    s2.fp_regs = s1.fp_regs ∧ s2.code_buffer = s1.code_buffer ∧ s2.sh_mdomain = s1.sh_mdomain ∧
    s1.compile = (λc p. s2.compile c (MAP (prog_comp aw jump off k) p)) ∧
    s2.compile_oracle = (λn. (I ## MAP (prog_comp aw jump off k) ## I) (s1.compile_oracle n)) ∧
    (∀n i p md. MEM (i,p,md) (FST (SND (s1.compile_oracle n))) ⇒ reg_bound p k ∧ stack_num_stubs ≤ i + 1) ∧
    good_dimindex (:α) ∧ arch_width_bits aw = dimindex (:α) ∧ (∀n. n < k ⇒ FLOOKUP s2.regs n = FLOOKUP s1.regs n) ∧
    code_rel aw jump off k s1.code s2.code ∧ (∃md. lookup stack_err_lab s2.code = SOME (halt_inst 2,md)) ∧
    FLOOKUP s2.regs (k + 2) = FLOOKUP s1.store CurrHeap ∧ {k; k + 1; k + 2} ⊆ s2.ffi_save_regs ∧
    is_SOME_Word (FLOOKUP s1.store BitmapBase) ∧ s1.stack_space ≤ LENGTH s1.stack ∧
    (let
       bp = the_SOME_Word (FLOOKUP s1.store BitmapBase) ≪ shift (dimindex (:α));
       all_bitmaps = s1.bitmaps ++ s1.data_buffer.buffer
     in
       s1.data_buffer.position = bp + bytes_in_word * n2w (LENGTH s1.bitmaps) ∧
       case FLOOKUP s2.regs (k + 1) of
         NONE => F
       | SOME (Word base) =>
         dimindex (:α) DIV 8 * max_stack_alloc ≤ w2n base ∧
         w2n base + w2n bytes_in_word * LENGTH s1.stack < dimword (:α) ∧
         FLOOKUP s2.regs k = SOME (Word (base + bytes_in_word * n2w s1.stack_space)) ∧
         (memory s1.memory s1.mdomain * word_list bp (MAP Word all_bitmaps) *
          word_list_exists (bp + bytes_in_word * n2w (LENGTH all_bitmaps)) s1.data_buffer.space_left *
          word_store base s1.store * word_list base s1.stack) (fun2set (s2.memory,s2.mdomain))
       | SOME (Loc v6 v7) => F) -/
def state_rel {α γ ffi : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s1 : state α γ ffi) (s2 : state α γ ffi) : Prop :=
  state.use_stack s1 = true ∧
    state.use_store s1 = true ∧
      ¬state.use_stack s2 = true ∧
        ¬state.use_store s2 = true ∧
          ¬state.use_alloc s2 = true ∧
            ¬state.use_alloc s1 = true ∧
              (state.be s2 = true) = (state.be s1 = true) ∧
                state.gc_fun s2 = state.gc_fun s1 ∧
                  state.clock s2 = state.clock s1 ∧
                    state.ffi s2 = state.ffi s1 ∧
                      state.ffi_save_regs s2 = state.ffi_save_regs s1 ∧
                        state.fp_regs s2 = state.fp_regs s1 ∧
                          state.code_buffer s2 = state.code_buffer s1 ∧
                            state.sh_mdomain s2 = state.sh_mdomain s1 ∧
                              (state.compile s1 = fun c p => state.compile s2 c (MAP (prog_comp aw jump off k) p)) ∧
                                (state.compile_oracle s2 = fun n =>
                                    PAIR_MAP I (PAIR_MAP (MAP (prog_comp aw jump off k)) I)
                                      (state.compile_oracle s1 n)) ∧
                                  (∀ (n i : Nat) (p : prog) (md : metadata),
                                      MEM (i, p, md) (Prod.fst (Prod.snd (state.compile_oracle s1 n))) →
                                        reg_bound p k ∧ stack_num_stubs ≤ i + (1 : Nat)) ∧
                                    good_dimindex α ∧
                                      arch_width_bits aw = dimindex α ∧
                                        (∀ (n : Nat), n < k → FLOOKUP (state.regs s2) n = FLOOKUP (state.regs s1) n) ∧
                                          code_rel aw jump off k (state.code s1) (state.code s2) ∧
                                            (∃ md,
                                                lookup stack_err_lab (state.code s2) =
                                                  some (halt_inst (int_of_num 2), md)) ∧
                                              FLOOKUP (state.regs s2) (k + (2 : Nat)) =
                                                  FLOOKUP (state.store s1) CurrHeap ∧
                                                SUBSET
                                                    (INSERT k (INSERT (k + (1 : Nat)) (INSERT (k + (2 : Nat)) EMPTY)))
                                                    (state.ffi_save_regs s2) ∧
                                                  is_SOME_Word (FLOOKUP (state.store s1) BitmapBase) ∧
                                                    state.stack_space s1 ≤ LENGTH (state.stack s1) ∧
                                                      let bp :=
                                                        word_lsl (the_SOME_Word (FLOOKUP (state.store s1) BitmapBase))
                                                          (word_shift (dimindex α));
                                                      let all_bitmaps :=
                                                        APPEND (state.bitmaps s1)
                                                          (buffer.buffer (state.data_buffer s1));
                                                      buffer.position (state.data_buffer s1) =
                                                          word_add bp
                                                            (word_mul bytes_in_word (n2w (LENGTH (state.bitmaps s1)))) ∧
                                                        match FLOOKUP (state.regs s2) (k + (1 : Nat)) with
                                                        | none => False
                                                        | some v1 =>
                                                          match v1 with
                                                          | .Word base =>
                                                            dimindex α / (8 : Nat) * max_stack_alloc ≤ w2n base ∧
                                                              w2n base +
                                                                    w2n (bytes_in_word : word α) *
                                                                      LENGTH (state.stack s1) <
                                                                  dimword α ∧
                                                                FLOOKUP (state.regs s2) k =
                                                                    some
                                                                      (Word
                                                                        (word_add base
                                                                          (word_mul bytes_in_word
                                                                            (n2w (state.stack_space s1))))) ∧
                                                                  STAR
                                                                    (STAR
                                                                      (STAR
                                                                        (STAR
                                                                          (memory (state.memory s1) (state.mdomain s1))
                                                                          (word_list bp (MAP Word all_bitmaps)))
                                                                        (word_list_exists
                                                                          (word_add bp
                                                                            (word_mul bytes_in_word
                                                                              (n2w (LENGTH all_bitmaps))))
                                                                          (buffer.space_left (state.data_buffer s1))))
                                                                      (word_store base (state.store s1)))
                                                                    (word_list base (state.stack s1))
                                                                    (fun2set (state.memory s2, state.mdomain s2))
                                                          | .Loc _ _ => False

/- HOL4: (∀regs w. mem_val regs (INL w) = Word (i2w w)) ∧ ∀regs n. mem_val regs (INR n) = regs⟨n⟩ -/
def mem_val {α : Type} : fmap Nat (word_loc α) → Int ⊕ Nat → word_loc α
  | regs, Sum.inl w => Word (i2w w)
  | regs, Sum.inr n => FAPPLY regs n

/- HOL4: (∀a m. read_mem a m 0 = []) ∧ ∀a m n. read_mem a m (SUC n) = m a::read_mem (a + bytes_in_word) m n -/
def read_mem {α β : Type} : word β → (word β → α) → Nat → List α
  | a, m, 0 => []
  | a, m, Nat.succ n => m a :: read_mem (word_add a bytes_in_word) m n

/- HOL4: (∀a. addresses a 0 = ∅) ∧ ∀a n. addresses a (SUC n) = a INSERT addresses (a + bytes_in_word) n -/
def addresses {α : Type} : word α → Nat → word α → Prop
  | a, 0 => EMPTY
  | a, Nat.succ n => INSERT a (addresses (word_add a bytes_in_word) n)

/- HOL4: ∀aw gen_gc jump off k code bitmaps data_sp coracle s.
    init_reduce aw gen_gc jump off k code bitmaps data_sp coracle s =
    (let
       heap_ptr = theWord s.regs⟨k + 2⟩;
       bitmap_ptr = theWord s.regs⟨3⟩ ≪ shift (dimindex (:α));
       stack_ptr = theWord s.regs⟨k⟩;
       base_ptr = theWord s.regs⟨k + 1⟩;
       heap_sp = w2n (base_ptr − heap_ptr) DIV (dimindex (:α) DIV 8) − LENGTH store_list;
       stack_sp = w2n (stack_ptr − base_ptr) DIV (dimindex (:α) DIV 8)
     in
       s with
       <|use_stack := T; use_store := T; use_alloc := F; mdomain := addresses heap_ptr heap_sp; bitmaps := bitmaps;
         code := code; compile := (λc p. s.compile c (MAP (prog_comp aw jump off k) p)); compile_oracle := coracle;
         data_buffer :=
           <|buffer := []; position := bitmap_ptr + bytes_in_word * n2w (LENGTH bitmaps); space_left := data_sp|>;
         stack_space := stack_sp; stack := read_mem base_ptr s.memory (stack_sp + 1);
         store :=
           FEMPTY |++
           MAP (λn. case store_init gen_gc k n of INL w => (n,Word (i2w w)) | INR i => (n,s.regs⟨i⟩))
             (CurrHeap::store_list)|>) -/
def init_reduce {α γ ffi : Type} (aw : arch_width) (gen_gc : Prop) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → γ × List (Nat × prog × metadata) × List (word α)) (s : state α γ ffi) : state α γ ffi :=
  let heap_ptr := theWord (FAPPLY (state.regs s) (k + 2));
  let bitmap_ptr := word_lsl (theWord (FAPPLY (state.regs s) 3)) (word_shift (dimindex α));
  let stack_ptr := theWord (FAPPLY (state.regs s) k);
  let base_ptr := theWord (FAPPLY (state.regs s) (k + 1));
  let heap_sp := w2n (word_sub base_ptr heap_ptr) / (dimindex α / 8) - LENGTH store_list;
  let stack_sp := w2n (word_sub stack_ptr base_ptr) / (dimindex α / 8);
  { s with
    store :=
      FUPDATE_LIST FEMPTY
        (MAP
          (fun n =>
            match store_init gen_gc k n with
            | .inl w => (n, Word (i2w w))
            | .inr i => (n, FAPPLY (state.regs s) i))
          (CurrHeap :: store_list)),
    stack := read_mem base_ptr (state.memory s) (stack_sp + 1), stack_space := stack_sp,
    mdomain := addresses heap_ptr heap_sp, bitmaps := bitmaps,
    compile := fun c p => state.compile s c (MAP (prog_comp aw jump off k) p), compile_oracle := coracle,
    data_buffer :=
      {
        position := word_add bitmap_ptr (word_mul bytes_in_word (n2w (LENGTH bitmaps))), buffer := [],
        space_left := data_sp : buffer α α },
    use_stack := decide (K True (state.use_stack s = true)), use_store := decide (K True (state.use_store s = true)),
    use_alloc := decide (K False (state.use_alloc s = true)), code := code }

/- HOL4: ∀t stack_lim heap_lim.
    stack_heap_limit_ok t (stack_lim,heap_lim) ⇔
    FLOOKUP t.store HeapLength = SOME (Word (n2w heap_lim * bytes_in_word)) ∧
    heap_lim * (dimindex (:α) DIV 8) < dimword (:α) ∧ stack_lim = LENGTH t.stack -/
def stack_heap_limit_ok {α β γ : Type} : state α β γ → Nat × Nat → Prop
  | t, (stack_lim, heap_lim) =>
    FLOOKUP (state.store t) HeapLength = some (Word (word_mul (n2w heap_lim) bytes_in_word)) ∧
      heap_lim * (dimindex α / 8) < dimword α ∧ stack_lim = LENGTH (state.stack t)

/- HOL4: ∀gen_gc max_heap data_sp stack_heap_lim s.
    init_prop gen_gc max_heap data_sp stack_heap_lim s ⇔
    ∃curr other bitmap_base len.
      FLOOKUP s.store CurrHeap = SOME (Word curr) ∧ FLOOKUP s.store NextFree = SOME (Word curr) ∧
      FLOOKUP s.store TriggerGC = SOME (Word (if gen_gc then curr else other)) ∧
      FLOOKUP s.store EndOfHeap = SOME (Word other) ∧ FLOOKUP s.store OtherHeap = SOME (Word other) ∧
      FLOOKUP s.store BitmapBase = SOME (Word bitmap_base) ∧
      FLOOKUP s.store HeapLength = SOME (Word (n2w len * bytes_in_word)) ∧ FLOOKUP s.store ProgStart = SOME (Word 0w) ∧
      FLOOKUP s.store AllocSize = SOME (Word 0w) ∧ FLOOKUP s.store Globals = SOME (Word 0w) ∧
      FLOOKUP s.store GlobReal = SOME (Word curr) ∧ FLOOKUP s.store Handler = SOME (Word 0w) ∧
      FLOOKUP s.store GenStart = SOME (Word 0w) ∧ FLOOKUP s.store CodeBuffer = SOME (Word s.code_buffer.position) ∧
      FLOOKUP s.store CodeBufferEnd = SOME (Word (s.code_buffer.position + n2w s.code_buffer.space_left)) ∧
      FLOOKUP s.store BitmapBuffer = SOME (Word s.data_buffer.position) ∧
      FLOOKUP s.store BitmapBufferEnd =
      SOME (Word (s.data_buffer.position + bytes_in_word * n2w s.data_buffer.space_left)) ∧
      stack_heap_limit_ok s stack_heap_lim ∧ s.code_buffer.buffer = [] ∧ s.data_buffer.buffer = [] ∧ s.use_stack ∧
      s.use_store ∧ FLOOKUP s.regs 0 = SOME (Loc 1 0) ∧ LENGTH s.bitmaps + data_sp + 1 < dimword (:α) ∧
      LENGTH s.stack < dimword (:α) ∧ other = curr + bytes_in_word * n2w len ∧ byte_aligned curr ∧
      LAST s.stack = Word 0w ∧ LENGTH s.stack = SUC s.stack_space ∧
      LENGTH s.stack * (dimindex (:α) DIV 8) < dimword (:α) ∧ len + len ≤ max_heap ∧
      (word_list_exists curr len * word_list_exists other len) (fun2set (s.memory,s.mdomain)) -/
def init_prop {α γ ffi : Type} (gen_gc : Prop) (max_heap : Nat) (data_sp : Nat) (stack_heap_lim : Nat × Nat) (s : state α γ ffi) : Prop :=
  ∃ curr other bitmap_base len,
    FLOOKUP (state.store s) CurrHeap = some (Word curr) ∧
      FLOOKUP (state.store s) NextFree = some (Word curr) ∧
        FLOOKUP (state.store s) TriggerGC = some (Word (if gen_gc then curr else other)) ∧
          FLOOKUP (state.store s) EndOfHeap = some (Word other) ∧
            FLOOKUP (state.store s) OtherHeap = some (Word other) ∧
              FLOOKUP (state.store s) BitmapBase = some (Word bitmap_base) ∧
                FLOOKUP (state.store s) HeapLength = some (Word (word_mul (n2w len) bytes_in_word)) ∧
                  FLOOKUP (state.store s) ProgStart = some (Word (n2w 0)) ∧
                    FLOOKUP (state.store s) AllocSize = some (Word (n2w 0)) ∧
                      FLOOKUP (state.store s) Globals = some (Word (n2w 0)) ∧
                        FLOOKUP (state.store s) GlobReal = some (Word curr) ∧
                          FLOOKUP (state.store s) Handler = some (Word (n2w 0)) ∧
                            FLOOKUP (state.store s) GenStart = some (Word (n2w 0)) ∧
                              FLOOKUP (state.store s) CodeBuffer = some (Word (buffer.position (state.code_buffer s))) ∧
                                FLOOKUP (state.store s) CodeBufferEnd =
                                    some
                                      (Word
                                        (word_add (buffer.position (state.code_buffer s))
                                          (n2w (buffer.space_left (state.code_buffer s))))) ∧
                                  FLOOKUP (state.store s) BitmapBuffer =
                                      some (Word (buffer.position (state.data_buffer s))) ∧
                                    FLOOKUP (state.store s) BitmapBufferEnd =
                                        some
                                          (Word
                                            (word_add (buffer.position (state.data_buffer s))
                                              (word_mul bytes_in_word
                                                (n2w (buffer.space_left (state.data_buffer s)))))) ∧
                                      stack_heap_limit_ok s stack_heap_lim ∧
                                        buffer.buffer (state.code_buffer s) = [] ∧
                                          buffer.buffer (state.data_buffer s) = [] ∧
                                            state.use_stack s = true ∧
                                              state.use_store s = true ∧
                                                FLOOKUP (state.regs s) 0 = some (Loc 1 0) ∧
                                                  LENGTH (state.bitmaps s) + data_sp + 1 < dimword α ∧
                                                    LENGTH (state.stack s) < dimword α ∧
                                                      other = word_add curr (word_mul bytes_in_word (n2w len)) ∧
                                                        byte_aligned curr ∧
                                                          LAST (state.stack s) = Word (n2w 0) ∧
                                                            LENGTH (state.stack s) = Nat.succ (state.stack_space s) ∧
                                                              LENGTH (state.stack s) * (dimindex α / 8) < dimword α ∧
                                                                len + len ≤ max_heap ∧
                                                                  STAR (word_list_exists curr len)
                                                                    (word_list_exists other len)
                                                                    (fun2set (state.memory s, state.mdomain s))

/- HOL4: ∀aw k bitmaps data_sp s.
    init_code_pre aw k bitmaps data_sp s ⇔
    ∃ptr2 ptr3 ptr4 bitmap_ptr.
      good_dimindex (:α) ∧ arch_width_bits aw = dimindex (:α) ∧ 8 ≤ k ∧ 1 ∈ domain s.code ∧
      {k; k + 1; k + 2} ⊆ s.ffi_save_regs ∧ ¬s.use_stack ∧ ¬s.use_store ∧ ¬s.use_alloc ∧
      FLOOKUP s.regs 2 = SOME (Word ptr2) ∧ FLOOKUP s.regs 3 = SOME (Word ptr3) ∧ FLOOKUP s.regs 4 = SOME (Word ptr4) ∧
      s.memory ptr2 = Word bitmap_ptr ∧
      s.memory (ptr2 + bytes_in_word) = Word (bitmap_ptr + bytes_in_word * n2w (LENGTH bitmaps)) ∧
      s.memory (ptr2 + 2w * bytes_in_word) =
      Word (bitmap_ptr + bytes_in_word * n2w (LENGTH bitmaps) + bytes_in_word * n2w data_sp) ∧
      s.memory (ptr2 + 3w * bytes_in_word) = Word s.code_buffer.position ∧
      s.memory (ptr2 + 4w * bytes_in_word) = Word (s.code_buffer.position + n2w s.code_buffer.space_left) ∧
      ptr2 ≤₊ ptr4 ∧ 1024w * bytes_in_word ≤₊ ptr4 − ptr2 ∧ byte_aligned ptr2 ∧ byte_aligned ptr4 ∧
      byte_aligned bitmap_ptr ∧ s.code_buffer.buffer = [] ∧
      (word_list bitmap_ptr (MAP Word bitmaps) *
       word_list_exists (bitmap_ptr + bytes_in_word * n2w (LENGTH bitmaps)) data_sp *
       word_list_exists ptr2 (w2n (ptr4 − ptr2) DIV w2n bytes_in_word)) (fun2set (s.memory,s.mdomain)) -/
def init_code_pre {α β γ : Type} (aw : arch_width) (k : Nat) (bitmaps : List (word α)) (data_sp : Nat) (s : state α β γ) : Prop :=
  ∃ ptr2 ptr3 ptr4 bitmap_ptr,
    good_dimindex α ∧
      arch_width_bits aw = dimindex α ∧
        8 ≤ k ∧
          IN 1 (domain (state.code s)) ∧
            SUBSET (INSERT k (INSERT (k + (1 : Nat)) (INSERT (k + (2 : Nat)) EMPTY))) (state.ffi_save_regs s) ∧
              ¬state.use_stack s = true ∧
                ¬state.use_store s = true ∧
                  ¬state.use_alloc s = true ∧
                    FLOOKUP (state.regs s) 2 = some (Word ptr2) ∧
                      FLOOKUP (state.regs s) 3 = some (Word ptr3) ∧
                        FLOOKUP (state.regs s) 4 = some (Word ptr4) ∧
                          state.memory s ptr2 = Word bitmap_ptr ∧
                            state.memory s (word_add ptr2 bytes_in_word) =
                                Word (word_add bitmap_ptr (word_mul bytes_in_word (n2w (LENGTH bitmaps)))) ∧
                              state.memory s (word_add ptr2 (word_mul (n2w 2) bytes_in_word)) =
                                  Word
                                    (word_add (word_add bitmap_ptr (word_mul bytes_in_word (n2w (LENGTH bitmaps))))
                                      (word_mul bytes_in_word (n2w data_sp))) ∧
                                state.memory s (word_add ptr2 (word_mul (n2w 3) bytes_in_word)) =
                                    Word (buffer.position (state.code_buffer s)) ∧
                                  state.memory s (word_add ptr2 (word_mul (n2w 4) bytes_in_word)) =
                                      Word
                                        (word_add (buffer.position (state.code_buffer s))
                                          (n2w (buffer.space_left (state.code_buffer s)))) ∧
                                    word_ls ptr2 ptr4 ∧
                                      word_ls (word_mul (n2w 1024) bytes_in_word) (word_sub ptr4 ptr2) ∧
                                        byte_aligned ptr2 ∧
                                          byte_aligned ptr4 ∧
                                            byte_aligned bitmap_ptr ∧
                                              buffer.buffer (state.code_buffer s) = [] ∧
                                                (STAR
                                                      (STAR (word_list bitmap_ptr (MAP Word bitmaps))
                                                        (word_list_exists
                                                          (word_add bitmap_ptr
                                                            (word_mul bytes_in_word (n2w (LENGTH bitmaps))))
                                                          data_sp))
                                                      (word_list_exists ptr2
                                                        (w2n (word_sub ptr4 ptr2) / w2n (bytes_in_word : word α))) :
                                                    HOL.set (HOL.set (word α × word_loc α)))
                                                  (fun2set (state.memory s, state.mdomain s))

/- HOL4: ∀h2 h3 h4. get_stack_heap_limit'' h2 h3 h4 = (h4 − h3 − LENGTH store_list,(h3 − h2) DIV 2) -/
def get_stack_heap_limit'' (h2 : Nat) (h3 : Nat) (h4 : Nat) : Nat × Nat :=
  (h4 - h3 - LENGTH store_list, (h3 - h2) / 2)

/- HOL4: ∀max_heap p2 p3 p4.
    get_stack_heap_limit' max_heap p2 p3 p4 =
    (let
       ptr2 = w2n p2;
       ptr3 = w2n p3;
       ptr4 = w2n p4;
       d = dimindex (:α) DIV 8;
       max_heap_w = if max_heap * w2n bytes_in_word < dimword (:α) then bytes_in_word * n2w max_heap else -1w;
       reg3 =
         n2w ptr2 +
         (-1w * n2w ptr2 + if max_heap_w <₊ -1w * n2w ptr2 + n2w ptr3 then max_heap_w + n2w ptr2 else n2w ptr3) ⋙
         (shift (dimindex (:α)) + 1) ≪ (shift (dimindex (:α)) + 1)
     in
       get_stack_heap_limit'' (ptr2 DIV d) (w2n reg3 DIV d) (ptr4 DIV d)) -/
def get_stack_heap_limit' {α β γ : Type} (max_heap : Nat) (p2 : word β) (p3 : word γ) (p4 : word α) : Nat × Nat :=
  let ptr2 := w2n p2;
  let ptr3 := w2n p3;
  let ptr4 := w2n p4;
  let d := dimindex α / (8 : Nat);
  let max_heap_w :=
    (if max_heap * w2n (bytes_in_word : word α) < dimword α then word_mul bytes_in_word (n2w max_heap)
      else word_2comp (n2w 1) :
      word α);
  let reg3 :=
    word_add (n2w ptr2)
      (word_lsl
        (word_lsr
          (word_add (word_mul (word_2comp (n2w 1)) (n2w ptr2))
            (if word_lo max_heap_w (word_add (word_mul (word_2comp (n2w 1)) (n2w ptr2)) (n2w ptr3)) then
              word_add max_heap_w (n2w ptr2)
            else n2w ptr3))
          (word_shift (dimindex α) + (1 : Nat)))
        (word_shift (dimindex α) + (1 : Nat)));
  get_stack_heap_limit'' (ptr2 / d) (w2n reg3 / d) (ptr4 / d)

/- HOL4: ∀max_heap ptr2 ptr3 ptr4.
    get_stack_heap_limit max_heap (ptr2,ptr3,ptr4) =
    (let
       middle = ptr2 + (-1w * ptr2 + ptr4) ⋙ (shift (dimindex (:α)) + 1) ≪ shift (dimindex (:α));
       adj_ptr2 = ptr2 + bytes_in_word * n2w max_stack_alloc;
       adj_ptr4 = ptr4 − bytes_in_word * n2w max_stack_alloc;
       adj_ptr3 = if adj_ptr2 ≤₊ ptr3 ∧ ptr3 ≤₊ adj_ptr4 then ptr3 else middle
     in
       get_stack_heap_limit' max_heap ptr2 adj_ptr3 ptr4) -/
def get_stack_heap_limit {α : Type} : Nat → word α × word α × word α → Nat × Nat
  | max_heap, (ptr2, ptr3, ptr4) =>
    let middle :=
      word_add ptr2
        (word_lsl (word_lsr (word_add (word_mul (word_2comp (n2w 1)) ptr2) ptr4) (word_shift (dimindex α) + 1))
          (word_shift (dimindex α)));
    let adj_ptr2 := word_add ptr2 (word_mul bytes_in_word (n2w max_stack_alloc));
    let adj_ptr4 := word_sub ptr4 (word_mul bytes_in_word (n2w max_stack_alloc));
    let adj_ptr3 := if word_ls adj_ptr2 ptr3 ∧ word_ls ptr3 adj_ptr4 then ptr3 else middle;
    get_stack_heap_limit' max_heap ptr2 adj_ptr3 ptr4

/- HOL4: ∀s. read_pointers s =
      (theWord (THE (FLOOKUP s.regs 2)),theWord (THE (FLOOKUP s.regs 3)),theWord (THE (FLOOKUP s.regs 4))) -/
def read_pointers {α β γ : Type} (s : state α β γ) : word α × word α × word α :=
  (theWord (THE (FLOOKUP (state.regs s) 2)), theWord (THE (FLOOKUP (state.regs s) 3)),
    theWord (THE (FLOOKUP (state.regs s) 4)))

/- HOL4: ∀aw gen_gc max_heap bitmaps data_sp coracle jump off k code s.
    make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code s =
    case evaluate (init_code aw gen_gc max_heap k,s) of
      (NONE,t) =>
        if
          init_prop gen_gc max_heap data_sp (get_stack_heap_limit max_heap (read_pointers s))
            (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t)
        then
          SOME (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t)
        else NONE
    | (SOME v2,t) => NONE -/
def make_init_opt {α γ ffi : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → γ × List (Nat × prog × metadata) × List (word α)) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (s : state α γ ffi) : Option (state α γ ffi) :=
  match evaluate (init_code aw gen_gc max_heap k, s) with
  | (v, t) =>
    match v with
    | none =>
      if
          init_prop gen_gc max_heap data_sp (get_stack_heap_limit max_heap (read_pointers s))
            (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t) then
        some (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t)
      else none
    | some _ => none

/- HOL4: ∀aw gen_gc max_heap bitmaps data_sp k start s.
    init_pre aw gen_gc max_heap bitmaps data_sp k start s ⇔
    (∃md. lookup 0 s.code = SOME (Seq (init_code aw gen_gc max_heap k) (Call NONE (INL start) NONE),md)) ∧
    init_code_pre aw k bitmaps data_sp s ∧ max_stack_alloc ≤ max_heap -/
def init_pre {α β γ : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (k : Nat) (start : Nat) (s : state α β γ) : Prop :=
  (∃ md,
      lookup 0 (state.code s) =
        some (stackLang.Seq (init_code aw gen_gc max_heap k) (Call none (Sum.inl start) none), md)) ∧
    init_code_pre aw k bitmaps data_sp s ∧ max_stack_alloc ≤ max_heap

/- HOL4: ∀aw gen_gc max_heap bitmaps data_sp coracle jump off k code s.
    make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s =
    case make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code s of
      NONE =>
        s with
        <|regs := FEMPTY⟨0 ↦ Loc 1 0⟩; fp_regs := FEMPTY; mdomain := ∅; bitmaps := [4w]; use_stack := T; use_store := T;
          use_alloc := F; stack := [Word 0w]; stack_space := 0;
          compile := (λc p. s.compile c (MAP (prog_comp aw jump off k) p)); compile_oracle := coracle;
          data_buffer := <|buffer := []; position := 0w; space_left := 0|>;
          code_buffer := <|buffer := []; position := 0w; space_left := 0|>; code := code;
          store := FEMPTY |++ MAP (λx. (x,Word 0w)) (CurrHeap::store_list)|>
    | SOME t => t -/
def make_init_any {α β γ : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (s : state α β γ) : state α β γ :=
  match make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code s with
  | none =>
    { s with
      regs := FUPDATE FEMPTY (0, Loc 1 0), fp_regs := FEMPTY,
      store := FUPDATE_LIST FEMPTY (MAP (fun x => (x, Word (n2w 0))) (CurrHeap :: store_list)), stack := [Word (n2w 0)],
      stack_space := 0, mdomain := EMPTY, bitmaps := [n2w 4],
      compile := fun c p => state.compile s c (MAP (prog_comp aw jump off k) p), compile_oracle := coracle,
      code_buffer := { position := n2w 0, buffer := [], space_left := 0 : buffer α (Fin 8) },
      data_buffer := { position := n2w 0, buffer := [], space_left := 0 : buffer α α },
      use_stack := decide (K True (state.use_stack s = true)), use_store := decide (K True (state.use_store s = true)),
      use_alloc := decide (K False (state.use_alloc s = true)), code := code }
  | some t => t

/- HOL4: ∀aw jump off gen_gc max_heap k start coracle code s2.
    discharge_these aw jump off gen_gc max_heap k start coracle code s2 ⇔
    arch_width_bits aw = dimindex (:α) ∧ EVERY (λ(n,p,md). reg_bound p k ∧ stack_num_stubs ≤ n + 1) code ∧
    (∀n i p md. MEM (i,p,md) (FST (SND (coracle n))) ⇒ reg_bound p k ∧ stack_num_stubs ≤ i + 1) ∧
    s2.compile_oracle = (I ## MAP (prog_comp aw jump off k) ## I) ∘ coracle ∧
    s2.code = fromAList (compile aw jump off gen_gc max_heap k start code) ∧ 8 ≤ k ∧ 1 ∈ domain s2.code ∧
    {k; k + 1; k + 2} ⊆ s2.ffi_save_regs ∧ ¬s2.use_stack ∧ ¬s2.use_store ∧ ¬s2.use_alloc ∧ max_stack_alloc ≤ max_heap -/
def discharge_these {α γ ffi : Type} (aw : arch_width) (jump : Prop) (off : Int × Int) (gen_gc : Prop) (max_heap : Nat) (k : Nat) (start : Nat) (coracle : Nat → γ × List (Nat × prog × metadata) × List (word α)) (code : List (Nat × prog × metadata)) (s2 : state α γ ffi) : Prop :=
  arch_width_bits aw = dimindex α ∧
    EVERY (fun (n, (p, _)) => reg_bound p k ∧ stack_num_stubs ≤ n + 1) code ∧
      (∀ (n i : Nat) (p : prog) (md : metadata),
          MEM (i, p, md) (Prod.fst (Prod.snd (coracle n))) → reg_bound p k ∧ stack_num_stubs ≤ i + 1) ∧
        state.compile_oracle s2 = PAIR_MAP I (PAIR_MAP (MAP (prog_comp aw jump off k)) I) ∘ coracle ∧
          state.code s2 = fromAList (compile aw jump off gen_gc max_heap k start code) ∧
            8 ≤ k ∧
              IN 1 (domain (state.code s2)) ∧
                SUBSET (INSERT k (INSERT (k + 1) (INSERT (k + 2) EMPTY))) (state.ffi_save_regs s2) ∧
                  ¬state.use_stack s2 = true ∧
                    ¬state.use_store s2 = true ∧ ¬state.use_alloc s2 = true ∧ max_stack_alloc ≤ max_heap

/- HOL4: ∀s bitmaps data_sp.
    propagate_these s bitmaps data_sp ⇔
    good_dimindex (:α) ∧
    ∃ptr2 ptr3 ptr4 bitmap_ptr.
      FLOOKUP s.regs 2 = SOME (Word ptr2) ∧ FLOOKUP s.regs 3 = SOME (Word ptr3) ∧ FLOOKUP s.regs 4 = SOME (Word ptr4) ∧
      s.memory ptr2 = Word bitmap_ptr ∧
      s.memory (ptr2 + bytes_in_word) = Word (bitmap_ptr + bytes_in_word * n2w (LENGTH bitmaps)) ∧
      s.memory (ptr2 + 2w * bytes_in_word) =
      Word (bitmap_ptr + bytes_in_word * n2w (LENGTH bitmaps) + bytes_in_word * n2w data_sp) ∧
      s.memory (ptr2 + 3w * bytes_in_word) = Word s.code_buffer.position ∧
      s.memory (ptr2 + 4w * bytes_in_word) = Word (s.code_buffer.position + n2w s.code_buffer.space_left) ∧
      s.code_buffer.buffer = [] ∧ ptr2 ≤₊ ptr4 ∧ byte_aligned ptr2 ∧ byte_aligned ptr4 ∧ byte_aligned bitmap_ptr ∧
      1024w * bytes_in_word ≤₊ ptr4 − ptr2 ∧
      (word_list bitmap_ptr (MAP Word bitmaps) *
       word_list_exists (bitmap_ptr + bytes_in_word * n2w (LENGTH bitmaps)) data_sp *
       word_list_exists ptr2 (w2n (-1w * ptr2 + ptr4) DIV w2n bytes_in_word)) (fun2set (s.memory,s.mdomain)) -/
def propagate_these {α β γ : Type} (s : state α β γ) (bitmaps : List (word α)) (data_sp : Nat) : Prop :=
  good_dimindex α ∧
    ∃ ptr2 ptr3 ptr4 bitmap_ptr,
      FLOOKUP (state.regs s) 2 = some (Word ptr2) ∧
        FLOOKUP (state.regs s) 3 = some (Word ptr3) ∧
          FLOOKUP (state.regs s) 4 = some (Word ptr4) ∧
            state.memory s ptr2 = Word bitmap_ptr ∧
              state.memory s (word_add ptr2 bytes_in_word) =
                  Word (word_add bitmap_ptr (word_mul bytes_in_word (n2w (LENGTH bitmaps)))) ∧
                state.memory s (word_add ptr2 (word_mul (n2w 2) bytes_in_word)) =
                    Word
                      (word_add (word_add bitmap_ptr (word_mul bytes_in_word (n2w (LENGTH bitmaps))))
                        (word_mul bytes_in_word (n2w data_sp))) ∧
                  state.memory s (word_add ptr2 (word_mul (n2w 3) bytes_in_word)) =
                      Word (buffer.position (state.code_buffer s)) ∧
                    state.memory s (word_add ptr2 (word_mul (n2w 4) bytes_in_word)) =
                        Word
                          (word_add (buffer.position (state.code_buffer s))
                            (n2w (buffer.space_left (state.code_buffer s)))) ∧
                      buffer.buffer (state.code_buffer s) = [] ∧
                        word_ls ptr2 ptr4 ∧
                          byte_aligned ptr2 ∧
                            byte_aligned ptr4 ∧
                              byte_aligned bitmap_ptr ∧
                                word_ls (word_mul (n2w 1024) bytes_in_word) (word_sub ptr4 ptr2) ∧
                                  (STAR
                                        (STAR (word_list bitmap_ptr (MAP Word bitmaps))
                                          (word_list_exists
                                            (word_add bitmap_ptr (word_mul bytes_in_word (n2w (LENGTH bitmaps))))
                                            data_sp))
                                        (word_list_exists ptr2
                                          (w2n (word_add (word_mul (word_2comp (n2w 1)) ptr2) ptr4) /
                                            w2n (bytes_in_word : word α))) :
                                      HOL.set (HOL.set (word α × word_loc α)))
                                    (fun2set (state.memory s, state.mdomain s))

end stack_removeProof

namespace stack_removeProof
open HOL
open asm (arch_bytes arch_shift arch_width arch_width_bits arch_wordsize architecture asm_config binop cmp int_offset_ok)
open backend_common (metadata stack_num_stubs word_shift)
open ffi (FFI_return Fail behaviour call_FFI ffi_result ffi_state ffiname final_event)
open misc (good_dimindex read_bytearray word_list word_list_exists)
open set_sep (SEP_EXISTS STAR emp fun2set one)
open sptree (fromAList lookup)
open stackLang (BitmapBase CurrHeap StackAlloc StackFree prog store_name)
open stackProps (call_args clock_neutral extract_labels reg_bound reg_bound_exp reg_bound_inst reg_name stack_asm_name stack_asm_remove)
open stackSem (copy_words copy_words_for_pattern dec_clock empty_env evaluate find_code get_fp_var get_labels get_var loc_check mem_load mem_store result semantics set_fp_var set_var state word_exp)
open stack_remove (comp compile copy_each copy_loop downshift halt_inst init_code max_stack_alloc prog_comp single_stack_alloc single_stack_free stack_alloc stack_err_lab stack_free store_list store_list_code store_offset upshift word_offset)
open wordLang (exp)
open wordSem (Word buffer code_buffer_install mem_load_32 mem_load_byte_aux mem_store_32 mem_store_byte_aux word_loc write_bytearray)

/- HOL4: word_list_exists a 0 = emp ∧
  word_list_exists a (SUC n) = SEP_EXISTS w. one (a,w) * word_list_exists (a + bytes_in_word) n -/
theorem word_list_exists_thm {α β γ : Type} (a : word α) (n : Nat) :
    (word_list_exists a 0 : HOL.set (HOL.set (word α × β))) = emp ∧
      (word_list_exists a (Nat.succ n) : HOL.set (HOL.set (word α × γ))) =
        SEP_EXISTS fun w => STAR (one (a, w)) (word_list_exists (word_add a bytes_in_word) n) := by
  constructor
  · funext s
    apply propext
    rw [Aux.M20PartG.exists_word_list]
    constructor
    · rintro ⟨xs, hn, hs⟩
      have : xs = [] := List.length_eq_zero_iff.mp hn
      simpa [this, word_list] using hs
    · intro hs
      exact ⟨[], rfl, hs⟩
  · funext s
    apply propext
    rw [Aux.M20PartG.exists_word_list]
    constructor
    · rintro ⟨xs, hn, hs⟩
      cases xs with
      | nil => simp at hn
      | cons w xs =>
        rcases hs with ⟨u, v, hsplit, hw, hxs⟩
        exact ⟨w, u, v, hsplit, hw,
          (Aux.M20PartG.exists_word_list _ _ _).mpr ⟨xs, Nat.succ.inj hn, hxs⟩⟩
    · rintro ⟨w, u, v, hsplit, hw, hxs⟩
      rcases (Aux.M20PartG.exists_word_list _ _ _).mp hxs with ⟨xs, hn, hs⟩
      exact ⟨w :: xs, congrArg Nat.succ hn, u, v, hsplit, hw, hs⟩

/- HOL4: ∀m n a. word_list_exists a (m + n) = word_list_exists a m * word_list_exists (a + bytes_in_word * n2w m) n -/
theorem word_list_exists_ADD {α β : Type} (m : Nat) (n : Nat) (a : word α) :
    (word_list_exists a (m + n) : HOL.set (HOL.set (word α × β))) =
      STAR (word_list_exists a m) (word_list_exists (word_add a (word_mul bytes_in_word (n2w m))) n) := by
  induction m generalizing a with
  | zero =>
    rw [Nat.zero_add, (word_list_exists_thm (β := β) (γ := β) a n).1]
    simp [Aux.M20PartG.emp_star]
  | succ m ih =>
    simp only [Nat.succ_add, (word_list_exists_thm (β := β) (γ := β) a (m + n)).2,
      (word_list_exists_thm (β := β) (γ := β) a m).2]
    rw [ih]
    funext s
    apply propext
    change (∃ w, STAR (one (a, w)) _ s) ↔ _
    constructor
    · rintro ⟨w, hs⟩
      rw [← Aux.M20PartG.star_assoc, Aux.M20PartG.address_succ] at hs
      rcases hs with ⟨u, v, hsplit, hw, hv⟩
      exact ⟨u, v, hsplit, ⟨w, hw⟩, hv⟩
    · rintro ⟨u, v, hsplit, ⟨w, hw⟩, hv⟩
      refine ⟨w, ?_⟩
      rw [← Aux.M20PartG.star_assoc, Aux.M20PartG.address_succ]
      exact ⟨u, v, hsplit, hw, hv⟩

/- HOL4: ∀xs ys a. word_list a (xs ++ ys) = word_list a xs * word_list (a + bytes_in_word * n2w (LENGTH xs)) ys -/
theorem word_list_APPEND {α β : Type} (xs : List α) (ys : List α) (a : word β) :
    word_list a (APPEND xs ys) =
      STAR (word_list a xs) (word_list (word_add a (word_mul bytes_in_word (n2w (LENGTH xs)))) ys) := by
  induction xs generalizing a with
  | nil => simp [APPEND, word_list, LENGTH, Aux.M20PartG.emp_star]
  | cons x xs ih =>
    simp only [APPEND, List.cons_append, word_list, LENGTH, List.length_cons]
    rw [Aux.M20PartG.star_assoc, ih, Aux.M20PartG.address_succ]

/- HOL4: ∀xs n. n < LENGTH xs ⇒ ∃ys zs. xs = ys ++ zs ∧ LENGTH ys = n -/
theorem LESS_LENGTH_IMP_APPEND {α : Type} (xs : List α) (n : Nat) :
    n < LENGTH xs → ∃ ys zs, xs = APPEND ys zs ∧ LENGTH ys = n := by
  intro h
  exact ⟨xs.take n, xs.drop n, (List.take_append_drop n xs).symm,
    List.length_take_of_le (Nat.le_of_lt h)⟩

/- HOL4: call_FFI s i conf xs = FFI_return n ys ⇒ LENGTH ys = LENGTH xs -/
theorem call_FFI_LENGTH {α : Type} (s : ffi_state α) (i : ffiname) (conf : List (word (Fin 8))) (xs : List (word (Fin 8))) (n : ffi_state α) (ys : List (word (Fin 8))) :
    call_FFI s i conf xs = FFI_return n ys → LENGTH ys = LENGTH xs := by
  unfold call_FFI
  split
  · split
    · split <;> intro h <;> cases h
      assumption
    · intro h; cases h
  · intro h; cases h; rfl

/- HOL4: ∀x. x with clock := x.clock = x -/
theorem with_same_clock {α γ ffi : Type} (x : state α γ ffi) : { x with clock := state.clock x } = x := by
  rfl

/- HOL4: set_var x y (set_var x z w) = set_var x y w -/
theorem set_var_set_var {α β γ : Type} (x : Nat) (y : word_loc α) (z : word_loc α) (w : state α β γ) :
    set_var x y (set_var x z w) = set_var x y w := by
  have h : FUPDATE (FUPDATE (state.regs w) (x, z)) (x, y) = FUPDATE (state.regs w) (x, y) := by
    apply Aux.M20PartG.fmap_ext
    intro a
    by_cases ha : a = x <;> simp [FLOOKUP, FUPDATE, ha]
  unfold set_var
  dsimp only
  rw [h]

/- HOL4: get_var x (set_var x y z) = SOME y -/
theorem get_var_set_var_same {α β γ : Type} (x : Nat) (y : word_loc α) (z : state α β γ) :
    get_var x (set_var x y z) = some y := by
  simp [get_var, set_var, FLOOKUP, FUPDATE]

/- HOL4: get_var x (set_var x' y z) = if x = x' then SOME y else get_var x z -/
theorem get_var_set_var {α β γ : Type} (x : Nat) (x' : Nat) (y : word_loc α) (z : state α β γ) :
    get_var x (set_var x' y z) = if x = x' then some y else get_var x z := by
  simp [get_var, set_var, FLOOKUP, FUPDATE]

/- HOL4: good_dimindex (:α) ∧ w2n bytes_in_word * w2n n < dimword (:α) ⇒ (bytes_in_word * n) ⋙ shift (dimindex (:α)) = n -/
theorem bytes_in_word_word_shift {α : Type} (n : word α) :
    good_dimindex α ∧ w2n (bytes_in_word : word α) * w2n n < dimword α →
      word_lsr (word_mul bytes_in_word n) (word_shift (dimindex α)) = n := by
  rintro ⟨hd, hn⟩
  change _ < 2 ^ dimindex α at hn
  apply BitVec.eq_of_toNat_eq
  simp only [word_lsr, word_mul, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]
  rcases hd with hd | hd <;> simp [bytes_in_word, hd, word_shift]

/- HOL4: arch_bytes aw = arch_width_bits aw DIV 8 ∧ arch_shift aw = shift (arch_width_bits aw) -/
theorem arch_size (aw : arch_width) :
    arch_bytes aw = arch_width_bits aw / 8 ∧ arch_shift aw = word_shift (arch_width_bits aw) := by
  cases aw <;> decide

/- HOL4: arch_width_bits aw = dimindex (:α) ⇒ i2w (word_offset aw n) = bytes_in_word * n2w n -/
theorem word_offset_eq {α : Type} (aw : arch_width) (n : Nat) :
    arch_width_bits aw = dimindex α → (i2w (word_offset aw n) : word α) = word_mul bytes_in_word (n2w n) := by
  intro hw
  rw [word_offset, (arch_size aw).1, hw]
  rw [Aux.M20PartG.i2w_nat]
  exact BitVec.ofNat_mul _ _

/- HOL4: state_rel aw jump off k s t ∧ n < k ⇒ get_var n s = get_var n t -/
theorem state_rel_get_var {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (n : Nat) :
    state_rel aw jump off k s t ∧ n < k → get_var n s = get_var n t := by
  rintro ⟨h, hn⟩
  exact (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n hn).symm

/- HOL4: state_rel aw jump off k s t1 ⇒ state_rel aw jump off k (dec_clock s) (dec_clock t1) -/
theorem state_rel_IMP {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t1 : state α β γ) :
    state_rel aw jump off k s t1 → state_rel aw jump off k (dec_clock s) (dec_clock t1) := by
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hr⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, congrArg (· - 1) h9, hr⟩

/- HOL4: state_rel aw jump off k s t1 ⇒ state_rel aw jump off k (s with clock := c) (t1 with clock := c) -/
theorem state_rel_with_clock {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t1 : state α β γ) (c : Nat) :
    state_rel aw jump off k s t1 → state_rel aw jump off k { s with clock := c } { t1 with clock := c } := by
  intro h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hr⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl, hr⟩

/- HOL4: state_rel aw jump off k s t ⇒
  t.code_buffer = s.code_buffer ∧ t.sh_mdomain = s.sh_mdomain ∧ ¬t.use_stack ∧ s.use_stack ∧ t.ffi = s.ffi ∧
  t.compile_oracle = (λn. (I ## MAP (prog_comp aw jump off k) ## I) (s.compile_oracle n)) ∧
  s.compile = (λc p. t.compile c (MAP (prog_comp aw jump off k) p)) -/
theorem state_rel_const {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) :
    state_rel aw jump off k s t →
      state.code_buffer t = state.code_buffer s ∧
        state.sh_mdomain t = state.sh_mdomain s ∧
          ¬state.use_stack t = true ∧
            state.use_stack s = true ∧
              state.ffi t = state.ffi s ∧
                (state.compile_oracle t = fun n =>
                    PAIR_MAP I (PAIR_MAP (MAP (prog_comp aw jump off k)) I) (state.compile_oracle s n)) ∧
                  state.compile s = fun c p => state.compile t c (MAP (prog_comp aw jump off k) p) := by
  rintro ⟨h1, _, h3, _, _, _, _, _, _, h10, _, _, h13, h14, h15, h16, _⟩
  exact ⟨h13, h14, h3, h1, h10, h16, h15⟩

/- HOL4: state_rel aw jump off k s t1 ∧ (case dest of INL v2 => T | INR i => i < k) ∧ find_code dest s.regs s.code = SOME x ⇒
  find_code dest t1.regs t1.code = SOME (comp aw jump off k x) ∧ reg_bound x k -/
theorem find_code_lemma {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t1 : state α β γ) (dest : Nat ⊕ Nat) (x : prog) :
    state_rel aw jump off k s t1 ∧
        (match dest with
          | .inl _ => True
          | .inr i => i < k) ∧
          find_code dest (state.regs s) (state.code s) = some x →
      find_code dest (state.regs t1) (state.code t1) = some (comp aw jump off k x) ∧ reg_bound x k := by
  rintro ⟨h, hd, hx⟩
  apply Aux.M20PartG.find_code_transfer (comp aw jump off k) (fun p => reg_bound p k)
    (state.regs s) (state.regs t1) (state.code s) (state.code t1) dest
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
    ?_ x hx
  intro i hi
  subst dest
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hd

/- HOL4: state_rel aw jump off k s t1 ∧ (case dest of INL v2 => T | INR i => i < k) ∧ find_code dest (s.regs \\ x1) s.code = SOME x ⇒
  find_code dest (t1.regs \\ x1) t1.code = SOME (comp aw jump off k x) ∧ reg_bound x k -/
theorem find_code_lemma2 {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t1 : state α β γ) (dest : Nat ⊕ Nat) (x1 : Nat) (x : prog) :
    state_rel aw jump off k s t1 ∧
        (match dest with
          | .inl _ => True
          | .inr i => i < k) ∧
          find_code dest (fdomsub (state.regs s) x1) (state.code s) = some x →
      find_code dest (fdomsub (state.regs t1) x1) (state.code t1) = some (comp aw jump off k x) ∧ reg_bound x k := by
  rintro ⟨h, hd, hx⟩
  apply Aux.M20PartG.find_code_transfer (comp aw jump off k) (fun p => reg_bound p k)
    (fdomsub (state.regs s) x1) (fdomsub (state.regs t1) x1)
    (state.code s) (state.code t1) dest
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
    ?_ x hx
  intro i hi
  subst dest
  have he := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hd
  change (if _ then FLOOKUP (state.regs t1) i else none) =
    (if _ then FLOOKUP (state.regs s) i else none)
  rw [he]

/- HOL4: state_rel aw jump off k s t1 ∧ v < k ⇒ state_rel aw jump off k (set_var v x s) (set_var v x t1) -/
theorem state_rel_set_var {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t1 : state α β γ) (v : Nat) (x : word_loc α) :
    state_rel aw jump off k s t1 ∧ v < k → state_rel aw jump off k (set_var v x s) (set_var v x t1) := by
  rintro ⟨h, hv⟩
  have hr := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0 : k ≠ v := by omega
  have h1 : k + 1 ≠ v := by omega
  have h2 : k + 2 ≠ v := by omega
  have hup (r : fmap Nat (word_loc α)) (n : Nat) :
      FLOOKUP (FUPDATE r (v, x)) n = if n = v then some x else FLOOKUP r n := by
    simp [FLOOKUP, FUPDATE]
  unfold state_rel at h ⊢
  dsimp only [set_var]
  simp only [hup, h0, h1, h2, if_false]
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, _, ht⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, ?_, ht⟩
  intro n hn
  split <;> first | rfl | exact hr n hn

/- HOL4: word_store base s.store⟨CurrHeap ↦ x⟩ = word_store base s.store -/
theorem word_store_CurrHeap {δ γ β α : Type} (base : word α) (s : state β γ δ) (x : word_loc β) :
    word_store base (FUPDATE (state.store s) (CurrHeap, x)) = word_store base (state.store s) := by
  simp [word_store, store_list, MAP, FLOOKUP, FUPDATE]

/- HOL4: (memory m d * p) (fun2set (m1,d1)) ∧ a ∈ d ⇒ a ∈ d1 ∧ m1 a = m a -/
theorem memory_fun2set_IMP_read {β α : Type} (m : α → β) (d : α → Prop) (p : (α × β → Prop) → Prop) (m1 : α → β) (d1 : α → Prop) (a : α) :
    STAR (memory m d) p (fun2set (m1, d1)) ∧ IN a d → IN a d1 ∧ m1 a = m a := by
  rintro ⟨⟨u, v, hs, hu, hp⟩, ha⟩
  have hm : u (a, m a) := by rw [hu]; exact ⟨a, rfl, ha⟩
  have hm := ((Aux.M20PartG.split_iff _ _ _).mp hs).1 (a, m a) |>.mpr (Or.inl hm)
  rcases hm with ⟨b, he, hb⟩
  have he1 := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  dsimp only at he1 he2
  subst b
  exact ⟨hb, he2.symm⟩

/- HOL4: state_rel aw jump off k s t ∧ a ∈ s.mdomain ⇒ a ∈ t.mdomain ∧ t.memory a = s.memory a -/
theorem state_rel_read {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (a : word α) :
    state_rel aw jump off k s t ∧ IN a (state.mdomain s) → IN a (state.mdomain t) ∧ state.memory t a = state.memory s a := by
  rintro ⟨h, ha⟩
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
  cases hb : FLOOKUP (state.regs t) (k + 1) with
  | none => simp only [hb] at hm
  | some v =>
    cases v with
    | Loc l o => simp only [hb] at hm
    | Word base =>
      simp only [hb] at hm
      have hs := hm.2.2.2
      rw [Aux.M20PartG.star_assoc, Aux.M20PartG.star_assoc, Aux.M20PartG.star_assoc] at hs
      exact memory_fun2set_IMP_read _ _ _ _ _ a ⟨hs, ha⟩

/- HOL4: state_rel aw jump off k s t ∧ mem_load_32 s.memory s.mdomain s.be a = SOME x ⇒ mem_load_32 t.memory t.mdomain t.be a = SOME x -/
theorem mem_load_32_IMP {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (a : word α) (x : word (Fin 32)) :
    state_rel aw jump off k s t ∧ mem_load_32 (state.memory s) (state.mdomain s) (state.be s = true) a = some x →
      mem_load_32 (state.memory t) (state.mdomain t) (state.be t = true) a = some x := by
  rintro ⟨hr, hx⟩
  have hbe := hr.2.2.2.2.2.2.1
  unfold mem_load_32 at hx
  split at hx
  · rename_i hal
    cases hm : state.memory s (byte_align a) with
    | Loc l o => simp [hm] at hx
    | Word w =>
      have hd : IN (byte_align a) (state.mdomain s) := by
        apply Classical.byContradiction
        intro hn
        simp [hm, IN] at hn
        simp [hm, hn] at hx
      obtain ⟨ht, hmt⟩ := state_rel_read aw jump off k s t (byte_align a) ⟨hr, hd⟩
      change state.mdomain s (byte_align a) at hd
      change state.mdomain t (byte_align a) at ht
      simpa [mem_load_32, hal, hmt, hm, hd, ht, hbe] using hx
  · contradiction

/- HOL4: state_rel aw jump off k s t ∧ mem_load_byte_aux s.memory s.mdomain s.be a = SOME x ⇒ mem_load_byte_aux t.memory t.mdomain t.be a = SOME x -/
theorem mem_load_byte_aux_IMP {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (a : word α) (x : word (Fin 8)) :
    state_rel aw jump off k s t ∧ mem_load_byte_aux (state.memory s) (state.mdomain s) (state.be s = true) a = some x →
      mem_load_byte_aux (state.memory t) (state.mdomain t) (state.be t = true) a = some x := by
  rintro ⟨hr, hx⟩
  have hbe := hr.2.2.2.2.2.2.1
  cases hm : state.memory s (byte_align a) with
  | Loc l o => simp [mem_load_byte_aux, hm] at hx
  | Word w =>
    have hd : IN (byte_align a) (state.mdomain s) := by
      apply Classical.byContradiction
      intro hn
      simp [IN] at hn
      simp [mem_load_byte_aux, hm, hn] at hx
    obtain ⟨ht, hmt⟩ := state_rel_read aw jump off k s t (byte_align a) ⟨hr, hd⟩
    change state.mdomain s (byte_align a) at hd
    change state.mdomain t (byte_align a) at ht
    simpa [mem_load_byte_aux, hmt, hm, hd, ht, hbe] using hx

/- HOL4: ∀n a k s t x.
    state_rel aw jump off k s t ∧ read_bytearray a n (mem_load_byte_aux s.memory s.mdomain s.be) = SOME x ⇒
    read_bytearray a n (mem_load_byte_aux t.memory t.mdomain t.be) = SOME x -/
theorem read_bytearray_IMP_read_bytearray {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (n : Nat) (a : word α) (k : Nat) (s : state α β γ) (t : state α β γ) (x : List (word (Fin 8))) :
    state_rel aw jump off k s t ∧
        read_bytearray a n (mem_load_byte_aux (state.memory s) (state.mdomain s) (state.be s = true)) = some x →
      read_bytearray a n (mem_load_byte_aux (state.memory t) (state.mdomain t) (state.be t = true)) = some x := by
  rintro ⟨hr, hx⟩
  exact Aux.M20PartG.read_bytearray_transfer _ _
    (fun a x h => mem_load_byte_aux_IMP aw jump off k s t a x ⟨hr, h⟩) n a x hx

/- HOL4: state_rel aw jump off k s t ∧ code_buffer_install ptr len cptr (mem_load_byte_aux s.memory s.mdomain s.be) cb = SOME (bytes,cb') ⇒
  code_buffer_install ptr len cptr (mem_load_byte_aux t.memory t.mdomain t.be) cb = SOME (bytes,cb') -/
theorem code_buffer_install_IMP_code_buffer_install {φ ε δ γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (ptr : Option (word_loc α)) (len : Option (word_loc δ)) (cptr : Option (word_loc δ)) (cb : buffer δ φ) (bytes : List (word (Fin 8))) (cb' : buffer δ ε) :
    state_rel aw jump off k s t ∧
        code_buffer_install ptr len cptr (mem_load_byte_aux (state.memory s) (state.mdomain s) (state.be s = true)) cb =
          some (bytes, cb') →
      code_buffer_install ptr len cptr (mem_load_byte_aux (state.memory t) (state.mdomain t) (state.be t = true)) cb =
        some (bytes, cb') := by
  rintro ⟨hr, hx⟩
  unfold code_buffer_install at hx ⊢
  split at hx <;> try contradiction
  rename_i ptrw lenw cptrw
  cases he : read_bytearray ptrw (w2n lenw)
      (mem_load_byte_aux (state.memory s) (state.mdomain s) (state.be s = true)) with
  | none => simp [he] at hx
  | some xs =>
    rw [read_bytearray_IMP_read_bytearray aw jump off (w2n lenw) ptrw k s t xs ⟨hr, he⟩]
    simpa only [he] using hx

/- HOL4: ∀new_bytes a. (∀x. b ≠ byte_align x) ⇒ write_bytearray a new_bytes m d be b = m b -/
theorem write_bytearray_IGNORE_non_aligned {α : Type} (b : word α) (m : word α → word_loc α) (d : word α → Prop) (be : Prop) (new_bytes : List (word (Fin 8))) (a : word α) :
    (∀ (x : word α), ¬b = byte_align x) → write_bytearray a new_bytes m d be b = m b := by
  intro hb
  induction new_bytes generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [write_bytearray, wordSem.mem_store_byte_aux]
    split
    · split
      · simp only [UPDATE, Ne.symm (hb a), if_false]
        exact ih (word_add a (n2w 1))
      · rfl
    · rfl

/- HOL4: ∀new_bytes a x xx. d1 ⊆ d ∧ read_bytearray a (LENGTH new_bytes) (mem_load_byte_aux m1 d1 be) = SOME x ∧ xx ∉ d1 ⇒ write_bytearray a new_bytes m d be xx = m xx -/
theorem write_bytearray_IGNORE {α : Type} (d1 : word α → Prop) (d : word α → Prop) (m1 : word α → word_loc α) (be : Prop) (m : word α → word_loc α) (new_bytes : List (word (Fin 8))) (a : word α) (x : List (word (Fin 8))) (xx : word α) :
    SUBSET d1 d ∧ read_bytearray a (LENGTH new_bytes) (mem_load_byte_aux m1 d1 be) = some x ∧ ¬IN xx d1 →
      write_bytearray a new_bytes m d be xx = m xx := by
  rintro ⟨_, hr, hx⟩
  exact Aux.M20PartG.write_ignore d1 d m1 m be new_bytes a x xx hr hx

/- HOL4: ∀new_bytes a m1 m y x.
    d1 ⊆ d ∧ (∀a. a ∈ d1 ⇒ m1 a = m a ∧ a ∈ d) ∧ read_bytearray a (LENGTH new_bytes) (mem_load_byte_aux m1 d1 be) = SOME y ∧ m1 x = m x ⇒
    write_bytearray a new_bytes m1 d1 be x = write_bytearray a new_bytes m d be x -/
theorem write_bytearray_EQ {α : Type} (d1 : word α → Prop) (d : word α → Prop) (be : Prop) (new_bytes : List (word (Fin 8))) (a : word α) (m1 : word α → word_loc α) (m : word α → word_loc α) (y : List (word (Fin 8))) (x : word α) :
    SUBSET d1 d ∧
        (∀ (a : word α), IN a d1 → m1 a = m a ∧ IN a d) ∧
          read_bytearray a (LENGTH new_bytes) (mem_load_byte_aux m1 d1 be) = some y ∧ m1 x = m x →
      write_bytearray a new_bytes m1 d1 be x = write_bytearray a new_bytes m d be x := by
  rintro ⟨hd, hm, hr, hx⟩
  exact Aux.M20PartG.write_agree d1 d be new_bytes a m1 m y x hd (fun a ha => (hm a ha).1) hr hx

/- HOL4: ∀new_bytes a m1 d1 be x p m d.
    (memory m1 d1 * p) (fun2set (m,d)) ∧ read_bytearray a (LENGTH new_bytes) (mem_load_byte_aux m1 d1 be) = SOME x ⇒
    (memory (write_bytearray a new_bytes m1 d1 be) d1 * p) (fun2set (write_bytearray a new_bytes m d be,d)) -/
theorem write_bytearray_lemma {α : Type} (new_bytes : List (word (Fin 8))) (a : word α) (m1 : word α → word_loc α) (d1 : word α → Prop) (be : Prop) (x : List (word (Fin 8))) (p : (word α × word_loc α → Prop) → Prop) (m : word α → word_loc α) (d : word α → Prop) :
    STAR (memory m1 d1) p (fun2set (m, d)) ∧ read_bytearray a (LENGTH new_bytes) (mem_load_byte_aux m1 d1 be) = some x →
      STAR (memory (write_bytearray a new_bytes m1 d1 be) d1) p (fun2set (write_bytearray a new_bytes m d be, d)) := by
  rintro ⟨hf, hr⟩
  have hread (b : word α) (hb : IN b d1) := memory_fun2set_IMP_read m1 d1 p m d b ⟨hf, hb⟩
  have hd : SUBSET d1 d := fun b hb => (hread b hb).1
  have hm : ∀ b, IN b d1 → m1 b = m b ∧ IN b d := fun b hb =>
    ⟨(hread b hb).2.symm, (hread b hb).1⟩
  obtain ⟨u, v, hs, hu, hp⟩ := hf
  change u = fun2set (m1, d1) at hu
  subst u
  refine ⟨fun2set (write_bytearray a new_bytes m1 d1 be, d1), v,
    Aux.M20PartG.frame_split m1 m _ _ d1 d v hs ?_ ?_, rfl, hp⟩
  · intro b hb
    exact write_bytearray_EQ d1 d be new_bytes a m1 m x b ⟨hd, hm, hr, (hm b hb).1⟩
  · intro b hb
    exact write_bytearray_IGNORE d1 d m1 be m new_bytes a x b ⟨hd, hr, hb⟩

/- HOL4: state_rel aw jump off k s t ⇒
  ∃c. arch_width_bits aw = dimindex (:α) ∧ get_var (k + 1) t = SOME (Word c) ∧
      dimindex (:α) DIV 8 * max_stack_alloc ≤ w2n c ∧ w2n c + w2n bytes_in_word * LENGTH s.stack < dimword (:α) ∧
      get_var k t = SOME (Word (c + bytes_in_word * n2w s.stack_space)) ∧
      (memory s.memory s.mdomain *
       word_list (the_SOME_Word (FLOOKUP s.store BitmapBase) ≪ shift (dimindex (:α)))
         (MAP Word s.bitmaps ++ MAP Word s.data_buffer.buffer) *
       word_list_exists
         (the_SOME_Word (FLOOKUP s.store BitmapBase) ≪ shift (dimindex (:α)) +
          bytes_in_word * n2w (LENGTH s.data_buffer.buffer + LENGTH s.bitmaps)) s.data_buffer.space_left *
       word_store c s.store * word_list c s.stack) (fun2set (t.memory,t.mdomain)) -/
theorem state_rel_get_var_k {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) :
    state_rel aw jump off k s t →
      ∃ c,
        arch_width_bits aw = dimindex α ∧
          get_var (k + (1 : Nat)) t = some (Word c) ∧
            dimindex α / (8 : Nat) * max_stack_alloc ≤ w2n c ∧
              w2n c + w2n (bytes_in_word : word α) * LENGTH (state.stack s) < dimword α ∧
                get_var k t = some (Word (word_add c (word_mul bytes_in_word (n2w (state.stack_space s))))) ∧
                  STAR
                    (STAR
                      (STAR
                        (STAR (memory (state.memory s) (state.mdomain s))
                          (word_list
                            (word_lsl (the_SOME_Word (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                            (APPEND (MAP Word (state.bitmaps s)) (MAP Word (buffer.buffer (state.data_buffer s))))))
                        (word_list_exists
                          (word_add
                            (word_lsl (the_SOME_Word (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                            (word_mul bytes_in_word
                              (n2w (LENGTH (buffer.buffer (state.data_buffer s)) + LENGTH (state.bitmaps s)))))
                          (buffer.space_left (state.data_buffer s))))
                      (word_store c (state.store s)))
                    (word_list c (state.stack s)) (fun2set (state.memory t, state.mdomain t)) := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw,
    _, _, _, _, _, _, _, _, hm⟩
  cases hb : FLOOKUP (state.regs t) (k + 1) with
  | none => simp only [hb] at hm
  | some v =>
    cases v with
    | Loc l o => simp only [hb] at hm
    | Word base =>
      simp only [hb] at hm
      refine ⟨base, hw, hb, hm.1, hm.2.1, hm.2.2.1, ?_⟩
      simpa only [MAP, APPEND, LENGTH, List.map_append, List.length_append,
        Nat.add_comm (List.length (state.bitmaps s))] using hm.2.2.2

/- HOL4: state_rel aw jump off k s t1 ∧
  (r,s2) =
  (if s.stack_space < n then (SOME (Halt (Word 2w)),empty_env s) else (NONE,s with stack_space := s.stack_space − n)) ∧
  n ≠ 0 ∧ n ≤ max_stack_alloc ⇒
  ∃ck t2.
    evaluate (single_stack_alloc aw jump k n,t1 with clock := t1.clock + ck) = (r,t2) ∧
    if s.stack_space < n then t2.ffi = s2.ffi else state_rel aw jump off k s2 t2 -/
theorem evaluate_single_stack_alloc {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t1 : state α β γ) (r : Option (result α)) (s2 : state α β γ) (n : Nat) :
    state_rel aw jump off k s t1 ∧
        ((r, s2) =
            if state.stack_space s < n then (some (result.Halt (Word (n2w 2))), empty_env s)
            else (none, { s with stack_space := state.stack_space s - n })) ∧
          ¬n = 0 ∧ n ≤ max_stack_alloc →
      ∃ ck t2,
        evaluate (single_stack_alloc aw jump k n, { t1 with clock := state.clock t1 + ck }) = (r, t2) ∧
          if state.stack_space s < n then state.ffi t2 = state.ffi s2 else state_rel aw jump off k s2 t2 := by
  rintro ⟨hr, he, hn0, hn⟩
  obtain ⟨base, hw, hbreg, hb, hlen, hpreg, hmem⟩ := state_rel_get_var_k aw jump off k s t1 hr
  have hd := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hspace := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have harith := Aux.M20PartG.alloc_arithmetic base (state.stack_space s)
    (LENGTH (state.stack s)) n hd hb hlen hspace hn
  have hoff := word_offset_eq (α := α) aw n hw
  by_cases hfail : state.stack_space s < n
  · simp only [hfail, if_true, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    have hl : word_lo
        (word_add base (word_mul bytes_in_word (n2w (state.stack_space s))) - i2w (word_offset aw n)) base := by
      rw [hoff]
      exact harith.1.mpr hfail
    obtain ⟨t2, ht, hf⟩ := Aux.M20PartG.alloc_failure t1 aw jump k n _ base hpreg hbreg
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
    refine ⟨1, t2, ht, ?_⟩
    simpa only [hfail, if_true, empty_env, hf] using hr.2.2.2.2.2.2.2.2.2.1
  · simp only [hfail, if_false, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    have hle : n ≤ state.stack_space s := by omega
    have hl : ¬word_lo
        (word_add base (word_mul bytes_in_word (n2w (state.stack_space s))) - i2w (word_offset aw n)) base := by
      rw [hoff, harith.1]
      exact hfail
    have heq : word_add base (word_mul bytes_in_word (n2w (state.stack_space s))) -
        i2w (word_offset aw n) =
        word_add base (word_mul bytes_in_word (n2w (state.stack_space s - n))) := by
      rw [hoff]
      exact harith.2 hle
    refine ⟨0, set_var k (Word (word_add base (word_mul bytes_in_word (n2w (state.stack_space s - n))))) t1, ?_, ?_⟩
    · simpa only [Nat.add_zero, heq] using
        Aux.M20PartG.alloc_success t1 aw jump k n _ base hpreg hbreg hl
    · simp only [hfail, if_false]
      rcases hr with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
        h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25,
        h26, h27, h28⟩
      have hk1 : k + 1 ≠ k := by omega
      have hk2 : k + 2 ≠ k := by omega
      have hup (regs : fmap Nat (word_loc α)) (i : Nat) :
          FLOOKUP (FUPDATE regs (k, Word (word_add base (word_mul bytes_in_word
            (n2w (state.stack_space s - n)))))) i =
          if i = k then some (Word (word_add base (word_mul bytes_in_word
            (n2w (state.stack_space s - n))))) else FLOOKUP regs i := by
        simp [FLOOKUP, FUPDATE]
      unfold state_rel
      dsimp only [set_var]
      simp only [hup, hk1, hk2, if_false, if_true]
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
        h13, h14, h15, h16, h17, h18, h19, ?_, h21, h22, h23, h24, h25,
        ?_, h27, ?_⟩
      · intro i hi
        have hik : i ≠ k := by omega
        simpa only [hik, if_false] using h20 i hi
      · omega
      · change FLOOKUP (state.regs t1) (k + 1) = some (Word base) at hbreg
        rw [hbreg]
        simp only [hbreg] at h28
        exact ⟨h28.1, h28.2.1, rfl, h28.2.2.2⟩

/- HOL4: ∀aw jump k n r s s2 t1.
    evaluate (StackAlloc n,s) = (r,s2) ∧ r ≠ SOME Error ∧ state_rel aw jump off k s t1 ⇒
    ∃ck t2.
      evaluate (stack_alloc aw jump k n,t1 with clock := ck + t1.clock) = (r,t2) ∧
      if ∀w. r ≠ SOME (Halt w) then state_rel aw jump off k s2 t2 else t2.ffi = s2.ffi -/
theorem evaluate_stack_alloc {α β γ : Type} [Nonempty α] (off : Int × Int) (aw : arch_width) (jump : Prop) (k : Nat) (n : Nat) (r : Option (result α)) (s : state α β γ) (s2 : state α β γ) (t1 : state α β γ) :
    evaluate (StackAlloc n, s) = (r, s2) ∧ ¬r = some result.Error ∧ state_rel aw jump off k s t1 →
      ∃ ck t2,
        evaluate (stack_alloc aw jump k n, { t1 with clock := ck + state.clock t1 }) = (r, t2) ∧
          if ∀ (w : word_loc α), ¬r = some (result.Halt w) then state_rel aw jump off k s2 t2
          else state.ffi t2 = state.ffi s2 := by
  rintro ⟨ev,ne,h⟩
  induction n using Nat.strongRecOn generalizing s s2 t1 with
  | ind n ih =>
    rw [stackSem.evaluate_def] at ev
    have hs : ¬ ¬ s.use_stack = true := fun hn => hn h.1
    simp only [if_neg hs] at ev
    rw [stack_alloc]
    split
    · rename_i hz
      subst n
      simp at ev
      obtain ⟨rfl,rfl⟩ := ev
      exact ⟨0,t1,by simp [Aux.M20PartH.skip],by simpa using h⟩
    rename_i nz
    split
    · rename_i hn
      obtain ⟨c,u,e,rel⟩ := evaluate_single_stack_alloc aw jump off k s t1 r s2 n ⟨h,ev.symm,nz,hn⟩
      refine ⟨c,u,by rwa [Nat.add_comm],?_⟩
      split at ev
      · rename_i lt
        rw [if_pos lt] at rel
        cases ev
        simpa using rel
      · rename_i lt
        rw [if_neg lt] at rel
        cases ev
        simpa using rel
    · rename_i big
      by_cases low : s.stack_space < max_stack_alloc
      · rw [if_pos (by omega : s.stack_space < n)] at ev
        cases ev
        obtain ⟨c,u,e,rel⟩ := evaluate_single_stack_alloc aw jump off k s t1
          (some (.Halt (Word (n2w 2)))) (empty_env s) max_stack_alloc
          ⟨h,(if_pos low).symm,by decide,Nat.le_refl _⟩
        rw [if_pos low] at rel
        refine ⟨c,u,?_,?_⟩
        · rw [Nat.add_comm, Aux.M20PartH.seq, e]; rfl
        · simpa using rel
      · obtain ⟨c,u,e,rel⟩ := evaluate_single_stack_alloc aw jump off k s t1
          none {s with stack_space := s.stack_space-max_stack_alloc} max_stack_alloc
          ⟨h,(if_neg low).symm,by decide,Nat.le_refl _⟩
        rw [if_neg low] at rel
        have eq : s.stack_space - max_stack_alloc < n-max_stack_alloc ↔ s.stack_space < n := by omega
        let mid := {s with stack_space := s.stack_space-max_stack_alloc}
        have er : evaluate (StackAlloc (n-max_stack_alloc),mid) =
            (if s.stack_space < n then (some (result.Halt (Word (n2w 2))),empty_env mid)
              else (none,{s with stack_space := s.stack_space-n})) := by
          rw [stackSem.evaluate_def]
          simp only [mid, if_neg hs, eq, Nat.sub_sub,
            Nat.add_sub_of_le (by omega : max_stack_alloc ≤ n)]
          rfl
        split at ev
        · rename_i lt
          rw [if_pos lt] at er
          cases ev
          obtain ⟨d,v,f,z⟩ := ih (n-max_stack_alloc) (by unfold max_stack_alloc at *; omega) mid _ u er rel
          refine ⟨c+d,v,by rw [show c+d+t1.clock = t1.clock+c+d by omega]; exact Aux.M20PartH.combine e f,?_⟩
          simpa [empty_env,mid] using z
        · rename_i lt
          rw [if_neg lt] at er
          cases ev
          obtain ⟨d,v,f,z⟩ := ih (n-max_stack_alloc) (by unfold max_stack_alloc at *; omega) mid _ u er rel
          exact ⟨c+d,v,by rw [show c+d+t1.clock = t1.clock+c+d by omega]; exact Aux.M20PartH.combine e f,z⟩

/- HOL4: state_rel aw jump off k s t ∧ mem_load x s = SOME w ⇒ mem_load x t = SOME w -/
theorem state_rel_mem_load_imp {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (x : word α) (w : word_loc α) :
    state_rel aw jump off k s t ∧ mem_load x s = some w → mem_load x t = some w := by
  rintro ⟨h, e⟩
  unfold mem_load at *
  split at e
  · rename_i hx
    obtain ⟨ht, he⟩ := state_rel_read _ _ _ _ _ _ _ ⟨h, hx⟩
    rw [if_pos (show t.mdomain x from ht), he, e]
  · contradiction

/- HOL4: ∀s e w. state_rel aw jump off k s t ∧ reg_bound_exp e k ∧ word_exp s e = SOME w ⇒ word_exp t e = SOME w -/
theorem state_rel_word_exp {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (t : state α β γ) (s : state α β γ) (e : exp) (w : word α) :
    state_rel aw jump off k s t ∧ reg_bound_exp e k ∧ word_exp s e = some w → word_exp t e = some w := by
  rintro ⟨h,b,u⟩
  generalize hn : sizeOf e = n
  induction n using Nat.strongRecOn generalizing e w with
  | ind n ih =>
    subst n
    cases e with
    | Const i => simpa [word_exp] using u
    | Lookup i => simp [reg_bound_exp] at b
    | Var i =>
      rw [word_exp, ← state_rel_get_var _ _ _ _ _ _ i ⟨h,by simpa [reg_bound_exp] using b⟩]
      rwa [word_exp] at u
    | Load a =>
      rw [reg_bound_exp] at b
      rw [word_exp] at u ⊢
      cases he : word_exp s a with
      | none => simp [he] at u
      | some v =>
        rw [he] at u
        rw [ih (sizeOf a) (by simp) a _ b he rfl]
        cases hm : mem_load v s with
        | none => simp [hm] at u
        | some q =>
          have ht := state_rel_mem_load_imp _ _ _ _ _ _ _ _ ⟨h,hm⟩
          simpa [ht] using (show (some q).bind (fun x => match x with | .Word y => some y | _ => none) = some w by simpa [hm] using u)
    | Shift sh a c =>
      rw [reg_bound_exp] at b
      rw [word_exp] at u ⊢
      cases he : word_exp s a <;> cases hf : word_exp s c <;> simp [he,hf] at u
      rw [ih (sizeOf a) (by simp; omega) a _ b.1 he rfl, ih (sizeOf c) (by simp; omega) c _ b.2 hf rfl]
      exact u
    | Op op es =>
      rw [reg_bound_exp] at b
      rw [word_exp] at u ⊢
      split at u <;> try contradiction
      rename_i hall
      have hm : es.map (word_exp t) = es.map (word_exp s) := by
        apply List.map_congr_left
        intro a ha
        have hz := List.all_eq_true.mp hall _ (List.mem_map_of_mem ha)
        obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hz
        exact (ih (sizeOf a) (by have := List.sizeOf_lt_of_mem ha; simp; omega) a _ (b a ha) hv rfl).trans hv.symm
      rw [hm, if_pos hall]
      exact u

/- HOL4: x ∈ sd ∧ x ∈ dm ∧ (memory sm sd * p) (fun2set (m,dm)) ⇒ (memory sm⦇x ↦ y⦈ sd * p) (fun2set (m⦇x ↦ y⦈,dm)) -/
theorem memory_write {α β : Type} (x : α) (sd : α → Prop) (dm : α → Prop) (sm : α → β) (p : (α × β → Prop) → Prop) (m : α → β) (y : β) :
    IN x sd ∧ IN x dm ∧ STAR (memory sm sd) p (fun2set (m, dm)) →
      STAR (memory (UPDATE x y sm) sd) p (fun2set (UPDATE x y m, dm)) := by
  rintro ⟨hx,_,u,v,h,rfl,hv⟩
  exact ⟨_,v,Aux.M20PartH.updateGraph (sd := sd) (x := x) hx h y,rfl,hv⟩

/- HOL4: state_rel aw jump off k s t ∧ mem_store x y s = SOME s' ∧ mem_store x y t = SOME t' ⇒ state_rel aw jump off k s' t' -/
theorem state_rel_mem_store {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (x : word α) (y : word_loc α) (s' : state α β γ) (t' : state α β γ) :
    state_rel aw jump off k s t ∧ mem_store x y s = some s' ∧ mem_store x y t = some t' → state_rel aw jump off k s' t' := by
  rintro ⟨h,hs,ht⟩
  unfold mem_store at hs ht
  split at hs <;> try contradiction
  rename_i ds
  split at ht <;> try contradiction
  rename_i dt
  cases hs
  cases ht
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,tail⟩ := h
  refine ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,?_⟩
  dsimp only at tail ⊢
  refine ⟨tail.1,?_⟩
  have ht := tail.2
  cases hr : FLOOKUP t.regs (k+1) with
  | none => simp [hr] at ht
  | some val =>
    cases val with
    | Loc => simp [hr] at ht
    | Word base =>
      rw [hr] at ht
      dsimp only at ht
      exact ⟨ht.1,ht.2.1,ht.2.2.1,by
        rw [Aux.M20PartH.assoc, Aux.M20PartH.assoc, Aux.M20PartH.assoc]
        have hm := ht.2.2.2
        rw [Aux.M20PartH.assoc, Aux.M20PartH.assoc, Aux.M20PartH.assoc] at hm
        exact memory_write _ _ _ _ _ _ _ ⟨ds,dt,hm⟩⟩

/- HOL4: state_rel aw jump off k s t ∧ mem_store_32 s.memory s.mdomain s.be a b = SOME z ⇒
  ∃y. mem_store_32 t.memory t.mdomain t.be a b = SOME y ∧
      state_rel aw jump off k (s with memory := z) (t with memory := y) -/
theorem state_rel_mem_store_32 {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (a : word α) (b : word (Fin 32)) (z : word α → word_loc α) :
    state_rel aw jump off k s t ∧ mem_store_32 (state.memory s) (state.mdomain s) (state.be s = true) a b = some z →
      ∃ y,
        mem_store_32 (state.memory t) (state.mdomain t) (state.be t = true) a b = some y ∧
          state_rel aw jump off k { s with memory := z } { t with memory := y } := by
  rintro ⟨h,hs⟩
  unfold mem_store_32 at hs ⊢
  split at hs <;> try contradiction
  rename_i hal
  rw [if_pos hal]
  split at hs <;> try contradiction
  rename_i v hv
  split at hs <;> try contradiction
  rename_i ds
  obtain ⟨dt,hm⟩ := state_rel_read _ _ _ _ _ _ _ ⟨h,ds⟩
  change t.mdomain _ at dt
  rw [hm, hv, h.2.2.2.2.2.2.1]
  dsimp only
  rw [if_pos dt]
  cases hs
  refine ⟨_,rfl,?_⟩
  have store (y : word_loc α) : state_rel aw jump off k
      {s with memory := UPDATE (byte_align a) y s.memory}
      {t with memory := UPDATE (byte_align a) y t.memory} :=
    state_rel_mem_store _ _ _ _ s t (byte_align a) y _ _
      ⟨h,by simp [mem_store,ds],by simp [mem_store,dt]⟩
  exact store _

/- HOL4: state_rel aw jump off k s t ∧ mem_store_byte_aux s.memory s.mdomain s.be a b = SOME z ⇒
  ∃y. mem_store_byte_aux t.memory t.mdomain t.be a b = SOME y ∧
      state_rel aw jump off k (s with memory := z) (t with memory := y) -/
theorem state_rel_mem_store_byte_aux {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (a : word α) (b : word (Fin 8)) (z : word α → word_loc α) :
    state_rel aw jump off k s t ∧ mem_store_byte_aux (state.memory s) (state.mdomain s) (state.be s = true) a b = some z →
      ∃ y,
        mem_store_byte_aux (state.memory t) (state.mdomain t) (state.be t = true) a b = some y ∧
          state_rel aw jump off k { s with memory := z } { t with memory := y } := by
  rintro ⟨h,hs⟩
  unfold mem_store_byte_aux at hs ⊢
  split at hs <;> try contradiction
  rename_i v hv
  split at hs <;> try contradiction
  rename_i ds
  obtain ⟨dt,hm⟩ := state_rel_read _ _ _ _ _ _ _ ⟨h,ds⟩
  change t.mdomain _ at dt
  rw [hm, hv, h.2.2.2.2.2.2.1]
  dsimp only
  rw [if_pos dt]
  cases hs
  refine ⟨_,rfl,?_⟩
  have store (y : word_loc α) : state_rel aw jump off k
      {s with memory := UPDATE (byte_align a) y s.memory}
      {t with memory := UPDATE (byte_align a) y t.memory} :=
    state_rel_mem_store _ _ _ _ s t (byte_align a) y _ _
      ⟨h,by simp [mem_store,ds],by simp [mem_store,dt]⟩
  exact store _

/- HOL4: state_rel aw jump off k s t ⇒ get_fp_var n s = get_fp_var n t -/
theorem state_rel_get_fp_var {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (n : Nat) :
    state_rel aw jump off k s t → get_fp_var n s = get_fp_var n t := by
  intro h
  unfold get_fp_var
  rw [h.2.2.2.2.2.2.2.2.2.2.2.1]

/- HOL4: state_rel aw jump off k s t ⇒ state_rel aw jump off k (set_fp_var n v s) (set_fp_var n v t) -/
theorem state_rel_set_fp_var {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (n : Nat) (v : word (Fin 64)) :
    state_rel aw jump off k s t → state_rel aw jump off k (set_fp_var n v s) (set_fp_var n v t) := by
  intro h
  unfold state_rel at *
  simp only [set_fp_var]
  exact ⟨h.1,
    h.2.1,
    h.2.2.1,
    h.2.2.2.1,
    h.2.2.2.2.1,
    h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1,
    congrArg (fun f => FUPDATE f (n, v)) h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩

/- HOL4: state_rel aw jump off k s t ∧ reg_bound_inst i k ∧ inst i s = SOME s' ⇒
  ∃t'. inst i t = SOME t' ∧ state_rel aw jump off k s' t' -/
theorem state_rel_inst {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (i : asm.inst) (s' : state α β γ) :
    state_rel aw jump off k s t ∧ reg_bound_inst i k ∧ stackSem.inst i s = some s' →
      ∃ t', stackSem.inst i t = some t' ∧ state_rel aw jump off k s' t' := by
  rintro ⟨h,b,e⟩
  have hg (i : Nat) (hi : i < k) := state_rel_get_var _ _ _ _ _ _ _ ⟨h,hi⟩
  have hs {u v : state α β γ} (i : Nat) (x : word_loc α)
      (hr : state_rel aw jump off k u v) (hi : i < k) :=
    state_rel_set_var _ _ _ _ _ _ _ x ⟨hr,hi⟩
  cases i with
  | Skip =>
    simp [stackSem.inst] at e
    subst s'
    exact ⟨_,rfl,h⟩
  | Const i j =>
    simp [stackSem.inst,stackSem.assign,word_exp,stackSem.set_word] at e ⊢
    subst s'
    exact hs _ _ h (by simpa [reg_bound_inst] using b)
  | Arith op => exact Aux.M20PartH.arithSim hg hs h op b _ e
  | FP op =>
    exact Aux.M20PartH.fpSim hg hs h
      (fun i => state_rel_get_fp_var _ _ _ _ _ _ i h)
      (fun i v => state_rel_set_fp_var _ _ _ _ _ _ i v h) op b _ e
  | Mem op r a =>
    obtain ⟨i,j⟩ := a
    rw [reg_bound_inst] at b
    have ha (w : word α) (he : word_exp s (.Op .Add [.Var i,.Const j]) = some w) :=
      state_rel_word_exp aw jump off k t s _ w ⟨h,by simp [reg_bound_exp,b.2],he⟩
    cases op with
    | Load16 | Store16 => simp [stackSem.inst] at e
    | Load =>
      simp only [stackSem.inst,Option.bind_eq_some_iff,Option.map_eq_some_iff] at e
      obtain ⟨w,he,x,hx,rfl⟩ := e
      have hl := state_rel_mem_load_imp _ _ _ _ _ _ _ _ ⟨h,hx⟩
      simp only [stackSem.inst,ha w he,Option.bind_some,hl,Option.map_some]
      exact ⟨_,rfl,hs _ _ h b.1⟩
    | Store =>
      simp only [stackSem.inst] at e ⊢
      split at e <;> try contradiction
      rename_i w x he hx
      rw [ha w he, ← hg r b.1,hx]
      simp only [Option.map_id] at e
      have hd : s.mdomain w := by
        apply Classical.byContradiction
        intro hn
        simp [mem_store,hn] at e
      have ht : t.mdomain w := (state_rel_read _ _ _ _ _ _ _ ⟨h,hd⟩).1
      have eq : mem_store w x t = some {t with memory := UPDATE w x t.memory} := if_pos ht
      exact ⟨_,by simp [eq],state_rel_mem_store _ _ _ _ _ _ _ _ _ _ ⟨h,e,eq⟩⟩
    | Load8 =>
      simp only [stackSem.inst,Option.bind_eq_some_iff,Option.map_eq_some_iff] at e
      obtain ⟨w,he,x,hx,rfl⟩ := e
      have hl := mem_load_byte_aux_IMP _ _ _ _ _ _ _ _ ⟨h,hx⟩
      simp only [stackSem.inst,ha w he,Option.bind_some,hl,Option.map_some]
      exact ⟨_,rfl,hs _ _ h b.1⟩
    | Store8 =>
      simp only [stackSem.inst] at e ⊢
      split at e <;> try contradiction
      rename_i w x he hx
      rw [ha w he, ← hg r b.1,hx]
      obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨m',hm',hr⟩ := state_rel_mem_store_byte_aux _ _ _ _ _ _ _ _ _ ⟨h,hm⟩
      exact ⟨_,by simp [hm'],hr⟩
    | Load32 =>
      simp only [stackSem.inst,Option.bind_eq_some_iff,Option.map_eq_some_iff] at e
      obtain ⟨w,he,x,hx,rfl⟩ := e
      have hl := mem_load_32_IMP _ _ _ _ _ _ _ _ ⟨h,hx⟩
      simp only [stackSem.inst,ha w he,Option.bind_some,hl,Option.map_some]
      exact ⟨_,rfl,hs _ _ h b.1⟩
    | Store32 =>
      simp only [stackSem.inst] at e ⊢
      split at e <;> try contradiction
      rename_i w x he hx
      rw [ha w he, ← hg r b.1,hx]
      obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨m',hm',hr⟩ := state_rel_mem_store_32 _ _ _ _ _ _ _ _ _ ⟨h,hm⟩
      exact ⟨_,by simp [hm'],hr⟩

/- HOL4: ∀stack base p m d a v.
    (word_list base stack * p) (fun2set (m,d)) ∧ a < LENGTH stack ⇒
    (word_list base stack❲a ↦ v❳ * p) (fun2set (m⦇base + bytes_in_word * n2w a ↦ v⦈,d)) -/
theorem stack_write {α β : Type} (stack : List α) (base : word β) (p : (word β × α → Prop) → Prop) (m : word β → α) (d : word β → Prop) (a : Nat) (v : α) :
    STAR (word_list base stack) p (fun2set (m, d)) ∧ a < LENGTH stack →
      STAR (word_list base (LUPDATE v a stack)) p
        (fun2set (UPDATE (word_add base (word_mul bytes_in_word (n2w a))) v m, d)) := by
  induction stack generalizing a base p with
  | nil => simp [LENGTH]
  | cons w ws ih =>
    rintro ⟨h,lt⟩
    rw [word_list, Aux.M20PartH.assoc] at h
    cases a with
    | zero =>
      rw [LUPDATE, word_list, Aux.M20PartH.assoc]
      simpa [word_add, word_mul, n2w] using Aux.M20PartH.putCell h v
    | succ a =>
      rw [Aux.M20PartH.comm, Aux.M20PartH.assoc] at h
      rw [LUPDATE, word_list, Aux.M20PartH.assoc, Aux.M20PartH.comm, Aux.M20PartH.assoc,
        Aux.M20PartH.next]
      exact ih _ _ _ ⟨h, Nat.lt_of_succ_lt_succ lt⟩

/- HOL4: state_rel aw jump off k s t ∧ st = s.stack ∧ FLOOKUP t.regs k = SOME (Word b) ∧ s.stack_space + n < LENGTH st ∧
  b + bytes_in_word * n2w n = a ⇒
  state_rel aw jump off k (s with stack := st❲n + s.stack_space ↦ x❳) (t with memory := t.memory⦇a ↦ x⦈) -/
theorem state_rel_stack_store {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (st : List (word_loc α)) (b : word α) (n : Nat) (a : word α) (x : word_loc α) :
    state_rel aw jump off k s t ∧
        st = state.stack s ∧
          FLOOKUP (state.regs t) k = some (Word b) ∧
            state.stack_space s + n < LENGTH st ∧ word_add b (word_mul bytes_in_word (n2w n)) = a →
      state_rel aw jump off k { s with stack := LUPDATE x (n + state.stack_space s) st }
        { t with memory := UPDATE a x (state.memory t) } := by
  rintro ⟨h,rfl,hb,hn,rfl⟩
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,tail⟩ := h
  refine ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,by simpa only [Aux.M20PartH.len] using h25,?_⟩
  dsimp only at tail ⊢
  refine ⟨tail.1,?_⟩
  have ht := tail.2
  cases hr : FLOOKUP t.regs (k+1) with
  | none => simp [hr] at ht
  | some val =>
    cases val with
    | Loc => simp [hr] at ht
    | Word base =>
      rw [hr] at ht
      dsimp only at ht
      rw [Aux.M20PartH.len]
      obtain ⟨le,lt,r,mem⟩ := ht
      rw [r] at hb
      cases hb
      refine ⟨le,lt,r,?_⟩
      rw [← Aux.M20PartH.addr, Nat.add_comm n, Aux.M20PartH.comm]
      rw [Aux.M20PartH.comm] at mem
      exact stack_write _ _ _ _ _ _ _ ⟨mem,hn⟩

/- HOL4: good_dimindex (:α) ⇒ w ≪ shift (dimindex (:α)) = w * bytes_in_word -/
theorem lsl_word_shift {α : Type} (w : word α) :
    good_dimindex α → word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word := by
  intro hg
  apply BitVec.eq_of_toNat_eq
  simp only [word_lsl, word_mul, bytes_in_word, n2w, BitVec.toNat_shiftLeft,
    BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rcases hg with h|h <;> simp [word_shift, h]

/- HOL4: ∀aw k n. get_labels (stack_free aw k n) = ∅ -/
theorem get_labels_stack_free (aw : arch_width) (k : Nat) (n : Nat) : get_labels (stack_free aw k n) = EMPTY := by
  induction n using Nat.strongRecOn with
  | ind i ih =>
    rw [stack_free]
    have recEq := ih (i - max_stack_alloc)
    funext x
    by_cases hz : i = 0
    · simp [hz, get_labels]
    rw [if_neg hz]
    split
    · simp [single_stack_free, get_labels]
    · specialize recEq (by unfold max_stack_alloc at *; omega)
      simp [single_stack_free, get_labels, UNION, EMPTY, recEq]

/- HOL4: ∀aw jump k n. get_labels (stack_alloc aw jump k n) = ∅ -/
theorem get_labels_stack_alloc (aw : arch_width) (jump : Prop) (k : Nat) (n : Nat) :
    get_labels (stack_alloc aw jump k n) = EMPTY := by
  induction n using Nat.strongRecOn with
  | ind i ih =>
    rw [stack_alloc]
    have recEq := ih (i - max_stack_alloc)
    funext x
    by_cases hz : i = 0
    · simp [hz, get_labels]
    rw [if_neg hz]
    split
    · by_cases hj : jump <;> simp [single_stack_alloc, hj, halt_inst, stackLang.const_inst, get_labels, UNION, EMPTY]
    · specialize recEq (by unfold max_stack_alloc at *; omega)
      rw [get_labels, recEq]
      by_cases hj : jump <;> simp [single_stack_alloc, hj, halt_inst, stackLang.const_inst, get_labels, UNION, EMPTY]

/- HOL4: ∀aw n n0. get_labels (upshift aw n n0) = ∅ -/
theorem get_labels_upshift (aw : arch_width) (n : Nat) (n0 : Nat) : get_labels (upshift aw n n0) = EMPTY := by
  induction n0 using Nat.strongRecOn with
  | ind i ih =>
    rw [upshift]
    have recEq := ih (i - max_stack_alloc)
    funext x
    split
    · simp [get_labels]
    · specialize recEq (by unfold max_stack_alloc at *; omega)
      simp [get_labels, UNION, EMPTY, recEq]

/- HOL4: ∀aw n n0. get_labels (downshift aw n n0) = ∅ -/
theorem get_labels_downshift (aw : arch_width) (n : Nat) (n0 : Nat) : get_labels (downshift aw n n0) = EMPTY := by
  induction n0 using Nat.strongRecOn with
  | ind i ih =>
    rw [downshift]
    have recEq := ih (i - max_stack_alloc)
    funext x
    split
    · simp [get_labels]
    · specialize recEq (by unfold max_stack_alloc at *; omega)
      simp [get_labels, UNION, EMPTY, recEq]

/- HOL4: ∀aw jump off k e. get_labels (comp aw jump off k e) = get_labels e -/
theorem get_labels_comp (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (e : prog) :
    get_labels (comp aw jump off k e) = get_labels e := by
  induction e using stack_remove.comp.induct aw off <;>
    (try simp_all [comp, get_labels, get_labels_stack_free, get_labels_stack_alloc,
      stack_remove.stack_store, stack_remove.stack_load, get_labels_upshift, get_labels_downshift,
      stackLang.move, stackLang.load_inst, stackLang.store_inst, stackLang.add_inst,
      stackLang.sub_inst, stackLang.left_shift_inst, stackLang.right_shift_inst,
      stackLang.list_Seq, copy_loop, copy_each, stackLang.While, stackLang.add_bytes_in_word_inst,
      show UNION (EMPTY : HOL.set (Nat × Nat)) EMPTY = EMPTY by funext x; simp [UNION, EMPTY]])
  case case22 =>
    rename_i ret dest exc ih1 ih2
    cases ret <;> cases exc <;> simp_all [comp, get_labels]
  all_goals
    split <;> simp_all [get_labels, get_labels_upshift, get_labels_downshift,
      stackLang.move, stackLang.load_inst, stackLang.store_inst,
      show UNION (EMPTY : HOL.set (Nat × Nat)) EMPTY = EMPTY by funext x; simp [UNION, EMPTY]]

/- HOL4: code_rel aw jump off k c1 c2 ∧ loc_check c1 (l1,l2) ⇒ loc_check c2 (l1,l2) -/
theorem code_rel_loc_check {α : Type} (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (c1 : spt (prog × α)) (c2 : spt (prog × α)) (l1 : Nat) (l2 : Nat) :
    code_rel aw jump off k c1 c2 ∧ loc_check c1 (l1, l2) → loc_check c2 (l1, l2) := by
  rintro ⟨⟨hc,hd⟩, (⟨z,dom⟩ | ⟨n,e,he,hl⟩)⟩
  · left
    rw [hd]
    exact ⟨z,.inl dom⟩
  · cases h : lookup n c1 with
    | none => simp [h] at he
    | some x =>
      simp [h] at he
      subst e
      exact .inr ⟨n,_,by rw [(hc n x h).2]; rfl, by rw [get_labels_comp]; exact hl⟩

/- HOL4: state_rel aw jump off k s t1 ∧ (r,s2) = (NONE,s with stack_space := s.stack_space + n) ∧
  ¬(LENGTH s.stack < s.stack_space + n) ∧ n ≠ 0 ∧ n ≤ max_stack_alloc ⇒
  ∃ck t2. evaluate (single_stack_free aw k n,t1 with clock := t1.clock + ck) = (r,t2) ∧ state_rel aw jump off k s2 t2 -/
theorem evaluate_single_stack_free {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t1 : state α β γ) (r : Option (result α)) (s2 : state α β γ) (n : Nat) :
    state_rel aw jump off k s t1 ∧
        (r, s2) = (none, { s with stack_space := state.stack_space s + n }) ∧
          ¬LENGTH (state.stack s) < state.stack_space s + n ∧ ¬n = 0 ∧ n ≤ max_stack_alloc →
      ∃ ck t2,
        evaluate (single_stack_free aw k n, { t1 with clock := state.clock t1 + ck }) = (r, t2) ∧
          state_rel aw jump off k s2 t2 := by
  rintro ⟨h,he,le,_,_⟩
  cases he
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,tail⟩ := h
  dsimp only at tail
  have ht := tail.2
  cases hr : FLOOKUP t1.regs (k+1) with
  | none => simp [hr] at ht
  | some val =>
    cases val with
    | Loc => simp [hr] at ht
    | Word base =>
      rw [hr] at ht
      dsimp only at ht
      refine ⟨0,_,Aux.M20PartH.plus _ _ _ _ ht.2.2.1,?_⟩
      refine ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,?_ ,h20,h21,?_,h23,h24,Nat.le_of_not_gt le,?_⟩
      · intro i hi
        simp [set_var,Aux.M20PartH.look,Nat.ne_of_lt hi,h19 i hi]
      · simpa [set_var,Aux.M20PartH.look] using h22
      · dsimp only [set_var]
        refine ⟨tail.1,?_⟩
        simp only [Aux.M20PartH.look, Nat.add_one_ne_self, if_false, hr, if_true]
        rw [Aux.M20PartH.addr, Aux.M20PartH.offEq h18]
        exact ⟨ht.1,ht.2.1,rfl,ht.2.2.2⟩

/- HOL4: ∀aw k n r s s2 t1.
    evaluate (StackFree n,s) = (r,s2) ∧ r ≠ SOME Error ∧ state_rel aw jump off k s t1 ⇒
    ∃ck t2. evaluate (stack_free aw k n,t1 with clock := ck + t1.clock) = (r,t2) ∧ state_rel aw jump off k s2 t2 -/
theorem evaluate_stack_free {α β γ : Type} [Nonempty α] (jump : Prop) (off : Int × Int) (aw : arch_width) (k : Nat) (n : Nat) (r : Option (result α)) (s : state α β γ) (s2 : state α β γ) (t1 : state α β γ) :
    evaluate (StackFree n, s) = (r, s2) ∧ ¬r = some result.Error ∧ state_rel aw jump off k s t1 →
      ∃ ck t2,
        evaluate (stack_free aw k n, { t1 with clock := ck + state.clock t1 }) = (r, t2) ∧ state_rel aw jump off k s2 t2 := by
  rintro ⟨ev,ne,h⟩
  induction n using Nat.strongRecOn generalizing s t1 with
  | ind n ih =>
    rw [stackSem.evaluate_def] at ev
    have hs : ¬ ¬ s.use_stack = true := fun hn => hn h.1
    simp only [if_neg hs] at ev
    split at ev
    · cases ev; contradiction
    rename_i le
    cases ev
    rw [stack_free]
    split
    · rename_i hz
      subst n
      exact ⟨0,t1,by simp [Aux.M20PartH.skip],h⟩
    rename_i nz
    split
    · rename_i hn
      obtain ⟨c,u,e,r⟩ := evaluate_single_stack_free _ _ _ _ _ _ _ _ n ⟨h,rfl,le,nz,hn⟩
      exact ⟨c,u,by rwa [Nat.add_comm],r⟩
    · rename_i big
      obtain ⟨c,u,e,r⟩ := evaluate_single_stack_free _ _ _ _ _ _ _ _ max_stack_alloc
        ⟨h,rfl,show ¬ s.stack.length < s.stack_space + max_stack_alloc by omega,by decide,Nat.le_refl _⟩
      obtain ⟨d,v,f,z⟩ := ih (n-max_stack_alloc) (by unfold max_stack_alloc at *; omega) {s with stack_space := s.stack_space+max_stack_alloc} u
        (by rw [stackSem.evaluate_def]; simp only [if_neg hs, Nat.add_assoc,
          Nat.add_sub_of_le (by omega : max_stack_alloc ≤ n),if_neg le])
        r
      exact ⟨c+d,v,by rw [show c+d+t1.clock = t1.clock+c+d by omega]; exact Aux.M20PartH.combine e f,z⟩

/- HOL4: ∀aw r n st w. FLOOKUP st.regs r = SOME (Word w) ⇒ evaluate (upshift aw r n,st) = (NONE,st with regs := st.regs⟨r ↦ Word (w + i2w (word_offset aw n))⟩) -/
theorem evaluate_upshift {γ β α : Type} (aw : arch_width) (r : Nat) (n : Nat) (st : state α β γ) (w : word α) :
    FLOOKUP (state.regs st) r = some (Word w) →
      evaluate (upshift aw r n, st) =
        (none, { st with regs := FUPDATE (state.regs st) (r, Word (word_add w (i2w (word_offset aw n)))) }) := by
  intro h
  induction n using Nat.strongRecOn generalizing st w with
  | ind n ih =>
    rw [upshift]
    split
    · exact Aux.M20PartH.plus _ _ _ _ h
    · rename_i hn
      rw [Aux.M20PartH.seq, Aux.M20PartH.plus _ _ _ _ h]
      simp only [if_true]
      rw [ih (n-max_stack_alloc) (by unfold max_stack_alloc at *; omega)
        _ (word_add w (i2w (word_offset aw max_stack_alloc))) (by simp [set_var, Aux.M20PartH.look])]
      have eq := Aux.M20PartH.offset_sum (α := α) aw max_stack_alloc (n-max_stack_alloc)
      rw [Nat.add_sub_of_le (by omega)] at eq
      simp only [set_var, Aux.M20PartH.collapse, word_add, BitVec.add_assoc, eq]

/- HOL4: ∀aw r n st w. FLOOKUP st.regs r = SOME (Word w) ⇒ evaluate (downshift aw r n,st) = (NONE,st with regs := st.regs⟨r ↦ Word (w − i2w (word_offset aw n))⟩) -/
theorem evaluate_downshift {γ β α : Type} (aw : arch_width) (r : Nat) (n : Nat) (st : state α β γ) (w : word α) :
    FLOOKUP (state.regs st) r = some (Word w) →
      evaluate (downshift aw r n, st) =
        (none, { st with regs := FUPDATE (state.regs st) (r, Word (word_sub w (i2w (word_offset aw n)))) }) := by
  intro h
  induction n using Nat.strongRecOn generalizing st w with
  | ind n ih =>
    rw [downshift]
    split
    · exact Aux.M20PartH.minus _ _ _ _ h
    · rename_i hn
      rw [Aux.M20PartH.seq, Aux.M20PartH.minus _ _ _ _ h]
      simp only [if_true]
      rw [ih (n-max_stack_alloc) (by unfold max_stack_alloc at *; omega)
        _ (word_sub w (i2w (word_offset aw max_stack_alloc))) (by simp [set_var, Aux.M20PartH.look])]
      have eq := Aux.M20PartH.offset_sum (α := α) aw max_stack_alloc (n-max_stack_alloc)
      rw [Nat.add_sub_of_le (by omega)] at eq
      simp only [set_var, Aux.M20PartH.collapse, word_sub, BitVec.sub_sub, eq]

/- HOL4: ∀name. name ≠ CurrHeap ⇒ MEM name store_list -/
theorem name_cases (name : store_name) : ¬name = CurrHeap → MEM name store_list := by
  cases name <;> simp [store_list, MEM]
  rename_i w
  have hw : w.toNat < 32 := Nat.lt_of_lt_of_le w.isLt (by rw [Aux.dimindex_fin 5 (by decide)]; decide)
  simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]
  simp only [show 2 ^ dimindex (Fin 5) = 32 by rw [Aux.dimindex_fin 5 (by decide)]] 
  omega

/- HOL4: arch_width_bits aw = dimindex (:α) ∧ MEM name store_list ∧ FLOOKUP s.store name = SOME x ∧
  (memory s.memory s.mdomain *
   word_list (the_SOME_Word (FLOOKUP s.store BitmapBase) ≪ shift (dimindex (:α))) (MAP Word s.bitmaps ++ MAP Word s.data_buffer.buffer) *
   word_list_exists (the_SOME_Word (FLOOKUP s.store BitmapBase) ≪ shift (dimindex (:α)) + bytes_in_word * n2w (LENGTH s.data_buffer.buffer + LENGTH s.bitmaps))
     s.data_buffer.space_left * word_store c s.store * word_list c s.stack) (fun2set (t1.memory,t1.mdomain)) ⇒
  mem_load (c + i2w (store_offset aw name)) t1 = SOME x -/
theorem mem_load_lemma {β γ α : Type} [Nonempty α] (aw : arch_width) (name : store_name) (s : state α γ β) (x : word_loc α) (c : word α) (t1 : state α γ β) :
    arch_width_bits aw = dimindex α ∧
        MEM name store_list ∧
          FLOOKUP (state.store s) name = some x ∧
            STAR
              (STAR
                (STAR
                  (STAR (memory (state.memory s) (state.mdomain s))
                    (word_list (word_lsl (the_SOME_Word (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                      (APPEND (MAP Word (state.bitmaps s)) (MAP Word (buffer.buffer (state.data_buffer s))))))
                  (word_list_exists
                    (word_add (word_lsl (the_SOME_Word (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                      (word_mul bytes_in_word
                        (n2w (LENGTH (buffer.buffer (state.data_buffer s)) + LENGTH (state.bitmaps s)))))
                    (buffer.space_left (state.data_buffer s))))
                (word_store c (state.store s)))
              (word_list c (state.stack s)) (fun2set (state.memory t1, state.mdomain t1)) →
      mem_load (word_add c (i2w (store_offset aw name))) t1 = some x := by
  rintro ⟨hw,hn,hx,h⟩
  obtain ⟨P,hf,hu⟩ := Aux.M20PartH.storeFactor word_list_rev
    (fun a x xs => word_list_rev.eq_2 a x xs) c name s.store aw hw hn
  have hf' : word_store c s.store = _ := hf
  rw [Aux.M20PartH.frame, hf', Aux.M20PartH.assoc] at h
  obtain ⟨hd,hm⟩ := Aux.M20PartH.atCell h
  rw [mem_load, if_pos hd, hm]
  simp [Aux.M20PartH.value,hx]

/- HOL4: arch_width_bits aw = dimindex (:α) ∧ MEM name store_list ∧
  (memory s.memory s.mdomain *
   word_list (the_SOME_Word (FLOOKUP s.store BitmapBase) ≪ shift (dimindex (:α))) (MAP Word s.bitmaps ++ MAP Word s.data_buffer.buffer) *
   word_list_exists (the_SOME_Word (FLOOKUP s.store BitmapBase) ≪ shift (dimindex (:α)) + bytes_in_word * n2w (LENGTH s.data_buffer.buffer + LENGTH s.bitmaps))
     s.data_buffer.space_left * word_store c s.store * word_list c s.stack) (fun2set (t1.memory,t1.mdomain)) ⇒
  c + i2w (store_offset aw name) ∈ t1.mdomain -/
theorem mem_load_lemma2 {β γ ε δ α : Type} [Nonempty α] (aw : arch_width) (name : store_name) (s : state α δ ε) (c : word α) (t1 : state α γ β) :
    arch_width_bits aw = dimindex α ∧
        MEM name store_list ∧
          STAR
            (STAR
              (STAR
                (STAR (memory (state.memory s) (state.mdomain s))
                  (word_list (word_lsl (the_SOME_Word (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                    (APPEND (MAP Word (state.bitmaps s)) (MAP Word (buffer.buffer (state.data_buffer s))))))
                (word_list_exists
                  (word_add (word_lsl (the_SOME_Word (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                    (word_mul bytes_in_word
                      (n2w (LENGTH (buffer.buffer (state.data_buffer s)) + LENGTH (state.bitmaps s)))))
                  (buffer.space_left (state.data_buffer s))))
              (word_store c (state.store s)))
            (word_list c (state.stack s)) (fun2set (state.memory t1, state.mdomain t1)) →
      IN (word_add c (i2w (store_offset aw name))) (state.mdomain t1) := by
  rintro ⟨hw,hn,h⟩
  obtain ⟨P,hf,hu⟩ := Aux.M20PartH.storeFactor word_list_rev
    (fun a x xs => word_list_rev.eq_2 a x xs) c name s.store aw hw hn
  have hf' : word_store c s.store = _ := hf
  rw [Aux.M20PartH.frame, hf', Aux.M20PartH.assoc] at h
  exact (Aux.M20PartH.atCell h).1

/- HOL4: A * B * C = B * C * A -/
theorem assoc_lem {α : Type} (A : (α → Prop) → Prop) (B : (α → Prop) → Prop) (C : (α → Prop) → Prop) :
    STAR (STAR A B) C = STAR (STAR B C) A := by
  rw [Aux.M20PartH.assoc, Aux.M20PartH.comm A]

/- HOL4: arch_width_bits aw = dimindex (:α) ∧ MEM name store_list ∧
  (memory s.memory s.mdomain *
   word_list (the_SOME_Word (FLOOKUP s.store BitmapBase) ≪ shift (dimindex (:α))) (MAP Word s.bitmaps ++ MAP Word s.data_buffer.buffer) *
   word_list_exists (the_SOME_Word (FLOOKUP s.store BitmapBase) ≪ shift (dimindex (:α)) + bytes_in_word * n2w (LENGTH s.data_buffer.buffer + LENGTH s.bitmaps))
     s.data_buffer.space_left * word_store c s.store * word_list c s.stack) (fun2set (m,d)) ⇒
  (memory s.memory s.mdomain *
   word_list (the_SOME_Word (FLOOKUP s.store BitmapBase) ≪ shift (dimindex (:α))) (MAP Word s.bitmaps ++ MAP Word s.data_buffer.buffer) *
   word_list_exists (the_SOME_Word (FLOOKUP s.store BitmapBase) ≪ shift (dimindex (:α)) + bytes_in_word * n2w (LENGTH s.data_buffer.buffer + LENGTH s.bitmaps))
     s.data_buffer.space_left * word_store c s.store⟨name ↦ x⟩ * word_list c s.stack) (fun2set (m⦇c + i2w (store_offset aw name) ↦ x⦈,d)) -/
theorem store_write_lemma {γ β α : Type} [Nonempty α] (aw : arch_width) (name : store_name) (s : state α β γ) (c : word α) (m : word α → word_loc α) (d : word α → Prop) (x : word_loc α) :
    arch_width_bits aw = dimindex α ∧
        MEM name store_list ∧
          STAR
            (STAR
              (STAR
                (STAR (memory (state.memory s) (state.mdomain s))
                  (word_list (word_lsl (the_SOME_Word (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                    (APPEND (MAP Word (state.bitmaps s)) (MAP Word (buffer.buffer (state.data_buffer s))))))
                (word_list_exists
                  (word_add (word_lsl (the_SOME_Word (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                    (word_mul bytes_in_word
                      (n2w (LENGTH (buffer.buffer (state.data_buffer s)) + LENGTH (state.bitmaps s)))))
                  (buffer.space_left (state.data_buffer s))))
              (word_store c (state.store s)))
            (word_list c (state.stack s)) (fun2set (m, d)) →
      STAR
        (STAR
          (STAR
            (STAR (memory (state.memory s) (state.mdomain s))
              (word_list (word_lsl (the_SOME_Word (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                (APPEND (MAP Word (state.bitmaps s)) (MAP Word (buffer.buffer (state.data_buffer s))))))
            (word_list_exists
              (word_add (word_lsl (the_SOME_Word (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                (word_mul bytes_in_word (n2w (LENGTH (buffer.buffer (state.data_buffer s)) + LENGTH (state.bitmaps s)))))
              (buffer.space_left (state.data_buffer s))))
          (word_store c (FUPDATE (state.store s) (name, x))))
        (word_list c (state.stack s)) (fun2set (UPDATE (word_add c (i2w (store_offset aw name))) x m, d)) := by
  rintro ⟨hw,hn,h⟩
  obtain ⟨P,hf,hu⟩ := Aux.M20PartH.storeFactor word_list_rev
    (fun a x xs => word_list_rev.eq_2 a x xs) c name s.store aw hw hn
  have hf' : word_store c s.store = _ := hf
  rw [Aux.M20PartH.frame, hf', Aux.M20PartH.assoc] at h
  have hu' : word_store c (FUPDATE s.store (name,x)) = _ := hu x
  rw [Aux.M20PartH.frame, hu', Aux.M20PartH.assoc]
  exact Aux.M20PartH.putCell h x

/- HOL4: prog_comp aw = (λjump off k (n,p,md). (n,comp aw jump off k p,md)) -/
theorem prog_comp_eta {α β : Type} (aw : arch_width) :
    prog_comp aw = fun jump off k (x : α × prog × β) =>
      match x with
      | (n, p, md) => (n, comp aw jump off k p, md) := by
  funext jump off k x
  rcases x with ⟨n,p,md⟩
  rfl

/- HOL4: ∀pattern i a off bs d m dm i1 a1 m1 x t.
    copy_words_for_pattern pattern i a off bs d m = SOME (i1,a1,m1) ∧ ALL_DISTINCT [1; 2; 3; t1; t2] ∧ dm = t.mdomain ∧
    good_dimindex (:α) ∧ arch_width_bits aw = dimindex (:α) ∧ get_var 1 t = SOME (Word pattern) ∧ d ⊆ dm ∧
    get_var 2 t = SOME (Word a) ∧ get_var 3 t = SOME (Word off) ∧
    get_var t2 t = SOME (Word (x + bytes_in_word * n2w i)) ∧
    (word_list x (MAP Word bs) * rest * memory m d) (fun2set (t.memory,dm)) ⇒
    ∃ck y m2.
      evaluate (copy_each aw t1 t2,t with clock := t.clock + ck) =
      (NONE,
       t with
       <|memory := m2;
         regs :=
           (if pattern = 1w then t.regs else t.regs⟨t1 ↦ Word y⟩)⟨
             t2 ↦ Word (x + bytes_in_word * n2w i1); 1 ↦ Word 1w; 2 ↦ Word a1
           ⟩|>) ∧ (word_list x (MAP Word bs) * rest * memory m1 d) (fun2set (m2,dm)) -/
theorem copy_each_thm {α β γ : Type} (t1 : Nat) (t2 : Nat) (aw : arch_width) (rest : (word α × word_loc α → Prop) → Prop) (pattern : word α) (i : Nat) (a : word α) (off : word α) (bs : List (word α)) (d : word α → Prop) (m : word α → word_loc α) (dm : word α → Prop) (i1 : Nat) (a1 : word α) (m1 : word α → word_loc α) (x : word α) (t : state α β γ) :
    copy_words_for_pattern pattern i a off bs d m = some (i1, a1, m1) ∧
        ALL_DISTINCT [1, 2, 3, t1, t2] ∧
          dm = state.mdomain t ∧
            good_dimindex α ∧
              arch_width_bits aw = dimindex α ∧
                get_var 1 t = some (Word pattern) ∧
                  SUBSET d dm ∧
                    get_var 2 t = some (Word a) ∧
                      get_var 3 t = some (Word off) ∧
                        get_var t2 t = some (Word (word_add x (word_mul bytes_in_word (n2w i)))) ∧
                          STAR (STAR (word_list x (MAP Word bs)) rest) (memory m d) (fun2set (state.memory t, dm)) →
      ∃ ck y m2,
        evaluate (copy_each aw t1 t2, { t with clock := state.clock t + ck }) =
            (none,
              { t with
                regs :=
                  FUPDATE
                    (FUPDATE
                      (FUPDATE (if pattern = n2w 1 then state.regs t else FUPDATE (state.regs t) (t1, Word y))
                        (2, Word a1))
                      (1, Word (n2w 1)))
                    (t2, Word (word_add x (word_mul bytes_in_word (n2w i1)))),
                memory := m2 }) ∧
          STAR (STAR (word_list x (MAP Word bs)) rest) (memory m1 d) (fun2set (m2, dm)) := by
  rintro ⟨he,hd,rfl,hg,hw,h1,sub,h2,h3,hr,hm⟩
  have hi : Aux.M20PartH.input t2 t.regs pattern a off (Aux.M20PartH.indexAddr x i) :=
    ⟨h1,h2,h3,hr⟩
  obtain ⟨y,m2,⟨ck,ev⟩,hl⟩ := Aux.M20PartH.each (s := t) (rest := rest)
    hg hw (Aux.M20PartH.distinctOf hd) hi sub hm he
  refine ⟨ck,y,m2,?_,hl⟩
  rw [ev]
  unfold Aux.M20PartH.out
  by_cases hp : pattern = n2w 1
  · rw [if_pos (show pattern = 1 from hp),if_pos hp]
    rfl
  · rw [if_neg (show pattern ≠ 1 from hp),if_neg hp]
    rfl

/- HOL4: ∀i a off bs d m dm i1 a1 m1 x t.
    copy_words i a off bs d m = SOME (a1,m1) ∧ ALL_DISTINCT [1; 2; 3; t1; t2] ∧ dm = t.mdomain ∧ good_dimindex (:α) ∧
    arch_width_bits aw = dimindex (:α) ∧ d ⊆ dm ∧ get_var 2 t = SOME (Word a) ∧ get_var 3 t = SOME (Word off) ∧
    get_var t2 t = SOME (Word (x + bytes_in_word * n2w i)) ∧
    (word_list x (MAP Word bs) * rest * memory m d) (fun2set (t.memory,dm)) ⇒
    ∃ck b y y2 m2.
      evaluate (copy_loop aw t1 t2,t with clock := t.clock + ck) =
      (NONE,
       t with
       <|memory := m2; regs := (if b then t.regs else t.regs⟨t1 ↦ Word y⟩)⟨t2 ↦ Word y2; 1 ↦ Word 1w; 2 ↦ Word a1⟩|>) ∧
      (word_list x (MAP Word bs) * rest * memory m1 d) (fun2set (m2,dm)) -/
theorem copy_loop_thm {α β γ δ : Type} (t1 : Nat) (t2 : Nat) (aw : arch_width) (rest : (word α × word_loc α → Prop) → Prop) (i : Nat) (a : word α) (off : word α) (bs : List (word α)) (d : word α → Prop) (m : word α → word_loc α) (dm : word α → Prop) (i1 : δ) (a1 : word α) (m1 : word α → word_loc α) (x : word α) (t : state α β γ) :
    copy_words i a off bs d m = some (a1, m1) ∧
        ALL_DISTINCT [1, 2, 3, t1, t2] ∧
          dm = state.mdomain t ∧
            good_dimindex α ∧
              arch_width_bits aw = dimindex α ∧
                SUBSET d dm ∧
                  get_var 2 t = some (Word a) ∧
                    get_var 3 t = some (Word off) ∧
                      get_var t2 t = some (Word (word_add x (word_mul bytes_in_word (n2w i)))) ∧
                        STAR (STAR (word_list x (MAP Word bs)) rest) (memory m d) (fun2set (state.memory t, dm)) →
      ∃ ck b y y2 m2,
        evaluate (copy_loop aw t1 t2, { t with clock := state.clock t + ck }) =
            (none,
              { t with
                regs :=
                  FUPDATE
                    (FUPDATE (FUPDATE (if b then state.regs t else FUPDATE (state.regs t) (t1, Word y)) (2, Word a1))
                      (1, Word (n2w 1)))
                    (t2, Word y2),
                memory := m2 }) ∧
          STAR (STAR (word_list x (MAP Word bs)) rest) (memory m1 d) (fun2set (m2, dm)) := by
  rintro ⟨he,hd,rfl,hg,hw,sub,h2,h3,hr,hm⟩
  obtain ⟨b,y,ptr,m2,⟨ck,ev⟩,hl⟩ := Aux.M20PartH.loopRun
    (s := t) (rest := rest) (x := x) (i := i) hg hw (Aux.M20PartH.distinctOf hd)
    hr h2 h3 sub hm he
  exact ⟨ck,b,y,ptr,m2,ev,hl⟩

/- HOL4: (memory m1 d1 * rest) (fun2set (m2,d2)) ⇒ d1 ⊆ d2 -/
theorem memory_fun2set_SUBSET {α β : Type} (m1 : α → β) (d1 : α → Prop) (rest : (α × β → Prop) → Prop) (m2 : α → β) (d2 : α → Prop) :
    STAR (memory m1 d1) rest (fun2set (m2, d2)) → SUBSET d1 d2 := by
  rintro ⟨u, v, ⟨he, _⟩, hu, _⟩ x hx
  change u = fun2set (m1, d1) at hu
  have h : fun2set (m2, d2) (x, m1 x) := by
    rw [← he]
    left
    rw [hu]
    exact ⟨x, rfl, hx⟩
  obtain ⟨b, hb, h⟩ := h
  have e : x = b := congrArg Prod.fst hb
  subst b
  exact h

/- HOL4: state_rel aw jump off k s t ∧ lookup dest s.code = SOME (prog,md) ⇒ lookup dest t.code = SOME (comp aw jump off k prog,md) ∧ reg_bound prog k -/
theorem state_rel_lookup_code {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (dest : Nat) (prog : stackLang.prog) (md : metadata) :
    state_rel aw jump off k s t ∧ lookup dest (state.code s) = some (prog, md) →
      lookup dest (state.code t) = some (comp aw jump off k prog, md) ∧ reg_bound prog k := by
  rintro ⟨hs, hl⟩
  have h := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 dest (prog, md) hl
  exact ⟨h.2, h.1⟩

/- HOL4: ∀p s1 r s2 t1 k off jump.
    evaluate (p,s1) = (r,s2) ∧ r ≠ SOME Error ∧ state_rel aw jump off k s1 t1 ∧ reg_bound p k ⇒
    ∃ck t2.
      evaluate (comp aw jump off k p,t1 with clock := ck + t1.clock) = (r,t2) ∧
      case r of
        NONE => state_rel aw jump off k s2 t2
      | SOME (Result v8) => state_rel aw jump off k s2 t2
      | SOME (Exception v9) => state_rel aw jump off k s2 t2
      | SOME (Break v10) => state_rel aw jump off k s2 t2
      | SOME (Continue v11) => state_rel aw jump off k s2 t2
      | SOME (Halt v12) => t2.ffi = s2.ffi
      | SOME TimeOut => t2.ffi = s2.ffi
      | SOME (FinalFFI v13) => t2.ffi = s2.ffi
      | SOME Error => state_rel aw jump off k s2 t2 -/
theorem comp_correct {γ β α : Type} [Nonempty α] (aw : arch_width) (p : prog) (s1 : state α β γ) (r : Option (result α)) (s2 : state α β γ) (t1 : state α β γ) (k : Nat) (off : Int × Int) (jump : Prop) :
    evaluate (p, s1) = (r, s2) ∧ ¬r = some result.Error ∧ state_rel aw jump off k s1 t1 ∧ reg_bound p k →
      ∃ ck t2,
        evaluate (comp aw jump off k p, { t1 with clock := ck + state.clock t1 }) = (r, t2) ∧
          match r with
          | none => state_rel aw jump off k s2 t2
          | some v1 =>
            match v1 with
            | .Halt _ => state.ffi t2 = state.ffi s2
            | .TimeOut => state.ffi t2 = state.ffi s2
            | .FinalFFI _ => state.ffi t2 = state.ffi s2
            | _ => state_rel aw jump off k s2 t2 := by
  rintro ⟨ev,ne,rel,bnd⟩
  let M : Aux.M20PartI.View := ⟨@word_store,@is_SOME_Word,@the_SOME_Word⟩
  have D : Aux.M20PartI.Facts M := {
    bitmap := by
      intro δ _ x h
      cases x with
      | none => exact False.elim h
      | some v => cases v with
        | Loc => exact False.elim h
        | Word => rfl
    call_FFI_LENGTH := @call_FFI_LENGTH
    bytes_in_word_word_shift := @bytes_in_word_word_shift
    arch_size := @arch_size
    word_offset_eq := @word_offset_eq
    state_rel_get_var := @state_rel_get_var
    state_rel_IMP := @state_rel_IMP
    find_code_lemma := @find_code_lemma
    find_code_lemma2 := @find_code_lemma2
    state_rel_set_var := @state_rel_set_var
    word_store_CurrHeap := @word_store_CurrHeap
    read_bytearray_IMP_read_bytearray := @read_bytearray_IMP_read_bytearray
    code_buffer_install_IMP_code_buffer_install := @code_buffer_install_IMP_code_buffer_install
    write_bytearray_lemma := @write_bytearray_lemma
    state_rel_get_var_k := @state_rel_get_var_k
    evaluate_stack_alloc := @evaluate_stack_alloc
    state_rel_inst := @state_rel_inst
    state_rel_stack_store := @state_rel_stack_store
    lsl_word_shift := @lsl_word_shift
    code_rel_loc_check := @code_rel_loc_check
    evaluate_stack_free := @evaluate_stack_free
    evaluate_upshift := @evaluate_upshift
    evaluate_downshift := @evaluate_downshift
    name_cases := @name_cases
    mem_load_lemma := @mem_load_lemma
    mem_load_lemma2 := @mem_load_lemma2
    store_write_lemma := @store_write_lemma
    copy_loop_thm := @copy_loop_thm
    state_rel_lookup_code := @state_rel_lookup_code
  }
  have h : Aux.M20PartI.holds M aw jump off k s1 t1 := rel
  have sim := Aux.M20PartI.simulation D p h bnd
  obtain ⟨c,v,hv,post⟩ := sim ev ne
  refine ⟨c,v,by rwa [Nat.add_comm],?_⟩
  cases r with
  | none => exact post
  | some r => cases r <;> exact post

/- HOL4: state_rel aw jump off k s1 s2 ∧ semantics start s1 ≠ Fail ⇒ semantics start s2 = semantics start s1 -/
theorem compile_semantics {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s1 : state α β γ) (s2 : state α β γ) (start : Nat) :
    state_rel aw jump off k s1 s2 ∧ ¬semantics start s1 = Fail → semantics start s2 = semantics start s1 := by
  rintro ⟨rel,nf⟩
  refine Aux.M20PartI.simSem start s1 s2 ?_ nf
  intro n ne
  have hn : state_rel aw jump off k {s1 with clock := n} {s2 with clock := n} := by
    unfold state_rel at rel ⊢
    simp only [true_and]
    exact ⟨rel.1,rel.2.1,rel.2.2.1,rel.2.2.2.1,rel.2.2.2.2.1,rel.2.2.2.2.2.1,
      rel.2.2.2.2.2.2.1,rel.2.2.2.2.2.2.2.1,rel.2.2.2.2.2.2.2.2.2⟩
  unfold Aux.M20PartI.runAt at ne ⊢
  generalize ev : evaluate (prog.Call none (.inl start) none, {s1 with clock := n}) = z at ne ⊢
  obtain ⟨r,u⟩ := z
  obtain ⟨c,v,hv,hpost⟩ := comp_correct aw _ _ _ _ _ k off jump ⟨ev,ne,hn,by simp [reg_bound]⟩
  refine ⟨c,?_⟩
  have ec : evaluate (prog.Call none (.inl start) none,{s2 with clock := n+c}) = (r,v) := by
    rw [Nat.add_comm]
    rw [comp] at hv
    exact hv
  rw [ec]
  refine ⟨rfl,?_⟩
  have hf {x y : state α β γ} (h : state_rel aw jump off k x y) : y.ffi = x.ffi :=
    h.2.2.2.2.2.2.2.2.2.1
  cases r with
  | none => exact hf hpost
  | some r => cases r <;> first | exact hpost | exact hf hpost

/- HOL4: n2w (n * (dimindex (:α) DIV 8)) = n2w n * bytes_in_word -/
theorem n2w_mul_bytes {α : Type} (n : Nat) :
    (n2w (n * (dimindex α / (8 : Nat))) : word α) = word_mul (n2w n) bytes_in_word := by
  exact BitVec.ofNat_mul _ _

/- HOL4: ∀xs s w frame ys m dm.
    (word_list w ys * frame) (fun2set (m,dm)) ∧ m = s.memory ∧ dm = s.mdomain ∧ LENGTH ys = LENGTH xs ∧ a ≠ t ∧
    get_var a s = SOME (Word w) ∧ t ∈ FDOM s.regs ∧ arch_width_bits aw = dimindex (:α) ∧
    EVERY (λx. ∀n. INR n = x ⇒ n ≠ a ∧ n ≠ t ∧ n ∈ FDOM s.regs) xs ⇒
    ∃r1 m1.
      (word_list w (MAP (mem_val s.regs) xs) * frame) (fun2set (m1,s.mdomain)) ∧
      evaluate (store_list_code aw a t xs,s) =
      (NONE,s with <|memory := m1; regs := s.regs |++ [(a,Word (w + bytes_in_word * n2w (LENGTH xs))); (t,r1)]|>) -/
theorem store_list_code_thm {α β γ : Type} (a : Nat) (t : Nat) (aw : arch_width) (xs : List (Int ⊕ Nat)) (s : state α β γ) (w : word α) (frame : (word α × word_loc α → Prop) → Prop) (ys : List (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) :
    STAR (word_list w ys) frame (fun2set (m, dm)) ∧
        m = state.memory s ∧
          dm = state.mdomain s ∧
            LENGTH ys = LENGTH xs ∧
              ¬a = t ∧
                get_var a s = some (Word w) ∧
                  IN t (FDOM (state.regs s)) ∧
                    arch_width_bits aw = dimindex α ∧
                      EVERY (fun x => ∀ (n : Nat), Sum.inr n = x → ¬n = a ∧ ¬n = t ∧ IN n (FDOM (state.regs s))) xs →
      ∃ r1 m1,
        STAR (word_list w (MAP (mem_val (state.regs s)) xs)) frame (fun2set (m1, state.mdomain s)) ∧
          evaluate (store_list_code aw a t xs, s) =
            (none,
              { s with
                regs :=
                  FUPDATE_LIST (state.regs s)
                    [(a, Word (word_add w (word_mul bytes_in_word (n2w (LENGTH xs))))), (t, r1)],
                memory := m1 }) := by
  rintro ⟨h,rfl',hd,he,hat,ha,ht,hw,hx⟩
  subst m dm
  obtain ⟨v,hv⟩ := Aux.M20PartI.pairStart s a t w ha ht
  have eq : mem_val s.regs = Aux.M20PartI.cell s.regs := by funext x; cases x <;> rfl
  rw [eq, word_mul, BitVec.mul_comm]
  exact Aux.M20PartI.rows s.regs aw a t hat hw xs ys s w v frame hv h he hx

/- HOL4: ∀n d. n MOD d = 0 ∧ d ≠ 0 ⇒ ∃k. n = d * k -/
theorem MOD_EQ_IMP_MULT (n : Nat) (d : Nat) : n % d = 0 ∧ ¬d = 0 → ∃ k, n = d * k := by
  rintro ⟨h, _⟩
  exact ⟨n / d, by simpa [h] using (Nat.mod_add_div n d).symm⟩

/- HOL4: p0 * p1 * p1' * p2 * p3 * p4 = p2 * (p1 * p1' * (p3 * (p4 * p0))) -/
theorem star_move_lemma {α : Type} (p0 : (α → Prop) → Prop) (p1 : (α → Prop) → Prop) (p1' : (α → Prop) → Prop) (p2 : (α → Prop) → Prop) (p3 : (α → Prop) → Prop) (p4 : (α → Prop) → Prop) :
    STAR (STAR (STAR (STAR (STAR p0 p1) p1') p2) p3) p4 = STAR p2 (STAR (STAR p1 p1') (STAR p3 (STAR p4 p0))) := by
  rw [Aux.M5PartB.starAssoc _ p3, Aux.M20PartI.rotate _ p2, Aux.M5PartB.starAssoc p0,
      Aux.M5PartB.starAssoc p0, Aux.M5PartB.starComm p0]
  simp only [Aux.M5PartB.starAssoc]

/- HOL4: ∀n a m. LENGTH (read_mem a m n) = n -/
theorem LENGTH_read_mem {α β : Type} (n : Nat) (a : word α) (m : word α → β) : LENGTH (read_mem a m n) = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [read_mem, LENGTH, show ∀ b, (read_mem b m n).length = n from ih]

/- HOL4: ∀n a x. x ∈ addresses a n ⇔ ∃i. i < n ∧ x = a + n2w i * bytes_in_word -/
theorem IN_addresses {α : Type} (n : Nat) (a : word α) (x : word α) :
    IN x (addresses a n) = ∃ i, i < n ∧ x = word_add a (word_mul (n2w i) bytes_in_word) := by
  induction n generalizing a with
  | zero => simp [IN, addresses, EMPTY]
  | succ n ih =>
    change (x = a ∨ IN x (addresses (word_add a bytes_in_word) n)) = _
    rw [ih]
    apply propext
    constructor
    · rintro (e | ⟨i,h,e⟩)
      · exact ⟨0, by omega, by rwa [Aux.M20PartI.offsetZero]⟩
      · exact ⟨i+1, by omega, by rwa [Aux.M20PartI.step]⟩
    · rintro ⟨_ | i, h, e⟩
      · left; rwa [Aux.M20PartI.offsetZero] at e
      · right; exact ⟨i, by omega, by rwa [Aux.M20PartI.step] at e⟩

/- HOL4: ∀n a. addresses a n = {a + n2w i * bytes_in_word | i < n} -/
theorem addresses_thm {α : Type} (n : Nat) (a : word α) :
    addresses a n = GSPEC fun i => (word_add a (word_mul (n2w i) bytes_in_word), i < n) := by
  funext x
  change IN x (addresses a n) = _
  rw [IN_addresses]
  simp [GSPEC, and_comm]

/- HOL4: ∀n a m. n * (dimindex (:α) DIV 8) < dimword (:α) ∧ good_dimindex (:α) ⇒ memory m (addresses a n) = word_list a (read_mem a m n) -/
theorem memory_addresses {α : Type} (n : Nat) (a : word α) (m : word α → word_loc α) :
    n * (dimindex α / 8) < dimword α ∧ good_dimindex α → memory m (addresses a n) = word_list a (read_mem a m n) := by
  rintro ⟨bound, good⟩
  have hr := Aux.M20PartI.readGraph addresses (fun b j => read_mem b m j) m
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    IN_addresses n a bound good
  funext s
  apply propext
  constructor
  · intro h; change s = _ at h; rwa [h]
  · exact fun h => Aux.M20PartI.wlInj _ _ _ _ h hr

/- HOL4: m MOD k ≤ n ∧ m < k ⇒ m ≤ n -/
theorem MOD_LESS_EQ_MOD_IMP (m : Nat) (k : Nat) (n : Nat) : m % k ≤ n ∧ m < k → m ≤ n := by
  rintro ⟨h, lt⟩
  rwa [Nat.mod_eq_of_lt lt] at h

/- HOL4: ∀ws f. MAP (mem_val f) (MAP INL ws) = MAP (Word ∘ i2w) ws -/
theorem MAP_mem_val_MAP_INL {α : Type} (ws : List Int) (f : fmap Nat (word_loc α)) :
    MAP (mem_val f) (MAP Sum.inl ws) = MAP (Word ∘ i2w) ws := by
  simp only [MAP, List.map_map]
  rfl

/- HOL4: ∀xs a. word_list a xs = word_list_rev (a + n2w (LENGTH xs) * bytes_in_word) (REVERSE xs) -/
theorem word_list_EQ_rev {α β : Type} (xs : List α) (a : word β) :
    word_list a xs = word_list_rev (word_add a (word_mul (n2w (LENGTH xs)) bytes_in_word)) (REVERSE xs) := by
  suffices ∀ l : List α, word_list a l.reverse =
      word_list_rev (word_add a (word_mul (n2w l.length) bytes_in_word)) l by
    simpa [LENGTH, REVERSE] using this xs.reverse
  intro l
  induction l with
  | nil => simp [word_list, word_list_rev]
  | cons x xs ih =>
    rw [List.reverse_cons, Aux.M20PartI.wlAppend, word_list, word_list, Aux.M20PartI.starEmp, Aux.M5PartB.starComm, ih,
      List.length_cons, Aux.M20PartI.offsetAdd, word_list_rev, List.length_reverse]
    simp [word_sub, word_add, word_mul, n2w, BitVec.add_sub_cancel]

/- HOL4: b = a + n2w (LENGTH xs + LENGTH ys) * bytes_in_word ∧ (p * word_list a (xs ++ REVERSE ys) * q) ss ∧ b1 ⇒ (p * word_list a xs * word_list_rev b ys * q) ss ∧ b1 -/
theorem word_list_and_rev_join_lemma {β α : Type} (b : word α) (a : word α) (xs : List β) (ys : List β) (p : (word α × β → Prop) → Prop) (q : (word α × β → Prop) → Prop) (ss : word α × β → Prop) (b1 : Prop) :
    b = word_add a (word_mul (n2w (LENGTH xs + LENGTH ys)) bytes_in_word) ∧
        STAR (STAR p (word_list a (APPEND xs (REVERSE ys)))) q ss ∧ b1 →
      STAR (STAR (STAR p (word_list a xs)) (word_list_rev b ys)) q ss ∧ b1 := by
  rintro ⟨rfl,h,hb⟩
  refine ⟨?_,hb⟩
  rw [APPEND, Aux.M20PartI.wlAppend, word_list_EQ_rev (REVERSE ys)] at h
  simp only [REVERSE, LENGTH, List.reverse_reverse, List.length_reverse] at h
  rw [Aux.M5PartB.starAssoc p, Aux.M20PartI.offsetAdd]
  exact h

/- HOL4: ∀xs a p. (p * word_list a xs) (fun2set (m,dm)) ⇒ read_mem a m (LENGTH xs) = xs -/
theorem word_list_IMP_read_mem {β α : Type} (m : word β → α) (dm : word β → Prop) (xs : List α) (a : word β) (p : (word β × α → Prop) → Prop) :
    STAR p (word_list a xs) (fun2set (m, dm)) → read_mem a m (LENGTH xs) = xs := by
  induction xs generalizing a p with
  | nil => intro; rfl
  | cons x xs ih =>
    rw [word_list, ← Aux.M5PartB.starAssoc]
    intro h
    have head := h
    rw [Aux.M20PartI.rotate] at head
    obtain ⟨u, hu, sub⟩ := Aux.M20PartI.graphSubset head
    have e := (Aux.M20PartI.graphMem m dm a x).mp (sub _ (by rw [show u = _ from hu]; exact Or.inl rfl))
    change m a :: read_mem (word_add a bytes_in_word) m (LENGTH xs) = _
    rw [ih _ _ h, e.1]

/- HOL4: (x INSERT s) DELETE x = s DELETE x -/
theorem INSERT_DELETE_EQ_DELETE {α : Type} (x : α) (s : α → Prop) : DELETE (INSERT x s) x = DELETE s x := by
  funext a
  by_cases h : a = x <;> simp [DELETE, INSERT, h]

/- HOL4: ∀n a. dimindex (:α) DIV 8 * n < dimword (:α) ∧ good_dimindex (:α) ⇒ word_list_exists a n (fun2set (m1,addresses a n)) -/
theorem word_list_exists_addresses {α β : Type} (m1 : word α → β) (n : Nat) (a : word α) :
    dimindex α / 8 * n < dimword α ∧ good_dimindex α → word_list_exists a n (fun2set (m1, addresses a n)) := by
  rintro ⟨bound, good⟩
  rw [Nat.mul_comm] at bound
  have hr := Aux.M20PartI.readGraph addresses (fun b j => read_mem b m1 j) m1
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    IN_addresses n a bound good
  refine ⟨read_mem a m1 n, _, EMPTY, ⟨?_,?_⟩, hr, rfl, LENGTH_read_mem ..⟩
  · funext z; simp [UNION, EMPTY]
  · unfold DISJOINT; funext z; simp [INTER, EMPTY]

/- HOL4: (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle s8).stack_space ≤
  LENGTH (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle s8).stack -/
theorem init_reduce_stack_space {γ β α : Type} (aw : arch_width) (gen_gc : Prop) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (s8 : state α β γ) :
    state.stack_space (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle s8) ≤
      LENGTH (state.stack (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle s8)) := by
  simp only [init_reduce, LENGTH_read_mem]
  omega

/- HOL4: good_dimindex (:α) ⇒ byte_aligned (bytes_in_word * w) -/
theorem byte_aligned_bytes_in_word_MULT {α : Type} (w : word α) :
    good_dimindex α → byte_aligned (word_mul bytes_in_word w) := by
  intro good
  let x := word_mul (bytes_in_word : word α) w
  have pow : 2 ^ LOG2 (dimindex α / 8) = dimindex α / 8 := by
    rcases good with h | h <;> rw [h]
    · rw [Aux.LOG2_eq _ 2 (by decide) (by decide)]
    · rw [Aux.LOG2_eq _ 3 (by decide) (by decide)]
  have dv : dimindex α / 8 ∣ 2 ^ dimindex α := by
    rcases good with h | h <;> rw [h] <;> decide
  have md : w2n x % (dimindex α / 8) = 0 := by
    change (_ * w).toNat % _ = _
    rw [BitVec.toNat_mul, Nat.mod_mod_of_dvd _ dv]
    change (w2n (bytes_in_word : word α) * w2n w) % _ = _
    rw [Aux.M20PartI.byteVal good, Nat.mul_mod_right]
  have h : dimindex α - 1 + 1 = dimindex α := by rcases good with h | h <;> omega
  unfold byte_aligned aligned align word_slice SLICE MOD_2EXP
  rw [h, pow, md, Nat.sub_zero, Nat.mod_eq_of_lt x.isLt]
  change BitVec.ofNat _ x.toNat = x
  simp

/- HOL4: good_dimindex (:α) ∧ dimword (:α) DIV (dimindex (:α) DIV 8) < LENGTH ls ⇒
  ∃x xs y ys b. word_list a ls = word_list a (x::xs) * word_list b (y::ys) ∧ b = a -/
theorem word_list_wrap {α β : Type} [Nonempty β] (ls : List β) (a : word α) :
    good_dimindex α ∧ dimword α / (dimindex α / 8) < LENGTH ls →
      ∃ x xs y ys b, word_list a ls = STAR (word_list a (x :: xs)) (word_list b (y :: ys)) ∧ b = a := by
  rintro ⟨good, lt⟩
  let n := dimword α / (dimindex α / 8)
  have pos : 0 < n := by
    unfold n dimword
    rcases good with h | h <;> rw [h] <;> decide
  change n < ls.length at lt
  have len : (ls.take n).length = n := by simp [Nat.min_eq_left (Nat.le_of_lt lt)]
  have tail : 0 < (ls.drop n).length := by rw [List.length_drop]; omega
  have e := Aux.M20PartI.wlAppend (ls.take n) (ls.drop n) a
  rw [List.take_append_drop, len, show word_add a (word_mul (n2w n) bytes_in_word) = a from Aux.M20PartI.offsetWrap a good] at e
  cases h : ls.take n with
  | nil => rw [h] at len; simp at len; omega
  | cons x xs =>
    cases k : ls.drop n with
    | nil => simp [k] at tail
    | cons y ys => exact ⟨x,xs,y,ys,a,by rwa [h,k] at e,rfl⟩

/- HOL4: ptr ≤ ptr' ⇒ -1w * n2w ptr + n2w ptr' = n2w (ptr' − ptr) -/
theorem sub_rewrite {α : Type} (ptr : Nat) (ptr' : Nat) :
    ptr ≤ ptr' → (word_add (word_mul (word_2comp (n2w 1)) (n2w ptr)) (n2w ptr') : word α) = n2w (ptr' - ptr) := by
  intro h
  have e : (n2w ptr' : word α) = word_add (n2w (ptr' - ptr)) (n2w ptr) := by
    rw [word_add, n2w, n2w, n2w, ← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [e, word_add, word_add, word_mul, word_2comp, BitVec.neg_mul, BitVec.add_comm (-_)]
  simp [← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel, n2w]

/- HOL4: n ≤ x ∧ 1 < n ⇒ x DIV n ≠ 0 -/
theorem div_rewrite (n : Nat) (x : Nat) : n ≤ x ∧ 1 < n → ¬x / n = 0 := by
  rintro ⟨h, hn⟩
  exact Nat.ne_of_gt (Nat.div_pos h (by omega))

/- HOL4: (if b then f x else f y) = f (if b then x else y) ∧ (if b then f x else g x) = (if b then f else g) x -/
theorem push_if {α β : Type} (b : Prop) (f : β → α) (x : β) (y : β) (g : β → α) :
    (if b then f x else f y) = f (if b then x else y) ∧ (if b then f x else g x) = (if b then f else g) x := by
  by_cases h : b <;> simp [h]

/- HOL4: g⟨0 ↦ z; 5 ↦ y; 0 ↦ x⟩ = g⟨5 ↦ y; 0 ↦ z⟩ -/
theorem fmap_simp_lemma1 {α : Type} (g : fmap Nat α) (x : α) (y : α) (z : α) :
    FUPDATE (FUPDATE (FUPDATE g (0, x)) (5, y)) (0, z) = FUPDATE (FUPDATE g (0, z)) (5, y) := by
  unfold FUPDATE
  congr 1
  funext i
  by_cases h : i = 0 <;> simp [h]

/- HOL4: ∀xs a u u'. word_list a xs u ∧ word_list a xs u' ⇒ u = u' -/
theorem word_list_inj {α β : Type} (xs : List α) (a : word β) (u : word β × α → Prop) (u' : word β × α → Prop) :
    word_list a xs u ∧ word_list a xs u' → u = u' := by
  exact fun h => Aux.M20PartI.wlInj xs a u u' h.1 h.2

/- HOL4: ∀xs a.
    good_dimindex (:α) ∧ w2n a + LENGTH xs * w2n bytes_in_word < dimword (:α) ⇒
    word_list a xs (set (GENLIST (λi. (a + n2w i * bytes_in_word,xs❲i❳)) (LENGTH xs))) -/
theorem word_list_set {α β : Type} [Nonempty β] (xs : List β) (a : word α) :
    good_dimindex α ∧ w2n a + LENGTH xs * w2n (bytes_in_word : word α) < dimword α →
      word_list a xs (LIST_TO_SET (GENLIST (fun i => (word_add a (word_mul (n2w i) bytes_in_word), EL i xs)) (LENGTH xs))) := by
  rintro ⟨good,b⟩
  rw [Aux.M20PartI.byteVal good] at b
  suffices ∀ (ys : List β) (c : word α), ys.length * (dimindex α / 8) < dimword α →
      word_list c ys (LIST_TO_SET (GENLIST (fun i =>
        (word_add c (word_mul (n2w i) bytes_in_word), EL i ys)) ys.length)) from
    this xs a (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) b)
  intro ys
  induction ys with
  | nil =>
    intro c _
    rw [word_list]
    unfold emp
    funext z
    simp [Aux.M20PartI.memGen, EMPTY]
  | cons y ys ih =>
    intro c h
    rw [List.length_cons] at h
    have ht := ih (word_add c bytes_in_word)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h)
    rw [word_list]
    refine ⟨_,_,⟨?_,?_⟩,rfl,ht⟩
    · funext z
      simp only [UNION, INSERT, EMPTY, or_false, Aux.M20PartI.memGen, List.length_cons]
      apply propext
      constructor
      · rintro (e | ⟨i,hi,e⟩)
        · exact ⟨0, by omega, by rw [Aux.M20PartI.offsetZero]; exact e⟩
        · exact ⟨i+1, by omega, by rw [Aux.M20PartI.step]; exact e⟩
      · rintro ⟨_ | i, hi, e⟩
        · left; rw [Aux.M20PartI.offsetZero] at e; exact e
        · right; rw [Aux.M20PartI.step] at e; exact ⟨i, by omega, e⟩
    · apply (Aux.M5PartB.disjointIff _ _).mpr
      intro z hz hm
      change z = (c,y) ∨ False at hz
      obtain ⟨i, hi, e⟩ := (Aux.M20PartI.memGen ..).mp hm
      exact Aux.M20PartI.noAlias c i good (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h)
        (congrArg Prod.fst ((hz.resolve_right id).symm.trans e))

/- HOL4: ∀xs a.
    good_dimindex (:α) ∧ w2n a + LENGTH xs * w2n bytes_in_word < dimword (:α) ⇒
    word_list a xs = (λs. s = set (GENLIST (λi. (a + n2w i * bytes_in_word,xs❲i❳)) (LENGTH xs))) -/
theorem word_list_seteq {α β : Type} [Nonempty β] (xs : List β) (a : word α) :
    good_dimindex α ∧ w2n a + LENGTH xs * w2n (bytes_in_word : word α) < dimword α →
      word_list a xs = fun s =>
        s = LIST_TO_SET (GENLIST (fun i => (word_add a (word_mul (n2w i) bytes_in_word), EL i xs)) (LENGTH xs)) := by
  intro h
  have hs := word_list_set xs a h
  funext s
  apply propext
  exact ⟨fun he => word_list_inj _ _ _ _ ⟨he,hs⟩, fun he => he.symm ▸ hs⟩

/- HOL4: good_dimindex (:α) ∧ w2n a + LENGTH xs * w2n bytes_in_word < dimword (:α) ∧
  (r1 * word_list a xs * r2) (fun2set (m,dm)) ∧ i < LENGTH xs ⇒
  m (a + n2w i * bytes_in_word) = xs❲i❳ -/
theorem word_list_EL_in_memory {α β : Type} [Nonempty β] (a : word α) (xs : List β) (r1 : (word α × β → Prop) → Prop) (r2 : (word α × β → Prop) → Prop) (m : word α → β) (dm : word α → Prop) (i : Nat) :
    good_dimindex α ∧
        w2n a + LENGTH xs * w2n (bytes_in_word : word α) < dimword α ∧
          STAR (STAR r1 (word_list a xs)) r2 (fun2set (m, dm)) ∧ i < LENGTH xs →
      m (word_add a (word_mul (n2w i) bytes_in_word)) = EL i xs := by
  rintro ⟨good,b,h,hi⟩
  rw [Aux.M20PartI.rotate, word_list_seteq xs a ⟨good,b⟩] at h
  obtain ⟨u, hu, sub⟩ := Aux.M20PartI.graphSubset h
  rw [hu] at sub
  exact ((Aux.M20PartI.graphMem m dm _ _).mp (sub _ ((Aux.M20PartI.memGen ..).mpr ⟨i,hi,rfl⟩))).1.symm

/- HOL4: (r1 * word_list a xs * r2) (fun2set (m,dm)) ∧ good_dimindex (:α) ∧
  w2n a + LENGTH xs * w2n bytes_in_word < dimword (:α) ⇒
  memory m (addresses a (LENGTH xs)) = word_list a xs -/
theorem word_list_in_memory {α β : Type} (r1 : (word α × β → Prop) → Prop) (a : word α) (xs : List β) (r2 : (word α × β → Prop) → Prop) (m : word α → β) (dm : word α → Prop) :
    STAR (STAR r1 (word_list a xs)) r2 (fun2set (m, dm)) ∧
        good_dimindex α ∧ w2n a + LENGTH xs * w2n (bytes_in_word : word α) < dimword α →
      memory m (addresses a (LENGTH xs)) = word_list a xs := by
  rintro ⟨h,good,b⟩
  rw [Aux.M20PartI.rotate, Aux.M5PartB.starComm] at h
  have eq := word_list_IMP_read_mem _ _ _ _ _ h
  rw [Aux.M20PartI.byteVal good] at b
  have bound := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) b
  have hr := Aux.M20PartI.readGraph addresses (fun b j => read_mem b m j) m
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    IN_addresses (LENGTH xs) a bound good
  simp only [eq] at hr
  funext s
  apply propext
  constructor
  · intro hs; change s = _ at hs; rwa [hs]
  · exact fun hs => Aux.M20PartI.wlInj _ _ _ _ hs hr

/- HOL4: init_code_pre aw k bitmaps data_sp s ∧ code_rel aw jump off k code s.code ∧
  s.compile_oracle = (I ## MAP (prog_comp aw jump off k) ## I) ∘ coracle ∧
  (∀n i p md. MEM (i,p,md) (FST (SND (coracle n))) ⇒ reg_bound p k ∧ stack_num_stubs ≤ i + 1) ∧
  (∃md. lookup stack_err_lab s.code = SOME (halt_inst 2,md)) ∧ max_stack_alloc ≤ max_heap ⇒
  case evaluate (init_code aw gen_gc max_heap k,s) of
    (NONE,t) =>
      (∃w2 w3 w4.
         FLOOKUP s.regs 2 = SOME (Word w2) ∧ byte_aligned w2 ∧ FLOOKUP t.regs (k + 2) = SOME (Word w2) ∧
         FLOOKUP s.regs 4 = SOME (Word w4) ∧ byte_aligned w4 ∧ w2 <₊ w4 ∧
         FLOOKUP t.regs k = SOME (Word (w4 − bytes_in_word)) ∧
         (w2 + n2w max_stack_alloc * bytes_in_word ≤₊ w3 ∧ w3 ≤₊ w4 − n2w max_stack_alloc * bytes_in_word ∧
          w2n (-1w * w2 + w3) ≤ max_heap * w2n bytes_in_word ∧ w2n bytes_in_word * max_heap < dimword (:α) ⇒
          FLOOKUP t.regs (k + 1) =
          SOME
            (Word
               ((w3 + -1w * w2) ⋙ (shift (dimindex (:α)) + 1) ≪ (shift (dimindex (:α)) + 1) + w2 +
                bytes_in_word * n2w (LENGTH store_list)))) ∧ FLOOKUP s.regs 3 = SOME (Word w3)) ∧
      state_rel aw jump off k (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t) t ∧ t.ffi = s.ffi ∧
      init_prop gen_gc max_heap data_sp (get_stack_heap_limit max_heap (read_pointers s))
        (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t) ∧ s.mdomain = t.mdomain ∧
      s.sh_mdomain = t.sh_mdomain ∧
      (let
         t0 = init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t
       in
         fun2set (s.memory,t0.mdomain) = fun2set (t.memory,t0.mdomain))
  | (SOME res,t) => F -/
theorem init_code_thm {α β γ : Type} [Nonempty α] (aw : arch_width) (k : Nat) (bitmaps : List (word α)) (data_sp : Nat) (s : state α β γ) (jump : Prop) (off : Int × Int) (code : spt (prog × metadata)) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (max_heap : Nat) (gen_gc : Prop) :
    init_code_pre aw k bitmaps data_sp s ∧
        code_rel aw jump off k code (state.code s) ∧
          state.compile_oracle s = PAIR_MAP I (PAIR_MAP (MAP (prog_comp aw jump off k)) I) ∘ coracle ∧
            (∀ (n i : Nat) (p : prog) (md : metadata),
                MEM (i, p, md) (Prod.fst (Prod.snd (coracle n))) →
                  reg_bound p k ∧ stack_num_stubs ≤ i + (1 : Nat)) ∧
              (∃ md, lookup stack_err_lab (state.code s) = some (halt_inst (int_of_num 2), md)) ∧
                max_stack_alloc ≤ max_heap →
      match evaluate (init_code aw gen_gc max_heap k, s) with
      | (v, t) =>
        match v with
        | none =>
          (∃ w2 w3 w4,
              FLOOKUP (state.regs s) 2 = some (Word w2) ∧
                byte_aligned w2 ∧
                  FLOOKUP (state.regs t) (k + (2 : Nat)) = some (Word w2) ∧
                    FLOOKUP (state.regs s) 4 = some (Word w4) ∧
                      byte_aligned w4 ∧
                        word_lo w2 w4 ∧
                          FLOOKUP (state.regs t) k = some (Word (word_sub w4 bytes_in_word)) ∧
                            (word_ls (word_add w2 (word_mul (n2w max_stack_alloc) bytes_in_word)) w3 ∧
                                  word_ls w3 (word_sub w4 (word_mul (n2w max_stack_alloc) bytes_in_word)) ∧
                                    w2n (word_add (word_mul (word_2comp (n2w 1)) w2) w3) ≤
                                        max_heap * w2n (bytes_in_word : word α) ∧
                                      w2n (bytes_in_word : word α) * max_heap < dimword α →
                                FLOOKUP (state.regs t) (k + (1 : Nat)) =
                                  some
                                    (Word
                                      (word_add
                                        (word_add
                                          (word_lsl
                                            (word_lsr (word_add w3 (word_mul (word_2comp (n2w 1)) w2))
                                              (word_shift (dimindex α) + (1 : Nat)))
                                            (word_shift (dimindex α) + (1 : Nat)))
                                          w2)
                                        (word_mul bytes_in_word (n2w (LENGTH store_list)))))) ∧
                              FLOOKUP (state.regs s) 3 = some (Word w3)) ∧
            state_rel aw jump off k (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t) t ∧
              state.ffi t = state.ffi s ∧
                init_prop gen_gc max_heap data_sp (get_stack_heap_limit max_heap (read_pointers s))
                    (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t) ∧
                  state.mdomain s = state.mdomain t ∧
                    state.sh_mdomain s = state.sh_mdomain t ∧
                      let t0 := init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t;
                      fun2set (state.memory s, state.mdomain t0) = fun2set (state.memory t, state.mdomain t0)
        | some _ => False := by
  exact open Aux.M20PartJ in
    set_option maxHeartbeats 3000000 in
    set_option maxRecDepth 4000 in by
      rintro ⟨⟨x,y,z,bp,g,hw,hk,hd1,hsaves,hstack,hstore,halloc,hx,hy,hz,
        hbp,hd,hde,hc,hce,hls,hgap,ax,az,abp,hbuf,hmem⟩,hcode,ho,hreg,herr,hmax⟩
      obtain ⟨h,n,L⟩ := layout g x y z max_heap ax az hls hgap hmax
      let u := choicePtr x y z
      let e := rounded x (clipped x u max_heap)
      let base := atWord e 48
      let d := atWord bp bitmaps.length
      let de := atWord d data_sp
      let c := s.code_buffer.position
      let ce := c + n2w s.code_buffer.space_left
      let bm : Region α := word_list bp (MAP Word bitmaps)
      let ds : Region α := word_list_exists d data_sp
      let dh := addresses x (h+h)
      change Layout x z e max_heap h n at L
      have bnat : w2n (bytes_in_word : word α) = width α := bytes_nat g
      rw [bnat] at hmem
      change STAR (STAR bm ds) (word_list_exists x ((z-x).toNat / width α))
        (fun2set (s.memory,s.mdomain)) at hmem
      have hhead : Header s x bp d de c ce :=
        headerOf (z := z) hmem (by rw [L.total]; omega) hbp hd hde hc hce
      have hsize : bitmaps.length + data_sp + 1 < dimword α := by
        have len : (MAP (Word (α := α)) bitmaps).length = bitmaps.length := List.length_map _
        rw [← len]
        apply bitmapSize (p := word_list_exists x ((z-x).toNat / width α))
          (m := s.memory) (dm := s.mdomain) (x := bp) g
        · rw [len]; exact hmem
        · intro xs a gt
          exact word_list_wrap xs a ⟨g,gt⟩
      rw [Aux.M6PartA.comm] at hmem
      have prep := prepare g L s.memory s.mdomain dh (STAR bm ds) hmem
        (fun i j a => word_list_exists_ADD i j a)
      have eqheap : ∀ (xs : List (word_loc α)) (q : Region α), xs.length = h+h →
          STAR (STAR emp (word_list x xs)) q (fun2set (s.memory,s.mdomain)) →
          exactMem s.memory dh = word_list x xs := by
        intro xs q hl hs
        have he := word_list_in_memory emp x xs q s.memory s.mdomain
          ⟨hs,g,by rw [bnat,show LENGTH xs = h+h from hl]; exact L.heapLimit⟩
        rw [show LENGTH xs = h+h from hl] at he
        exact he
      obtain ⟨hdom,ys,st,hys,hst,hlast,hbefore⟩ :=
        prep eqheap (fun xs q hl hs => stack_write xs base q s.memory s.mdomain n (Word (n2w 0))
          ⟨hs,by change n < xs.length; omega⟩)
      obtain ⟨r,hr,run⟩ := initPrefix s aw hw g x y z bp d de c ce k max_heap gen_gc hk
        hx hy hz hhead hdom
      change Ready r x z e bp d de c ce k at hr
      let s' : state α β γ := {s with regs := r, memory := UPDATE (z-bw) (Word (n2w 0)) s.memory}
      let frame := STAR (exactMem s.memory dh) (STAR (STAR bm ds) (word_list base st))
      obtain ⟨v,m1,hsep,hev⟩ := store_list_code_thm (k+1) 0 aw (actions gen_gc k) s' e frame ys
        s'.memory s.mdomain ⟨hbefore,rfl,rfl,hys.trans (actionLength gen_gc k).symm,by omega,
          hr.2.2.1,inDom _ _ _ hr.2.2.2,hw,validActions _ _ _ _ _ _ _ _ _ _ hk hr.1⟩
      let r' := afterRegs r k e v
      let t : state α β γ := {s with regs := r', memory := m1}
      have heval : evaluate (init_code aw gen_gc max_heap k,s) = (none,t) := by
        rw [actionLength] at hev
        exact run _ hev rfl hd1
      rw [heval]
      obtain ⟨hi,hk0,hk1,hzero⟩ := finalRegs r k x z e bp d de c ce v hk hr
      have hk2 : FLOOKUP t.regs (k+2) = some (Word x) := hi.1
      have hptr : FLOOKUP t.regs (k+1) = some (Word base) := hk1
      have heq : FLOOKUP t.regs k = some (Word (z-bw)) := hk0
      let t0 := init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t
      have hf2 := apply_eq _ _ _ hk2
      have hf1 := apply_eq _ _ _ hptr
      have hf0 := apply_eq _ _ _ heq
      have h3 : FLOOKUP t.regs 3 = some (Word (bp >>> sh α)) := hi.2.2.2.1
      have hf3 := apply_eq _ _ _ h3
      have hbp' : word_lsl (bp >>> sh α) (word_shift (dimindex α)) = bp := align_restore g bp abp
      have hmd : t0.mdomain = dh := by
        change addresses (wordSem.theWord (FAPPLY t.regs (k+2)))
          ((wordSem.theWord (FAPPLY t.regs (k+1)) - wordSem.theWord (FAPPLY t.regs (k+2))).toNat /
            width α - 48) = dh
        rw [hf1,hf2]
        change addresses x ((atWord e 48 - x).toNat / width α - 48) = dh
        rw [L.heapSpace]
      have hsp : t0.stack_space = n := by
        change (wordSem.theWord (FAPPLY t.regs k) - wordSem.theWord (FAPPLY t.regs (k+1))).toNat /
          width α = n
        rw [hf0,hf1]
        exact L.stackSpace
      have hdata : t0.data_buffer.position = d := by
        change atWord (word_lsl (wordSem.theWord (FAPPLY t.regs 3)) (sh α)) bitmaps.length = d
        rw [hf3]
        change atWord ((bp >>> sh α) <<< sh α) bitmaps.length = d
        rw [align_restore g bp abp]
      have hval : ∀ i, mem_val r i = value r i := by intro i; cases i <;> rfl
      obtain ⟨hend,hvalues⟩ := headerStore r k gen_gc (mem_val r) hval e v hk
      have heqs : word_list e (MAP (mem_val r) (actions gen_gc k)) = word_store base t0.store := by
        rw [word_list_EQ_rev]
        unfold word_store
        rw [hvalues]
        exact congrArg (fun a => word_list_rev a _) hend
      change STAR (word_list e (MAP (mem_val r) (actions gen_gc k)))
        (STAR (exactMem s.memory dh) (STAR (STAR bm ds) (word_list base st)))
        (fun2set (m1,s.mdomain)) at hsep
      rw [heqs, rearrange] at hsep
      have hread := word_list_IMP_read_mem m1 s.mdomain st base _ hsep
      rw [show LENGTH st = n+1 from hst] at hread
      have hst' : t0.stack = st := by
        change read_mem (wordSem.theWord (FAPPLY t.regs (k+1))) m1 (t0.stack_space+1) = st
        rw [hf1,hsp]
        exact hread
      have hsame : fun2set (s.memory,dh) = fun2set (m1,dh) := by
        have hu := hsep
        rw [Aux.M6PartA.assoc, Aux.M6PartA.assoc, Aux.M6PartA.assoc] at hu
        exact unchanged hu
      have hex : exactMem s.memory dh = memory m1 dh := funext fun a => by
        change (a = fun2set (s.memory,dh)) = (a = fun2set (m1,dh))
        rw [hsame]
      rw [hex] at hsep
      obtain ⟨curr,next,trig,ending,other,bitmap,len,progStart,alloc,globals,glob,handler,gen,
        cb,cbe,db,dbe⟩ := table t.regs gen_gc k h x e bp d de c ce hi L.half
      have hlim : get_stack_heap_limit max_heap (read_pointers s) = (n+1,h) := by
        unfold read_pointers
        rw [hx,hy,hz]
        change get_stack_heap_limit max_heap (x,y,z) = _
        rw [get_stack_heap_limit]
        have ha : word_add (word_mul (word_2comp (n2w 1)) x) z = z-x := sub_eq x z
        rw [ha]
        change get_stack_heap_limit' max_heap x u z = _
        unfold get_stack_heap_limit'
        simp only [roundTrip, sub_eq, capWord g]
        change get_stack_heap_limit'' (x.toNat / width α)
          (w2n (x + (((clipped x u max_heap - x) >>> (sh α + 1)) <<< (sh α + 1))) / width α)
          (z.toNat / width α) = _
        rw [BitVec.add_comm x]
        exact Prod.ext L.stackLimit L.halfLimit
      have hlt : (n+1) * width α < dimword α := by
        have hh := L.upper
        rw [Nat.mul_comm]
        omega
      have hhlim : h * width α < dimword α := by
        have hh := L.heapLimit
        rw [Nat.add_mul] at hh
        omega
      have hbitmap : FLOOKUP t0.store BitmapBase = some (Word (bp >>> sh α)) := bitmap
      have hstlen : LENGTH t0.stack = n+1 := by rw [hst']; exact hst
      have useS : t0.use_stack = true := by change decide (K True _) = true; simp [K]
      have useT : t0.use_store = true := by change decide (K True _) = true; simp [K]
      have useA : ¬t0.use_alloc = true := by change ¬decide (K False _) = true; simp [K]
      have hrel : state_rel aw jump off k t0 t := by
        refine ⟨useS,useT,hstack,hstore,halloc,useA,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,ho,hreg,
          g,hw,fun _ _ => rfl,hcode,herr,hk2.trans curr.symm,hsaves,?_,?_,?_⟩
        · rw [hbitmap]; trivial
        · rw [hsp,hstlen]; omega
        · dsimp only
          rw [hbitmap, the_SOME_Word, hbp', hptr]
          refine ⟨hdata,L.base,?_,?_,?_⟩
          · rw [bnat,hstlen]; exact L.upper
          · rw [hsp]
            exact heq.trans (congrArg (fun a => some (Word a)) L.top.symm)
          · rw [hst',hmd]
            change STAR (STAR (STAR (STAR (memory m1 dh)
              (word_list bp (MAP Word (APPEND bitmaps []))))
              (word_list_exists (atWord bp (LENGTH (APPEND bitmaps []))) data_sp))
              (word_store base t0.store)) (word_list base st) (fun2set (m1,s.mdomain))
            rw [show APPEND bitmaps [] = bitmaps by simp [APPEND]]
            exact hsep
      have hip : init_prop gen_gc max_heap data_sp (get_stack_heap_limit max_heap (read_pointers s)) t0 := by
        rw [hlim]
        refine ⟨x,atWord x h,bp >>> sh α,h,curr,next,trig,ending,other,bitmap,len,progStart,
          alloc,globals,glob,handler,gen,cb,cbe,?_,?_,⟨len,hhlim,hstlen.symm⟩,hbuf,rfl,useS,useT,
          hzero,hsize,?_,rfl,ax,?_,?_,?_,L.heapBound,?_⟩
        · rw [hdata]; exact db
        · rw [hdata]; exact dbe
        · rw [hstlen]
          have wh := (sizes g).1
          rcases wh with wh|wh <;> rw [wh] at hlt <;> omega
        · rw [hst']; exact hlast
        · rw [hstlen,hsp]
        · rw [hstlen]; exact hlt
        · rw [hmd]
          change STAR (word_list_exists x h)
            (word_list_exists (word_add x (word_mul bytes_in_word (n2w h))) h) (fun2set (m1,dh))
          rw [← word_list_exists_ADD]
          exact word_list_exists_addresses m1 (h+h) x ⟨by
            rw [Nat.mul_comm]
            exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) L.heapLimit, g⟩
      refine ⟨⟨x,y,z,hx,ax,hk2,hz,az,L.lt,heq,?_,hy⟩,hrel,rfl,hip,rfl,rfl,?_⟩
      · rintro ⟨ha,hb,hc',hd'⟩
        exact hptr.trans (congrArg (fun a => some (Word a))
          (chosen_good g x y z max_heap ha hb hc' hd'))
      · change fun2set (s.memory,t0.mdomain) = fun2set (m1,t0.mdomain)
        rw [hmd]; exact hsame

/- HOL4: init_pre aw gen_gc max_heap bitmaps data_sp k start s ∧
  s.compile_oracle = (I ## MAP (prog_comp aw jump off k) ## I) ∘ coracle ∧
  (∀n i p md. MEM (i,p,md) (FST (SND (coracle n))) ⇒ reg_bound p k ∧ stack_num_stubs ≤ i + 1) ∧
  (∃md. lookup stack_err_lab s.code = SOME (halt_inst 2,md)) ∧ code_rel aw jump off k code s.code ⇒
  case evaluate (init_code aw gen_gc max_heap k,s) of
    (NONE,t) =>
      ∃r. make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code s = SOME r ∧
          state_rel aw jump off k r t ∧ t.ffi = s.ffi
  | (SOME v5,t) => F -/
theorem evaluate_init_code {α β γ : Type} [Nonempty α] (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (k : Nat) (start : Nat) (s : state α β γ) (jump : Prop) (off : Int × Int) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (code : spt (prog × metadata)) :
    init_pre aw gen_gc max_heap bitmaps data_sp k start s ∧
        state.compile_oracle s = PAIR_MAP I (PAIR_MAP (MAP (prog_comp aw jump off k)) I) ∘ coracle ∧
          (∀ (n i : Nat) (p : prog) (md : metadata),
              MEM (i, p, md) (Prod.fst (Prod.snd (coracle n))) → reg_bound p k ∧ stack_num_stubs ≤ i + 1) ∧
            (∃ md, lookup stack_err_lab (state.code s) = some (halt_inst (int_of_num 2), md)) ∧
              code_rel aw jump off k code (state.code s) →
      match evaluate (init_code aw gen_gc max_heap k, s) with
      | (v2, t) =>
        match v2 with
        | none =>
          ∃ r,
            make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code s = some r ∧
              state_rel aw jump off k r t ∧ state.ffi t = state.ffi s
        | some _ => False := by
  rintro ⟨⟨_, hp, hmax⟩, ho, hb, he, hc⟩
  have h := init_code_thm aw k bitmaps data_sp s jump off code coracle max_heap gen_gc
    ⟨hp, hc, ho, hb, he, hmax⟩
  unfold make_init_opt
  cases e : evaluate (init_code aw gen_gc max_heap k, s) with
  | mk v t =>
    rw [e] at h
    cases v with
    | some _ => exact False.elim h
    | none =>
      obtain ⟨_, hr, hf, hi, _⟩ := h
      exact ⟨_, if_pos hi, hr, hf⟩

/- HOL4: ∀xs n k. clock_neutral (store_list_code aw n k xs) -/
theorem clock_neutral_store_list_code (aw : arch_width) (xs : List (Int ⊕ Nat)) (n : Nat) (k : Nat) :
    clock_neutral (store_list_code aw n k xs) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    cases x
    · exact ⟨⟨trivial, trivial, trivial⟩, ih⟩
    · exact ⟨⟨trivial, trivial⟩, ih⟩

/- HOL4: clock_neutral (init_code aw gen_gc max_heap k) -/
theorem clock_neutral_init_code (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (k : Nat) :
    clock_neutral (init_code aw gen_gc max_heap k) := by
  simp only [init_code, stack_remove.init_memory, stackLang.list_Seq, clock_neutral,
    clock_neutral_store_list_code, true_and]

/- HOL4: evaluate (init_code aw gen_gc max_heap k,s) = (res,t) ⇒ evaluate (init_code aw gen_gc max_heap k,s with clock := c) = (res,t with clock := c) -/
theorem evaluate_init_code_clock {γ β α : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (k : Nat) (s : state α β γ) (res : Option (result α)) (t : state α β γ) (c : Nat) :
    evaluate (init_code aw gen_gc max_heap k, s) = (res, t) →
      evaluate (init_code aw gen_gc max_heap k, { s with clock := c }) = (res, { t with clock := c }) := by
  intro h
  exact stackProps.evaluate_clock_neutral _ s t res c h (clock_neutral_init_code ..)

/- HOL4: evaluate (init_code aw gen_gc max_heap k,s) = (res,t) ⇒
  evaluate (init_code aw gen_gc max_heap k,s with ffi := c) = (res,t with ffi := c) -/
theorem evaluate_init_code_ffi {α γ ffi : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (k : Nat) (s : state α γ ffi) (res : Option (result α)) (t : state α γ ffi) (c : ffi_state ffi) :
    evaluate (init_code aw gen_gc max_heap k, s) = (res, t) →
      evaluate (init_code aw gen_gc max_heap k, { s with ffi := c }) = (res, { t with ffi := c }) := by
  intro h
  exact stackProps.evaluate_ffi_neutral _ s t res c h (clock_neutral_init_code ..)

/- HOL4: evaluate (init_code aw gen_gc max_heap k,s) = (res,t) ⇒
  evaluate (init_code aw gen_gc max_heap k,s with compile_oracle := co) = (res,t with compile_oracle := co) -/
theorem init_code_compile_oracle {α γ ffi : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (k : Nat) (s : state α γ ffi) (res : Option (result α)) (t : state α γ ffi) (co : Nat → γ × List (Nat × prog × metadata) × List (word α)) :
    evaluate (init_code aw gen_gc max_heap k, s) = (res, t) →
      evaluate (init_code aw gen_gc max_heap k, { s with compile_oracle := co }) = (res, { t with compile_oracle := co }) := by
  intro h
  exact stackProps.evaluate_compile_oracle_neutral _ s t res co h (clock_neutral_init_code ..)

/- HOL4: make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code (s with compile_oracle := co) =
  make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code s -/
theorem make_init_opt_compile_oracle {α γ ffi : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → γ × List (Nat × prog × metadata) × List (word α)) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (co : Nat → γ × List (Nat × prog × metadata) × List (word α)) (s : state α γ ffi) :
    make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code { s with compile_oracle := co } =
      make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code s := by
  unfold make_init_opt
  cases e : evaluate (init_code aw gen_gc max_heap k, s) with
  | mk v t =>
    rw [init_code_compile_oracle aw gen_gc max_heap k s v t co e]
    rfl

/- HOL4: (∃md. lookup stack_err_lab s.code = SOME (halt_inst 2,md)) ∧ code_rel aw jump off k code s.code ∧
  init_pre aw gen_gc max_heap bitmaps data_sp k start s ∧
  s.compile_oracle = (I ## MAP (prog_comp aw jump off k) ## I) ∘ coracle ∧
  (∀n i p md. MEM (i,p,md) (FST (SND (coracle n))) ⇒ reg_bound p k ∧ stack_num_stubs ≤ i + 1) ⇒
  case evaluate (init_code aw gen_gc max_heap k,s) of
    (NONE,t) =>
      semantics 0 s = semantics start t ∧
      ∃r. make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code s = SOME r ∧
          state_rel aw jump off k r t
  | (SOME v5,t) => F -/
theorem init_semantics {α β γ : Type} [Nonempty α] (s : state α β γ) (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (start : Nat) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) :
    ((∃ md, lookup stack_err_lab (state.code s) = some (halt_inst (int_of_num 2), md)) ∧
        code_rel aw jump off k code (state.code s) ∧
          init_pre aw gen_gc max_heap bitmaps data_sp k start s ∧
            state.compile_oracle s = PAIR_MAP I (PAIR_MAP (MAP (prog_comp aw jump off k)) I) ∘ coracle ∧
              ∀ (n i : Nat) (p : prog) (md : metadata),
                MEM (i, p, md) (Prod.fst (Prod.snd (coracle n))) → reg_bound p k ∧ stack_num_stubs ≤ i + 1) →
      match evaluate (init_code aw gen_gc max_heap k, s) with
      | (v2, t) =>
        match v2 with
        | none =>
          semantics 0 s = semantics start t ∧
            ∃ r,
              make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code s = some r ∧
                state_rel aw jump off k r t
        | some _ => False := by
  rintro ⟨he, hc, hp, ho, hb⟩
  have h := evaluate_init_code aw gen_gc max_heap bitmaps data_sp k start s jump off coracle code
    ⟨hp, ho, hb, he, hc⟩
  cases e : evaluate (init_code aw gen_gc max_heap k, s) with
  | mk v t =>
    rw [e] at h
    cases v with
    | some _ => exact False.elim h
    | none =>
      obtain ⟨r, hr, hrel, hf⟩ := h
      obtain ⟨md, hmd⟩ := hp.1
      exact ⟨Aux.M20PartJ.init_run s t _ start md hmd
        (fun c => evaluate_init_code_clock aw gen_gc max_heap k s none t c e) hf, r, hr, hrel⟩

/- HOL4: init_pre aw gen_gc max_heap bitmaps data_sp k start s2 ∧
  s2.compile_oracle = (I ## MAP (prog_comp aw jump off k) ## I) ∘ coracle ∧
  (∀n i p md. MEM (i,p,md) (FST (SND (coracle n))) ⇒ reg_bound p k ∧ stack_num_stubs ≤ i + 1) ∧
  code_rel aw jump off k code s2.code ∧ (∃md. lookup stack_err_lab s2.code = SOME (halt_inst 2,md)) ⇒
  ∃s1.
    make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code s2 = SOME s1 ∧
    (semantics start s1 ≠ Fail ⇒ semantics 0 s2 = semantics start s1) -/
theorem make_init_opt_SOME_semantics {α β γ : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (k : Nat) (start : Nat) (s2 : state α β γ) (jump : Prop) (off : Int × Int) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (code : spt (prog × metadata)) :
    (init_pre aw gen_gc max_heap bitmaps data_sp k start s2 ∧
        state.compile_oracle s2 = PAIR_MAP I (PAIR_MAP (MAP (prog_comp aw jump off k)) I) ∘ coracle ∧
          (∀ (n i : Nat) (p : prog) (md : metadata),
              MEM (i, p, md) (Prod.fst (Prod.snd (coracle n))) → reg_bound p k ∧ stack_num_stubs ≤ i + 1) ∧
            code_rel aw jump off k code (state.code s2) ∧
              ∃ md, lookup stack_err_lab (state.code s2) = some (halt_inst (int_of_num 2), md)) →
      ∃ s1,
        make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code s2 = some s1 ∧
          (¬semantics start s1 = Fail → semantics 0 s2 = semantics start s1) := by
  rintro ⟨hp, ho, hb, hc, he⟩
  have hw := hp.2.1.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  letI := Aux.M20PartJ.nonempty_of_width aw hw
  have h := init_semantics s2 aw jump off k code gen_gc max_heap bitmaps data_sp start coracle
    ⟨he, hc, hp, ho, hb⟩
  cases e : evaluate (init_code aw gen_gc max_heap k, s2) with
  | mk v t =>
    rw [e] at h
    cases v with
    | some _ => exact False.elim h
    | none =>
      obtain ⟨hs, r, hr, hrel⟩ := h
      exact ⟨r, hr, fun hf => hs.trans (compile_semantics aw jump off k r t start ⟨hrel, hf⟩)⟩

/- HOL4: EVERY (λ(n,p,md). reg_bound p k ∧ num_stubs ≤ n + 1) code1 ∧ code2 = fromAList (compile aw jump off gen_gc max_heap k start code1) ⇒
  code_rel aw jump off k (fromAList code1) code2 -/
theorem IMP_code_rel (k : Nat) (code1 : List (Nat × prog × metadata)) (code2 : spt (prog × metadata)) (aw : arch_width) (jump : Prop) (off : Int × Int) (gen_gc : Prop) (max_heap : Nat) (start : Nat) :
    EVERY (fun (n, (p, _)) => reg_bound p k ∧ stack_num_stubs ≤ n + 1) code1 ∧
        code2 = fromAList (compile aw jump off gen_gc max_heap k start code1) →
      code_rel aw jump off k (fromAList code1) code2 := by
  rintro ⟨hb, rfl⟩
  constructor
  · intro n x e
    rw [Aux.lookup_fromAList] at e
    obtain ⟨hr, hn⟩ := Aux.M20PartJ.lookup_bound k code1 n x hb e
    refine ⟨hr, ?_⟩
    rw [Aux.lookup_fromAList]
    simp only [compile, stack_remove.init_stubs, List.cons_append, List.nil_append,
      ALOOKUP, if_neg (show 0 ≠ n by omega), if_neg (show 1 ≠ n by omega),
      if_neg (show 2 ≠ n by omega), Aux.M20PartJ.lookup_map, e, Option.map_some]
  · funext n
    apply propext
    simp only [UNION, INSERT, EMPTY, Aux.domain_iff, Aux.lookup_fromAList, compile,
      stack_remove.init_stubs, List.cons_append, List.nil_append, ALOOKUP, Aux.M20PartJ.lookup_map]
    by_cases h0 : 0 = n
    · subst n; simp
    by_cases h1 : 1 = n
    · subst n; simp
    by_cases h2 : 2 = n
    · subst n; simp
    cases ALOOKUP code1 n <;> simp [h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2]

/- HOL4: init_prop gen_gc max_heap data_sp lim (s with compile_oracle := co) ⇔ init_prop gen_gc max_heap data_sp lim s -/
theorem init_prop_compile_oracle {ffi γ α : Type} (gen_gc : Prop) (max_heap : Nat) (data_sp : Nat) (lim : Nat × Nat) (co : Nat → γ × List (Nat × prog × metadata) × List (word α)) (s : state α γ ffi) :
    init_prop gen_gc max_heap data_sp lim { s with compile_oracle := co } = init_prop gen_gc max_heap data_sp lim s := by
  cases lim
  rfl

/- HOL4: make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code s =
  OPTION_MAP (λt. t with compile_oracle := coracle)
    (make_init_opt aw gen_gc max_heap bitmaps data_sp coracle' jump off k code s) -/
theorem make_init_opt_coracle {α β γ : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (s : state α β γ) (coracle' : Nat → β × List (Nat × prog × metadata) × List (word α)) :
    make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code s =
      OPTION_MAP (fun t => { t with compile_oracle := coracle })
        (make_init_opt aw gen_gc max_heap bitmaps data_sp coracle' jump off k code s) := by
  unfold make_init_opt
  cases evaluate (init_code aw gen_gc max_heap k, s) with
  | mk v t =>
    cases v with
    | some _ => rfl
    | none =>
      have e := init_prop_compile_oracle gen_gc max_heap data_sp
        (get_stack_heap_limit max_heap (read_pointers s)) coracle
        (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle' t)
      simp only
      split
      · rename_i h
        rw [if_pos (e.mp h)]
        rfl
      · rename_i h
        rw [if_neg (fun h' => h (e.mpr h'))]
        rfl

/- HOL4: make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code (s with compile_oracle := co) =
  make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s -/
theorem make_init_any_state_oracle {α γ ffi : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → γ × List (Nat × prog × metadata) × List (word α)) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (co : Nat → γ × List (Nat × prog × metadata) × List (word α)) (s : state α γ ffi) :
    make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code { s with compile_oracle := co } =
      make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s := by
  unfold make_init_any
  rw [make_init_opt_compile_oracle]

/- HOL4: make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code (s with compile_oracle := co) =
  make_init_any aw gen_gc max_heap bitmaps data_sp coracle' jump off k code s with compile_oracle := coracle -/
theorem make_init_any_oracle_swap {α γ ffi : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → γ × List (Nat × prog × metadata) × List (word α)) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (co : Nat → γ × List (Nat × prog × metadata) × List (word α)) (s : state α γ ffi) (coracle' : Nat → γ × List (Nat × prog × metadata) × List (word α)) :
    make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code { s with compile_oracle := co } =
      { make_init_any aw gen_gc max_heap bitmaps data_sp coracle' jump off k code s with compile_oracle := coracle } := by
  rw [make_init_any_state_oracle]
  unfold make_init_any
  rw [make_init_opt_coracle aw gen_gc max_heap bitmaps data_sp coracle jump off k code s coracle']
  cases make_init_opt aw gen_gc max_heap bitmaps data_sp coracle' jump off k code s <;> rfl

/- HOL4: s1 = s2 with compile_oracle := co ⇒
  make_init_any aw ggc max_heap bitmaps data_sp coracle jump off k code s1 =
  make_init_any aw ggc max_heap bitmaps data_sp coracle' jump off k code s2 with compile_oracle := coracle -/
theorem make_init_any_oracle_cong {α β γ : Type} (s1 : state α β γ) (co : Nat → β × List (Nat × prog × metadata) × List (word α)) (s2 : state α β γ) (aw : arch_width) (ggc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (coracle' : Nat → β × List (Nat × prog × metadata) × List (word α)) :
    s1 = { s2 with compile_oracle := co } →
      make_init_any aw ggc max_heap bitmaps data_sp coracle jump off k code s1 =
        { make_init_any aw ggc max_heap bitmaps data_sp coracle' jump off k code s2 with compile_oracle := coracle } := by
  rintro rfl
  exact make_init_any_oracle_swap ..

/- HOL4: discharge_these aw jump off gen_gc max_heap k start coracle code s2 ∧ propagate_these s2 bitmaps data_sp ⇒
  ∃s1.
    make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k (fromAList code) s2 = SOME s1 ∧
    (semantics start s1 ≠ Fail ⇒ semantics 0 s2 = semantics start s1) -/
theorem make_init_semantics {α β γ : Type} (aw : arch_width) (jump : Prop) (off : Int × Int) (gen_gc : Prop) (max_heap : Nat) (k : Nat) (start : Nat) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (code : List (Nat × prog × metadata)) (s2 : state α β γ) (bitmaps : List (word α)) (data_sp : Nat) :
    discharge_these aw jump off gen_gc max_heap k start coracle code s2 ∧ propagate_these s2 bitmaps data_sp →
      ∃ s1,
        make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k (fromAList code) s2 = some s1 ∧
          (¬semantics start s1 = Fail → semantics 0 s2 = semantics start s1) := by
  rintro ⟨⟨hw, hb, hor, ho, hc, hk, hd, hr, hs, ht, ha, hm⟩,
    hg, p2, p3, p4, bp, h2, h3, h4, h5, h6, h7, h8, h9, hbuf, hlo, a2, a4, ab, hlen, hmem⟩
  rw [Aux.M20PartJ.sub_eq] at hmem
  apply make_init_opt_SOME_semantics
  refine ⟨⟨?_, ⟨p2, p3, p4, bp, hg, hw, hk, hd, hr, hs, ht, ha, h2, h3, h4, h5, h6, h7,
    h8, h9, hlo, hlen, a2, a4, ab, hbuf, hmem⟩, hm⟩, ho, hor,
    IMP_code_rel k code _ aw jump off gen_gc max_heap start ⟨hb,hc⟩, ?_⟩
  · rw [hc, Aux.lookup_fromAList]
    simp [compile, stack_remove.init_stubs, ALOOKUP]
  · rw [hc, Aux.lookup_fromAList]
    simp [compile, stack_remove.init_stubs, stack_err_lab, ALOOKUP, int_of_num]

/- HOL4: (make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s).ffi = s.ffi -/
theorem make_init_any_ffi {α γ ffi : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → γ × List (Nat × prog × metadata) × List (word α)) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (s : state α γ ffi) :
    state.ffi (make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s) = state.ffi s := by
  unfold make_init_any make_init_opt
  cases e : evaluate (init_code aw gen_gc max_heap k, s) with
  | mk v t =>
    have h := evaluate_init_code_ffi aw gen_gc max_heap k s v t s.ffi e
    have hf : t.ffi = s.ffi := congrArg (fun z => state.ffi z.2) (e.symm.trans h)
    cases v with
    | some _ => rfl
    | none =>
      by_cases hi : init_prop gen_gc max_heap data_sp (get_stack_heap_limit max_heap (read_pointers s))
        (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t)
      · simp only [if_pos hi]
        exact hf
      · simp only [if_neg hi] <;> rfl

/- HOL4: (make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s).bitmaps =
  if IS_SOME (make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code s) then bitmaps else [4w] -/
theorem make_init_any_bitmaps {α β γ : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (s : state α β γ) :
    state.bitmaps (make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s) =
      if IS_SOME (make_init_opt aw gen_gc max_heap bitmaps data_sp coracle jump off k code s) then bitmaps else [n2w 4] := by
  unfold make_init_any make_init_opt
  cases evaluate (init_code aw gen_gc max_heap k, s) with
  | mk v t =>
    cases v with
    | some _ => simp [IS_SOME] <;> rfl
    | none =>
      by_cases h : init_prop gen_gc max_heap data_sp (get_stack_heap_limit max_heap (read_pointers s))
        (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t)
      · simp only [if_pos h] <;> simp [IS_SOME] <;> rfl
      · simp only [if_neg h] <;> simp [IS_SOME] <;> rfl

/- HOL4: (make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s).use_stack -/
theorem make_init_any_use_stack {α β γ : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (s : state α β γ) :
    state.use_stack (make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s) = true := by
  unfold make_init_any make_init_opt
  cases evaluate (init_code aw gen_gc max_heap k, s) with
  | mk v t =>
    cases v with
    | some _ => simp [K]
    | none =>
      by_cases h : init_prop gen_gc max_heap data_sp (get_stack_heap_limit max_heap (read_pointers s))
        (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t)
      · simp only [if_pos h] <;> simp [init_reduce, K]
      · simp only [if_neg h] <;> simp [K]

/- HOL4: (make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s).use_store -/
theorem make_init_any_use_store {α β γ : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (s : state α β γ) :
    state.use_store (make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s) = true := by
  unfold make_init_any make_init_opt
  cases evaluate (init_code aw gen_gc max_heap k, s) with
  | mk v t =>
    cases v with
    | some _ => simp [K]
    | none =>
      by_cases h : init_prop gen_gc max_heap data_sp (get_stack_heap_limit max_heap (read_pointers s))
        (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t)
      · simp only [if_pos h] <;> simp [init_reduce, K]
      · simp only [if_neg h] <;> simp [K]

/- HOL4: ¬(make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s).use_alloc -/
theorem make_init_any_use_alloc {α β γ : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (s : state α β γ) :
    ¬state.use_alloc (make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s) = true := by
  unfold make_init_any make_init_opt
  cases evaluate (init_code aw gen_gc max_heap k, s) with
  | mk v t =>
    cases v with
    | some _ => simp [K]
    | none =>
      by_cases h : init_prop gen_gc max_heap data_sp (get_stack_heap_limit max_heap (read_pointers s))
        (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t)
      · simp only [if_pos h] <;> simp [init_reduce, K]
      · simp only [if_neg h] <;> simp [K]

/- HOL4: (make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s).code = code -/
theorem make_init_any_code {α β γ : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (s : state α β γ) :
    state.code (make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s) = code := by
  unfold make_init_any make_init_opt
  cases evaluate (init_code aw gen_gc max_heap k, s) with
  | mk v t =>
    cases v with
    | some _ => rfl
    | none =>
      by_cases h : init_prop gen_gc max_heap data_sp (get_stack_heap_limit max_heap (read_pointers s))
        (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t)
      · simp only [if_pos h] <;> rfl
      · simp only [if_neg h] <;> rfl

/- HOL4: LENGTH (make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s).stack * (dimindex (:α) DIV 8) <
  dimword (:α) -/
theorem make_init_any_stack_limit {α β γ : Type} (aw : arch_width) (gen_gc : Prop) (max_heap : Nat) (bitmaps : List (word α)) (data_sp : Nat) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (s : state α β γ) :
    LENGTH (state.stack (make_init_any aw gen_gc max_heap bitmaps data_sp coracle jump off k code s)) * (dimindex α / 8) <
      dimword α := by
  unfold make_init_any make_init_opt
  cases evaluate (init_code aw gen_gc max_heap k, s) with
  | mk v t =>
    cases v with
    | some _ => simpa [LENGTH, dimword] using Nat.lt_of_le_of_lt (Nat.div_le_self (dimindex α) 8) (Nat.lt_two_pow_self)
    | none =>
      by_cases h : init_prop gen_gc max_heap data_sp (get_stack_heap_limit max_heap (read_pointers s))
        (init_reduce aw gen_gc jump off k code bitmaps data_sp coracle t)
      · simp only [if_pos h] <;> exact h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · simp only [if_neg h] <;> simpa [LENGTH, dimword] using Nat.lt_of_le_of_lt (Nat.div_le_self (dimindex α) 8) (Nat.lt_two_pow_self)

/- HOL4: (make_init_any aw ggc max_heap bitmaps data_sp coracle jump off k code s).compile_oracle = coracle -/
theorem make_init_any_compile_oracle {α β γ : Type} (aw : arch_width) (ggc : Prop) (max_heap : Nat) (bitmaps : List (word β)) (data_sp : Nat) (coracle : Nat → α × List (Nat × prog × metadata) × List (word β)) (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (prog × metadata)) (s : state β α γ) :
    state.compile_oracle (make_init_any aw ggc max_heap bitmaps data_sp coracle jump off k code s) = coracle := by
  unfold make_init_any make_init_opt
  cases evaluate (init_code aw ggc max_heap k, s) with
  | mk v t =>
    cases v with
    | some _ => rfl
    | none =>
      by_cases h : init_prop ggc max_heap data_sp (get_stack_heap_limit max_heap (read_pointers s))
        (init_reduce aw ggc jump off k code bitmaps data_sp coracle t)
      · simp only [if_pos h] <;> rfl
      · simp only [if_neg h] <;> rfl

/- HOL4: FST (prog_comp aw jump off k pp) = FST pp -/
theorem FST_prog_comp {α β : Type} (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (pp : α × prog × β) :
    Prod.fst (prog_comp aw jump off k pp) = Prod.fst pp := by
  rfl

/- HOL4: ∀aw jump off k p. extract_labels p = extract_labels (comp aw jump off k p) -/
theorem stack_remove_lab_pres (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (p : prog) :
    extract_labels p = extract_labels (comp aw jump off k p) := by
  exact (Aux.M20PartJ.labels_comp aw jump off k p).symm

/- HOL4: ∀aw jump off k p.
    stack_asm_name c p ∧ stack_asm_remove c p ∧ addr_offset_ok c 0 ∧ good_dimindex (:α) ∧
    arch_width_bits aw = dimindex (:α) ∧ isa_bits c = dimindex (:α) ∧
    (∀n. n ≤ max_stack_alloc ⇒
         c.valid_imm (INL Sub) (&(n * arch_bytes aw)) ∧ c.valid_imm (INL Add) (&(n * arch_bytes aw))) ∧
    (∀s. addr_offset_ok c (store_offset aw s)) ∧ reg_name (k + 2) c ∧ reg_name (k + 1) c ∧ reg_name k c ∧ k ≠ 0 ∧
    off = c.addr_offset ⇒
    stack_asm_name c (comp aw jump off k p) -/
theorem stack_remove_comp_stack_asm_name {α : Type} (c : asm_config) (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (p : prog) :
    stack_asm_name c p ∧
        stack_asm_remove c p ∧
          int_offset_ok (asm_config.addr_offset c) (int_of_num 0) ∧
            good_dimindex α ∧
              arch_width_bits aw = dimindex α ∧
                arch_width_bits (arch_wordsize (asm_config.ISA c)) = dimindex α ∧
                  (∀ (n : Nat),
                      n ≤ max_stack_alloc →
                        asm_config.valid_imm c (Sum.inl asm.Sub) (int_of_num (n * arch_bytes aw)) ∧
                          asm_config.valid_imm c (Sum.inl asm.Add) (int_of_num (n * arch_bytes aw))) ∧
                    (∀ (s : store_name), int_offset_ok (asm_config.addr_offset c) (store_offset aw s)) ∧
                      reg_name (k + 2) c ∧ reg_name (k + 1) c ∧ reg_name k c ∧ ¬k = 0 ∧ off = asm_config.addr_offset c →
      stack_asm_name c (comp aw jump off k p) := by
  rintro ⟨hp, hr, h0, _, hw, hc, hi, hs, h2, h1, hk, hn, rfl⟩
  exact Aux.M20PartJ.comp_name c aw jump k (hw.trans hc.symm) h0 hi hs h2 h1 hk hn p hp hr

/- HOL4: EVERY (λ(n,p,md). stack_asm_name c p) prog ∧ EVERY (λ(n,p,md). stack_asm_remove c p) prog ∧ addr_offset_ok c 0 ∧
  good_dimindex (:α) ∧ arch_width_bits aw = dimindex (:α) ∧ isa_bits c = dimindex (:α) ∧
  (∀n. n ≤ max_stack_alloc ⇒ c.valid_imm (INL Sub) (&(n * arch_bytes aw)) ∧ c.valid_imm (INL Add) (&(n * arch_bytes aw))) ∧
  c.valid_imm (INL Add) 4 ∧ c.valid_imm (INL Add) 8 ∧ (∀s. addr_offset_ok c (store_offset aw s)) ∧ reg_name 7 c ∧
  reg_name (k + 2) c ∧ reg_name (k + 1) c ∧ reg_name k c ∧ k ≠ 0 ⇒
  EVERY (λ(n,p,md). stack_asm_name c p) (compile aw jump c.addr_offset gen_gc max_heap k start prog) -/
theorem stack_remove_stack_asm_name {α : Type} (c : asm_config) (prog : List (Nat × stackLang.prog × metadata)) (aw : arch_width) (k : Nat) (jump : Prop) (gen_gc : Prop) (max_heap : Nat) (start : Nat) :
    EVERY (fun (_, (p, _)) => stack_asm_name c p) prog ∧
        EVERY (fun (_, (p, _)) => stack_asm_remove c p) prog ∧
          int_offset_ok (asm_config.addr_offset c) (int_of_num 0) ∧
            good_dimindex α ∧
              arch_width_bits aw = dimindex α ∧
                arch_width_bits (arch_wordsize (asm_config.ISA c)) = dimindex α ∧
                  (∀ (n : Nat),
                      n ≤ max_stack_alloc →
                        asm_config.valid_imm c (Sum.inl asm.Sub) (int_of_num (n * arch_bytes aw)) ∧
                          asm_config.valid_imm c (Sum.inl asm.Add) (int_of_num (n * arch_bytes aw))) ∧
                    asm_config.valid_imm c (Sum.inl asm.Add) (int_of_num 4) ∧
                      asm_config.valid_imm c (Sum.inl asm.Add) (int_of_num 8) ∧
                        (∀ (s : store_name), int_offset_ok (asm_config.addr_offset c) (store_offset aw s)) ∧
                          reg_name 7 c ∧ reg_name (k + 2) c ∧ reg_name (k + 1) c ∧ reg_name k c ∧ ¬k = 0 →
      EVERY (fun (_, (p, _)) => stack_asm_name c p)
        (compile aw jump (asm_config.addr_offset c) gen_gc max_heap k start prog) := by
  rintro ⟨hp, hr, h0, _, hw, hc, hi, h4, h8, hs, h7, h2, h1, hk, hn⟩
  have hb : c.valid_imm (.inl .Add) (int_of_num (arch_bytes aw)) := by
    cases aw
    · exact h4
    · exact h8
  have hwc : arch_width_bits aw = asm.isa_bits c := hw.trans hc.symm
  have hr1 : reg_name 1 c := by unfold reg_name at *; omega
  refine ⟨⟨Aux.M20PartJ.init_names c aw k gen_gc max_heap hwc h0 hb h7 h2 h1 hk,
    trivial, trivial⟩, ⟨hr1, trivial⟩, ⟨hr1, trivial⟩, ?_⟩
  change EVERY _ (MAP (prog_comp aw jump c.addr_offset k) prog)
  induction prog with
  | nil => trivial
  | cons x xs ih =>
    rcases x with ⟨n,p,md⟩
    exact ⟨Aux.M20PartJ.comp_name c aw jump k hwc h0 hi hs h2 h1 hk hn p hp.1 hr.1,
      ih hp.2 hr.2⟩

/- HOL4: ∀n n0. call_args (upshift aw n n0) 1 2 3 4 0 ∧ call_args (downshift aw n n0) 1 2 3 4 0 -/
theorem upshift_downshift_call_args (aw : arch_width) (n : Nat) (n0 : Nat) :
    call_args (upshift aw n n0) 1 2 3 4 0 ∧ call_args (downshift aw n n0) 1 2 3 4 0 := by
  induction n0 using Nat.strongRecOn with
  | ind i ih =>
    rw [upshift, downshift]
    split
    · exact ⟨trivial, trivial⟩
    · have h := ih (i - max_stack_alloc) (by unfold max_stack_alloc at *; omega)
      exact ⟨⟨trivial, h.1⟩, trivial, h.2⟩

/- HOL4: compile aw jump off gen_gc n k pos p = p' ∧ EVERY (λp. call_args p 1 2 3 4 0) (MAP (FST ∘ SND) p) ⇒
  EVERY (λp. call_args p 1 2 3 4 0) (MAP (FST ∘ SND) p') -/
theorem stack_remove_call_args (aw : arch_width) (jump : Prop) (off : Int × Int) (gen_gc : Prop) (n : Nat) (k : Nat) (pos : Nat) (p : List (Nat × prog × metadata)) (p' : List (Nat × prog × metadata)) :
    compile aw jump off gen_gc n k pos p = p' ∧ EVERY (fun p => call_args p 1 2 3 4 0) (MAP (Prod.fst ∘ Prod.snd) p) →
      EVERY (fun p => call_args p 1 2 3 4 0) (MAP (Prod.fst ∘ Prod.snd) p') := by
  rintro ⟨rfl, h⟩
  simp only [compile, stack_remove.init_stubs, List.cons_append, List.nil_append, MAP,
    List.map_cons, Function.comp_apply, EVERY, call_args, halt_inst, Aux.M20PartJ.init_args, true_and]
  induction p with
  | nil => trivial
  | cons x xs ih =>
    rcases x with ⟨i,q,md⟩
    simp only [MAP, List.map_cons, Function.comp_apply, EVERY, prog_comp, Aux.M20PartJ.args_comp] at h ⊢
    exact ⟨h.1, ih h.2⟩

end stack_removeProof
