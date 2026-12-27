import CakeML.Aux.M20PartI.Control

noncomputable section
namespace Aux.M20PartI
open Classical HOL
open asm (arch_bytes arch_shift arch_width arch_width_bits int_offset_ok)
open backend_common (metadata stack_num_stubs word_shift)
open ffi (FFI_return call_FFI ffi_state ffiname)
open misc (good_dimindex read_bytearray word_list word_list_exists)
open set_sep (STAR emp fun2set one)
open sptree (lookup domain)
open stackLang stackSem
open stackProps (reg_bound reg_bound_inst)
open stack_remove (comp compile copy_loop downshift halt_inst max_stack_alloc prog_comp stack_alloc stack_err_lab stack_free store_list store_offset upshift word_offset)
open wordSem (Loc Word buffer code_buffer_install mem_load_byte_aux word_loc write_bytearray)
open Aux.M5PartB

/-- The store interpretation supplied by the translation. -/
structure View where
  slots : ∀ {α β : Type}, word α → fmap store_name (word_loc β) → (word α × word_loc β → Prop) → Prop
  valid : ∀ {α : Type}, Option (word_loc α) → Prop
  ptr : ∀ {α : Type} [Nonempty α], Option (word_loc α) → word α

def region {α β : Type} (m : α → β) (d : set α) (s : set (α × β)) := s = fun2set (m,d)

def codes {α : Type} (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat)
    (s t : spt (prog × α)) : Prop :=
  (∀ n x, lookup n s = some x → reg_bound x.1 k ∧
    lookup n t = some (comp aw jump off k x.1,x.2)) ∧
  domain t = UNION (domain s) (INSERT 0 (INSERT 1 (INSERT 2 EMPTY)))

variable {α β γ : Type} [Nonempty α] (M : View)

def bp (s : state α β γ) :=
  word_lsl (M.ptr (FLOOKUP s.store BitmapBase)) (word_shift (dimindex α))

def items (s : state α β γ) := s.bitmaps ++ s.data_buffer.buffer

def atIndex (a : word α) (i : Nat) := word_add a (word_mul bytes_in_word (n2w i))

def heap (s : state α β γ) (base : word α) :=
  STAR (STAR (STAR (STAR (region s.memory s.mdomain)
    (word_list (bp M s) (MAP Word (items s))))
    (word_list_exists (atIndex (bp M s) (items s).length) s.data_buffer.space_left))
    (M.slots base s.store)) (word_list base s.stack)

def baseOk (k : Nat) (s t : state α β γ) (b : word α) :=
  dimindex α / 8 * max_stack_alloc ≤ w2n b ∧
  w2n b + w2n (bytes_in_word : word α) * s.stack.length < dimword α ∧
  FLOOKUP t.regs k = some (Word (atIndex b s.stack_space)) ∧
  heap M s b (fun2set (t.memory,t.mdomain))

def holds (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat)
    (s t : state α β γ) : Prop :=
  s.use_stack = true ∧ s.use_store = true ∧ ¬ t.use_stack = true ∧ ¬ t.use_store = true ∧
  ¬ t.use_alloc = true ∧ ¬ s.use_alloc = true ∧ (t.be = true) = (s.be = true) ∧
  t.gc_fun = s.gc_fun ∧ t.clock = s.clock ∧ t.ffi = s.ffi ∧ t.ffi_save_regs = s.ffi_save_regs ∧
  t.fp_regs = s.fp_regs ∧ t.code_buffer = s.code_buffer ∧ t.sh_mdomain = s.sh_mdomain ∧
  (s.compile = fun c p => t.compile c (MAP (prog_comp aw jump off k) p)) ∧
  (t.compile_oracle = fun n => PAIR_MAP I (PAIR_MAP (MAP (prog_comp aw jump off k)) I)
    (s.compile_oracle n)) ∧
  (∀ n i p md, MEM (i,p,md) (s.compile_oracle n).2.1 →
      reg_bound p k ∧ stack_num_stubs ≤ i+1) ∧
  good_dimindex α ∧ arch_width_bits aw = dimindex α ∧
  (∀ n, n < k → FLOOKUP t.regs n = FLOOKUP s.regs n) ∧
  codes aw jump off k s.code t.code ∧
  (∃ md, lookup stack_err_lab t.code = some (halt_inst (int_of_num 2),md)) ∧
  FLOOKUP t.regs (k+2) = FLOOKUP s.store CurrHeap ∧
  SUBSET (INSERT k (INSERT (k+1) (INSERT (k+2) EMPTY))) t.ffi_save_regs ∧
  M.valid (FLOOKUP s.store BitmapBase) ∧ s.stack_space ≤ s.stack.length ∧
  s.data_buffer.position = atIndex (bp M s) s.bitmaps.length ∧
  match FLOOKUP t.regs (k+1) with
  | none => False
  | some v => match v with
    | .Word b => baseOk M k s t b
    | .Loc _ _ => False

/-- Inputs to the simulation from the translated theory. Passing these as a
    record lets this file precede that theory in the import order. -/
structure Facts : Prop where
  bitmap : ∀ {α : Type} [Nonempty α] (x : Option (word_loc α)), M.valid x → x = some (Word (M.ptr x))
  call_FFI_LENGTH : ∀ {α : Type} (s : ffi_state α) (i : ffiname) (conf : List (word (Fin 8))) (xs : List (word (Fin 8))) (n : ffi_state α) (ys : List (word (Fin 8))),
      call_FFI s i conf xs = FFI_return n ys → LENGTH ys = LENGTH xs
  bytes_in_word_word_shift : ∀ {α : Type} (n : word α),
      good_dimindex α ∧ w2n (bytes_in_word : word α) * w2n n < dimword α →
        word_lsr (word_mul bytes_in_word n) (word_shift (dimindex α)) = n
  arch_size : ∀ (aw : arch_width),
      arch_bytes aw = arch_width_bits aw / 8 ∧ arch_shift aw = word_shift (arch_width_bits aw)
  word_offset_eq : ∀ {α : Type} (aw : arch_width) (n : Nat),
      arch_width_bits aw = dimindex α → (i2w (word_offset aw n) : word α) = word_mul bytes_in_word (n2w n)
  state_rel_get_var : ∀ {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (n : Nat),
      holds M aw jump off k s t ∧ n < k → get_var n s = get_var n t
  state_rel_IMP : ∀ {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t1 : state α β γ),
      holds M aw jump off k s t1 → holds M aw jump off k (dec_clock s) (dec_clock t1)
  find_code_lemma : ∀ {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t1 : state α β γ) (dest : Nat ⊕ Nat) (x : prog),
      holds M aw jump off k s t1 ∧
          (match dest with
            | .inl _ => True
            | .inr i => i < k) ∧
            find_code dest (state.regs s) (state.code s) = some x →
        find_code dest (state.regs t1) (state.code t1) = some (comp aw jump off k x) ∧ reg_bound x k
  find_code_lemma2 : ∀ {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t1 : state α β γ) (dest : Nat ⊕ Nat) (x1 : Nat) (x : prog),
      holds M aw jump off k s t1 ∧
          (match dest with
            | .inl _ => True
            | .inr i => i < k) ∧
            find_code dest (fdomsub (state.regs s) x1) (state.code s) = some x →
        find_code dest (fdomsub (state.regs t1) x1) (state.code t1) = some (comp aw jump off k x) ∧ reg_bound x k
  state_rel_set_var : ∀ {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t1 : state α β γ) (v : Nat) (x : word_loc α),
      holds M aw jump off k s t1 ∧ v < k → holds M aw jump off k (set_var v x s) (set_var v x t1)
  word_store_CurrHeap : ∀ {δ γ β α : Type} (base : word α) (s : state β γ δ) (x : word_loc β),
      M.slots base (FUPDATE (state.store s) (CurrHeap, x)) = M.slots base (state.store s)
  read_bytearray_IMP_read_bytearray : ∀ {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (n : Nat) (a : word α) (k : Nat) (s : state α β γ) (t : state α β γ) (x : List (word (Fin 8))),
      holds M aw jump off k s t ∧
          read_bytearray a n (mem_load_byte_aux (state.memory s) (state.mdomain s) (state.be s = true)) = some x →
        read_bytearray a n (mem_load_byte_aux (state.memory t) (state.mdomain t) (state.be t = true)) = some x
  code_buffer_install_IMP_code_buffer_install : ∀ {φ ε δ γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (ptr : Option (word_loc α)) (len : Option (word_loc δ)) (cptr : Option (word_loc δ)) (cb : buffer δ φ) (bytes : List (word (Fin 8))) (cb' : buffer δ ε),
      holds M aw jump off k s t ∧
          code_buffer_install ptr len cptr (mem_load_byte_aux (state.memory s) (state.mdomain s) (state.be s = true)) cb =
            some (bytes, cb') →
        code_buffer_install ptr len cptr (mem_load_byte_aux (state.memory t) (state.mdomain t) (state.be t = true)) cb =
          some (bytes, cb')
  write_bytearray_lemma : ∀ {α : Type} (new_bytes : List (word (Fin 8))) (a : word α) (m1 : word α → word_loc α) (d1 : word α → Prop) (be : Prop) (x : List (word (Fin 8))) (p : (word α × word_loc α → Prop) → Prop) (m : word α → word_loc α) (d : word α → Prop),
      STAR (region m1 d1) p (fun2set (m, d)) ∧ read_bytearray a (LENGTH new_bytes) (mem_load_byte_aux m1 d1 be) = some x →
        STAR (region (write_bytearray a new_bytes m1 d1 be) d1) p (fun2set (write_bytearray a new_bytes m d be, d))
  state_rel_get_var_k : ∀ {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ),
      holds M aw jump off k s t →
        ∃ c,
          arch_width_bits aw = dimindex α ∧
            get_var (k + (1 : Nat)) t = some (Word c) ∧
              dimindex α / (8 : Nat) * max_stack_alloc ≤ w2n c ∧
                w2n c + w2n (bytes_in_word : word α) * LENGTH (state.stack s) < dimword α ∧
                  get_var k t = some (Word (word_add c (word_mul bytes_in_word (n2w (state.stack_space s))))) ∧
                    STAR
                      (STAR
                        (STAR
                          (STAR (region (state.memory s) (state.mdomain s))
                            (word_list
                              (word_lsl (M.ptr (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                              (APPEND (MAP Word (state.bitmaps s)) (MAP Word (buffer.buffer (state.data_buffer s))))))
                          (word_list_exists
                            (word_add
                              (word_lsl (M.ptr (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                              (word_mul bytes_in_word
                                (n2w (LENGTH (buffer.buffer (state.data_buffer s)) + LENGTH (state.bitmaps s)))))
                            (buffer.space_left (state.data_buffer s))))
                        (M.slots c (state.store s)))
                      (word_list c (state.stack s)) (fun2set (state.memory t, state.mdomain t))
  evaluate_stack_alloc : ∀ {α β γ : Type} [Nonempty α] (off : Int × Int) (aw : arch_width) (jump : Prop) (k : Nat) (n : Nat) (r : Option (result α)) (s : state α β γ) (s2 : state α β γ) (t1 : state α β γ),
      evaluate (StackAlloc n, s) = (r, s2) ∧ ¬r = some result.Error ∧ holds M aw jump off k s t1 →
        ∃ ck t2,
          evaluate (stack_alloc aw jump k n, { t1 with clock := ck + state.clock t1 }) = (r, t2) ∧
            if ∀ (w : word_loc α), ¬r = some (result.Halt w) then holds M aw jump off k s2 t2
            else state.ffi t2 = state.ffi s2
  state_rel_inst : ∀ {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (i : asm.inst) (s' : state α β γ),
      holds M aw jump off k s t ∧ reg_bound_inst i k ∧ stackSem.inst i s = some s' →
        ∃ t', stackSem.inst i t = some t' ∧ holds M aw jump off k s' t'
  state_rel_stack_store : ∀ {α β γ : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (st : List (word_loc α)) (b : word α) (n : Nat) (a : word α) (x : word_loc α),
      holds M aw jump off k s t ∧
          st = state.stack s ∧
            FLOOKUP (state.regs t) k = some (Word b) ∧
              state.stack_space s + n < LENGTH st ∧ word_add b (word_mul bytes_in_word (n2w n)) = a →
        holds M aw jump off k { s with stack := LUPDATE x (n + state.stack_space s) st }
          { t with memory := UPDATE a x (state.memory t) }
  lsl_word_shift : ∀ {α : Type} (w : word α),
      good_dimindex α → word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word
  code_rel_loc_check : ∀ {α : Type} (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (c1 : spt (prog × α)) (c2 : spt (prog × α)) (l1 : Nat) (l2 : Nat),
      codes aw jump off k c1 c2 ∧ loc_check c1 (l1, l2) → loc_check c2 (l1, l2)
  evaluate_stack_free : ∀ {α β γ : Type} [Nonempty α] (jump : Prop) (off : Int × Int) (aw : arch_width) (k : Nat) (n : Nat) (r : Option (result α)) (s : state α β γ) (s2 : state α β γ) (t1 : state α β γ),
      evaluate (StackFree n, s) = (r, s2) ∧ ¬r = some result.Error ∧ holds M aw jump off k s t1 →
        ∃ ck t2,
          evaluate (stack_free aw k n, { t1 with clock := ck + state.clock t1 }) = (r, t2) ∧ holds M aw jump off k s2 t2
  evaluate_upshift : ∀ {γ β α : Type} (aw : arch_width) (r : Nat) (n : Nat) (st : state α β γ) (w : word α),
      FLOOKUP (state.regs st) r = some (Word w) →
        evaluate (upshift aw r n, st) =
          (none, { st with regs := FUPDATE (state.regs st) (r, Word (word_add w (i2w (word_offset aw n)))) })
  evaluate_downshift : ∀ {γ β α : Type} (aw : arch_width) (r : Nat) (n : Nat) (st : state α β γ) (w : word α),
      FLOOKUP (state.regs st) r = some (Word w) →
        evaluate (downshift aw r n, st) =
          (none, { st with regs := FUPDATE (state.regs st) (r, Word (word_sub w (i2w (word_offset aw n)))) })
  name_cases : ∀ (name : store_name), ¬name = CurrHeap → MEM name store_list
  mem_load_lemma : ∀ {β γ α : Type} [Nonempty α] (aw : arch_width) (name : store_name) (s : state α γ β) (x : word_loc α) (c : word α) (t1 : state α γ β),
      arch_width_bits aw = dimindex α ∧
          MEM name store_list ∧
            FLOOKUP (state.store s) name = some x ∧
              STAR
                (STAR
                  (STAR
                    (STAR (region (state.memory s) (state.mdomain s))
                      (word_list (word_lsl (M.ptr (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                        (APPEND (MAP Word (state.bitmaps s)) (MAP Word (buffer.buffer (state.data_buffer s))))))
                    (word_list_exists
                      (word_add (word_lsl (M.ptr (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                        (word_mul bytes_in_word
                          (n2w (LENGTH (buffer.buffer (state.data_buffer s)) + LENGTH (state.bitmaps s)))))
                      (buffer.space_left (state.data_buffer s))))
                  (M.slots c (state.store s)))
                (word_list c (state.stack s)) (fun2set (state.memory t1, state.mdomain t1)) →
        mem_load (word_add c (i2w (store_offset aw name))) t1 = some x
  mem_load_lemma2 : ∀ {β γ ε δ α : Type} [Nonempty α] (aw : arch_width) (name : store_name) (s : state α δ ε) (c : word α) (t1 : state α γ β),
      arch_width_bits aw = dimindex α ∧
          MEM name store_list ∧
            STAR
              (STAR
                (STAR
                  (STAR (region (state.memory s) (state.mdomain s))
                    (word_list (word_lsl (M.ptr (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                      (APPEND (MAP Word (state.bitmaps s)) (MAP Word (buffer.buffer (state.data_buffer s))))))
                  (word_list_exists
                    (word_add (word_lsl (M.ptr (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                      (word_mul bytes_in_word
                        (n2w (LENGTH (buffer.buffer (state.data_buffer s)) + LENGTH (state.bitmaps s)))))
                    (buffer.space_left (state.data_buffer s))))
                (M.slots c (state.store s)))
              (word_list c (state.stack s)) (fun2set (state.memory t1, state.mdomain t1)) →
        IN (word_add c (i2w (store_offset aw name))) (state.mdomain t1)
  store_write_lemma : ∀ {γ β α : Type} [Nonempty α] (aw : arch_width) (name : store_name) (s : state α β γ) (c : word α) (m : word α → word_loc α) (d : word α → Prop) (x : word_loc α),
      arch_width_bits aw = dimindex α ∧
          MEM name store_list ∧
            STAR
              (STAR
                (STAR
                  (STAR (region (state.memory s) (state.mdomain s))
                    (word_list (word_lsl (M.ptr (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                      (APPEND (MAP Word (state.bitmaps s)) (MAP Word (buffer.buffer (state.data_buffer s))))))
                  (word_list_exists
                    (word_add (word_lsl (M.ptr (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                      (word_mul bytes_in_word
                        (n2w (LENGTH (buffer.buffer (state.data_buffer s)) + LENGTH (state.bitmaps s)))))
                    (buffer.space_left (state.data_buffer s))))
                (M.slots c (state.store s)))
              (word_list c (state.stack s)) (fun2set (m, d)) →
        STAR
          (STAR
            (STAR
              (STAR (region (state.memory s) (state.mdomain s))
                (word_list (word_lsl (M.ptr (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                  (APPEND (MAP Word (state.bitmaps s)) (MAP Word (buffer.buffer (state.data_buffer s))))))
              (word_list_exists
                (word_add (word_lsl (M.ptr (FLOOKUP (state.store s) BitmapBase)) (word_shift (dimindex α)))
                  (word_mul bytes_in_word (n2w (LENGTH (buffer.buffer (state.data_buffer s)) + LENGTH (state.bitmaps s)))))
                (buffer.space_left (state.data_buffer s))))
            (M.slots c (FUPDATE (state.store s) (name, x))))
          (word_list c (state.stack s)) (fun2set (UPDATE (word_add c (i2w (store_offset aw name))) x m, d))
  copy_loop_thm : ∀ {α β γ δ : Type} (t1 : Nat) (t2 : Nat) (aw : arch_width) (rest : (word α × word_loc α → Prop) → Prop) (i : Nat) (a : word α) (off : word α) (bs : List (word α)) (d : word α → Prop) (m : word α → word_loc α) (dm : word α → Prop) (_i1 : δ) (a1 : word α) (m1 : word α → word_loc α) (x : word α) (t : state α β γ),
      copy_words i a off bs d m = some (a1, m1) ∧
          ALL_DISTINCT [1, 2, 3, t1, t2] ∧
            dm = state.mdomain t ∧
              good_dimindex α ∧
                arch_width_bits aw = dimindex α ∧
                  SUBSET d dm ∧
                    get_var 2 t = some (Word a) ∧
                      get_var 3 t = some (Word off) ∧
                        get_var t2 t = some (Word (word_add x (word_mul bytes_in_word (n2w i)))) ∧
                          STAR (STAR (word_list x (MAP Word bs)) rest) (region m d) (fun2set (state.memory t, dm)) →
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
            STAR (STAR (word_list x (MAP Word bs)) rest) (region m1 d) (fun2set (m2, dm))
  state_rel_lookup_code : ∀ {γ β α : Type} [Nonempty α] (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (s : state α β γ) (t : state α β γ) (dest : Nat) (prog : stackLang.prog) (md : metadata),
      holds M aw jump off k s t ∧ lookup dest (state.code s) = some (prog, md) →
        lookup dest (state.code t) = some (comp aw jump off k prog, md) ∧ reg_bound prog k


variable {α β γ : Type} [Nonempty α]  {aw : arch_width}
  {jump : Prop} {off : Int × Int} {k : Nat} {s t : state α β γ}
variable {M}

theorem links (D : Facts M) :
    Links (holds (α := α) (β := β) (γ := γ) M aw jump off k) aw jump off k where
  clk h := h.2.2.2.2.2.2.2.2.1
  ffi h := h.2.2.2.2.2.2.2.2.2.1
  dec h := D.state_rel_IMP _ _ _ _ _ _ h
  get h n := (D.state_rel_get_var _ _ _ _ _ _ _ ⟨h,n⟩).symm
  setReg x h n := D.state_rel_set_var _ _ _ _ _ _ _ x ⟨h,n⟩
  code h e := D.state_rel_lookup_code _ _ _ _ _ _ _ _ _ ⟨h,e⟩
  find {s t d p} h b e := D.find_code_lemma _ _ _ _ _ _ d _ ⟨h,by cases d <;> exact b,e⟩
  findSub {s t d p} n h b e := D.find_code_lemma2 _ _ _ _ _ _ d n _ ⟨h,by cases d <;> exact b,e⟩

theorem layoutOf (h : holds M aw jump off k s t) :
    ∃ b, FLOOKUP t.regs (k+1) = some (Word b) ∧ baseOk M k s t b := by
  have l := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases e : FLOOKUP t.regs (k+1) with
  | none => rw [e] at l; exact False.elim l
  | some v =>
    rw [e] at l
    cases v with
    | Loc => exact False.elim l
    | Word b => exact ⟨b,rfl,l⟩

theorem holdsFfi (h : holds M aw jump off k s t) (f : ffi_state γ) :
    holds M aw jump off k {s with ffi := f} {t with ffi := f} := by
  obtain ⟨us,ust,nus,nust,na,na',be,gc,clk,ffi,save,fp,cb,sh,compile,oracle,goodCode,gd,width,regs,code,err,cur,saved,bitmap,space,pos,layout⟩ := h
  exact ⟨us,ust,nus,nust,na,na',be,gc,clk,rfl,save,fp,cb,sh,compile,oracle,goodCode,gd,width,
    regs,code,err,cur,saved,bitmap,space,pos,layout⟩

omit [Nonempty α]

theorem atSucc (a : word α) (i : Nat) :
    atIndex a (i+1) = atIndex a i + bytes_in_word := by
  simp [atIndex,word_mul,word_add,n2w,BitVec.ofNat_add,BitVec.mul_add,BitVec.add_assoc]

theorem atAdd (a : word α) (i j : Nat) :
    atIndex a (i+j) = atIndex (atIndex a i) j := by
  simp only [atIndex,word_mul,word_add,n2w,BitVec.ofNat_add,BitVec.mul_add,BitVec.add_assoc]

theorem listRead {xs : List β} [Nonempty β] {a : word α} {m : word α → β} {d : set (word α)}
    {p : set (set (word α × β))} {i : Nat}
    (h : STAR (word_list a xs) p (fun2set (m,d))) (hi : i < xs.length) :
    fun2set (m,d) (atIndex a i,EL i xs) := by
  induction xs generalizing i p a with
  | nil => simp at hi
  | cons x xs ih =>
    rw [word_list,starAssoc] at h
    cases i with
    | zero =>
      obtain ⟨u,hu,sub⟩ := graphSubset h
      have e : u (a,x) := by rw [show u = _ from hu]; exact Or.inl rfl
      rw [show atIndex a 0 = a by simp [atIndex,word_mul,word_add,n2w]]
      exact sub _ e
    | succ i =>
      rw [← starAssoc,rotate] at h
      have eq : atIndex a (i+1) = atIndex (a+bytes_in_word) i := by
        simp only [atIndex,word_mul,word_add,n2w,BitVec.ofNat_add,BitVec.mul_add,
          BitVec.mul_one,BitVec.add_assoc]
        rw [BitVec.add_comm bytes_in_word]
      rw [eq]
      exact ih h (Nat.lt_of_succ_lt_succ hi)
end Aux.M20PartI
