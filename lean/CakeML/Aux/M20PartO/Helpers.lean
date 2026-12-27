import CakeML.Compiler.Backend.StackToLab
import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.Semantics.LabProps

namespace Aux.M20PartO
open HOL stackLang

-- Separate the optional return and handler so each child gets its own hypothesis.
theorem progInduction {motive : prog → Prop}
    (skip : motive .Skip)
    (inst : ∀ i, motive (.Inst i))
    (get : ∀ i s, motive (.Get i s))
    (set : ∀ s i, motive (.Set s i))
    (heap : ∀ b r s, motive (.OpCurrHeap b r s))
    (tail : ∀ d, motive (.Call none d none))
    (handler : ∀ d q x y, motive q → motive (.Call none d (some (q,x,y))))
    (call : ∀ p a b c d, motive p → motive (.Call (some (p,a,b,c)) d none))
    (both : ∀ p a b c d q x y, motive p → motive q →
      motive (.Call (some (p,a,b,c)) d (some (q,x,y))))
    (seq : ∀ p q, motive p → motive q → motive (.Seq p q))
    (branch : ∀ c r i p q, motive p → motive q → motive (.If c r i p q))
    (loop : ∀ p, motive p → motive (.Loop p))
    (jump : ∀ a b c, motive (.JumpLower a b c))
    (alloc : ∀ n, motive (.Alloc n))
    (store : ∀ a b c, motive (.StoreConsts a b c))
    (raise : ∀ r, motive (.Raise r))
    (ret : ∀ r, motive (.Return r))
    (brk : ∀ r, motive (.Break r))
    (cont : ∀ r, motive (.Continue r))
    (ffi : ∀ s a b c d e, motive (.FFI s a b c d e))
    (tick : motive .Tick)
    (loc : ∀ a b c, motive (.LocValue a b c))
    (install : ∀ a b c d e f, motive (.Install a b c d e f))
    (shmem : ∀ op r a w, motive (.ShMemOp op r (.Addr a w)))
    (buffer : ∀ a b, motive (.DataBufferWrite a b))
    (raw : ∀ a, motive (.RawCall a))
    (sa : ∀ a, motive (.StackAlloc a))
    (sf : ∀ a, motive (.StackFree a))
    (ss : ∀ a b, motive (.StackStore a b))
    (ssa : ∀ a b, motive (.StackStoreAny a b))
    (sl : ∀ a b, motive (.StackLoad a b))
    (sla : ∀ a b, motive (.StackLoadAny a b))
    (sgs : ∀ a, motive (.StackGetSize a))
    (sst : ∀ a, motive (.StackSetSize a))
    (bitmap : ∀ a b, motive (.BitmapLoad a b))
    (halt : ∀ a, motive (.Halt a)) (p : prog) : motive p := by
  induction p using (_root_.measure prog_size).wf.induction with
  | h p ih =>
    cases p with
    | Call r d h =>
      rcases r with _ | ⟨p,a,b,c⟩ <;> rcases h with _ | ⟨q,x,y⟩
      · exact tail _
      · apply handler; apply ih; (change prog_size _ < prog_size _; simp [prog_size]); omega
      · apply call; apply ih; (change prog_size _ < prog_size _; simp [prog_size]); omega
      · apply both <;> apply ih <;> (change prog_size _ < prog_size _; simp [prog_size]) <;> omega
    | ShMemOp op r a => cases a; exact shmem _ _ _ _
    | Skip => apply skip
    | Inst => apply inst
    | Get => apply get
    | Set => apply set
    | OpCurrHeap => apply heap
    | Seq => apply seq <;> apply ih <;> (change prog_size _ < prog_size _; simp [prog_size]) <;> omega
    | If => apply branch <;> apply ih <;> (change prog_size _ < prog_size _; simp [prog_size]) <;> omega
    | Loop => apply loop <;> apply ih <;> (change prog_size _ < prog_size _; simp [prog_size]) <;> omega
    | JumpLower => apply jump
    | Alloc => apply alloc
    | StoreConsts => apply store
    | Raise => apply raise
    | Return => apply ret
    | Break => apply brk
    | Continue => apply cont
    | FFI => apply ffi
    | Tick => apply tick
    | LocValue => apply loc
    | Install => apply install
    | DataBufferWrite => apply buffer
    | RawCall => apply raw
    | StackAlloc => apply sa
    | StackFree => apply sf
    | StackStore => apply ss
    | StackStoreAny => apply ssa
    | StackLoad => apply sl
    | StackLoadAny => apply sla
    | StackGetSize => apply sgs
    | StackSetSize => apply sst
    | BitmapLoad => apply bitmap
    | Halt => apply halt

open stackProps

theorem shifts (aw : asm.arch_width) (k n : Nat) :
    no_shmemop (stack_remove.upshift aw k n) ∧ no_shmemop (stack_remove.downshift aw k n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [stack_remove.upshift, stack_remove.downshift]
    by_cases h : n ≤ stack_remove.max_stack_alloc
    · simp [h, no_shmemop]
    · simpa [h, no_shmemop] using ih (n - stack_remove.max_stack_alloc)
        (by unfold stack_remove.max_stack_alloc at *; omega)

theorem gcSafe (aw : asm.arch_width) (conf : data_to_word.config) :
    no_install (stack_alloc.word_gc_code aw conf) ∧ no_shmemop (stack_alloc.word_gc_code aw conf) := by
  unfold stack_alloc.word_gc_code
  split
  · repeat' constructor
  · repeat' constructor
  · unfold stack_alloc.word_gc_partial_or_full
    split <;> repeat' constructor

theorem storeSafe (aw : asm.arch_width) (a t : Nat) (xs : List (Sum Int Nat)) :
    no_install (stack_remove.store_list_code aw a t xs) ∧
    no_shmemop (stack_remove.store_list_code aw a t xs) := by
  induction xs with
  | nil => repeat' constructor
  | cons x xs ih =>
    cases x <;> constructor <;>
      first | exact ⟨by repeat' constructor, ih.1⟩ | exact ⟨by repeat' constructor, ih.2⟩

theorem initSafe (aw : asm.arch_width) (g : Prop) (mh k : Nat) :
    no_install (stack_remove.init_code aw g mh k) ∧
    no_shmemop (stack_remove.init_code aw g mh k) := by
  constructor
  · repeat' first | exact (storeSafe _ _ _ _).1 | constructor
  · repeat' first | exact (storeSafe _ _ _ _).2 | constructor

open misc (app_list append)
open labLang (line sec Section Asm LabAsm ShareMem)
open labSem (asm_fetch_aux)

theorem everyConcat {α : Type} (P : α → Prop) (xs ys : List α) :
    EVERY P (xs ++ ys) ↔ EVERY P xs ∧ EVERY P ys := by
  induction xs <;> simp_all [EVERY, and_assoc]

theorem everyAppend (P : line → Prop) (xs ys : app_list line) :
    EVERY P (append (.Append xs ys)) ↔ EVERY P (append xs) ∧ EVERY P (append ys) := by
  rw [(misc.append_thm (γ := line) xs ys ([] : List line)).1, everyConcat]

theorem everyLeaf (P : line → Prop) (xs : List line) :
    EVERY P (append (.List xs)) ↔ EVERY P xs := by simp [append, misc.append_aux]

theorem fetchCons (P : line → Prop) (ls : List sec) (k : Nat) (md : backend_common.metadata)
    (xs : List line) (hx : EVERY P xs)
    (ht : ∀ pos ln, asm_fetch_aux pos ls = some ln → P ln) :
    ∀ pos ln, asm_fetch_aux pos (Section k xs md :: ls) = some ln → P ln := by
  induction xs with
  | nil => simpa only [asm_fetch_aux] using ht
  | cons x xs ih =>
    intro pos ln he
    rw [asm_fetch_aux] at he
    split at he
    · exact ih hx.2 _ _ he
    · split at he
      · cases he
        exact hx.1
      · exact ih hx.2 _ _ he

theorem jumpShare (d : Sum Nat Nat) :
    ∀ op r a bytes len, stack_to_lab.compile_jump d ≠ Asm (ShareMem op r a) bytes len := by
  cases d <;> simp [stack_to_lab.compile_jump]

theorem jumpInstall (d : Sum Nat Nat) :
    ∀ w bytes len, stack_to_lab.compile_jump d ≠ LabAsm labLang.Install w bytes len := by
  cases d <;> simp [stack_to_lab.compile_jump]

open stack_rawcall (comp_top collect_info)
open backend_common (metadata)

-- Shared-memory preservation for the two passes before stack removal.
theorem rawSafe (i : num_map Nat) (p : prog) :
    no_shmemop p → no_shmemop (stack_rawcall.comp i p) := by
  induction p using Aux.M20PartO.progInduction <;>
    simp only [stack_rawcall.comp, no_shmemop] at *
  case seq =>
    unfold stack_rawcall.comp_seq
    split
    · split
      · simp only [no_shmemop]; grind
      · split
        · intro; trivial
        · split <;> intro <;> repeat' constructor
    · simp only [no_shmemop]; grind
  all_goals grind

theorem rawTopSafe (i : num_map Nat) (p : prog) :
    no_shmemop p → no_shmemop (comp_top i p) := by
  cases p <;> simp only [comp_top] <;> try exact rawSafe i _
  all_goals exact fun h => ⟨rawSafe i _ h.1, rawSafe i _ h.2⟩

theorem rawCompileSafe (prog : List (Nat × prog × metadata)) :
    EVERY (fun x => no_shmemop x.2.1) prog →
      EVERY (fun x => no_shmemop x.2.1) (stack_rawcall.compile prog) := by
  unfold stack_rawcall.compile
  generalize collect_info prog _ = i
  induction prog with
  | nil => simp [EVERY]
  | cons x xs ih =>
    rcases x with ⟨n, p, md⟩
    simp only [List.map_cons, EVERY] at *
    exact fun h => ⟨rawTopSafe i p h.1, ih h.2⟩

theorem allocSafe (n m : Nat) (p : prog) :
    no_shmemop p → no_shmemop (stack_alloc.comp n m p).1 := by
  induction p using Aux.M20PartO.progInduction generalizing m
  case store a b c => cases c <;> simp [stack_alloc.comp, no_shmemop]
  all_goals simp only [stack_alloc.comp, no_shmemop] at * <;> grind

theorem allocMapSafe (prog : List (Nat × prog × metadata)) :
    EVERY (fun x => no_shmemop x.2.1) prog →
      EVERY (fun x => no_shmemop x.2.1) (MAP stack_alloc.prog_comp prog) := by
  induction prog with
  | nil => simp [MAP, EVERY]
  | cons x xs ih =>
    rcases x with ⟨n, p, md⟩
    simp only [MAP, List.map_cons, EVERY, stack_alloc.prog_comp] at *
    exact fun h => ⟨allocSafe n _ p h.1, ih h.2⟩

theorem allocCompileSafe (aw : asm.arch_width) (conf : data_to_word.config)
    (prog : List (Nat × prog × metadata)) :
    EVERY (fun x => no_shmemop x.2.1) prog →
      EVERY (fun x => no_shmemop x.2.1) (stack_alloc.compile aw conf prog) := by
  intro h
  exact ⟨⟨(gcSafe aw conf).2, trivial⟩, allocMapSafe prog h⟩

end Aux.M20PartO
