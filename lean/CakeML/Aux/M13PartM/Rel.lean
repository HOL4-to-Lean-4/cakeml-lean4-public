/-
  Basic facts about the relations of `WordToStackProof.lean`.
-/
import CakeML.Aux.M13PartM.Defs

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

/-! ### `state_rel` as a structure -/

/-- The clause of `state_rel` about local variables. -/
def LocalsRel {α : Type} (k f f' : Nat) (regs : HOL.fmap Nat (word_loc α)) (frame : List (word_loc α))
    (locals : HOL.num_map (word_loc α)) : Prop :=
  ∀ n v, sptree.lookup n locals = some v →
      EVEN n ∧
      (if n / 2 < k then
         HOL.FLOOKUP regs (n / 2) = some v
       else
         misc.LLOOKUP frame (f - 1 - (n / 2 - k)) = some v ∧
           n / 2 < k + f')

/-- `state_rel` with named components. -/
structure SRel {α C F : Type} (ac : asm.asm_config) (k f f' : Nat)
    (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F)
    (lens : List Nat) (extra : Nat) : Prop where
  clock : s.clock = t.clock
  gc_fun : s.gc_fun = t.gc_fun
  permute : s.permute = (fun _ n => n)
  ffi : t.ffi = s.ffi
  use_stack : t.use_stack = true
  use_store : t.use_store = true
  use_alloc : t.use_alloc = true
  memory : t.memory = s.memory
  mdomain : t.mdomain = s.mdomain
  k4 : 4 < k
  sh_mdomain : t.sh_mdomain = s.sh_mdomain
  store : s.store = HOL.fdomsub t.store stackLang.Handler
  gc_ok : wordProps.gc_fun_ok t.gc_fun
  termdep : s.termdep = 0
  be : t.be = true ↔ s.be
  handler : HOL.FDOM t.store stackLang.Handler
  fp_regs : t.fp_regs = s.fp_regs
  data_buffer : t.data_buffer = s.data_buffer
  code_buffer : t.code_buffer = s.code_buffer
  compile : s.compile = (fun (bm0cfg : Nat × C)
      (progs : List (Nat × Nat × wordLang.prog × metadata)) =>
    let (qs, _fs, bm) :=
      word_to_stack.compile_word_to_stack ac false k progs
        (misc.app_list.Nil, bm0cfg.1)
    (t.compile bm0cfg.2 qs).map (fun bc =>
      (bc.1, (misc.append bm.1).map (fun n => HOL.n2w n), (bm.2, bc.2))))
  oracle : t.compile_oracle = (fun n =>
    let ((bm0, cfg), progs) := s.compile_oracle n
    let (qs, _fs, bm) :=
      word_to_stack.compile_word_to_stack ac false k progs
        (misc.app_list.Nil, bm0)
    (cfg, qs, (misc.append bm.1).map (fun x => HOL.n2w x)))
  oracle_ok : ∀ n,
    let ((bm0, _cfg), progs) := s.compile_oracle n
    (∀ p ∈ progs,
      wordConvs.post_alloc_conventions (HOL.dimindex α) k p.2.2.1) ∧
    (∀ p ∈ progs, wordConvs.flat_exp_conventions p.2.2.1) ∧
    (∀ p ∈ progs,
      p.1 ≠ wordLang.raise_stub_location ∧
      p.1 ≠ wordLang.store_consts_stub_location) ∧
    (n = 0 → bm0 = t.bitmaps.length)
  code_dom : sptree.domain t.code =
    HOL.INSERT wordLang.raise_stub_location
      (HOL.INSERT wordLang.store_consts_stub_location (sptree.domain s.code))
  code : ∀ n word_prog arg_count md,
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
        (sptree.lookup n s.stack_size).getD f0 = f0
  raise_stub : ∃ md, sptree.lookup wordLang.raise_stub_location t.code =
      some (word_to_stack.raise_stub false k, md)
  consts_stub : ∃ md, sptree.lookup wordLang.store_consts_stub_location t.code =
      some (word_to_stack.store_consts_stub k, md)
  good : misc.good_dimindex α
  isa : asm.isa_bits ac = HOL.dimindex α
  dim8 : 8 ≤ HOL.dimindex α
  bufs : t.bitmaps.length + s.data_buffer.buffer.length +
      s.data_buffer.space_left + 1 < HOL.dimword α
  bm1 : 1 ≤ t.bitmaps.length
  bmhd : HOL.HD t.bitmaps = HOL.n2w 4
  sp : t.stack_space + f ≤ t.stack.length
  slen : t.stack.length < HOL.dimword α
  ff : if f' = 0 then f = 0 else f = f' + 1
  wf : sptree.wf s.locals
  size : stack_size_rel f s.locals_size s.stack_limit s.stack_max s.stack
    t.stack t.stack_space extra
  stack : stack_rel k s.handler s.stack (HOL.FLOOKUP t.store stackLang.Handler)
     ((t.stack.drop (t.stack_space + extra)).drop f) t.stack.length t.bitmaps lens
  locals : LocalsRel k f f' t.regs ((t.stack.drop (t.stack_space + extra)).take f) s.locals
  ptr : s.ptr_eq_oracle = none

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s : wordSem.state α (Nat × C) F} {t : stackSem.state α C F}

theorem srel_iff : state_rel ac k f f' s t lens extra ↔ SRel ac k f f' s t lens extra := by
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,⟨h39,h40⟩,h41⟩
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41⟩
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h4,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,⟨h39,h40⟩,h41⟩

end

/-! ### lists -/

theorem LASTN_len {β : Type} (n : Nat) (l : List β) : (LASTN n l).length = min n l.length := by
  simp [LASTN]

theorem LASTN_cons {β : Type} {n : Nat} {l : List β} (x : β) (h : n ≤ l.length) :
    LASTN n (x :: l) = LASTN n l := by
  unfold LASTN
  rw [List.reverse_cons, List.take_append_of_le_length (by simpa using h)]

theorem LASTN_all {β : Type} {n : Nat} {l : List β} (h : l.length ≤ n) : LASTN n l = l := by
  unfold LASTN
  rw [List.take_of_length_le (by simpa using h), List.reverse_reverse]

theorem LASTN_drop {β : Type} (n : Nat) (l : List β) : LASTN n l = l.drop (l.length - n) := by
  unfold LASTN
  rw [List.take_reverse, List.reverse_reverse]

/-! ### `abs_stack` -/

theorem abs_none {α β : Type} {bm : List (word α)} {n l0 l} {xs : List (stack_frame β)} {st ls r}
    (h : abs_stack bm (.StackFrame n l0 l none :: xs) st ls = some r) :
    ∃ w st' bits ls' ys, st = w :: st' ∧ ls = bits.length :: ls' ∧ full_read_bitmap bm w = some bits ∧
      bits.length ≤ st'.length ∧ abs_stack bm xs (st'.drop bits.length) ls' = some ys ∧
      r = (none, bits, st'.take bits.length) :: ys := by
  cases st with
  | nil => simp [abs_stack] at h
  | cons w st =>
    cases ls with
    | nil => simp [abs_stack] at h
    | cons len ls =>
      rw [abs_stack] at h
      cases hb : full_read_bitmap bm w with
      | none => simp [hb] at h
      | some bits =>
        simp only [hb] at h
        split at h
        · simp at h
        · rename_i hc
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Decidable.not_not, Nat.not_lt] at hc
          obtain ⟨rfl, hc⟩ := hc
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨ys, h1, h2⟩ := h
          exact ⟨w, st, bits, ls, ys, rfl, rfl, hb, hc, h1, h2.symm⟩

theorem abs_some {α β : Type} {bm : List (word α)} {n l0 l o} {xs : List (stack_frame β)} {st ls r}
    (h : abs_stack bm (.StackFrame n l0 l (some o) :: xs) st ls = some r) :
    ∃ loc hv w st' bits ls' ys, st = .Word 1 :: loc :: hv :: w :: st' ∧ ls = bits.length :: ls' ∧
      full_read_bitmap bm w = some bits ∧
      bits.length ≤ st'.length ∧ abs_stack bm xs (st'.drop bits.length) ls' = some ys ∧
      r = (some (loc,hv), bits, st'.take bits.length) :: ys := by
  cases st with
  | nil => simp [abs_stack] at h
  | cons w st =>
    cases ls with
    | nil => simp [abs_stack] at h
    | cons len ls =>
      rcases st with _ | ⟨loc, _ | ⟨hv, _ | ⟨w2, rest⟩⟩⟩
      · simp [abs_stack] at h
      · simp [abs_stack] at h
      · simp [abs_stack] at h
      rw [abs_stack] at h
      split at h
      · simp at h
      · rename_i h1
        have h1 : w = .Word 1 := by simpa using h1
        subst h1
        cases hb : full_read_bitmap bm w2 with
        | none => simp [hb] at h
        | some bits =>
          simp only [hb] at h
          split at h
          · simp at h
          · rename_i hc
            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Decidable.not_not, Nat.not_lt] at hc
            obtain ⟨rfl, hc⟩ := hc
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨ys, h1, h2⟩ := h
            exact ⟨loc, hv, w2, rest, bits, ls, ys, rfl, rfl, hb, hc, h1, h2.symm⟩

theorem abs_nil {α β : Type} {bm : List (word α)} {st ls r}
    (h : abs_stack bm ([] : List (stack_frame β)) st ls = some r) : st = [.Word 0] ∧ ls = [] ∧ r = [] := by
  cases ls with
  | nil =>
    rw [abs_stack] at h
    split at h <;> simp_all
  | cons a l => simp [abs_stack] at h

theorem abs_none_intro {α β : Type} {bm : List (word α)} {n l0 l} {xs : List (stack_frame β)} {w st bits ls ys}
    (hb : full_read_bitmap bm w = some bits) (hl : bits.length ≤ st.length)
    (h : abs_stack bm xs (st.drop bits.length) ls = some ys) :
    abs_stack bm (.StackFrame n l0 l none :: xs) (w :: st) (bits.length :: ls) =
      some ((none, bits, st.take bits.length) :: ys) := by
  rw [abs_stack]; simp [hb, h, Nat.not_lt.2 hl]

theorem abs_some_intro {α β : Type} {bm : List (word α)} {n l0 l o} {xs : List (stack_frame β)} {loc hv w st bits ls ys}
    (hb : full_read_bitmap bm w = some bits) (hl : bits.length ≤ st.length)
    (h : abs_stack bm xs (st.drop bits.length) ls = some ys) :
    abs_stack bm (.StackFrame n l0 l (some o) :: xs) (.Word 1 :: loc :: hv :: w :: st) (bits.length :: ls) =
      some ((some (loc,hv), bits, st.take bits.length) :: ys) := by
  rw [abs_stack]; simp [hb, h, Nat.not_lt.2 hl]

/-- The lengths of all lists related by `abs_stack`. -/
theorem abs_lens {α β : Type} : ∀ (bm : List (word α)) (xs : List (stack_frame β)) (st : List (word_loc α)) (ls : List Nat) r,
    abs_stack bm xs st ls = some r → ls.length = xs.length ∧ r.length = xs.length ∧ handler_val r = st.length := by
  intro bm xs
  induction xs with
  | nil => intro st ls r h; obtain ⟨rfl, rfl, rfl⟩ := abs_nil h; simp [handler_val]
  | cons x xs ih =>
    intro st ls r h
    obtain ⟨n,l0,l,o⟩ := x
    cases o with
    | none =>
      obtain ⟨w, st', bits, ls', ys, rfl, rfl, _, h1, h2, rfl⟩ := abs_none h
      obtain ⟨i1, i2, i3⟩ := ih _ _ _ h2
      refine ⟨by simp [i1], by simp [i2], ?_⟩
      simp only [handler_val, i3, List.length_drop, List.length_cons, List.length_take]; omega
    | some o =>
      obtain ⟨loc, hv, w, st', bits, ls', ys, rfl, rfl, _, h1, h2, rfl⟩ := abs_some h
      obtain ⟨i1, i2, i3⟩ := ih _ _ _ h2
      refine ⟨by simp [i1], by simp [i2], ?_⟩
      simp only [handler_val, i3, List.length_drop, List.length_cons, List.length_take]; omega

theorem abs_stack_LENGTH {α β : Type} : ∀ (bitmaps : List (word α)) (wstack : List (wordSem.stack_frame β)) tstack lens astack,
    abs_stack bitmaps wstack tstack lens = some astack → handler_val astack = tstack.length :=
  fun _ _ _ _ _ h => (abs_lens _ _ _ _ _ h).2.2

theorem stack_rel_aux_stack_size {α β γ : Type} :
    ∀ len k (frame : List (wordSem.stack_frame α))
      (bits : List (Option (wordSem.word_loc β × wordSem.word_loc γ) × List Bool × List (wordSem.word_loc α))),
    stack_rel_aux len k frame bits → (wordSem.stack_size frame).getD (handler_val bits) = handler_val bits := by
  intro len k frame
  induction frame with
  | nil =>
    intro bits h
    cases bits with
    | nil => simp [stack_size, handler_val]
    | cons b bits => simp [stack_rel_aux] at h
  | cons x xs ih =>
    intro bits h
    obtain ⟨n,l0,l,o⟩ := x
    cases bits with
    | nil => cases o <;> simp [stack_rel_aux] at h
    | cons b bits =>
      obtain ⟨hd, bt, fr⟩ := b
      have key : ∀ m, n.getD (fr.length+1) = fr.length+1 → stack_rel_aux len k xs bits →
          (match n.map (·+m), stack_size xs with | some a, some b => some (a+b) | _,_ => none).getD (1+m+fr.length+handler_val bits)
            = 1+m+fr.length+handler_val bits := by
        intro m h1 h2
        have := ih _ h2
        cases n <;> cases hs : stack_size xs <;> simp [hs] at this h1 ⊢
        omega
      cases o with
      | none =>
        cases hd with
        | some p => simp [stack_rel_aux] at h
        | none =>
          rw [stack_rel_aux] at h
          have := key 0 h.2.2.1 h.2.2.2
          simpa [stack_size, stack_size_frame, handler_val] using this
      | some o =>
        cases hd with
        | none => simp [stack_rel_aux] at h
        | some p =>
          obtain ⟨loc,hv⟩ := p; obtain ⟨h1,l1,l2⟩ := o
          rw [stack_rel_aux] at h
          have := key 3 h.2.2.2.2.1 h.2.2.2.2.2
          simpa [stack_size, stack_size_frame, handler_val] using this

theorem stack_rel_aux_len {α β γ : Type} {k len : Nat} : ∀ {xs : List (stack_frame α)}
    {st : List (Option (wordSem.word_loc β × wordSem.word_loc γ) × List Bool × List (wordSem.word_loc α))},
    stack_rel_aux k len xs st → st.length = xs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [stack_rel_aux] at h
  | .StackFrame _ _ _ none :: _, [], h => by simp [stack_rel_aux] at h
  | .StackFrame _ _ _ (some _) :: _, [], h => by simp [stack_rel_aux] at h
  | .StackFrame _ _ _ none :: xs, (none,_,_) :: st, h => by
      rw [stack_rel_aux] at h; simp [stack_rel_aux_len h.2.2.2]
  | .StackFrame _ _ _ none :: xs, (some _,_,_) :: st, h => by simp [stack_rel_aux] at h
  | .StackFrame _ _ _ (some (_,_,_)) :: xs, (some (_,_),_,_) :: st, h => by
      rw [stack_rel_aux] at h; simp [stack_rel_aux_len h.2.2.2.2.2]
  | .StackFrame _ _ _ (some _) :: xs, (none,_,_) :: st, h => by simp [stack_rel_aux] at h

/-! ### `stack_rel` -/

section
variable {α : Type} {k whandler f' len : Nat} {lens : List Nat}

theorem stack_rel_DROP_NONE {wstack : List (wordSem.stack_frame α)} :
    stack_rel k whandler (.StackFrame n l0 l none :: wstack) shandler sstack len bs (f'::lens) →
    stack_rel k whandler wstack shandler (DROP (f'+1) sstack) len bs lens := by
  rintro ⟨h1, st, h2, h3, h4⟩
  obtain ⟨w, st', bits, ls', ys, rfl, hl, _, h5, h6, rfl⟩ := abs_none h2
  obtain ⟨rfl, rfl⟩ := List.cons.inj hl
  rw [stack_rel_aux] at h4
  have hlen := (abs_lens _ _ _ _ _ h6).2.1
  refine ⟨fun f hf => h1 f (by simp [hf]), ys, h6, ?_, h4.2.2.2⟩
  rintro ⟨h7, h8⟩
  have := h3 ⟨by simp; omega, by
    rw [List.length_cons, show wstack.length + 1 - (whandler+1) = (wstack.length - (whandler+1)) + 1 by omega,
      EL_succ]; exact h8⟩
  rw [LASTN_cons _ (by omega)] at this
  exact this

theorem stack_rel_DROP_SOME {wstack : List (wordSem.stack_frame α)} :
    stack_rel k whandler (.StackFrame n l0 l (some (whandler',b,c)) :: wstack) shandler sstack len bs (f'::lens) →
    stack_rel k whandler' wstack (some (EL 2 sstack)) (DROP (f'+4) sstack) len bs lens := by
  rintro ⟨h1, st, h2, h3, h4⟩
  obtain ⟨loc, hv, w, st', bits, ls', ys, rfl, hl, _, h5, h6, rfl⟩ := abs_some h2
  obtain ⟨rfl, rfl⟩ := List.cons.inj hl
  rw [stack_rel_aux] at h4
  have hlen := (abs_lens _ _ _ _ _ h6).2.1
  refine ⟨fun f hf => h1 f (by simp [hf]), ys, h6, ?_, h4.2.2.2.2.2⟩
  rintro ⟨h7, h8⟩
  have := h4.1 ⟨by omega, by rw [hlen]; exact h8⟩
  rw [← this]; rfl

theorem stack_rel_cons_LEN_NONE {wstack : List (wordSem.stack_frame α)} :
    stack_rel k whandler (.StackFrame n l0 l none :: wstack) shandler sstack len bs (f'::lens) →
    f'+1 ≤ sstack.length := by
  rintro ⟨h1, st, h2, h3, h4⟩
  obtain ⟨w, st', bits, ls', ys, rfl, hl, _, h5, h6, rfl⟩ := abs_none h2
  obtain ⟨rfl, rfl⟩ := List.cons.inj hl
  simpa using h5

theorem stack_rel_cons_LEN_SOME {wstack : List (wordSem.stack_frame α)} :
    stack_rel k whandler (.StackFrame n l0 l (some (a,b,c)) :: wstack) shandler sstack len bs (f'::lens) →
    f'+4 ≤ sstack.length := by
  rintro ⟨h1, st, h2, h3, h4⟩
  obtain ⟨loc, hv, w, st', bits, ls', ys, rfl, hl, _, h5, h6, rfl⟩ := abs_some h2
  obtain ⟨rfl, rfl⟩ := List.cons.inj hl
  simpa using h5

theorem stack_rel_cons_locals_size {t'' : List (wordSem.stack_frame α)} :
    stack_rel k whandler (.StackFrame n l0 l opt :: t'') shandler rest_of_stack len bitmaps (f'::lens) →
    n.getD (f'+1) = f'+1 := by
  rintro ⟨h1, st, h2, h3, h4⟩
  cases opt with
  | none =>
    obtain ⟨w, st', bits, ls', ys, rfl, hl, _, h5, h6, rfl⟩ := abs_none h2
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    rw [stack_rel_aux] at h4
    have := h4.2.2.1
    rwa [List.length_take_of_le h5] at this
  | some o =>
    obtain ⟨a,b,c⟩ := o
    obtain ⟨loc, hv, w, st', bits, ls', ys, rfl, hl, _, h5, h6, rfl⟩ := abs_some h2
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    rw [stack_rel_aux] at h4
    have := h4.2.2.2.2.1
    rwa [List.length_take_of_le h5] at this
end

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s : wordSem.state α (Nat × C) F} {t : stackSem.state α C F}

theorem state_rel_IMP_LENGTH : state_rel ac k f f' s t lens extra → lens.length = s.stack.length := by
  intro h
  obtain ⟨_, st, h1, _⟩ := (srel_iff.1 h).stack
  exact (abs_lens _ _ _ _ _ h1).1

theorem fdomsub_FUPDATE_ne {β γ : Type} (m : HOL.fmap β γ) {v h : β} (x : γ) (hv : v ≠ h) :
    HOL.FUPDATE (HOL.fdomsub m h) (v,x) = HOL.fdomsub (HOL.FUPDATE m (v,x)) h := by
  apply Aux.fmap_ext
  intro y
  simp only [HOL.fdomsub, Aux.look_FUPDATE, Aux.look_DRESTRICT]
  by_cases hy : y = v
  · subst hy; simp [HOL.COMPL, HOL.INSERT, HOL.EMPTY, hv]
  · simp [hy]

theorem state_rel_set_store : state_rel ac k f f' s t lens extra ∧ v ≠ stackLang.Handler →
    state_rel ac k f f' (wordSem.set_store v x s) (stackSem.set_store v x t) lens extra := by
  rintro ⟨h, hv⟩
  have h := srel_iff.1 h
  refine srel_iff.2 { h with store := ?_, handler := ?_, stack := ?_ }
  · simp only [wordSem.set_store, stackSem.set_store, h.store]
    exact fdomsub_FUPDATE_ne _ _ hv
  · have := h.handler
    simp only [stackSem.set_store, Aux.FDOM_iff, Aux.look_FUPDATE] at this ⊢
    split <;> simp_all
  · have : HOL.FLOOKUP (stackSem.set_store v x t).store stackLang.Handler = HOL.FLOOKUP t.store stackLang.Handler := by
      simp [stackSem.set_store, HOL.FLOOKUP, Aux.look_FUPDATE, Ne.symm hv]
    rw [this]; exact h.stack

end

theorem const_writes_append {α : Type} : ∀ h t (a off : word α) m,
    wordSem.const_writes a off (h++t) m = wordSem.const_writes (a+bytes_in_word*n2w h.length) off t (wordSem.const_writes a off h m) := by
  intro h
  induction h with
  | nil => intro t a off m; simp [wordSem.const_writes]
  | cons x h ih =>
    intro t a off m
    obtain ⟨b, x⟩ := x
    simp only [List.cons_append, wordSem.const_writes, ih, List.length_cons, biw_succ]

theorem const_addresses_append {α β : Type} : ∀ (xs ys : List β) dm (a : word α),
    wordSem.const_addresses a (xs++ys) dm ↔ wordSem.const_addresses a xs dm ∧ wordSem.const_addresses (a+bytes_in_word*n2w xs.length) ys dm := by
  intro xs
  induction xs with
  | nil => intro ys dm a; simp [wordSem.const_addresses]
  | cons x h ih =>
    intro ys dm a
    simp only [List.cons_append, wordSem.const_addresses, ih, List.length_cons, and_assoc, biw_succ]

theorem word_exp_Op_Add_0 {α C F : Type} {x} (s : wordSem.state α C F) (exp : wordLang.exp) :
    wordSem.word_exp s exp = some (.Word x) ↔ wordSem.word_exp s (.Op .Add [exp,.Const 0]) = some (.Word x) := by
  rcases h : wordSem.word_exp s exp with _ | (_ | _) <;>
    simp [wordSem.word_exp, wordSem.the_words, wordSem.word_op, h, i2w_zero]

theorem evaluate_ShareInst_Var_eq_Op_Add {α C F : Type} {op v ad} (s : wordSem.state α C F) :
    wordSem.evaluate (.ShareInst op v (.Var ad),s) = wordSem.evaluate (.ShareInst op v (.Op .Add [.Var ad,.Const 0]),s) := by
  rw [wordSem.evaluate, wordSem.evaluate]
  have h1 := fun x => word_exp_Op_Add_0 (x := x) s (.Var ad)
  rcases h : wordSem.word_exp s (.Op .Add [.Var ad,.Const 0]) with _ | (w | ⟨a,b⟩)
  · rcases h2 : wordSem.word_exp s (.Var ad) with _ | (w | ⟨a,b⟩)
    · rfl
    · rw [(h1 w).1 h2] at h; simp at h
    · rfl
  · rw [(h1 w).2 h]
  · rcases h2 : wordSem.word_exp s (.Var ad) with _ | (w | ⟨a,b⟩)
    · rfl
    · rw [(h1 w).1 h2] at h; simp at h
    · rfl

theorem compile_prog_stack_size {ac perf word_prog x k bs stack_prog fs bs2} :
    compile_prog ac perf word_prog x k bs = (stack_prog,fs,bs2) → x-k ≤ fs := by
  intro h
  unfold compile_prog at h
  simp only [Prod.mk.injEq] at h
  rw [← h.2.1]
  split <;> omega

end Aux.M13PartM
