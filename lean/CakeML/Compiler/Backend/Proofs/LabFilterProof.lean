import CakeML.Compiler.Backend.Semantics.LabProps

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace lab_filterProof
open HOL
open asm (Inst Skip asm inst)
open backend_common (metadata)
open labLang (Asm Asmi Section asm_or_shmem line sec)
open labSem (asm_fetch_aux is_Label state)
open lab_filter (filter_skip not_skip)

/- HOL4: ∀xs p.
    adjust_pc p xs =
    if p = 0 then 0
    else
      case xs of
        [] => p
      | Section n [] md::rest => adjust_pc p rest
      | Section n (l::lines) md::rest =>
        if is_Label l then adjust_pc p (Section n lines md::rest)
        else if not_skip l then adjust_pc (p − 1) (Section n lines md::rest) + 1
        else adjust_pc (p − 1) (Section n lines md::rest) -/
def adjust_pc (p : Nat) (xs : List sec) : Nat :=
  if p = 0 then 0
  else
    match xs with
    | [] => p
    | v :: rest =>
      match v with
      | .Section n v3 md =>
        match v3 with
        | [] => adjust_pc p rest
        | l :: lines =>
          if is_Label l then adjust_pc p (Section n lines md :: rest)
          else
            if not_skip l then adjust_pc (p - 1) (Section n lines md :: rest) + 1
            else adjust_pc (p - 1) (Section n lines md :: rest)

/- HOL4: ∀pc code k.
    all_skips pc code k ⇔
    (∀x y. asm_fetch_aux (pc + k) code ≠ SOME (Asm (Asmi (Inst Skip)) x y)) ∧
    ∀i. i < k ⇒ ∃x y. asm_fetch_aux (pc + i) code = SOME (Asm (Asmi (Inst Skip)) x y) -/
def all_skips (pc : Nat) (code : List sec) (k : Nat) : Prop :=
  (∀ (x : List (word (Fin 8))) (y : Nat), ¬asm_fetch_aux (pc + k) code = some (Asm (Asmi (Inst Skip)) x y)) ∧
    ∀ (i : Nat), i < k → ∃ x y, asm_fetch_aux (pc + i) code = some (Asm (Asmi (Inst Skip)) x y)

/- HOL4: ∀s1 t1.
    state_rel s1 t1 ⇔
    (∃s1compile.
       s1 =
       t1 with
       <|code := filter_skip t1.code; pc := adjust_pc t1.pc t1.code;
         compile_oracle := (λn. (λ(a,b). (a,filter_skip b)) (t1.compile_oracle n)); compile := s1compile|> ∧
       t1.compile = (λc p. s1compile c (filter_skip p))) ∧ ¬t1.failed -/
def state_rel {α γ ffi : Type} (s1 : state α γ ffi) (t1 : state α γ ffi) : Prop :=
  (∃ s1compile,
      s1 =
          { t1 with
            pc := adjust_pc (state.pc t1) (state.code t1), code := filter_skip (state.code t1),
            compile := s1compile,
            compile_oracle := fun n =>
              let (a, b) := state.compile_oracle t1 n;
              (a, filter_skip b) } ∧
        state.compile t1 = fun c p => s1compile c (filter_skip p)) ∧
    ¬state.failed t1

end lab_filterProof

namespace lab_filterProof
open HOL
open asm (Inst Skip addr asm inst memop)
open ffi (FFI_final FFI_return behaviour ffi_result ffi_state final_event)
open labLang (Asm Asmi asm_or_shmem line sec)
open labProps (sec_ends_with_label)
open labSem (asm_fetch_aux evaluate get_lab_after is_Label loc_to_pc next_label semantics share_mem_op state)
open lab_filter (filter_skip not_skip)
open targetSem (machine_result)
open wordSem (word_loc)

/- HOL4: is_Label y ⇒ not_skip y -/
theorem is_Label_not_skip (y : line) : is_Label y → not_skip y := by
  cases y <;> simp [is_Label, not_skip]

end lab_filterProof

namespace Aux.M17PartB
open HOL labLang labSem lab_filter lab_filterProof
open asm (Inst Skip)

theorem codeInd {P : List sec → Prop} (nil : P [])
    (empty : ∀ n md xs, P xs → P (Section n [] md :: xs))
    (step : ∀ n l ls md xs, P (Section n ls md :: xs) → P (Section n (l :: ls) md :: xs))
    (code : List sec) : P code := by
  induction code with
  | nil => exact nil
  | cons s xs ih =>
    obtain ⟨n, ls, md⟩ := s
    induction ls with
    | nil => exact empty _ _ _ ih
    | cons l ls ih' => exact step _ _ _ _ _ ih'

theorem runSkips {α β γ : Type} (k c : Nat) (s : state α β γ)
    (hf : ¬s.failed)
    (h : ∀ i, i < k → ∃ x y, asm_fetch_aux (s.pc + i) s.code =
      some (Asm (Asmi (Inst Skip)) x y)) :
    evaluate { s with clock := c + k } =
      evaluate { s with pc := s.pc + k, clock := c } := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.add_right_comm c k, ih (c := c + 1) (fun i hi => h i (by omega))]
    obtain ⟨x, y, hx⟩ := h k (by omega)
    rw [evaluate]
    simp only [Nat.succ_ne_zero, ↓reduceIte, asm_fetch, hx, asm_inst, hf, inc_pc,
      dec_clock, Nat.add_sub_cancel, Nat.add_assoc]

theorem keepLast (ls : List line) (h : ¬NULL ls ∧ is_Label (LAST ls)) :
    ¬NULL (FILTER not_skip ls) ∧ is_Label (LAST (FILTER not_skip ls)) := by
  induction ls with
  | nil => simp [NULL] at h
  | cons l ls ih =>
    cases ls with
    | nil =>
      have hl : is_Label l := h.2
      simp [FILTER, is_Label_not_skip _ hl, NULL, LAST, hl]
    | cons y ys =>
      have ht := ih ⟨by simp [NULL], h.2⟩
      rw [FILTER]
      split
      · cases he : FILTER not_skip (y :: ys) with
        | nil => rw [he] at ht; exact (ht.1 trivial).elim
        | cons z zs => rw [he] at ht; exact ⟨id, ht.2⟩
      · exact ht

theorem nextEq {α : Type} (code : List sec) :
    (next_label code : Option (wordSem.word_loc α)) = next_label (filter_skip code) := by
  induction code using codeInd with
  | nil => rfl
  | empty n md xs ih => simpa only [filter_skip, FILTER, next_label] using ih
  | step n l ls md xs ih =>
    rw [filter_skip, FILTER]
    rw [filter_skip] at ih
    cases l with
    | Label => simp [not_skip, next_label]
    | Asm | LabAsm => split <;> simp only [next_label, ih]

theorem adjZero (xs : List sec) : adjust_pc 0 xs = 0 := by
  rw [adjust_pc.eq_def, if_pos rfl]

theorem adjNil (p : Nat) : adjust_pc p [] = p := by
  rw [adjust_pc]; split <;> simp_all

theorem adjEmpty (p n : Nat) (md : backend_common.metadata) (xs : List sec) :
    adjust_pc p (Section n [] md :: xs) = adjust_pc p xs := by
  cases p with
  | zero => rw [adjZero, adjZero]
  | succ p => rw [adjust_pc, if_neg (by omega)]

theorem adjLabel (p n : Nat) (l : line) (ls : List line) (md : backend_common.metadata)
    (xs : List sec) (hl : is_Label l) :
    adjust_pc p (Section n (l :: ls) md :: xs) = adjust_pc p (Section n ls md :: xs) := by
  cases p with
  | zero => rw [adjZero, adjZero]
  | succ p => rw [adjust_pc]; simp only [Nat.succ_ne_zero, hl, ↓reduceIte]

theorem adjStep (p n : Nat) (l : line) (ls : List line) (md : backend_common.metadata)
    (xs : List sec) (hl : ¬is_Label l) :
    adjust_pc (p+1) (Section n (l :: ls) md :: xs) =
      if not_skip l then adjust_pc p (Section n ls md :: xs) + 1
      else adjust_pc p (Section n ls md :: xs) := by
  rw [adjust_pc]; simp only [Nat.succ_ne_zero, hl, ↓reduceIte, Nat.add_sub_cancel]

theorem skipLine (l : line) (h : ¬not_skip l) : ∃ x y, l = Asm (Asmi (Inst Skip)) x y := by
  unfold not_skip at h
  split at h <;> simp_all

theorem uniqueK {p k j : Nat} {xs : List sec} (h : all_skips p xs k) (g : all_skips p xs j) :
    k = j := by
  rcases Nat.lt_trichotomy k j with lt | eq | gt
  · obtain ⟨x,y,e⟩ := g.2 _ lt
    exact (h.1 x y e).elim
  · exact eq
  · obtain ⟨x,y,e⟩ := h.2 _ gt
    exact (g.1 x y e).elim

-- Scan to the first retained instruction. Its address, successor and return
-- label are all determined by the same maximal run of skips.
theorem scan {α : Type} (p : Nat) (xs : List sec) :
    ∃ k, all_skips p xs k ∧
      asm_fetch_aux (p+k) xs = asm_fetch_aux (adjust_pc p xs) (filter_skip xs) ∧
      adjust_pc (p+k) xs = adjust_pc p xs ∧
      adjust_pc p xs + 1 = adjust_pc (p+k+1) xs ∧
      (get_lab_after (p+k) xs : Option (wordSem.word_loc α)) =
        get_lab_after (adjust_pc p xs) (filter_skip xs) := by
  induction xs using codeInd generalizing p with
  | nil => exact ⟨0, by simp [all_skips, filter_skip, asm_fetch_aux, adjNil, get_lab_after]⟩
  | empty n md xs ih =>
    simpa only [all_skips, filter_skip, FILTER, asm_fetch_aux, adjEmpty, get_lab_after] using ih p
  | step n l ls md xs ih =>
    by_cases hl : is_Label l
    · have hk := is_Label_not_skip _ hl
      simpa only [all_skips, filter_skip, FILTER, hk, asm_fetch_aux, adjLabel _ _ _ _ _ _ hl,
        hl, ↓reduceIte, get_lab_after] using ih p
    cases p with
    | succ p =>
      by_cases hk : not_skip l <;>
        simpa only [all_skips, filter_skip, FILTER, hk, hl, Nat.succ_add, asm_fetch_aux,
          adjStep _ _ _ _ _ _ hl, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one,
          get_lab_after, Nat.add_one, Nat.succ.injEq] using ih p
    | zero =>
      by_cases hk : not_skip l
      · refine ⟨0, ⟨?_, by simp⟩, ?_⟩
        · intro x y h
          simp [asm_fetch_aux, hl] at h
          subst l
          exact hk
        · have hn := nextEq (α := α) (Section n ls md :: xs)
          simp only [filter_skip] at hn
          simp [filter_skip, FILTER, hl, hk, adjZero, adjStep _ _ _ _ _ _ hl,
            asm_fetch_aux, get_lab_after, hn]
      · obtain ⟨k, ⟨stop, run⟩, hf, hp, hs, hg⟩ := ih 0
        simp only [Nat.zero_add, adjZero, filter_skip] at stop run hf hp hs hg
        refine ⟨k+1, ⟨?_, ?_⟩, ?_⟩
        · simpa [asm_fetch_aux, hl] using stop
        · intro i hi
          cases i with
          | zero => simpa [asm_fetch_aux, hl] using skipLine l hk
          | succ i => simpa [asm_fetch_aux, hl] using run i (by omega)
        · simp [Nat.zero_add, filter_skip, FILTER, hl, hk, adjZero, adjStep _ _ _ _ _ _ hl,
            asm_fetch_aux, get_lab_after, hf, hp, ← hs, hg]

theorem locMap (a b : Nat) (xs extra : List sec) :
    loc_to_pc a b (filter_skip xs) =
      (loc_to_pc a b xs).map (fun p => adjust_pc p (xs ++ extra)) := by
  induction xs using codeInd with
  | nil => simp [filter_skip, loc_to_pc]
  | empty n md xs ih =>
    by_cases h : n = a ∧ b = 0 <;>
      simp only [filter_skip, FILTER, loc_to_pc, h, true_and, ↓reduceIte, Option.map_some,
        List.cons_append, adjZero, adjEmpty, ih]
  | step n l ls md xs ih =>
    by_cases h : n = a ∧ b = 0
    · rw [filter_skip]
      cases FILTER not_skip (l :: ls) <;> simp [loc_to_pc, h.1, h.2, adjZero]
    rw [loc_to_pc, if_neg h, filter_skip, FILTER]
    rw [filter_skip] at ih
    simp only [List.cons_append] at ih ⊢
    by_cases hl : is_Label l
    · rw [if_pos (is_Label_not_skip _ hl), loc_to_pc, if_neg h]
      by_cases e : (∃ k, l = Label a b k) ∧ ¬ b = 0 <;>
        simp [e, hl, adjZero, adjLabel _ _ _ _ _ _ hl, ih]
    have ne : ¬ ((∃ k, l = Label a b k) ∧ ¬ b = 0) := by
      rintro ⟨⟨k, rfl⟩, _⟩
      exact hl trivial
    by_cases hk : not_skip l
    · rw [if_pos hk, loc_to_pc, if_neg h]
      simp only [ne, hl, ↓reduceIte, ih]
      cases loc_to_pc a b (Section n ls md :: xs) <;>
        simp [adjStep _ _ _ _ _ _ hl, hk]
    · rw [if_neg hk, ih]
      simp only [ne, hl, ↓reduceIte]
      cases loc_to_pc a b (Section n ls md :: xs) <;>
        simp [adjStep _ _ _ _ _ _ hl, hk]

theorem locEq (a b : Nat) (xs : List sec) :
    loc_to_pc a b (filter_skip xs) = (loc_to_pc a b xs).map (fun p => adjust_pc p xs) := by
  simpa using locMap a b xs []

variable {A B F : Type}

def transfer (u : state A B F) (q : ffi.ffi_result F × state A B F) :
    ffi.ffi_result F × state A B F :=
  match q.1 with
  | .FFI_final _ => (q.1, u)
  | .FFI_return f _ =>
    (q.1, { u with regs := q.2.regs, ffi := f, pc := u.pc + 1, clock := u.clock - 1 })

theorem shareMap (s u : state A B F) (m : asm.memop) (r : Nat) (a : asm.addr)
    (hr : u.regs = s.regs) (hf : u.ffi = s.ffi) (hd : u.shared_mem_domain = s.shared_mem_domain) :
    share_mem_op m r a u = (share_mem_op m r a s).map (transfer u) := by
  have ha : labSem.addr a u = labSem.addr a s := by
    cases a; simp [labSem.addr, hr]
  have load (n : Nat) : share_mem_load r a u n =
      (share_mem_load r a s n).map (transfer u) := by
    simp only [share_mem_load, ha, hr, hd, hf]
    repeat' split
    all_goals simp only [Option.map_none, Option.map_some, transfer]
    all_goals simp_all only
  have store (n : Nat) : share_mem_store r a u n =
      (share_mem_store r a s n).map (transfer u) := by
    simp only [share_mem_store, ha, hr, hd, hf]
    repeat' split
    all_goals simp only [Option.map_none, Option.map_some, transfer, inc_pc, dec_clock]
    all_goals simp_all only
  cases m <;> first | apply load | apply store

def frame (s t : state A B F) : state A B F :=
  { s with
    pc := t.pc, code := t.code, clock := t.clock,
    compile := t.compile, compile_oracle := t.compile_oracle }

set_option maxHeartbeats 2000000 in
theorem instFrame (i : asm.inst) (s t : state A B F) :
    asm_inst i (frame s t) = frame (asm_inst i s) t := by
  have reg (ri : asm.reg_imm) : reg_imm ri (frame s t) = reg_imm ri s := by cases ri <;> rfl
  have ad (a : asm.addr) : addr a (frame s t) = addr a s := by cases a; rfl
  have bin (b : asm.binop) (r : Nat) (x y : word A) :
      binop_upd r b x y (frame s t) = frame (binop_upd r b x y s) t := by cases b <;> rfl
  cases i with
  | Skip | Const => rfl
  | Arith x =>
    cases x <;> simp only [asm_inst, arith_upd, reg, bin] <;>
      simp only [frame] <;> (repeat' split) <;> rfl
  | Mem m r a =>
    cases m <;> simp only [asm_inst, mem_op, mem_load, mem_store, mem_load32, mem_store32,
      mem_load_byte, mem_store_byte, ad] <;> simp only [frame] <;> (repeat' split) <;> rfl
  | FP x =>
    cases x <;> simp only [asm_inst, fp_upd, read_fp_reg, frame] <;> (repeat' split) <;> rfl

theorem filterAppend (xs ys : List sec) :
    filter_skip (xs ++ ys) = filter_skip xs ++ filter_skip ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; simp [filter_skip, ih]

open targetSem (machine_result)

def obs (q : machine_result × state A B F) := (q.1, q.2.ffi)

def run (s : state A B F) (n : Nat) := obs (evaluate { s with clock := n })

-- A step either agrees for every remaining budget or continues from a
-- fixed pair of related states with that budget. Keeping the states
-- independent of the budget lets us simulate in both directions.
def Step (f g : Nat → machine_result × state A B F) : Prop :=
  (∀ n, obs (f n) = obs (g n)) ∨
  ∃ s t : state A B F, state_rel s t ∧ ∀ n, obs (f n) = run s n ∧ obs (g n) = run t n

theorem resume (s t : Nat → state A B F)
    (h : state_rel (s 0) (t 0))
    (hs : ∀ n, s n = { (s 0) with clock := n })
    (ht : ∀ n, t n = { (t 0) with clock := n }) :
    Step (fun n => evaluate (s n)) (fun n => evaluate (t n)) := by
  refine Or.inr ⟨s 0, t 0, h, fun n => ?_⟩
  simp only [hs n, ht n, run, and_self]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem stepSim (s t : state A B F) (k : Nat) (rel : state_rel s t)
    (h : all_skips t.pc t.code k) :
    Step (fun n => evaluate { s with clock := n+1 })
      (fun n => evaluate { t with clock := n+1, pc := t.pc+k }) := by
  obtain ⟨⟨c, rfl, hc⟩, hf⟩ := rel
  obtain ⟨j, hj, he, _, hp, hg⟩ := scan (α := A) t.pc t.code
  obtain rfl := uniqueK hj h
  conv => arg 1; ext n; rw [evaluate]
  conv => arg 2; ext n; rw [evaluate]
  simp only [Nat.succ_ne_zero, ↓reduceIte, asm_fetch, ← he]
  cases asm_fetch_aux (t.pc + j) t.code with
  | none => exact Or.inl fun _ => rfl
  | some l =>
    cases l with
    | Label => exact Or.inl fun _ => rfl
    | Asm op _ _ =>
      cases op with
      | Asmi i =>
        cases i with
        | Inst i =>
          have hi (u : state A B F) (hr : frame t u = u) :
              asm_inst i u = frame (asm_inst i t) u := by
            simpa only [hr] using instFrame i t u
          have hi' (p n : Nat) (xs : List sec) (cp : B → List sec → Option (List (word (Fin 8)) × B))
              (o : Nat → B × List sec) :
              asm_inst i { t with pc := p, clock := n, code := xs, compile := cp, compile_oracle := o } =
              frame (asm_inst i t) { t with pc := p, clock := n, code := xs, compile := cp, compile_oracle := o } :=
            hi _ rfl
          generalize hv : asm_inst i t = v at hi'
          simp only [hi', frame]
          by_cases fail : v.failed
          · simp only [if_pos fail]
            exact Or.inl fun _ => rfl
          · simp only [if_neg fail]
            apply resume
            · exact ⟨⟨c, by simp only [inc_pc, dec_clock, hp], hc⟩, fail⟩
            · intro n; rfl
            · intro n; rfl
        | JumpReg r =>
          simp only
          cases t.regs r with
          | Word => exact Or.inl fun _ => rfl
          | Loc a b =>
            simp only [locEq]
            cases loc_to_pc a b t.code with
            | none => exact Or.inl fun _ => rfl
            | some p =>
              apply resume
              · exact ⟨⟨c, rfl, hc⟩, hf⟩
              · intro n; rfl
              · intro n; rfl
        | _ => exact Or.inl fun _ => rfl
      | ShareMem m r a =>
        have hm (p n : Nat) (xs : List sec) (cp : B → List sec → Option (List (word (Fin 8)) × B))
            (o : Nat → B × List sec) :
            share_mem_op m r a { t with pc := p, clock := n, code := xs, compile := cp, compile_oracle := o } =
            (share_mem_op m r a t).map
              (transfer { t with pc := p, clock := n, code := xs, compile := cp, compile_oracle := o }) :=
          shareMap t _ _ _ _ rfl rfl rfl
        simp only
        conv => arg 1; ext n; rw [hm]
        conv => arg 2; ext n; rw [hm]
        cases share_mem_op m r a t with
        | none => exact Or.inl fun _ => rfl
        | some q =>
          obtain ⟨f, u⟩ := q
          cases f with
          | FFI_final => exact Or.inl fun _ => rfl
          | FFI_return =>
            simp only [Option.map_some, transfer]
            apply resume
            · exact ⟨⟨c, by simp only [hp], hc⟩, hf⟩
            · intro n; rfl
            · intro n; rfl
    | LabAsm op _ _ _ =>
      cases op with
      | Jump l =>
        cases l with
        | Lab a b =>
          simp only [get_pc_value, locEq]
          cases loc_to_pc a b t.code with
          | none => exact Or.inl fun _ => rfl
          | some p => exact resume _ _ ⟨⟨c, rfl, hc⟩, hf⟩ (fun _ => rfl) (fun _ => rfl)
      | JumpCmp cmp r ri l =>
        obtain ⟨a,b⟩ := l
        simp only [get_pc_value]
        cases ri <;> simp only [reg_imm] <;>
          (generalize wordSem.word_cmp _ _ _ = q; cases q) <;> try exact Or.inl fun _ => rfl
        all_goals
          rename_i v
          by_cases hcmp : v
          · simp only [hcmp, ↓reduceIte, locEq]
            cases loc_to_pc a b t.code with
            | none => exact Or.inl fun _ => rfl
            | some p => exact resume _ _ ⟨⟨c, rfl, hc⟩, hf⟩ (fun _ => rfl) (fun _ => rfl)
          · simp only [hcmp, ↓reduceIte]
            apply resume
            · exact ⟨⟨c, by simp only [inc_pc, dec_clock, hp], hc⟩, hf⟩
            · intro n; rfl
            · intro n; rfl
      | Call l =>
        obtain ⟨a,b⟩ := l
        simp only [get_pc_value, locEq, get_ret_Loc, ← hg]
        cases loc_to_pc a b t.code with
        | none => exact Or.inl fun _ => rfl
        | some p =>
          simp only [Option.map_some]
          cases (get_lab_after (t.pc + j) t.code : Option (wordSem.word_loc A)) with
          | none => exact Or.inl fun _ => rfl
          | some => exact resume _ _ ⟨⟨c, rfl, hc⟩, hf⟩ (fun _ => rfl) (fun _ => rfl)
      | LocValue r l =>
        obtain ⟨a,b⟩ := l
        simp only [get_pc_value, locEq, Option.map_eq_none_iff]
        by_cases e : loc_to_pc a b t.code = none
        · simp only [e, ↓reduceIte]; exact Or.inl fun _ => rfl
        · simp only [e, ↓reduceIte]
          apply resume
          · exact ⟨⟨c, by simp only [inc_pc, dec_clock, upd_reg, hp], hc⟩, hf⟩
          · intro n; rfl
          · intro n; rfl
      | Halt =>
        simp only
        cases t.regs t.ptr_reg with
        | Loc => exact Or.inl fun _ => rfl
        | Word w =>
          by_cases e : w = n2w 0 <;> simp only [e, ↓reduceIte] <;> exact Or.inl fun _ => rfl
      | CallFFI idx =>
        simp only
        cases t.regs t.len_reg with
        | Loc => exact Or.inl fun _ => rfl
        | Word w =>
          cases t.regs t.ptr_reg with
          | Loc => exact Or.inl fun _ => rfl
          | Word w2 =>
            cases t.regs t.len2_reg with
            | Loc => exact Or.inl fun _ => rfl
            | Word w3 =>
              cases t.regs t.link_reg with
              | Word => exact Or.inl fun _ => rfl
              | Loc a b =>
                cases t.regs t.ptr2_reg with
                | Loc => exact Or.inl fun _ => rfl
                | Word w4 =>
                  simp only [locEq]
                  cases misc.read_bytearray w2 (w2n w)
                      (wordSem.mem_load_byte_aux t.mem t.mem_domain t.be) with
                  | none => exact Or.inl fun _ => rfl
                  | some bs =>
                    cases misc.read_bytearray w4 (w2n w3)
                        (wordSem.mem_load_byte_aux t.mem t.mem_domain t.be) with
                    | none => exact Or.inl fun _ => rfl
                    | some bs' =>
                      cases loc_to_pc a b t.code with
                      | none => exact Or.inl fun _ => rfl
                      | some p =>
                        simp only [Option.map_some]
                        cases ffi.call_FFI t.ffi (ffi.ExtCall idx) bs bs' with
                        | FFI_final => exact Or.inl fun _ => rfl
                        | FFI_return =>
                          exact resume _ _ ⟨⟨c, rfl, hc⟩, hf⟩ (fun _ => rfl) (fun _ => rfl)
      | Install =>
        simp only
        cases t.regs t.link_reg with
        | Word => exact Or.inl fun _ => rfl
        | Loc a b =>
          cases (wordSem.code_buffer_install (some (t.regs t.ptr_reg)) (some (t.regs t.len_reg))
              (some (t.regs t.ptr2_reg)) (wordSem.mem_load_byte_aux t.mem t.mem_domain t.be)
              t.code_buffer : Option (List (word (Fin 8)) × wordSem.buffer A (Fin 8))) with
          | none => exact Or.inl fun _ => rfl
          | some q =>
            obtain ⟨bs, cb⟩ := q
            simp only [locEq]
            cases hl : loc_to_pc a b t.code with
            | none => exact Or.inl fun _ => rfl
            | some p =>
              simp only [Option.map_some, misc.shift_seq, hc]
              cases (t.compile_oracle 0).2 with
              | nil => exact Or.inl fun _ => rfl
              | cons x xs =>
                obtain ⟨num, lines, md⟩ := x
                simp only [filter_skip]
                generalize c (t.compile_oracle 0).1 _ = out
                cases out with
                | none => exact Or.inl fun _ => rfl
                | some result =>
                  obtain ⟨bs', cfg'⟩ := result
                  by_cases eq : bs = bs' ∧ (t.compile_oracle (0+1)).1 = cfg'
                  · simp only [if_pos eq]
                    apply resume
                    · refine ⟨⟨c, ?_, rfl⟩, hf⟩
                      have ap := (locEq a b t.code).symm.trans
                        (locMap a b t.code (Section num lines md :: xs))
                      rw [hl, Option.map_some, Option.map_some] at ap
                      simp only [APPEND, filterAppend, filter_skip, Option.some.inj ap]
                      rfl
                    · intro n; rfl
                    · intro n; rfl
                  · simp only [if_neg eq]; exact Or.inl fun _ => rfl

theorem runZero (s : state A B F) : run s 0 = (machine_result.TimeOut, s.ffi) := by
  unfold run
  rw [evaluate, if_pos rfl]
  rfl

theorem relFFI {s t : state A B F} (h : state_rel s t) : s.ffi = t.ffi := by
  obtain ⟨⟨_, rfl, _⟩, _⟩ := h
  rfl

theorem advance (t : state A B F) (hf : ¬t.failed) {k : Nat}
    (h : all_skips t.pc t.code k) (m n : Nat) (hm : m ≤ k) :
    run t (n + m) = run { t with pc := t.pc + m } n :=
  congrArg obs (runSkips m n t hf (fun i hi => h.2 i (Nat.lt_of_lt_of_le hi hm)))

theorem forward (s t : state A B F) (rel : state_rel s t) (n : Nat) :
    ∃ k, run s n = run t (n+k) := by
  induction n generalizing s t with
  | zero => exact ⟨0, by rw [Nat.zero_add, runZero, runZero, relFFI rel]⟩
  | succ n ih =>
    obtain ⟨k, h, _⟩ := scan (α := A) t.pc t.code
    rcases stepSim s t k rel h with done | ⟨u, v, huv, step⟩
    · exact ⟨k, (done n).trans (advance t rel.2 h k (n+1) (Nat.le_refl k)).symm⟩
    · obtain ⟨m, hm⟩ := ih u v huv
      refine ⟨m+k, ?_⟩
      rw [show n.succ + (m+k) = n+m+1+k by omega, advance t rel.2 h k _ (Nat.le_refl k)]
      exact (step n).1.trans (hm.trans (step (n+m)).2.symm)

theorem backward (s t : state A B F) (rel : state_rel s t) (n : Nat) :
    ∃ m, run s m = run t n := by
  induction n using Nat.strongRecOn generalizing s t with
  | ind n ih =>
    obtain ⟨k, h, _⟩ := scan (α := A) t.pc t.code
    by_cases hn : n ≤ k
    · refine ⟨0, ?_⟩
      have he := advance t rel.2 h n 0 hn
      rw [Nat.zero_add, runZero] at he
      rw [runZero, relFFI rel, he]
    · let p := n - k - 1
      have hn' : n = p+1+k := by unfold p; omega
      have ha := advance t rel.2 h k (p+1) (Nat.le_refl k)
      rw [← hn'] at ha
      rcases stepSim s t k rel h with done | ⟨u, v, huv, step⟩
      · exact ⟨p+1, (done p).trans ha.symm⟩
      · obtain ⟨m, hm⟩ := ih p (by omega) u v huv
        exact ⟨m+1, (step m).1.trans (hm.trans ((step p).2.symm.trans ha.symm))⟩

theorem matchRuns {s t : state A B F} (rel : state_rel s t)
    (P : machine_result × ffi.ffi_state F → Prop) :
    (∃ n, P (run s n)) ↔ ∃ n, P (run t n) := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := forward s t rel n
    exact ⟨n+k, by rwa [← hk]⟩
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := backward s t rel n
    exact ⟨m, by rwa [hm]⟩

theorem termRun (s : state A B F) (b : ffi.behaviour) :
    (∃ n u outcome, evaluate { s with clock := n } = (machine_result.Halt outcome, u) ∧
        b = ffi.Terminate outcome u.ffi.io_events) ↔
      ∃ n outcome, (run s n).1 = machine_result.Halt outcome ∧
        b = ffi.Terminate outcome (run s n).2.io_events := by
  constructor
  · rintro ⟨n, u, o, he, rfl⟩
    exact ⟨n, o, by simp [run, obs, he]⟩
  · rintro ⟨n, o, h, e⟩
    refine ⟨n, (evaluate { s with clock := n }).2, o, ?_, e⟩
    exact Prod.ext h rfl

end Aux.M17PartB

namespace lab_filterProof
open Aux.M17PartB HOL
open asm (Inst Skip addr asm inst memop)
open ffi (FFI_final FFI_return behaviour ffi_result ffi_state final_event)
open labLang (Asm Asmi asm_or_shmem line sec)
open labProps (sec_ends_with_label)
open labSem (asm_fetch_aux evaluate get_lab_after is_Label loc_to_pc next_label semantics share_mem_op state)
open lab_filter (filter_skip not_skip)
open targetSem (machine_result)
open wordSem (word_loc)

theorem asm_fetch_aux_eq (pc : Nat) (code : List sec) :
    ∃ k, asm_fetch_aux (pc + k) code = asm_fetch_aux (adjust_pc pc code) (filter_skip code) ∧ all_skips pc code k := by
  obtain ⟨k, h, e, _⟩ := scan (α := Unit) pc code
  exact ⟨k, e, h⟩

/- HOL4: ∀pc code inst.
    (∀x y. asm_fetch_aux pc code ≠ SOME (Asm (Asmi (Inst Skip)) x y)) ⇒ asm_fetch_aux pc code = asm_fetch_aux (adjust_pc pc code) (filter_skip code) -/
theorem asm_fetch_not_skip_adjust_pc {α : Type} (pc : Nat) (code : List sec) (inst : α) :
    (∀ (x : List (word (Fin 8))) (y : Nat), ¬asm_fetch_aux pc code = some (Asm (Asmi (Inst Skip)) x y)) →
      asm_fetch_aux pc code = asm_fetch_aux (adjust_pc pc code) (filter_skip code) := by
  intro h
  obtain ⟨k, he, _, hs⟩ := asm_fetch_aux_eq pc code
  cases k with
  | zero => exact he
  | succ k =>
    obtain ⟨x, y, hx⟩ := hs 0 (by omega)
    exact (h x y hx).elim

/- HOL4: s with clock := s.clock = s ∧ s with pc := s.pc = s ∧ s with <|pc := s.pc; clock := s.clock + k'|> = s with clock := s.clock + k' -/
theorem state_rw {γ β α : Type} (s : state α β γ) (k' : Nat) :
    { s with clock := state.clock s } = s ∧
      { s with pc := state.pc s } = s ∧
        { s with pc := state.pc s, clock := state.clock s + k' } = { s with clock := state.clock s + k' } := by
  exact ⟨rfl, rfl, rfl⟩

/- HOL4: ∀k s. all_skips s.pc s.code k ∧ ¬s.failed ⇒ ∀k'. evaluate (s with clock := s.clock + k' + k) = evaluate (s with <|pc := s.pc + k; clock := s.clock + k'|>) -/
theorem all_skips_evaluate {γ β α : Type} (k : Nat) (s : state α β γ) :
    all_skips (state.pc s) (state.code s) k ∧ ¬state.failed s →
      ∀ (k' : Nat),
        evaluate { s with clock := state.clock s + k' + k } =
          evaluate { s with pc := state.pc s + k, clock := state.clock s + k' } := by
  rintro ⟨h, hf⟩ k'
  exact runSkips k _ s hf h.2

/- HOL4: ∀k pc code. all_skips pc code k ⇒ adjust_pc pc code + 1 = adjust_pc (pc + k + 1) code -/
theorem adjust_pc_all_skips (k : Nat) (pc : Nat) (code : List sec) :
    all_skips pc code k → adjust_pc pc code + 1 = adjust_pc (pc + k + 1) code := by
  intro h
  obtain ⟨j, g, _, _, he, _⟩ := scan (α := Unit) pc code
  rwa [uniqueK h g]

/- HOL4: asm_fetch_aux (adjust_pc pc code) (filter_skip code) = x ⇒ ∃k. asm_fetch_aux (pc + k) code = x ∧ all_skips pc code k -/
theorem asm_fetch_aux_eq2 (pc : Nat) (code : List sec) (x : Option line) :
    asm_fetch_aux (adjust_pc pc code) (filter_skip code) = x → ∃ k, asm_fetch_aux (pc + k) code = x ∧ all_skips pc code k := by
  rintro rfl
  exact asm_fetch_aux_eq pc code

/- HOL4: all_skips s.pc s.code k ∧ ¬s.failed ∧ s.clock = clk + k ∧ t = s with <|pc := s.pc + k; clock := clk|> ⇒ evaluate s = evaluate t -/
theorem all_skips_evaluate_rw {γ β α : Type} (s : state α β γ) (k : Nat) (clk : Nat) (t : state α β γ) :
    all_skips (state.pc s) (state.code s) k ∧
        ¬state.failed s ∧ state.clock s = clk + k ∧ t = { s with pc := state.pc s + k, clock := clk } →
      evaluate s = evaluate t := by
  rintro ⟨h, hf, hc, rfl⟩
  have he := runSkips k clk s hf h.2
  rw [← hc] at he
  exact he

/- HOL4: ∀code. ∃k. all_skips 0 code k ∧ adjust_pc k code = 0 -/
theorem all_skips_initial_adjust (code : List sec) : ∃ k, all_skips 0 code k ∧ adjust_pc k code = 0 := by
  obtain ⟨k, h, _, he, _⟩ := scan (α := Unit) 0 code
  exact ⟨k, h, by simpa [adjZero] using he⟩

/- HOL4: ∀n1 n2 code. loc_to_pc n1 n2 (filter_skip code) = NONE ⇒ loc_to_pc n1 n2 code = NONE -/
theorem loc_to_pc_eq_NONE (n1 : Nat) (n2 : Nat) (code : List sec) :
    loc_to_pc n1 n2 (filter_skip code) = none → loc_to_pc n1 n2 code = none := by
  rw [locEq]
  exact Option.map_eq_none_iff.mp

/- HOL4: ∀n1 n2 code pc. loc_to_pc n1 n2 (filter_skip code) = SOME pc ⇒ ∃pc'. loc_to_pc n1 n2 code = SOME pc' ∧ adjust_pc pc' code = pc -/
theorem loc_to_pc_eq_SOME (n1 : Nat) (n2 : Nat) (code : List sec) (pc : Nat) :
    loc_to_pc n1 n2 (filter_skip code) = some pc → ∃ pc', loc_to_pc n1 n2 code = some pc' ∧ adjust_pc pc' code = pc := by
  rw [locEq]
  exact Option.map_eq_some_iff.mp

/- HOL4: ∀code. next_label code = next_label (filter_skip code) -/
theorem next_label_filter_skip {α : Type} (code : List sec) :
    (next_label code : Option (word_loc α)) = next_label (filter_skip code) := by
  exact nextEq code

/- HOL4: ∀code k. all_skips 0 code k ⇒ get_lab_after k code = get_lab_after 0 (filter_skip code) -/
theorem all_skips_get_lab_after {α : Type} (code : List sec) (k : Nat) :
    all_skips 0 code k → (get_lab_after k code : Option (word_loc α)) = get_lab_after 0 (filter_skip code) := by
  intro h
  obtain ⟨j, g, _, _, _, he⟩ := scan (α := α) 0 code
  rw [uniqueK h g]
  simpa [adjZero] using he

/- HOL4: ∀pc code k. all_skips pc code k ⇒ get_lab_after (pc + k) code = get_lab_after (adjust_pc pc code) (filter_skip code) -/
theorem get_lab_after_adjust {α : Type} (pc : Nat) (code : List sec) (k : Nat) :
    all_skips pc code k →
      (get_lab_after (pc + k) code : Option (word_loc α)) = get_lab_after (adjust_pc pc code) (filter_skip code) := by
  intro h
  obtain ⟨j, g, _, _, _, he⟩ := scan (α := α) pc code
  rwa [uniqueK h g]

/- HOL4: ∀n1 n2 code pc ls. loc_to_pc n1 n2 code = SOME pc ⇒ adjust_pc pc code = adjust_pc pc (code ++ ls) -/
theorem loc_to_pc_adjust_pc_append (n1 : Nat) (n2 : Nat) (code : List sec) (pc : Nat) (ls : List sec) :
    loc_to_pc n1 n2 code = some pc → adjust_pc pc code = adjust_pc pc (APPEND code ls) := by
  intro h
  have he := (locEq n1 n2 code).symm.trans (locMap n1 n2 code ls)
  rw [h] at he
  exact Option.some.inj he

/- HOL4: all_skips t1.pc t1.code k ∧
  share_mem_op m r a
    (t1 with
     <|pc := adjust_pc t1.pc t1.code; code := filter_skip t1.code; compile := arb_compile;
       compile_oracle := arb_oracle|>) = NONE ⇒
  share_mem_op m r a (t1 with pc := k + t1.pc) = NONE -/
theorem share_mem_op_NONE_filter_correct {α β γ : Type} (t1 : state α β γ) (k : Nat) (m : memop) (r : Nat) (a : addr) (arb_compile : β → List sec → Option (List (word (Fin 8)) × β)) (arb_oracle : Nat → β × List sec) :
    all_skips (state.pc t1) (state.code t1) k ∧
        share_mem_op m r a
            { t1 with
              pc := adjust_pc (state.pc t1) (state.code t1), code := filter_skip (state.code t1),
              compile := arb_compile, compile_oracle := arb_oracle } =
          none →
      share_mem_op m r a { t1 with pc := k + state.pc t1 } = none := by
  rintro ⟨_, h⟩
  generalize hs : ({ t1 with
    pc := adjust_pc t1.pc t1.code, code := filter_skip t1.code,
    compile := arb_compile, compile_oracle := arb_oracle } : state α β γ) = s at h
  rw [shareMap s _ m r a (by subst s; rfl) (by subst s; rfl) (by subst s; rfl), h]
  rfl

/- HOL4: all_skips t1.pc t1.code k ∧ t1.clock ≠ 0 ∧ t1.compile = (λc p. s1compile c (filter_skip p)) ∧ ¬t1.failed ∧
  share_mem_op m r a
    (t1 with
     <|pc := adjust_pc t1.pc t1.code; code := filter_skip t1.code; compile := s1compile;
       compile_oracle := (λn. (λ(a,b). (a,filter_skip b)) (t1.compile_oracle n))|>) = SOME (FFI_return f l,s) ⇒
  ∃s2. ∀k'.
    share_mem_op m r a (t1 with pc := k + t1.pc) = SOME (FFI_return f l,s2) ∧ state_rel s s2 ∧ ¬s.failed ∧ ¬s2.failed ∧
    share_mem_op m r a (t1 with <|pc := k + t1.pc; clock := k' + t1.clock|>) =
    SOME (FFI_return f l,s2 with clock := k' + s2.clock) -/
theorem share_mem_op_FFI_return_filter_correct {α β γ : Type} (t1 : state α β γ) (k : Nat) (s1compile : β → List sec → Option (List (word (Fin 8)) × β)) (m : memop) (r : Nat) (a : addr) (f : ffi_state γ) (l : List (word (Fin 8))) (s : state α β γ) :
    all_skips (state.pc t1) (state.code t1) k ∧
        ¬state.clock t1 = 0 ∧
          (state.compile t1 = fun c p => s1compile c (filter_skip p)) ∧
            ¬state.failed t1 ∧
              share_mem_op m r a
                  { t1 with
                    pc := adjust_pc (state.pc t1) (state.code t1), code := filter_skip (state.code t1),
                    compile := s1compile,
                    compile_oracle := fun n =>
                      let (a, b) := state.compile_oracle t1 n;
                      (a, filter_skip b) } =
                some (FFI_return f l, s) →
      ∃ s2,
        ∀ (k' : Nat),
          share_mem_op m r a { t1 with pc := k + state.pc t1 } = some (FFI_return f l, s2) ∧
            state_rel s s2 ∧
              ¬state.failed s ∧
                ¬state.failed s2 ∧
                  share_mem_op m r a { t1 with pc := k + state.pc t1, clock := k' + state.clock t1 } =
                    some (FFI_return f l, { s2 with clock := k' + state.clock s2 }) := by
  rintro ⟨h, hc, comp, hf, he⟩
  let u := { t1 with
    pc := adjust_pc t1.pc t1.code, code := filter_skip t1.code,
    compile := s1compile, compile_oracle := fun n =>
      ((t1.compile_oracle n).1, filter_skip (t1.compile_oracle n).2) }
  change share_mem_op m r a u = _ at he
  have hu := shareMap u u m r a rfl rfl rfl
  rw [he] at hu
  have hs : s = { u with regs := s.regs, ffi := f, pc := u.pc + 1, clock := u.clock - 1 } :=
    congrArg Prod.snd (Option.some.inj hu)
  let v := { t1 with regs := s.regs, ffi := f, pc := k + t1.pc + 1, clock := t1.clock - 1 }
  refine ⟨v, fun k' => ⟨?_, ⟨⟨s1compile, ?_, comp⟩, hf⟩, ?_, hf, ?_⟩⟩
  · rw [shareMap u { t1 with pc := k + t1.pc } m r a rfl rfl rfl, he]; rfl
  · apply hs.trans
    have hp := adjust_pc_all_skips _ _ _ h
    rw [Nat.add_comm t1.pc k] at hp
    dsimp only [u, v]
    rw [hp]
  · rw [hs]; exact hf
  · rw [shareMap u { t1 with pc := k + t1.pc, clock := k' + t1.clock } m r a rfl rfl rfl, he]
    simp only [Option.map_some, transfer, v, show k' + t1.clock - 1 = k' + (t1.clock - 1) by omega]

/- HOL4: all_skips t1.pc t1.code k ∧ t1.clock ≠ 0 ∧ t1.compile = (λc p. s1compile c (filter_skip p)) ∧ ¬t1.failed ∧
  share_mem_op m r a
    (t1 with
     <|pc := adjust_pc t1.pc t1.code; code := filter_skip t1.code; compile := s1compile;
       compile_oracle := (λn. (λ(a,b). (a,filter_skip b)) (t1.compile_oracle n))|>) = SOME (FFI_final f,s) ⇒
  ∃s2. share_mem_op m r a (t1 with pc := k + t1.pc) = SOME (FFI_final f,s2) ∧ s.ffi = s2.ffi -/
theorem share_mem_op_FFI_final_filter_correct {α β γ : Type} (t1 : state α β γ) (k : Nat) (s1compile : β → List sec → Option (List (word (Fin 8)) × β)) (m : memop) (r : Nat) (a : addr) (f : final_event) (s : state α β γ) :
    all_skips (state.pc t1) (state.code t1) k ∧
        ¬state.clock t1 = 0 ∧
          (state.compile t1 = fun c p => s1compile c (filter_skip p)) ∧
            ¬state.failed t1 ∧
              share_mem_op m r a
                  { t1 with
                    pc := adjust_pc (state.pc t1) (state.code t1), code := filter_skip (state.code t1),
                    compile := s1compile,
                    compile_oracle := fun n =>
                      let (a, b) := state.compile_oracle t1 n;
                      (a, filter_skip b) } =
                some (FFI_final f, s) →
      ∃ s2, share_mem_op m r a { t1 with pc := k + state.pc t1 } = some (FFI_final f, s2) ∧ state.ffi s = state.ffi s2 := by
  rintro ⟨_, _, _, _, he⟩
  let u := { t1 with
    pc := adjust_pc t1.pc t1.code, code := filter_skip t1.code,
    compile := s1compile, compile_oracle := fun n =>
      ((t1.compile_oracle n).1, filter_skip (t1.compile_oracle n).2) }
  change share_mem_op m r a u = _ at he
  have hu := shareMap u u m r a rfl rfl rfl
  rw [he] at hu
  have hs : s = u := congrArg Prod.snd (Option.some.inj hu)
  refine ⟨{ t1 with pc := k + t1.pc }, ?_, by rw [hs]⟩
  rw [shareMap u { t1 with pc := k + t1.pc } m r a rfl rfl rfl, he]; rfl

/- HOL4: ∀s1 t1 res s2.
    evaluate s1 = (res,s2) ∧ state_rel s1 t1 ∧ ¬t1.failed ⇒
    ∃k t2. evaluate (t1 with clock := s1.clock + k) = (res,t2) ∧ s2.ffi = t2.ffi -/
theorem filter_correct {α γ ffi : Type} (s1 : state α γ ffi) (t1 : state α γ ffi) (res : machine_result) (s2 : state α γ ffi) :
    evaluate s1 = (res, s2) ∧ state_rel s1 t1 ∧ ¬state.failed t1 →
      ∃ k t2, evaluate { t1 with clock := state.clock s1 + k } = (res, t2) ∧ state.ffi s2 = state.ffi t2 := by
  rintro ⟨he, rel, _⟩
  obtain ⟨k, h⟩ := forward s1 t1 rel s1.clock
  change obs (evaluate s1) = obs (evaluate { t1 with clock := s1.clock + k }) at h
  rw [he] at h
  have hr := congrArg Prod.fst h.symm
  have hf := congrArg Prod.snd h
  exact ⟨k, (evaluate { t1 with clock := s1.clock + k }).2, Prod.ext hr rfl, hf⟩

/- HOL4: ∀s t. state_rel s t ⇒ semantics s = semantics t -/
theorem state_rel_IMP_sem_EQ_sem {γ β α : Type} (s : state α β γ) (t : state α β γ) :
    state_rel s t → semantics s = semantics t := by
  intro rel
  have fail := matchRuns rel (fun q => q.1 = machine_result.Error)
  have halt : (fun b : behaviour => ∃ n u o,
      evaluate { s with clock := n } = (machine_result.Halt o, u) ∧
        b = ffi.Terminate o u.ffi.io_events) =
      (fun b : behaviour => ∃ n u o,
      evaluate { t with clock := n } = (machine_result.Halt o, u) ∧
        b = ffi.Terminate o u.ffi.io_events) := by
    funext b
    apply propext
    rw [termRun, termRun]
    exact matchRuns rel (fun q => ∃ o, q.1 = machine_result.Halt o ∧ b = ffi.Terminate o q.2.io_events)
  have traces : IMAGE (fun n => llist.fromList (run s n).2.io_events) UNIV =
      IMAGE (fun n => llist.fromList (run t n).2.io_events) UNIV := by
    funext x
    apply propext
    exact matchRuns rel (fun q => x = llist.fromList q.2.io_events ∧ True)
  unfold run obs at fail traces
  dsimp only at fail traces
  unfold semantics
  rw [fail, halt, traces]

/- HOL4: ∀s t.
    t.pc = 0 ∧ ¬t.failed ∧
    (∃scompile.
       s =
       t with
       <|code := filter_skip t.code; compile_oracle := (λ(a,b). (a,filter_skip b)) ∘ t.compile_oracle;
         compile := scompile|> ∧ t.compile = (λc p. scompile c (filter_skip p))) ∧ ¬t.failed ⇒
    semantics s = semantics t -/
theorem filter_skip_semantics {α β γ : Type} (s : state α β γ) (t : state α β γ) :
    state.pc t = 0 ∧
        ¬state.failed t ∧
          (∃ scompile,
              s =
                  { t with
                    code := filter_skip (state.code t), compile := scompile,
                    compile_oracle := (fun (a, b) => (a, filter_skip b)) ∘ state.compile_oracle t } ∧
                state.compile t = fun c p => scompile c (filter_skip p)) ∧
            ¬state.failed t →
      semantics s = semantics t := by
  rintro ⟨hp, hf, ⟨c, rfl, hc⟩, _⟩
  apply state_rel_IMP_sem_EQ_sem
  refine ⟨⟨c, ?_, hc⟩, hf⟩
  have he : adjust_pc t.pc t.code = t.pc := by rw [hp, adjZero]
  rw [he]
  rfl

/- HOL4: ∀code. EVERY sec_ends_with_label code ⇒ EVERY sec_ends_with_label (filter_skip code) -/
theorem sec_ends_with_label_filter_skip (code : List sec) :
    EVERY sec_ends_with_label code → EVERY sec_ends_with_label (filter_skip code) := by
  induction code with
  | nil => exact id
  | cons s xs ih =>
    obtain ⟨n, ls, md⟩ := s
    simp only [EVERY, filter_skip, sec_ends_with_label]
    exact fun h => ⟨keepLast ls h.1, ih h.2⟩

end lab_filterProof
