import CakeML.Compiler.Backend.WordRemove
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Aux.M13PartJ.WordRemoveSim

open Classical
noncomputable section

namespace word_removeProof
open HOL wordLang wordSem word_remove backend_common ffi

/- HOL4: compile_state clk c s =
    s with <| clock := s.clock + clk; termdep := 0;
      code := map (I ## remove_must_terminate ## I) s.code;
      compile_oracle := (I ## MAP (I ## I ## remove_must_terminate ## I)) ∘ s.compile_oracle;
      compile := c |> -/
def compile_state {α C F : Type} (clk : Nat)
    (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) →
      Option (List word8 × List (HOL.word α) × C))
    (s : wordSem.state α C F) : wordSem.state α C F :=
  { s with
    clock := s.clock + clk
    termdep := 0
    code := sptree.map (fun p => (p.1, word_remove.remove_must_terminate p.2.1, p.2.2)) s.code
    compile_oracle := fun n =>
      let (c0, ps) := s.compile_oracle n
      (c0, ps.map (fun p => (p.1, p.2.1, word_remove.remove_must_terminate p.2.2.1, p.2.2.2)))
    compile := c }

/- HOL4: ∀prog st res rst. evaluate (prog,st) = (res,rst) ∧ st.compile = (λcfg. c cfg ∘ MAP (I ## I ## remove_must_terminate ## I)) ∧ res ≠ SOME Error ⇒ ∃clk. evaluate (remove_must_terminate prog,compile_state clk c st) = (res,compile_state 0 c rst) -/
theorem word_remove_correct {α C F : Type}
  (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C)) : ∀ (prog : wordLang.prog) (st : wordSem.state α C F) (res : Option (wordSem.result α)) (rst : wordSem.state α C F),
  evaluate (prog, st) = (res, rst) ∧ st.compile = (fun cfg => c cfg ∘ HOL.MAP (fun p => (p.1, p.2.1, remove_must_terminate p.2.2.1, p.2.2.2))) ∧ res ≠ some .Error →
    ∃ clk, evaluate (remove_must_terminate prog, compile_state clk c st) = (res, compile_state 0 c rst) := by
  rintro prog st res rst ⟨he, hc, hn⟩
  have h := Aux.M13PartJ.rm_correct (c := c) prog st hc (by rw [he]; exact hn)
  rw [he] at h
  exact h

/- HOL4: word_exp (compile_state clk c s) y = word_exp s y -/
theorem word_exp_compile_state {α C F : Type}
  (clk : Nat) (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
  (s : wordSem.state α C F) (y : wordLang.exp) : word_exp (compile_state clk c s) y = word_exp s y := by
  induction y using (_root_.measure (fun z : wordLang.exp => sizeOf z)).wf.induction with
  | h y ih =>
    cases y with
    | Const i => simp [word_exp]
    | Var v => simp [word_exp, get_var, compile_state]
    | Lookup v => simp [word_exp, get_store, compile_state]
    | Load e =>
      simp only [word_exp]
      rw [ih e (by change sizeOf e < sizeOf (Load e); simp [wordLang.exp._sizeOf_inst])]
      simp [mem_load, compile_state]
    | Op op es =>
      simp only [word_exp]
      have hm : ∀ xs, (∀ e, WellFoundedRelation.rel e (Op op xs) →
          word_exp (compile_state clk c s) e = word_exp s e) →
          xs.map (word_exp (compile_state clk c s)) = xs.map (word_exp s) := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons e es ihs =>
          intro hrec
          simp only [List.map_cons]
          rw [hrec e (by change sizeOf e < sizeOf (Op op (e :: es)); simp [wordLang.exp._sizeOf_inst]; omega)]
          congr 1
          apply ihs
          intro e' he'
          apply hrec e'
          change sizeOf e' < sizeOf (Op op es) at he'
          change sizeOf e' < sizeOf (Op op (e :: es))
          simp [wordLang.exp._sizeOf_inst] at he'
          simp [wordLang.exp._sizeOf_inst]
          omega
      have hm' := hm es ih
      rw [hm']
    | Shift sh e₁ e₂ =>
      simp only [word_exp]
      rw [ih e₁ (by change sizeOf e₁ < sizeOf (Shift sh e₁ e₂); simp [wordLang.exp._sizeOf_inst]; omega),
        ih e₂ (by change sizeOf e₂ < sizeOf (Shift sh e₁ e₂); simp [wordLang.exp._sizeOf_inst]; omega)]
/- HOL4: unset_var x (compile_state clk c s) = compile_state clk c (unset_var x s) -/
theorem unset_var_compile_state : unset_var x (compile_state clk c s) = compile_state clk c (unset_var x s) := by
  simp [unset_var, compile_state]
/- HOL4: set_vars xs ys (compile_state clk c s) = compile_state clk c (set_vars xs ys s) -/
theorem set_vars_compile_state : set_vars xs ys (compile_state clk c s) = compile_state clk c (set_vars xs ys s) := by
  simp [set_vars, compile_state]
/- HOL4: set_var x y (compile_state clk c s) = compile_state clk c (set_var x y s) -/
theorem set_var_compile_state : set_var x y (compile_state clk c s) = compile_state clk c (set_var x y s) := by
  simp [set_var, compile_state]
/- HOL4: set_store x y (compile_state clk c s) = compile_state clk c (set_store x y s) -/
theorem set_store_compile_state : set_store x y (compile_state clk c s) = compile_state clk c (set_store x y s) := by
  simp [set_store, compile_state]
/- HOL4: set_fp_var x y (compile_state clk c s) = compile_state clk c (set_fp_var x y s) -/
theorem set_fp_var_compile_state : set_fp_var x y (compile_state clk c s) = compile_state clk c (set_fp_var x y s) := by
  simp [set_fp_var, compile_state]
/- HOL4: push_env env h (compile_state clk c s) = compile_state clk c (push_env env h s) -/
theorem push_env_compile_state : push_env env h (compile_state clk c s) = compile_state clk c (push_env env h s) := by
  simp [push_env, env_to_list, compile_state]
/- HOL4: push_env x (case handler of NONE => NONE | SOME (v,prog,l1,l2) => SOME (v,f prog,l1,l2)) = push_env x handler -/
theorem push_env_case_handler {α C F : Type} (x : HOL.num_map (wordSem.word_loc α) × HOL.num_map (wordSem.word_loc α))
    (handler : Option (Nat × wordLang.prog × Nat × Nat)) (f : wordLang.prog → wordLang.prog) :
    (@push_env α C F x (match handler with | none => none | some (v, prog, l1, l2) => some (v, f prog, l1, l2))) =
      (@push_env α C F x handler) := by
  cases handler <;> rfl
/- HOL4: pop_env (compile_state clk c s) = OPTION_MAP (compile_state clk c) (pop_env s) -/
theorem pop_env_compile_state : pop_env (compile_state clk c s) = HOL.OPTION_MAP (compile_state clk c) (pop_env s) := by
  cases hs : s.stack with
  | nil => simp [pop_env, compile_state, hs, HOL.OPTION_MAP]
  | cons f fs =>
    cases f with
    | StackFrame m e0 e h =>
      cases h <;> simp [pop_env, compile_state, hs, HOL.OPTION_MAP]
/- HOL4: mem_store x y (compile_state clk c s) = OPTION_MAP (compile_state clk c) (mem_store x y s) -/
theorem mem_store_compile_state : mem_store x y (compile_state clk c s) = HOL.OPTION_MAP (compile_state clk c) (mem_store x y s) := by
  by_cases h : s.mdomain x <;> simp [mem_store, compile_state, HOL.OPTION_MAP, h]
/- HOL4: mem_load w (compile_state clk c s) = mem_load w s -/
theorem mem_load_compile_state : mem_load w (compile_state clk c s) = mem_load w s := by
  simp [mem_load, compile_state]
/- HOL4: jump_exc (compile_state clk c s) = OPTION_MAP (compile_state clk c ## I) (jump_exc s) -/
theorem jump_exc_compile_state {α C F : Type} (clk : Nat)
    (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
    (s : wordSem.state α C F) :
    jump_exc (compile_state clk c s) = HOL.OPTION_MAP (fun p => (compile_state clk c p.1, p.2)) (jump_exc s) := by
  unfold jump_exc
  simp only [compile_state]
  split
  · split
    · rfl
    · rfl
  · rfl
/- HOL4: has_space n (compile_state clk c s) = has_space n s -/
theorem has_space_compile_state : has_space n (compile_state clk c s) = has_space n s := by
  simp [has_space, compile_state, get_store]
/- HOL4: get_vars xs (compile_state clk c s) = get_vars xs s -/
theorem get_vars_compile_state : get_vars xs (compile_state clk c s) = get_vars xs s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [get_vars]
    rw [show get_var x (compile_state clk c s) = get_var x s by simp [get_var, compile_state], ih]
/- HOL4: get_var_imm x (compile_state clk c s) = get_var_imm x s -/
theorem get_var_imm_compile_state : get_var_imm x (compile_state clk c s) = get_var_imm x s := by
  cases x <;> simp [get_var_imm, get_var, compile_state]
/- HOL4: get_var x (compile_state clk c s) = get_var x s -/
theorem get_var_compile_state : get_var x (compile_state clk c s) = get_var x s := by
  simp [get_var, compile_state]
/- HOL4: get_store x (compile_state clk c s) = get_store x s -/
theorem get_store_compile_state : get_store x (compile_state clk c s) = get_store x s := by
  simp [get_store, compile_state]
/- HOL4: get_fp_var x (compile_state clk c s) = get_fp_var x s -/
theorem get_fp_var_compile_state : get_fp_var x (compile_state clk c s) = get_fp_var x s := by
  simp [get_fp_var, compile_state]
/- HOL4: gc (compile_state clk c s) = OPTION_MAP (compile_state clk c) (gc s) -/
theorem gc_compile_state : gc (compile_state clk c s) = HOL.OPTION_MAP (compile_state clk c) (gc s) := by
  unfold gc
  simp only [compile_state]
  generalize hg : s.gc_fun (enc_stack s.stack, s.memory, s.mdomain, s.store) = g
  cases g with
  | none => simp [HOL.OPTION_MAP, compile_state]
  | some val =>
    rcases val with ⟨wl, m, st⟩
    generalize hd : dec_stack wl s.stack = d
    cases d with
    | none => simp [HOL.OPTION_MAP, hd, compile_state]
    | some stack => simp [HOL.OPTION_MAP, hd, compile_state]
/- HOL4: flush_state x (compile_state clk c z) = compile_state clk c (flush_state x z) -/
theorem flush_state_compile_state : flush_state x (compile_state clk c z) = compile_state clk c (flush_state x z) := by
  by_cases h : x <;> simp [flush_state, compile_state, h]
/- HOL4: find_code d l (map (I ## f ## I) t) lsz = OPTION_MAP (I ## f ## I) (find_code d l t lsz) -/
theorem find_code_map_I {α β γ δ ε : Type} (f : β → γ) (d : Option Nat) (l : List (wordSem.word_loc α))
    (t : HOL.num_map (Nat × β × ε)) (lsz : HOL.num_map δ) :
    find_code d l (sptree.map (fun p => (p.1, f p.2.1, p.2.2)) t) lsz =
      HOL.OPTION_MAP (fun p => (p.1, f p.2.1, p.2.2)) (find_code d l t lsz) := by
  cases d with
  | some p =>
    cases h : sptree.lookup p t with
    | none => simp [find_code, HOL.OPTION_MAP, Aux.lookup_map, h]
    | some v =>
      rcases v with ⟨arity, exp, md⟩
      simp [find_code, HOL.OPTION_MAP, Aux.lookup_map, h]
      by_cases hl : l.length = arity <;> simp [hl, HOL.OPTION_MAP]
  | none =>
    by_cases hl : l = []
    · simp [find_code, HOL.OPTION_MAP, hl]
    · simp only [find_code, hl, ↓reduceIte]
      cases hlast : l.getLast? with
      | none => rfl
      | some z =>
        cases z with
        | Word w => rfl
        | Loc loc n =>
          cases n with
          | zero =>
            cases h : sptree.lookup loc t with
            | none => simp [Aux.lookup_map, h, HOL.OPTION_MAP]
            | some v =>
              rcases v with ⟨arity, exp, md⟩
              simp [Aux.lookup_map, h]
              by_cases hl' : l.length = arity + 1 <;> simp [hl', HOL.OPTION_MAP]
          | succ n => rfl
/- HOL4: cut_state names (compile_state clk c s) = OPTION_MAP (compile_state clk c) (cut_state names s) -/
theorem cut_state_compile_state : cut_state names (compile_state clk c s) = HOL.OPTION_MAP (compile_state clk c) (cut_state names s) := by
  unfold cut_state
  simp only [compile_state]
  generalize he : cut_env names s.locals = e
  cases e with
  | none => simp [HOL.OPTION_MAP]
  | some env => simp [HOL.OPTION_MAP, compile_state]
/- HOL4: evaluate (p, compile_state clk c s) = (res, compile_state 0 c s') ∧ res ≠ SOME TimeOut ⇒ ∀extra. evaluate (p, compile_state (clk + extra) c s) = (res, compile_state extra c s') -/
theorem evaluate_add_clock_compile_state {α C F : Type}
  (p : wordLang.prog) (clk extra : Nat)
  (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
  (s s' : wordSem.state α C F) (res : Option (wordSem.result α)) :
  evaluate (p, compile_state clk c s) = (res, compile_state 0 c s') ∧ res ≠ some .TimeOut →
    evaluate (p, compile_state (clk + extra) c s) = (res, compile_state extra c s') := by
  rintro ⟨h, hr⟩
  have e := (Aux.M12PartC.ev_shift p (compile_state clk c s)) extra 0 (by omega)
    (by intro ht; rw [h] at ht; exact (hr ht).elim)
  rw [h] at e
  simpa [Aux.M12PartC.sh, compile_state, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using e
/- HOL4: s.clock ≠ 0 ⇒ compile_state clk c (dec_clock s) = dec_clock (compile_state clk c s) -/
theorem compile_state_dec_clock : s.clock ≠ 0 → compile_state clk c (dec_clock s) = dec_clock (compile_state clk c s) := by
  intro hs
  simp [dec_clock, compile_state]
  omega
/- HOL4: call_env x lsz (compile_state clk c z) = compile_state clk c (call_env x lsz z) -/
theorem call_env_compile_state : call_env x lsz (compile_state clk c z) = compile_state clk c (call_env x lsz z) := by
  simp [call_env, compile_state, HOL.OPTION_MAP2]
/- HOL4: assign x y (compile_state clk c s) = OPTION_MAP (compile_state clk c) (assign x y s) -/
theorem assign_compile_state : assign x y (compile_state clk c s) = HOL.OPTION_MAP (compile_state clk c) (assign x y s) := by
  simp only [assign, word_exp_compile_state]
  cases h : word_exp s y <;> simp [h, set_var_compile_state, HOL.OPTION_MAP]
/- HOL4: inst i (compile_state clk c s) = OPTION_MAP (compile_state clk c) (inst i s) -/
theorem inst_compile_state : inst i (compile_state clk c s) = HOL.OPTION_MAP (compile_state clk c) (inst i s) := by
  rw [Aux.M12PartC.inst_form i (compile_state clk c s), Aux.M12PartC.inst_form i s]
  rw [show Aux.M12PartC.instN (compile_state clk c s) = Aux.M12PartC.instN s from rfl]
  cases inst i (Aux.M12PartC.instN s) <;> rfl
/- HOL4: alloc w names (compile_state clk c s) = (I ## compile_state clk c) (alloc w names s) -/
theorem alloc_compile_state {α C F : Type} (w : HOL.word α) (names : wordLang.cutsets) (clk : Nat)
    (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
    (s : wordSem.state α C F) :
    alloc w names (compile_state clk c s) = (fun p => (p.1, compile_state clk c p.2)) (alloc w names s) := by
  have hcut : cut_envs names (compile_state clk c s).locals = cut_envs names s.locals := by rfl
  unfold alloc
  rw [hcut]
  cases henv : cut_envs names s.locals with
  | none =>
    simp [henv, flush_state_compile_state]
  | some envs =>
    cases hgc : gc (push_env envs none (set_store stackLang.AllocSize (.Word w) s)) with
    | none =>
      simp [henv, hgc, set_store_compile_state, push_env_compile_state,
        gc_compile_state, flush_state_compile_state, HOL.OPTION_MAP]
    | some s1 =>
      cases hpop : pop_env s1 with
      | none =>
        simp [henv, hgc, hpop, set_store_compile_state, push_env_compile_state,
          gc_compile_state, pop_env_compile_state, flush_state_compile_state,
          HOL.OPTION_MAP]
      | some s2 =>
        cases hstore : get_store stackLang.AllocSize s2 with
        | none =>
          simp [henv, hgc, hpop, hstore, set_store_compile_state,
            push_env_compile_state, gc_compile_state, pop_env_compile_state,
            get_store_compile_state, flush_state_compile_state, HOL.OPTION_MAP]
        | some alloc_w =>
          cases hspace : has_space alloc_w s2 with
          | none =>
            simp [henv, hgc, hpop, hstore, hspace, set_store_compile_state,
              push_env_compile_state, gc_compile_state, pop_env_compile_state,
              get_store_compile_state, has_space_compile_state,
              flush_state_compile_state, HOL.OPTION_MAP]
          | some enough =>
            by_cases hh : enough
            · simp [henv, hgc, hpop, hstore, hspace, hh, set_store_compile_state,
                push_env_compile_state, gc_compile_state, pop_env_compile_state,
                get_store_compile_state, has_space_compile_state,
                flush_state_compile_state, HOL.OPTION_MAP]
            · simp [henv, hgc, hpop, hstore, hspace, hh, set_store_compile_state,
                push_env_compile_state, gc_compile_state, pop_env_compile_state,
                get_store_compile_state, has_space_compile_state,
                flush_state_compile_state, HOL.OPTION_MAP]
/- HOL4: (λ(k,v). (k,f v)) = (I ## f) ∧ (λ(k,v). (f k,v)) = (f ## I) -/
theorem pair_map_I {α β γ δ : Type} (f : α → β) :
  (fun p : γ × α => (p.1, f p.2)) = HOL.PAIR_MAP HOL.I f ∧
  (fun p : α × δ => (f p.1, p.2)) = HOL.PAIR_MAP f HOL.I := by
  constructor <;> funext p <;> rfl
/- HOL4: compile_state clk c s with stack := f1 = compile_state clk c (s with stack := f1) ∧ compile_state clk c s with permute := f2 = compile_state clk c (s with permute := f2) ∧ compile_state clk c s with ffi := f10 = compile_state clk c (s with ffi := f10) -/
theorem compile_state_update {α C F G : Type}
  (clk : Nat)
  (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
  (s : wordSem.state α C F)
  (f1 : List (wordSem.stack_frame α)) (f2 : Nat → Nat → Nat) (f10 : ffi_state G)
  (f9 : wordSem.buffer α α) (f8 : wordSem.buffer α (Fin 8)) (f7 : HOL.word α → wordSem.word_loc α)
  (f6 : HOL.num_map (wordSem.word_loc α)) (f5 : HOL.word α → wordSem.word_loc α)
  (f4 : HOL.fmap stackLang.store_name (wordSem.word_loc α)) (f11 : HOL.fmap Nat word64)
  (f3 : Nat) (f12 : Option Nat) (f13 : HOL.num_map Nat) (f14 : Option Nat) (f15 : Nat) :
  ({compile_state clk c s with stack := f1} = compile_state clk c ({s with stack := f1})) ∧
  ({compile_state clk c s with permute := f2} = compile_state clk c ({s with permute := f2})) ∧
  (wordSem.state.ffi_fupd (fun _ => f10) (compile_state clk c s) =
    compile_state clk c (wordSem.state.ffi_fupd (fun _ => f10) s)) ∧
  ({compile_state clk c s with data_buffer := f9} = compile_state clk c ({s with data_buffer := f9})) ∧
  ({compile_state clk c s with code_buffer := f8} = compile_state clk c ({s with code_buffer := f8})) ∧
  ({compile_state clk c s with memory := f7} = compile_state clk c ({s with memory := f7})) ∧
  ({compile_state clk c s with locals := f6} = compile_state clk c ({s with locals := f6})) ∧
  ({compile_state clk c s with memory := f5} = compile_state clk c ({s with memory := f5})) ∧
  ({compile_state clk c s with store := f4} = compile_state clk c ({s with store := f4})) ∧
  ({compile_state clk c s with fp_regs := f11} = compile_state clk c ({s with fp_regs := f11})) ∧
  ({compile_state clk c s with handler := f3} = compile_state clk c ({s with handler := f3})) ∧
  ({compile_state clk c s with locals_size := f12} = compile_state clk c ({s with locals_size := f12})) ∧
  ({compile_state clk c s with stack_size := f13} = compile_state clk c ({s with stack_size := f13})) ∧
  ({compile_state clk c s with stack_max := f14} = compile_state clk c ({s with stack_max := f14})) ∧
  ({compile_state clk c s with stack_limit := f15} = compile_state clk c ({s with stack_limit := f15})) := by
  simp [compile_state] <;> try (cases s <;> rfl)
/- HOL4: (compile_state clk c s).locals = s.locals ∧ (compile_state clk c s).permute = s.permute ∧ (compile_state clk c s).ffi = s.ffi ∧ (compile_state clk c s).code_buffer = s.code_buffer ∧ (compile_state clk c s).data_buffer = s.data_buffer ∧ (compile_state clk c s).code = map (I ## remove_must_terminate ## I) s.code ∧ (compile_state clk c s).clock = s.clock + clk ∧ (compile_state clk c s).termdep = 0 ∧ (compile_state clk c s).compile_oracle = (I ## MAP (I ## I ## remove_must_terminate ## I)) ∘ s.compile_oracle ∧ (compile_state clk c s).compile = c -/
theorem compile_state_const {α C F : Type}
  (clk : Nat)
  (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C))
  (s : wordSem.state α C F) :
  (compile_state clk c s).locals = s.locals ∧
  (compile_state clk c s).permute = s.permute ∧
  (compile_state clk c s).ffi = s.ffi ∧
  (compile_state clk c s).code_buffer = s.code_buffer ∧
  (compile_state clk c s).data_buffer = s.data_buffer ∧
  (compile_state clk c s).code = sptree.map (fun p => (p.1, remove_must_terminate p.2.1, p.2.2)) s.code ∧
  (compile_state clk c s).clock = s.clock + clk ∧
  (compile_state clk c s).termdep = 0 ∧
  (compile_state clk c s).compile_oracle = (fun n => let (c0, ps) := s.compile_oracle n; (c0, ps.map (fun p => (p.1, p.2.1, remove_must_terminate p.2.2.1, p.2.2.2)))) ∧
  (compile_state clk c s).compile = c ∧
  (compile_state clk c s).stack = s.stack ∧
  (compile_state clk c s).store = s.store ∧
  (compile_state clk c s).fp_regs = s.fp_regs ∧
  (compile_state clk c s).memory = s.memory ∧
  (compile_state clk c s).mdomain = s.mdomain ∧
  (compile_state clk c s).sh_mdomain = s.sh_mdomain ∧
  ((compile_state clk c s).be ↔ s.be) ∧
  (compile_state clk c s).gc_fun = s.gc_fun ∧
  (compile_state clk c s).handler = s.handler ∧
  (compile_state clk c s).locals_size = s.locals_size ∧
  (compile_state clk c s).stack_size = s.stack_size ∧
  (compile_state clk c s).stack_max = s.stack_max ∧
  (compile_state clk c s).stack_limit = s.stack_limit ∧
  (compile_state clk c s).ptr_eq_oracle = s.ptr_eq_oracle ∧
  (compile_state clk c s).ptr_eq_rel = s.ptr_eq_rel := by
  simp [compile_state]

end word_removeProof
