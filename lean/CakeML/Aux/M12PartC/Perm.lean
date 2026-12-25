import CakeML.Aux.M12PartC.Small

/-! The `permute` field (the content of `permute_swap_lemma`). -/

open Classical
noncomputable section
namespace Aux.M12PartC
open HOL wordLang wordSem

variable {α C F : Type}

/-- put one permutation in front of a sequence -/
def cn (a : Nat → Nat) (p : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0 => a
  | n + 1 => p n

/-- Every final permutation can be reached from some initial one, with the same outcome. -/
def PM (f : (Nat → Nat → Nat) → Option (result α) × state α C F)
    (x : Option (result α) × state α C F) : Prop :=
  x.1 = some .Error ∨ ∀ perm, ∃ perm', f perm' = (x.1, { x.2 with permute := perm })

theorem PM_err {f : (Nat → Nat → Nat) → Option (result α) × state α C F} {t : state α C F} :
    PM f (some .Error, t) := Or.inl rfl

theorem PM_same {f : (Nat → Nat → Nat) → Option (result α) × state α C F}
    {x : Option (result α) × state α C F}
    (h : ∀ perm, f perm = (x.1, { x.2 with permute := perm })) : PM f x :=
  Or.inr (fun perm => ⟨perm, h perm⟩)

theorem push_perm (envs : num_map (word_loc α) × num_map (word_loc α))
    (h : Option (Nat × prog × Nat × Nat)) (s : state α C F) (perm : Nat → Nat → Nat) :
    push_env envs h { s with permute := cn (s.permute 0) perm } =
      { push_env envs h s with permute := perm } := rfl

theorem callSt_perm (a : List (word_loc α)) (b : Option Nat)
    (envs : num_map (word_loc α) × num_map (word_loc α)) (h : Option (Nat × prog × Nat × Nat))
    (s : state α C F) (perm : Nat → Nat → Nat) :
    callSt a b envs h { s with permute := cn (s.permute 0) perm } =
      { callSt a b envs h s with permute := perm } := rfl

theorem gc_perm (t : state α C F) (l : Nat → Nat → Nat) :
    gc { t with permute := l } = (gc t).map (fun x => { x with permute := l }) := by
  rw [gc_eq, gc_eq]
  dsimp only
  cases t.gc_fun (enc_stack t.stack, t.memory, t.mdomain, t.store) with
  | none => rfl
  | some p =>
    obtain ⟨wl, m, st⟩ := p
    dsimp only
    cases dec_stack wl t.stack <;> rfl

theorem pop_perm (t : state α C F) (l : Nat → Nat → Nat) :
    pop_env { t with permute := l } = (pop_env t).map (fun x => { x with permute := l }) := by
  have hs : t.stack = [] ∨ ∃ f xs, t.stack = f :: xs := by
    cases t.stack with
    | nil => exact Or.inl rfl
    | cons f xs => exact Or.inr ⟨f, xs, rfl⟩
  rcases hs with hs | ⟨f, xs, hs⟩
  · have e : pop_env { t with permute := l } = none := pop_nil { t with permute := l } hs
    rw [e, pop_nil t hs]; rfl
  · have e : pop_env { t with permute := l } = some (popF f xs { t with permute := l }) :=
      pop_cons f xs { t with permute := l } hs
    rw [e, pop_cons f xs t hs]
    cases f; rfl

theorem PM_set_var (r : Option (ffi.ffi_result F)) (v : Nat) (s : state α C F) :
    PM (fun perm => sh_mem_set_var r v { s with permute := perm })
      (sh_mem_set_var r v s : Option (result α) × _) := by
  cases r with
  | none => exact PM_err
  | some r =>
    cases r with
    | FFI_final o => apply PM_same; intro perm; simp only [sh_mem_set_var, flush_true]
    | FFI_return a b => exact PM_same (fun perm => rfl)

theorem PM_share (op : asm.memop) (v : Nat) (a : HOL.word α) (s : state α C F) :
    PM (fun perm => share_inst op v a { s with permute := perm })
      (share_inst op v a s : Option (result α) × _) := by
  cases op with
  | Load => exact PM_set_var _ _ _
  | Load8 => exact PM_set_var _ _ _
  | Load16 => exact PM_set_var _ _ _
  | Load32 => exact PM_set_var _ _ _
  | _ =>
    simp only [share_inst, get_var]
    split
    · first
        | unfold sh_mem_store
        | unfold sh_mem_store_byte
        | unfold sh_mem_store16
        | unfold sh_mem_store32
      dsimp only
      split
      · split
        · apply PM_same; intro perm; simp only [flush_true]
        · exact PM_same (fun perm => rfl)
      · exact PM_err
    · exact PM_err

theorem PM_alloc (w : HOL.word α) (names : cutsets) (s : state α C F) :
    PM (fun perm => alloc w names { s with permute := perm }) (alloc w names s) := by
  simp only [alloc]
  cases cut_envs names s.locals with
  | none => exact PM_err
  | some envs =>
  dsimp only
  have key : ∀ perm, gc (push_env envs none (set_store stackLang.store_name.AllocSize (.Word w)
      { s with permute := cn (s.permute 0) perm })) =
      (gc (push_env envs none (set_store stackLang.store_name.AllocSize (.Word w) s))).map
        (fun x => { x with permute := perm }) :=
    fun perm => gc_perm (push_env envs none (set_store stackLang.store_name.AllocSize (.Word w) s)) perm
  cases hg : gc (push_env envs none (set_store stackLang.store_name.AllocSize (.Word w) s)) with
  | none => exact PM_err
  | some t =>
  dsimp only
  cases hp : pop_env t with
  | none => exact PM_err
  | some u =>
  dsimp only
  cases ha : get_store stackLang.store_name.AllocSize u with
  | none => exact PM_err
  | some a =>
  dsimp only
  cases hh : has_space a u with
  | none => exact PM_err
  | some h =>
  dsimp only
  refine Or.inr (fun perm => ⟨cn (s.permute 0) perm, ?_⟩)
  dsimp only
  rw [key, hg]
  dsimp only [Option.map_some]
  rw [pop_perm, hp]
  dsimp only [Option.map_some]
  rw [show get_store stackLang.store_name.AllocSize { u with permute := perm } = some a from ha]
  dsimp only
  rw [show has_space a { u with permute := perm } = some h from hh]
  dsimp only
  by_cases h1 : h
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1, flush_true, flush_true]

theorem PM_leaf (p : prog) (s : state α C F) (h : isLeaf p) :
    PM (fun perm => evaluate (p,{ s with permute := perm })) (evaluate (p,s)) := by
  refine leaf_cases (Q := fun p => PM (fun perm => evaluate (p,{ s with permute := perm })) (evaluate (p,s)))
    ?_ ?_ ?_ ?_ ?_ ?_ p h
  · intro p hp
    apply PM_same
    intro perm
    rw [quiet_form p s hp]
    exact quiet_form p { s with permute := perm } hp
  · intro n names
    simp only [evaluate, get_var]
    split
    · exact PM_alloc _ _ _
    · exact PM_err
  · intro n
    simp only [evaluate, get_var, jump_exc]
    cases sptree.lookup n s.locals with
    | none => exact PM_err
    | some w =>
    dsimp only
    by_cases hl : s.handler < s.stack.length
    · simp only [if_pos hl]
      cases LASTN (s.handler + 1) s.stack with
      | nil => exact PM_err
      | cons f ls =>
        obtain ⟨m, e0, e, o⟩ := f
        rcases o with _ | ⟨n1, l1, l2⟩
        · exact PM_err
        · exact PM_same (fun perm => rfl)
    · simp only [if_neg hl]; exact PM_err
  · intro n ms
    simp only [evaluate, get_var, flush_false, show ∀ perm, get_vars ms { s with permute := perm } =
      get_vars ms s from fun _ => get_vars_congr2 _ _ _ rfl]
    split
    · exact PM_same (fun perm => rfl)
    · exact PM_err
  · intro a b c d e n
    simp only [evaluate, get_var, flush_true]
    split
    · split
      · exact PM_err
      · split
        · split
          · exact PM_same (fun perm => rfl)
          · exact PM_same (fun perm => rfl)
        · exact PM_err
    · exact PM_err
  · intro op v e
    have h : ∀ perm, word_exp { s with permute := perm } e = word_exp s e :=
      fun perm => word_exp_congr { s with permute := perm } s rfl rfl rfl rfl e
    simp only [evaluate, h]
    split
    · exact PM_share _ _ _ _
    · exact PM_err

theorem smax_perm (a : List (word_loc α)) (b : Option Nat)
    (envs : num_map (word_loc α) × num_map (word_loc α)) (h : Option (Nat × prog × Nat × Nat))
    (s : state α C F) (perm : Nat → Nat → Nat) (stk : List (stack_frame α))
    (hs : stack_size stk = stack_size s.stack) :
    (call_env a b (push_env envs h { s with permute := perm, stack := stk })).stack_max =
      (call_env a b (push_env envs h s)).stack_max := by
  have e : ∀ (q : Nat → Nat → Nat), stack_size_frame (pF envs h { s with permute := perm, stack := stk }) =
      stack_size_frame (pF envs h s) := by
    intro q; cases h <;> rfl
  have e2 : stack_size (pF envs h { s with permute := perm, stack := stk } :: stk) =
      stack_size (pF envs h s :: s.stack) := by
    rw [ssize_cons, ssize_cons, e perm, hs]
  show OPTION_MAP2 max (OPTION_MAP2 max s.stack_max
      (stack_size (pF envs h { s with permute := perm, stack := stk } :: stk)))
      (OPTION_MAP2 (· + ·) (stack_size (pF envs h { s with permute := perm, stack := stk } :: stk)) b) = _
  rw [e2]; rfl

theorem PM_callRet (ns : List Nat) (envs : num_map (word_loc α) × num_map (word_loc α)) (rh : prog)
    (l1 l2 : Nat) (handler : Option (Nat × prog × Nat × Nat)) (r : Option (result α) × state α C F)
    (ih : ∀ q (t : state α C F), t.termdep = r.2.termdep → t.clock ≤ r.2.clock →
      PM (fun perm => evaluate (q,{ t with permute := perm })) (evaluate (q,t))) :
    PM (fun perm => callRet ns envs rh l1 l2 handler (r.1, { r.2 with permute := perm }))
      (callRet ns envs rh l1 l2 handler r) := by
  obtain ⟨r, t⟩ := r
  rcases r with _ | r
  · exact PM_err
  cases r with
  | Result v ys =>
    simp only [callRet]
    by_cases hv : v ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length
    · simp only [if_pos hv]; exact PM_err
    simp only [if_neg hv, pop_perm]
    cases hp : pop_env t with
    | none => exact PM_err
    | some u =>
    obtain ⟨c1, c2⟩ := pop_env_clock hp
    dsimp only [Option.map_some]
    by_cases hd : sptree.domain u.locals = UNION (sptree.domain envs.1) (sptree.domain envs.2)
    · simp only [if_pos hd]
      exact ih rh (set_vars ns ys u) c2 (Nat.le_of_eq c1)
    · simp only [if_neg hd]; exact PM_err
  | Exception v w =>
    rcases handler with _ | ⟨n, q, l1', l2'⟩
    · exact PM_same (fun perm => rfl)
    simp only [callRet]
    by_cases hv : v ≠ .Loc l1' l2'
    · simp only [if_pos hv]; exact PM_err
    simp only [if_neg hv]
    by_cases hd : sptree.domain t.locals = UNION (sptree.domain envs.1) (sptree.domain envs.2)
    · simp only [if_pos hd]
      exact ih q (set_var n w t) rfl (Nat.le_refl _)
    · simp only [if_neg hd]; exact PM_err
  | Break => exact PM_err
  | Continue => exact PM_err
  | Error => exact PM_err
  | _ => exact PM_same (fun perm => rfl)

theorem PM_tick (s : state α C F) :
    PM (fun perm => evaluate (.Tick,{ s with permute := perm })) (evaluate (.Tick,s)) := by
  simp only [evaluate, flush_true]
  split
  · exact PM_same (fun perm => rfl)
  · exact PM_same (fun perm => rfl)

theorem PM_locv (r l : Nat) (s : state α C F) :
    PM (fun perm => evaluate (.LocValue r l,{ s with permute := perm })) (evaluate (.LocValue r l,s)) := by
  by_cases h : sptree.domain s.code l
  · have e : ∀ t : state α C F, t.code = s.code →
        evaluate (.LocValue r l, t) = (none, set_var r (.Loc l 0) t) := by
      intro t ht
      have h' : sptree.domain t.code l := by rw [ht]; exact h
      simp only [evaluate]; exact if_pos h'
    apply PM_same
    intro perm
    rw [e s rfl]
    exact e { s with permute := perm } rfl
  · left
    simp only [evaluate]; rw [if_neg h]

theorem PM_ptreq (a b c : Nat) (d e : Int) (s : state α C F) :
    PM (fun perm => evaluate (.PtrEq a b c d e,{ s with permute := perm })) (evaluate (.PtrEq a b c d e,s)) := by
  simp only [evaluate, get_var]
  split
  · split
    · exact PM_same (fun perm => rfl)
    · exact PM_same (fun perm => rfl)
  · exact PM_err

theorem PM_all (p : prog) (s : state α C F) :
    PM (fun perm => evaluate (p,{ s with permute := perm })) (evaluate (p,s)) := by
  induction p, s using ev_ind with
  | leaf p s h => exact PM_leaf p s h
  | tick s => exact PM_tick s
  | locv r l s => exact PM_locv r l s
  | install a b c d e n s =>
    apply PM_same
    intro perm
    rw [install_form a b c d e n s]
    exact install_form a b c d e n { s with permute := perm }
  | ptreq a b c d e s => exact PM_ptreq a b c d e s
  | mt p s ih =>
    simp only [ev_MT]
    by_cases h0 : s.termdep = 0
    · simp only [if_pos h0]; exact PM_err
    simp only [if_neg h0]
    have H := ih h0
    dsimp only at H
    generalize evaluate (p,{ s with clock := MustTerminate_limit α, termdep := s.termdep - 1 }) = x at H ⊢
    by_cases h1 : x.1 = some .TimeOut
    · rw [if_pos h1]; exact PM_err
    rw [if_neg h1]
    rcases H with H | H
    · exact Or.inl H
    refine Or.inr (fun perm => ?_)
    obtain ⟨p', H⟩ := H perm
    refine ⟨p', ?_⟩
    dsimp only at H ⊢
    rw [H]
    dsimp only
    rw [if_neg h1]
  | seq p q s ih1 ih2 =>
    simp only [ev_Seq]
    have ck := evaluate_ck p s
    generalize evaluate (p,s) = x at ih1 ck ⊢
    rcases ih1 with H | H
    · rw [if_neg (by rw [H]; simp)]; exact Or.inl H
    by_cases h1 : x.1 = none
    · rw [if_pos h1]
      rcases ih2 x.2 ck.2 ck.1 with H2 | H2
      · exact Or.inl H2
      refine Or.inr (fun perm => ?_)
      obtain ⟨p2, H2⟩ := H2 perm
      obtain ⟨p1, H⟩ := H p2
      refine ⟨p1, ?_⟩
      dsimp only at H H2 ⊢
      rw [H]
      dsimp only
      rw [if_pos h1, H2]
    · rw [if_neg h1]
      refine Or.inr (fun perm => ?_)
      obtain ⟨p1, H⟩ := H perm
      refine ⟨p1, ?_⟩
      dsimp only at H ⊢
      rw [H]
      dsimp only
      rw [if_neg h1]
  | ite c r ri p q s ih1 ih2 =>
    have hi : ∀ perm, get_var_imm ri { s with permute := perm } = get_var_imm ri s := by
      intro perm; cases ri <;> rfl
    simp only [ev_If, hi, show ∀ perm, get_var r { s with permute := perm } = get_var r s from fun _ => rfl]
    split
    · split
      · split
        · exact ih1
        · exact ih2
      · exact PM_err
    · exact PM_err
  | loop names body exits s ih1 ih2 =>
    rw [ev_Loop names exits body s]
    cases hc : cut_env (names,HOL.LN) s.locals with
    | none => exact PM_err
    | some env =>
    dsimp only
    have E : ∀ perm, evaluate (.Loop names body exits,{ s with permute := perm }) = _ :=
      fun perm => ev_Loop names exits body { s with permute := perm }
    dsimp only at E
    rw [hc] at E
    dsimp only at E
    have H := ih1 env
    have ck := evaluate_ck body { s with locals := env }
    dsimp only at H
    generalize evaluate (body,{ s with locals := env }) = x at H ck ⊢
    have ck1 : x.2.clock ≤ s.clock := ck.1
    rcases H with H | H
    · have n1 : ¬ cont_loop x.1 := by rw [H]; exact fun h => h
      have n2 : x.1 ≠ some (.Break 0) := by rw [H]; simp
      rw [if_neg n1, if_neg n2, H]; exact PM_err
    by_cases h1 : cont_loop x.1
    · rw [if_pos h1]
      by_cases h2 : x.2.clock = 0
      · rw [if_pos h2]
        refine Or.inr (fun perm => ?_)
        obtain ⟨p1, H⟩ := H perm
        refine ⟨p1, ?_⟩
        dsimp only at H ⊢
        rw [E, H]
        dsimp only
        rw [if_pos h1, if_pos h2, flush_true, flush_true]
      · rw [if_neg h2]
        rcases ih2 (.Loop names body exits) (dec_clock x.2) ck.2
            (by show x.2.clock - 1 < s.clock; omega) with H2 | H2
        · exact Or.inl H2
        refine Or.inr (fun perm => ?_)
        obtain ⟨p2, H2⟩ := H2 perm
        obtain ⟨p1, H⟩ := H p2
        refine ⟨p1, ?_⟩
        dsimp only at H ⊢
        rw [E, H]
        dsimp only
        rw [if_pos h1, if_neg h2]
        exact H2
    · rw [if_neg h1]
      by_cases h2 : x.1 = some (.Break 0)
      · rw [if_pos h2]
        cases hc2 : cut_env (exits,HOL.LN) x.2.locals with
        | none => left; simp only [cut_state, hc2, Option.map_none]
        | some e =>
        refine Or.inr (fun perm => ?_)
        obtain ⟨p1, H⟩ := H perm
        refine ⟨p1, ?_⟩
        dsimp only at H ⊢
        rw [E, H]
        dsimp only
        rw [if_neg h1, if_pos h2]
        simp only [cut_state, hc2, Option.map_some]
      · rw [if_neg h2]
        refine Or.inr (fun perm => ?_)
        obtain ⟨p1, H⟩ := H perm
        refine ⟨p1, ?_⟩
        dsimp only at H ⊢
        rw [E, H]
        dsimp only
        rw [if_neg h1, if_neg h2]
  | call ret dest args handler s ih =>
    have hg : ∀ perm, get_vars args { s with permute := perm } = get_vars args s :=
      fun perm => get_vars_congr2 _ _ _ rfl
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · simp only [ev_Call_none, hg]
      cases get_vars args s with
      | none => exact PM_err
      | some ws =>
      dsimp only
      by_cases hb : bad_dest_args dest args
      · simp only [if_pos hb]; exact PM_err
      simp only [if_neg hb]
      cases find_code dest ws s.code s.stack_size with
      | none => exact PM_err
      | some fc =>
      obtain ⟨args1, callee, ss⟩ := fc
      dsimp only
      by_cases hh : handler = none
      · simp only [if_pos hh]
        by_cases hc : s.clock = 0
        · simp only [if_pos hc, flush_true]
          exact PM_same (fun perm => rfl)
        simp only [if_neg hc]
        have H := ih callee (call_env args1 ss (dec_clock s)) rfl (by show s.clock - 1 < s.clock; omega)
        generalize evaluate (callee,call_env args1 ss (dec_clock s)) = x at H ⊢
        by_cases hr : bad_fun_return x.1
        · rw [if_pos hr]; exact PM_err
        rw [if_neg hr]
        rcases H with H | H
        · exact Or.inl H
        refine Or.inr (fun perm => ?_)
        obtain ⟨p1, H⟩ := H perm
        refine ⟨p1, ?_⟩
        have H' : evaluate (callee,call_env args1 ss (dec_clock { s with permute := p1 })) =
          (x.1, { x.2 with permute := perm }) := H
        dsimp only at H' ⊢
        rw [H', if_neg hr]
      · simp only [if_neg hh]; exact PM_err
    · simp only [ev_Call_some, hg]
      cases get_vars args s with
      | none => exact PM_err
      | some ws =>
      dsimp only
      by_cases hb : bad_dest_args dest args
      · simp only [if_pos hb]; exact PM_err
      simp only [if_neg hb]
      cases find_code dest (.Loc l1 l2 :: ws) s.code s.stack_size with
      | none => exact PM_err
      | some fc =>
      obtain ⟨args1, callee, ss⟩ := fc
      dsimp only
      by_cases hd : sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT ns
      · simp only [if_pos hd]; exact PM_err
      simp only [if_neg hd]
      cases cut_envs names s.locals with
      | none => exact PM_err
      | some envs =>
      dsimp only
      by_cases hc : s.clock = 0
      · simp only [if_pos hc, flush_true]
        apply PM_same
        intro perm
        have e : (call_env args1 ss (push_env envs handler { s with permute := perm })).stack_max =
            (call_env args1 ss (push_env envs handler s)).stack_max :=
          smax_perm args1 ss envs handler s perm s.stack rfl
        rw [e]
      · simp only [if_neg hc]
        have H := ih callee (callSt args1 ss envs handler s) rfl (by show s.clock - 1 < s.clock; omega)
        have ck := evaluate_ck callee (callSt args1 ss envs handler s)
        have R := PM_callRet ns envs rh l1 l2 handler (evaluate (callee,callSt args1 ss envs handler s)) (by
          intro q t e1 e2
          have e3 : (evaluate (callee,callSt args1 ss envs handler s)).2.clock ≤ s.clock - 1 := ck.1
          exact ih q t (e1.trans ck.2) (by omega))
        generalize evaluate (callee,callSt args1 ss envs handler s) = x at H R ⊢
        rcases H with H | H
        · left
          obtain ⟨r, t⟩ := x
          have H : r = some .Error := H
          subst H; rfl
        rcases R with R | R
        · exact Or.inl R
        refine Or.inr (fun perm => ?_)
        obtain ⟨p2, R⟩ := R perm
        obtain ⟨p1, H⟩ := H p2
        refine ⟨cn (s.permute 0) p1, ?_⟩
        dsimp only
        rw [callSt_perm]
        exact (congrArg (callRet ns envs rh l1 l2 handler) H).trans R

/-! ### Stacks up to permutation -/

/-- the relation `PERM_STACK` -/
def pmF (s1 s2 : stack_frame α) : Prop :=
  match s1, s2 with
  | .StackFrame ss l env h, .StackFrame ss' l' env' h' =>
      ss = ss' ∧ h = h' ∧ l = l' ∧ HOL.PERM env env' ∧ HOL.ALL_DISTINCT (env.map Prod.fst)

/-- `y` is the outcome `x` up to `permute` and the order inside stack frames. -/
def PO2 (x y : Option (result α) × state α C F) : Prop :=
  x.1 = some .Error ∨ ∃ perm' stk', y = (x.1, { x.2 with permute := perm', stack := stk' }) ∧
    LIST_REL pmF stk' x.2.stack

theorem PO2_err {t : state α C F} {y : Option (result α) × state α C F} :
    PO2 (some .Error, t) y := Or.inl rfl

theorem PO2_mk {x y : Option (result α) × state α C F} (perm' : Nat → Nat → Nat)
    (stk' : List (stack_frame α)) (h : y = (x.1, { x.2 with permute := perm', stack := stk' }))
    (h2 : LIST_REL pmF stk' x.2.stack) : PO2 x y := Or.inr ⟨perm', stk', h, h2⟩

theorem pmF_size (a b : stack_frame α) (h : pmF a b) : stack_size_frame a = stack_size_frame b := by
  obtain ⟨n, l0, l, o⟩ := a
  obtain ⟨n', l0', l', o'⟩ := b
  obtain ⟨rfl, rfl, _⟩ := h
  cases o <;> rfl

theorem pm_size {s t : List (stack_frame α)} (h : LIST_REL pmF s t) : stack_size s = stack_size t :=
  ssize_congr pmF_size h

theorem lr_cons_right {β γ : Type} {R : β → γ → Prop} {a : γ} {s : List γ} {t : List β}
    (h : LIST_REL R t (a :: s)) : ∃ b t', t = b :: t' ∧ R b a ∧ LIST_REL R t' s := by
  cases t with
  | nil => exact h.elim
  | cons b t' => exact ⟨b, t', rfl, h.1, h.2⟩

theorem pmF_locals {l e : List (Nat × word_loc α)} (h : HOL.PERM l e)
    (hd : HOL.ALL_DISTINCT (l.map Prod.fst)) : sptree.fromAList l = sptree.fromAList e :=
  fromAList_perm ((Aux.PERM_iff _ _).1 h) ((Aux.ALL_DISTINCT_iff _).1 hd)

theorem pm_push (envs : num_map (word_loc α) × num_map (word_loc α))
    (h : Option (Nat × prog × Nat × Nat)) (s : state α C F) (perm : Nat → Nat → Nat)
    (stk : List (stack_frame α)) (hs : LIST_REL pmF stk s.stack) (a : List (word_loc α)) (b : Option Nat) :
    ∃ perm' stk', callSt a b envs h { s with permute := perm, stack := stk } =
        { callSt a b envs h s with permute := perm', stack := stk' } ∧
      LIST_REL pmF stk' (callSt a b envs h s).stack := by
  refine ⟨fun n => perm (n+1), pF envs h { s with permute := perm } :: stk, ?_, ?_⟩
  · have e1 : (callSt a b envs h { s with permute := perm, stack := stk }).stack_max =
        (callSt a b envs h s).stack_max :=
      smax_perm a b envs h (dec_clock s) perm stk (pm_size hs)
    have e2 : (callSt a b envs h { s with permute := perm, stack := stk }).handler =
        (callSt a b envs h s).handler := by
      cases h with
      | none => rfl
      | some h => exact lr_length hs
    have e3 : callSt a b envs h { s with permute := perm, stack := stk } =
        { callSt a b envs h s with
          permute := fun n => perm (n+1), stack := pF envs h { s with permute := perm } :: stk,
          stack_max := (callSt a b envs h { s with permute := perm, stack := stk }).stack_max,
          handler := (callSt a b envs h { s with permute := perm, stack := stk }).handler } := rfl
    rw [e3, e1, e2]
  · refine ⟨⟨rfl, rfl, rfl, ?_, ?_⟩, hs⟩
    · exact (Aux.PERM_iff _ _).2 ((e2l_perm _ _).trans (e2l_perm _ _).symm)
    · exact (Aux.ALL_DISTINCT_iff _).2 (e2l_nodup _ _)

theorem pm_pop {t u : state α C F} (hp : pop_env t = some u) (perm : Nat → Nat → Nat)
    (stk : List (stack_frame α)) (hs : LIST_REL pmF stk t.stack) :
    ∃ stk', pop_env { t with permute := perm, stack := stk } =
        some { u with permute := perm, stack := stk' } ∧ LIST_REL pmF stk' u.stack := by
  obtain ⟨f, xs, h1, rfl⟩ := pop_inv hp
  rw [h1] at hs
  obtain ⟨f', xs', rfl, h2, h3⟩ := lr_cons_right hs
  obtain ⟨m, e0, e, o⟩ := f
  obtain ⟨m', e0', e', o'⟩ := f'
  obtain ⟨rfl, rfl, rfl, h4, h5⟩ := h2
  refine ⟨xs', ?_, h3⟩
  have := pop_cons (.StackFrame m' e0' e' o') xs'
    { t with permute := perm, stack := .StackFrame m' e0' e' o' :: xs' } rfl
  rw [this]
  simp only [popF, pmF_locals h4 h5]

/-- codes and programs without `Alloc` and `Install` -/
def NN (p : prog) : Prop := wordConvs.no_alloc p ∧ wordConvs.no_install p
def NC (s : state α C F) : Prop := ∀ k n q md, sptree.lookup k s.code = some (n,q,md) → NN q

theorem NC_step {p : prog} {s : state α C F} (h : NN p) (hc : NC s) : NC (evaluate (p,s)).2 := by
  unfold NC
  rw [no_install_all p s h.2 (fun k n q md hk => (hc k n q md hk).2)]
  exact hc

theorem PO2_leaf (p : prog) (s : state α C F) (hl : isLeaf p) : NN p → ∀ perm stk,
    LIST_REL pmF stk s.stack →
    PO2 (evaluate (p,s)) (evaluate (p,{ s with permute := perm, stack := stk })) := by
  refine leaf_cases (Q := fun p => NN p → ∀ perm stk, LIST_REL pmF stk s.stack →
    PO2 (evaluate (p,s)) (evaluate (p,{ s with permute := perm, stack := stk }))) ?_ ?_ ?_ ?_ ?_ ?_ p hl
  · intro p hp _ perm stk hs
    refine PO2_mk perm stk ?_ ?_
    · rw [quiet_form p s hp]
      exact quiet_form p { s with permute := perm, stack := stk } hp
    · rw [quiet_form p s hp]; exact hs
  · intro n names hn; exact (hn.1 rfl).elim
  · intro n _ perm stk hs
    simp only [evaluate, get_var, jump_exc, lr_length hs]
    cases sptree.lookup n s.locals with
    | none => exact PO2_err
    | some w =>
    dsimp only
    by_cases hh : s.handler < s.stack.length
    · simp only [if_pos hh]
      have hl := lr_lastn (s.handler + 1) hs
      cases hf : LASTN (s.handler + 1) s.stack with
      | nil => exact PO2_err
      | cons f ls =>
        obtain ⟨m, e0, e, o⟩ := f
        rcases o with _ | ⟨n1, l1, l2⟩
        · exact PO2_err
        · rw [hf] at hl
          obtain ⟨f', xs', h1, h2, h3⟩ := lr_cons_right hl
          obtain ⟨m', e0', e', o'⟩ := f'
          obtain ⟨rfl, rfl, rfl, h4, h5⟩ := h2
          rw [h1]
          refine PO2_mk perm xs' ?_ h3
          simp only [pmF_locals h4 h5]
    · simp only [if_neg hh]; exact PO2_err
  · intro n ms _ perm stk hs
    simp only [evaluate, get_var, flush_false, show get_vars ms { s with permute := perm, stack := stk } =
      get_vars ms s from get_vars_congr2 _ _ _ rfl]
    split
    · exact PO2_mk perm stk rfl hs
    · exact PO2_err
  · intro a b c d e n _ perm stk hs
    simp only [evaluate, get_var, flush_true]
    split
    · split
      · exact PO2_err
      · split
        · split
          · exact PO2_mk perm [] rfl trivial
          · exact PO2_mk perm stk rfl hs
        · exact PO2_err
    · exact PO2_err
  · intro op v e _ perm stk hs
    have h : word_exp { s with permute := perm, stack := stk } e = word_exp s e :=
      word_exp_congr { s with permute := perm, stack := stk } s rfl rfl rfl rfl e
    simp only [evaluate, h]
    split
    · rename_i a _
      have key : ∀ r : Option (ffi.ffi_result F), PO2 (sh_mem_set_var r v s : Option (result α) × _)
          (sh_mem_set_var r v { s with permute := perm, stack := stk }) := by
        intro r
        cases r with
        | none => exact PO2_err
        | some r =>
          cases r with
          | FFI_final o =>
            simp only [sh_mem_set_var, flush_true]
            exact PO2_mk perm [] rfl trivial
          | FFI_return a b => exact PO2_mk perm stk rfl hs
      cases op with
      | Load => exact key _
      | Load8 => exact key _
      | Load16 => exact key _
      | Load32 => exact key _
      | _ =>
        simp only [share_inst, get_var]
        split
        · first
            | unfold sh_mem_store
            | unfold sh_mem_store_byte
            | unfold sh_mem_store16
            | unfold sh_mem_store32
          dsimp only
          split
          · split
            · simp only [flush_true]; exact PO2_mk perm [] rfl trivial
            · exact PO2_mk perm stk rfl hs
          · exact PO2_err
        · exact PO2_err
    · exact PO2_err

theorem PO2_callRet (ns : List Nat) (envs : num_map (word_loc α) × num_map (word_loc α)) (rh : prog)
    (l1 l2 : Nat) (handler : Option (Nat × prog × Nat × Nat)) (r : Option (result α) × state α C F)
    (perm : Nat → Nat → Nat) (stk : List (stack_frame α)) (hs : LIST_REL pmF stk r.2.stack)
    (ih : ∀ q (t : state α C F), t.termdep = r.2.termdep → t.clock ≤ r.2.clock → t.code = r.2.code →
      (q = rh ∨ ∃ n a b, handler = some (n,q,a,b)) → ∀ perm stk, LIST_REL pmF stk t.stack →
      PO2 (evaluate (q,t)) (evaluate (q,{ t with permute := perm, stack := stk }))) :
    PO2 (callRet ns envs rh l1 l2 handler r)
      (callRet ns envs rh l1 l2 handler (r.1, { r.2 with permute := perm, stack := stk })) := by
  obtain ⟨r, t⟩ := r
  rcases r with _ | r
  · exact PO2_err
  cases r with
  | Result v ys =>
    simp only [callRet]
    by_cases hv : v ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length
    · simp only [if_pos hv]; exact PO2_err
    simp only [if_neg hv]
    cases hp : pop_env t with
    | none => exact PO2_err
    | some u =>
    obtain ⟨c1, c2⟩ := pop_env_clock hp
    have c3 : u.code = t.code := by
      obtain ⟨⟨m, e0, e, o⟩, xs, _, rfl⟩ := pop_inv hp; rfl
    obtain ⟨stk', h1, h2⟩ := pm_pop hp perm stk hs
    rw [h1]
    dsimp only
    by_cases hd : sptree.domain u.locals = UNION (sptree.domain envs.1) (sptree.domain envs.2)
    · simp only [if_pos hd]
      exact ih rh (set_vars ns ys u) c2 (Nat.le_of_eq c1) c3 (Or.inl rfl) perm stk' h2
    · simp only [if_neg hd]; exact PO2_err
  | Exception v w =>
    rcases handler with _ | ⟨n, q, l1', l2'⟩
    · exact PO2_mk perm stk rfl hs
    simp only [callRet]
    by_cases hv : v ≠ .Loc l1' l2'
    · simp only [if_pos hv]; exact PO2_err
    simp only [if_neg hv]
    by_cases hd : sptree.domain t.locals = UNION (sptree.domain envs.1) (sptree.domain envs.2)
    · simp only [if_pos hd]
      exact ih q (set_var n w t) rfl (Nat.le_refl _) rfl (Or.inr ⟨_, _, _, rfl⟩) perm stk hs
    · simp only [if_neg hd]; exact PO2_err
  | Break => exact PO2_err
  | Continue => exact PO2_err
  | Error => exact PO2_err
  | _ => exact PO2_mk perm stk rfl hs

theorem PO2_all (p : prog) (s : state α C F) : NN p → NC s → ∀ perm stk,
    LIST_REL pmF stk s.stack →
    PO2 (evaluate (p,s)) (evaluate (p,{ s with permute := perm, stack := stk })) := by
  induction p, s using ev_ind with
  | leaf p s h => intro hn _; exact PO2_leaf p s h hn
  | tick s =>
    intro _ _ perm stk hs
    simp only [evaluate, flush_true]
    split
    · exact PO2_mk perm [] rfl trivial
    · exact PO2_mk perm stk rfl hs
  | locv r l s =>
    intro _ _ perm stk hs
    simp only [evaluate]
    split
    · exact PO2_mk perm stk rfl hs
    · exact PO2_err
  | install a b c d e n s => intro hn; exact (hn.2 rfl).elim
  | ptreq a b c d e s =>
    intro _ _ perm stk hs
    simp only [evaluate, get_var]
    split
    · split
      · exact PO2_mk perm stk rfl hs
      · exact PO2_mk perm stk rfl hs
    · exact PO2_err
  | mt p s ih =>
    intro hn hc perm stk hs
    simp only [ev_MT]
    by_cases h0 : s.termdep = 0
    · simp only [if_pos h0]; exact PO2_err
    simp only [if_neg h0]
    have H := ih h0 ⟨hn.1.2, hn.2.2⟩ hc perm stk hs
    dsimp only at H
    generalize evaluate (p,{ s with clock := MustTerminate_limit α, termdep := s.termdep - 1 }) = x at H ⊢
    by_cases h1 : x.1 = some .TimeOut
    · rw [if_pos h1]; exact PO2_err
    rw [if_neg h1]
    rcases H with H | ⟨p', k', H, H'⟩
    · exact Or.inl H
    refine PO2_mk p' k' ?_ H'
    rw [H]
    dsimp only
    rw [if_neg h1]
  | seq p q s ih1 ih2 =>
    intro hn hc perm stk hs
    simp only [ev_Seq]
    have ck := evaluate_ck p s
    have H := ih1 ⟨hn.1.1, hn.2.1⟩ hc perm stk hs
    have hc' := NC_step (p := p) (s := s) ⟨hn.1.1, hn.2.1⟩ hc
    generalize evaluate (p,s) = x at H ck hc' ⊢
    rcases H with H | ⟨p', k', H, H'⟩
    · rw [if_neg (by rw [H]; simp)]; exact Or.inl H
    rw [H]
    dsimp only
    by_cases h1 : x.1 = none
    · rw [if_pos h1, if_pos h1]
      exact ih2 x.2 ck.2 ck.1 ⟨hn.1.2, hn.2.2⟩ hc' p' k' H'
    · rw [if_neg h1, if_neg h1]
      exact PO2_mk p' k' rfl H'
  | ite c r ri p q s ih1 ih2 =>
    intro hn hc perm stk hs
    have hi : get_var_imm ri { s with permute := perm, stack := stk } = get_var_imm ri s := by
      cases ri <;> rfl
    simp only [ev_If, hi, show get_var r { s with permute := perm, stack := stk } = get_var r s from rfl]
    split
    · split
      · split
        · exact ih1 ⟨hn.1.1, hn.2.1⟩ hc perm stk hs
        · exact ih2 ⟨hn.1.2, hn.2.2⟩ hc perm stk hs
      · exact PO2_err
    · exact PO2_err
  | loop names body exits s ih1 ih2 =>
    intro hn hc perm stk hs
    rw [ev_Loop names exits body s, ev_Loop names exits body { s with permute := perm, stack := stk }]
    dsimp only
    cases cut_env (names,HOL.LN) s.locals with
    | none => exact PO2_err
    | some env =>
    dsimp only
    have H := ih1 env ⟨hn.1, hn.2⟩ hc perm stk hs
    have ck := evaluate_ck body { s with locals := env }
    have hc' := NC_step (p := body) (s := { s with locals := env }) ⟨hn.1, hn.2⟩ hc
    dsimp only at H
    generalize evaluate (body,{ s with locals := env }) = x at H ck hc' ⊢
    have ck1 : x.2.clock ≤ s.clock := ck.1
    rcases H with H | ⟨p', k', H, H'⟩
    · have n1 : ¬ cont_loop x.1 := by rw [H]; exact fun h => h
      have n2 : x.1 ≠ some (.Break 0) := by rw [H]; simp
      rw [if_neg n1, if_neg n2, H]; exact PO2_err
    rw [H]
    dsimp only
    by_cases h1 : cont_loop x.1
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : x.2.clock = 0
      · rw [if_pos h2, if_pos h2, flush_true, flush_true]
        exact PO2_mk p' [] rfl trivial
      · rw [if_neg h2, if_neg h2]
        exact ih2 (.Loop names body exits) (dec_clock x.2) ck.2
            (by show x.2.clock - 1 < s.clock; omega) hn hc' p' k' H'
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : x.1 = some (.Break 0)
      · rw [if_pos h2, if_pos h2]
        simp only [cut_state]
        cases cut_env (exits,HOL.LN) x.2.locals with
        | none => exact PO2_err
        | some e => exact PO2_mk p' k' rfl H'
      · rw [if_neg h2, if_neg h2]
        exact PO2_mk p' k' rfl H'
  | call ret dest args handler s ih =>
    intro hn hc perm stk hs
    have hg : get_vars args { s with permute := perm, stack := stk } = get_vars args s :=
      get_vars_congr2 _ _ _ rfl
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · simp only [ev_Call_none, hg]
      cases get_vars args s with
      | none => exact PO2_err
      | some ws =>
      dsimp only
      by_cases hb : bad_dest_args dest args
      · simp only [if_pos hb]; exact PO2_err
      simp only [if_neg hb]
      cases hf : find_code dest ws s.code s.stack_size with
      | none => exact PO2_err
      | some fc =>
      obtain ⟨args1, callee, ss⟩ := fc
      dsimp only
      by_cases hh : handler = none
      · simp only [if_pos hh]
        by_cases hk : s.clock = 0
        · simp only [if_pos hk, flush_true]
          exact PO2_mk perm [] rfl trivial
        simp only [if_neg hk]
        obtain ⟨k, a, md, hl⟩ := fc_lookup hf
        have H := ih callee (call_env args1 ss (dec_clock s)) rfl
          (by show s.clock - 1 < s.clock; omega) (hc k a _ md hl) hc perm stk hs
        have E : call_env args1 ss (dec_clock { s with permute := perm, stack := stk }) =
            { call_env args1 ss (dec_clock s) with permute := perm, stack := stk } := by
          simp only [call_env, dec_clock, pm_size hs]
        rw [E]
        generalize evaluate (callee,call_env args1 ss (dec_clock s)) = x at H ⊢
        by_cases hr : bad_fun_return x.1
        · rw [if_pos hr]; exact PO2_err
        rw [if_neg hr]
        rcases H with H | ⟨p', k', H, H'⟩
        · exact Or.inl H
        refine PO2_mk p' k' ?_ H'
        rw [H, if_neg hr]
      · simp only [if_neg hh]; exact PO2_err
    · simp only [ev_Call_some, hg]
      cases get_vars args s with
      | none => exact PO2_err
      | some ws =>
      dsimp only
      by_cases hb : bad_dest_args dest args
      · simp only [if_pos hb]; exact PO2_err
      simp only [if_neg hb]
      cases hf : find_code dest (.Loc l1 l2 :: ws) s.code s.stack_size with
      | none => exact PO2_err
      | some fc =>
      obtain ⟨args1, callee, ss⟩ := fc
      dsimp only
      by_cases hd : sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT ns
      · simp only [if_pos hd]; exact PO2_err
      simp only [if_neg hd]
      cases cut_envs names s.locals with
      | none => exact PO2_err
      | some envs =>
      dsimp only
      by_cases hk : s.clock = 0
      · simp only [if_pos hk, flush_true]
        refine PO2_mk perm [] ?_ trivial
        rw [smax_perm args1 ss envs handler s perm stk (pm_size hs)]
      · simp only [if_neg hk]
        obtain ⟨k, a, md, hl⟩ := fc_lookup hf
        have hn' := hc k a _ md hl
        obtain ⟨p1, k1, E, E'⟩ := pm_push envs handler s perm stk hs args1 ss
        rw [E]
        have H := ih callee (callSt args1 ss envs handler s) rfl
          (by show s.clock - 1 < s.clock; omega) hn' hc p1 k1 E'
        have ck := evaluate_ck callee (callSt args1 ss envs handler s)
        have hc' : NC (evaluate (callee,callSt args1 ss envs handler s)).2 := NC_step hn' hc
        generalize evaluate (callee,callSt args1 ss envs handler s) = x at H ck hc' ⊢
        rcases H with H | ⟨p', k', H, H'⟩
        · left
          obtain ⟨r, t⟩ := x
          have H : r = some .Error := H
          subst H; rfl
        rw [H]
        refine PO2_callRet ns envs rh l1 l2 handler x p' k' H' ?_
        intro q t e1 e2 e3 hq
        have e4 : x.2.clock ≤ s.clock - 1 := ck.1
        refine ih q t (e1.trans ck.2) (by omega) ?_ ?_
        · rcases hq with rfl | ⟨n, a, b, rfl⟩
          · exact ⟨ncs_ret hn.1, ncs_ret hn.2⟩
          · exact ⟨ncs_han hn.1, ncs_han hn.2⟩
        · unfold NC; rw [e3]; exact hc'

end Aux.M12PartC
