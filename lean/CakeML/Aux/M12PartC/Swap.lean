import CakeML.Aux.M12PartC.Stack

/-! `evaluate` does not look at the keys on the stack (the content of `evaluate_stack_swap`). -/

open Classical
noncomputable section
namespace Aux.M12PartC
open HOL wordLang wordSem

/-- results after which the stack is still there -/
def nrm {α : Type} : Option (result α) → Prop
  | none | some (.Result _ _) | some (.Break _) | some (.Continue _) => True
  | _ => False

/-- results that end the program -/
def ab {α : Type} : Option (result α) → Prop
  | some (.FinalFFI _) | some .TimeOut | some .NotEnoughSpace => True
  | _ => False

/-- The behaviour of a run `f` that is started with stack `stk` and handler `hd`. -/
def Sw {α C F : Type} (hd : Nat) (stk : List (stack_frame α))
    (f : List (stack_frame α) → Option (result α) × state α C F) : Prop :=
  (f stk).1 = some .Error ∨
  (ab (f stk).1 ∧ (f stk).2.stack = [] ∧ (f stk).2.locals = HOL.LN ∧ ∀ xs, vS stk xs → f xs = f stk) ∨
  (nrm (f stk).1 ∧ kS stk (f stk).2.stack ∧ (f stk).2.handler = hd ∧ ∀ xs, vS stk xs →
    ∃ st, f xs = ((f stk).1, { (f stk).2 with stack := st }) ∧ vS (f stk).2.stack st ∧ kS xs st) ∨
  (∃ x y, (f stk).1 = some (.Exception x y) ∧ hd < stk.length ∧
    ∃ e0 e n ls lss, LASTN (hd+1) stk = .StackFrame (f stk).2.locals_size e0 e (some n) :: ls ∧
      e.map Prod.fst = lss.map Prod.fst ∧
      (f stk).2.locals = sptree.union (sptree.fromAList lss) (sptree.fromAList e0) ∧
      kS (f stk).2.stack ls ∧ (f stk).2.handler = n.1 ∧
      ∀ xs e0' e' ls', LASTN (hd+1) xs = .StackFrame (f stk).2.locals_size e0' e' (some n) :: ls' →
        vS stk xs → ∃ st lss', f xs = (some (.Exception x y), { (f stk).2 with
            stack := st, locals := sptree.union (sptree.fromAList lss') (sptree.fromAList e0') }) ∧
          e'.map Prod.fst = lss'.map Prod.fst ∧ lss.map Prod.snd = lss'.map Prod.snd ∧
          vS (f stk).2.stack st ∧ kS ls' st)

variable {α C F : Type} {hd : Nat} {stk : List (stack_frame α)}
  {f h : List (stack_frame α) → Option (result α) × state α C F}

theorem Sw_err (e : (f stk).1 = some .Error) : Sw hd stk f := Or.inl e

theorem Sw_norm (r : Option (result α)) (t : state α C F) (hn : nrm r) (ht : t.handler = hd)
    (e : ∀ xs, vS stk xs → f xs = (r, { t with stack := xs })) : Sw hd stk f := by
  right; right; left
  rw [e stk (vS_refl _)]
  exact ⟨hn, kS_refl _, ht, fun xs hx => ⟨xs, e xs hx, hx, kS_refl _⟩⟩

theorem Sw_norm0 (hn : nrm (f stk).1) (ht : (f stk).2.handler = hd)
    (e : ∀ xs, vS stk xs → f xs = ((f stk).1, { (f stk).2 with stack := xs })) : Sw hd stk f :=
  Sw_norm _ _ hn ht e

theorem Sw_abort0 (hn : ab (f stk).1) (h1 : (f stk).2.stack = [])
    (h2 : (f stk).2.locals = HOL.LN) (e : ∀ xs, vS stk xs → f xs = f stk) : Sw hd stk f :=
  Or.inr (Or.inl ⟨hn, h1, h2, e⟩)

theorem Sw_abort (r : Option (result α)) (t : state α C F) (hn : ab r) (h1 : t.stack = [])
    (h2 : t.locals = HOL.LN) (e : ∀ xs, vS stk xs → f xs = (r, t)) : Sw hd stk f := by
  right; left
  rw [e stk (vS_refl _)]
  exact ⟨hn, h1, h2, fun xs hx => e xs hx⟩

/-- use of the normal case -/
theorem Sw_nrm (H : Sw hd stk f) (hn : nrm (f stk).1) :
    kS stk (f stk).2.stack ∧ (f stk).2.handler = hd ∧ ∀ xs, vS stk xs →
    ∃ st, f xs = ((f stk).1, { (f stk).2 with stack := st }) ∧ vS (f stk).2.stack st ∧ kS xs st := by
  rcases H with e | ⟨ha, _⟩ | ⟨_, H⟩ | ⟨x, y, e, _⟩
  · rw [e] at hn; exact hn.elim
  · generalize (f stk).1 = r at ha hn
    rcases r with _ | r
    · exact ha.elim
    · cases r <;> first | exact ha.elim | exact hn.elim
  · exact H
  · rw [e] at hn; exact hn.elim

theorem lastn_vS {n : Nat} {s t : List (stack_frame α)} (hv : vS s t) {m e0 e y xs}
    (hl : LASTN n s = .StackFrame m e0 e y :: xs) :
    ∃ e0' e' ls, LASTN n t = .StackFrame m e0' e' y :: ls ∧ e.map Prod.snd = e'.map Prod.snd ∧ vS xs ls := by
  have := lr_lastn n hv
  rw [hl] at this
  obtain ⟨b, t', h1, h2, h3⟩ := lr_cons_left this
  obtain ⟨m', e0', e', o'⟩ := b
  obtain ⟨h4, rfl, rfl⟩ := h2
  exact ⟨e0', e', t', h1, h4, h3⟩

theorem lastn_kS {n : Nat} {s t : List (stack_frame α)} (hv : kS s t) {m e0 e y xs}
    (hl : LASTN n s = .StackFrame m e0 e y :: xs) :
    ∃ e' ls, LASTN n t = .StackFrame m e0 e' y :: ls ∧ e.map Prod.fst = e'.map Prod.fst ∧ kS xs ls := by
  have := lr_lastn n hv
  rw [hl] at this
  obtain ⟨b, t', h1, h2, h3⟩ := lr_cons_left this
  obtain ⟨m', e0', e', o'⟩ := b
  obtain ⟨h4, rfl, rfl, rfl⟩ := h2
  exact ⟨e', t', h1, h4, h3⟩

theorem Sw_res (H : Sw hd stk f) (hne : (f stk).1 ≠ some .Error) (xs : List (stack_frame α))
    (hv : vS stk xs) : (f xs).1 = (f stk).1 := by
  rcases H with e | ⟨_, _, _, H⟩ | ⟨_, _, _, H⟩ | ⟨x, y, e, _, e0, e', n, ls, lss, h1, _, _, _, _, H⟩
  · exact (hne e).elim
  · rw [H xs hv]
  · obtain ⟨st, h1, _⟩ := H xs hv; rw [h1]
  · obtain ⟨a, b, c, h2, _, _⟩ := lastn_vS hv h1
    obtain ⟨st, l, h3, _⟩ := H xs a b c h2 hv
    rw [h3, e]

theorem Sw_congr (H : Sw hd stk f)
    (e : ∀ xs, vS stk xs → (f xs).1 = (f stk).1 → h xs = f xs) : Sw hd stk h := by
  have e0 := e stk (vS_refl _) rfl
  by_cases hne : (f stk).1 = some .Error
  · left; rw [e0]; exact hne
  · have e' : ∀ xs, vS stk xs → h xs = f xs := fun xs hv => e xs hv (Sw_res H hne xs hv)
    unfold Sw at H ⊢
    rw [e0]
    rcases H with e | ⟨a, b, c, H⟩ | ⟨a, b, c, H⟩ | ⟨x, y, e, a, e0, e1, n, ls, lss, h1, h2, h3, h4, h5, H⟩
    · exact (hne e).elim
    · exact Or.inr (Or.inl ⟨a, b, c, fun xs hv => (e' xs hv).trans (H xs hv)⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨a, b, c, fun xs hv => ?_⟩))
      rw [e' xs hv]; exact H xs hv
    · refine Or.inr (Or.inr (Or.inr ⟨x, y, e, a, e0, e1, n, ls, lss, h1, h2, h3, h4, h5, ?_⟩))
      intro xs a b c d hv
      rw [e' xs hv]; exact H xs a b c d hv

theorem Sw_join {g : state α C F → Option (result α) × state α C F} {t : state α C F}
    (k1 : kS stk t.stack) (k2 : t.handler = hd) (h0 : h stk = g t)
    (k3 : ∀ xs, vS stk xs → ∃ st, h xs = g { t with stack := st } ∧ vS t.stack st ∧ kS xs st)
    (G : Sw t.handler t.stack (fun ys => g { t with stack := ys })) :
    Sw hd stk h := by
  subst k2
  unfold Sw at G ⊢
  rw [h0]
  change (g t).1 = _ ∨ (ab (g t).1 ∧ (g t).2.stack = [] ∧ (g t).2.locals = HOL.LN ∧ ∀ xs, vS t.stack xs → g { t with stack := xs } = g t) ∨
    (nrm (g t).1 ∧ kS t.stack (g t).2.stack ∧ (g t).2.handler = t.handler ∧ ∀ xs, vS t.stack xs →
      ∃ st, g { t with stack := xs } = ((g t).1, { (g t).2 with stack := st }) ∧ vS (g t).2.stack st ∧ kS xs st) ∨
    (∃ x y, (g t).1 = some (.Exception x y) ∧ t.handler < t.stack.length ∧
      ∃ e0 e n ls lss, LASTN (t.handler+1) t.stack = .StackFrame (g t).2.locals_size e0 e (some n) :: ls ∧
        e.map Prod.fst = lss.map Prod.fst ∧
        (g t).2.locals = sptree.union (sptree.fromAList lss) (sptree.fromAList e0) ∧
        kS (g t).2.stack ls ∧ (g t).2.handler = n.1 ∧
        ∀ xs e0' e' ls', LASTN (t.handler+1) xs = .StackFrame (g t).2.locals_size e0' e' (some n) :: ls' →
          vS t.stack xs → ∃ st lss', g { t with stack := xs } = (some (.Exception x y), { (g t).2 with
              stack := st, locals := sptree.union (sptree.fromAList lss') (sptree.fromAList e0') }) ∧
            e'.map Prod.fst = lss'.map Prod.fst ∧ lss.map Prod.snd = lss'.map Prod.snd ∧
            vS (g t).2.stack st ∧ kS ls' st) at G
  rcases G with e | ⟨a, b, c, G⟩ | ⟨a, b, c, G⟩ | ⟨x, y, e, a, e0, e1, n, ls, lss, h1, h2, h3, h4, h5, G⟩
  · exact Or.inl e
  · refine Or.inr (Or.inl ⟨a, b, c, fun xs hv => ?_⟩)
    obtain ⟨st, s1, s2, s3⟩ := k3 xs hv
    rw [s1]; exact G st s2
  · refine Or.inr (Or.inr (Or.inl ⟨a, kS_trans k1 b, c, fun xs hv => ?_⟩))
    obtain ⟨st, s1, s2, s3⟩ := k3 xs hv
    obtain ⟨st', t1, t2, t3⟩ := G st s2
    exact ⟨st', s1.trans t1, t2, kS_trans s3 t3⟩
  · obtain ⟨e1', ls', l1, l2, l3⟩ := lastn_kS (kS_symm k1) h1
    refine Or.inr (Or.inr (Or.inr ⟨x, y, e, ?_, e0, e1', n, ls', lss, l1, l2.symm.trans h2, h3,
      kS_trans h4 l3, h5, ?_⟩))
    · rw [lr_length k1]; exact a
    · intro xs a b c d hv
      obtain ⟨st, s1, s2, s3⟩ := k3 xs hv
      obtain ⟨b', c', m1, m2, m3⟩ := lastn_kS s3 d
      obtain ⟨st', lss', t1, t2, t3, t4, t5⟩ := G st a b' c' m1 s2
      exact ⟨st', lss', s1.trans t1, m2.trans t2, t3, t4, kS_trans m3 t5⟩

theorem Sw_bind {g : state α C F → Option (result α) × state α C F} (H : Sw hd stk f)
    (hn : nrm (f stk).1)
    (hh : ∀ xs st, vS stk xs → f xs = ((f stk).1, { (f stk).2 with stack := st }) →
      h xs = g { (f stk).2 with stack := st })
    (G : Sw (f stk).2.handler (f stk).2.stack (fun ys => g { (f stk).2 with stack := ys })) :
    Sw hd stk h := by
  obtain ⟨k1, k2, k3⟩ := Sw_nrm H hn
  refine Sw_join k1 k2 (hh stk (f stk).2.stack (vS_refl _) rfl) (fun xs hv => ?_) G
  obtain ⟨st, s1, s2, s3⟩ := k3 xs hv
  exact ⟨st, hh xs st hv s1, s2, s3⟩

theorem Sw_map (φ : Option (result α) → Option (result α)) (h1 : φ (some .Error) = some .Error)
    (h2 : ∀ r, nrm r → nrm (φ r)) (h3 : ∀ r, ab r → ab (φ r))
    (h4 : ∀ x y, φ (some (.Exception x y)) = some (.Exception x y)) (H : Sw hd stk f) :
    Sw hd stk (fun xs => (φ (f xs).1, (f xs).2)) := by
  rcases H with e | ⟨a, b, c, H⟩ | ⟨a, b, c, H⟩ | ⟨x, y, e, a, e0, e1, n, ls, lss, h1, h2, h3, h5, h6, H⟩
  · left; dsimp only; rw [e, h1]
  · refine Or.inr (Or.inl ⟨h3 _ a, b, c, fun xs hv => ?_⟩)
    dsimp only; rw [H xs hv]
  · refine Or.inr (Or.inr (Or.inl ⟨h2 _ a, b, c, fun xs hv => ?_⟩))
    obtain ⟨st, s1, s2, s3⟩ := H xs hv
    dsimp only; rw [s1]
    exact ⟨st, rfl, s2, s3⟩
  · refine Or.inr (Or.inr (Or.inr ⟨x, y, ?_, a, e0, e1, n, ls, lss, h1, h2, h3, h5, h6, ?_⟩))
    · dsimp only; rw [e, h4]
    intro xs a b c d hv
    obtain ⟨st, lss', s1, s2, s3, s4, s5⟩ := H xs a b c d hv
    refine ⟨st, lss', ?_, s2, s3, s4, s5⟩
    dsimp only; rw [s1, h4]

theorem Sw_upd (c d : Nat) (H : Sw hd stk f) :
    Sw hd stk (fun xs => ((f xs).1, { (f xs).2 with clock := c, termdep := d })) := by
  rcases H with e | ⟨a, b, c, H⟩ | ⟨a, b, c, H⟩ | ⟨x, y, e, a, e0, e1, n, ls, lss, h1, h2, h3, h4, h5, H⟩
  · exact Or.inl e
  · refine Or.inr (Or.inl ⟨a, b, c, fun xs hv => ?_⟩)
    dsimp only; rw [H xs hv]
  · refine Or.inr (Or.inr (Or.inl ⟨a, b, c, fun xs hv => ?_⟩))
    obtain ⟨st, s1, s2, s3⟩ := H xs hv
    dsimp only; rw [s1]
    exact ⟨st, rfl, s2, s3⟩
  · refine Or.inr (Or.inr (Or.inr ⟨x, y, e, a, e0, e1, n, ls, lss, h1, h2, h3, h4, h5, ?_⟩))
    intro xs a b c d hv
    obtain ⟨st, lss', s1, s2, s3, s4, s5⟩ := H xs a b c d hv
    refine ⟨st, lss', ?_, s2, s3, s4, s5⟩
    dsimp only; rw [s1]

/-- The statement for a program. -/
def SW (p : prog) (s : state α C F) : Prop :=
  Sw s.handler s.stack (fun xs => evaluate (p, { s with stack := xs }))

/-! ### Leaves -/

theorem quiet_res (p : prog) (s : state α C F) (h : isQuiet p) :
    (evaluate (p,s)).1 = some .Error ∨ nrm (evaluate (p,s)).1 := by
  cases p with
  | MustTerminate | Call | Seq | If | Loop | Tick | LocValue | Install | PtrEq | Alloc | Raise
  | Return | FFI | ShareInst => exact h.elim
  | _ =>
    simp only [evaluate]
    repeat' split
    all_goals first | exact Or.inl rfl | exact Or.inr trivial

theorem SW_quiet (p : prog) (s : state α C F) (h : isQuiet p) : SW p s := by
  have e : ∀ xs, evaluate (p,{s with stack := xs}) =
      ((evaluate (p,qN s)).1, { qB s (evaluate (p,qN s)).2 with stack := xs }) :=
    fun xs => quiet_form p { s with stack := xs } h
  rcases quiet_res p (qN s) h with h1 | h1
  · apply Sw_err; dsimp only; rw [e]; exact h1
  · exact Sw_norm _ (qB s (evaluate (p,qN s)).2) h1 rfl (fun xs _ => e xs)

theorem SW_install (a b c d e : Nat) (n : cutsets) (s : state α C F) :
    SW (.Install a b c d e n) s := by
  have E : ∀ xs, evaluate (.Install a b c d e n,{s with stack := xs}) =
      ((evaluate (.Install a b c d e n,iN s)).1,
        { iB s (evaluate (.Install a b c d e n,iN s)).2 with stack := xs }) :=
    fun xs => install_form a b c d e n { s with stack := xs }
  have hr : (evaluate (.Install a b c d e n,iN s)).1 = some .Error ∨
      nrm (evaluate (.Install a b c d e n,iN s)).1 := by
    simp only [evaluate]
    repeat' split
    all_goals first | exact Or.inl rfl | exact Or.inr trivial
  rcases hr with h1 | h1
  · apply Sw_err; dsimp only; rw [E]; exact h1
  · exact Sw_norm _ (iB s (evaluate (.Install a b c d e n,iN s)).2) h1 rfl (fun xs _ => E xs)

theorem SW_ptreq (a b c : Nat) (d e : Int) (s : state α C F) : SW (.PtrEq a b c d e) s := by
  unfold SW
  simp only [evaluate, get_var]
  cases h : s.ptr_eq_oracle <;> dsimp only <;> repeat' split
  all_goals first
    | exact Sw_err rfl
    | exact Sw_norm0 trivial rfl (fun xs _ => rfl)

theorem SW_locv (r l : Nat) (s : state α C F) : SW (.LocValue r l) s := by
  unfold SW
  by_cases h : sptree.domain s.code l
  · have e : ∀ xs, evaluate (.LocValue r l, { s with stack := xs }) =
        (none, { set_var r (.Loc l 0) s with stack := xs }) := by
      intro xs; simp only [evaluate]; exact if_pos h
    exact Sw_norm none (set_var r (.Loc l 0) s) trivial rfl (fun xs _ => e xs)
  · apply Sw_err
    simp only [evaluate]; rw [if_neg h]

theorem SW_tick (s : state α C F) : SW .Tick s := by
  unfold SW
  simp only [evaluate, flush_true]
  split
  · exact Sw_abort0 trivial rfl rfl (fun xs _ => rfl)
  · exact Sw_norm0 trivial rfl (fun xs _ => rfl)

theorem SW_return (n : Nat) (ms : List Nat) (s : state α C F) : SW (.Return n ms) s := by
  unfold SW
  have e : ∀ xs, get_vars ms { s with stack := xs } = get_vars ms s :=
    fun xs => get_vars_congr2 _ _ _ rfl
  simp only [evaluate, e, get_var, flush_false]
  split
  · exact Sw_norm0 trivial rfl (fun xs _ => rfl)
  · exact Sw_err rfl

theorem SW_ffi (a b c d e : _) (n : cutsets) (s : state α C F) : SW (.FFI a b c d e n) s := by
  unfold SW
  simp only [evaluate, get_var, flush_true]
  split
  · split
    · exact Sw_err rfl
    · split
      · split
        · exact Sw_abort0 trivial rfl rfl (fun xs _ => rfl)
        · exact Sw_norm0 trivial rfl (fun xs _ => rfl)
      · exact Sw_err rfl
  · exact Sw_err rfl

theorem Sw_final (o : ffi.final_event) (s : state α C F) :
    Sw s.handler s.stack (fun xs => (some (.FinalFFI o), flush_state True { s with stack := xs })) := by
  simp only [flush_true]
  exact Sw_abort0 trivial rfl rfl (fun xs _ => rfl)

theorem Sw_set_var (r : Option (ffi.ffi_result F)) (v : Nat) (s : state α C F) :
    Sw s.handler s.stack (fun xs => sh_mem_set_var r v { s with stack := xs }) := by
  cases r with
  | none => exact Sw_err rfl
  | some r =>
    cases r with
    | FFI_final o => exact Sw_final o s
    | FFI_return a b => exact Sw_norm0 trivial rfl (fun xs _ => rfl)

theorem Sw_share (op : asm.memop) (v : Nat) (a : HOL.word α) (s : state α C F) :
    Sw s.handler s.stack (fun xs => share_inst op v a { s with stack := xs }) := by
  cases op with
  | Load => exact Sw_set_var _ _ _
  | Load8 => exact Sw_set_var _ _ _
  | Load16 => exact Sw_set_var _ _ _
  | Load32 => exact Sw_set_var _ _ _
  | Store =>
    simp only [share_inst, get_var]
    split
    · unfold sh_mem_store
      dsimp only
      split
      · split
        · exact Sw_final _ s
        · exact Sw_norm0 trivial rfl (fun xs _ => rfl)
      · exact Sw_err rfl
    · exact Sw_err rfl
  | Store8 =>
    simp only [share_inst, get_var]
    split
    · unfold sh_mem_store_byte
      dsimp only
      split
      · split
        · exact Sw_final _ s
        · exact Sw_norm0 trivial rfl (fun xs _ => rfl)
      · exact Sw_err rfl
    · exact Sw_err rfl
  | Store16 =>
    simp only [share_inst, get_var]
    split
    · unfold sh_mem_store16
      dsimp only
      split
      · split
        · exact Sw_final _ s
        · exact Sw_norm0 trivial rfl (fun xs _ => rfl)
      · exact Sw_err rfl
    · exact Sw_err rfl
  | Store32 =>
    simp only [share_inst, get_var]
    split
    · unfold sh_mem_store32
      dsimp only
      split
      · split
        · exact Sw_final _ s
        · exact Sw_norm0 trivial rfl (fun xs _ => rfl)
      · exact Sw_err rfl
    · exact Sw_err rfl

theorem SW_share (op : asm.memop) (v : Nat) (e : wordLang.exp) (s : state α C F) :
    SW (.ShareInst op v e) s := by
  have h : ∀ xs, word_exp { s with stack := xs } e = word_exp s e :=
    fun xs => word_exp_congr { s with stack := xs } s rfl rfl rfl rfl e
  unfold SW
  simp only [evaluate, h]
  split
  · exact Sw_share _ _ _ _
  · exact Sw_err rfl

theorem SW_raise (n : Nat) (s : state α C F) : SW (.Raise n) s := by
  unfold SW
  simp only [evaluate, get_var]
  cases sptree.lookup n s.locals with
  | none => exact Sw_err rfl
  | some w =>
    dsimp only
    by_cases hl : s.handler < s.stack.length
    · cases hs : LASTN (s.handler + 1) s.stack with
      | nil =>
        apply Sw_err
        simp only [jump_exc, if_pos hl, hs]
      | cons fr ls =>
        obtain ⟨m, e0, e, o⟩ := fr
        rcases o with _ | ⟨n1, l1, l2⟩
        · apply Sw_err
          simp only [jump_exc, if_pos hl, hs]
        · have key : ∀ xs e0' e' ls', LASTN (s.handler + 1) xs = .StackFrame m e0' e' (some (n1,l1,l2)) :: ls' →
              vS s.stack xs → jump_exc { s with stack := xs } = some ({ s with
                handler := n1, locals := sptree.union (sptree.fromAList e') (sptree.fromAList e0'),
                stack := ls', locals_size := m }, l1, l2) := by
            intro xs e0' e' ls' hx hv
            have hl' : s.handler < xs.length := by rw [← lr_length hv]; exact hl
            simp only [jump_exc, if_pos hl', hx]
          have k0 := key s.stack e0 e ls hs (vS_refl _)
          right; right; right
          dsimp only
          rw [k0]
          refine ⟨_, _, rfl, hl, e0, e, (n1,l1,l2), ls, e, hs, rfl, rfl, kS_refl _, rfl, ?_⟩
          intro xs e0' e' ls' hx hv
          rw [key xs e0' e' ls' hx hv]
          obtain ⟨a, b, c, h1, h2, h3⟩ := lastn_vS hv hs
          rw [hx] at h1
          injection h1 with h1 h4
          injection h1 with h1 h5 h6 h7
          subst h4 h6
          exact ⟨ls', e', rfl, rfl, h2, h3, kS_refl _⟩
    · apply Sw_err
      simp only [jump_exc, if_neg hl]

theorem push_swap (envs : num_map (word_loc α) × num_map (word_loc α))
    (h : Option (Nat × prog × Nat × Nat)) (s : state α C F) (xs : List (stack_frame α))
    (hv : vS s.stack xs) :
    push_env envs h { s with stack := xs } = { push_env envs h s with stack := pF envs h s :: xs } := by
  have e1 : stack_size (pF envs h s :: xs) = stack_size (pF envs h s :: s.stack) := by
    rw [ssize_cons, ssize_cons, vS_size hv]
  have e2 : xs.length = s.stack.length := (lr_length hv).symm
  cases h with
  | none =>
    show ({ push_env envs none s with
      stack := pF envs none s :: xs, stack_max := OPTION_MAP2 max s.stack_max (stack_size (pF envs none s :: xs)),
      handler := s.handler } : state α C F) = _
    rw [e1]; rfl
  | some h =>
    show ({ push_env envs (some h) s with
      stack := pF envs (some h) s :: xs,
      stack_max := OPTION_MAP2 max s.stack_max (stack_size (pF envs (some h) s :: xs)),
      handler := xs.length } : state α C F) = _
    rw [e1, e2]; rfl

theorem SW_alloc (n : Nat) (names : cutsets) (s : state α C F) : SW (.Alloc n names) s := by
  unfold SW
  simp only [evaluate, get_var]
  cases sptree.lookup n s.locals with
  | none => exact Sw_err rfl
  | some w =>
  cases w with
  | Loc => exact Sw_err rfl
  | Word w =>
  dsimp only
  simp only [alloc]
  cases cut_envs names s.locals with
  | none => exact Sw_err rfl
  | some envs =>
  dsimp only
  have hp : ∀ xs, vS s.stack xs →
      push_env envs none (set_store stackLang.store_name.AllocSize (.Word w) { s with stack := xs }) =
      { push_env envs none (set_store stackLang.store_name.AllocSize (.Word w) s) with
        stack := pF envs none s :: xs } :=
    fun xs hv => push_swap envs none (set_store stackLang.store_name.AllocSize (.Word w) s) xs hv
  have hs : (push_env envs none (set_store stackLang.store_name.AllocSize (.Word w) s)).stack =
      pF envs none s :: s.stack := rfl
  have hh : (push_env envs none (set_store stackLang.store_name.AllocSize (.Word w) s)).handler =
      s.handler := rfl
  generalize push_env envs none (set_store stackLang.store_name.AllocSize (.Word w) s) = S at hp hs hh
  have hp0 := (hp s.stack (vS_refl _)).trans (show ({ S with stack := pF envs none s :: s.stack } : state α C F) = S by
    rw [← hs])
  cases hg : gc S with
  | none => apply Sw_err; dsimp only; rw [hp0, hg]
  | some t =>
  obtain ⟨stk, st, m, ht, hk⟩ := gc_inv hg
  rw [hs] at hk
  obtain ⟨fr, ls, h1, h2, h3⟩ := lr_cons_left hk
  obtain ⟨n1, l0, l, o⟩ := fr
  obtain ⟨h4, rfl, rfl, rfl⟩ := h2
  have hts : t.stack = .StackFrame s.locals_size (sptree.toAList envs.1) l none :: ls := by rw [ht]; exact h1
  have hth : t.handler = s.handler := by rw [ht]; exact hh
  -- the other run
  have other : ∀ xs, vS s.stack xs → ∃ ls', gc { S with stack := pF envs none s :: xs } =
      some { t with stack := .StackFrame s.locals_size (sptree.toAList envs.1) l none :: ls' } ∧
      vS ls ls' ∧ kS xs ls' := by
    intro xs hv
    have hv' : vS S.stack ({ S with stack := pF envs none s :: xs } : state α C F).stack := by
      rw [hs]; exact ⟨vF_refl _, hv⟩
    obtain ⟨stk', g1, g2, g3⟩ := gc_vS (s := S) (t := { S with stack := pF envs none s :: xs }) rfl rfl rfl rfl hv' hg
    obtain ⟨fr', ls', h1', h2', h3'⟩ := lr_cons_left g3
    obtain ⟨n1', l0', l', o'⟩ := fr'
    obtain ⟨h4', rfl, rfl, rfl⟩ := h2'
    rw [hts, h1'] at g2
    have : l = l' := fst_snd_ext l l' (h4.symm.trans h4') g2.1.1
    subst this
    refine ⟨ls', ?_, g2.2, h3'⟩
    rw [g1, h1', ht]
    rfl
  have hpop : ∀ ls', pop_env { t with stack := .StackFrame s.locals_size (sptree.toAList envs.1) l none :: ls' } =
      some { popF (.StackFrame s.locals_size (sptree.toAList envs.1) l none) ls t with stack := ls' } :=
    fun ls' => pop_cons _ _ ({ t with stack := .StackFrame s.locals_size (sptree.toAList envs.1) l none :: ls' } : state α C F) rfl
  have hp1 : pop_env t = some (popF (.StackFrame s.locals_size (sptree.toAList envs.1) l none) ls t) :=
    pop_cons _ _ _ hts
  have hu : (popF (.StackFrame s.locals_size (sptree.toAList envs.1) l none) ls t).handler = s.handler := hth
  have hus : (popF (.StackFrame s.locals_size (sptree.toAList envs.1) l none) ls t).stack = ls := rfl
  generalize popF (.StackFrame s.locals_size (sptree.toAList envs.1) l none) ls t = u at hpop hp1 hu hus
  let fin : state α C F → Option (result α) × state α C F := fun s2 =>
    match get_store stackLang.store_name.AllocSize s2 with
    | some alloc_w => match has_space alloc_w s2 with
      | some h => if h then (none, s2) else (some .NotEnoughSpace, flush_state True s2)
      | none => (some .Error, s2)
    | none => (some .Error, s2)
  have e0 : ∀ xs, vS s.stack xs → ∃ ls', (match gc (push_env envs none
        (set_store stackLang.store_name.AllocSize (.Word w) { s with stack := xs })) with
      | none => (some .Error, flush_state True { s with stack := xs })
      | some s1 => match pop_env s1 with
        | none => (some .Error, flush_state True s1)
        | some s2 => fin s2) = fin { u with stack := ls' } ∧ vS ls ls' ∧ kS xs ls' := by
    intro xs hv
    obtain ⟨ls', a1, a2, a3⟩ := other xs hv
    refine ⟨ls', ?_, a2, a3⟩
    rw [hp xs hv, a1]
    dsimp only
    rw [hpop]
  apply Sw_join (t := u) (g := fin)
  · rw [hus]; exact h3
  · exact hu
  · rw [hp0, hg]
    dsimp only
    rw [hp1]
    rfl
  · intro xs hv
    obtain ⟨ls', a1, a2, a3⟩ := e0 xs hv
    exact ⟨ls', a1, by rw [hus]; exact a2, a3⟩
  · simp only [fin, show ∀ ys, get_store stackLang.store_name.AllocSize { u with stack := ys } =
      get_store stackLang.store_name.AllocSize u from fun _ => rfl,
      show ∀ a ys, has_space a { u with stack := ys } = has_space a u from fun _ _ => rfl]
    cases get_store stackLang.store_name.AllocSize u with
    | none => exact Sw_err rfl
    | some a =>
    dsimp only
    cases has_space a u with
    | none => exact Sw_err rfl
    | some h =>
    dsimp only
    by_cases h : h
    · simp only [if_pos h]
      exact Sw_norm0 trivial rfl (fun xs _ => rfl)
    · simp only [if_neg h, flush_true]
      exact Sw_abort0 trivial rfl rfl (fun xs _ => rfl)

theorem SW_leaf (p : prog) (s : state α C F) (h : isLeaf p) : SW p s :=
  leaf_cases (Q := fun p => SW p s) (fun p h => SW_quiet p s h) (fun n names => SW_alloc n names s)
    (fun n => SW_raise n s) (fun n ms => SW_return n ms s) (fun _ _ _ _ _ _ => SW_ffi _ _ _ _ _ _ s)
    (fun _ _ _ => SW_share _ _ _ s) p h

/-! ### Calls and the induction -/

theorem lastn_all {β : Type} (f : β) (xs : List β) : LASTN (xs.length + 1) (f :: xs) = f :: xs := by
  show ((f :: xs).reverse.take (xs.length + 1)).reverse = _
  rw [List.take_of_length_le (by simp), List.reverse_reverse]

theorem lastn_cons {β : Type} (n : Nat) (f : β) (xs : List β) (h : n ≤ xs.length) :
    LASTN n (f :: xs) = LASTN n xs := by
  show ((f :: xs).reverse.take n).reverse = (xs.reverse.take n).reverse
  rw [List.reverse_cons, List.take_append_of_le_length (by simpa using h)]

theorem union_comm_set {β : Type} (a b : HOL.set β) : UNION a b = UNION b a :=
  Aux.set_ext (fun _ => Or.comm)

theorem Sw_callRet (ns : List Nat) (envs : num_map (word_loc α) × num_map (word_loc α)) (rh : prog)
    (l1 l2 : Nat) (handler : Option (Nat × prog × Nat × Nat)) (s : state α C F)
    (G : List (stack_frame α) → Option (result α) × state α C F)
    (H : Sw (match handler with | none => s.handler | some _ => s.stack.length)
      (pF envs handler s :: s.stack) G)
    (ih : ∀ q (t : state α C F), t.termdep = (G (pF envs handler s :: s.stack)).2.termdep →
      t.clock ≤ (G (pF envs handler s :: s.stack)).2.clock → SW q t) :
    Sw s.handler s.stack
      (fun xs => callRet ns envs rh l1 l2 handler (G (pF envs handler s :: xs))) := by
  unfold Sw at H
  generalize hr : G (pF envs handler s :: s.stack) = r at H ih
  obtain ⟨r, t⟩ := r
  dsimp only at H ih
  rcases H with e | ⟨a, b, c, H⟩ | ⟨a, k1, k2, H⟩ | ⟨x, y, e, hl, e0, e1, n, ls, lss, h1, h2, h3, h4, h5, H⟩
  · subst e; apply Sw_err; dsimp only; rw [hr]; rfl
  · have hc : callRet ns envs rh l1 l2 handler (r,t) = (r,t) := by
      rcases r with _ | r
      · exact a.elim
      · cases r <;> first | rfl | exact a.elim
    exact Sw_abort r t a b c (fun xs hv => by rw [H (_ :: xs) ⟨vF_refl _, hv⟩, hc])
  · rcases r with _ | r
    · apply Sw_err; dsimp only; rw [hr]; rfl
    cases r with
    | Result v ys =>
      by_cases hv : v ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length
      · apply Sw_err; dsimp only; rw [hr]; simp only [callRet, if_pos hv]
      obtain ⟨l, ls, p1, p2, p3, p4⟩ := push_pop envs handler s t k1
      have k3 : ∀ xs, vS s.stack xs → ∃ ls', G (pF envs handler s :: xs) = (some (.Result v ys),
            { t with stack := .StackFrame s.locals_size (sptree.toAList envs.1) l
                                      (handler.map (fun h => (s.handler, h.2.2.1, h.2.2.2))) :: ls'}) ∧ vS ls ls' ∧ kS xs ls' := by
        intro xs hx
        obtain ⟨st, q1, q2, q3⟩ := H (_ :: xs) ⟨vF_refl _, hx⟩
        obtain ⟨f', ls', r1, r2, r3⟩ := lr_cons_left q3
        obtain ⟨n1', l0', l', o'⟩ := f'
        obtain ⟨h4', rfl, rfl, rfl⟩ := r2
        rw [p1, r1] at q2
        have : l = l' := fst_snd_ext l l' (p2.symm.trans h4') q2.1.1
        subst this
        exact ⟨ls', by rw [q1, r1], q2.2, r3⟩
      have hh : (popF (.StackFrame s.locals_size (sptree.toAList envs.1) l
              (handler.map (fun h => (s.handler, h.2.2.1, h.2.2.2)))) ls t).handler = s.handler := by
        cases handler with
        | none => exact k2
        | some h => rfl
      have hp : ∀ ls', pop_env { t with stack := .StackFrame s.locals_size (sptree.toAList envs.1) l (handler.map (fun h => (s.handler, h.2.2.1, h.2.2.2))) :: ls'} =
          some { popF (.StackFrame s.locals_size (sptree.toAList envs.1) l
              (handler.map (fun h => (s.handler, h.2.2.1, h.2.2.2)))) ls t with stack := ls' } :=
        fun ls' => pop_cons _ _ ({ t with stack := .StackFrame s.locals_size (sptree.toAList envs.1) l (handler.map (fun h => (s.handler, h.2.2.1, h.2.2.2))) :: ls'} : state α C F) rfl
      have ih' := ih rh (set_vars ns ys (popF (.StackFrame s.locals_size (sptree.toAList envs.1) l
              (handler.map (fun h => (s.handler, h.2.2.1, h.2.2.2)))) ls t)) rfl (Nat.le_refl _)
      have hs : (popF (.StackFrame s.locals_size (sptree.toAList envs.1) l
              (handler.map (fun h => (s.handler, h.2.2.1, h.2.2.2)))) ls t).stack = ls := rfl
      generalize popF (.StackFrame s.locals_size (sptree.toAList envs.1) l
              (handler.map (fun h => (s.handler, h.2.2.1, h.2.2.2)))) ls t = u at p4 hh hp ih' hs
      by_cases hd : sptree.domain u.locals = UNION (sptree.domain envs.1) (sptree.domain envs.2)
      · refine Sw_join (t := u) (g := fun u => evaluate (rh, set_vars ns ys u)) (by rw [hs]; exact p3)
          hh ?_ ?_ ih'
        · dsimp only; rw [hr]; simp only [callRet, if_neg hv, p4, if_pos hd]
        · intro xs hx
          obtain ⟨ls', a1, a2, a3⟩ := k3 xs hx
          refine ⟨ls', ?_, by rw [hs]; exact a2, a3⟩
          dsimp only
          rw [a1]
          simp only [callRet, if_neg hv, hp, if_pos hd]
      · apply Sw_err; dsimp only; rw [hr]; simp only [callRet, if_neg hv, p4, if_neg hd]
    | Exception => exact a.elim
    | TimeOut => exact a.elim
    | NotEnoughSpace => exact a.elim
    | FinalFFI => exact a.elim
    | _ => apply Sw_err; dsimp only; rw [hr]; rfl
  · subst e
    rcases handler with _ | ⟨w, q, l1', l2'⟩
    · dsimp only at hl h1 H
      have hlt : s.handler + 1 ≤ s.stack.length := by
        rcases Nat.lt_or_ge s.handler s.stack.length with h | h
        · exact h
        · have : s.handler = s.stack.length := by
            have : s.handler < s.stack.length + 1 := hl
            omega
          rw [this, lastn_all] at h1
          injection h1 with h1 _
          injection h1 with _ _ _ h1
          cases h1
      rw [lastn_cons _ _ _ hlt] at h1
      right; right; right
      dsimp only
      rw [hr]
      refine ⟨x, y, rfl, hlt, e0, e1, n, ls, lss, h1, h2, h3, h4, h5, ?_⟩
      intro xs a b c d hv
      have hlt' : s.handler + 1 ≤ xs.length := by rw [← lr_length hv]; exact hlt
      obtain ⟨st, lss', s1, s2, s3, s4, s5⟩ := H (pF envs none s :: xs) a b c
        (by rw [lastn_cons _ _ _ hlt']; exact d) ⟨vF_refl _, hv⟩
      refine ⟨st, lss', ?_, s2, s3, s4, s5⟩
      rw [s1]; rfl
    · dsimp only at hl h1 H
      rw [lastn_all] at h1
      injection h1 with h1 h1'
      subst h1'
      injection h1 with g1 g2 g3 g4
      have g4' : (s.handler, l1', l2') = n := by injection g4
      subst g2 g3 g4'
      by_cases hv : x ≠ .Loc l1' l2'
      · apply Sw_err; dsimp only; rw [hr]; simp only [callRet, if_pos hv]
      have k3 : ∀ xs, vS s.stack xs → ∃ st, G (pF envs (some (w,q,l1',l2')) s :: xs) =
          (some (.Exception x y), { t with stack := st }) ∧ vS t.stack st ∧ kS xs st := by
        intro xs hx
        obtain ⟨st, lss', s1, s2, s3, s4, s5⟩ := H (pF envs (some (w,q,l1',l2')) s :: xs)
          (sptree.toAList envs.1) (env_to_list envs.2 s.permute).1 xs
          (by rw [lr_length hx, lastn_all, ← g1]; rfl) ⟨vF_refl _, hx⟩
        have : lss = lss' := fst_snd_ext _ _ (h2.symm.trans s2) s3
        subst this
        refine ⟨st, ?_, s4, s5⟩
        rw [s1, ← h3]
      by_cases hd : sptree.domain t.locals = UNION (sptree.domain envs.1) (sptree.domain envs.2)
      · refine Sw_join (t := t) (g := fun u => evaluate (q, set_var w y u)) (kS_symm h4)
          h5 ?_ ?_ (ih q (set_var w y t) rfl (Nat.le_refl _))
        · dsimp only; rw [hr]; simp only [callRet, if_neg hv, if_pos hd]
        · intro xs hx
          obtain ⟨ls', a1, a2, a3⟩ := k3 xs hx
          refine ⟨ls', ?_, a2, a3⟩
          dsimp only
          rw [a1]
          simp only [callRet, if_neg hv, if_pos hd]
      · apply Sw_err; dsimp only; rw [hr]; simp only [callRet, if_neg hv, if_neg hd]

theorem call_swap (a : List (word_loc α)) (b : Option Nat) (s : state α C F) (xs : List (stack_frame α))
    (h : stack_size s.stack = stack_size xs) :
    call_env a b { s with stack := xs } = { call_env a b s with stack := xs } := by
  simp only [call_env, h]

theorem callSt_swap (a : List (word_loc α)) (b : Option Nat)
    (envs : num_map (word_loc α) × num_map (word_loc α))
    (handler : Option (Nat × prog × Nat × Nat)) (s : state α C F) (xs : List (stack_frame α))
    (h : vS s.stack xs) :
    callSt a b envs handler { s with stack := xs } =
      { callSt a b envs handler s with stack := pF envs handler s :: xs } := by
  have e := push_swap envs handler (dec_clock s) xs h
  unfold callSt
  have e' : push_env envs handler (dec_clock { s with stack := xs }) =
      { push_env envs handler (dec_clock s) with stack := pF envs handler s :: xs } := e
  rw [e']
  apply call_swap
  exact vS_size (s := pF envs handler s :: s.stack) ⟨vF_refl _, h⟩

theorem SW_all (p : prog) (s : state α C F) : SW p s := by
  induction p, s using ev_ind with
  | leaf p s h => exact SW_leaf p s h
  | tick s => exact SW_tick s
  | locv r l s => exact SW_locv r l s
  | install a b c d e n s => exact SW_install a b c d e n s
  | ptreq a b c d e s => exact SW_ptreq a b c d e s
  | mt p s ih =>
    unfold SW
    by_cases h0 : s.termdep = 0
    · apply Sw_err; dsimp only; rw [ev_MT, if_pos h0]
    have H := ih h0
    unfold SW at H
    by_cases h1 : (evaluate (p,{s with clock := MustTerminate_limit α, termdep := s.termdep - 1})).1 = some .TimeOut
    · apply Sw_err; dsimp only; rw [ev_MT, if_neg h0]; exact congrArg Prod.fst (if_pos h1)
    · refine Sw_congr (Sw_upd s.clock s.termdep H) (fun xs hv e => ?_)
      dsimp only at e ⊢
      rw [ev_MT, if_neg h0]
      refine if_neg ?_
      intro h2
      exact h1 (e.symm.trans h2)
  | seq p q s ih1 ih2 =>
    unfold SW at ih1 ⊢
    by_cases h : (evaluate (p,s)).1 = none
    · refine Sw_bind (g := fun t => evaluate (q,t)) ih1 ?_ ?_
        (ih2 (evaluate (p,s)).2 (evaluate_ck p s).2 (evaluate_ck p s).1)
      · show nrm (evaluate (p,s)).1; rw [h]; trivial
      · intro xs st hv hx
        dsimp only at hx ⊢
        rw [ev_Seq, hx]
        exact if_pos h
    · refine Sw_congr ih1 (fun xs hv e => ?_)
      dsimp only at e ⊢
      rw [ev_Seq, if_neg]
      intro h2
      exact h (e.symm.trans h2)
  | ite c r ri p q s ih1 ih2 =>
    unfold SW at ih1 ih2 ⊢
    have hi : ∀ xs, get_var_imm ri { s with stack := xs } = get_var_imm ri s := by
      intro xs; cases ri <;> rfl
    simp only [ev_If, hi, show ∀ xs, get_var r { s with stack := xs } = get_var r s from fun _ => rfl]
    cases get_var r s with
    | none => exact Sw_err rfl
    | some a =>
    cases get_var_imm ri s with
    | none => exact Sw_err rfl
    | some b =>
    dsimp only
    cases word_cmp c a b with
    | none => exact Sw_err rfl
    | some h =>
    dsimp only
    by_cases h : h
    · simp only [if_pos h]; exact ih1
    · simp only [if_neg h]; exact ih2
  | loop names body exits s ih1 ih2 =>
    unfold SW
    cases hc : cut_env (names,HOL.LN) s.locals with
    | none => apply Sw_err; dsimp only; rw [ev_Loop]; simp only [hc]
    | some env =>
    have H := ih1 env
    unfold SW at H
    have hck := evaluate_ck body { s with locals := env }
    have E : ∀ xs, evaluate (.Loop names body exits, { s with stack := xs }) =
        (if cont_loop (evaluate (body,{s with locals := env, stack := xs})).1 then
            if (evaluate (body,{s with locals := env, stack := xs})).2.clock = 0 then
              (some .TimeOut,flush_state True (evaluate (body,{s with locals := env, stack := xs})).2)
            else evaluate (.Loop names body exits,dec_clock (evaluate (body,{s with locals := env, stack := xs})).2)
          else if (evaluate (body,{s with locals := env, stack := xs})).1 = some (.Break 0) then
            match cut_state (exits,HOL.LN) (evaluate (body,{s with locals := env, stack := xs})).2 with
            | none => (some .Error,(evaluate (body,{s with locals := env, stack := xs})).2)
            | some s2 => (none,s2)
          else (exit_loop (evaluate (body,{s with locals := env, stack := xs})).1,(evaluate (body,{s with locals := env, stack := xs})).2)) := by
      intro xs; rw [ev_Loop]; simp only [hc]; rfl
    simp only [E]
    clear E
    have H' : Sw s.handler s.stack (fun xs => evaluate (body,{s with locals := env, stack := xs})) := H
    have hck' : ckOK { s with locals := env } (evaluate (body,{s with locals := env, stack := s.stack})) := hck
    clear H hck
    generalize hf : (fun xs => evaluate (body,{s with locals := env, stack := xs})) = f at H'
    have hf' : ∀ xs, evaluate (body,{s with locals := env, stack := xs}) = f xs := fun xs => congrFun hf xs
    simp only [hf'] at hck' ⊢
    by_cases h1 : cont_loop (f s.stack).1
    · have hn : nrm (f s.stack).1 := by
        revert h1
        generalize (f s.stack).1 = r
        rcases r with _ | r
        · intro _; trivial
        · cases r <;> intro h <;> first | trivial | exact h.elim
      by_cases h2 : (f s.stack).2.clock = 0
      · have k := (Sw_nrm H' hn).2.2
        refine Sw_abort (some .TimeOut) (flush_state True (f s.stack).2) trivial (by rw [flush_true])
          (by rw [flush_true]) (fun xs hv => ?_)
        obtain ⟨st, e1, _⟩ := k xs hv
        rw [e1]
        dsimp only
        rw [if_pos h1, if_pos h2, flush_true, flush_true]
      · refine Sw_bind (g := fun t => evaluate (.Loop names body exits, dec_clock t)) H' hn ?_ ?_
        · intro xs st hv hx
          dsimp only
          rw [hx]
          dsimp only
          rw [if_pos h1, if_neg h2]
        · have h3 : (f s.stack).2.clock ≤ s.clock := hck'.1
          have := ih2 (.Loop names body exits) (dec_clock (f s.stack).2) hck'.2
            (by show (f s.stack).2.clock - 1 < s.clock; omega)
          exact this
    · by_cases h2 : (f s.stack).1 = some (.Break 0)
      · refine Sw_bind (g := fun t => match cut_state (exits,HOL.LN) t with
          | none => (some .Error,t) | some s2 => (none,s2)) H' (by rw [h2]; trivial) ?_ ?_
        · intro xs st hv hx
          dsimp only
          rw [hx]
          dsimp only
          rw [if_neg h1, if_pos h2]
        · generalize (f s.stack).2 = t
          simp only [cut_state]
          cases cut_env (exits,HOL.LN) t.locals with
          | none => exact Sw_err rfl
          | some e => exact Sw_norm0 trivial rfl (fun xs _ => rfl)
      · refine Sw_congr (Sw_map exit_loop rfl ?_ ?_ (fun _ _ => rfl) H') (fun xs hv e => ?_)
        · intro r hr
          rcases r with _ | r
          · trivial
          · cases r <;> first | trivial | exact hr.elim
        · intro r hr
          rcases r with _ | r
          · exact hr.elim
          · cases r <;> first | trivial | exact hr.elim
        · by_cases hE : (f s.stack).1 = some .Error
          · dsimp only at e ⊢
            have : (f xs).1 = some .Error := by
              rw [hE] at e
              revert e
              generalize (f xs).1 = r
              rcases r with _ | r
              · intro h; cases h
              · cases r <;> intro h <;> first | rfl | cases h
            have n1 : ¬ cont_loop (some .Error : Option (result α)) := fun h => h
            have n2 : (some .Error : Option (result α)) ≠ some (.Break 0) := fun h => by cases h
            rw [this, if_neg n1, if_neg n2]
          · have := Sw_res H' hE xs hv
            rw [this, if_neg h1, if_neg h2]
  | call ret dest args handler s ih =>
    unfold SW
    have hg : ∀ xs, get_vars args { s with stack := xs } = get_vars args s :=
      fun xs => get_vars_congr2 _ _ _ rfl
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · simp only [ev_Call_none, hg]
      cases get_vars args s with
      | none => exact Sw_err rfl
      | some ws =>
      dsimp only
      by_cases hb : bad_dest_args dest args
      · simp only [if_pos hb]; exact Sw_err rfl
      simp only [if_neg hb]
      cases find_code dest ws s.code s.stack_size with
      | none => exact Sw_err rfl
      | some fc =>
      obtain ⟨args1, callee, ss⟩ := fc
      dsimp only
      by_cases hh : handler = none
      · simp only [if_pos hh]
        by_cases hc : s.clock = 0
        · simp only [if_pos hc, flush_true]
          exact Sw_abort0 trivial rfl rfl (fun xs _ => rfl)
        simp only [if_neg hc]
        have H := ih callee (call_env args1 ss (dec_clock s)) rfl (by show s.clock - 1 < s.clock; omega)
        have H' : Sw s.handler s.stack
          (fun xs => evaluate (callee,{ call_env args1 ss (dec_clock s) with stack := xs })) := H
        have E : ∀ xs, vS s.stack xs → call_env args1 ss (dec_clock { s with stack := xs }) =
            { call_env args1 ss (dec_clock s) with stack := xs } :=
          fun xs hv => call_swap args1 ss (dec_clock s) xs (vS_size hv)
        by_cases hr : bad_fun_return (evaluate (callee,call_env args1 ss (dec_clock s))).1
        · apply Sw_err
          exact congrArg Prod.fst (if_pos hr)
        · refine Sw_congr H' (fun xs hv e => ?_)
          dsimp only at e ⊢
          rw [E xs hv, if_neg]
          rw [e]; exact hr
      · simp only [if_neg hh]; exact Sw_err rfl
    · simp only [ev_Call_some, hg]
      cases get_vars args s with
      | none => exact Sw_err rfl
      | some ws =>
      dsimp only
      by_cases hb : bad_dest_args dest args
      · simp only [if_pos hb]; exact Sw_err rfl
      simp only [if_neg hb]
      cases find_code dest (.Loc l1 l2 :: ws) s.code s.stack_size with
      | none => exact Sw_err rfl
      | some fc =>
      obtain ⟨args1, callee, ss⟩ := fc
      dsimp only
      by_cases hd : sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT ns
      · simp only [if_pos hd]; exact Sw_err rfl
      simp only [if_neg hd]
      cases cut_envs names s.locals with
      | none => exact Sw_err rfl
      | some envs =>
      dsimp only
      by_cases hc : s.clock = 0
      · simp only [if_pos hc, flush_true]
        refine Sw_abort0 trivial rfl rfl (fun xs hv => ?_)
        have e : (call_env args1 ss (push_env envs handler { s with stack := xs })).stack_max =
            (call_env args1 ss (push_env envs handler s)).stack_max := by
          rw [push_swap envs handler s xs hv, call_swap]
          exact vS_size (s := pF envs handler s :: s.stack) ⟨vF_refl _, hv⟩
        rw [e]
      · simp only [if_neg hc]
        have H' : Sw (match handler with | none => s.handler | some _ => s.stack.length)
            (pF envs handler s :: s.stack)
            (fun ys => evaluate (callee,{ callSt args1 ss envs handler s with stack := ys })) := by
          have H := ih callee (callSt args1 ss envs handler s) rfl (by show s.clock - 1 < s.clock; omega)
          cases handler <;> exact H
        have hck := evaluate_ck callee (callSt args1 ss envs handler s)
        refine Sw_congr (Sw_callRet ns envs rh l1 l2 handler s _ H' ?_) (fun xs hv _ => ?_)
        · intro q t e1 e2
          have e3 : (evaluate (callee,callSt args1 ss envs handler s)).2.clock ≤ s.clock - 1 := hck.1
          have e4 : t.clock ≤ (evaluate (callee,callSt args1 ss envs handler s)).2.clock := e2
          exact ih q t (e1.trans hck.2) (by omega)
        · dsimp only
          rw [callSt_swap args1 ss envs handler s xs hv]

end Aux.M12PartC
