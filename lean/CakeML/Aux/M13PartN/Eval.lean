import CakeML.Compiler.Backend.WordToStack
import CakeML.Compiler.Backend.Semantics.StackSem
import CakeML.Aux.M12PartH.StackEval
import CakeML.Aux.PartA.Basic

/-! Evaluation of the small stackLang programs used for returned values. -/

open Classical
noncomputable section
namespace Aux.M13PartN
open HOL stackLang word_to_stack

section Stack
variable {α C F : Type}

theorem ev_seq (a b : stackLang.prog) (s : stackSem.state α C F) :
    stackSem.evaluate (.Seq a b, s) =
      if (stackSem.evaluate (a,s)).1 = none
      then stackSem.evaluate (b, (stackSem.fix_clock s (stackSem.evaluate (a,s))).2)
      else stackSem.fix_clock s (stackSem.evaluate (a,s)) := by
  rw [stackSem.evaluate]; rfl

theorem ev_skip (s : stackSem.state α C F) : stackSem.evaluate (.Skip, s) = (none, s) := by
  rw [stackSem.evaluate]

theorem ev_skip_seq (p : stackLang.prog) (s : stackSem.state α C F) :
    stackSem.evaluate (.Seq .Skip p, s) = stackSem.evaluate (p, s) := by
  rw [ev_seq, ev_skip]; simp [stackSem.fix_clock]

theorem fix_le {R : Type} (s : stackSem.state α C F) (x : R × stackSem.state α C F)
    (h : x.2.clock ≤ s.clock) : stackSem.fix_clock s x = x := by
  obtain ⟨r, t⟩ := x
  simp only [stackSem.fix_clock] at h ⊢
  rw [Nat.min_eq_right h]

theorem fix_same {R : Type} (s : stackSem.state α C F) (r : R) (t : stackSem.state α C F)
    (h : t.clock = s.clock) : stackSem.fix_clock s (r, t) = (r, t) :=
  fix_le s (r, t) (Nat.le_of_eq h)

theorem seq_assoc (a b c : stackLang.prog) (s : stackSem.state α C F)
    (hb : ∀ t : stackSem.state α C F, (stackSem.evaluate (b,t)).2.clock ≤ t.clock) :
    stackSem.evaluate (.Seq a (.Seq b c), s) = stackSem.evaluate (.Seq (.Seq a b) c, s) := by
  have hle : (stackSem.evaluate (.Seq a b, s)).2.clock ≤ s.clock := by
    rw [ev_seq]
    split
    · exact Nat.le_trans (hb _) (Nat.min_le_left _ _)
    · exact Nat.min_le_left _ _
  rw [ev_seq (.Seq a b) c s, fix_le _ _ hle, ev_seq a b s, ev_seq a (.Seq b c) s]
  split
  · rw [ev_seq b c, fix_le _ _ (hb _)]
  · rename_i h
    rw [if_neg]
    exact h

theorem ev_free (n : Nat) (s : stackSem.state α C F) :
    (stackSem.evaluate (.StackFree n, s)).2.clock ≤ s.clock := by
  rw [stackSem.evaluate]
  repeat' split
  all_goals simp [stackSem.empty_env]

theorem ev_seqfree (n : Nat) (k : stackLang.prog) (s : stackSem.state α C F) :
    stackSem.evaluate (SeqStackFree n k, s) = stackSem.evaluate (.Seq (SeqStackFree n .Skip) k, s) := by
  unfold SeqStackFree
  split
  · rw [ev_skip_seq]
  · rw [← seq_assoc _ _ _ _ (by intro t; rw [ev_skip]; exact Nat.le_refl _), ev_seq, ev_seq _ (.Seq .Skip k)]
    simp only [ev_skip_seq]

theorem seqfree_clock (n : Nat) (s : stackSem.state α C F) :
    (stackSem.evaluate (SeqStackFree n .Skip, s)).2.clock ≤ s.clock := by
  unfold SeqStackFree
  split
  · rw [ev_skip]; exact Nat.le_refl _
  · rw [ev_seq]
    split
    · rw [ev_skip]; exact Nat.min_le_left _ _
    · exact Nat.min_le_left _ _

theorem ev_copy_ret (perf b : Bool) (kf : Nat × Nat × Nat) (vs : List Nat) (k0 : stackLang.prog)
    (t : stackSem.state α C F) : stackSem.evaluate (copy_ret perf b kf vs k0, t) =
      stackSem.evaluate (.Seq (copy_ret perf b kf vs .Skip) k0, t) := by
  unfold copy_ret
  dsimp only
  split
  · rw [ev_skip_seq]
  · rw [← seq_assoc _ _ _ _ (seqfree_clock _), ev_seq, ev_seq _ (.Seq _ k0)]
    simp only [ev_seqfree _ k0]

theorem ev_copy_ret' (b : Bool) (k f f' : Nat) (vs : List Nat) (k0 : stackLang.prog)
    (t : stackSem.state α C F) : stackSem.evaluate (copy_ret false b (k,f,f') vs k0, t) =
      stackSem.evaluate (.Seq (copy_ret_aux k (if b then f+3 else f) (num_stack_ret k vs))
        (SeqStackFree (num_stack_ret k vs) k0), t) := by
  unfold copy_ret
  dsimp only
  split
  · rename_i h
    rw [h, copy_ret_aux, ev_skip_seq]; simp [SeqStackFree]
  · simp [handler_slots]

/-- One step of `copy_ret_aux`. -/
theorem ev_aux (k f n : Nat) (t : stackSem.state α C F) :
    stackSem.evaluate (copy_ret_aux k f (n+1), t) =
      if t.use_stack = true then
        if t.stack_space + n < t.stack.length then
          if t.stack.length ≤ t.stack_space + (n + f) then
            (some .Error, stackSem.empty_env t)
          else stackSem.evaluate (copy_ret_aux k f n,
            { t with regs := FUPDATE t.regs (k, EL (t.stack_space + n) t.stack),
                     stack := t.stack.set (t.stack_space + (n + f)) (EL (t.stack_space + n) t.stack) })
        else (some .Error, stackSem.empty_env t)
      else (some .Error, t) := by
  rw [copy_ret_aux]
  simp only [stackLang.list_Seq]
  rw [ev_seq]
  by_cases h1 : t.use_stack = true
  · by_cases h2 : t.stack_space + n < t.stack.length
    · have e1 : stackSem.evaluate (.StackLoad k n, t) =
          (none, stackSem.set_var k (EL (t.stack_space + n) t.stack) t) := by
        rw [stackSem.evaluate]; simp [h1, h2]
      rw [e1, if_pos rfl, fix_same, ev_seq]
      rotate_left; next => rfl
      dsimp only
      by_cases h3 : t.stack.length ≤ t.stack_space + (n + f)
      · have e2 : stackSem.evaluate (.StackStore k (n+f),
            stackSem.set_var k (EL (t.stack_space + n) t.stack) t) =
            (some .Error, stackSem.empty_env t) := by
          rw [stackSem.evaluate]
          simp [h1, h3, stackSem.set_var, stackSem.empty_env]
        rw [e2, if_neg (by simp), fix_same]
        rotate_left; next => rfl
        simp [h1, h2, h3]
      · have e2 : stackSem.evaluate (.StackStore k (n+f),
            stackSem.set_var k (EL (t.stack_space + n) t.stack) t) =
            (none,
              { t with regs := FUPDATE t.regs (k, EL (t.stack_space + n) t.stack),
                       stack := t.stack.set (t.stack_space + (n + f)) (EL (t.stack_space + n) t.stack) }) := by
          rw [stackSem.evaluate]
          simp [h1, h3, stackSem.set_var, stackSem.get_var, FLOOKUP, FUPDATE]
        rw [e2, if_pos rfl, fix_same]
        rotate_left; next => rfl
        simp only [h1, h2, h3, if_true, if_false]
    · have e1 : stackSem.evaluate (.StackLoad k n, t) = (some .Error, stackSem.empty_env t) := by
        rw [stackSem.evaluate]; simp [h1, h2]
      rw [e1, if_neg (by simp), fix_same]
      rotate_left; next => rfl
      simp [h1, h2]
  · have e1 : stackSem.evaluate (.StackLoad k n, t) = (some .Error, t) := by
      rw [stackSem.evaluate]; simp [h1]
    rw [e1, if_neg (by simp), fix_same]
    rotate_left; next => rfl
    simp [h1]

theorem ev_aux_clock (k f clk : Nat) : ∀ (n : Nat) (t : stackSem.state α C F),
    stackSem.evaluate (copy_ret_aux k f n, {t with clock := clk}) =
      ((stackSem.evaluate (copy_ret_aux k f n, t)).1,
        {(stackSem.evaluate (copy_ret_aux k f n, t)).2 with clock := clk}) := by
  intro n
  induction n with
  | zero => intro t; rw [copy_ret_aux, ev_skip, ev_skip]
  | succ n ih =>
    intro t
    rw [ev_aux, ev_aux]
    dsimp only
    split
    · split
      · split
        · rfl
        · exact ih { t with regs := _, stack := _ }
      · rfl
    · rfl

theorem el_drop {β : Type} [Nonempty β] : ∀ (n m : Nat) (l : List β), EL m (l.drop n) = EL (n + m) l
  | 0, m, l => by simp
  | n+1, m, [] => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    show EL m [] = EL (n+m) (TL [])
    have := el_drop n m ([] : List β)
    simpa [TL] using this
  | n+1, m, x :: l => by
    rw [show n + 1 + m = (n + m) + 1 by omega, _root_.Aux.EL_succ, List.drop_succ_cons, el_drop n m l]

theorem el_set_ne {β : Type} [Nonempty β] (x : β) : ∀ (i j : Nat) (l : List β), i ≠ j →
    EL i (l.set j x) = EL i l
  | _, _, [], _ => by simp
  | 0, 0, _ :: _, h => absurd rfl h
  | 0, j+1, a :: l, _ => by simp [_root_.Aux.EL_zero]
  | i+1, 0, a :: l, _ => by simp [_root_.Aux.EL_succ]
  | i+1, j+1, a :: l, h => by
    simp only [List.set_cons_succ, _root_.Aux.EL_succ]
    exact el_set_ne x i j l (by omega)

theorem el_set_eq {β : Type} [Nonempty β] (x : β) (i : Nat) (l : List β) (h : i < l.length) :
    EL i (l.set i x) = x := by
  rw [_root_.Aux.EL_eq i _ (by simpa using h)]; simp

theorem ev_aux_ok (k f : Nat) : ∀ (n : Nat) (t : stackSem.state α C F),
    t.use_stack = true → f ≠ 0 → t.stack_space + n + f ≤ t.stack.length →
    ∃ st rg, stackSem.evaluate (copy_ret_aux k f n, t) = (none, {t with stack := st, regs := rg}) ∧
      st.length = t.stack.length ∧
      st.drop (f + n + t.stack_space) = t.stack.drop (f + n + t.stack_space) ∧
      (∀ i, i ≠ k → FLOOKUP rg i = FLOOKUP t.regs i) ∧
      (∀ m, m < f - n → EL (n + t.stack_space + m) st = EL (n + t.stack_space + m) t.stack) ∧
      (∀ x, x < n → EL (t.stack_space + (x + f)) st = EL (t.stack_space + x) t.stack) := by
  intro n
  induction n with
  | zero =>
    intro t _ _ _
    exact ⟨t.stack, t.regs, by rw [copy_ret_aux, ev_skip], rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  | succ n ih =>
    intro t hu hf hl
    rw [ev_aux, if_pos hu, if_pos (by omega), if_neg (by omega)]
    obtain ⟨st, rg, e, h1, h2, h3, h4, h5⟩ := ih
      { t with regs := FUPDATE t.regs (k, EL (t.stack_space + n) t.stack),
               stack := t.stack.set (t.stack_space + (n + f)) (EL (t.stack_space + n) t.stack) }
      hu hf (by simp; omega)
    dsimp only at h1 h2 h3 h4 h5
    refine ⟨st, rg, e, by simpa using h1, ?_, ?_, ?_, ?_⟩
    · have := congrArg (List.drop 1) h2
      rw [List.drop_drop, List.drop_drop] at this
      rw [show f + (n+1) + t.stack_space = f + n + t.stack_space + 1 by omega, this,
        List.drop_set_of_lt (by omega)]
    · intro i hi
      rw [h3 i hi]
      simp [FLOOKUP, FUPDATE, hi]
    · intro m hm
      have := h4 (m+1) (by omega)
      rw [show n + 1 + t.stack_space + m = n + t.stack_space + (m+1) by omega, this]
      exact el_set_ne _ _ _ _ (by omega)
    · intro x hx
      by_cases hxn : x < n
      · rw [h5 x hxn]; exact el_set_ne _ _ _ _ (by omega)
      · obtain rfl : x = n := by omega
        have := congrArg (EL 0) h2
        rw [el_drop, el_drop] at this
        rw [show t.stack_space + (x + f) = f + x + t.stack_space + 0 by omega, this,
          show f + x + t.stack_space + 0 = t.stack_space + (x + f) by omega]
        exact el_set_eq _ _ _ (by omega)

theorem stack_call_none (dest : Sum Nat Nat) (handler) (s : stackSem.state α C F) (res s')
    (h : stackSem.evaluate (.Call none dest handler, s) = (res, s')) :
    ¬ stackSem.bad_fun_return res := by
  rw [stackSem.evaluate] at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; simp [stackSem.bad_fun_return]; done)
    | (rename_i hb; have e := congrArg Prod.fst h; dsimp only at e; rw [← e]; exact hb)

theorem word_call_none (dest : Option Nat) (args handler) (s : wordSem.state α C F) (res s')
    (h : wordSem.evaluate (.Call none dest args handler, s) = (res, s')) :
    ¬ wordSem.bad_fun_return res := by
  rw [wordSem.evaluate] at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; simp [wordSem.bad_fun_return]; done)
    | (rename_i hb; have e := congrArg Prod.fst h; dsimp only at e; rw [← e]; exact hb)

theorem cont_handler (c : wordLang.prog) (s : wordSem.state α C F) (res s1)
    (h : wordSem.evaluate (c, s) = (res, s1)) (hc : wordSem.cont_loop res) : s1.handler = s.handler := by
  have hk : _root_.Aux.M12PartH.kind res = .cont := by
    unfold wordSem.cont_loop at hc
    split at hc <;> simp_all [_root_.Aux.M12PartH.kind]
  exact ((_root_.Aux.M12PartH.evaluate_Ev (c, s) res s1 h).shape.1 (.inl hk)).2

end Stack

theorem labels_aux (k f : Nat) : ∀ n, stackSem.get_labels (copy_ret_aux k f n) = EMPTY := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copy_ret_aux, stackLang.list_Seq, stackSem.get_labels, ih]
    funext x; simp [UNION, EMPTY]

theorem labels_copy_ret (perf b : Bool) (kf : Nat × Nat × Nat) (vs : List Nat) (q : stackLang.prog) :
    stackSem.get_labels (copy_ret perf b kf vs q) = stackSem.get_labels q := by
  unfold copy_ret SeqStackFree
  dsimp only
  split
  · rfl
  · simp only [if_false, *, stackSem.get_labels, labels_aux]
    funext x; simp [UNION, EMPTY]

end Aux.M13PartN
