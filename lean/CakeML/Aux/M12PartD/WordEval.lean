/-
  Helper lemmas about `wordSem.evaluate`: the clock never grows, and simple forms of the
  evaluation equations.  
-/
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Aux.PartA.Spt

open Classical
noncomputable section
namespace Aux.M12PartD
open HOL wordLang asm stackLang backend_common wordSem

variable {α C F : Type}

/-- `t` is reachable from `s` as far as clock and `termdep` are concerned. -/
def CT (s t : wordSem.state α C F) : Prop := t.clock ≤ s.clock ∧ t.termdep = s.termdep

theorem CT_refl (s : wordSem.state α C F) : CT s s := ⟨Nat.le_refl _, rfl⟩
theorem CT_of_eq {s t : wordSem.state α C F} (h : t.clock = s.clock ∧ t.termdep = s.termdep) : CT s t :=
  ⟨Nat.le_of_eq h.1, h.2⟩
theorem CT_trans {s t u : wordSem.state α C F} (h : CT s t) (h' : CT t u) : CT s u :=
  ⟨Nat.le_trans h'.1 h.1, h'.2.trans h.2⟩

theorem flush_ct (b : Prop) (s : wordSem.state α C F) :
    (flush_state b s).clock = s.clock ∧ (flush_state b s).termdep = s.termdep := by
  unfold flush_state; split <;> exact ⟨rfl, rfl⟩

theorem gc_ct {s t : wordSem.state α C F} (h : gc s = some t) :
    t.clock = s.clock ∧ t.termdep = s.termdep := by
  unfold gc at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩

theorem pop_ct {s t : wordSem.state α C F} (h : pop_env s = some t) :
    t.clock = s.clock ∧ t.termdep = s.termdep := by
  unfold pop_env at h
  split at h
  all_goals first | (cases h; exact ⟨rfl, rfl⟩) | cases h

theorem alloc_ct (w : HOL.word α) (names : wordLang.cutsets) (s : wordSem.state α C F) :
    (alloc w names s).2.clock = s.clock ∧ (alloc w names s).2.termdep = s.termdep := by
  unfold alloc
  split
  · exact flush_ct _ _
  · split
    · exact flush_ct _ _
    · rename_i s1 h1
      have g := gc_ct h1
      have g' : s1.clock = s.clock ∧ s1.termdep = s.termdep := g
      split
      · exact ⟨(flush_ct _ _).1.trans g'.1, (flush_ct _ _).2.trans g'.2⟩
      · rename_i s2 h2
        have p := pop_ct h2
        have q : s2.clock = s.clock ∧ s2.termdep = s.termdep := ⟨p.1.trans g'.1, p.2.trans g'.2⟩
        split
        · split
          · split
            · exact q
            · exact ⟨(flush_ct _ _).1.trans q.1, (flush_ct _ _).2.trans q.2⟩
          · exact q
        · exact q

theorem jump_ct {s t : wordSem.state α C F} {l : Nat × Nat} (h : jump_exc s = some (t,l)) :
    t.clock = s.clock ∧ t.termdep = s.termdep := by
  unfold jump_exc at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

theorem cut_state_ct {ns : wordLang.cutsets} {s t : wordSem.state α C F} (h : cut_state ns s = some t) :
    t.clock = s.clock ∧ t.termdep = s.termdep := by
  unfold cut_state at h
  cases hc : cut_env ns s.locals with
  | none => rw [hc] at h; cases h
  | some e => rw [hc] at h; cases h; exact ⟨rfl, rfl⟩

theorem sh_set_ct (r : Option (ffi.ffi_result F)) (v : Nat) (s : wordSem.state α C F) :
    (sh_mem_set_var (β := α) r v s).2.clock = s.clock ∧ (sh_mem_set_var (β := α) r v s).2.termdep = s.termdep := by
  unfold sh_mem_set_var
  split
  · exact flush_ct _ _
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem share_ct (op : memop) (v : Nat) (a : HOL.word α) (s : wordSem.state α C F) :
    (share_inst (β := α) op v a s).2.clock = s.clock ∧ (share_inst (β := α) op v a s).2.termdep = s.termdep := by
  unfold share_inst
  split
  any_goals exact sh_set_ct _ _ _
  all_goals
    split
    · first | unfold sh_mem_store | unfold sh_mem_store_byte | unfold sh_mem_store16 | unfold sh_mem_store32
      split
      · split
        · exact flush_ct _ _
        · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

theorem assign_ct {r : Nat} {e : wordLang.exp} {s t : wordSem.state α C F} (h : wordSem.assign r e s = some t) :
    t.clock = s.clock ∧ t.termdep = s.termdep := by
  unfold wordSem.assign at h
  cases hc : word_exp s e with
  | none => rw [hc] at h; cases h
  | some e => rw [hc] at h; cases h; exact ⟨rfl, rfl⟩

theorem map_ct {β : Type} {o : Option β} {g : β → wordSem.state α C F} {s t : wordSem.state α C F}
    (h : o.map g = some t) (hg : ∀ x, (g x).clock = s.clock ∧ (g x).termdep = s.termdep) :
    t.clock = s.clock ∧ t.termdep = s.termdep := by
  cases o with
  | none => cases h
  | some x => cases h; exact hg x

theorem mem_store_ct {a : HOL.word α} {w : word_loc α} {s t : wordSem.state α C F}
    (h : mem_store a w s = some t) : t.clock = s.clock ∧ t.termdep = s.termdep := by
  unfold mem_store at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem inst_ct {i : asm.inst} {s t : wordSem.state α C F} (h : wordSem.inst i s = some t) :
    t.clock = s.clock ∧ t.termdep = s.termdep := by
  unfold wordSem.inst at h
  split at h
  all_goals try exact assign_ct h
  all_goals try dsimp only at h
  all_goals repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨rfl, rfl⟩)
    | exact mem_store_ct h
    | exact map_ct h (fun _ => ⟨rfl, rfl⟩)
    | exact map_ct h (fun _ => by split <;> exact ⟨rfl, rfl⟩)

theorem fix_ct (s : wordSem.state α C F) (r : Option (result α) × wordSem.state α C F) :
    CT s (fix_clock s r).2 := by
  obtain ⟨r, u⟩ := r
  exact ⟨Nat.min_le_left _ _, rfl⟩

theorem fix_id (s : wordSem.state α C F) (r : Option (result α) × wordSem.state α C F)
    (h : CT s r.2) : fix_clock s r = r := by
  obtain ⟨r, u⟩ := r
  obtain ⟨h1, h2⟩ := h
  cases u
  simp only [fix_clock] at *
  simp only [Nat.min_eq_right h1, h2]

/-- the order used by the recursion of `evaluate` -/
def Smaller (p' : wordLang.prog) (s' : wordSem.state α C F) (p : wordLang.prog) (s : wordSem.state α C F) : Prop :=
  s'.termdep < s.termdep ∨ s'.termdep = s.termdep ∧ (s'.clock < s.clock ∨ s'.clock = s.clock ∧ sizeOf p' < sizeOf p)

theorem smaller_induct {P : wordLang.prog → wordSem.state α C F → Prop}
    (h : ∀ p s, (∀ p' s', Smaller p' s' p s → P p' s') → P p s) : ∀ p s, P p s := by
  have key : ∀ td ck sz p s, s.termdep = td → s.clock = ck → sizeOf p = sz → P p s := by
    intro td
    induction td using Nat.strongRecOn with
    | ind td ih1 =>
      intro ck
      induction ck using Nat.strongRecOn with
      | ind ck ih2 =>
        intro sz
        induction sz using Nat.strongRecOn with
        | ind sz ih3 =>
          intro p s h1 h2 h3
          apply h
          intro p' s' hs
          rcases hs with hs | ⟨e, hs | ⟨e2, hs⟩⟩
          · exact ih1 _ (h1 ▸ hs) _ _ p' s' rfl rfl rfl
          · exact ih2 _ (h2 ▸ hs) _ p' s' (e.trans h1) rfl rfl
          · exact ih3 _ (h3 ▸ hs) p' s' (e.trans h1) (e2.trans h2) rfl
  intro p s
  exact key _ _ _ p s rfl rfl rfl

theorem smaller_of_ct {p p' : wordLang.prog} {s s' : wordSem.state α C F}
    (h : CT s s') (hp : sizeOf p' < sizeOf p) : Smaller p' s' p s := by
  rcases Nat.lt_or_ge s'.clock s.clock with h1 | h1
  · exact .inr ⟨h.2, .inl h1⟩
  · exact .inr ⟨h.2, .inr ⟨Nat.le_antisymm h.1 h1, hp⟩⟩

theorem smaller_of_lt {p p' : wordLang.prog} {s s' : wordSem.state α C F}
    (h : s'.clock < s.clock) (ht : s'.termdep = s.termdep) : Smaller p' s' p s := .inr ⟨ht, .inl h⟩

theorem set_vars_ct (ns : List Nat) (xs : List (word_loc α)) (s : wordSem.state α C F) :
    (set_vars ns xs s).clock = s.clock ∧ (set_vars ns xs s).termdep = s.termdep := ⟨rfl, rfl⟩

theorem push_ct (e : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (h : Option (Nat × wordLang.prog × Nat × Nat)) (s : wordSem.state α C F) :
    (push_env e h s).clock = s.clock ∧ (push_env e h s).termdep = s.termdep := by
  unfold push_env
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem eval_ct (p : wordLang.prog) (s : wordSem.state α C F) : CT s (evaluate (p,s)).2 := by
  refine smaller_induct (P := fun p s => CT s (evaluate (p,s)).2) ?_ p s
  clear p s
  intro p s ih
  have triv := CT_refl s
  cases p
  case MustTerminate p =>
    rw [evaluate]
    split
    · exact triv
    · dsimp only
      split
      · exact triv
      · exact ⟨Nat.le_refl _, rfl⟩
  case Seq p q =>
    rw [evaluate]
    split
    · have h1 := fix_ct s (evaluate (p,s))
      exact CT_trans h1 (ih q _ (smaller_of_ct h1 (by simp; omega)))
    · exact fix_ct _ _
  case If c r ri p q =>
    rw [evaluate]
    split
    · split
      · split
        · exact ih _ _ (smaller_of_ct triv (by simp; omega))
        · exact ih _ _ (smaller_of_ct triv (by simp; omega))
      · exact triv
    · exact triv
  case Loop names body exits =>
    rw [evaluate]
    split
    · exact triv
    · rename_i env _
      dsimp only
      have h1 := fix_ct ({s with locals := env}) (evaluate (body,{s with locals := env}))
      have h1' : CT s (fix_clock ({s with locals := env}) (evaluate (body,{s with locals := env}))).2 := h1
      generalize fix_clock ({s with locals := env}) (evaluate (body,{s with locals := env})) = r at h1'
      split
      · split
        · exact CT_trans h1' (CT_of_eq (flush_ct _ _))
        · rename_i hc
          have h2 : (dec_clock r.2).clock < s.clock := by
            have := h1'.1
            show r.2.clock - 1 < _
            omega
          have h3 := ih (.Loop names body exits) (dec_clock r.2) (smaller_of_lt h2 h1'.2)
          exact ⟨Nat.le_trans h3.1 (Nat.le_of_lt h2), h3.2.trans h1'.2⟩
      · split
        · split
          · exact h1'
          · rename_i h; exact CT_trans h1' (CT_of_eq (cut_state_ct h))
        · exact h1'
  case Call ret dest args handler =>
    rw [evaluate]
    split
    · exact triv
    · split
      · exact triv
      · split
        · exact triv
        · rename_i args1 callee ss _
          split
          · split
            · split
              · exact CT_of_eq (flush_ct _ _)
              · rename_i hc
                have h2 : (call_env args1 ss (dec_clock s)).clock < s.clock := by
                  show s.clock - 1 < _; omega
                have h3 := ih callee (call_env args1 ss (dec_clock s)) (smaller_of_lt h2 rfl)
                have h4 : CT s (evaluate (callee, call_env args1 ss (dec_clock s))).2 :=
                  ⟨Nat.le_trans h3.1 (Nat.le_of_lt h2), h3.2⟩
                dsimp only
                split <;> exact h4
            · exact triv
          · split
            · exact triv
            · split
              · exact triv
              · rename_i envs _
                split
                · exact CT_of_eq (flush_ct _ _)
                · rename_i hc
                  have hp := push_ct envs handler (dec_clock s)
                  have h2 : (call_env args1 ss (push_env envs handler (dec_clock s))).clock < s.clock := by
                    show (push_env envs handler (dec_clock s)).clock < _
                    rw [hp.1]; show s.clock - 1 < _; omega
                  have h2t : (call_env args1 ss (push_env envs handler (dec_clock s))).termdep = s.termdep := hp.2
                  have h3 := fix_ct (call_env args1 ss (push_env envs handler (dec_clock s)))
                    (evaluate (callee, call_env args1 ss (push_env envs handler (dec_clock s))))
                  dsimp only
                  have h4 : ∀ r t, fix_clock (call_env args1 ss (push_env envs handler (dec_clock s)))
                      (evaluate (callee, call_env args1 ss (push_env envs handler (dec_clock s)))) = (r,t) →
                      t.clock < s.clock ∧ t.termdep = s.termdep := by
                    intro r t e
                    rw [e] at h3
                    exact ⟨Nat.lt_of_le_of_lt h3.1 h2, h3.2.trans h2t⟩
                  have fin : ∀ t : wordSem.state α C F, t.clock < s.clock ∧ t.termdep = s.termdep → CT s t :=
                    fun t h => ⟨Nat.le_of_lt h.1, h.2⟩
                  have fin2 : ∀ (q : wordLang.prog) (t : wordSem.state α C F), t.clock < s.clock ∧ t.termdep = s.termdep →
                      CT s (evaluate (q,t)).2 := fun q t h =>
                    CT_trans (fin t h) (ih q t (smaller_of_lt h.1 h.2))
                  split
                  · rename_i e
                    have h5 := h4 _ _ e
                    split
                    · exact fin _ h5
                    · split
                      · exact fin _ h5
                      · rename_i e2
                        have h6 := pop_ct e2
                        rw [← h6.1, ← h6.2] at h5
                        split
                        · exact fin2 _ _ h5
                        · exact fin _ h5
                  · rename_i e
                    have h5 := h4 _ _ e
                    split
                    · exact fin _ h5
                    · split
                      · exact fin _ h5
                      · split
                        · exact fin2 _ _ h5
                        · exact fin _ h5
                  · rename_i e; exact fin _ (h4 _ _ e)
                  · rename_i e; exact fin _ (h4 _ _ e)
                  · rename_i e; exact fin _ (h4 _ _ e)
                  · exact fin _ (h4 _ _ rfl)
  case Raise n =>
    rw [evaluate]
    split
    · exact triv
    · split
      · rename_i h; exact CT_of_eq (jump_ct h)
      · exact triv
  case Tick =>
    rw [evaluate]
    split
    · exact CT_of_eq (flush_ct _ _)
    · exact ⟨Nat.sub_le _ _, rfl⟩
  case Return n ms =>
    rw [evaluate]
    split
    · exact CT_of_eq (flush_ct _ _)
    · exact triv
  case Alloc n names =>
    rw [evaluate]
    split
    · exact CT_of_eq (alloc_ct _ _ _)
    · exact triv
  case ShareInst op v e =>
    rw [evaluate]
    split
    · exact CT_of_eq (share_ct _ _ _ _)
    · exact triv
  case Inst i =>
    rw [evaluate]
    split
    · rename_i h; exact CT_of_eq (inst_ct h)
    · exact triv
  case Store e v =>
    rw [evaluate]
    split
    · split
      · rename_i h; exact CT_of_eq (mem_store_ct h)
      · exact triv
    · exact triv
  case FFI =>
    rw [evaluate]
    repeat' split
    all_goals first | exact triv | exact CT_of_eq (flush_ct _ _)
  all_goals
    rw [evaluate]
    first
    | exact triv
    | (repeat' split) <;> first | exact triv | exact ⟨Nat.le_refl _, rfl⟩
    | (dsimp only; repeat' split) <;> first | exact triv | exact ⟨Nat.le_refl _, rfl⟩

theorem eval_seq (p q : wordLang.prog) (s : wordSem.state α C F) :
    evaluate (.Seq p q, s) = if (evaluate (p,s)).1 = none then evaluate (q,(evaluate (p,s)).2) else evaluate (p,s) := by
  rw [evaluate, fix_id s _ (eval_ct p s)]

theorem eval_seq_none {p : wordLang.prog} (q : wordLang.prog) {s t : wordSem.state α C F}
    (h : evaluate (p,s) = (none,t)) : evaluate (.Seq p q, s) = evaluate (q,t) := by
  rw [eval_seq, h]; simp

theorem eval_seq_some {p : wordLang.prog} (q : wordLang.prog) {s : wordSem.state α C F}
    (h : (evaluate (p,s)).1 ≠ none) : evaluate (.Seq p q, s) = evaluate (p,s) := by
  rw [eval_seq, if_neg h]

theorem eval_seq_assoc (p1 p2 p3 : wordLang.prog) (s : wordSem.state α C F) :
    evaluate (.Seq p1 (.Seq p2 p3), s) = evaluate (.Seq (.Seq p1 p2) p3, s) := by
  rw [eval_seq p1, eval_seq (.Seq p1 p2), eval_seq p1 p2]
  by_cases h : (evaluate (p1,s)).1 = none
  · simp only [if_pos h]; rw [eval_seq]
  · simp only [if_neg h]

end Aux.M12PartD
