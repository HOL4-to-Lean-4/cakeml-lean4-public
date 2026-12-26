/-
  Adding clock to a `stackSem` run that does not time out; code and bitmaps only grow.
-/
import CakeML.Aux.M13PartM.StackEval

open Classical
noncomputable section
namespace Aux.M13PartM
open HOL stackLang stackSem wordSem

variable {α C F : Type}

/-! ### code and bitmaps only grow -/

/-- `t` has at least the bitmaps and the code of `s`. -/
def Gr (s t : stackSem.state α C F) : Prop :=
  (∃ bs, t.bitmaps = s.bitmaps ++ bs) ∧
  ∀ k v, sptree.lookup k s.code = some v → sptree.lookup k t.code = some v

theorem Gr.of_eq {s t : stackSem.state α C F} (h : t.bitmaps = s.bitmaps) (h' : t.code = s.code) : Gr s t :=
  ⟨⟨[], by simp [h]⟩, by rw [h']; exact fun _ _ h => h⟩

theorem Gr.refl (s : stackSem.state α C F) : Gr s s := Gr.of_eq rfl rfl

theorem Gr.trans {a b c : stackSem.state α C F} (h : Gr a b) (h' : Gr b c) : Gr a c := by
  obtain ⟨⟨x, hx⟩, h2⟩ := h
  obtain ⟨⟨y, hy⟩, h3⟩ := h'
  exact ⟨⟨x ++ y, by rw [hy, hx, List.append_assoc]⟩, fun k v h => h3 k v (h2 k v h)⟩

theorem Gr.loc {s t : stackSem.state α C F} (h : Gr s t) {ls : Nat × Nat} (hl : stackSem.loc_check s.code ls) :
    stackSem.loc_check t.code ls := by
  rcases hl with ⟨h0, hd⟩ | ⟨n, e, h1, h2⟩
  · refine .inl ⟨h0, ?_⟩
    rw [Aux.domain_iff] at hd ⊢
    cases hv : sptree.lookup ls.1 s.code with
    | none => simp [hv] at hd
    | some v => have := h.2 _ _ hv; simp [this]
  · refine .inr ⟨n, e, ?_, h2⟩
    rw [Option.map_eq_some_iff] at h1 ⊢
    obtain ⟨v, hv, he⟩ := h1
    exact ⟨v, h.2 _ _ hv, he⟩

theorem inst_gr (i : asm.inst) (s s' : stackSem.state α C F) (h : stackSem.inst i s = some s') :
    s'.bitmaps = s.bitmaps ∧ s'.code = s.code := by
  unfold stackSem.inst at h
  split at h
  all_goals (try simp only [stackSem.assign, stackSem.mem_store] at h)
  all_goals (repeat' split at h)
  all_goals (try simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, id] at h)
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, h, rfl⟩ := h; first | exact ⟨rfl, rfl⟩ | (cases h; done) | (cases h; exact ⟨rfl, rfl⟩) | (split <;> exact ⟨rfl, rfl⟩))
    | (obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, _, h⟩ := h; split at h <;> cases h; exact ⟨rfl, rfl⟩)

theorem gc_gr (s s' : stackSem.state α C F) (h : stackSem.gc s = some s') :
    s'.bitmaps = s.bitmaps ∧ s'.code = s.code := by
  unfold stackSem.gc at h
  repeat' split at h
  all_goals (try simp only [Option.map_eq_some_iff] at h)
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, rfl⟩)

theorem alloc_gr (w : word α) (s : stackSem.state α C F) : Gr s (stackSem.alloc w s).2 := by
  unfold stackSem.alloc
  split
  · exact Gr.refl _
  · rename_i s1 h
    have e := gc_gr _ _ h
    have e' : Gr s s1 := Gr.of_eq e.1 e.2
    repeat' split
    all_goals exact e'

theorem store_const_gr {β : Type} (t1 t2 : Nat) (s : stackSem.state α C F) :
    Gr s (stackSem.store_const_sem (β := β) t1 t2 s).2 := by
  unfold stackSem.store_const_sem
  repeat' split
  all_goals first
    | exact Gr.of_eq rfl rfl
    | (dsimp only; split <;> exact Gr.of_eq rfl rfl)

theorem sh_mem_gr (op : asm.memop) (r : Nat) (a : word α) (s : stackSem.state α C F) :
    Gr s (stackSem.sh_mem_op op r a s).2 := by
  cases op
  all_goals simp only [stackSem.sh_mem_op, stackSem.sh_mem_load, stackSem.sh_mem_load_byte,
    stackSem.sh_mem_load16, stackSem.sh_mem_load32, stackSem.sh_mem_store, stackSem.sh_mem_store_byte,
    stackSem.sh_mem_store16, stackSem.sh_mem_store32]
  all_goals (repeat' split)
  all_goals exact Gr.of_eq rfl rfl

theorem ev_gr_aux : ∀ (n : Nat) (p : stackLang.prog) (s : stackSem.state α C F), s.clock ≤ n →
    Gr s (stackSem.evaluate (p,s)).2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
  intro p
  induction p using stackLang.prog.rec
    (motive_2 := fun _ => True) (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (motive_5 := fun _ => True)
  case Seq p q ihp ihq =>
    intro s hs
    rw [ev_Seq]
    have h1 := ev_clk p s
    split
    · exact (ihp s hs).trans (ihq _ (by omega))
    · exact ihp s hs
  case If c r ri p q ihp ihq =>
    intro s hs
    rw [stackSem.evaluate]
    repeat' split
    all_goals first | exact Gr.refl _ | exact ihp s hs | exact ihq s hs
  case Loop p ihp =>
    intro s hs
    rw [stackSem.evaluate, fix_ev]
    have h1 := ev_clk p s
    have h2 := ihp s hs
    split
    · split
      · exact h2.trans (Gr.of_eq rfl rfl)
      · rename_i hz
        have hd : (stackSem.dec_clock (stackSem.evaluate (p,s)).2).clock =
          (stackSem.evaluate (p,s)).2.clock - 1 := rfl
        have := ihn (n-1) (by omega) (.Loop p) (stackSem.dec_clock (stackSem.evaluate (p,s)).2) (by omega)
        exact (h2.trans (Gr.of_eq rfl rfl)).trans this
    · exact h2
  case Call ret dest handler _ _ =>
    intro s hs
    rw [stackSem.evaluate.eq_def]
    dsimp only
    split
    · split
      · exact Gr.refl _
      · split
        · exact Gr.refl _
        · split
          · exact Gr.of_eq rfl rfl
          · rename_i q _ _ hz
            rw [fix_ev]
            have hd : (stackSem.dec_clock s).clock = s.clock - 1 := rfl
            have := ihn (n-1) (by omega) q (stackSem.dec_clock s) (by omega)
            have h2 : Gr s (stackSem.evaluate (q,stackSem.dec_clock s)).2 := Gr.trans (Gr.of_eq rfl rfl) this
            split <;> exact h2
    · split
      · exact Gr.refl _
      · split
        · exact Gr.of_eq rfl rfl
        · rename_i q _ hz
          rw [fix_ev]
          generalize hs1 : ({ set_var _ _ s with clock := s.clock - 1 } : stackSem.state α C F) = s1
          have hd : s1.clock = s.clock - 1 := by rw [← hs1]
          have g0 : Gr s s1 := by rw [← hs1]; exact Gr.of_eq rfl rfl
          have h1 := ev_clk q s1
          have h2 := g0.trans (ihn (n-1) (by omega) q s1 (by omega))
          generalize stackSem.evaluate (q,s1) = z at h1 h2
          repeat' split
          all_goals first
            | exact h2
            | exact h2.trans (ihn (n-1) (by omega) _ z.2 (by omega))
  case JumpLower a b dest =>
    intro s hs
    rw [stackSem.evaluate]
    split
    · split
      · split
        · split
          · exact Gr.of_eq rfl rfl
          · rename_i q _ hz
            have hd : (stackSem.dec_clock s).clock = s.clock - 1 := rfl
            have := ihn (n-1) (by omega) q (stackSem.dec_clock s) (by omega)
            have h2 : Gr s (stackSem.evaluate (q,stackSem.dec_clock s)).2 := Gr.trans (Gr.of_eq rfl rfl) this
            dsimp only
            split <;> exact h2
        · exact Gr.refl _
      · exact Gr.refl _
    · exact Gr.refl _
  case RawCall dest =>
    intro s hs
    rw [stackSem.evaluate]
    split
    · exact Gr.refl _
    · split
      · exact Gr.refl _
      · split
        · exact Gr.of_eq rfl rfl
        · rename_i q _ hz
          have hd : (stackSem.dec_clock s).clock = s.clock - 1 := rfl
          have := ihn (n-1) (by omega) q (stackSem.dec_clock s) (by omega)
          have h2 : Gr s (stackSem.evaluate (q,stackSem.dec_clock s)).2 := Gr.trans (Gr.of_eq rfl rfl) this
          dsimp only
          split <;> exact h2
  case Inst i =>
    intro s hs
    rw [stackSem.evaluate]
    split
    · rename_i h; exact Gr.of_eq (inst_gr _ _ _ h).1 (inst_gr _ _ _ h).2
    · exact Gr.refl _
  case Alloc m =>
    intro s hs
    rw [stackSem.evaluate]
    repeat' split
    all_goals first | exact Gr.refl _ | exact alloc_gr _ _
  case StoreConsts a b c =>
    intro s hs
    rw [stackSem.evaluate]
    repeat' split
    all_goals first | exact Gr.refl _ | exact store_const_gr _ _ _
  case ShMemOp op r a =>
    intro s hs
    cases a
    rw [stackSem.evaluate]
    repeat' split
    all_goals first
      | exact Gr.of_eq rfl rfl
      | exact Gr.trans (Gr.of_eq rfl rfl) (sh_mem_gr _ _ _ _)
  case Install =>
    intro s hs
    rw [stackSem.evaluate]
    repeat' split
    all_goals (try dsimp only)
    all_goals (repeat' split)
    all_goals first
      | exact Gr.of_eq rfl rfl
      | exact ⟨⟨_, rfl⟩, fun k v h => by
          show sptree.lookup k (sptree.union _ _) = _
          rw [Aux.lookup_union, h]⟩
  all_goals first
    | trivial
    | (intro s hs
       rw [stackSem.evaluate]
       try dsimp only
       repeat' split
       all_goals exact Gr.of_eq rfl rfl)

theorem ev_gr (p : stackLang.prog) (s : stackSem.state α C F) :
    Gr s (stackSem.evaluate (p,s)).2 := ev_gr_aux _ p s (Nat.le_refl _)

/-! ### adding clock -/

/-- `s` with `k` more ticks. -/
def ack (k : Nat) (s : stackSem.state α C F) : stackSem.state α C F := {s with clock := s.clock + k}

theorem ack_ack (j k : Nat) (s : stackSem.state α C F) : ack k (ack j s) = ack (j+k) s := by
  simp [ack, Nat.add_assoc]

theorem ack_zero (s : stackSem.state α C F) : ack 0 s = s := rfl

theorem sexp_clk (s : stackSem.state α C F) (c : Nat) (e : wordLang.exp) :
    stackSem.word_exp {s with clock := c} e = stackSem.word_exp s e := by
  induction e using wordLang.exp.rec (motive_2 := fun es =>
    es.map (stackSem.word_exp {s with clock := c}) = es.map (stackSem.word_exp s))
  case Const => simp only [stackSem.word_exp]
  case Var => simp only [stackSem.word_exp]; rfl
  case Lookup => simp only [stackSem.word_exp]
  case Load a ih => simp only [stackSem.word_exp, ih]; rfl
  case Op op es ih => simp only [stackSem.word_exp, ih]
  case Shift sh a b iha ihb => simp only [stackSem.word_exp, iha, ihb]
  case nil => rfl
  case cons a l iha ihl => simp only [List.map_cons, iha, ihl]

theorem gv_clk (s : stackSem.state α C F) (c : Nat) (r : Nat) :
    stackSem.get_var r {s with clock := c} = stackSem.get_var r s := rfl
theorem gvs_clk (s : stackSem.state α C F) (c : Nat) : ∀ rs,
    stackSem.get_vars rs {s with clock := c} = stackSem.get_vars rs s
  | [] => rfl
  | r :: rs => by simp only [stackSem.get_vars, gvs_clk s c rs]; rfl
theorem gfv_clk (s : stackSem.state α C F) (c : Nat) (r : Nat) :
    stackSem.get_fp_var r {s with clock := c} = stackSem.get_fp_var r s := rfl
theorem ml_clk (s : stackSem.state α C F) (c : Nat) (w : word α) :
    stackSem.mem_load w {s with clock := c} = stackSem.mem_load w s := rfl

theorem inst_setclk (i : asm.inst) (s : stackSem.state α C F) (c : Nat) :
    stackSem.inst i {s with clock := c} = (stackSem.inst i s).map (fun t => {t with clock := c}) := by
  unfold stackSem.inst
  split
  all_goals (try simp only [stackSem.assign, sexp_clk, gvs_clk, gfv_clk, gv_clk, ml_clk])
  all_goals (try dsimp only)
  all_goals first
    | rfl
    | (by_cases h64 : dimindex α = 64
       · simp only [if_pos h64, Option.map_map]; rfl
       · simp only [if_neg h64, Option.map_map]; rfl)
    | (simp only [Option.map_map]; rfl)
    | (repeat' split
       all_goals first
         | rfl
         | (simp only [Option.map_map]; rfl)
         | contradiction
         | (simp only [stackSem.mem_store]; split <;> rfl)
         | (simp_all; done))
    | (cases stackSem.word_exp s _ <;> simp only [Option.bind_none, Option.bind_some, Option.map_map] <;> rfl)
    | (rename_i d1 d2 d3
       cases stackSem.get_fp_var d2 s <;> cases stackSem.get_fp_var d3 s <;> rfl)
    | (rename_i d1 d2 d3
       cases stackSem.get_fp_var d1 s <;> cases stackSem.get_fp_var d2 s <;> cases stackSem.get_fp_var d3 s <;> rfl)
    | (rename_i d r1 r2
       rcases stackSem.get_var r1 s with _ | _ | _ <;> rcases stackSem.get_var r2 s with _ | _ | _ <;>
         (dsimp only [Option.bind_none, Option.bind_some]; split <;> rfl))

theorem gc_setclk (s : stackSem.state α C F) (c : Nat) :
    stackSem.gc {s with clock := c} = (stackSem.gc s).map (fun t => {t with clock := c}) := by
  unfold stackSem.gc
  dsimp only
  repeat' split
  all_goals first
    | rfl
    | (simp only [Option.map_map]; rfl)

theorem alloc_setclk (w : word α) (s : stackSem.state α C F) (c : Nat) :
    stackSem.alloc w {s with clock := c} =
      ((stackSem.alloc w s).1,{(stackSem.alloc w s).2 with clock := c}) := by
  unfold stackSem.alloc
  have e : stackSem.set_store store_name.AllocSize (word_loc.Word w) {s with clock := c} =
    {stackSem.set_store store_name.AllocSize (word_loc.Word w) s with clock := c} := rfl
  rw [e, gc_setclk]
  cases stackSem.gc (stackSem.set_store store_name.AllocSize (word_loc.Word w) s) with
  | none => rfl
  | some s1 =>
    dsimp only [Option.map_some]
    repeat' split
    all_goals rfl

theorem store_const_setclk {β : Type} (t1 t2 : Nat) (s : stackSem.state α C F) (c : Nat) :
    stackSem.store_const_sem (β := β) t1 t2 {s with clock := c} =
      ((stackSem.store_const_sem (β := β) t1 t2 s).1,{(stackSem.store_const_sem (β := β) t1 t2 s).2 with clock := c}) := by
  unfold stackSem.store_const_sem
  simp only [gv_clk]
  repeat' split
  all_goals first
    | rfl
    | (dsimp only; split <;> rfl)

theorem sh_mem_setclk (op : asm.memop) (r : Nat) (a : word α) (s : stackSem.state α C F) (c : Nat) :
    stackSem.sh_mem_op op r a {s with clock := c} =
      ((stackSem.sh_mem_op op r a s).1,{(stackSem.sh_mem_op op r a s).2 with clock := c}) := by
  cases op
  all_goals simp only [stackSem.sh_mem_op, stackSem.sh_mem_load, stackSem.sh_mem_load_byte,
    stackSem.sh_mem_load16, stackSem.sh_mem_load32, stackSem.sh_mem_store, stackSem.sh_mem_store_byte,
    stackSem.sh_mem_store16, stackSem.sh_mem_store32, gv_clk]
  all_goals (repeat' split)
  all_goals rfl

theorem ev_Loop (p : stackLang.prog) (s : stackSem.state α C F) :
    stackSem.evaluate (.Loop p,s) =
      if stackSem.cont_loop (stackSem.evaluate (p,s)).1 then
        if (stackSem.evaluate (p,s)).2.clock = 0 then (some .TimeOut,stackSem.empty_env (stackSem.evaluate (p,s)).2)
        else stackSem.evaluate (.Loop p,stackSem.dec_clock (stackSem.evaluate (p,s)).2)
      else (stackSem.exit_loop (stackSem.evaluate (p,s)).1,(stackSem.evaluate (p,s)).2) := by
  rw [stackSem.evaluate, fix_ev]

theorem ev_Call_tail (dest : Sum Nat Nat) (h) (s : stackSem.state α C F) :
    stackSem.evaluate (.Call none dest h,s) =
      match stackSem.find_code dest s.regs s.code with
      | none => (some .Error,s)
      | some q => if h.isSome then (some .Error,s) else
          if s.clock=0 then (some .TimeOut,stackSem.empty_env s) else
            if stackSem.bad_fun_return (stackSem.evaluate (q,stackSem.dec_clock s)).1 then
              (some .Error,(stackSem.evaluate (q,stackSem.dec_clock s)).2)
            else stackSem.evaluate (q,stackSem.dec_clock s) := by
  rw [stackSem.evaluate.eq_def]
  simp only [fix_ev]
  rfl

theorem ev_Call_ret (rh : stackLang.prog) (lr l1 l2 : Nat) (dest : Sum Nat Nat) (h) (s : stackSem.state α C F) :
    stackSem.evaluate (.Call (some (rh,lr,l1,l2)) dest h,s) =
      match stackSem.find_code dest (HOL.fdomsub s.regs lr) s.code with
      | none => (some .Error,s)
      | some q => if s.clock=0 then (some .TimeOut,stackSem.empty_env s) else
          let z := stackSem.evaluate (q,stackSem.dec_clock (stackSem.set_var lr (.Loc l1 l2) s))
          match z.1 with
          | some (.Result x) => if x ≠ .Loc l1 l2 then (some .Error,z.2) else stackSem.evaluate (rh,z.2)
          | some (.Exception x) => match h with
              | none => (some (.Exception x),z.2)
              | some (h,hl1,hl2) => if x ≠ .Loc hl1 hl2 then (some .Error,z.2) else stackSem.evaluate (h,z.2)
          | none | some (.Break _) | some (.Continue _) => (some .Error,z.2)
          | r => (r,z.2) := by
  rw [stackSem.evaluate.eq_def]
  simp only [fix_ev]
  rfl

/-- Overwrite the clock of a result. -/
def cl (k : Nat) (z : Option (stackSem.result α) × stackSem.state α C F) :
    Option (stackSem.result α) × stackSem.state α C F := (z.1,{z.2 with clock := k})

theorem install_setclk (a b c d e : Nat) (g) (s : stackSem.state α C F) (k : Nat) :
    stackSem.evaluate (.Install a b c d e g,{s with clock := k}) =
      cl k (stackSem.evaluate (.Install a b c d e g,s)) := by
  rw [stackSem.evaluate, stackSem.evaluate]
  simp only [gv_clk]
  cases code_buffer_install (stackSem.get_var a s) (stackSem.get_var b s) (stackSem.get_var c s)
    (wordSem.mem_load_byte_aux s.memory s.mdomain (s.be = true)) s.code_buffer with
  | none => rfl
  | some x =>
    try dsimp only
    split
    · rcases ho : s.compile_oracle 0 with ⟨cfg, progs, bm⟩
      try dsimp only
      split
      · rfl
      · split
        · split <;> rfl
        · rfl
    · rfl

theorem ev_ack_aux (k : Nat) : ∀ (n : Nat) (p : stackLang.prog) (s : stackSem.state α C F), s.clock ≤ n →
    (stackSem.evaluate (p,s)).1 ≠ some .TimeOut →
    stackSem.evaluate (p,ack k s) = ((stackSem.evaluate (p,s)).1, ack k (stackSem.evaluate (p,s)).2) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
  have dk : ∀ s : stackSem.state α C F, s.clock ≠ 0 → stackSem.dec_clock (ack k s) = ack k (stackSem.dec_clock s) := by
    intro s h
    have : s.clock + k - 1 = s.clock - 1 + k := by omega
    simp only [stackSem.dec_clock, ack, this]
  have ck : ∀ s : stackSem.state α C F, s.clock ≠ 0 → (ack k s).clock ≠ 0 := by
    intro s h; show s.clock + k ≠ 0; omega
  intro p
  induction p using stackLang.prog.rec
    (motive_2 := fun _ => True) (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (motive_5 := fun _ => True)
  case Seq p q ihp ihq =>
    intro s hs
    have h1 := ev_clk p s
    have h2 := ihp s hs
    rw [ev_Seq, ev_Seq p q (ack k s)]
    rcases h : stackSem.evaluate (p,s) with ⟨_ | r, t⟩
    · rw [h] at h1 h2
      rw [h2 (by simp)]
      simp only [if_true]
      exact ihq t (by simp only at h1; omega)
    · rw [h] at h2
      intro hr
      rw [h2 (by simpa using hr)]
      simp
  case If c r ri p q ihp ihq =>
    intro s hs
    rw [stackSem.evaluate, stackSem.evaluate]
    have e1 : ∀ r, stackSem.get_var r (ack k s) = stackSem.get_var r s := fun _ => rfl
    have e2 : ∀ r, stackSem.get_var_imm r (ack k s) = stackSem.get_var_imm r s := fun r => by cases r <;> rfl
    simp only [e1, e2]
    repeat' split
    all_goals first | (intro _; rfl) | exact ihp s hs | exact ihq s hs
  case Loop p ihp =>
    intro s hs
    have h1 := ev_clk p s
    have h2 := ihp s hs
    rw [ev_Loop, ev_Loop p (ack k s)]
    rcases h : stackSem.evaluate (p,s) with ⟨r, t⟩
    rw [h] at h1 h2
    dsimp only at h1 h2 ⊢
    by_cases hc : stackSem.cont_loop r
    · rw [h2 (by rintro rfl; exact hc)]
      dsimp only
      rw [if_pos hc, if_pos hc]
      by_cases hz : t.clock = 0
      · rw [if_pos hz]; intro h; exact absurd rfl h
      · rw [if_neg hz, if_neg (ck t hz), dk t hz]
        have hd : (stackSem.dec_clock t).clock = t.clock - 1 := rfl
        exact ihn (n-1) (by omega) (.Loop p) _ (by omega)
    · rw [if_neg hc]
      intro hr
      rw [h2 (by rintro rfl; exact hr rfl)]
      dsimp only
      rw [if_neg hc]
  case Call ret dest handler _ _ =>
    intro s hs
    cases ret with
    | none =>
      rw [ev_Call_tail, ev_Call_tail _ _ (ack k s)]
      show _ → (match stackSem.find_code dest s.regs s.code with | none => _ | some q => _) = _
      split
      · intro _; rfl
      · rename_i q _
        split
        · intro _; rfl
        · by_cases hz : s.clock = 0
          · rw [if_pos hz]; intro h; exact absurd rfl h
          · rw [if_neg hz, if_neg (ck s hz), dk s hz]
            have hd : (stackSem.dec_clock s).clock = s.clock - 1 := rfl
            have h2 := ihn (n-1) (by omega) q (stackSem.dec_clock s) (by omega)
            generalize stackSem.evaluate (q,stackSem.dec_clock s) = z at h2 ⊢
            by_cases hb : stackSem.bad_fun_return z.1
            · rw [h2 (by intro e; rw [e] at hb; exact hb)]
              rw [if_pos hb, if_pos hb]; intro _; rfl
            · rw [if_neg hb]
              intro hr
              rw [h2 hr, if_neg hb]
    | some x =>
      obtain ⟨rh, lr, l1, l2⟩ := x
      rw [ev_Call_ret, ev_Call_ret _ _ _ _ _ _ (ack k s)]
      show _ → (match stackSem.find_code dest (HOL.fdomsub s.regs lr) s.code with | none => _ | some q => _) = _
      split
      · intro _; rfl
      · rename_i q _
        by_cases hz : s.clock = 0
        · rw [if_pos hz]; intro h; exact absurd rfl h
        · rw [if_neg hz, if_neg (ck s hz)]
          have e : stackSem.set_var lr (.Loc l1 l2) (ack k s) = ack k (stackSem.set_var lr (.Loc l1 l2) s) := rfl
          rw [e, dk (stackSem.set_var lr (.Loc l1 l2) s) hz]
          generalize hs1 : stackSem.dec_clock (stackSem.set_var lr (.Loc l1 l2) s) = s1
          have hd : s1.clock = s.clock - 1 := by rw [← hs1]; rfl
          have h2 := ihn (n-1) (by omega) q s1 (by omega)
          have h1 := ev_clk q s1
          generalize stackSem.evaluate (q,s1) = z at h2 h1 ⊢
          obtain ⟨r, t⟩ := z
          dsimp only at h1 h2 ⊢
          rcases r with _ | x | x | x | x | x | _ | x | _
          · rw [h2 (by simp)]; intro _; rfl
          · rw [h2 (by simp)]
            dsimp only
            split
            · intro _; rfl
            · exact ihn (n-1) (by omega) rh t (by omega)
          · rw [h2 (by simp)]
            dsimp only
            split
            · intro _; rfl
            · split
              · intro _; rfl
              · exact ihn (n-1) (by omega) _ t (by omega)
          · rw [h2 (by simp)]; intro _; rfl
          · rw [h2 (by simp)]; intro _; rfl
          · rw [h2 (by simp)]; intro _; rfl
          · intro h; exact absurd rfl h
          · rw [h2 (by simp)]; intro _; rfl
          · rw [h2 (by simp)]; intro _; rfl
  case JumpLower a b dest =>
    intro s hs
    rw [stackSem.evaluate, stackSem.evaluate]
    have e1 : ∀ r, stackSem.get_var r (ack k s) = stackSem.get_var r s := fun _ => rfl
    simp only [e1]
    split
    · split
      · have e2 : stackSem.find_code (.inl dest) (ack k s).regs (ack k s).code =
          stackSem.find_code (.inl dest) s.regs s.code := rfl
        rw [e2]
        split
        · rename_i q _
          by_cases hz : s.clock = 0
          · rw [if_pos hz]; intro h; exact absurd rfl h
          · rw [if_neg hz, if_neg (ck s hz), dk s hz]
            have hd : (stackSem.dec_clock s).clock = s.clock - 1 := rfl
            have h2 := ihn (n-1) (by omega) q (stackSem.dec_clock s) (by omega)
            generalize stackSem.evaluate (q,stackSem.dec_clock s) = z at h2 ⊢
            try dsimp only
            by_cases hb : stackSem.bad_fun_return z.1
            · rw [h2 (by intro e; rw [e] at hb; exact hb)]
              rw [if_pos hb, if_pos hb]; intro _; rfl
            · rw [if_neg hb]
              intro hr
              rw [h2 hr, if_neg hb]
        · intro _; rfl
      · intro _; rfl
    · intro _; rfl
  case RawCall dest =>
    intro s hs
    rw [stackSem.evaluate, stackSem.evaluate]
    have e2 : sptree.lookup dest (ack k s).code = sptree.lookup dest s.code := rfl
    rw [e2]
    split
    · intro _; rfl
    · split
      · intro _; rfl
      · rename_i q _
        by_cases hz : s.clock = 0
        · rw [if_pos hz]; intro h; exact absurd rfl h
        · rw [if_neg hz, if_neg (ck s hz), dk s hz]
          have hd : (stackSem.dec_clock s).clock = s.clock - 1 := rfl
          have h2 := ihn (n-1) (by omega) q (stackSem.dec_clock s) (by omega)
          generalize stackSem.evaluate (q,stackSem.dec_clock s) = z at h2 ⊢
          dsimp only
          by_cases hb : stackSem.bad_fun_return z.1
          · rw [h2 (by intro e; rw [e] at hb; exact hb)]
            rw [if_pos hb, if_pos hb]; intro _; rfl
          · rw [if_neg hb]
            intro hr
            rw [h2 hr, if_neg hb]
  case Inst i =>
    intro s hs _
    rw [stackSem.evaluate, stackSem.evaluate, show stackSem.inst i (ack k s) = _ from inst_setclk i s _]
    cases h : stackSem.inst i s with
    | none => rfl
    | some t => simp only [Option.map_some, ack, inst_clk _ _ _ h]
  case Alloc m =>
    intro s hs _
    rw [stackSem.evaluate, stackSem.evaluate]
    have e1 : stackSem.get_var m (ack k s) = stackSem.get_var m s := rfl
    have e2 : (ack k s).use_alloc = s.use_alloc := rfl
    rw [e1, e2]
    by_cases hu : s.use_alloc = true
    · rw [if_neg (not_not_intro hu), if_neg (not_not_intro hu)]
      rcases stackSem.get_var m s with _ | w | _
      · rfl
      · dsimp only
        rw [show stackSem.alloc _ (ack k s) = _ from alloc_setclk _ s _]
        simp only [ack, alloc_clk]
      · rfl
    · rw [if_pos hu, if_pos hu]
  case StoreConsts a b c =>
    intro s hs _
    rw [stackSem.evaluate, stackSem.evaluate]
    show (if ¬ s.use_store = true ∨ (¬ s.use_alloc = true ∧ c.isSome = true) ∨ ¬ stackSem.check_store_consts_opt a b c s.code then _ else _) = _
    split
    · rfl
    · rw [show stackSem.store_const_sem a b (ack k s) = _ from store_const_setclk _ _ s _]
      simp only [ack, store_const_clk]
  case ShMemOp op r a =>
    intro s hs
    cases a
    rw [stackSem.evaluate, stackSem.evaluate, show stackSem.word_exp (ack k s) _ = _ from sexp_clk s _ _]
    split
    · by_cases hz : s.clock = 0
      · rw [if_pos hz]; intro h; exact absurd rfl h
      · rw [if_neg hz, if_neg (ck s hz), dk s hz]
        intro _
        rw [show stackSem.sh_mem_op _ _ _ (ack k _) = _ from sh_mem_setclk _ _ _ _ _]
        simp only [ack, sh_mem_clk]
    · intro _; rfl
  case Install =>
    intro s hs _
    rename_i a b c d e g _
    have h1 := install_setclk a b c d e g s (s.clock + k)
    have h2 := install_setclk a b c d e g s s.clock
    have h3 : (stackSem.evaluate (.Install a b c d e g,s)).2.clock = s.clock := by
      have := congrArg (fun z => z.2.clock) h2
      exact this
    refine Eq.trans h1 ?_
    simp only [cl, ack, h3]
  case Tick =>
    intro s hs
    rw [stackSem.evaluate, stackSem.evaluate]
    by_cases hz : s.clock = 0
    · rw [if_pos hz]; intro h; exact absurd rfl h
    · rw [if_neg hz, if_neg (ck s hz), dk s hz]; intro _; rfl
  all_goals first
    | trivial
    | (intro s hs _
       rw [stackSem.evaluate, stackSem.evaluate]
       try simp only [ack, gv_clk, sexp_clk]
       repeat' split
       all_goals rfl)

theorem ev_ack {p : stackLang.prog} {s t : stackSem.state α C F} {r} (h : stackSem.evaluate (p,s) = (r,t))
    (hr : r ≠ some .TimeOut) (k : Nat) : stackSem.evaluate (p,ack k s) = (r,ack k t) := by
  have := ev_ack_aux k _ p s (Nat.le_refl _) (by rw [h]; exact hr)
  rw [this, h]

end Aux.M13PartM
