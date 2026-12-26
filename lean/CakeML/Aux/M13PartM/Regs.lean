/-
  Registers and stack slots under `state_rel`.
-/
import CakeML.Aux.M13PartM.Rel
import CakeML.Aux.M13PartM.StackEval

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

theorem even_mod {n : Nat} : EVEN n ↔ n % 2 = 0 := Aux.EVEN_iff n

theorem EL_get {β : Type} [Nonempty β] {l : List β} {n : Nat} {x : β} (h : l[n]? = some x) : EL n l = x := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  rw [Aux.EL_eq n l h1]; exact h2

theorem get_EL {β : Type} [Nonempty β] {l : List β} {n : Nat} (h : n < l.length) : l[n]? = some (EL n l) := by
  rw [Aux.EL_eq n l h, List.getElem?_eq_getElem h]

theorem EL_drop {β : Type} [Nonempty β] {l : List β} {n m : Nat} (h : n + m < l.length) :
    EL m (l.drop n) = EL (n+m) l := by
  apply EL_get; rw [List.getElem?_drop, get_EL h]

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s : wordSem.state α (Nat × C) F} {t : stackSem.state α C F}

/-- What the short register/stack programs keep. -/
structure Fr (t t' : stackSem.state α C F) : Prop where
  len : t'.stack.length = t.stack.length
  space : t'.stack_space = t.stack_space
  clock : t'.clock = t.clock
  bitmaps : t'.bitmaps = t.bitmaps
  code : t'.code = t.code
  ffi : t'.ffi = t.ffi

theorem Fr.refl (t : stackSem.state α C F) : Fr t t := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem Fr.trans {a b c : stackSem.state α C F} (h1 : Fr a b) (h2 : Fr b c) : Fr a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2, h2.3.trans h1.3, h2.4.trans h1.4, h2.5.trans h1.5, h2.6.trans h1.6⟩
theorem Fr.set (r : Nat) (x) (t : stackSem.state α C F) : Fr t (stackSem.set_var r x t) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sget_set (r : Nat) (x) (t : stackSem.state α C F) :
    stackSem.get_var r (stackSem.set_var r x t) = some x := by
  simp [stackSem.get_var, stackSem.set_var, HOL.FLOOKUP, Aux.look_FUPDATE]

theorem sget_set_ne {r r' : Nat} (x) (t : stackSem.state α C F) (h : r' ≠ r) :
    stackSem.get_var r' (stackSem.set_var r x t) = stackSem.get_var r' t := by
  simp [stackSem.get_var, stackSem.set_var, HOL.FLOOKUP, Aux.look_FUPDATE, h]

theorem look_upd {β γ : Type} (m : HOL.fmap β γ) (r r' : β) (x : γ) :
    HOL.FLOOKUP (HOL.FUPDATE m (r,x)) r' = if r' = r then some x else HOL.FLOOKUP m r' := by
  simp [HOL.FLOOKUP, Aux.look_FUPDATE]

/-- Changing registers that no local variable lives in. -/
theorem SRel.setHi (h : SRel ac k f f' s t lens extra) {r : Nat} (hr : k ≤ r) (x) :
    SRel ac k f f' s (stackSem.set_var r x t) lens extra :=
  { h with
    locals := by
      intro n v hv
      obtain ⟨h1, h2⟩ := h.locals n v hv
      refine ⟨h1, ?_⟩
      split at h2
      · rename_i hn
        rw [if_pos hn]
        show HOL.FLOOKUP (HOL.FUPDATE t.regs (r,x)) (n/2) = _
        rw [look_upd, if_neg (by omega)]; exact h2
      · rename_i hn
        rw [if_neg hn]; exact h2 }

theorem SRel.getLo (h : SRel ac k f f' s t lens extra) {r : Nat} {c} (hv : wordSem.get_var r s = some c)
    (hr : r / 2 < k) : stackSem.get_var (r/2) t = some c := by
  have := (h.locals r c hv).2
  rwa [if_pos hr] at this

theorem SRel.getHi (h : SRel ac k f f' s t lens 0) {r : Nat} {c} (hv : wordSem.get_var r s = some c)
    (hr : ¬ r / 2 < k) : t.stack_space + (f-1-(r/2-k)) < t.stack.length ∧
      t.stack[t.stack_space + (f-1-(r/2-k))]? = some c := by
  have h2 := (h.locals r c hv).2
  rw [if_neg hr] at h2
  have h3 := h2.1
  unfold misc.LLOOKUP at h3
  rw [Aux.oEL_eq, List.getElem?_take] at h3
  split at h3
  · rw [List.getElem?_drop] at h3
    refine ⟨?_, h3⟩
    exact (List.getElem?_eq_some_iff.1 h3).1
  · simp at h3

theorem slot_lt (h : SRel ac k f f' s t lens extra) {r : Nat} (hr : r < 2*f'+2*k) (hk : ¬ r/2 < k) :
    t.stack_space + (f-1-(r/2-k)) < t.stack.length := by
  have h1 := h.sp
  have h2 := h.ff
  split at h2 <;> omega

theorem wf_set {r : Nat} {c} (h : sptree.wf s.locals) : sptree.wf (wordSem.set_var r c s).locals :=
  M3PartA.wf_insert _ _ _ h

/-- Storing a variable in a register. -/
theorem SRel.setLo (h : SRel ac k f f' s t lens extra) {r : Nat} (c) (he : EVEN r) (hr : r/2 < k) :
    SRel ac k f f' (wordSem.set_var r c s) (stackSem.set_var (r/2) c t) lens extra :=
  { h with
    wf := wf_set h.wf
    locals := by
      intro n v hv
      have hv : sptree.lookup n (sptree.insert r c s.locals) = some v := hv
      rw [Aux.lookup_insert] at hv
      show _ ∧ (if n/2 < k then HOL.FLOOKUP (HOL.FUPDATE t.regs (r/2,c)) (n/2) = _ else _)
      rw [look_upd]
      split at hv
      · rename_i hn; cases hv; subst hn
        exact ⟨he, by rw [if_pos hr, if_pos rfl]⟩
      · rename_i hn
        obtain ⟨h1, h2⟩ := h.locals n v hv
        have e1 := even_mod.1 h1
        have e2 := even_mod.1 he
        rw [if_neg (show ¬ n/2 = r/2 by omega)]
        exact ⟨h1, h2⟩ }

/-- Changing only the current stack frame. -/
theorem SRel.setFrame (h : SRel ac k f f' s t lens 0) {st : List (word_loc α)} {s' : wordSem.state α (Nat × C) F} {l}
    (hs : s' = {s with locals := l}) (hwf : sptree.wf l)
    (hl : st.length = t.stack.length) (hd : (st.drop t.stack_space).drop f = (t.stack.drop t.stack_space).drop f)
    (hloc : LocalsRel k f f' t.regs ((st.drop t.stack_space).take f) l) :
    SRel ac k f f' s' {t with stack := st} lens 0 := by
  subst hs
  refine { h with wf := hwf, sp := ?_, slen := ?_, size := ?_, stack := ?_, locals := hloc }
  · simpa only [hl] using h.sp
  · simpa only [hl] using h.slen
  · have := h.size
    unfold stack_size_rel at this ⊢
    simpa only [hl] using this
  · have := h.stack
    simp only [Nat.add_zero] at this ⊢
    rw [hd, hl]; exact this

theorem SRel.setHiSlot (h : SRel ac k f f' s t lens 0) {r : Nat} (c) (he : EVEN r) (hr : ¬ r/2 < k)
    (hf : r < 2*f'+2*k) :
    SRel ac k f f' (wordSem.set_var r c s)
      {t with stack := t.stack.set (t.stack_space + (f-1-(r/2-k))) c} lens 0 := by
  have hff := h.ff
  have hf0 : f = f' + 1 := by split at hff <;> omega
  refine h.setFrame (l := sptree.insert r c s.locals) rfl (M3PartA.wf_insert _ _ _ h.wf) (by simp) ?_ ?_
  · rw [List.drop_drop, List.drop_drop, List.drop_set_of_lt (by omega)]
  · intro n v hv
    rw [Aux.lookup_insert] at hv
    unfold misc.LLOOKUP
    rw [Aux.oEL_eq, List.getElem?_take, if_pos (show f-1-(n/2-k) < f by omega), List.getElem?_drop]
    split at hv
    · rename_i hn; cases hv; subst hn
      refine ⟨he, ?_⟩
      rw [if_neg hr]
      refine ⟨?_, by omega⟩
      rw [List.getElem?_set_self (slot_lt h hf hr)]
    · rename_i hn
      obtain ⟨h1, h2⟩ := h.locals n v hv
      refine ⟨h1, ?_⟩
      have e1 := even_mod.1 h1
      have e2 := even_mod.1 he
      by_cases hk : n/2 < k
      · rw [if_pos hk] at h2 ⊢; exact h2
      · rw [if_neg hk] at h2 ⊢
        refine ⟨?_, h2.2⟩
        rw [List.getElem?_set_ne (by omega)]
        exact (h.getHi hv hk).2

/-! ### loading -/

theorem load1 (h : SRel ac k f f' s t lens 0) {r : Nat} {c} (hv : wordSem.get_var r s = some c) :
    ∃ t', (∀ p, stackSem.evaluate (wStackLoad (wReg1 r (k,f,f')).1 p,t) = stackSem.evaluate (p,t')) ∧
      SRel ac k f f' s t' lens 0 ∧ Fr t t' ∧
      (∀ r, r ≠ k → stackSem.get_var r t' = stackSem.get_var r t) ∧
      (wReg1 r (k,f,f')).2 ≠ k+1 ∧ stackSem.get_var (wReg1 r (k,f,f')).2 t' = some c := by
  unfold wReg1
  dsimp only
  by_cases hr : r/2 < k
  · rw [if_pos hr]
    exact ⟨t, fun p => rfl, h, .refl _, fun _ _ => rfl, by dsimp only; omega, h.getLo hv hr⟩
  · rw [if_neg hr]
    obtain ⟨h1, h2⟩ := h.getHi hv hr
    refine ⟨stackSem.set_var k c t, fun p => ?_, h.setHi (Nat.le_refl _) c, .set _ _ _,
      fun r hr => sget_set_ne _ _ hr, by dsimp only; omega, sget_set _ _ _⟩
    show stackSem.evaluate (.Seq (.StackLoad k _) p,t) = _
    rw [ev_Seq_none (ev_StackLoad h.use_stack h1), EL_get h2]

theorem load2 (h : SRel ac k f f' s t lens 0) {r : Nat} {c} (hv : wordSem.get_var r s = some c) :
    ∃ t', (∀ p, stackSem.evaluate (wStackLoad (wReg2 r (k,f,f')).1 p,t) = stackSem.evaluate (p,t')) ∧
      SRel ac k f f' s t' lens 0 ∧ Fr t t' ∧
      (∀ r, r ≠ k+1 → stackSem.get_var r t' = stackSem.get_var r t) ∧
      stackSem.get_var (wReg2 r (k,f,f')).2 t' = some c := by
  unfold wReg2
  dsimp only
  by_cases hr : r/2 < k
  · rw [if_pos hr]
    exact ⟨t, fun p => rfl, h, .refl _, fun _ _ => rfl, h.getLo hv hr⟩
  · rw [if_neg hr]
    obtain ⟨h1, h2⟩ := h.getHi hv hr
    refine ⟨stackSem.set_var (k+1) c t, fun p => ?_, h.setHi (Nat.le_succ _) c, .set _ _ _,
      fun r hr => sget_set_ne _ _ hr, sget_set _ _ _⟩
    show stackSem.evaluate (.Seq (.StackLoad (k+1) _) p,t) = _
    rw [ev_Seq_none (ev_StackLoad h.use_stack h1), EL_get h2]

theorem wStackLoad_append : ∀ (l l' : List (Nat × Nat)) p,
    wStackLoad (l ++ l') p = wStackLoad l (wStackLoad l' p)
  | [], _, _ => rfl
  | (r,i) :: l, l', p => congrArg (stackLang.Seq (.StackLoad r i)) (wStackLoad_append l l' p)

theorem load12 (h : SRel ac k f f' s t lens 0) {r1 r2 : Nat} {c1 c2} (hv1 : wordSem.get_var r1 s = some c1)
    (hv2 : wordSem.get_var r2 s = some c2) :
    ∃ t', (∀ p, stackSem.evaluate (wStackLoad ((wReg1 r1 (k,f,f')).1 ++ (wReg2 r2 (k,f,f')).1) p,t) =
        stackSem.evaluate (p,t')) ∧
      SRel ac k f f' s t' lens 0 ∧ Fr t t' ∧
      (∀ r, r ≠ k → r ≠ k+1 → stackSem.get_var r t' = stackSem.get_var r t) ∧
      stackSem.get_var (wReg1 r1 (k,f,f')).2 t' = some c1 ∧
      stackSem.get_var (wReg2 r2 (k,f,f')).2 t' = some c2 := by
  obtain ⟨t1, e1, s1, f1, o1, n1, g1⟩ := load1 h hv1
  obtain ⟨t2, e2, s2, f2, o2, g2⟩ := load2 s1 hv2
  refine ⟨t2, fun p => ?_, s2, f1.trans f2, fun r h1 h2 => (o2 r h2).trans (o1 r h1), ?_, g2⟩
  · rw [wStackLoad_append, e1, e2]
  · rw [o2 _ n1]; exact g1

/-! ### storing -/

theorem ev_store_set {t : stackSem.state α C F} {r n : Nat} {x : word_loc α} (hu : t.use_stack = true)
    (h : t.stack_space + n < t.stack.length) :
    stackSem.evaluate (.StackStore r n,stackSem.set_var r x t) =
      (none,stackSem.set_var r x {t with stack := t.stack.set (t.stack_space+n) x}) :=
  ev_StackStore (s := stackSem.set_var r x t) hu h (sget_set _ _ _)

theorem store1 (h : SRel ac k f f' s t lens 0) {r : Nat} (c) (he : EVEN r) (hf : r < 2*f'+2*k) :
    ∃ t', stackSem.evaluate (wStackStore (wReg1 r (k,f,f')).1 .Skip,
        stackSem.set_var (wReg1 r (k,f,f')).2 c t) = (none,stackSem.set_var (wReg1 r (k,f,f')).2 c t') ∧
      SRel ac k f f' (wordSem.set_var r c s) (stackSem.set_var (wReg1 r (k,f,f')).2 c t') lens 0 ∧ Fr t t' := by
  unfold wReg1
  dsimp only
  by_cases hr : r/2 < k
  · rw [if_pos hr]
    exact ⟨t, ev_Skip _, h.setLo c he hr, .refl _⟩
  · rw [if_neg hr]
    refine ⟨{t with stack := t.stack.set (t.stack_space + (f-1-(r/2-k))) c}, ?_, ?_,
      ⟨by simp, rfl, rfl, rfl, rfl, rfl⟩⟩
    · show stackSem.evaluate (.Seq .Skip (.StackStore k _),_) = _
      rw [ev_Skip_Seq]; exact ev_store_set h.use_stack (slot_lt h hf hr)
    · exact (h.setHiSlot c he hr hf).setHi (Nat.le_refl _) c

theorem store2 (h : SRel ac k f f' s t lens 0) {r : Nat} (c) (he : EVEN r) (hf : r < 2*f'+2*k) :
    ∃ t', stackSem.evaluate (wStackStore (wReg2 r (k,f,f')).1 .Skip,
        stackSem.set_var (wReg2 r (k,f,f')).2 c t) = (none,stackSem.set_var (wReg2 r (k,f,f')).2 c t') ∧
      SRel ac k f f' (wordSem.set_var r c s) (stackSem.set_var (wReg2 r (k,f,f')).2 c t') lens 0 ∧ Fr t t' := by
  unfold wReg2
  dsimp only
  by_cases hr : r/2 < k
  · rw [if_pos hr]
    exact ⟨t, ev_Skip _, h.setLo c he hr, .refl _⟩
  · rw [if_neg hr]
    refine ⟨{t with stack := t.stack.set (t.stack_space + (f-1-(r/2-k))) c}, ?_, ?_,
      ⟨by simp, rfl, rfl, rfl, rfl, rfl⟩⟩
    · show stackSem.evaluate (.Seq .Skip (.StackStore (k+1) _),_) = _
      rw [ev_Skip_Seq]; exact ev_store_set h.use_stack (slot_lt h hf hr)
    · exact (h.setHiSlot c he hr hf).setHi (Nat.le_succ _) c

theorem sset_same (r : Nat) (x y) (t : stackSem.state α C F) :
    stackSem.set_var r x (stackSem.set_var r y t) = stackSem.set_var r x t := by
  unfold stackSem.set_var
  have : HOL.FUPDATE (HOL.FUPDATE t.regs (r,y)) (r,x) = HOL.FUPDATE t.regs (r,x) := by
    apply Aux.fmap_ext; intro z; simp only [Aux.look_FUPDATE]; split <;> rfl
  dsimp only
  rw [this]

theorem sset_comm {r r' : Nat} (x y) (t : stackSem.state α C F) (h : r ≠ r') :
    stackSem.set_var r x (stackSem.set_var r' y t) = stackSem.set_var r' y (stackSem.set_var r x t) := by
  unfold stackSem.set_var
  have : HOL.FUPDATE (HOL.FUPDATE t.regs (r',y)) (r,x) = HOL.FUPDATE (HOL.FUPDATE t.regs (r,x)) (r',y) := by
    apply Aux.fmap_ext; intro z; simp only [Aux.look_FUPDATE]
    by_cases h1 : z = r <;> by_cases h2 : z = r' <;> simp_all
  dsimp only
  rw [this]

theorem store10 (h : SRel ac k f f' s t lens 0) {r : Nat} (c c1) (he : EVEN r) (hf : r < 2*f'+2*k) :
    ∃ t', stackSem.evaluate (wStackStore (wReg1 r (k,f,f')).1 .Skip,
        stackSem.set_var 0 c1 (stackSem.set_var (wReg1 r (k,f,f')).2 c t)) = (none,t') ∧
      SRel ac k f f' (wordSem.set_var 0 c1 (wordSem.set_var r c s)) t' lens 0 ∧ Fr t t' := by
  have hk := h.k4
  have e0 : EVEN 0 := even_mod.2 rfl
  unfold wReg1
  dsimp only
  by_cases hr : r/2 < k
  · rw [if_pos hr]
    exact ⟨_, ev_Skip _, (h.setLo c he hr).setLo (r := 0) c1 e0 (by omega), ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · rw [if_neg hr]
    refine ⟨stackSem.set_var 0 c1 (stackSem.set_var k c
      {t with stack := t.stack.set (t.stack_space + (f-1-(r/2-k))) c}), ?_, ?_,
      ⟨by simp [stackSem.set_var], rfl, rfl, rfl, rfl, rfl⟩⟩
    · show stackSem.evaluate (.Seq .Skip (.StackStore k _),_) = _
      rw [ev_Skip_Seq]
      exact ev_StackStore (s := stackSem.set_var 0 c1 (stackSem.set_var k c t)) h.use_stack (slot_lt h hf hr)
        (by rw [sget_set_ne _ _ (by omega)]; exact sget_set _ _ _)
    · exact ((h.setHiSlot c he hr hf).setHi (Nat.le_refl _) c).setLo (r := 0) c1 e0 (by omega)

/-- Result of `wRegWrite1`. -/
theorem write1 {t0 : stackSem.state α C F} {g : Nat → stackLang.prog} {r : Nat} {c}
    (hg : stackSem.evaluate (g (wReg1 r (k,f,f')).2,t0) = (none,stackSem.set_var (wReg1 r (k,f,f')).2 c t))
    (h : SRel ac k f f' s t lens 0) (he : EVEN r) (hf : r < 2*f'+2*k) :
    ∃ t', stackSem.evaluate (wRegWrite1 g r (k,f,f'),t0) = (none,t') ∧
      SRel ac k f f' (wordSem.set_var r c s) t' lens 0 ∧ Fr t t' := by
  obtain ⟨t', h1, h2, h3⟩ := store1 h c he hf
  exact ⟨_, by rw [ev_wRegWrite1_seq, ev_Seq_none hg, h1], h2, h3.trans (.set _ _ _)⟩

theorem write2 {t0 : stackSem.state α C F} {g : Nat → stackLang.prog} {r : Nat} {c}
    (hg : stackSem.evaluate (g (wReg2 r (k,f,f')).2,t0) = (none,stackSem.set_var (wReg2 r (k,f,f')).2 c t))
    (h : SRel ac k f f' s t lens 0) (he : EVEN r) (hf : r < 2*f'+2*k) :
    ∃ t', stackSem.evaluate (wRegWrite2 g r (k,f,f'),t0) = (none,t') ∧
      SRel ac k f f' (wordSem.set_var r c s) t' lens 0 ∧ Fr t t' := by
  obtain ⟨t', h1, h2, h3⟩ := store2 h c he hf
  exact ⟨_, by rw [ev_wRegWrite2_seq, ev_Seq_none hg, h1], h2, h3.trans (.set _ _ _)⟩

theorem write10 {t0 : stackSem.state α C F} {g : Nat → stackLang.prog} {r : Nat} {c c1}
    (hg : stackSem.evaluate (g (wReg1 r (k,f,f')).2,t0) =
      (none,stackSem.set_var 0 c1 (stackSem.set_var (wReg1 r (k,f,f')).2 c t)))
    (h : SRel ac k f f' s t lens 0) (he : EVEN r) (hf : r < 2*f'+2*k) :
    ∃ t', stackSem.evaluate (wRegWrite1 g r (k,f,f'),t0) = (none,t') ∧
      SRel ac k f f' (wordSem.set_var 0 c1 (wordSem.set_var r c s)) t' lens 0 ∧ Fr t t' := by
  obtain ⟨t', h1, h2, h3⟩ := store10 h c c1 he hf
  exact ⟨_, by rw [ev_wRegWrite1_seq, ev_Seq_none hg, h1], h2, h3⟩

/-! ### expressions `Var + Const` -/

theorem wexp_add {r : Nat} {c : Int} {w : word_loc α} (h : wordSem.word_exp s (.Op .Add [.Var r,.Const c]) = some w) :
    ∃ x, wordSem.get_var r s = some (.Word x) ∧ w = .Word (x + i2w c) := by
  rcases hv : wordSem.get_var r s with _ | (x | ⟨a,b⟩)
  · simp [wordSem.word_exp, wordSem.the_words, hv] at h
  · refine ⟨x, rfl, ?_⟩
    simpa [wordSem.word_exp, wordSem.the_words, wordSem.word_op, hv, eq_comm] using h
  · simp [wordSem.word_exp, wordSem.the_words, hv] at h

theorem sexp_add {r : Nat} {c : Int} {x : word α} (h : stackSem.get_var r t = some (.Word x)) :
    stackSem.word_exp t (.Op .Add [.Var r,.Const c]) = some (x + i2w c) := by
  simp [stackSem.word_exp, wordSem.word_op, h]

theorem sexp_add_congr {t' : stackSem.state α C F} {r : Nat} {c : Int}
    (h : stackSem.get_var r t' = stackSem.get_var r t) :
    stackSem.word_exp t' (.Op .Add [.Var r,.Const c]) = stackSem.word_exp t (.Op .Add [.Var r,.Const c]) := by
  simp [stackSem.word_exp, h]

/-! ### the theorems -/

theorem evaluate_wStackLoad_wReg1 {r x r' c} :
    wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧ wordSem.get_var r s = some c ∧ state_rel ac k f f' s t lens 0 →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (wStackLoad x stackLang.Skip,t) = (none,t') ∧ t.clock = t'.clock ∧
      state_rel ac k f f' s t' lens 0 ∧ t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space ∧
      t'.bitmaps = t.bitmaps ∧ (∀ r, r ≠ k → stackSem.get_var r t' = stackSem.get_var r t) ∧
      r' ≠ k+1 ∧ stackSem.get_var r' t' = some c := by
  rintro ⟨hx, _, hv, h⟩
  obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := load1 (srel_iff.1 h) hv
  rw [hx] at h1 h5 h6
  exact ⟨t', by rw [h1, ev_Skip], h3.clock.symm, srel_iff.2 h2, h3.len, h3.space, h3.bitmaps, h4, h5, h6⟩

theorem evaluate_wStackLoad_wReg1_with_const {r x r' c w} :
    wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧
      wordSem.word_exp s (.Op .Add [.Var r,.Const c]) = some (.Word w) ∧ state_rel ac k f f' s t lens 0 →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (wStackLoad x stackLang.Skip,t) = (none,t') ∧ t.clock = t'.clock ∧
      state_rel ac k f f' s t' lens 0 ∧ t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space ∧
      r' ≠ k+1 ∧ stackSem.word_exp t' (.Op .Add [.Var r',.Const c]) = some w := by
  rintro ⟨hx, _, hv, h⟩
  obtain ⟨y, hy, hw⟩ := wexp_add hv
  cases hw
  obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := load1 (srel_iff.1 h) hy
  rw [hx] at h1 h5 h6
  exact ⟨t', by rw [h1, ev_Skip], h3.clock.symm, srel_iff.2 h2, h3.len, h3.space, h5, sexp_add h6⟩

theorem evaluate_wStackLoad_wReg2 {r x r' c} :
    wReg2 r (k,f,f') = (x,r') ∧ EVEN r ∧ wordSem.get_var r s = some c ∧ state_rel ac k f f' s t lens 0 →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (wStackLoad x stackLang.Skip,t) = (none,t') ∧ t.clock = t'.clock ∧ t.bitmaps = t'.bitmaps ∧
      state_rel ac k f f' s t' lens 0 ∧ t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space ∧
      (∀ r, r ≠ k+1 → stackSem.get_var r t' = stackSem.get_var r t) ∧
      (∀ r c, r ≠ k+1 → stackSem.word_exp t' (.Op .Add [.Var r,.Const c]) = stackSem.word_exp t (.Op .Add [.Var r,.Const c])) ∧
      stackSem.get_var r' t' = some c := by
  rintro ⟨hx, _, hv, h⟩
  obtain ⟨t', h1, h2, h3, h4, h6⟩ := load2 (srel_iff.1 h) hv
  rw [hx] at h1 h6
  exact ⟨t', by rw [h1, ev_Skip], h3.clock.symm, h3.bitmaps.symm, srel_iff.2 h2, h3.len, h3.space, h4,
    fun r c hr => sexp_add_congr (h4 r hr), h6⟩

theorem evaluate_wStackStore_wReg1_strong {r x r' c} :
    wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧ r < 2*f'+2*k ∧ state_rel ac k f f' s t lens 0 →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (wStackStore x .Skip,stackSem.set_var r' c t) = (none,stackSem.set_var r' c t') ∧
      state_rel ac k f f' (wordSem.set_var r c s) (stackSem.set_var r' c t') lens 0 ∧
      t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space := by
  rintro ⟨hx, he, hr, h⟩
  obtain ⟨t', h1, h2, h3⟩ := store1 (srel_iff.1 h) c he hr
  rw [hx] at h1 h2
  exact ⟨t', h1, srel_iff.2 h2, h3.len, h3.space⟩

theorem evaluate_wStackStore_wReg1 {r x r' c L S} :
    wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧ r < 2*f'+2*k ∧ state_rel ac k f f' s t lens 0 ∧
      t.stack.length = L ∧ t.stack_space = S →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (wStackStore x .Skip,stackSem.set_var r' c t) = (none,t') ∧
      state_rel ac k f f' (wordSem.set_var r c s) t' lens 0 ∧
      t'.stack.length = L ∧ t'.stack_space = S := by
  rintro ⟨hx, he, hr, h, rfl, rfl⟩
  obtain ⟨t', h1, h2, h3, h4⟩ := evaluate_wStackStore_wReg1_strong (c := c) ⟨hx, he, hr, h⟩
  exact ⟨_, h1, h2, h3, h4⟩

theorem evaluate_wStackStore_wReg1_new {r x r' c L S kont} :
    wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧ r < 2*f'+2*k ∧
      (∃ t', stackSem.evaluate (kont,t) = (none,stackSem.set_var r' c t') ∧
        state_rel ac k f f' s t' lens 0 ∧ t'.stack.length = L ∧ t'.stack_space = S) →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (.Seq kont (wStackStore x .Skip),t) = (none,t') ∧
      state_rel ac k f f' (wordSem.set_var r c s) t' lens 0 ∧
      t'.stack.length = L ∧ t'.stack_space = S := by
  rintro ⟨hx, he, hr, t1, h1, h⟩
  rw [ev_Seq_none h1]
  exact evaluate_wStackStore_wReg1 ⟨hx, he, hr, h⟩

theorem evaluate_wStackStore_wReg2_new {r x r' c L S kont} :
    wReg2 r (k,f,f') = (x,r') ∧ EVEN r ∧ r < 2*f'+2*k ∧
      (∃ t', stackSem.evaluate (kont,t) = (none,stackSem.set_var r' c t') ∧
        state_rel ac k f f' s t' lens 0 ∧ t'.stack.length = L ∧ t'.stack_space = S) →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (.Seq kont (wStackStore x .Skip),t) = (none,t') ∧
      state_rel ac k f f' (wordSem.set_var r c s) t' lens 0 ∧
      t'.stack.length = L ∧ t'.stack_space = S := by
  rintro ⟨hx, he, hr, t1, h1, h, rfl, rfl⟩
  rw [ev_Seq_none h1]
  obtain ⟨t', h1, h2, h3⟩ := store2 (srel_iff.1 h) c he hr
  rw [hx] at h1 h2
  exact ⟨_, h1, srel_iff.2 h2, h3.len, h3.space⟩

theorem evaluate_wStackStore_wReg1_0 {r x r' c c1 L S} :
    wReg1 r (k,f,f') = (x,r') ∧ EVEN r ∧ r < 2*f'+2*k ∧ state_rel ac k f f' s t lens 0 ∧
      t.stack.length = L ∧ t.stack_space = S →
    ∃ t' : stackSem.state α C F,
      stackSem.evaluate (wStackStore x .Skip,stackSem.set_var 0 c1 (stackSem.set_var r' c t)) = (none,t') ∧
      state_rel ac k f f' (wordSem.set_var 0 c1 (wordSem.set_var r c s)) t' lens 0 ∧
      t'.stack.length = L ∧ t'.stack_space = S := by
  rintro ⟨hx, he, hr, h, rfl, rfl⟩
  obtain ⟨t', h1, h2, h3⟩ := store10 (srel_iff.1 h) c c1 he hr
  rw [hx] at h1
  exact ⟨_, h1, srel_iff.2 h2, h3.len, h3.space⟩

theorem evaluate_const_inst {i} : state_rel ac k f f' s t lens extra → ∃ t' : stackSem.state α C F,
    stackSem.evaluate (const_inst (k+1) i,t) = (none,t') ∧ t.clock = t'.clock ∧ state_rel ac k f f' s t' lens extra ∧
      t'.stack.length = t.stack.length ∧ t'.stack_space = t.stack_space ∧ stackSem.get_var (k+1) t' = some (.Word (i2w i)) := by
  intro h
  exact ⟨_, ev_const_inst _ _ _, rfl, srel_iff.2 ((srel_iff.1 h).setHi (Nat.le_succ _) _), rfl, rfl, sget_set _ _ _⟩

end

/-! ### `stack_move` -/

theorem evaluate_stack_move {α C F : Type} {k : Nat} : ∀ n tar (t : stackSem.state α C F) offset,
    t.use_stack = true ∧ t.stack_space + tar + n + offset ≤ t.stack.length ∧ n ≤ offset →
    ∃ t', stackSem.evaluate (stack_move n tar offset k .Skip,t) = (none,t') ∧
      ∃ t'_stack t'_regs, t' = {t with stack := t'_stack, regs := t'_regs} ∧
        (∀ i, i ≠ k → stackSem.get_var i t' = stackSem.get_var i t) ∧
        t.stack.length = t'_stack.length ∧ t'.stack_space = t.stack_space ∧
        DROP (t'.stack_space+tar+n) t'_stack = DROP (t.stack_space+tar+n) t.stack ∧
        (let stack' := DROP (t'.stack_space+tar) t'_stack
         let stack := DROP (t.stack_space+tar) t.stack
         ∀ x, x < n → EL (x+offset) stack = EL x stack') := by
  intro n
  induction n with
  | zero =>
    intro tar t offset _
    exact ⟨t, ev_Skip t, t.stack, t.regs, rfl, fun _ _ => rfl, rfl, rfl, rfl, fun x hx => absurd hx (by omega)⟩
  | succ n ih =>
    rintro tar t offset ⟨hu, hl, ho⟩
    obtain ⟨t1, h1, st, rg, rfl, h3, h4, _, h6, h7⟩ := ih (tar+1) t offset ⟨hu, by omega, by omega⟩
    dsimp only at h6 h7
    have hb : t.stack_space + (tar + offset) < st.length := by omega
    refine ⟨{t with stack := st.set (t.stack_space+tar) (EL (t.stack_space + (tar+offset)) st)
                    regs := HOL.FUPDATE rg (k,EL (t.stack_space + (tar+offset)) st)}, ?_, _, _, rfl, ?_, by simp [h4], rfl, ?_, ?_⟩
    · show stackSem.evaluate (.Seq (stack_move n (tar+1) offset k .Skip) (.Seq (.StackLoad k (tar+offset)) (.StackStore k tar)),t) = _
      rw [ev_Seq_none h1, ev_Seq_none (ev_StackLoad (s := {t with stack := st, regs := rg}) hu hb)]
      exact ev_store_set (t := {t with stack := st, regs := rg}) hu (by show t.stack_space + tar < st.length; omega)
    · intro i hi
      rw [← h3 i hi]
      exact sget_set_ne (t := {t with stack := st, regs := rg}) _ hi
    · show List.drop (t.stack_space+tar+(n+1)) (st.set (t.stack_space+tar) _) = List.drop (t.stack_space+tar+(n+1)) t.stack
      have e : t.stack_space + tar + (n+1) = t.stack_space + (tar+1) + n := by omega
      rw [e, List.drop_set_of_lt (by omega)]; exact h6
    · show ∀ x, x < n+1 → EL (x+offset) (t.stack.drop (t.stack_space+tar)) =
        EL x ((st.set (t.stack_space+tar) (EL (t.stack_space + (tar+offset)) st)).drop (t.stack_space+tar))
      intro x hx
      have h7 : ∀ x, x < n → EL (x+offset) (t.stack.drop (t.stack_space+(tar+1))) =
        EL x (st.drop (t.stack_space+(tar+1))) := h7
      rw [EL_drop (by omega), EL_drop (by simp; omega)]
      cases x with
      | zero =>
        rw [Nat.add_zero, EL_get (List.getElem?_set_self (by omega))]
        have h6 : List.drop (t.stack_space+(tar+1)+n) st = List.drop (t.stack_space+(tar+1)+n) t.stack := h6
        have h8 := congrArg (EL (offset - (n+1))) h6
        rw [EL_drop (by omega), EL_drop (by omega)] at h8
        rw [show t.stack_space + tar + (0+offset) = t.stack_space + (tar+1) + n + (offset-(n+1)) by omega, ← h8]
        congr 1; omega
      | succ x =>
        have h8 := h7 x (by omega)
        rw [EL_drop (by omega), EL_drop (by omega)] at h8
        rw [show t.stack_space + tar + (x+1+offset) = t.stack_space + (tar+1) + (x+offset) by omega, h8]
        symm
        apply EL_get
        rw [List.getElem?_set_ne (by omega), ← get_EL (by omega)]
        congr 1; omega

end Aux.M13PartM
