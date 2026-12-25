import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Aux.M3PartA.UnificationModels
import CakeML.Aux.PartA.Spt

/-! An abstract big-step relation that keeps only the stack data of `wordSem.evaluate`. -/

open Classical
noncomputable section
namespace Aux.M12PartH
open HOL wordLang wordSem

/-- The part of a stack frame that decides sizes and exception targets. -/
abbrev Shape := Option Nat × Option (Nat × Nat × Nat)

def shp {α : Type} : stack_frame α → Shape
  | .StackFrame n _ _ h => (n, h)

def frSize : Shape → Option Nat
  | (n, none) => n
  | (n, some _) => n.map (· + 3)

def stkSize : List Shape → Option Nat
  | [] => some 1
  | f :: t => match frSize f, stkSize t with | some a, some b => some (a + b) | _, _ => none

theorem stack_size_shp {α : Type} (st : List (stack_frame α)) :
    wordSem.stack_size st = stkSize (st.map shp) := by
  induction st with
  | nil => rfl
  | cons f t ih =>
    have e : wordSem.stack_size (f :: t) =
        (match stack_size_frame f, wordSem.stack_size t with | some a, some b => some (a + b) | _, _ => none) := rfl
    rw [e, ih]
    rcases f with ⟨n, l0, l, _ | h⟩ <;> rfl

abbrev Code := HOL.num_map (Nat × wordLang.prog × backend_common.metadata)

structure Core where
  ls : Option Nat
  stk : List Shape
  hd : Nat
  smax : Option Nat
  ssz : HOL.num_map Nat
  code : Code

def core {α C F : Type} (s : state α C F) : Core :=
  ⟨s.locals_size, s.stack.map shp, s.handler, s.stack_max, s.stack_size, s.code⟩

inductive Kind | cont | ret | exc | stop | err

def kind {α : Type} : Option (result α) → Kind
  | none | some (.Break _) | some (.Continue _) => .cont
  | some (.Result _ _) => .ret
  | some (.Exception _ _) => .exc
  | some .Error => .err
  | some .TimeOut | some .NotEnoughSpace | some (.FinalFFI _) => .stop

def jump (stk : List Shape) (hd : Nat) : Option (Option Nat × Nat × List Shape) :=
  if hd < stk.length then
    match LASTN (hd + 1) stk with
    | (m, some (n, _, _)) :: xs => some (m, n, xs)
    | _ => none
  else none

def pushC (h : Option (Nat × wordLang.prog × Nat × Nat)) (s : Core) : Core :=
  let st := (s.ls, h.map (fun h => (s.hd, h.2.2.1, h.2.2.2))) :: s.stk
  { s with stk := st, smax := OPTION_MAP2 max s.smax (stkSize st),
           hd := match h with | none => s.hd | some _ => s.stk.length }

def callC (sz : Option Nat) (s : Core) : Core :=
  { s with ls := sz, smax := OPTION_MAP2 max s.smax (OPTION_MAP2 (· + ·) (stkSize s.stk) sz) }

def oldHd (hh : Option (Nat × Nat × Nat)) (hd : Nat) : Nat :=
  match hh with | none => hd | some (n, _, _) => n

inductive Ev : wordLang.prog → Core → Kind → Core → Prop
  | err (p s s1) : Ev p s .err s1
  | same (p s) : Ev p s .cont s
  | stop (p s s1) : s1.smax = s.smax → s1.ssz = s.ssz → s1.code = s.code → Ev p s .stop s1
  | ret (p s ls') : Ev p s .ret { s with ls := ls' }
  | raise (p s m n xs) : jump s.stk s.hd = some (m, n, xs) →
      Ev p s .exc { s with ls := m, hd := n, stk := xs }
  | alloc (n names s) : Ev (.Alloc n names) s .cont { s with smax := (pushC none s).smax }
  | allocStop (n names s s1) : s1.smax = (pushC none s).smax → s1.ssz = s.ssz → s1.code = s.code →
      Ev (.Alloc n names) s .stop s1
  | install (a b c d e f s code') : sptree.subspt s.code code' →
      Ev (.Install a b c d e f) s .cont { s with code := code', smax := none, ssz := HOL.LN }
  | must (p s k s1) : Ev p s k s1 → Ev (.MustTerminate p) s k s1
  | seq1 (p q s k s1) : Ev p s k s1 → Ev (.Seq p q) s k s1
  | seq2 (p q s s1 k s2) : Ev p s .cont s1 → Ev q s1 k s2 → Ev (.Seq p q) s k s2
  | if1 (c r ri p q s k s1) : Ev p s k s1 → Ev (.If c r ri p q) s k s1
  | if2 (c r ri p q s k s1) : Ev q s k s1 → Ev (.If c r ri p q) s k s1
  | loop1 (a b e s k s1) : Ev b s k s1 → Ev (.Loop a b e) s k s1
  | loopStop (a b e s s1 s2) : Ev b s .cont s1 → s2.smax = s1.smax → s2.ssz = s1.ssz →
      s2.code = s1.code → Ev (.Loop a b e) s .stop s2
  | loop2 (a b e s s1 k s2) : Ev b s .cont s1 → Ev (.Loop a b e) s1 k s2 → Ev (.Loop a b e) s k s2
  | tail (dest args h s d a body md k s1) : (∀ d', dest = some d' → d' = d) →
      sptree.lookup d s.code = some (a, body, md) → k ≠ .cont →
      Ev body (callC (sptree.lookup d s.ssz) s) k s1 → Ev (.Call none dest args h) s k s1
  | callStop (r dest args h s d a body md s1) : (∀ d', dest = some d' → d' = d) →
      sptree.lookup d s.code = some (a, body, md) →
      s1.smax = (callC (sptree.lookup d s.ssz) (pushC h s)).smax → s1.ssz = s.ssz → s1.code = s.code →
      Ev (.Call (some r) dest args h) s .stop s1
  | callPass (r dest args h s d a body md s1) : (∀ d', dest = some d' → d' = d) →
      sptree.lookup d s.code = some (a, body, md) →
      Ev body (callC (sptree.lookup d s.ssz) (pushC h s)) .stop s1 →
      Ev (.Call (some r) dest args h) s .stop s1
  | callRet (v names rh l1 l2 dest args h s d a body md s2 m hh xs k s3) :
      (∀ d', dest = some d' → d' = d) → sptree.lookup d s.code = some (a, body, md) →
      Ev body (callC (sptree.lookup d s.ssz) (pushC h s)) .ret s2 →
      s2.stk = (m, hh) :: xs →
      Ev rh { s2 with ls := m, stk := xs, hd := oldHd hh s2.hd } k s3 →
      Ev (.Call (some (v, names, rh, l1, l2)) dest args h) s k s3
  | callExc (r dest args s d a body md s1) : (∀ d', dest = some d' → d' = d) →
      sptree.lookup d s.code = some (a, body, md) →
      Ev body (callC (sptree.lookup d s.ssz) (pushC none s)) .exc s1 →
      Ev (.Call (some r) dest args none) s .exc s1
  | callHandle (r dest args n q l1 l2 s d a body md s2 k s3) : (∀ d', dest = some d' → d' = d) →
      sptree.lookup d s.code = some (a, body, md) →
      Ev body (callC (sptree.lookup d s.ssz) (pushC (some (n, q, l1, l2)) s)) .exc s2 →
      Ev q s2 k s3 → Ev (.Call (some r) dest args (some (n, q, l1, l2))) s k s3

section Refine
variable {α C F : Type}

theorem push_core (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (h : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F) :
    core (push_env envs h s) = pushC h (core s) := by
  cases h <;> simp [core, push_env, pushC, shp, stack_size_shp]

theorem call_core (args : List (word_loc α)) (sz : Option Nat) (s : state α C F) :
    core (call_env args sz s) = callC sz (core s) := by
  simp [core, call_env, callC, stack_size_shp]

theorem pop_core (s t : state α C F) (h : pop_env s = some t) :
    ∃ m hh xs, (core s).stk = (m, hh) :: xs ∧
      core t = { core s with ls := m, stk := xs, hd := oldHd hh (core s).hd } := by
  unfold pop_env at h
  split at h
  · rename_i m e0 e xs hs
    cases h
    exact ⟨m, none, xs.map shp, by simp [core, hs, shp], by simp [core, oldHd]⟩
  · rename_i m e0 e n a b xs hs
    cases h
    exact ⟨m, some (n, a, b), xs.map shp, by simp [core, hs, shp], by simp [core, oldHd]⟩
  · simp at h

theorem LASTN_map {β γ : Type} (f : β → γ) (n : Nat) (l : List β) :
    LASTN n (l.map f) = (LASTN n l).map f := by
  simp [LASTN, List.map_take]

theorem jump_core (s t : state α C F) (y : Nat × Nat) (h : jump_exc s = some (t, y)) :
    ∃ m n xs, jump (core s).stk (core s).hd = some (m, n, xs) ∧
      core t = { core s with ls := m, hd := n, stk := xs } := by
  unfold jump_exc at h
  split at h
  · rename_i hlt
    split at h
    · rename_i m e0 e n l1 l2 xs hs
      cases h
      refine ⟨m, n, xs.map shp, ?_, by simp [core]⟩
      simp [jump, core, hlt, LASTN_map, hs, shp]
    · simp at h
  · simp at h

theorem dec_shp : ∀ (st : List (stack_frame α)) (xs : List (word_loc α)) (st' : List (stack_frame α)),
    dec_stack xs st = some st' → st'.map shp = st.map shp := by
  intro st
  induction st with
  | nil => intro xs st' h; cases xs <;> simp [dec_stack] at h; subst h; rfl
  | cons f t ih =>
    intro xs st' h
    rcases f with ⟨n, l0, l, hh⟩
    simp only [dec_stack] at h
    split at h
    · simp at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨u, hu, rfl⟩ := h
      simp [shp, ih _ _ hu]

theorem gc_core (s t : state α C F) (h : gc s = some t) : core t = core s := by
  unfold gc at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i hd
      cases h
      simp [core, dec_shp _ _ _ hd]

theorem inst_core (i : asm.inst) (s t : state α C F) (h : inst i s = some t) : core t = core s := by
  unfold inst at h
  split at h
  all_goals (try simp only [assign, mem_store] at h)
  all_goals (repeat' split at h)
  all_goals (try simp only [Option.map_eq_some_iff] at h)
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | (obtain ⟨_, _, rfl⟩ := h; first | rfl | (repeat' split) <;> rfl)

theorem flush_coreT (s : state α C F) :
    core (flush_state True s) = ⟨some 0, [], s.handler, s.stack_max, s.stack_size, s.code⟩ := by
  simp [core, flush_state]

theorem flush_coreF (s : state α C F) :
    core (flush_state False s) = { core s with ls := some 0 } := by
  simp [core, flush_state]

theorem share_core (op : asm.memop) (v : Nat) (a : word α) (s : state α C F)
    (res : Option (result α)) (t : state α C F) (h : share_inst op v a s = (res, t))
    (p : wordLang.prog) : Ev p (core s) (kind res) (core t) := by
  cases op
  all_goals simp only [share_inst, sh_mem_load, sh_mem_load_byte, sh_mem_load16, sh_mem_load32] at h
  all_goals (try simp only [sh_mem_store, sh_mem_store_byte, sh_mem_store16, sh_mem_store32] at h)
  all_goals (try unfold sh_mem_set_var at h)
  all_goals (repeat' split at h)
  all_goals (cases h; first
    | exact Ev.err _ _ _
    | exact Ev.same _ _
    | (rw [flush_coreT]; exact Ev.stop _ _ _ rfl rfl rfl))

theorem alloc_core (w : word α) (n : Nat) (names : wordLang.cutsets) (s : state α C F)
    (res : Option (result α)) (t : state α C F) (h : wordSem.alloc w names s = (res, t)) :
    Ev (.Alloc n names) (core s) (kind res) (core t) := by
  unfold wordSem.alloc at h
  split at h
  · cases h; exact Ev.err _ _ _
  · rename_i envs he
    split at h
    · cases h; exact Ev.err _ _ _
    · rename_i s1 hg
      split at h
      · cases h; exact Ev.err _ _ _
      · rename_i s2 hp
        have e1 := gc_core _ _ hg
        rw [push_core] at e1
        obtain ⟨m, hh, xs, hk, e2⟩ := pop_core _ _ hp
        rw [e1] at hk e2
        have hk' : m = (core s).ls ∧ hh = none ∧ xs = (core s).stk := by
          simp only [pushC, Option.map_none, List.cons.injEq, Prod.mk.injEq] at hk
          exact ⟨hk.1.1.symm, hk.1.2.symm, hk.2.symm⟩
        obtain ⟨rfl, rfl, rfl⟩ := hk'
        have e3 : core s2 = { core s with smax := (pushC none (core s)).smax } := e2
        split at h
        · split at h
          · split at h
            · cases h; rw [e3]; exact Ev.alloc _ _ _
            · cases h
              rw [flush_coreT]
              refine Ev.allocStop _ _ _ _ ?_ ?_ ?_
              · have := congrArg Core.smax e3; exact this
              · have := congrArg Core.ssz e3; exact this
              · have := congrArg Core.code e3; exact this
          · cases h; exact Ev.err _ _ _
        · cases h; exact Ev.err _ _ _

theorem fix_core {R : Type} (old : state α C F) (x : R × state α C F) (r : R) (t : state α C F)
    (h : fix_clock old x = (r, t)) :
    x.1 = r ∧ core x.2 = core t ∧ t.clock ≤ old.clock ∧ t.termdep = old.termdep := by
  cases h
  exact ⟨rfl, rfl, Nat.min_le_left _ _, rfl⟩

/-- The termination order of `evaluate`. -/
def lt3 (y x : wordLang.prog × state α C F) : Prop :=
  y.2.termdep < x.2.termdep ∨ (y.2.termdep = x.2.termdep ∧
    (y.2.clock < x.2.clock ∨ (y.2.clock = x.2.clock ∧ sizeOf y.1 < sizeOf x.1)))

theorem lt3_ind (P : wordLang.prog × state α C F → Prop)
    (h : ∀ x, (∀ y, lt3 y x → P y) → P x) : ∀ x, P x := by
  have key : ∀ (a b c : Nat) (x : wordLang.prog × state α C F),
      x.2.termdep = a → x.2.clock = b → sizeOf x.1 = c → P x := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a iha =>
      intro b
      induction b using Nat.strongRecOn with
      | ind b ihb =>
        intro c
        induction c using Nat.strongRecOn with
        | ind c ihc =>
          intro x ha hb hc
          apply h
          intro y hy
          rcases hy with hy | ⟨e1, hy | ⟨e2, hy⟩⟩
          · exact iha _ (ha ▸ hy) _ _ y rfl rfl rfl
          · exact ihb _ (hb ▸ hy) _ y (e1.trans ha) rfl rfl
          · exact ihc _ (hc ▸ hy) y (e1.trans ha) (e2.trans hb) rfl
  intro x
  exact key _ _ _ x rfl rfl rfl

theorem find_core (dest : Option Nat) (args : List (word_loc α)) (s : state α C F)
    (args1 : List (word_loc α)) (body : wordLang.prog) (sz : Option Nat)
    (h : find_code dest args s.code s.stack_size = some (args1, body, sz)) :
    ∃ d a md, (∀ d', dest = some d' → d' = d) ∧ sptree.lookup d (core s).code = some (a, body, md) ∧
      sz = sptree.lookup d (core s).ssz := by
  unfold find_code at h
  split at h
  · split at h
    · rename_i a e md hl
      split at h
      · cases h; exact ⟨_, a, md, by simp, hl, rfl⟩
      · simp at h
    · simp at h
  · split at h
    · simp at h
    · split at h
      · rename_i loc _
        split at h
        · rename_i a e md hl
          split at h
          · cases h; exact ⟨loc, a, md, by simp, hl, rfl⟩
          · simp at h
        · simp at h
      · simp at h

theorem lookup_union_sub {β : Type} (a b : spt β) : sptree.subspt a (sptree.union a b) := by
  apply Aux.M3PartA.subspt_of_lookup
  intro k v hk
  rw [Aux.lookup_union, hk]

theorem evaluate_Ev : ∀ (x : wordLang.prog × state α C F) (res : Option (result α)) (s1 : state α C F),
    wordSem.evaluate x = (res, s1) → Ev x.1 (core x.2) (kind res) (core s1) := by
  intro x
  refine lt3_ind (fun x => ∀ res s1, wordSem.evaluate x = (res, s1) →
    Ev x.1 (core x.2) (kind res) (core s1)) ?_ x
  clear x
  rintro ⟨p, s⟩ ih res s1 h
  have ev : ∀ q (t : state α C F), lt3 (q, t) (p, s) → ∀ r t1,
      wordSem.evaluate (q, t) = (r, t1) → Ev q (core t) (kind r) (core t1) :=
    fun q t hl r t1 he => ih (q, t) hl r t1 he
  have evf : ∀ q (t old : state α C F), lt3 (q, t) (p, s) → ∀ r t1,
      fix_clock old (wordSem.evaluate (q, t)) = (r, t1) →
      Ev q (core t) (kind r) (core t1) ∧ t1.clock ≤ old.clock ∧ t1.termdep = old.termdep := by
    intro q t old hl r t1 he
    obtain ⟨e1, e2, e3, e4⟩ := fix_core _ _ _ _ he
    refine ⟨?_, e3, e4⟩
    rw [← e2, ← e1]
    exact ev q t hl _ _ rfl
  clear ih
  cases p
  case Seq p q =>
    rw [wordSem.evaluate] at h
    generalize hr : fix_clock s (wordSem.evaluate (p, s)) = r at h
    obtain ⟨r, t⟩ := r
    obtain ⟨e1, e2, e3⟩ := evf p s s (by simp [lt3]; omega) _ _ hr
    dsimp only at h
    split at h
    · rename_i hn
      subst hn
      refine Ev.seq2 _ _ _ _ _ _ e1 (ev q t ?_ _ _ h)
      simp [lt3]; omega
    · cases h; exact Ev.seq1 _ _ _ _ _ e1
  case MustTerminate p =>
    rw [wordSem.evaluate] at h
    split at h
    · cases h; exact Ev.err _ _ _
    · rename_i ht
      generalize hr : wordSem.evaluate (p, { s with clock := MustTerminate_limit α, termdep := s.termdep - 1 }) = r at h
      obtain ⟨r, t⟩ := r
      have e1 := ev p _ (by simp [lt3]; omega) _ _ hr
      dsimp only at h
      split at h
      · cases h; exact Ev.err _ _ _
      · cases h; exact Ev.must _ _ _ _ e1
  case If c r ri p q =>
    rw [wordSem.evaluate] at h
    split at h
    · split at h
      · split at h
        · exact Ev.if1 _ _ _ _ _ _ _ _ (ev p s (by simp [lt3]; omega) _ _ h)
        · exact Ev.if2 _ _ _ _ _ _ _ _ (ev q s (by simp [lt3]; omega) _ _ h)
      · cases h; exact Ev.err _ _ _
    · cases h; exact Ev.err _ _ _
  case Loop a b e =>
    rw [wordSem.evaluate] at h
    split at h
    · cases h; exact Ev.err _ _ _
    · rename_i env _
      dsimp only at h
      generalize hr : fix_clock { s with locals := env } (wordSem.evaluate (b, { s with locals := env })) = r at h
      obtain ⟨r, t⟩ := r
      obtain ⟨e1, e2, e3⟩ := evf b _ _ (by simp [lt3]; omega) _ _ hr
      dsimp only at h e2 e3
      have e1' : Ev b (core s) (kind r) (core t) := e1
      split at h
      · rename_i hc
        have hk : kind r = .cont := by
          unfold cont_loop at hc; split at hc <;> simp_all [kind]
        rw [hk] at e1'
        split at h
        · cases h; rw [flush_coreT]; exact Ev.loopStop _ _ _ _ _ _ e1' rfl rfl rfl
        · refine Ev.loop2 _ _ _ _ _ _ _ e1' (ev (.Loop a b e) (dec_clock t) ?_ _ _ h)
          simp [lt3, dec_clock]; omega
      · split at h
        · rename_i hb
          rw [hb] at e1'
          split at h
          · cases h; exact Ev.err _ _ _
          · rename_i s2 hcut
            cases h
            have : core s1 = core t := by
              simp only [cut_state, Option.map_eq_some_iff] at hcut
              obtain ⟨_, _, rfl⟩ := hcut
              rfl
            rw [this]
            exact Ev.loop1 _ _ _ _ _ _ e1'
        · cases h
          have hk : kind (exit_loop r) = kind r := by
            unfold exit_loop; split <;> simp_all [kind]
          rw [hk]
          exact Ev.loop1 _ _ _ _ _ _ e1'
  case Call ret dest args handler =>
    rw [wordSem.evaluate] at h
    split at h
    · cases h; exact Ev.err _ _ _
    split at h
    · cases h; exact Ev.err _ _ _
    split at h
    · cases h; exact Ev.err _ _ _
    rename_i args1 callee ss hf
    obtain ⟨d, a, md, hd, hl, rfl⟩ := find_core _ _ _ _ _ _ hf
    split at h
    · split at h
      · split at h
        · cases h; rw [flush_coreT]; exact Ev.stop _ _ _ rfl rfl rfl
        · rename_i hclk
          generalize hr : wordSem.evaluate (callee, call_env args1 (sptree.lookup d (core s).ssz) (dec_clock s)) = r at h
          obtain ⟨r, t⟩ := r
          have e1 := ev callee _ (by simp [lt3, call_env, dec_clock]; omega) _ _ hr
          rw [call_core] at e1
          dsimp only at h
          split at h
          · cases h; exact Ev.err _ _ _
          · rename_i hb
            cases h
            refine Ev.tail _ _ _ _ _ _ _ _ _ _ hd hl ?_ e1
            intro hk
            apply hb
            unfold bad_fun_return
            unfold kind at hk
            split at hk <;> simp_all
      · cases h; exact Ev.err _ _ _
    · rename_i ns names ret_handler l1 l2
      split at h
      · cases h; exact Ev.err _ _ _
      split at h
      · cases h; exact Ev.err _ _ _
      rename_i envs _
      split at h
      · cases h
        rw [flush_coreT]
        refine Ev.callStop _ _ _ _ _ _ _ _ _ _ hd hl ?_ rfl rfl
        have := congrArg Core.smax (call_core args1 (sptree.lookup d (core s).ssz) (push_env envs handler s))
        rw [push_core] at this
        exact this
      rename_i hclk
      have hlt : lt3 (callee, call_env args1 (sptree.lookup d (core s).ssz)
          (push_env envs handler (dec_clock s)))
          (.Call (some (ns, names, ret_handler, l1, l2)) dest args handler, s) := by
        simp [lt3, call_env, push_env, dec_clock]; omega
      have hcore : core (call_env args1 (sptree.lookup d (core s).ssz) (push_env envs handler (dec_clock s))) =
          callC (sptree.lookup d (core s).ssz) (pushC handler (core s)) := by
        rw [call_core, push_core]; rfl
      dsimp only at h
      have hcl : (call_env args1 (sptree.lookup d (core s).ssz)
          (push_env envs handler (dec_clock s))).clock < s.clock ∧ (call_env args1 (sptree.lookup d (core s).ssz)
          (push_env envs handler (dec_clock s))).termdep = s.termdep := by
        simp [call_env, push_env, dec_clock]; omega
      split at h
      · rename_i v ys s2 hb
        obtain ⟨e1, e2, e3⟩ := evf _ _ _ hlt _ _ hb
        rw [hcore] at e1
        split at h
        · cases h; exact Ev.err _ _ _
        split at h
        · cases h; exact Ev.err _ _ _
        rename_i s3 hp
        split at h
        · obtain ⟨m, hh, xs, hk, e4⟩ := pop_core _ _ hp
          have hcp : s3.clock = s2.clock ∧ s3.termdep = s2.termdep := by
            unfold pop_env at hp
            split at hp <;> simp at hp <;> subst hp <;> exact ⟨rfl, rfl⟩
          have e5 := ev ret_handler (set_vars ns ys s3) (by simp only [lt3, set_vars]; omega) _ _ h
          have e6 : core (set_vars ns ys s3) = core s3 := rfl
          rw [e6, e4] at e5
          exact Ev.callRet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hl e1 hk e5
        · cases h; exact Ev.err _ _ _
      · rename_i v w s2 hb
        obtain ⟨e1, e2, e3⟩ := evf _ _ _ hlt _ _ hb
        rw [hcore] at e1
        split at h
        · cases h; exact Ev.callExc _ _ _ _ _ _ _ _ _ hd hl e1
        · split at h
          · cases h; exact Ev.err _ _ _
          split at h
          · rename_i n q l1' l2' _ _
            have e5 := ev q (set_var n w s2) (by simp only [lt3, set_var]; omega) _ _ h
            have e6 : core (set_var n w s2) = core s2 := rfl
            rw [e6] at e5
            exact Ev.callHandle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hl e1 e5
          · cases h; exact Ev.err _ _ _
      · cases h; exact Ev.err _ _ _
      · cases h; exact Ev.err _ _ _
      · cases h; exact Ev.err _ _ _
      · rename_i n1 n2 n3 n4 n5
        obtain ⟨e1, e2, e3⟩ := evf _ _ _ hlt _ _ h
        rw [hcore] at e1
        cases res with
        | none => exact absurd h (n3 _)
        | some r =>
          cases r with
          | Result a b => exact absurd h (n1 _ _ _)
          | Exception a b => exact absurd h (n2 _ _ _)
          | Break => exact absurd h (n4 _ _)
          | Continue => exact absurd h (n5 _ _)
          | Error => exact Ev.err _ _ _
          | _ => exact Ev.callPass _ _ _ _ _ _ _ _ _ _ hd hl e1
  case Alloc n names =>
    rw [wordSem.evaluate] at h
    split at h
    · exact alloc_core _ _ _ _ _ _ h
    · cases h; exact Ev.err _ _ _
  case Install =>
    rw [wordSem.evaluate] at h
    repeat' split at h
    all_goals (try dsimp only at h)
    all_goals (repeat' split at h)
    all_goals (cases h; first
      | exact Ev.err _ _ _
      | exact Ev.install _ _ _ _ _ _ _ _ (lookup_union_sub _ _))
  case Inst i =>
    rw [wordSem.evaluate] at h
    split at h
    · rename_i hi
      cases h; rw [inst_core _ _ _ hi]; exact Ev.same _ _
    · cases h; exact Ev.err _ _ _
  case ShareInst op v e =>
    rw [wordSem.evaluate] at h
    split at h
    · exact share_core _ _ _ _ _ _ h _
    · cases h; exact Ev.err _ _ _
  case Raise =>
    rw [wordSem.evaluate] at h
    split at h
    · cases h; exact Ev.err _ _ _
    · split at h
      · rename_i hj
        cases h
        obtain ⟨m, n, xs, e1, e2⟩ := jump_core _ _ _ hj
        rw [e2]
        exact Ev.raise _ _ _ _ _ e1
      · cases h; exact Ev.err _ _ _
  case Store =>
    rw [wordSem.evaluate] at h
    simp only [mem_store] at h
    repeat' split at h
    all_goals (cases h; first
      | exact Ev.err _ _ _
      | (rename_i hm; split at hm <;> cases hm; exact Ev.same _ _))
  all_goals
    rw [wordSem.evaluate] at h
    try dsimp only at h
    repeat' split at h
    all_goals (cases h; first
      | exact Ev.err _ _ _
      | exact Ev.same _ _
      | (rw [flush_coreT]; exact Ev.stop _ _ _ rfl rfl rfl)
      | (rw [flush_coreF]; exact Ev.ret _ _ _))

end Refine

/-- Lookup form of `sptree.subspt`. -/
def Sub {β : Type} (a b : spt β) : Prop :=
  ∀ k v, sptree.lookup k a = some v → sptree.lookup k b = some v

theorem sub_of_subspt {β : Type} {a b : spt β} (h : sptree.subspt a b) : Sub a b :=
  fun k v hk => Aux.M3PartA.lookup_subspt a b h k v hk

theorem Sub.trans {β : Type} {a b c : spt β} (h : Sub a b) (h' : Sub b c) : Sub a c :=
  fun k v hk => h' k v (h k v hk)

theorem Ev.code {p : wordLang.prog} {s s1 : Core} {k : Kind} (h : Ev p s k s1) (hk : k ≠ .err) :
    Sub s.code s1.code := by
  induction h with
  | err => exact absurd rfl hk
  | same => exact fun _ _ h => h
  | stop _ _ _ _ _ e => rw [e]; exact fun _ _ h => h
  | ret => exact fun _ _ h => h
  | raise => exact fun _ _ h => h
  | alloc => exact fun _ _ h => h
  | allocStop _ _ _ _ _ _ e => rw [e]; exact fun _ _ h => h
  | install _ _ _ _ _ _ _ _ h => exact sub_of_subspt h
  | must _ _ _ _ _ ih => exact ih hk
  | seq1 _ _ _ _ _ _ ih => exact ih hk
  | seq2 _ _ _ _ _ _ _ _ ih1 ih2 => exact (ih1 (by simp)).trans (ih2 hk)
  | if1 _ _ _ _ _ _ _ _ _ ih => exact ih hk
  | if2 _ _ _ _ _ _ _ _ _ ih => exact ih hk
  | loop1 _ _ _ _ _ _ _ ih => exact ih hk
  | loopStop _ _ _ _ _ _ _ _ _ e ih => rw [e]; exact ih (by simp)
  | loop2 _ _ _ _ _ _ _ _ _ ih1 ih2 => exact (ih1 (by simp)).trans (ih2 hk)
  | tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih hk
  | callStop _ _ _ _ _ _ _ _ _ _ _ _ _ _ e => rw [e]; exact fun _ _ h => h
  | callPass _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih hk
  | callRet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      exact Sub.trans (ih1 (by simp)) (ih2 hk)
  | callExc _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih hk
  | callHandle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      exact Sub.trans (ih1 (by simp)) (ih2 hk)

theorem jump_none (m : Option Nat) (st : List Shape) (hd : Nat) (r)
    (h : jump ((m, none) :: st) hd = some r) : jump st hd = some r := by
  unfold jump at h ⊢
  split at h
  · rename_i hlt
    by_cases hl : hd < st.length
    · rw [if_pos hl]
      rwa [misc.LASTN_TL _ _ _ hl] at h
    · have e : hd = st.length := by simp at hlt; omega
      subst e
      have := (misc.LASTN_LEMMA st (m, (none : Option (Nat × Nat × Nat))) (m, none)).2
      simp only [LENGTH] at this
      rw [this] at h
      simp at h
  · simp at h

theorem jump_self (m : Option Nat) (n a b : Nat) (st : List Shape) :
    jump ((m, some (n, a, b)) :: st) st.length = some (m, n, st) := by
  have := (misc.LASTN_LEMMA st (m, some (n, a, b)) (m, some (n, a, b))).2
  simp only [LENGTH] at this
  simp [jump, this]

theorem Ev.shape {p : wordLang.prog} {s s1 : Core} {k : Kind} (h : Ev p s k s1) :
    (k = .cont ∨ k = .ret → s1.stk = s.stk ∧ s1.hd = s.hd) ∧
    (k = .exc → jump s.stk s.hd = some (s1.ls, s1.hd, s1.stk)) := by
  induction h with
  | err => simp
  | same => simp
  | stop => simp
  | ret => simp
  | raise _ _ _ _ _ h => simp [h]
  | alloc => simp
  | allocStop => simp
  | install => simp
  | must _ _ _ _ _ ih => exact ih
  | seq1 _ _ _ _ _ _ ih => exact ih
  | seq2 _ _ _ _ _ _ _ _ ih1 ih2 =>
      obtain ⟨a, b⟩ := ih1.1 (.inl rfl)
      rw [a, b] at ih2; exact ih2
  | if1 _ _ _ _ _ _ _ _ _ ih => exact ih
  | if2 _ _ _ _ _ _ _ _ _ ih => exact ih
  | loop1 _ _ _ _ _ _ _ ih => exact ih
  | loopStop => simp
  | loop2 _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      obtain ⟨a, b⟩ := ih1.1 (.inl rfl)
      rw [a, b] at ih2; exact ih2
  | tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | callStop => simp
  | callPass => simp
  | callRet _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk _ ih1 ih2 =>
      obtain ⟨a, b⟩ := ih1.1 (.inr rfl)
      simp only [callC, pushC] at a b
      rw [a] at hk
      simp only [List.cons.injEq, Prod.mk.injEq] at hk
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
      rw [b] at ih2
      cases h <;> exact ih2
  | callExc _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact ⟨by simp, fun e => jump_none _ _ _ _ (ih.2 e)⟩
  | callHandle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      have := ih1.2 rfl
      simp only [callC, pushC, Option.map_some, jump_self, Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨_, a, b⟩ := this
      rw [← a, ← b] at ih2; exact ih2

/-- State after a returning callee and `pop_env`. -/
theorem Ev.popped {p : wordLang.prog} {s s2 : Core} {sz m : Option Nat} {hh xs}
    {h : Option (Nat × wordLang.prog × Nat × Nat)}
    (e : Ev p (callC sz (pushC h s)) .ret s2) (hk : s2.stk = (m, hh) :: xs) :
    m = s.ls ∧ xs = s.stk := by
  have := (e.shape.1 (.inr rfl)).1
  rw [hk] at this
  simp only [callC, pushC, List.cons.injEq, Prod.mk.injEq] at this
  exact ⟨this.1.1, this.2⟩

theorem Ev.handled {p : wordLang.prog} {s s2 : Core} {sz : Option Nat}
    {n l1 l2 : Nat} {q : wordLang.prog}
    (e : Ev p (callC sz (pushC (some (n, q, l1, l2)) s)) .exc s2) :
    s2.ls = s.ls ∧ s2.stk = s.stk := by
  have := e.shape.2 rfl
  simp only [callC, pushC, Option.map_some, jump_self, Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.2.symm⟩

end Aux.M12PartH
