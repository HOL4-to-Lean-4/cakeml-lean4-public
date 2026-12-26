/-
  The case `Alloc` of `comp_correct`.

  Saving the live variables and the garbage collector are the subject of three theorems that precede
  `comp_correct` in `WordToStackProof.lean`.  They are collected here as hypotheses.
-/
import CakeML.Aux.M13PartM.CompInstall

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

/-- `evaluate_wLive`, `alloc_IMP_alloc` and `alloc_IMP_alloc2` of `WordToStackProof.lean`. -/
structure Hyps (α C F : Type) : Prop where
  wLive : ∀ (ac : asm.asm_config) (names : wordLang.cutsets)
    (bs bs' : misc.app_list Nat) (n n' k f f' : Nat) (wlive_prog : stackLang.prog)
    (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F) (lens : List Nat)
    (envs : HOL.num_map (wordSem.word_loc α) × HOL.num_map (wordSem.word_loc α)),
    word_to_stack.wLive (asm.isa_bits ac) names (bs,n) (k,f,f') = (wlive_prog,(bs',n')) ∧
    (∀ x, HOL.IN x (sptree.domain names.1) → HOL.EVEN x ∧ k ≤ x / 2) ∧
    (∀ x, HOL.IN x (sptree.domain names.2) → HOL.EVEN x ∧ k ≤ x / 2) ∧
    state_rel ac k f f' s t lens 0 ∧ 1 ≤ f ∧ wordSem.cut_envs names s.locals = some envs ∧
    (misc.append bs).length ≤ n ∧ n - (misc.append bs).length ≤ t.bitmaps.length ∧
    HOL.isPREFIX (MAP n2w (misc.append bs')) (DROP (n - (misc.append bs).length) t.bitmaps) →
    ∃ t5 : stackSem.state α C F, stackSem.evaluate (wlive_prog,t) = (none,t5) ∧
      state_rel ac k 0 0 {wordSem.push_env envs none s with locals := HOL.LN, locals_size := some 0} t5 (f' :: lens) 0 ∧
      state_rel ac k f f' s t5 lens 0 ∧ t5.stack.length = t.stack.length ∧ t5.stack_space = t.stack_space ∧
      ∀ i, i ≠ k → stackSem.get_var i t5 = stackSem.get_var i t
  alloc : ∀ (ac : asm.asm_config) (k f f' : Nat) (c : HOL.word α)
    (names : wordLang.cutsets) (s s1 : wordSem.state α (Nat × C) F) (t5 : stackSem.state α C F)
    (res : Option (wordSem.result α))
    (envs : HOL.num_map (wordSem.word_loc α) × HOL.num_map (wordSem.word_loc α)) (lens : List Nat),
    wordSem.alloc c names s = (res,s1) ∧
    (∀ x, HOL.IN x (sptree.domain names.1) → HOL.EVEN x ∧ k ≤ x / 2) ∧
    (∀ x, HOL.IN x (sptree.domain names.2) → HOL.EVEN x ∧ k ≤ x / 2) ∧ 1 ≤ f ∧
    state_rel ac k f f' s t5 lens 0 ∧ state_rel ac k 0 0
      {wordSem.push_env envs none s with locals := HOL.LN, locals_size := some 0} t5 (f' :: lens) 0 ∧
    wordSem.cut_envs names s.locals = some envs ∧ res ≠ some .Error →
      ∃ t1 res1,
        stackSem.alloc c t5 = (res1,t1) ∧
        (res = none → res1 = none ∧ state_rel ac k f f' s1 t1 lens 0 ∧ t1.stack.length = t5.stack.length ∧ t1.stack_space = t5.stack_space) ∧
        (res ≠ none → res = some .NotEnoughSpace ∧ res1 = some (.Halt (wordSem.Word 1)) ∧ s1.clock = t1.clock ∧ s1.ffi = t1.ffi)
  alloc2 : ∀ (ac : asm.asm_config) (k : Nat) (c : HOL.word α)
    (names : wordLang.cutsets) (s s1 : wordSem.state α (Nat × C) F) (t : stackSem.state α C F)
    (res : Option (wordSem.result α)) (lens : List Nat),
    wordSem.alloc c names s = (res,s1) ∧ state_rel ac k 0 0 s t lens 0 ∧
    sptree.domain names.1 = HOL.EMPTY ∧ sptree.domain names.2 = HOL.EMPTY ∧ res ≠ some .Error →
      ∃ t1 res1, stackSem.alloc c t = (res1,t1) ∧
        (res = none → res1 = none ∧ state_rel ac k 0 0 s1 t1 lens 0 ∧ t1.stack.length = t.stack.length ∧ t1.stack_space = t.stack_space) ∧
        (res ≠ none → res = some .NotEnoughSpace ∧ res1 = some (.Halt (wordSem.Word 1)) ∧ s1.clock = t1.clock ∧ s1.ffi = t1.ffi)

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s s1 s2 : wordSem.state α (Nat × C) F} {t t' t1 : stackSem.state α C F}

/-- Saved variables live in the stack frame. -/
theorem SRel.names_hi (h : SRel ac k f f' s t lens extra) {names : wordLang.cutsets} {envs}
    (hc : wordSem.cut_envs names s.locals = some envs) (hn : wordLang.every_name (fun x => x ≥ 2*k) names) :
    (∀ x, HOL.IN x (sptree.domain names.1) → HOL.EVEN x ∧ k ≤ x / 2 ∧ x / 2 < k + f') ∧
    (∀ x, HOL.IN x (sptree.domain names.2) → HOL.EVEN x ∧ k ≤ x / 2 ∧ x / 2 < k + f') := by
  obtain ⟨_, h1, h2⟩ := cut_envs_get hc
  obtain ⟨h3, h4⟩ := names_get hn
  have key : ∀ x, x ≥ 2*k → (sptree.lookup x s.locals).isSome → HOL.EVEN x ∧ k ≤ x / 2 ∧ x / 2 < k + f' := by
    intro x hx hl
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨g1, g2⟩ := h.locals x v hv
    rw [if_neg (by omega)] at g2
    exact ⟨g1, by omega, g2.2⟩
  constructor
  · intro x hx
    have hx := Option.isSome_iff_exists.2 ((Aux.domain_iff _ _).1 hx)
    exact key x (h3 x hx) (h1 x hx)
  · intro x hx
    have hx := Option.isSome_iff_exists.2 ((Aux.domain_iff _ _).1 hx)
    exact key x (h4 x hx) (h2 x hx)

theorem wLive_run (hy : Hyps α C F) (h : SRel ac k f f' s t lens 0) {names : wordLang.cutsets} {envs}
    (hc : wordSem.cut_envs names s.locals = some envs) (hn : wordLang.every_name (fun x => x ≥ 2*k) names)
    (hf : 1 ≤ f) {bs : misc.app_list Nat × Nat}
    (hb : BM bs (wLive (asm.isa_bits ac) names bs (k,f,f')).2 t) :
    ∃ t5 : stackSem.state α C F, stackSem.evaluate ((wLive (asm.isa_bits ac) names bs (k,f,f')).1,t) = (none,t5) ∧
      SRel ac k 0 0 {wordSem.push_env envs none s with locals := HOL.LN, locals_size := some 0} t5 (f' :: lens) 0 ∧
      SRel ac k f f' s t5 lens 0 ∧ t5.stack.length = t.stack.length ∧ t5.stack_space = t.stack_space ∧
      ∀ i, i ≠ k → stackSem.get_var i t5 = stackSem.get_var i t := by
  obtain ⟨n1, n2⟩ := h.names_hi hc hn
  obtain ⟨t5, e, r1, r2, r3⟩ := hy.wLive ac names bs.1 _ bs.2 _ k f f' _ s t lens envs
    ⟨rfl, fun x hx => ⟨(n1 x hx).1, (n1 x hx).2.1⟩, fun x hx => ⟨(n2 x hx).1, (n2 x hx).2.1⟩, srel_iff.2 h, hf, hc, hb⟩
  exact ⟨t5, e, srel_iff.1 r1, srel_iff.1 r2, r3⟩

theorem comp_Alloc (ac : asm_config) (perf : Bool) (n : Nat) (ns : wordLang.cutsets)
    (bs : misc.app_list Nat × Nat) (kf : Nat × Nat × Nat) : comp ac perf (.Alloc n ns) bs kf =
    (.Seq (wLive (asm.isa_bits ac) ns bs kf).1 (.Alloc 1),(wLive (asm.isa_bits ac) ns bs kf).2) := by
  rw [comp.eq_def]

theorem ev_Alloc {w : word α} (hu : t.use_alloc = true) (h : stackSem.get_var 1 t = some (.Word w)) :
    stackSem.evaluate (.Alloc 1,t) = stackSem.alloc w t := by
  rw [stackSem.evaluate]; simp [hu, h]

theorem CC_Alloc (hy : Hyps α C F) (n : Nat) (ns : wordLang.cutsets) : CC ac (.Alloc n ns) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp hf hc hb _ hm
  have hn2 : n = 2 := hp.2.2
  subst hn2
  have hk := h.k4
  rw [comp_Alloc] at hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  rw [wordSem.evaluate] at he
  rcases h1 : wordSem.get_var 2 s with _ | (w | ⟨_,_⟩) <;> simp only [h1] at he <;>
    first | (cases he; exact absurd rfl hr) | skip
  have g1 : stackSem.get_var 1 t = some (.Word w) := h.getLo h1 (by omega)
  rcases hcut : wordSem.cut_envs ns s.locals with _ | envs
  · rw [wordSem.alloc] at he; simp only [hcut] at he; cases he; exact absurd rfl hr
  have fin : ∀ {t1 : stackSem.state α C F} {res1 : Option (stackSem.result α)},
      (res = none → res1 = none ∧ SRel ac k f f' s1 t1 lens 0) →
      (res ≠ none → res = some .NotEnoughSpace ∧ res1 = some (.Halt (wordSem.Word 1)) ∧ s1.clock = t1.clock ∧ s1.ffi = t1.ffi) →
      res1 = res.map compile_result ∧ Good ac k f f' lens s.handler res s1 t1 := by
    intro t1 res1 a1 a2
    rcases res with _ | res
    · exact a1 rfl
    · obtain ⟨b1, b2, b3, b4⟩ := a2 (by simp)
      cases b1
      exact ⟨b2, b4, b3⟩
  have hns : wordLang.every_name (fun x => x ≥ 2*k) ns := hp.2.1
  rcases Nat.eq_zero_or_pos f with h0 | h0
  · subst h0
    have hf0 : f' = 0 := by have := h.f_eq; omega
    subst hf0
    obtain ⟨n1, n2⟩ := h.names_hi hcut hns
    have d1 : sptree.domain ns.1 = HOL.EMPTY := by
      funext x; apply propext
      exact ⟨fun hx => by have := n1 x hx; omega, fun hx => hx.elim⟩
    have d2 : sptree.domain ns.2 = HOL.EMPTY := by
      funext x; apply propext
      exact ⟨fun hx => by have := n2 x hx; omega, fun hx => hx.elim⟩
    obtain ⟨t1, res1, e1, a1, a2⟩ := hy.alloc2 ac k w ns s s1 t res lens ⟨he, srel_iff.2 h, d1, d2, hr⟩
    obtain ⟨rfl, g⟩ := fin (t1 := t1) (fun hh => ⟨(a1 hh).1, srel_iff.1 (a1 hh).2.1⟩) a2
    refine .of_eval ?_ g
    show stackSem.evaluate (.Seq .Skip _,t) = _
    rw [ev_Skip_Seq, ev_Alloc h.use_alloc g1, e1]
  · obtain ⟨t5, e5, r1, r2, _, _, r5⟩ := wLive_run hy h hcut hns h0 hb
    obtain ⟨n1, n2⟩ := h.names_hi hcut hns
    obtain ⟨t1, res1, e1, a1, a2⟩ := hy.alloc ac k f f' w ns s s1 t5 res envs lens
      ⟨he, fun x hx => ⟨(n1 x hx).1, (n1 x hx).2.1⟩, fun x hx => ⟨(n2 x hx).1, (n2 x hx).2.1⟩, h0,
        srel_iff.2 r2, srel_iff.2 r1, hcut, hr⟩
    obtain ⟨rfl, g⟩ := fin (t1 := t1) (fun hh => ⟨(a1 hh).1, srel_iff.1 (a1 hh).2.1⟩) a2
    refine .of_eval ?_ g
    rw [ev_Seq_none e5, ev_Alloc r2.use_alloc (by rw [r5 1 (by omega)]; exact g1), e1]

end
end Aux.M13PartM
