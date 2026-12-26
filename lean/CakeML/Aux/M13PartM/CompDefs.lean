/-
  The simulation statement behind `comp_correct`, and how it is threaded.
-/
import CakeML.Aux.M13PartM.AddClock
import CakeML.Aux.M13PartM.Regs
import CakeML.Aux.M13PartM.Share
import CakeML.Aux.M13PartM.Inst
import CakeML.Aux.M13PartM.Push
import CakeML.Aux.M13PartM.Comp
import CakeML.Compiler.Backend.Semantics.WordProps

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

section
variable {α C F : Type}

/-- The stack ran out in stackLang. -/
def Bad (s1 : wordSem.state α (Nat × C) F) (res1 : Option (stackSem.result α)) (t1 : stackSem.state α C F) : Prop :=
  res1 = some (.Halt (.Word 2)) ∧ isPREFIX t1.ffi.io_events s1.ffi.io_events ∧
    s1.stack_max.getD (s1.stack_limit+1) > s1.stack_limit

/-- The relation after a run with result `res`. -/
def Good (ac : asm_config) (k f f' : Nat) (lens : List Nat) (h : Nat) (res : Option (wordSem.result α))
    (s1 : wordSem.state α (Nat × C) F) (t1 : stackSem.state α C F) : Prop :=
  match res with
  | none => SRel ac k f f' s1 t1 lens 0
  | some (.Result _ ys) => SRel ac k 0 0 s1 t1 lens (ys.length-(k-1)) ∧
      ∀ i, i < ys.length → if i+1 < k then HOL.FLOOKUP t1.regs (i+1) = some (EL i ys)
        else misc.LLOOKUP (DROP t1.stack_space t1.stack) (ys.length-(i+1)) = some (EL i ys)
  | some (.Exception _ y) => ∃ l0 l, SRel ac k 0 0 (push_locals l0 l s1) t1 (LASTN (h+1) lens) 0 ∧
      s1.locals = sptree.union (sptree.fromAList l) (sptree.fromAList l0) ∧ HOL.FLOOKUP t1.regs 1 = some y
  | some (.Break _) => SRel ac k f f' s1 t1 lens 0
  | some (.Continue _) => SRel ac k f f' s1 t1 lens 0
  | some .TimeOut | some .NotEnoughSpace | some (.FinalFFI _) | some .Error => s1.ffi = t1.ffi ∧ s1.clock = t1.clock

/-- The code `p` run from `t` simulates the run of `s` to `(res,s1)`. -/
def Runs (ac : asm_config) (k f f' : Nat) (lens : List Nat) (h : Nat) (res : Option (wordSem.result α))
    (s1 : wordSem.state α (Nat × C) F) (p : stackLang.prog) (t : stackSem.state α C F) : Prop :=
  ∃ ck t1 res1, stackSem.evaluate (p,ack ck t) = (res1,t1) ∧
    (Bad s1 res1 t1 ∨ (res1 = res.map compile_result ∧ Good ac k f f' lens h res s1 t1))

/-- The bitmaps made between `bs` and `bs'` are in the state. -/
def BM (bs bs' : misc.app_list Nat × Nat) (t : stackSem.state α C F) : Prop :=
  (misc.append bs.1).length ≤ bs.2 ∧ bs.2 - (misc.append bs.1).length ≤ t.bitmaps.length ∧
    isPREFIX (MAP n2w (misc.append bs'.1)) (DROP (bs.2 - (misc.append bs.1).length) t.bitmaps)

def Lab (p : stackLang.prog) (t : stackSem.state α C F) : Prop :=
  SUBSET (stackSem.get_labels p) (stackSem.loc_check (α := metadata) t.code)

/-- `comp_correct` for one program and state. -/
def CC (ac : asm_config) (v : wordLang.prog) (s : wordSem.state α (Nat × C) F) : Prop :=
  ∀ k f f' res s1 (t : stackSem.state α C F) bs bs' sprog lens,
    wordSem.evaluate (v,s) = (res,s1) → res ≠ some .Error → SRel ac k f f' s t lens 0 →
    wordConvs.post_alloc_conventions (dimindex α) k v → wordConvs.flat_exp_conventions v →
    comp ac false v bs (k,f,f') = (sprog,bs') → BM bs bs' t → Lab sprog t →
    wordLang.max_var (dimindex α) v < 2*f'+2*k →
    Runs ac k f f' lens s.handler res s1 sprog t

theorem Gr.ack (k : Nat) (t : stackSem.state α C F) : Gr t (ack k t) := .of_eq rfl rfl
theorem Fr.gr {t t' : stackSem.state α C F} (h : Fr t t') : Gr t t' := .of_eq h.bitmaps h.code

theorem Lab.gr {p} {t t' : stackSem.state α C F} (h : Lab p t) (g : Gr t t') : Lab p t' :=
  fun x hx => g.loc (h x hx)

theorem BM.gr {bs bs'} {t t' : stackSem.state α C F} (h : BM bs bs' t) (g : Gr t t') : BM bs bs' t' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨ws, hw⟩ := g.1
  refine ⟨h1, by rw [hw, List.length_append]; omega, ?_⟩
  rw [Aux.isPREFIX_iff] at h3 ⊢
  show _ <+: List.drop _ _
  rw [hw, List.drop_append_of_le_length h2]
  exact h3.trans (List.prefix_append _ _)

theorem BM.left {bs b1 bs'} {t : stackSem.state α C F} (h : BM bs bs' t) (e2 : Ext b1 bs') : BM bs b1 t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  rw [Aux.isPREFIX_iff] at h3 ⊢
  obtain ⟨ws, hw, _⟩ := e2
  refine List.IsPrefix.trans ?_ h3
  rw [hw]
  show List.map _ _ <+: List.map _ _
  rw [List.map_append]; exact List.prefix_append _ _

theorem BM.right {bs b1 bs'} {t : stackSem.state α C F} (h : BM bs bs' t) (e1 : Ext bs b1) : BM b1 bs' t := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := e1.len h1
  exact ⟨h4, by omega, by rw [← h5]; exact h3⟩

theorem getD_the (d : Nat) (o : Option Nat) : misc.the d o = o.getD d := by cases o <;> rfl

variable {ac : asm_config} {k f f' : Nat} {lens : List Nat}
variable {s s1 s2 : wordSem.state α (Nat × C) F} {t t' t1 : stackSem.state α C F}

theorem SRel.ack (h : SRel ac k f f' s t lens extra) (c : Nat) :
    SRel ac k f f' {s with clock := s.clock + c} (Aux.M13PartM.ack c t) lens extra :=
  { h with clock := by show s.clock + c = t.clock + c; rw [h.clock] }

theorem st_nonempty (s : wordSem.state α (Nat × C) F) : Nonempty (Nat × C) ∧ Nonempty F :=
  ⟨⟨(s.compile_oracle 0).1⟩, ⟨s.ffi.ffi_state⟩⟩

/-- An overflow stays one when wordLang goes on. -/
theorem Bad.later {p : wordLang.prog} {res res1} (h : Bad s1 res1 t1) (he : wordSem.evaluate (p,s1) = (res,s2)) :
    Bad s2 res1 t1 := by
  haveI := (st_nonempty s1).1; haveI := (st_nonempty s1).2
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := wordProps.evaluate_io_events_mono p s1 s2 res he
  have e2 := wordProps.evaluate_stack_limit_stack_max p s1 s2 res ⟨he, by rw [getD_the]; exact h3⟩
  refine ⟨h1, ?_, by rw [getD_the] at e2; exact e2⟩
  rw [Aux.isPREFIX_iff] at *
  exact h2.trans e1

theorem Bad.congr (h : Bad s1 res1 t1) (e1 : s2.ffi = s1.ffi) (e2 : s2.stack_max = s1.stack_max)
    (e3 : s2.stack_limit = s1.stack_limit) : Bad s2 res1 t1 := by
  unfold Bad at *; rw [e1, e2, e3]; exact h

theorem Bad.ne {res1} (h : Bad s1 res1 t1) : res1 ≠ none ∧ res1 ≠ some .TimeOut := by
  rw [h.1]; exact ⟨by simp, by simp⟩

/-! ### composing runs -/

theorem Runs.of_eval {h res p} {t1} (e : stackSem.evaluate (p,t) = (res.map compile_result,t1))
    (g : Good ac k f f' lens h res s1 t1) : Runs ac k f f' lens h res s1 p t :=
  ⟨0, t1, _, e, .inr ⟨rfl, g⟩⟩

theorem Runs.of_eval1 {h res p} {t1} {ck : Nat} (e : stackSem.evaluate (p,Aux.M13PartM.ack ck t) = (res.map compile_result,t1))
    (g : Good ac k f f' lens h res s1 t1) : Runs ac k f f' lens h res s1 p t :=
  ⟨ck, t1, _, e, .inr ⟨rfl, g⟩⟩

/-- Straight-line code in front that behaves the same for every clock. -/
theorem Runs.pre {h res p q} (e : ∀ c, stackSem.evaluate (p,Aux.M13PartM.ack c t) = stackSem.evaluate (q,Aux.M13PartM.ack c t'))
    (r : Runs ac k f f' lens h res s1 q t') : Runs ac k f f' lens h res s1 p t := by
  obtain ⟨ck, t1, res1, e1, g⟩ := r
  exact ⟨ck, t1, res1, by rw [e, e1], g⟩

theorem Runs.seq_pre {h res p q} (e : stackSem.evaluate (p,t) = (none,t'))
    (r : Runs ac k f f' lens h res s1 q t') : Runs ac k f f' lens h res s1 (.Seq p q) t :=
  r.pre (fun c => ev_Seq_none (ev_ack e (by simp) c) q)

/-- Sequencing after a simulated first part with a normal result. -/
theorem Runs.seq {h h' res p q} {pw : wordLang.prog} (r : Runs ac k f f' lens h none s1 p t)
    (he : wordSem.evaluate (pw,s1) = (res,s2))
    (r2 : ∀ t1, Gr t t1 → SRel ac k f f' s1 t1 lens 0 → Runs ac k f f' lens h' res s2 q t1) :
    Runs ac k f f' lens h' res s2 (.Seq p q) t := by
  obtain ⟨ck, t1, res1, e1, g⟩ := r
  rcases g with g | ⟨rfl, g⟩
  · obtain ⟨r1, hr⟩ : ∃ x, res1 = some x := ⟨_, g.1⟩
    subst hr
    exact ⟨ck, t1, _, ev_Seq_some e1 q, .inl (g.later he)⟩
  · have g1 : Gr t t1 := by
      have := ev_gr p (Aux.M13PartM.ack ck t)
      rw [e1] at this; exact (Gr.ack ck t).trans this
    obtain ⟨c2, t2, res2, e2, g2⟩ := r2 t1 g1 g
    refine ⟨ck + c2, t2, res2, ?_, g2⟩
    rw [← ack_ack, ev_Seq_none (ev_ack e1 (by simp) c2)]
    exact e2

theorem Runs.seq_some {h r} {p q} (r1 : Runs ac k f f' lens h (some r) s1 p t) :
    Runs ac k f f' lens h (some r) s1 (.Seq p q) t := by
  obtain ⟨ck, t1, res1, e1, g⟩ := r1
  have : ∃ x, res1 = some x := by
    rcases g with g | ⟨rfl, g⟩
    · exact ⟨_, g.1⟩
    · exact ⟨_, rfl⟩
  obtain ⟨x, rfl⟩ := this
  exact ⟨ck, t1, _, ev_Seq_some e1 q, g⟩

theorem lab_seq {p q} (h : Lab (.Seq p q) t) : Lab p t ∧ Lab q t :=
  ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩

theorem lab_wStackLoad : ∀ (l : List (Nat × Nat)) {p} {t : stackSem.state α C F}, Lab (wStackLoad l p) t → Lab p t
  | [], _, _, h => h
  | (_, _) :: l, _, _, h => lab_wStackLoad l (lab_seq h).2

theorem max_def (m n : Nat) : HOL.MAX m n = max m n := by
  unfold HOL.MAX; split <;> omega

end
end Aux.M13PartM
