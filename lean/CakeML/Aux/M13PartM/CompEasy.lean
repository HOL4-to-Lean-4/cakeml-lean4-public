/-
  The simple cases of `comp_correct`.
-/
import CakeML.Aux.M13PartM.CompDefs
import CakeML.Aux.M12PartC.Eval

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s s1 s2 : wordSem.state α (Nat × C) F} {t t' t1 : stackSem.state α C F}

theorem Runs.of_sim {hd : Nat} {p} (h : Sim ac k f f' lens p s1 t) : Runs ac k f f' lens hd none s1 p t := by
  obtain ⟨t', e, h1, _⟩ := h
  exact .of_eval e h1

theorem fdomsub_get {β γ : Type} {m : HOL.fmap β γ} {h n : β} {w : γ}
    (e : HOL.FLOOKUP (HOL.fdomsub m h) n = some w) : HOL.FLOOKUP m n = some w := by
  unfold HOL.FLOOKUP HOL.fdomsub at e
  rw [Aux.look_DRESTRICT] at e
  split at e
  · exact e
  · cases e

theorem wexp_var (n : Nat) (s : wordSem.state α (Nat × C) F) :
    wordSem.word_exp s (.Var n) = wordSem.get_var n s := by rw [wordSem.word_exp]

section
variable (ac : asm_config) (perf : Bool) (bs : misc.app_list Nat × Nat) (kf : Nat × Nat × Nat)

theorem comp_OpCurrHeap (b : asm.binop) (dst src : Nat) : comp ac perf (.OpCurrHeap b dst src) bs kf =
    (wStackLoad (wReg1 src kf).1 (wRegWrite1 (fun d => .OpCurrHeap b d (wReg1 src kf).2) dst kf),bs) := by
  rw [comp.eq_def]
theorem comp_Set {name : store_name} (h : name ≠ .BitmapBase) (n : Nat) : comp ac perf (.Set name (.Var n)) bs kf =
    (wStackLoad (wReg1 n kf).1 (.Set name (wReg1 n kf).2),bs) := by
  rw [comp.eq_def]; dsimp only; rw [if_neg h]
theorem comp_DataBufferWrite (r1 r2 : Nat) : comp ac perf (.DataBufferWrite r1 r2) bs kf =
    (wStackLoad ((wReg1 r1 kf).1 ++ (wReg2 r2 kf).1) (.DataBufferWrite (wReg1 r1 kf).2 (wReg2 r2 kf).2),bs) := by
  rw [comp.eq_def]
theorem comp_PtrEq (dst v1 v2 : Nat) (tw fw : Int) : comp ac perf (.PtrEq dst v1 v2 tw fw) bs kf =
    (wStackLoad ((wReg1 v1 kf).1 ++ (wReg2 v2 kf).1)
      (wRegWrite1 (fun d => .If .Equal (wReg1 v1 kf).2 (.Reg (wReg2 v2 kf).2) (.Inst (.Const d tw)) (.Inst (.Const d fw))) dst kf),bs) := by
  rw [comp.eq_def]
theorem comp_ShareInst (op : memop) (v : Nat) (e : wordLang.exp) (a : addr) (h : wordLang.exp_to_addr e = some a) :
    comp ac perf (.ShareInst op v e) bs kf = (wShareInst op v a kf,bs) := by
  rw [comp.eq_def]; dsimp only; rw [h]
theorem comp_Seq (p1 p2 : wordLang.prog) : comp ac perf (.Seq p1 p2) bs kf =
    (.Seq (comp ac perf p1 bs kf).1 (comp ac perf p2 (comp ac perf p1 bs kf).2 kf).1,
      (comp ac perf p2 (comp ac perf p1 bs kf).2 kf).2) := by
  rw [comp.eq_def]
theorem comp_Loop (a b : HOL.num_set) (p : wordLang.prog) : comp ac perf (.Loop a p b) bs kf =
    (.Loop (comp ac perf p bs kf).1,(comp ac perf p bs kf).2) := by
  rw [comp.eq_def]
theorem comp_IfReg (c : asm.cmp) (r r0 : Nat) (p1 p2 : wordLang.prog) : comp ac perf (.If c r (.Reg r0) p1 p2) bs kf =
    (wStackLoad ((wReg1 r kf).1 ++ (wReg2 r0 kf).1) (.If c (wReg1 r kf).2 (.Reg (wReg2 r0 kf).2)
      (comp ac perf p1 bs kf).1 (comp ac perf p2 (comp ac perf p1 bs kf).2 kf).1),
      (comp ac perf p2 (comp ac perf p1 bs kf).2 kf).2) := by
  rw [comp.eq_def]
theorem comp_IfImm (c : asm.cmp) (r : Nat) (i : Int) (p1 p2 : wordLang.prog) : comp ac perf (.If c r (.Imm i) p1 p2) bs kf =
    (if ac.valid_imm (.inr c) i then
      wStackLoad (wReg1 r kf).1 (.If c (wReg1 r kf).2 (.Imm i)
        (comp ac perf p1 bs kf).1 (comp ac perf p2 (comp ac perf p1 bs kf).2 kf).1)
     else .Seq (.Inst (.Const (kf.1+1) i)) (wStackLoad (wReg1 r kf).1 (.If c (wReg1 r kf).2 (.Reg (kf.1+1))
        (comp ac perf p1 bs kf).1 (comp ac perf p2 (comp ac perf p1 bs kf).2 kf).1)),
      (comp ac perf p2 (comp ac perf p1 bs kf).2 kf).2) := by
  rw [comp.eq_def]; dsimp only; split <;> rfl
end

theorem CC_Skip : CC ac .Skip s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h _ _ hc _ _ _
  rw [wordSem.evaluate] at he; cases he
  rw [comp.eq_def] at hc; cases hc
  exact .of_eval (ev_Skip t) h

theorem CC_Break (n : Nat) : CC ac (.Break n) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h _ _ hc _ _ _
  rw [wordSem.evaluate] at he; cases he
  rw [comp.eq_def] at hc; cases hc
  exact .of_eval (t1 := t) (by rw [stackSem.evaluate]; rfl) h

theorem CC_Continue (n : Nat) : CC ac (.Continue n) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h _ _ hc _ _ _
  rw [wordSem.evaluate] at he; cases he
  rw [comp.eq_def] at hc; cases hc
  exact .of_eval (t1 := t) (by rw [stackSem.evaluate]; rfl) h

theorem CC_Tick : CC ac .Tick s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h _ _ hc _ _ _
  rw [wordSem.evaluate] at he
  rw [comp.eq_def] at hc; cases hc
  have hk := h.clock
  split at he
  · rename_i h0
    cases he
    refine .of_eval (t1 := stackSem.empty_env t) (by rw [stackSem.evaluate, if_pos (hk ▸ h0)]; rfl) ?_
    exact ⟨(flush_ffi s).trans h.ffi.symm, (flush_clock s).trans hk⟩
  · rename_i h0
    cases he
    refine .of_eval (t1 := stackSem.dec_clock t) (by rw [stackSem.evaluate, if_neg (hk ▸ h0)]; rfl) ?_
    have := h.setClock (s.clock - 1)
    unfold stackSem.dec_clock wordSem.dec_clock
    rw [← hk]; exact this

theorem CC_Inst (i : asm.inst) : CC ac (.Inst i) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp _ hc _ _ hm
  rw [wordSem.evaluate] at he
  rw [comp.eq_def] at hc; cases hc
  rcases hi : wordSem.inst i s with _ | s'
  · simp only [hi] at he; cases he; exact absurd rfl hr
  · simp only [hi] at he; cases he
    exact .of_sim (wInst_sim i h hi hp.1 hm hp.2.2)

theorem CC_Assign (v : Nat) (e : wordLang.exp) : CC ac (.Assign v e) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h _ hf
  exact absurd hf (by simp [wordConvs.flat_exp_conventions])

theorem CC_Store (v : Nat) (e : wordLang.exp) : CC ac (.Store e v) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h _ hf
  exact absurd hf (by simp [wordConvs.flat_exp_conventions])

theorem CC_MT (p : wordLang.prog) : CC ac (.MustTerminate p) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h
  rw [Aux.M12PartC.ev_MT, if_pos h.termdep] at he
  cases he; exact absurd rfl hr

theorem CC_Get (v : Nat) (name : store_name) : CC ac (.Get v name) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp _ hc _ _ hm
  rw [wordSem.evaluate] at he
  rw [comp.eq_def] at hc; cases hc
  rcases hi : wordSem.get_store name s with _ | w
  · simp only [hi] at he; cases he; exact absurd rfl hr
  · simp only [hi] at he; cases he
    have hw : HOL.FLOOKUP t.store name = some w := by
      unfold wordSem.get_store at hi; rw [h.store] at hi; exact fdomsub_get hi
    exact .of_sim (write1 (g := fun r => .Get r name) (ev_Get h.use_store hw) h (even_mod.2 hp.1) hm)

theorem CC_LocValue (r l : Nat) : CC ac (.LocValue r l) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp _ hc _ _ hm
  rw [wordSem.evaluate] at he
  rw [comp.eq_def] at hc; cases hc
  split at he
  · rename_i hl
    cases he
    have hl' : stackSem.loc_check t.code (l,0) := by
      refine .inl ⟨rfl, ?_⟩
      rw [h.code_dom]; exact .inr (.inr hl)
    exact .of_sim (write1 (g := fun r => .LocValue r l 0) (ev_LocValue hl') h (even_mod.2 hp.1) hm)
  · cases he; exact absurd rfl hr

theorem SRel.setStore (h : SRel ac k f f' s t lens extra) {v : store_name} (hv : v ≠ stackLang.Handler) (x) :
    SRel ac k f f' (wordSem.set_store v x s) (stackSem.set_store v x t) lens extra :=
  srel_iff.1 (state_rel_set_store ⟨srel_iff.2 h, hv⟩)

theorem CC_Set (name : store_name) (e : wordLang.exp) : CC ac (.Set name e) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp hf hc _ _ hm
  rw [wordSem.evaluate] at he
  split at he
  · cases he; exact absurd rfl hr
  rename_i hn
  have hn := not_or.1 hn
  rcases e with _ | n | _ | _ | _ | _ <;>
    first | (simp [wordConvs.flat_exp_conventions] at hf; done) | skip
  rw [comp_Set _ _ _ _ hn.2] at hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  rw [wexp_var] at he
  rcases hi : wordSem.get_var n s with _ | w
  · simp only [hi] at he; cases he; exact absurd rfl hr
  · simp only [hi] at he; cases he
    obtain ⟨t2, e1, s2, f2, _, _, g⟩ := load1 h hi
    exact .of_eval (t1 := stackSem.set_store name w t2)
      (by rw [e1, ev_Set s2.use_store g]; rfl) (s2.setStore hn.1 w)

theorem CC_OpCurrHeap (b : asm.binop) (dst src : Nat) : CC ac (.OpCurrHeap b dst src) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp hf hc _ _ hm
  have hm := lt_max hm
  rw [wordSem.evaluate] at he
  rw [comp_OpCurrHeap] at hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  rcases hi : wordSem.get_var src s with _ | (x | ⟨a,c⟩)
  · simp [wordSem.word_exp, wordSem.the_words, hi] at he; obtain ⟨rfl, _⟩ := he; exact absurd rfl hr
  · rcases hs : wordSem.get_store .CurrHeap s with _ | (y | ⟨a,c⟩)
    · simp [wordSem.word_exp, wordSem.the_words, hi, hs] at he; obtain ⟨rfl, _⟩ := he; exact absurd rfl hr
    · rcases ho : wordSem.word_op b [x,y] with _ | z
      · simp [wordSem.word_exp, wordSem.the_words, hi, hs, ho] at he; obtain ⟨rfl, _⟩ := he; exact absurd rfl hr
      · simp [wordSem.word_exp, wordSem.the_words, hi, hs, ho] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨t2, e1, s2, f2, _, _, g⟩ := load1 h hi
        have hw : HOL.FLOOKUP t2.store .CurrHeap = some (.Word y) := by
          unfold wordSem.get_store at hs; rw [s2.store] at hs; exact fdomsub_get hs
        have e2 : ∀ r, stackSem.evaluate (.OpCurrHeap b r (wReg1 src (k,f,f')).2,t2) =
            (none,stackSem.set_var r (.Word z) t2) := by
          intro r
          rw [stackSem.evaluate]
          simp [s2.use_store, stackSem.word_exp, g, hw, ho]
        obtain ⟨t3, e3, s3, _⟩ := write1 (g := fun d => .OpCurrHeap b d (wReg1 src (k,f,f')).2) (e2 _) s2
          (even_mod.2 hp.1.1) hm.1
        exact .of_eval (by rw [e1]; exact e3) s3
    · simp [wordSem.word_exp, wordSem.the_words, hi, hs] at he; obtain ⟨rfl, _⟩ := he; exact absurd rfl hr
  · simp [wordSem.word_exp, wordSem.the_words, hi] at he; obtain ⟨rfl, _⟩ := he; exact absurd rfl hr

theorem buffer_write_size {β γ : Type} {cb cb' : wordSem.buffer β γ} {w b} (h : wordSem.buffer_write cb w b = some cb') :
    cb'.buffer.length + cb'.space_left = cb.buffer.length + cb.space_left := by
  unfold wordSem.buffer_write at h
  split at h
  · rename_i h1
    cases h
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · cases h

theorem CC_DataBufferWrite (r1 r2 : Nat) : CC ac (.DataBufferWrite r1 r2) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp hf hc _ _ hm
  rw [wordSem.evaluate] at he
  rw [comp_DataBufferWrite] at hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  rcases h1 : wordSem.get_var r1 s with _ | (w1 | ⟨a,c⟩) <;> rcases h2 : wordSem.get_var r2 s with _ | (w2 | ⟨a',c'⟩) <;>
    simp only [h1, h2] at he <;> first | (cases he; exact absurd rfl hr) | skip
  rcases hb : wordSem.buffer_write s.data_buffer w1 w2 with _ | db <;> simp only [hb] at he <;> cases he
  · exact absurd rfl hr
  obtain ⟨t2, e1, s2, f2, _, g1, g2⟩ := load12 h h1 h2
  refine .of_eval (t1 := {t2 with data_buffer := db}) ?_ ?_
  · rw [e1, stackSem.evaluate]
    simp [s2.use_stack, g1, g2, s2.data_buffer, hb]
  · have := buffer_write_size hb
    have h3 := s2.bufs
    exact { s2 with data_buffer := rfl, bufs := by dsimp only; omega }

theorem CC_PtrEq (dst v1 v2 : Nat) (tw fw : Int) : CC ac (.PtrEq dst v1 v2 tw fw) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp hf hc _ _ hm
  rw [wordSem.evaluate] at he
  rw [comp_PtrEq] at hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  have hm := (lt_max hm).1
  rcases h1 : wordSem.get_var v1 s with _ | (w1 | ⟨a,c⟩) <;> rcases h2 : wordSem.get_var v2 s with _ | (w2 | ⟨a',c'⟩) <;>
    simp only [h1, h2] at he <;> first | (cases he; exact absurd rfl hr) | skip
  simp only [h.ptr] at he
  cases he
  obtain ⟨t2, e1, s2, f2, _, g1, g2⟩ := load12 h h1 h2
  have e2 : ∀ r, stackSem.evaluate (.If .Equal (wReg1 v1 (k,f,f')).2 (.Reg (wReg2 v2 (k,f,f')).2)
      (.Inst (.Const r tw)) (.Inst (.Const r fw)),t2) =
        (none,stackSem.set_var r (.Word (i2w (if w1 = w2 then tw else fw))) t2) := by
    intro r
    rw [stackSem.evaluate]
    simp only [g1, stackSem.get_var_imm, g2, wordSem.word_cmp]
    by_cases hw : w1 = w2
    · simp [hw]; exact ev_const_inst _ _ _
    · simp [hw]; exact ev_const_inst _ _ _
  obtain ⟨t3, e3, s3, _⟩ := write1 (g := fun d => .If .Equal (wReg1 v1 (k,f,f')).2 (.Reg (wReg2 v2 (k,f,f')).2)
      (.Inst (.Const d tw)) (.Inst (.Const d fw))) (e2 _) s2 (even_mod.2 hp.1.1) hm
  exact .of_eval (by rw [e1]; exact e3) s3

theorem share_var {op : memop} {v ad : Nat} (s : wordSem.state α (Nat × C) F) {res}
    (h : wordSem.evaluate (.ShareInst op v (.Var ad),s) = (res,s1)) (hr : res ≠ some .Error) :
    wordSem.evaluate (.ShareInst op v (.Op .Add [.Var ad,.Const 0]),s) = (res,s1) := by
  obtain ⟨w, hw, h2⟩ := ShareInst_inv h hr
  rw [wexp_var] at hw
  rw [wordSem.evaluate]
  have : wordSem.word_exp s (.Op .Add [.Var ad,.Const 0]) = some (.Word w) := by
    simp [wordSem.word_exp, wordSem.the_words, wordSem.word_op, hw, i2w_zero]
  simp only [this]; exact h2

theorem share_runs {op : memop} {v ad : Nat} {offset : Int} {res} {hd : Nat}
    (h1 : wordSem.evaluate (.ShareInst op v (.Op .Add [.Var ad,.Const offset]),s) = (res,s1))
    (hr : res ≠ some .Error) (h : SRel ac k f f' s t lens 0) (he : EVEN v) (hv : v < 2*f'+2*k) :
    Runs ac k f f' lens hd res s1 (wShareInst op v (.Addr ad offset) (k,f,f')) t := by
  have H : ∃ t1, stackSem.evaluate (wShareInst op v (.Addr ad offset) (k,f,f'),{t with clock := 1+t.clock}) =
      (OPTION_MAP compile_result res,t1) ∧
      ((∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock) ∨
       (res = none ∧ SRel ac k f f' s1 t1 lens 0 ∧ t1.bitmaps = t.bitmaps ∧ t1.code = t.code)) := by
    rcases load_or_store op with hop | hop
    · exact ShareInst_Load hop h1 hr h he hv
    · exact ShareInst_Store hop h1 hr h
  obtain ⟨t1, e, h3⟩ := H
  refine .of_eval1 (ck := 1) (t1 := t1) ?_ ?_
  · unfold Aux.M13PartM.ack; rw [Nat.add_comm]; exact e
  · rcases h3 with ⟨fv, rfl, h4⟩ | ⟨rfl, h4, _⟩
    · exact h4
    · exact h4

theorem CC_ShareInst (op : memop) (v : Nat) (e : wordLang.exp) : CC ac (.ShareInst op v e) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp hf hc _ _ hm
  have hm1 : v < 2*f'+2*k := (lt_max hm).1
  have hv := even_mod.2 hp.1.1
  have H : (∃ ad, e = .Var ad) ∨ ∃ ad c, e = .Op .Add [.Var ad,.Const c] := by
    unfold wordConvs.flat_exp_conventions at hf
    split at hf <;> first | exact hf.elim | skip
    all_goals first
      | (rename_i heq; injection heq with _ _ h3; exact .inl ⟨_, h3⟩)
      | (rename_i heq; injection heq with _ _ h3; exact .inr ⟨_, _, h3⟩)
      | (rename_i heq; cases heq; done)
      | (rename_i h5 _ _ _ _ _; exact (h5 _ _ _ rfl).elim)
      | (simp_all; done)
  rcases H with ⟨ad, rfl⟩ | ⟨ad, c, rfl⟩
  · rw [comp_ShareInst _ _ _ _ _ _ _ (.Addr ad 0) rfl] at hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    exact share_runs (share_var s he hr) hr h hv hm1
  · rw [comp_ShareInst _ _ _ _ _ _ _ (.Addr ad c) rfl] at hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    exact share_runs he hr h hv hm1

/-! ### composition -/

theorem ev_handler {p : wordLang.prog} (he : wordSem.evaluate (p,s) = (none,s1)) :
    s1.handler = s.handler := by
  haveI := (st_nonempty s).1; haveI := (st_nonempty s).2
  have := wordProps.evaluate_stack_swap p s
  rw [he] at this; exact this.2.1

theorem ev_handler_cont {p : wordLang.prog} {n} (he : wordSem.evaluate (p,s) = (some (.Continue n),s1)) :
    s1.handler = s.handler := by
  haveI := (st_nonempty s).1; haveI := (st_nonempty s).2
  have := wordProps.evaluate_stack_swap p s
  rw [he] at this; exact this.2.1

theorem Runs.hd {h h' res p} (r : Runs ac k f f' lens h res s1 p t) (e : h' = h) :
    Runs ac k f f' lens h' res s1 p t := e ▸ r

theorem CC_Seq {p q : wordLang.prog} (hp : CC ac p s)
    (hq : ∀ s1 : wordSem.state α (Nat × C) F, s1.termdep = s.termdep → s1.clock ≤ s.clock → CC ac q s1) :
    CC ac (.Seq p q) s := by
  intro k f f' res s2 t bs bs' sprog lens he hr h hpo hf hc hb hl hm
  have hm := lt_max hm
  rw [comp_Seq] at hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
  have x1 := ext_comp ac false p bs (k,f,f')
  have x2 := ext_comp ac false q (comp ac false p bs (k,f,f')).2 (k,f,f')
  obtain ⟨l1, l2⟩ := lab_seq hl
  rw [Aux.M12PartC.ev_Seq] at he
  have hck := Aux.M12PartC.evaluate_ck p s
  rcases h1 : wordSem.evaluate (p,s) with ⟨r1, s1⟩
  rw [h1] at he hck
  have pc : wordConvs.post_alloc_conventions (dimindex α) k p := ⟨hpo.1.1, hpo.2.1.1, hpo.2.2.1⟩
  have qc : wordConvs.post_alloc_conventions (dimindex α) k q := ⟨hpo.1.2, hpo.2.1.2, hpo.2.2.2⟩
  split at he
  · rename_i hn
    have hn : r1 = none := hn
    subst hn
    have r := hp k f f' none s1 t bs _ _ lens h1 (by simp) h pc hf.1 rfl (hb.left x2) l1 hm.1
    refine r.seq he fun t1 g h2 => ?_
    exact ((hq s1 hck.2 hck.1) k f f' res s2 t1 _ _ _ lens he hr h2 qc hf.2 rfl ((hb.right x1).gr g)
      (l2.gr g) hm.2).hd (ev_handler h1).symm
  · rename_i hn
    cases he
    obtain ⟨r, rfl⟩ := Option.ne_none_iff_exists'.1 hn
    exact (hp k f f' _ _ t bs _ _ lens h1 hr h pc hf.1 rfl (hb.left x2) l1 hm.1).seq_some

theorem CC_If {c : asm.cmp} {r : Nat} {ri : asm.reg_imm} {p q : wordLang.prog} (hp : CC ac p s) (hq : CC ac q s) :
    CC ac (.If c r ri p q) s := by
  intro k f f' res s2 t bs bs' sprog lens he hr h hpo hf hc hb hl hm
  have hm : wordLang.max_var (dimindex α) p < 2*f'+2*k ∧ wordLang.max_var (dimindex α) q < 2*f'+2*k :=
    (lt_max3 hm).2
  have pc : wordConvs.post_alloc_conventions (dimindex α) k p := ⟨hpo.1.2.2.1, hpo.2.1.1, hpo.2.2.1⟩
  have qc : wordConvs.post_alloc_conventions (dimindex α) k q := ⟨hpo.1.2.2.2, hpo.2.1.2, hpo.2.2.2⟩
  have x1 := ext_comp ac false p bs (k,f,f')
  have x2 := ext_comp ac false q (comp ac false p bs (k,f,f')).2 (k,f,f')
  rw [Aux.M12PartC.ev_If] at he
  rcases h1 : wordSem.get_var r s with _ | a
  · simp only [h1] at he; cases he; exact absurd rfl hr
  rcases h2 : wordSem.get_var_imm ri s with _ | b
  · simp only [h1, h2] at he; cases he; exact absurd rfl hr
  rcases h3 : wordSem.word_cmp c a b with _ | d
  · simp only [h1, h2, h3] at he; cases he; exact absurd rfl hr
  simp only [h1, h2, h3] at he
  -- both branches, once the registers are loaded
  have key : ∀ (t2 : stackSem.state α C F) x y, SRel ac k f f' s t2 lens 0 → Gr t t2 →
      stackSem.get_var x t2 = some a → stackSem.get_var_imm y t2 = some b → BM bs bs' t →
      bs' = (comp ac false q (comp ac false p bs (k,f,f')).2 (k,f,f')).2 →
      Lab (comp ac false p bs (k,f,f')).1 t → Lab (comp ac false q (comp ac false p bs (k,f,f')).2 (k,f,f')).1 t →
      Runs ac k f f' lens s.handler res s2 (.If c x y (comp ac false p bs (k,f,f')).1
        (comp ac false q (comp ac false p bs (k,f,f')).2 (k,f,f')).1) t2 := by
    intro t2 x y s2' g gx gy hb e l1 l2
    subst e
    by_cases hd : d
    · rw [if_pos hd] at he
      refine Runs.pre (q := (comp ac false p bs (k,f,f')).1) (t' := t2) (fun c' => ?_)
        (hp k f f' res s2 t2 bs _ _ lens he hr s2' pc hf.1 rfl ((hb.left x2).gr g) (l1.gr g) hm.1)
      rw [stackSem.evaluate]
      have e1 : stackSem.get_var x (Aux.M13PartM.ack c' t2) = some a := gx
      have e2 : stackSem.get_var_imm y (Aux.M13PartM.ack c' t2) = some b := by
        cases y <;> exact gy
      simp only [e1, e2, h3, if_pos hd]
    · rw [if_neg hd] at he
      refine Runs.pre (q := (comp ac false q (comp ac false p bs (k,f,f')).2 (k,f,f')).1) (t' := t2) (fun c' => ?_)
        (hq k f f' res s2 t2 _ _ _ lens he hr s2' qc hf.2 rfl ((hb.right x1).gr g) (l2.gr g) hm.2)
      rw [stackSem.evaluate]
      have e1 : stackSem.get_var x (Aux.M13PartM.ack c' t2) = some a := gx
      have e2 : stackSem.get_var_imm y (Aux.M13PartM.ack c' t2) = some b := by
        cases y <;> exact gy
      simp only [e1, e2, h3, if_neg hd]
  -- loads in front
  have pre : ∀ (l : List (Nat × Nat)) {q : stackLang.prog} {t t2 : stackSem.state α C F},
      (∀ p, stackSem.evaluate (wStackLoad l p,t) = stackSem.evaluate (p,t2)) →
      Runs ac k f f' lens s.handler res s2 q t2 → Runs ac k f f' lens s.handler res s2 (wStackLoad l q) t := by
    intro l q t t2 e r
    refine r.pre fun c' => ?_
    rw [ev_wStackLoad_seq]
    exact ev_Seq_none (ev_ack ((e .Skip).trans (ev_Skip t2)) (by simp) c') q
  cases ri with
  | Reg r0 =>
    rw [comp_IfReg] at hc; obtain ⟨rfl, e⟩ := Prod.mk.inj hc
    obtain ⟨t2, e1, s2', f2, _, g1, g2⟩ := load12 h h1 h2
    have hl := lab_wStackLoad _ hl
    exact pre _ e1 (key t2 _ (.Reg _) s2' f2.gr g1 g2 hb e.symm (fun x hx => hl x (.inl hx)) (fun x hx => hl x (.inr hx)))
  | Imm i =>
    rw [comp_IfImm] at hc; obtain ⟨e0, e⟩ := Prod.mk.inj hc
    split at e0
    · subst e0
      obtain ⟨t2, e1, s2', f2, _, _, g1⟩ := load1 h h1
      have hl := lab_wStackLoad _ hl
      exact pre _ e1 (key t2 _ (.Imm i) s2' f2.gr g1 h2 hb e.symm (fun x hx => hl x (.inl hx)) (fun x hx => hl x (.inr hx)))
    · subst e0
      have h' := h.setHi (Nat.le_succ k) (.Word (i2w i))
      obtain ⟨t2, e1, s2', f2, o, _, g1⟩ := load1 h' h1
      have hl := lab_wStackLoad _ (lab_seq hl).2
      refine Runs.seq_pre (ev_const_inst (k+1) i t) (pre _ e1 (key t2 _ (.Reg (k+1)) s2'
        ((Fr.set _ _ _).trans f2).gr g1 ?_ hb e.symm (fun x hx => hl x (.inl hx)) (fun x hx => hl x (.inr hx))))
      show stackSem.get_var (k+1) t2 = some b
      rw [o _ (by omega), sget_set]; exact h2

end
end Aux.M13PartM
