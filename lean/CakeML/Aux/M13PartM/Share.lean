/-
  Shared memory instructions.
-/
import CakeML.Aux.M13PartM.Regs

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s s1 : wordSem.state α (Nat × C) F} {t : stackSem.state α C F}

theorem SRel.setClock (h : SRel ac k f f' s t lens extra) (c : Nat) :
    SRel ac k f f' {s with clock := c} {t with clock := c} lens extra := { h with clock := rfl }

theorem SRel.setFfi (h : SRel ac k f f' s t lens extra) (nf : ffi.ffi_state F) :
    SRel ac k f f' {s with ffi := nf} {t with ffi := nf} lens extra := { h with ffi := rfl }

theorem flush_ffi {C' : Type} (s : wordSem.state α C' F) : (wordSem.flush_state True s).ffi = s.ffi := by
  simp [wordSem.flush_state]
theorem flush_clock {C' : Type} (s : wordSem.state α C' F) : (wordSem.flush_state True s).clock = s.clock := by
  simp [wordSem.flush_state]

def IsLoad (op : memop) : Prop := op = .Load ∨ op = .Load8 ∨ op = .Load16 ∨ op = .Load32
def IsStore (op : memop) : Prop := op = .Store ∨ op = .Store8 ∨ op = .Store16 ∨ op = .Store32

theorem load_sim {op : memop} {v : Nat} {ad : word α} {res : Option (wordSem.result α)}
    (hop : IsLoad op) (h1 : t.ffi = s.ffi) (h2 : t.sh_mdomain = s.sh_mdomain)
    (h : wordSem.share_inst op v ad s = (res,s1)) (hr : res ≠ some .Error) :
    (∃ fv, res = some (.FinalFFI fv) ∧ s1 = wordSem.flush_state True s ∧
      ∀ r, stackSem.sh_mem_op op r ad t = (some (.FinalFFI fv),t)) ∨
    (∃ nf w, res = none ∧ s1 = wordSem.set_var v (.Word w) {s with ffi := nf} ∧
      ∀ r, stackSem.sh_mem_op op r ad t = (none,stackSem.set_var r (.Word w) {t with ffi := nf})) := by
  rcases hop with rfl | rfl | rfl | rfl <;>
  simp only [wordSem.share_inst, stackSem.sh_mem_op, wordSem.sh_mem_load, wordSem.sh_mem_load_byte,
    wordSem.sh_mem_load16, wordSem.sh_mem_load32, stackSem.sh_mem_load, stackSem.sh_mem_load_byte,
    stackSem.sh_mem_load16, stackSem.sh_mem_load32, h1, h2] at h ⊢
  all_goals
    split at h
    · rename_i hd
      simp only [if_pos hd]
      revert h
      generalize hc : ffi.call_FFI s.ffi _ _ _ = c
      intro h
      cases c with
      | FFI_final e =>
        simp only [wordSem.sh_mem_set_var] at h; cases h
        exact .inl ⟨e, rfl, rfl, fun r => rfl⟩
      | FFI_return nf bs =>
        simp only [wordSem.sh_mem_set_var] at h; cases h
        exact .inr ⟨nf, _, rfl, rfl, fun r => rfl⟩
    · simp only [wordSem.sh_mem_set_var] at h; cases h; exact absurd rfl hr

theorem store_sim {op : memop} {v r : Nat} {ad : word α} {res : Option (wordSem.result α)}
    (hop : IsStore op) (h1 : t.ffi = s.ffi) (h2 : t.sh_mdomain = s.sh_mdomain)
    (hv : ∀ x, wordSem.get_var v s = some x → stackSem.get_var r t = some x)
    (h : wordSem.share_inst op v ad s = (res,s1)) (hr : res ≠ some .Error) :
    (∃ fv, res = some (.FinalFFI fv) ∧ s1 = wordSem.flush_state True s ∧
      stackSem.sh_mem_op op r ad t = (some (.FinalFFI fv),t)) ∨
    (∃ nf, res = none ∧ s1 = {s with ffi := nf} ∧
      stackSem.sh_mem_op op r ad t = (none,{t with ffi := nf})) := by
  rcases hg : wordSem.get_var v s with _ | (w | ⟨a,b⟩)
  · rcases hop with rfl | rfl | rfl | rfl <;> simp only [wordSem.share_inst, hg] at h <;>
      cases h <;> exact absurd rfl hr
  · have hg' := hv _ hg
    rcases hop with rfl | rfl | rfl | rfl <;>
    simp only [wordSem.share_inst, hg, stackSem.sh_mem_op, wordSem.sh_mem_store, wordSem.sh_mem_store_byte,
      wordSem.sh_mem_store16, wordSem.sh_mem_store32, stackSem.sh_mem_store, stackSem.sh_mem_store_byte,
      stackSem.sh_mem_store16, stackSem.sh_mem_store32, hg', h1, h2] at h ⊢
    all_goals
      split at h
      · rename_i hd
        simp only [if_pos hd]
        revert h
        generalize hc : ffi.call_FFI s.ffi _ _ _ = c
        intro h
        cases c with
        | FFI_final e =>
          cases h
          exact .inl ⟨e, rfl, rfl, rfl⟩
        | FFI_return nf bs =>
          cases h
          exact .inr ⟨nf, rfl, rfl, rfl⟩
      · cases h; exact absurd rfl hr
  · rcases hop with rfl | rfl | rfl | rfl <;> simp only [wordSem.share_inst, hg] at h <;>
      cases h <;> exact absurd rfl hr

theorem even2 (v : Nat) : EVEN (2*v) := even_mod.2 (by omega)

theorem share_load_lemma1 {op v ad' res} :
    wordSem.share_inst op (2*v) ad' s = (res,s1) ∧ state_rel ac k f f' s t lens 0 ∧ v < f'+k ∧ k ≤ v ∧
      (op = .Load ∨ op = .Load8 ∨ op = .Load16 ∨ op = .Load32) ∧ res ≠ some .Error →
    ∃ t1, stackSem.sh_mem_op op k ad' t = (OPTION_MAP compile_result res,t1) ∧
      ((∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock) ∨
         (res = none ∧ state_rel ac k f f' s1
         {t1 with stack := LUPDATE (THE (HOL.FLOOKUP t1.regs k)) (t1.stack_space+(f+k-(v+1))) t1.stack} lens 0 ∧
         (∃ x, HOL.FLOOKUP t1.regs k = some x) ∧ t1.stack_space = t.stack_space ∧ t1.stack.length = t.stack.length)) := by
  rintro ⟨h1, h, h3, h4, hop, hr⟩
  have h := srel_iff.1 h
  rcases load_sim hop h.ffi h.sh_mdomain h1 hr with ⟨fv, rfl, rfl, h5⟩ | ⟨nf, w, rfl, rfl, h5⟩
  · exact ⟨t, h5 k, .inl ⟨fv, rfl, (flush_ffi s).trans h.ffi.symm, (flush_clock s).trans h.clock⟩⟩
  · refine ⟨_, h5 k, .inr ⟨rfl, srel_iff.2 ?_, ⟨_, sget_set _ _ _⟩, rfl, rfl⟩⟩
    have h6 := ((h.setFfi nf).setHiSlot (r := 2*v) (.Word w) (even2 v) (by omega) (by omega)).setHi (Nat.le_refl k) (.Word w)
    have e : THE (HOL.FLOOKUP (stackSem.set_var k (.Word w) {t with ffi := nf}).regs k) = .Word w := by
      have : HOL.FLOOKUP (stackSem.set_var k (.Word w) {t with ffi := nf}).regs k = some (.Word w) := sget_set _ _ _
      rw [this]; rfl
    rw [e, Aux.LUPDATE_eq]
    have e2 : f+k-(v+1) = f-1-(2*v/2-k) := by omega
    rw [e2]; exact h6

theorem share_load_lemma2 {op v ad' res} :
    wordSem.share_inst op (2*v) ad' s = (res,s1) ∧ state_rel ac k f f' s t lens 0 ∧ v < k ∧
      (op = .Load ∨ op = .Load8 ∨ op = .Load16 ∨ op = .Load32) ∧ res ≠ some .Error →
    ∃ t1, stackSem.sh_mem_op op v ad' t = (OPTION_MAP compile_result res,t1) ∧
      ((∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock) ∨
       (res = none ∧ state_rel ac k f f' s1 t1 lens 0)) := by
  rintro ⟨h1, h, h3, hop, hr⟩
  have h := srel_iff.1 h
  rcases load_sim hop h.ffi h.sh_mdomain h1 hr with ⟨fv, rfl, rfl, h5⟩ | ⟨nf, w, rfl, rfl, h5⟩
  · exact ⟨t, h5 v, .inl ⟨fv, rfl, (flush_ffi s).trans h.ffi.symm, (flush_clock s).trans h.clock⟩⟩
  · refine ⟨_, h5 v, .inr ⟨rfl, srel_iff.2 ?_⟩⟩
    have h6 := (h.setFfi nf).setLo (r := 2*v) (.Word w) (even2 v) (by omega)
    rwa [show 2*v/2 = v by omega] at h6

theorem share_store_lemma1 {op v ad' res} :
    wordSem.share_inst op (2*v) ad' s = (res,s1) ∧ state_rel ac k f f' s t lens 0 ∧ ¬ v < k ∧
      (op = .Store ∨ op = .Store8 ∨ op = .Store16 ∨ op = .Store32) ∧ res ≠ some .Error →
    ∃ t1, stackSem.sh_mem_op op (k+1) ad'
      {t with regs := HOL.FUPDATE t.regs (k+1, EL (t.stack_space+(f+k-(v+1))) t.stack)} = (OPTION_MAP compile_result res,t1) ∧
      ((∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock) ∨
       (res = none ∧ state_rel ac k f f' s1 t1 lens 0)) := by
  rintro ⟨h1, h, h3, hop, hr⟩
  have h := srel_iff.1 h
  have h' := h.setHi (Nat.le_succ k) (EL (t.stack_space+(f+k-(v+1))) t.stack)
  have hv : ∀ x, wordSem.get_var (2*v) s = some x →
      stackSem.get_var (k+1) (stackSem.set_var (k+1) (EL (t.stack_space+(f+k-(v+1))) t.stack) t) = some x := by
    intro x hx
    rw [sget_set, show f+k-(v+1) = f-1-(2*v/2-k) by omega, EL_get (h.getHi hx (by omega)).2]
  rcases store_sim hop h'.ffi h'.sh_mdomain hv h1 hr with ⟨fv, rfl, rfl, h5⟩ | ⟨nf, rfl, rfl, h5⟩
  · exact ⟨_, h5, .inl ⟨fv, rfl, (flush_ffi s).trans h'.ffi.symm, (flush_clock s).trans h'.clock⟩⟩
  · exact ⟨_, h5, .inr ⟨rfl, srel_iff.2 (h'.setFfi nf)⟩⟩

theorem share_store_lemma2 {op v ad' res} :
    wordSem.share_inst op (2*v) ad' s = (res,s1) ∧ state_rel ac k f f' s t lens 0 ∧ v < k ∧
      (op = .Store ∨ op = .Store8 ∨ op = .Store16 ∨ op = .Store32) ∧ res ≠ some .Error →
    ∃ t1, stackSem.sh_mem_op op v ad' t = (OPTION_MAP compile_result res,t1) ∧
      ((∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock) ∨
       (res = none ∧ state_rel ac k f f' s1 t1 lens 0)) := by
  rintro ⟨h1, h, h3, hop, hr⟩
  have h := srel_iff.1 h
  have hv : ∀ x, wordSem.get_var (2*v) s = some x → stackSem.get_var v t = some x := by
    intro x hx
    have := h.getLo hx (by omega)
    rwa [show 2*v/2 = v by omega] at this
  rcases store_sim hop h.ffi h.sh_mdomain hv h1 hr with ⟨fv, rfl, rfl, h5⟩ | ⟨nf, rfl, rfl, h5⟩
  · exact ⟨_, h5, .inl ⟨fv, rfl, (flush_ffi s).trans h.ffi.symm, (flush_clock s).trans h.clock⟩⟩
  · exact ⟨_, h5, .inr ⟨rfl, srel_iff.2 (h.setFfi nf)⟩⟩

theorem ev_ShMemOp {op : memop} {r a : Nat} {off : Int} {ad : word α} {t : stackSem.state α C F}
    (h : stackSem.word_exp t (.Op .Add [.Var a,.Const off]) = some ad) (hc : t.clock ≠ 0) :
    stackSem.evaluate (.ShMemOp op r (.Addr a off),t) = stackSem.sh_mem_op op r ad (stackSem.dec_clock t) := by
  rw [stackSem.evaluate]; simp only [h, if_neg hc]

theorem wShareInst_load {op : memop} (hop : IsLoad op) (v ad : Nat) (off : Int) (kf : Nat × Nat × Nat) :
    wShareInst op v (.Addr ad off) kf =
      wStackLoad (wReg1 ad kf).1 (wRegWrite1 (fun r => .ShMemOp op r (.Addr (wReg1 ad kf).2 off)) v kf) := by
  rcases hop with rfl | rfl | rfl | rfl <;> rfl

theorem wShareInst_store {op : memop} (hop : IsStore op) (v ad : Nat) (off : Int) (kf : Nat × Nat × Nat) :
    wShareInst op v (.Addr ad off) kf =
      wStackLoad ((wReg1 ad kf).1 ++ (wReg2 v kf).1) (.ShMemOp op (wReg2 v kf).2 (.Addr (wReg1 ad kf).2 off)) := by
  rcases hop with rfl | rfl | rfl | rfl <;> rfl

theorem ShareInst_inv {op : memop} {v : Nat} {e} {res : Option (wordSem.result α)}
    (h : wordSem.evaluate (.ShareInst op v e,s) = (res,s1)) (hr : res ≠ some .Error) :
    ∃ w, wordSem.word_exp s e = some (.Word w) ∧ wordSem.share_inst op v w s = (res,s1) := by
  rw [wordSem.evaluate] at h
  rcases he : wordSem.word_exp s e with _ | (w | ⟨a,b⟩) <;> simp only [he] at h
  · cases h; exact absurd rfl hr
  · exact ⟨w, rfl, h⟩
  · cases h; exact absurd rfl hr

theorem share_get_of_store {op : memop} (hop : IsStore op) {v : Nat} {w : word α} {res : Option (wordSem.result α)}
    (h : wordSem.share_inst op v w s = (res,s1)) (hr : res ≠ some .Error) :
    ∃ x, wordSem.get_var v s = some x := by
  rcases hg : wordSem.get_var v s with _ | x
  · rcases hop with rfl | rfl | rfl | rfl <;> simp only [wordSem.share_inst, hg] at h <;>
      cases h <;> exact absurd rfl hr
  · exact ⟨x, rfl⟩

/-- One clock tick for `ShMemOp`. -/
theorem SRel.dec1 {t' : stackSem.state α C F} (h : SRel ac k f f' s t lens extra)
    (h' : SRel ac k f f' {s with clock := 1 + t.clock} t' lens extra) :
    t'.clock ≠ 0 ∧ SRel ac k f f' s (stackSem.dec_clock t') lens extra := by
  have hc := h'.clock
  have hc : 1 + t.clock = t'.clock := hc
  refine ⟨by omega, ?_⟩
  have h2 := h'.setClock (t'.clock - 1)
  have e : t'.clock - 1 = s.clock := by rw [h.clock]; omega
  have : {({s with clock := 1 + t.clock} : wordSem.state α (Nat × C) F) with clock := t'.clock - 1} = s := by
    rw [e]
  rw [this] at h2; exact h2

theorem ShareInst_Load {op : memop} {v ad : Nat} {offset : Int} {res} (hop : IsLoad op)
    (h1 : wordSem.evaluate (.ShareInst op v (.Op .Add [.Var ad,.Const offset]),s) = (res,s1))
    (hr : res ≠ some .Error) (h : SRel ac k f f' s t lens 0) (he : EVEN v) (hv : v < 2*f'+2*k) :
    ∃ t1, stackSem.evaluate (wShareInst op v (.Addr ad offset) (k,f,f'),{t with clock := 1+t.clock}) =
      (OPTION_MAP compile_result res,t1) ∧
      ((∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock) ∨
       (res = none ∧ SRel ac k f f' s1 t1 lens 0 ∧ t1.bitmaps = t.bitmaps ∧ t1.code = t.code)) := by
  obtain ⟨w, hw, h2⟩ := ShareInst_inv h1 hr
  obtain ⟨x, hx, hw⟩ := wexp_add hw
  cases hw
  obtain ⟨t', e1, s2, f2, _, _, g1⟩ := load1 (h.setClock (1+t.clock)) (r := ad) hx
  obtain ⟨hc, s3⟩ := h.dec1 s2
  rw [wShareInst_load hop, e1]
  have e3 : ∀ r, stackSem.evaluate (.ShMemOp op r (.Addr (wReg1 ad (k,f,f')).2 offset),t') = _ :=
    fun r => ev_ShMemOp (sexp_add g1) hc
  rcases load_sim hop s3.ffi s3.sh_mdomain h2 hr with ⟨fv, rfl, rfl, h5⟩ | ⟨nf, w, rfl, rfl, h5⟩
  · refine ⟨stackSem.dec_clock t', ?_, .inl ⟨fv, rfl, (flush_ffi s).trans s3.ffi.symm, (flush_clock s).trans s3.clock⟩⟩
    rw [ev_wRegWrite1_seq]
    exact ev_Seq_some ((e3 _).trans (h5 _)) _
  · obtain ⟨t1, h6, h7, h8⟩ := write1 (g := fun r => .ShMemOp op r (.Addr (wReg1 ad (k,f,f')).2 offset))
      (r := v) ((e3 _).trans (h5 _)) (s3.setFfi nf) he hv
    exact ⟨t1, h6, .inr ⟨rfl, h7, h8.bitmaps.trans f2.bitmaps, h8.code.trans f2.code⟩⟩

theorem ShareInst_Store {op : memop} {v ad : Nat} {offset : Int} {res} (hop : IsStore op)
    (h1 : wordSem.evaluate (.ShareInst op v (.Op .Add [.Var ad,.Const offset]),s) = (res,s1))
    (hr : res ≠ some .Error) (h : SRel ac k f f' s t lens 0) :
    ∃ t1, stackSem.evaluate (wShareInst op v (.Addr ad offset) (k,f,f'),{t with clock := 1+t.clock}) =
      (OPTION_MAP compile_result res,t1) ∧
      ((∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock) ∨
       (res = none ∧ SRel ac k f f' s1 t1 lens 0 ∧ t1.bitmaps = t.bitmaps ∧ t1.code = t.code)) := by
  obtain ⟨w, hw, h2⟩ := ShareInst_inv h1 hr
  obtain ⟨x, hx, hw⟩ := wexp_add hw
  cases hw
  obtain ⟨y, hy⟩ := share_get_of_store hop h2 hr
  obtain ⟨t', e1, s2, f2, _, g1, g2⟩ := load12 (h.setClock (1+t.clock)) (r1 := ad) (r2 := v) hx hy
  obtain ⟨hc, s3⟩ := h.dec1 s2
  rw [wShareInst_store hop, e1, ev_ShMemOp (sexp_add g1) hc]
  have hv : ∀ z, wordSem.get_var v s = some z →
      stackSem.get_var (wReg2 v (k,f,f')).2 (stackSem.dec_clock t') = some z := by
    intro z hz; rw [hy] at hz; cases hz; exact g2
  rcases store_sim hop s3.ffi s3.sh_mdomain hv h2 hr with ⟨fv, rfl, rfl, h5⟩ | ⟨nf, rfl, rfl, h5⟩
  · exact ⟨_, h5, .inl ⟨fv, rfl, (flush_ffi s).trans s3.ffi.symm, (flush_clock s).trans s3.clock⟩⟩
  · exact ⟨_, h5, .inr ⟨rfl, s3.setFfi nf, f2.bitmaps, f2.code⟩⟩

theorem evaluate_ShareInst_Load {op v ad offset res} :
    wordSem.evaluate (.ShareInst op (2*v) (.Op .Add [.Var (2*ad),.Const offset]),s) = (res,s1) ∧
      res ≠ some .Error ∧ state_rel ac k f f' s t lens 0 ∧ v < f'+k ∧ ad < f'+k ∧
      (op = .Load ∨ op = .Load8 ∨ op = .Load16 ∨ op = .Load32) →
    ∃ ck t1, stackSem.evaluate (wShareInst op (2*v) (.Addr (2*ad) offset) (k,f,f'),{t with clock := ck+t.clock}) =
      (OPTION_MAP compile_result res,t1) ∧
      ((∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock) ∨
       (res = none ∧ state_rel ac k f f' s1 t1 lens 0)) := by
  rintro ⟨h1, hr, h, hv, _, hop⟩
  obtain ⟨t1, h2, h3⟩ := ShareInst_Load hop h1 hr (srel_iff.1 h) (even2 v) (by omega)
  exact ⟨1, t1, h2, h3.imp id fun ⟨a, b, _⟩ => ⟨a, srel_iff.2 b⟩⟩

theorem evaluate_ShareInst_Store {op v ad offset res} :
    wordSem.evaluate (.ShareInst op (2*v) (.Op .Add [.Var (2*ad),.Const offset]),s) = (res,s1) ∧
      state_rel ac k f f' s t lens 0 ∧ v < f'+k ∧ ad < f'+k ∧ res ≠ some .Error ∧
      (op = .Store ∨ op = .Store8 ∨ op = .Store16 ∨ op = .Store32) →
    ∃ ck t1, stackSem.evaluate (wShareInst op (2*v) (.Addr (2*ad) offset) (k,f,f'),{t with clock := ck+t.clock}) =
      (OPTION_MAP compile_result res,t1) ∧
      ((∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock) ∨
       (res = none ∧ state_rel ac k f f' s1 t1 lens 0)) := by
  rintro ⟨h1, h, hv, _, hr, hop⟩
  obtain ⟨t1, h2, h3⟩ := ShareInst_Store hop h1 hr (srel_iff.1 h)
  exact ⟨1, t1, h2, h3.imp id fun ⟨a, b, _⟩ => ⟨a, srel_iff.2 b⟩⟩

theorem load_or_store (op : memop) : IsLoad op ∨ IsStore op := by
  cases op <;> simp [IsLoad, IsStore]

theorem evaluate_ShareInst_correct_lemma {op v ad offset res} :
    wordSem.evaluate (.ShareInst op (2*v) (.Op .Add [.Var (2*ad),.Const offset]),s) = (res,s1) ∧
      res ≠ some .Error ∧ state_rel ac k f f' s t lens 0 ∧ v < f'+k ∧ ad < f'+k →
    ∃ ck t1, stackSem.evaluate (wShareInst op (2*v) (.Addr (2*ad) offset) (k,f,f'),{t with clock := ck+t.clock}) =
      (OPTION_MAP compile_result res,t1) ∧
      ((res = none ∧ state_rel ac k f f' s1 t1 lens 0) ∨
       (∃ fv, res = some (.FinalFFI fv) ∧ s1.ffi = t1.ffi ∧ s1.clock = t1.clock)) := by
  rintro ⟨h1, hr, h, hv, had⟩
  rcases load_or_store op with hop | hop
  · obtain ⟨ck, t1, h2, h3⟩ := evaluate_ShareInst_Load ⟨h1, hr, h, hv, had, hop⟩
    exact ⟨ck, t1, h2, h3.symm⟩
  · obtain ⟨ck, t1, h2, h3⟩ := evaluate_ShareInst_Store ⟨h1, h, hv, had, hr, hop⟩
    exact ⟨ck, t1, h2, h3.symm⟩

end
end Aux.M13PartM
