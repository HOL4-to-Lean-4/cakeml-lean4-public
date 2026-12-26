import CakeML.Aux.M13PartF.Knowledge

/-
  Helper lemmas (milestone 13): which parts of the state an instruction can change.
  Used by `comp_correct` in `CakeML/Compiler/Backend/Proofs/WordCseProof.lean`.
-/
open Classical
noncomputable section

namespace Aux.M13PartF
open HOL wordLang wordSem word_cse misc
open asm (inst arith memop reg_imm fp)
open stackLang (store_name)

theorem flookup_same {β γ : Type} (f : HOL.fmap β γ) (k : β) (v : γ) :
    HOL.FLOOKUP (HOL.FUPDATE f (k, v)) k = some v := by
  simp [HOL.FLOOKUP, HOL.FUPDATE]

theorem firstReg_mem (a : arith) : firstRegOfArith a ∈ arithWrites a := by
  cases a <;> simp [firstRegOfArith, arithWrites]

/-- An arithmetic instruction only writes the registers in `arithWrites`. -/
theorem arith_writes {α C F : Type} (Q : wordSem.state α C F → Prop) (a : arith)
    (s t : wordSem.state α C F)
    (hq : ∀ r ∈ arithWrites a, ∀ (w : word_loc α) u, Q u → Q (set_var r w u)) (hs : Q s)
    (h : wordSem.inst (.Arith a) s = some t) : Q t := by
  cases a <;> simp only [wordSem.inst, assign] at h <;> simp only [arithWrites] at hq
  all_goals repeat' split at h
  all_goals try (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h)
  all_goals first | (cases h; done) | skip
  all_goals try cases h
  all_goals first
    | exact hq _ (by simp) _ _ hs
    | exact hq _ (by simp) _ _ (hq _ (by simp) _ _ hs)

/-- A floating-point instruction only writes the registers in `fpWrites` and fp registers. -/
theorem fp_writes {α C F : Type} (Q : wordSem.state α C F → Prop) (f : fp)
    (s t : wordSem.state α C F)
    (hq : ∀ r ∈ fpWrites f, ∀ (w : word_loc α) u, Q u → Q (set_var r w u))
    (hf : ∀ r w u, Q u → Q (set_fp_var r w u)) (hs : Q s)
    (h : wordSem.inst (.FP f) s = some t) : Q t := by
  cases f <;> simp only [wordSem.inst] at h <;> simp only [fpWrites] at hq
  all_goals repeat' split at h
  all_goals try (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h)
  all_goals first | (cases h; done) | skip
  all_goals try cases h
  all_goals first
    | exact hf _ _ _ hs
    | exact hq _ (by simp) _ _ hs
    | exact hq _ (by simp) _ _ (hq _ (by simp) _ _ hs)

theorem load_writes {α C F : Type} (op : memop) (r a : Nat) (ofs : Int)
    (s t : wordSem.state α C F) (hn : ¬ is_store op)
    (h : wordSem.inst (.Mem op r (.Addr a ofs)) s = some t) : ∃ w, t = set_var r w s := by
  cases op <;> first | exact absurd trivial hn | skip
  all_goals simp only [wordSem.inst] at h
  all_goals repeat' split at h
  all_goals try (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h)
  all_goals cases h
  all_goals exact ⟨_, rfl⟩

theorem store_writes {α C F : Type} (op : memop) (r a : Nat) (ofs : Int)
    (s t : wordSem.state α C F) (hn : is_store op)
    (h : wordSem.inst (.Mem op r (.Addr a ofs)) s = some t) :
    ∃ m, t = {s with memory := m} := by
  cases op <;> first | exact absurd hn id | skip
  all_goals simp only [wordSem.inst, mem_store] at h
  all_goals repeat' split at h
  all_goals try (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h)
  all_goals cases h
  all_goals exact ⟨_, rfl⟩

theorem share_load {α β C F : Type} (op : memop) (v : Nat) (a : HOL.word α)
    (s t : wordSem.state α C F) (hn : ¬ is_store op)
    (h : share_inst (β := β) op v a s = (none, t)) :
    ∃ w f, t = set_var v w {s with ffi := f} := by
  have key : ∀ o : Option (ffi.ffi_result F),
      sh_mem_set_var (β := β) o v s = (none, t) → ∃ w f, t = set_var v w {s with ffi := f} := by
    intro o ho
    unfold sh_mem_set_var at ho
    split at ho <;> cases ho
    exact ⟨_, _, rfl⟩
  cases op <;> first | exact absurd trivial hn | exact key _ h

theorem share_store {α β C F : Type} (op : memop) (v : Nat) (a : HOL.word α)
    (s t : wordSem.state α C F) (hn : is_store op)
    (h : share_inst (β := β) op v a s = (none, t)) :
    ∃ f, t = {s with ffi := f} := by
  cases op <;> first | exact absurd hn id | skip
  all_goals simp only [share_inst, sh_mem_store, sh_mem_store_byte, sh_mem_store16,
    sh_mem_store32] at h
  all_goals repeat' split at h
  all_goals cases h
  all_goals exact ⟨_, rfl⟩

end Aux.M13PartF
