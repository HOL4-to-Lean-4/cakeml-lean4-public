import CakeML.Aux.M17PartD.Memory
noncomputable section
open Classical HOL
namespace Aux.M17PartD
open labSem (state)
open asmSem (asm_state)
open wordSem (word_loc Word)
open misc (good_dimindex)
variable {α β γ : Type}

variable {V : word_loc α → Option (word α)} {s : state α β γ} {t : asm_state α}

theorem load_full (P : Pre V s t) (r : Nat) (ad : asm.addr)
    (h : ¬(labSem.mem_load r ad s).failed) :
    Step V s t (labSem.mem_load r ad s) (asmSem.mem_load (dimindex α / 8) r ad t) := by
  cases e : labSem.addr ad s with
  | none => simp [labSem.mem_load, e, labSem.assert] at h
  | some a =>
    simp only [labSem.mem_load, e] at h ⊢
    have ok := Classical.byContradiction (fun hn => h (Or.inl hn))
    rw [assert_lab _ _ ok]
    have base := full_base P.dim ok.1
    have dm : s.mem_domain (byte_align a) := by rw [base]; exact ok.2
    have b := (P.mem a dm).2.2
    cases eq : V (s.mem (byte_align a)) with
    | none => simp [eq] at b
    | some w =>
      apply load P (addr_eq P e) (block_full P.dim ok.1) dm r _ w w _ eq
      · apply BitVec.ushiftRight_eq_zero
        rcases P.dim with d|d <;> omega
      · exact fun _ hj => full_byte P.dim ok.1 _ _ hj
      · rw [base] at eq; exact eq

theorem store_full (P : Pre V s t) (r : Nat) (ad : asm.addr)
    (h : ¬(labSem.mem_store r ad s).failed) :
    Step V s t (labSem.mem_store r ad s) (asmSem.mem_store (dimindex α / 8) r ad t) := by
  cases e : labSem.addr ad s with
  | none => simp [labSem.mem_store, e, labSem.assert] at h
  | some a =>
    simp only [labSem.mem_store, e] at h ⊢
    have ok := Classical.byContradiction (fun hn => h (Or.inl hn))
    rw [assert_lab _ _ ok]
    have base := full_base P.dim ok.1
    have dm : s.mem_domain (byte_align a) := by rw [base]; exact ok.2
    have post := store P (addr_eq P e) (block_full P.dim ok.1) dm r _ _ (P.reg r)
      (fun _ hj => full_byte P.dim ok.1 _ _ hj) (by
        intro x hx outside
        obtain ⟨j,hj,he⟩ := covers P.dim ok.1 hx
        exact False.elim (outside j hj he))
    rw [base] at post
    exact post

theorem load_byte (P : Pre V s t) (r : Nat) (ad : asm.addr)
    (h : ¬(labSem.mem_load_byte r ad s).failed) :
    Step V s t (labSem.mem_load_byte r ad s) (asmSem.mem_load 1 r ad t) := by
  cases e : labSem.addr ad s with
  | none => simp [labSem.mem_load_byte, e, labSem.assert] at h
  | some a =>
    cases ev : s.mem (byte_align a) with
    | Loc => simp [labSem.mem_load_byte, e, wordSem.mem_load_byte_aux, ev, labSem.assert] at h
    | Word v =>
      by_cases dm : s.mem_domain (byte_align a)
      · simp only [labSem.mem_load_byte, e, wordSem.mem_load_byte_aux, ev, if_pos dm]
        apply load P (addr_eq P e) (block_one a) dm r _ _ v (P.val _) (by rw [ev, P.val])
        · exact top_cast _ _ (by rw [dimindex_8]; decide)
        · intro j hj
          have : j = 0 := by omega
          subst j
          rw [lane_one, narrow_byte _ P.dim]
          simp [n2w]
      · simp [labSem.mem_load_byte, e, wordSem.mem_load_byte_aux, ev, dm, labSem.assert] at h

theorem store_byte (P : Pre V s t) (r : Nat) (ad : asm.addr)
    (h : ¬(labSem.mem_store_byte r ad s).failed) :
    Step V s t (labSem.mem_store_byte r ad s) (asmSem.mem_store 1 r ad t) := by
  cases e : labSem.addr ad s with
  | none => simp [labSem.mem_store_byte, e, labSem.assert] at h
  | some a =>
    cases er : s.regs r with
    | Loc => simp [labSem.mem_store_byte, e, er, labSem.assert] at h
    | Word w =>
      cases ev : s.mem (byte_align a) with
      | Loc => simp [labSem.mem_store_byte, e, er, wordSem.mem_store_byte_aux, ev, labSem.assert] at h
      | Word v =>
        by_cases dm : s.mem_domain (byte_align a)
        · simp only [labSem.mem_store_byte, e, er, wordSem.mem_store_byte_aux, ev, if_pos dm]
          apply store P (addr_eq P e) (block_one a) dm r _ _ (P.val _)
          · intro j hj
            have : j = 0 := by omega
            subst j
            rw [lane_one, read_word P.val P.reg er]
            simpa [n2w] using misc.good_dimindex_get_byte_set_byte a (w2w w) v s.be P.dim
          · intro x hx out
            have ne : x ≠ a := by simpa [n2w] using out 0 (by decide)
            rw [misc.get_byte_set_byte_diff _ _ _ _ _ ⟨P.dim, ne, hx⟩]
            exact (mem_byte P x (by rw [hx]; exact dm) (by rw [hx, ev, P.val])).symm
        · simp [labSem.mem_store_byte, e, er, wordSem.mem_store_byte_aux, ev, dm, labSem.assert] at h

theorem load_four (P : Pre V s t) (r : Nat) (ad : asm.addr)
    (h : ¬(labSem.mem_load32 r ad s).failed) :
    Step V s t (labSem.mem_load32 r ad s) (asmSem.mem_load 4 r ad t) := by
  cases e : labSem.addr ad s with
  | none => simp [labSem.mem_load32, e, labSem.assert] at h
  | some a =>
    by_cases ha : aligned 2 a
    · cases ev : s.mem (byte_align a) with
      | Loc => simp [labSem.mem_load32, e, wordSem.mem_load_32, ha, ev, labSem.assert] at h
      | Word v =>
        by_cases dm : s.mem_domain (byte_align a)
        · simp only [labSem.mem_load32, e, wordSem.mem_load_32, if_pos ha, ev, if_pos dm]
          apply load P (addr_eq P e) (block_four P.dim ha) dm r _ _ v (P.val _) (by rw [ev, P.val])
          · exact top_cast _ _ (by rw [dimindex_32]; decide)
          · intro j hj
            rw [lane_extend _ P.dim _ hj]
            have zero : a + n2w 0 = a := BitVec.add_zero a
            have eq := (four_read s.be (fun k => get_byte (a+n2w k) v s.be) hj).symm
            rw [zero] at eq
            exact eq
        · simp [labSem.mem_load32, e, wordSem.mem_load_32, ha, ev, dm, labSem.assert] at h
    · simp [labSem.mem_load32, e, wordSem.mem_load_32, ha, labSem.assert] at h

theorem store_four (P : Pre V s t) (r : Nat) (ad : asm.addr)
    (h : ¬(labSem.mem_store32 r ad s).failed) :
    Step V s t (labSem.mem_store32 r ad s) (asmSem.mem_store 4 r ad t) := by
  cases e : labSem.addr ad s with
  | none => simp [labSem.mem_store32, e, labSem.assert] at h
  | some a =>
    cases er : s.regs r with
    | Loc => simp [labSem.mem_store32, e, er, labSem.assert] at h
    | Word w =>
      by_cases ha : aligned 2 a
      · cases ev : s.mem (byte_align a) with
        | Loc => simp [labSem.mem_store32, e, er, wordSem.mem_store_32, ha, ev, labSem.assert] at h
        | Word v =>
          by_cases dm : s.mem_domain (byte_align a)
          · simp only [labSem.mem_store32, e, er, wordSem.mem_store_32, if_pos ha, ev, if_pos dm]
            let b := fun k => get_byte (n2w k) (w2w w : word32) s.be
            have block := block_four P.dim ha
            have post := store P (addr_eq P e) block dm r _ _ (P.val (put4 a v s.be b))
              (by
                intro j hj
                rw [put4_in P.dim block _ _ _ hj, read_word P.val P.reg er]
                exact (byte_at32 _ _ hj).trans (lane_cast w s.be hj))
              (by
                intro x hx out
                rw [put4_spec P.dim block _ _ _ _ hx, if_neg (out 3 (by decide)),
                  if_neg (out 2 (by decide)), if_neg (out 1 (by decide)), if_neg (out 0 (by decide))]
                exact (mem_byte P x (by rw [hx]; exact dm) (by rw [hx, ev, P.val])).symm)
            have zero : a + n2w 0 = a := BitVec.add_zero a
            simpa only [put4, b, labSem.upd_mem, zero] using post
          · simp [labSem.mem_store32, e, er, wordSem.mem_store_32, ha, ev, dm, labSem.assert] at h
      · simp [labSem.mem_store32, e, er, wordSem.mem_store_32, ha, labSem.assert] at h

theorem instruction (P : Pre V s t) (i : asm.inst) (h : ¬(labSem.asm_inst i s).failed) :
    Step V s t (labSem.asm_inst i s) (asmSem.inst i t) := by
  cases i with
  | Skip => exact ⟨rfl, rfl, P.ok, P.fp, P.reg, P.mem, fun _ _ => rfl⟩
  | Const r imm =>
    exact ⟨rfl, rfl, P.ok, P.fp, regs_set P.reg (P.val _), P.mem, fun _ _ => rfl⟩
  | Arith a =>
    rw [labSem.asm_inst] at h ⊢
    rw [asmSem.inst]
    obtain ⟨regs, ok⟩ := arith_sim P.val P.reg a h
    have ls := lab_arith a s
    have lt := asm_arith a t
    unfold LabArith at ls
    unfold AsmArith at lt
    rw [ls, lt]
    exact ⟨rfl, rfl, ok P.ok, P.fp, regs, P.mem, fun _ _ => rfl⟩
  | FP f =>
    rw [labSem.asm_inst] at h ⊢
    rw [asmSem.inst]
    obtain ⟨fp, regs, ok⟩ := fp_sim P.val P.reg P.fp f h
    have ls := lab_fp f s
    have lt := asm_fp f t
    unfold LabFP at ls
    unfold AsmFP at lt
    rw [ls, lt]
    exact ⟨rfl, rfl, ok P.ok, fp, regs, P.mem, fun _ _ => rfl⟩
  | Mem op r ad =>
    cases op with
    | Load => exact load_full P r ad h
    | Store => exact store_full P r ad h
    | Load8 => exact load_byte P r ad h
    | Store8 => exact store_byte P r ad h
    | Load32 => exact load_four P r ad h
    | Store32 => exact store_four P r ad h
    | Load16 | Store16 => exact False.elim (h (Or.inl id))

end Aux.M17PartD
