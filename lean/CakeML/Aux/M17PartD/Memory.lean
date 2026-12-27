import CakeML.Aux.M17PartD.Bytes
noncomputable section
open Classical HOL
namespace Aux.M17PartD
open labSem (state)
open asmSem (asm_state)
open wordSem (word_loc Word)
open misc (good_dimindex)
variable {α β γ : Type}

def Mem (V : word_loc α → Option (word α)) (s : state α β γ) (t : asm_state α)
    (m : word α → word_loc α) (u : word α → word8) :=
  ∀ x, s.mem_domain (byte_align x) →
    t.mem_domain x ∧ s.mem_domain x ∧
    (match V (m (byte_align x)) with
     | none => none
     | some w => some (get_byte x w s.be)) = some (u x)

structure Pre (V : word_loc α → Option (word α)) (s : state α β γ) (t : asm_state α) : Prop where
  dim : good_dimindex α
  val : ∀ w, V (Word w) = some w
  fp : s.fp_regs = t.fp_regs
  reg : Regs V s.regs t.regs
  mem : Mem V s t s.mem t.mem
  ok : ¬t.failed
  be : s.be = t.be

def Step (V : word_loc α → Option (word α)) (s : state α β γ) (t : asm_state α)
    (u : state α β γ) (v : asm_state α) :=
  u = {s with regs := u.regs, fp_regs := u.fp_regs, failed := u.failed, mem := u.mem} ∧
  v = {t with regs := v.regs, fp_regs := v.fp_regs, failed := v.failed, mem := v.mem} ∧
  ¬v.failed ∧ u.fp_regs = v.fp_regs ∧ Regs V u.regs v.regs ∧
  Mem V s t u.mem v.mem ∧ ∀ x, ¬s.mem_domain x → v.mem x = t.mem x

variable {V : word_loc α → Option (word α)} {s : state α β γ} {t : asm_state α}
  {a : word α} {ad : asm.addr} {n : Nat}

theorem mem_byte (P : Pre V s t) (x : word α) (h : s.mem_domain (byte_align x))
    {w : word α} (e : V (s.mem (byte_align x)) = some w) :
    t.mem x = get_byte x w s.be := by
  have b := (P.mem x h).2.2
  rw [e] at b
  exact (Option.some.inj b).symm

theorem addr_eq (P : Pre V s t) (he : labSem.addr ad s = some a) : asmSem.addr ad t = a := by
  cases ad with
  | Addr r off =>
    cases e : s.regs r <;> simp [labSem.addr,e] at he
    rw [asmSem.addr, asmSem.read_reg, read_word P.val P.reg e]
    exact he

theorem assert_lab (b : Prop) (s : state α β γ) (h : b) : labSem.assert b s = s := by
  have e : (¬b ∨ s.failed) = s.failed := by simp [h]
  unfold labSem.assert
  rw [e]

theorem assert_asm (b : Prop) (t : asm_state α) (h : b) : asmSem.assert b t = t := by
  have e : (¬b ∨ t.failed) = t.failed := by simp [h]
  unfold asmSem.assert
  rw [e]

theorem load (P : Pre V s t) (addr : asmSem.addr ad t = a) (block : Block a n)
    (dom : s.mem_domain (byte_align a)) (r : Nat) (v : word_loc α) (w src : word α)
    (val : V v = some w) (srcval : V (s.mem (byte_align a)) = some src)
    (top : w >>> (8*n) = 0)
    (bytes : ∀ j, j < n → get_byte (a+n2w j) src s.be = lane s.be n j w) :
    Step V s t (labSem.upd_reg r v s) (asmSem.mem_load n r ad t) := by
  have rd := read_block t a w n top (by
    intro j hj
    have base := block.2 j hj
    have dm : s.mem_domain (byte_align (a+n2w j)) := by rw [base]; exact dom
    refine ⟨(P.mem _ dm).1, ?_⟩
    rw [mem_byte P _ dm (w := src) (by rw [base]; exact srcval), ← P.be]
    exact bytes j hj)
  unfold asmSem.mem_load
  rw [addr]
  unfold start at rd
  simp only [rd, assert_asm _ _ block.1]
  exact ⟨rfl, rfl, P.ok, P.fp, regs_set P.reg val, P.mem, fun _ _ => rfl⟩

theorem store (P : Pre V s t) (addr : asmSem.addr ad t = a) (block : Block a n)
    (dom : s.mem_domain (byte_align a)) (r : Nat) (v : word_loc α) (w : word α)
    (val : V v = some w)
    (bytes : ∀ j, j < n → get_byte (a+n2w j) w s.be = lane s.be n j (t.regs r))
    (other : ∀ x, byte_align x = byte_align a → (∀ j, j < n → x ≠ a + n2w j) →
      get_byte x w s.be = t.mem x) :
    Step V s t (labSem.upd_mem (byte_align a) v s) (asmSem.mem_store n r ad t) := by
  let m := fun x => if byte_align x = byte_align a then get_byte x w s.be else t.mem x
  have wr := write_block t a (t.regs r) n m (by
    intro j hj
    have base := block.2 j hj
    have dm : s.mem_domain (byte_align (a+n2w j)) := by rw [base]; exact dom
    refine ⟨(P.mem _ dm).1, ?_⟩
    simp only [m, if_pos base, ← P.be, bytes j hj])
    (by intro x hx; unfold m; split; exact other x ‹_› hx; rfl)
  unfold asmSem.mem_store
  rw [addr, asmSem.read_reg]
  unfold start at wr
  simp only [wr, assert_asm _ _ block.1]
  refine ⟨rfl, rfl, P.ok, P.fp, P.reg, ?_, ?_⟩
  · intro x dm
    obtain ⟨dt,ds,b⟩ := P.mem x dm
    refine ⟨dt,ds,?_⟩
    change (match V (UPDATE (byte_align a) v s.mem (byte_align x)) with
      | none => none | some w => some (get_byte x w s.be)) = some (m x)
    by_cases hx : byte_align x = byte_align a
    · simp only [UPDATE, if_pos hx.symm, val, m, if_pos hx]
    · simp only [UPDATE, if_neg (Ne.symm hx), m, if_neg hx]
      exact b
  · intro x hx
    have ne : byte_align x ≠ byte_align a := by
      intro h
      exact hx (P.mem x (by rw [h]; exact dom)).2.1
    exact if_neg ne

theorem bytes_preserved {dm k : set (word α)} {m u : word α → word8} {p : word α}
    {bs : List word8} (he : ∀ x, ¬k x → u x = m x)
    (h : misc.bytes_in_mem p bs m dm k) : misc.bytes_in_mem p bs u dm k := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    rw [misc.bytes_in_mem] at h ⊢
    exact ⟨h.1,h.2.1,(he p h.2.1).trans h.2.2.1,ih h.2.2.2⟩

end Aux.M17PartD
