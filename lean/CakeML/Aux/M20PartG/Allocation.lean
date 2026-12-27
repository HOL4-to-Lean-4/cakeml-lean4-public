import CakeML.Aux.M20PartG.Basic

noncomputable section
open Classical HOL stackSem stack_remove
open wordSem (Word word_op word_cmp)
namespace Aux.M20PartG

theorem alloc_arithmetic {α : Type} (base : word α) (space len n : Nat)
    (hd : misc.good_dimindex α) (hbase : dimindex α / 8 * max_stack_alloc ≤ w2n base)
    (hlen : w2n base + w2n (bytes_in_word : word α) * len < dimword α)
    (hspace : space ≤ len) (hn : n ≤ max_stack_alloc) :
    (word_lo (base + bytes_in_word * n2w space - bytes_in_word * n2w n) base ↔ space < n) ∧
    (n ≤ space → base + bytes_in_word * n2w space - bytes_in_word * n2w n =
      base + bytes_in_word * n2w (space - n)) := by
  have hb := base.isLt
  rcases hd with hd | hd
  all_goals
    simp only [bytes_in_word, hd, Nat.reduceDiv, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, dimword, max_stack_alloc] at hbase hlen hn
    simp only [hd, Nat.reducePow] at hb
    have hsp : space < 2 ^ dimindex α := by rw [hd]; omega
    have hnn : n < 2 ^ dimindex α := by rw [hd]; omega
    have hdiff : space - n < 2 ^ dimindex α := by omega
    dsimp only [w2n] at hbase hlen
    simp only [hd, Nat.reducePow] at hsp hnn hdiff
    have hsub : w2n (base + bytes_in_word * n2w space - bytes_in_word * n2w n) =
        w2n base + (dimindex α / 8) * space - (dimindex α / 8) * n := by
      simp only [w2n, bytes_in_word, word_sub, word_add, word_mul, BitVec.toNat_sub,
        BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hsp, Nat.mod_eq_of_lt hnn, hd, Nat.reduceDiv, Nat.reducePow,
        Nat.reduceMod]
      omega
    constructor
    · change w2n _ < w2n base ↔ _
      rw [hsub]
      simp only [w2n, hd, Nat.reduceDiv]
      omega
    · intro hle
      apply BitVec.eq_of_toNat_eq
      change w2n _ = w2n _
      rw [hsub]
      simp only [w2n, bytes_in_word, word_add, word_mul, BitVec.toNat_add, BitVec.toNat_mul,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiff, hd, Nat.reduceDiv, Nat.reducePow,
        Nat.reduceMod]
      omega

theorem sub_inst {α C F : Type} (s : stackSem.state α C F) (k : Nat) (i : Int) (w : word α)
    (h : get_var k s = some (Word w)) :
    inst (.Arith (.Binop .Sub k k (.Imm i))) s = some (set_var k (Word (w - i2w i)) s) := by
  simp [inst, assign, stackSem.word_exp, h, word_op, set_word]

theorem halt_run {α C F : Type} (s : stackSem.state α C F) :
    evaluate (halt_inst 2, s) =
      (some (.Halt (Word (n2w 2))), empty_env (set_var 1 (Word (n2w 2)) s)) := by
  have hi : (i2w 2 : word α) = n2w 2 := i2w_nat 2
  simp [halt_inst, evaluate, inst, assign, stackSem.word_exp, hi,
    set_word, fix_clock, set_var, get_var, FLOOKUP, FUPDATE]

theorem alloc_success {α C F : Type} (s : stackSem.state α C F) (aw : asm.arch_width)
    (jump : Prop) (k n : Nat) (p base : word α)
    (h0 : get_var k s = some (Word p)) (h1 : get_var (k + 1) s = some (Word base))
    (hl : ¬word_lo (p - i2w (word_offset aw n)) base) :
    evaluate (single_stack_alloc aw jump k n, s) =
      (none, set_var k (Word (p - i2w (word_offset aw n))) s) := by
  have hi := sub_inst s k (word_offset aw n) p h0
  have hk : k + 1 ≠ k := by omega
  have hget : get_var k (set_var k (Word (p - i2w (word_offset aw n))) s) =
      some (Word (p - i2w (word_offset aw n))) := by
    simp [get_var, set_var, FLOOKUP, FUPDATE]
  have hget1 : get_var (k + 1) (set_var k (Word (p - i2w (word_offset aw n))) s) =
      some (Word base) := by
    simpa [get_var, set_var, FLOOKUP, FUPDATE, hk] using h1
  have hclock : { (set_var k (Word (p - i2w (word_offset aw n))) s) with
      clock := min s.clock (set_var k (Word (p - i2w (word_offset aw n))) s).clock } =
      set_var k (Word (p - i2w (word_offset aw n))) s := by
    simp only [set_var, Nat.min_self]
  unfold single_stack_alloc
  split <;> rw [evaluate]
  all_goals
    simp only [evaluate, hi, fix_clock, hclock, ↓reduceIte]
    simp only [evaluate, hget, hget1, hl, if_false, get_var_imm, word_cmp]

theorem alloc_failure {α C F : Type} (s : stackSem.state α C F) (aw : asm.arch_width)
    (jump : Prop) (k n : Nat) (p base : word α)
    (h0 : get_var k s = some (Word p)) (h1 : get_var (k + 1) s = some (Word base))
    (hc : ∃ md, sptree.lookup stack_err_lab s.code = some (halt_inst 2, md))
    (hl : word_lo (p - i2w (word_offset aw n)) base) :
    ∃ t, evaluate (single_stack_alloc aw jump k n, {s with clock := s.clock + 1}) =
      (some (.Halt (Word (n2w 2))), t) ∧ t.ffi = s.ffi := by
  let s0 := {s with clock := s.clock + 1}
  let s1 := set_var k (Word (p - i2w (word_offset aw n))) s0
  have hi := sub_inst s0 k (word_offset aw n) p h0
  have hk : k + 1 ≠ k := by omega
  have hget : get_var k s1 = some (Word (p - i2w (word_offset aw n))) := by
    simp [s1, get_var, set_var, FLOOKUP, FUPDATE]
  have hget1 : get_var (k + 1) s1 = some (Word base) := by
    simpa [s1, get_var, set_var, FLOOKUP, FUPDATE, hk, s0] using h1
  have hclock : {s1 with clock := min s0.clock s1.clock} = s1 := by
    simp only [s1, s0, set_var, Nat.min_self]
  obtain ⟨md, hc⟩ := hc
  have hcode : find_code (.inl stack_err_lab) s1.regs s1.code = some (halt_inst 2) := by
    simp [find_code, s1, set_var, s0, hc]
  have hclk : s1.clock ≠ 0 := by simp [s1, set_var, s0]
  unfold single_stack_alloc
  split
  · refine ⟨empty_env (set_var 1 (Word (n2w 2)) (dec_clock s1)), ?_, rfl⟩
    rw [evaluate]
    change (let z := fix_clock s0 (evaluate (.Inst (.Arith (.Binop .Sub k k (.Imm (word_offset aw n)))), s0))
      if z.1 = none then evaluate (.JumpLower k (k + 1) stack_err_lab, z.2) else z) = _
    rw [evaluate, hi]
    change evaluate (.JumpLower k (k + 1) stack_err_lab,
      {s1 with clock := min s0.clock s1.clock}) = _
    rw [hclock]
    rw [evaluate]
    simp only [hget, hget1, hl, if_true, hcode, hclk, if_false, halt_run, bad_fun_return]
  · refine ⟨empty_env (set_var 1 (Word (n2w 2)) s1), ?_, rfl⟩
    rw [evaluate]
    change (let z := fix_clock s0 (evaluate (.Inst (.Arith (.Binop .Sub k k (.Imm (word_offset aw n)))), s0))
      if z.1 = none then evaluate (.If .Lower k (.Reg (k + 1)) (halt_inst 2) .Skip, z.2) else z) = _
    rw [evaluate, hi]
    change evaluate (.If .Lower k (.Reg (k + 1)) (halt_inst 2) .Skip,
      {s1 with clock := min s0.clock s1.clock}) = _
    rw [hclock]
    rw [evaluate]
    simp only [hget, get_var_imm, hget1, word_cmp, hl, if_true, halt_run]

end Aux.M20PartG
