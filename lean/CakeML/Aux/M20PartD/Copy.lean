import CakeML.Aux.M20PartD.Stack

noncomputable section
open Classical HOL
namespace Aux.M20PartD
open stackSem (state result inst get_var set_var evaluate fix_clock mem_load mem_store
  get_var_imm word_exp assign set_word dec_clock cont_loop exit_loop)
open stackLang (prog list_Seq load_inst store_inst sub_1_inst add_bytes_in_word_inst)
open stack_alloc (memcpy_code)
open word_gcFunctions (memcpy)
open asm (arch_width arch_bytes arch_width_bits)
open wordSem (word_loc)

variable {α C F : Type}

theorem imm_nat (n : Nat) : (i2w (Int.ofNat n) : word α) = n2w n := by
  have h : HOL.Num (Int.ofNat n) = n := by
    let p := fun k : Nat => if 0 ≤ Int.ofNat n then Int.ofNat n = (k : Int) else Int.ofNat n = -(k : Int)
    have hp : p (HOL.Num (Int.ofNat n)) := Classical.epsilon_spec (show ∃ k, p k from ⟨n, by simp [p]⟩)
    simp only [p] at hp
    exact Int.ofNat_inj.mp hp.symm
  rw [i2w, if_neg (show ¬ Int.ofNat n < 0 from Int.not_lt.mpr (Int.natCast_nonneg n)), h]

theorem imm_zero : (i2w 0 : word α) = 0 := imm_nat 0
theorem imm_one : (i2w 1 : word α) = 1 := imm_nat 1

theorem add_expr (s : state α C F) (r : Nat) (a : word α) (v : Int)
    (hr : get_var r s = some (.Word a)) :
    word_exp s (.Op .Add [.Var r,.Const v]) = some (a + i2w v) := by
  simp only [word_exp, List.map_cons, List.map_nil, hr]
  change some (a + (i2w v + 0)) = _
  exact congrArg (fun x => some (a + x)) (BitVec.add_zero (x := i2w v))

theorem load_ok (s : state α C F) (a : word α)
    (ha : get_var 2 s = some (.Word a)) (hd : s.mdomain a) :
    inst (.Mem .Load 1 (.Addr 2 0)) s = some (set_var 1 (s.memory a) s) := by
  simp [inst, add_expr s 2 a _ ha, imm_zero, mem_load, hd]

theorem store_ok (s : state α C F) (b : word α) (v : word_loc α)
    (hb : get_var 3 s = some (.Word b)) (hv : get_var 1 s = some v) (hd : s.mdomain b) :
    inst (.Mem .Store 1 (.Addr 3 0)) s = some {s with memory := UPDATE b v s.memory} := by
  simp [inst, add_expr s 3 b _ hb, imm_zero, hv, mem_store, hd]

theorem inc_ok (aw : arch_width) (s : state α C F) (r : Nat) (a : word α)
    (hr : get_var r s = some (.Word a)) (hw : arch_width_bits aw = dimindex α) :
    inst (.Arith (.Binop .Add r r (.Imm (Int.ofNat (arch_bytes aw))))) s =
      some (set_var r (.Word (a + bytes_in_word)) s) := by
  have hb : arch_bytes aw = dimindex α / 8 := by rw [← hw]; cases aw <;> rfl
  simp only [inst, assign, add_expr s r a _ hr, imm_nat, hb, bytes_in_word]
  rfl

theorem sub_ok (s : state α C F) (w : word α) (hr : get_var 0 s = some (.Word w)) :
    inst (.Arith (.Binop .Sub 0 0 (.Imm 1))) s = some (set_var 0 (.Word (w - 1)) s) := by
  simp [inst, assign, word_exp, hr, wordSem.word_op, imm_one, set_word]

theorem eval_inst (s t : state α C F) (i : asm.inst) (hi : inst i s = some t) :
    evaluate (.Inst i,s) = (none,t) := by
  rw [evaluate]
  simp only [hi]

theorem eval_seq (s t : state α C F) (i : asm.inst) (p : prog)
    (hi : inst i s = some t) (hc : t.clock = s.clock) :
    evaluate (.Seq (.Inst i) p,s) = evaluate (p,t) := by
  rw [evaluate]
  simp only [eval_inst s t i hi, fix_clock, ← hc, Nat.min_self, if_true]


def body (aw : arch_width) : prog :=
  list_Seq [load_inst 1 2, add_bytes_in_word_inst aw 2, sub_1_inst 0,
            store_inst 1 3, add_bytes_in_word_inst aw 3]

def stepRegs (rs : fmap Nat (word_loc α)) (w a b : word α) (v : word_loc α) :=
  FUPDATE_LIST rs [(1,v), (2,.Word (a + bytes_in_word)), (0,.Word (w - 1)),
                   (3,.Word (b + bytes_in_word))]

theorem body_ok (aw : arch_width) (s : state α C F) (w a b : word α)
    (h0 : get_var 0 s = some (.Word w)) (ha : get_var 2 s = some (.Word a))
    (hb : get_var 3 s = some (.Word b)) (da : s.mdomain a) (db : s.mdomain b)
    (hw : arch_width_bits aw = dimindex α) :
    evaluate (body aw,s) =
      (none, {s with regs := stepRegs s.regs w a b (s.memory a),
                     memory := UPDATE b (s.memory a) s.memory}) := by
  simp only [body, list_Seq, load_inst, add_bytes_in_word_inst, store_inst, sub_1_inst]
  rw [eval_seq _ _ _ _ (load_ok s a ha da) rfl]
  let s1 := set_var 1 (s.memory a) s
  let s2 := set_var 2 (.Word (a + bytes_in_word)) s1
  let s3 := set_var 0 (.Word (w - 1)) s2
  let s4 := {s3 with memory := UPDATE b (s.memory a) s.memory}
  have ha1 : get_var 2 s1 = some (.Word a) := by
    simpa [s1, get_var, set_var, FLOOKUP, FUPDATE] using ha
  rw [eval_seq _ _ _ _ (inc_ok aw s1 2 a ha1 hw) rfl]
  have h0_2 : get_var 0 s2 = some (.Word w) := by
    simpa [s1, s2, get_var, set_var, FLOOKUP, FUPDATE] using h0
  rw [eval_seq _ _ _ _ (sub_ok s2 w h0_2) rfl]
  have hb3 : get_var 3 s3 = some (.Word b) := by simpa [s1, s2, s3, get_var, set_var, FLOOKUP, FUPDATE] using hb
  have hv : get_var 1 s3 = some (s.memory a) := by
    simp [s1, s2, s3, get_var, set_var, FLOOKUP, FUPDATE]
  rw [eval_seq _ _ _ _ (store_ok s3 b (s.memory a) hb3 hv db) rfl]
  have hb4 : get_var 3 s4 = some (.Word b) := by simpa [s1, s2, s3, s4, get_var, set_var, FLOOKUP, FUPDATE] using hb
  exact eval_inst _ _ _ (inc_ok aw s4 3 b hb4 hw)

theorem memcpy_unroll (n : Nat) (w a b : word α)
    (m : word α → word_loc α) (dm : word α → Prop)
    (hn : w2n w = n + 1) (hw : w ≠ 0) (hprev : w2n (word_sub w (n2w 1)) = n) :
    memcpy w a b m dm =
      let (b1,m1,c1) := memcpy (w - 1) (a + bytes_in_word) (b + bytes_in_word) (UPDATE b (m a) m) dm
      (b1,m1,c1 ∧ dm a ∧ dm b) := by
  change w2n (w - 1) = n at hprev
  unfold memcpy
  rw [hn, hprev]
  exact if_neg hw


def guardProg (aw : arch_width) : prog :=
  .If .NotEqual 0 (.Imm 0) (body aw) (.Break 0)

theorem guard_eval (aw : arch_width) (s : state α C F) (w : word α)
    (h0 : get_var 0 s = some (.Word w)) :
    evaluate (guardProg aw,s) =
      if w ≠ 0 then evaluate (body aw,s) else (some (.Break 0),s) := by
  unfold guardProg
  have br : evaluate (.Break 0,s) = (some (.Break 0),s) := by rw [evaluate]
  rw [evaluate]
  simp only [h0, get_var_imm, imm_zero, wordSem.word_cmp, br]

theorem copy_stop (aw : arch_width) (s : state α C F)
    (h0 : get_var 0 s = some (.Word 0)) :
    evaluate (memcpy_code aw,s) = (none,s) := by
  change evaluate (.Loop (guardProg aw),s) = _
  rw [evaluate]
  simp [guard_eval aw s 0 h0, fix_clock, cont_loop, exit_loop]

theorem copy_step (aw : arch_width) (s t : state α C F) (w : word α) (n : Nat)
    (h0 : get_var 0 s = some (.Word w)) (hw : w ≠ 0)
    (hb : evaluate (body aw,s) = (none,t)) (hc : t.clock = s.clock)
    (hn : s.clock = n + 1) :
    evaluate (memcpy_code aw,s) = evaluate (memcpy_code aw,{t with clock := n}) := by
  change evaluate (.Loop (guardProg aw),s) = evaluate (.Loop (guardProg aw),_)
  rw [evaluate]
  have he := guard_eval aw s w h0
  rw [if_pos hw, hb] at he
  simp [he, fix_clock, hc, hn, cont_loop, dec_clock]




def finalRegs (rs : fmap Nat (word_loc α)) (v : word_loc α) (a b : word α) :=
  FUPDATE_LIST rs [(0,.Word 0), (1,v), (2,.Word a), (3,.Word b)]

theorem final_same (s : state α C F) (v : word_loc α) (a b : word α)
    (h0 : get_var 0 s = some (.Word 0)) (h1 : get_var 1 s = some v)
    (ha : get_var 2 s = some (.Word a)) (hb : get_var 3 s = some (.Word b)) :
    finalRegs s.regs v a b = s.regs := by
  apply Aux.fmap_ext
  intro r
  unfold get_var FLOOKUP at h0 h1 ha hb
  simp only [finalRegs, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, FUPDATE]
  split <;> first | subst r; exact hb.symm | skip
  split <;> first | subst r; exact ha.symm | skip
  split <;> first | subst r; exact h1.symm | skip
  split
  · subst r
    exact h0.symm
  · rfl

theorem final_step (rs : fmap Nat (word_loc α)) (w a b : word α) (u v : word_loc α)
    (a1 b1 : word α) :
    finalRegs (stepRegs rs w a b u) v a1 b1 = finalRegs rs v a1 b1 := by
  apply Aux.fmap_ext
  intro r
  simp only [finalRegs, stepRegs, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, FUPDATE]
  grind

theorem dec_count (n : Nat) :
    (n2w (n+1) : word α) - 1 = n2w n := by
  unfold n2w
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem advance (a : word α) (n : Nat) :
    a + bytes_in_word + n2w n * bytes_in_word = a + n2w (n+1) * bytes_in_word := by
  unfold n2w
  rw [BitVec.ofNat_add, BitVec.add_mul, BitVec.one_mul, BitVec.add_assoc, BitVec.add_comm bytes_in_word]

theorem count_val (n : Nat) (h : n < dimword α) : w2n (n2w n : word α) = n := by
  exact (BitVec.toNat_ofNat n _).trans (Nat.mod_eq_of_lt h)

theorem copy_nil (a b : word α) (m : word α → word_loc α) (dm : word α → Prop) :
    memcpy (n2w 0 : word α) a b m dm = (b,m,True) := by
  unfold memcpy
  rw [count_val 0 (Nat.two_pow_pos _)]
  exact if_pos rfl


theorem copy_cons (n : Nat) (a b b1 : word α) (m m1 : word α → word_loc α)
    (dm : word α → Prop) (hn : n+1 < dimword α)
    (hm : memcpy (n2w (n+1) : word α) a b m dm = (b1,m1,True)) :
    (n2w (n+1) : word α) ≠ 0 ∧ dm a ∧ dm b ∧
    memcpy (n2w n : word α) (a + bytes_in_word) (b + bytes_in_word)
      (UPDATE b (m a) m) dm = (b1,m1,True) := by
  have hv := count_val _ hn
  have hw : (n2w (n+1) : word α) ≠ 0 := by
    intro he
    rw [he] at hv
    simp [w2n] at hv
  have hp : w2n ((n2w (n+1) : word α) - 1) = n := by
    rw [dec_count, count_val n (Nat.lt_trans (Nat.lt_succ_self _) hn)]
  rw [memcpy_unroll n _ _ _ _ _ hv hw hp, dec_count] at hm
  generalize memcpy (n2w n : word α) (a + bytes_in_word) (b + bytes_in_word)
    (UPDATE b (m a) m) dm = out at hm ⊢
  obtain ⟨bb, mm, ok⟩ := out
  simp only [Prod.mk.injEq, eq_iff_iff, iff_true] at hm
  obtain ⟨rfl, rfl, hok, da, db⟩ := hm
  exact ⟨hw, da, db, by rw [propext (iff_true_intro hok)]⟩

def nextState (s : state α C F) (n : Nat) (a b : word α) :=
  {s with regs := stepRegs s.regs (n2w (n+1)) a b (s.memory a),
          memory := UPDATE b (s.memory a) s.memory}

theorem step_eval (aw : arch_width) (s : state α C F) (n : Nat) (a b : word α)
    (h0 : get_var 0 s = some (.Word (n2w (n+1)))) (ha : get_var 2 s = some (.Word a))
    (hb : get_var 3 s = some (.Word b)) (da : s.mdomain a) (db : s.mdomain b)
    (hw : arch_width_bits aw = dimindex α) (hn : (n2w (n+1) : word α) ≠ 0) :
    evaluate (memcpy_code aw,{s with clock := s.clock + (n+1)}) =
    evaluate (memcpy_code aw,{nextState s n a b with clock := s.clock + n}) := by
  let t := {s with clock := s.clock + (n+1)}
  have he := body_ok aw t (n2w (n+1)) a b h0 ha hb da db hw
  exact copy_step aw t (nextState t n a b) _ (s.clock + n) h0 hn he rfl rfl


theorem copy_run (aw : arch_width) (n : Nat) (s : state α C F) (a b b1 : word α)
    (m1 : word α → word_loc α) (hn : n < dimword α)
    (hm : memcpy (n2w n : word α) a b s.memory s.mdomain = (b1,m1,True))
    (h0 : get_var 0 s = some (.Word (n2w n))) (h1 : IN 1 (FDOM s.regs))
    (ha : get_var 2 s = some (.Word a)) (hb : get_var 3 s = some (.Word b))
    (hw : arch_width_bits aw = dimindex α) :
    ∃ v, evaluate (memcpy_code aw,{s with clock := s.clock + n}) =
      (none,{s with regs := finalRegs s.regs v (a + n2w n * bytes_in_word) b1,
                    memory := m1}) := by
  induction n generalizing s a b with
  | zero =>
    rw [copy_nil] at hm
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj hm |>.imp_right Prod.mk.inj
    have hv : (get_var 1 s).isSome := h1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
    refine ⟨v, ?_⟩
    have hz : a + n2w 0 * bytes_in_word = a := by simp [n2w]
    rw [hz, final_same s v a b h0 hv ha hb]
    exact copy_stop aw s h0
  | succ n ih =>
    obtain ⟨hnz, da, db, hm'⟩ := copy_cons n a b b1 _ m1 _ hn hm
    let t := nextState s n a b
    have h0' : get_var 0 t = some (.Word (n2w n)) := by
      simp only [t, nextState, stepRegs, FUPDATE_LIST, get_var, FLOOKUP,
        FUPDATE, List.foldl_cons, List.foldl_nil, dec_count]
      simp
    have h1' : IN 1 (FDOM t.regs) := by
      simp [IN, FDOM, t, nextState, stepRegs, FUPDATE_LIST, FUPDATE]
    have ha' : get_var 2 t = some (.Word (a + bytes_in_word)) := by
      simp [get_var, FLOOKUP, t, nextState, stepRegs, FUPDATE_LIST, FUPDATE]
    have hb' : get_var 3 t = some (.Word (b + bytes_in_word)) := by
      simp [get_var, FLOOKUP, t, nextState, stepRegs, FUPDATE_LIST, FUPDATE]
    obtain ⟨v, hv⟩ := ih t _ _ (Nat.lt_trans (Nat.lt_succ_self _) hn) hm' h0' h1' ha' hb'
    refine ⟨v, ?_⟩
    rw [step_eval aw s n a b h0 ha hb da db hw hnz]
    simp only [t, nextState, final_step, advance] at hv
    exact hv

end Aux.M20PartD
