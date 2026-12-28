import CakeML.Aux.M19PartF.Basic
import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProof
import CakeML.Compiler.Backend.Proofs.WordBignumProof
import CakeML.Compiler.Backend.Semantics.WordProps

open HOL Classical wordSem wordLang data_to_word_memoryProof
open data_to_word_assign_commonProof
open data_to_word (config adjust_var real_addr shift_length list_Seq)
open asm (arch_bytes arch_width_bits)
open misc (good_dimindex)
namespace Aux.M19PartF

variable {α C F : Type} [Nonempty α] [Nonempty C] [Nonempty F]
  {t : state α C F} {x y : word α} {p q : prog} {r s : Nat}

theorem seqStep {t' : state α C F} (h : evaluate (p,t) = (none,t'))
    (hc : t'.clock = t.clock := by rfl) (hd : t'.termdep = t.termdep := by rfl) :
    evaluate (.Seq p q,t) = evaluate (q,t') := by
  rw [evaluate, h]
  simp [wordSem.fix_clock, ← hc, ← hd]

theorem assignStep {e : exp} {w : word_loc α} (h : word_exp t e = some w) :
    evaluate (.Assign r e,t) = (none,set_var r w t) := by rw [evaluate, h]

theorem constStep (r n : Nat) (t : state α C F) :
    evaluate (.Assign r (.Const (int_of_num n)),t) = (none,set_var r (.Word (n2w n)) t) :=
  assignStep (by rw [word_exp, natWord])

theorem ifEq (h : get_var r t = some (.Word x)) (i : Int) :
    evaluate (.If .Equal r (.Imm i) p q,t) =
      if x = i2w i then evaluate (p,t) else evaluate (q,t) := by
  rw [evaluate, h, get_var_imm]
  simp only [word_cmp]
  split <;> rfl

theorem ifTest (h : get_var r t = some (.Word x)) (i : Nat) :
    evaluate (.If .Test r (.Imm (int_of_num i)) p q,t) =
      if word_and x (n2w i) = n2w 0 then evaluate (p,t) else evaluate (q,t) := by
  rw [evaluate, h, get_var_imm, natWord]
  simp only [word_cmp, word_and]
  split <;> rfl

theorem ifBit (h : get_var r t = some (.Word x)) :
    evaluate (.If .Test r (.Imm 1) p q,t) =
      if ¬word_bit 0 x then evaluate (p,t) else evaluate (q,t) := by
  rw [show (1 : Int) = int_of_num 1 by rfl, ifTest h 1,
    show word_and x (n2w 1) = word_and (n2w 1) x from BitVec.and_comm ..]
  simp only [word_bit_test_0]

theorem loadOffset (h : get_var 3 t = some (.Word x)) (i : Int)
    (hd : t.mdomain (word_add x (i2w i))) :
    word_exp t (.Load (.Op .Add [.Var 3,.Const i])) = some (t.memory (word_add x (i2w i))) := by
  simp [word_exp, word_op, the_words, h, mem_load, word_add, n2w] at hd ⊢
  simp [hd]

theorem nextAddr {c : config} (i : Int) (hw : arch_width_bits c.arch_width = dimindex α) :
    word_add x (i2w (i + Int.ofNat (arch_bytes c.arch_width))) =
      word_add (word_add x (i2w i)) bytes_in_word := by
  rw [← arch_bytes_word c hw, ← natWord, int_of_num]
  simp only [Aux.M12PartD.g_i2w_eq, word_add, BitVec.add_assoc, BitVec.ofInt_add]

  rfl

theorem memEq (c : config) (xs : List Int) (i : Int) (b : Prop)
    (hm : word_mem_eq (word_add x (i2w i)) (MAP i2w xs) t.mdomain t.memory = some b)
    (hw : arch_width_bits c.arch_width = dimindex α) (hg : get_var 3 t = some (.Word x)) :
    ∃ z, evaluate (data_to_word.MemEqList c i xs,t) = (none, {t with locals :=
      ((if b then sptree.insert 1 (Word (n2w 2)) else I)
        ((if ¬xs = [] then sptree.insert 5 z else I) t.locals))}) := by
  induction xs generalizing t i with
  | nil =>
    simp [MAP, word_mem_eq] at hm
    rw [if_pos hm]
    refine ⟨Word (n2w 0), ?_⟩
    simpa [data_to_word.MemEqList, I, set_var] using constStep 1 2 t
  | cons a xs ih =>
    rw [data_to_word.MemEqList]
    simp only [MAP, List.map_cons, word_mem_eq] at hm
    by_cases hd : t.mdomain (word_add x (i2w i))
    · rw [IN, if_neg (not_not.mpr hd)] at hm
      have he := loadOffset hg i hd
      cases heq : t.memory (word_add x (i2w i)) with
      | Loc u v => simp [heq, isWord] at hm
      | Word w =>
        rw [heq] at he
        simp only [heq, isWord, not_true_eq_false, if_false, word_loc.Word.injEq] at hm
        rw [seqStep (assignStep (r := 5) he), ifEq (by
          simp [wordProps.get_var_set_var] : get_var 5 (set_var 5 (Word w) t) = some (Word w))]
        by_cases h : w = i2w a
        · rw [if_pos h]
          rw [if_neg (not_not.mpr h)] at hm
          have hh := ih (t := set_var 5 (Word w) t) (i + Int.ofNat (arch_bytes c.arch_width))
            (by rw [nextAddr (c := c) _ hw]; exact hm)
            (by simp [wordProps.get_var_set_var, hg])
          obtain ⟨z, hz⟩ := hh
          cases xs with
          | nil => exact ⟨Word w, by simpa [I, set_var] using hz⟩
          | cons y ys => exact ⟨z, by simpa [set_var, Aux.M12PartD.insert_same] using hz⟩
        · rw [if_neg h, evaluate]
          simp [h] at hm
          rw [if_neg hm]
          exact ⟨Word w, by simp [set_var, I]⟩
    · simp [IN, hd] at hm

theorem evAnswer {l1 l2 : Nat} (h : get_var 0 t = some (.Loc l1 l2)) (n : Nat) :
    evaluate (.Seq (.Assign 2 (.Const (int_of_num n))) (.Return 0 [2]), t) =
      (some (.Result (.Loc l1 l2) [.Word (n2w n)]), {t with locals := LN, locals_size := some 0}) := by
  rw [seqStep (constStep 2 n t), evaluate]
  simp [get_vars, wordProps.get_var_set_var, h, flush_state]
  <;> simp [set_var]

theorem loadHeader {c : config} {a hd : word α}
    (hw : arch_width_bits c.arch_width = dimindex α) (hs : shift_length c < dimindex α)
    (hdim : good_dimindex α) (hx : get_var r t = some (.Word x))
    (hh : word_header c t.store x t.mdomain t.memory = some (a,hd)) :
    word_exp t (.Load (real_addr c r)) = some (.Word hd) := by
  unfold word_header at hh
  split at hh <;> try contradiction
  next z hz =>
    split at hh <;> try contradiction
    next hm =>
      rw [word_exp, get_real_addr_lemma c r t x z ⟨hs, hdim, hw, hx, hz⟩]
      have hz' : t.mdomain z := not_not.mp hm
      simp only [mem_load, if_pos hz']
      split at hh <;> grind

def answer (n : Int) : prog := .Seq (.Assign 2 (.Const n)) (.Return 0 [2])

theorem mixedBranch {l1 l2 : Nat} (h : get_var 0 t = some (.Loc l1 l2))
    {e : exp} (he : word_exp t e = some (.Word x)) (u v : Nat) :
    evaluate (list_Seq [.Assign 1 e, .If .Test 1 (.Imm 16)
      (answer (int_of_num u)) (answer (int_of_num v))], t) =
      (some (.Result (.Loc l1 l2) [.Word (if word_and x (n2w 16) = n2w 0 then n2w u else n2w v)]),
       {t with locals := LN, locals_size := some 0}) := by
  have h' : get_var 0 (set_var 1 (Word x) t) = some (.Loc l1 l2) := by
    simp [wordProps.get_var_set_var, h]
  have h1 : get_var 1 (set_var 1 (Word x) t) = some (.Word x) := by
    simp [wordProps.get_var_set_var]
  simp only [list_Seq, answer, show (16 : Int) = int_of_num 16 by rfl]
  rw [seqStep (assignStep he), ifTest h1 16, evAnswer h' u, evAnswer h' v]
  split <;> rfl

def lenExpr (c : config) (arg : Nat) : exp :=
  .Shift .Lsr (.Load (real_addr c (adjust_var arg)))
    (.Const (int_of_num (arch_width_bits c.arch_width - c.len_size)))

theorem shiftNat {e : exp} {k : Nat} (sh : ast.shift) (hx : word_exp t e = some (.Word x))
    (hk : k < dimindex α) :
    word_exp t (.Shift sh e (.Const (int_of_num k))) =
      some (.Word (match sh with
        | .Lsl => word_lsl x k | .Lsr => word_lsr x k
        | .Asr => word_asr x k | .Ror => word_ror x k)) := by
  have hk' : k < 2 ^ dimindex α := Nat.lt_trans hk (Nat.lt_two_pow_self)
  rw [word_exp, hx, word_exp, natWord]
  cases sh <;> simp [word_sh, w2n, n2w, Nat.mod_eq_of_lt hk', Nat.not_le.mpr hk]

theorem blockLen {c : config} {ts sp stamp tag arg : Nat} {refs : spt (bvlSem.ref dataSem.v)}
    {fields : List dataSem.v} {v : word_loc α} {vs : List (dataSem.v × word_loc α)}
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain
      ((dataSem.v.Block stamp tag fields,v)::vs))
    (hg : get_var (adjust_var arg) t = some v)
    (hd : good_dimindex α) (hs : shift_length c < dimindex α)
    (hw : arch_width_bits c.arch_width = dimindex α) :
    LENGTH fields < 2 ^ (dimindex α - 4) ∧
    ∃ w, v = Word w ∧
      ((¬word_bit 0 w ∧ fields = []) ∨
        (word_bit 0 w ∧ word_exp t (lenExpr c arg) = some (Word (n2w (LENGTH fields))))) := by
  obtain ⟨w,rfl,h⟩ := memory_rel_Block_IMP _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hd⟩
  split at h
  · next hnil =>
      exact ⟨by simp [hnil.1, LENGTH, Nat.two_pow_pos],w,rfl,
        Or.inl ⟨fun e => h.2.1 e.2, hnil.1⟩⟩
  · obtain ⟨a,x,_,hb,_,_,ha,hx,hm',he,hl,_⟩ := h
    have hsz := (memory_rel_len_size _ _ _ _ _ _ _ _ _ hm).1
    change c.len_size ≠ 0 at hsz
    have hh : word_header c t.store w t.mdomain t.memory = some (a,x) := by
      simp [word_header, ha, hm', hx]
    refine ⟨hl,w,rfl,Or.inr ⟨⟨Nat.zero_le _,hb⟩,?_⟩⟩
    unfold lenExpr
    rw [shiftNat .Lsr (loadHeader hw hs hd hg hh) (by rw [hw]; omega), hw]
    exact congrArg (some ∘ Word) he

theorem cmpLen {n len d : Nat} (hn : n < dimword α) (hl : len < dimword α)
    (hg : get_var 1 t = some (Word (n2w n))) :
    evaluate (.If .Equal 1 (.Imm (int_of_num len)) (.Assign d (.Const (int_of_num 2)))
      (.Assign d (.Const (int_of_num 0))), t) =
      (none, set_var d (Word (if n = len then n2w 2 else n2w 0)) t) := by
  rw [ifEq hg, natWord, constStep, constStep]
  have he : (n2w n : word α) = n2w len ↔ n = len := by
    unfold dimword at hn hl
    rw [← BitVec.toNat_inj]
    simp only [n2w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hl]
  simp only [he]
  split <;> rfl

theorem loadLenTemp {c : config} {ts sp stamp tag arg : Nat} {refs : spt (bvlSem.ref dataSem.v)}
    {fields : List dataSem.v} {v : word_loc α} {vs : List (dataSem.v × word_loc α)}
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain
      ((dataSem.v.Block stamp tag fields,v)::vs))
    (hg : get_var (adjust_var arg) t = some v)
    (hd : good_dimindex α) (hs : shift_length c < dimindex α)
    (hw : arch_width_bits c.arch_width = dimindex α) :
    LENGTH fields < dimword α ∧
    evaluate (.If .Test (adjust_var arg) (.Imm 1) .Skip (.Assign 1 (lenExpr c arg)),
      set_var 1 (Word (n2w 0)) t) = (none,set_var 1 (Word (n2w (LENGTH fields))) t) := by
  have hg' : get_var (adjust_var arg) (set_var 1 (Word (n2w 0)) t) = some v := by
    rw [wordProps.get_var_set_var, if_neg (by unfold adjust_var; omega), hg]
  obtain ⟨hl,w,rfl,h⟩ := blockLen (t := set_var 1 (Word (n2w 0)) t) hm hg' hd hs hw
  refine ⟨Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)),?_⟩
  rw [ifBit hg']
  rcases h with ⟨hb,rfl⟩ | ⟨hb,he⟩
  · rw [if_pos hb, evaluate]; rfl
  · rw [if_neg (not_not.mpr hb), assignStep he]
    simp only [set_var, Aux.M12PartD.insert_same]

end Aux.M19PartF
