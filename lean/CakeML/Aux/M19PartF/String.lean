import CakeML.Aux.M19PartF.Programs

open HOL Classical wordSem data_to_word_memoryProof data_to_word_gcProof
open data_to_word_assign_commonProof
open data_to_word (config adjust_var real_addr shift_length list_Seq Equal_code Equal1_code Compare_code Compare1_code
    Equal_location Equal1_location Compare_location Compare1_location)
open asm (arch_bytes arch_width_bits)
open misc (good_dimindex)
open backendProps (option_le)
open sptree (lookup domain)
open dataSem (eq_code_stack_max)
open data_to_word_assign_blockProof (sane_locals_size)

namespace Aux.M19PartF

variable {α C F : Type} [Nonempty α] [Nonempty C] [Nonempty F]
    {t : wordSem.state α C F} {c : config} {l1 l2 ck wck : Nat}
    {x y z : word α} {B : Option Nat} {p q : wordLang.prog}


open wordLang (prog exp)
variable {l k k' i j : Nat} {a b w : word α} {e : exp}


open wordLang (ShiftN)
open word_gcFunctions (decode_length)
open backend_common (closure_tag partial_app_tag)
open data_to_word (word64_tag)
open int_bitwise (int_or)
variable {r1 r2 : word α}

noncomputable abbrev strLen (c : config) (x : word α) :=
  word_lsr x (dimindex α - c.len_size - backend_common.word_shift (dimindex α))

theorem byteLength (h : Setup c t) (hg : get_var i t = some (Word x)) :
    word_exp t (ShiftN .Lsr (.Var i) (lenShift c - asm.arch_shift c.arch_width)) =
      some (Word (strLen c x)) := by
  obtain ⟨_,_,hw,_,_,_,_,_,hz,hl,_⟩ := h
  have he : asm.arch_shift c.arch_width = backend_common.word_shift (dimindex α) := by
    rw [← hw]
    cases c.arch_width <;> simp [asm.arch_shift,backend_common.word_shift,arch_width_bits]
  rw [lenShift,hw,he]
  exact shiftNat .Lsr (by rw [word_exp,hg])
    (by omega : dimindex α - c.len_size - backend_common.word_shift (dimindex α) < dimindex α)

noncomputable def strTail (c : config) :=
  list_Seq [.Assign 20 (.Op .Add [.Var 20,.Const (bytes c)]),
    .Assign 40 (.Op .Add [.Var 40,.Const (bytes c)]),byteLoop c]

theorem strTailDone (h : Ready c t l wck B) (hl : ¬l ≤ dimword α)
    (hv : ByteInv l1 l2 r1 r2 w a b t)
    (he : word_str_cmp_loop (word_add a bytes_in_word) (word_add b bytes_in_word) r1 r2 w
       t.mdomain t.memory t.be (dimword α) = some (x,y)) :
    Done t l1 l2 (cmpW x y) (l-dimword α) B (strTail c) := by
  obtain ⟨h0,h6,h8,h10,h20,h40⟩ := hv
  simp only [strTail,list_Seq]
  apply stepSet (assignStep (eAdd h20 (bytesImm h.1)))
  let u := set_var 20 (Word (word_add a bytes_in_word)) t
  have h40' : get_var 40 u = some (Word b) := regKeep h40
  apply stepSet (assignStep (eAdd h40' (bytesImm h.1)))
  let v := set_var 40 (Word (word_add b bytes_in_word)) u
  have hf : ByteInv l1 l2 r1 r2 w (word_add a bytes_in_word) (word_add b bytes_in_word) v := by
    simp [ByteInv,v,u,wordProps.get_var_set_var,h0,h6,h8,h10]
  have ht : v.clock = t.clock := rfl
  have hc := h.2.1
  obtain ⟨k,hk,hb⟩ := byteCorrect (t := v) (dimword α) he (by omega) (haveGood h.1) h.1.2.2.1 hf
  exact ⟨k,v.permute,v.stack_max,hk,h.2.2.1,by omega⟩

theorem minWord (x y : word α) :
    n2w (MIN (w2n x) (w2n y)) = if word_lo y x then y else x := by
  unfold MIN word_lo
  split <;> split
  · omega
  · simp [n2w,w2n]
  · simp [n2w,w2n]
  · have : x = y := BitVec.eq_of_toNat_eq (by unfold w2n at *; omega)
    subst y; simp [n2w,w2n]

theorem chooseMin (h : Ready c t l wck B) (hl : ¬l ≤ dimword α)
    (hv : ByteInv l1 l2 r1 r2 r1 a b t)
    (he : word_str_cmp_loop (word_add a bytes_in_word) (word_add b bytes_in_word) r1 r2
      (n2w (MIN (w2n r1) (w2n r2))) t.mdomain t.memory t.be (dimword α) = some (x,y)) :
    Done t l1 l2 (cmpW x y) (l-dimword α) B
      (.Seq (.If .Lower 8 (.Reg 6) (.Assign 10 (.Var 8)) .Skip) (strTail c)) := by
  rw [minWord] at he
  have h6 := hv.2.1
  have h8 := hv.2.2.1
  split at he
  · next hlt =>
    have ha : evaluate (.Assign 10 (.Var 8),t) = (none,set_var 10 (Word r2) t) :=
      assignStep (by rw [word_exp,h8])
    apply stepSet ((ifLo h8 h6).trans ((if_pos hlt).trans ha))
    apply strTailDone (t := set_var 10 (Word r2) t) h hl _ he
    unfold ByteInv at hv
    simp [ByteInv,wordProps.get_var_set_var,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.2.1,hv.2.2.2.2.2]
  · next hlt =>
    apply stepSkip ((ifLo h8 h6).trans ((if_neg hlt).trans (skipEv t)))
    exact strTailDone h hl hv he

theorem ifFlag (h : Setup c t) (hg : get_var 21 t = some (Word r1)) :
    evaluate (.If .NotTest 21 (.Imm 16) p q,t) =
      if word_bit 4 r1 then evaluate (p,t) else evaluate (q,t) := by
  rw [evaluate,hg,get_var_imm,show (i2w 16 : word α) = n2w (2^4) from natWord 16]
  have hm := testPow (haveGood h) 4 (by have := haveDim h; omega) r1
  simp only [word_cmp,ne_eq,hm,not_not]
  <;> split <;> rfl

theorem strDone (h : Ready c t l wck B) (hf : HeapRegs t l1 l2 a b r1 r2)
    (ha : t.mdomain a) (hb : t.mdomain b) (hme : t.memory a = Word r1) (hmf : t.memory b = Word r2)
    (he : (if word_bit 4 r1 then some (n2w 2,l,wck)
      else if l ≤ dimword α then none
      else OPTION_MAP (fun (u,v) => (cmpW u v,l-dimword α,wck))
        (word_str_cmp False a b t.mdomain t.memory c.be c)) = some (z,k,k')) :
    Done t l1 l2 z k B (strCode c) := by
  obtain ⟨h0,h20,h40,h21,h41⟩ := hf
  simp only [strCode,list_Seq]
  split at he
  · next hbit =>
    cases he
    apply finishSeq
    apply via ((ifFlag h.1 h21).trans (if_pos hbit))
    exact doneAns h0 h.2.1 h.2.2.1 2
  next hbit =>
    split at he <;> try contradiction
    next hl =>
      apply stepSkip ((ifFlag h.1 h21).trans ((if_neg hbit).trans (skipEv t)))
      apply stepSet (assignStep (byteLength h.1 h21))
      let u := set_var 6 (Word (strLen c r1)) t
      have h41' : get_var 41 u = some (Word r2) := regKeep h41
      apply stepSet (assignStep (byteLength (t := u) h.1 h41'))
      let v := set_var 8 (Word (strLen c r2)) u
      have h6 : word_exp v (.Var 6) = some (Word (strLen c r1)) := by
        simp [v,u,word_exp,wordProps.get_var_set_var]
      apply stepSet (assignStep h6)
      let t' := set_var 10 (Word (strLen c r1)) v
      have hv : ByteInv l1 l2 (strLen c r1) (strLen c r2) (strLen c r1) a b t' := by
        simp [ByteInv,t',v,u,wordProps.get_var_set_var,h0,h20,h40]
      have hbe := h.1.1
      simp only [word_str_cmp,IN,ha,hb,hme,hmf,isWord,and_self,if_true,if_false,theWord,hbe] at he
      cases hs : word_str_cmp_loop (word_add a bytes_in_word) (word_add b bytes_in_word) (strLen c r1) (strLen c r2)
        (n2w (MIN (w2n (strLen c r1)) (w2n (strLen c r2)))) t.mdomain t.memory t.be (dimword α) with
      | none => rw [hs] at he; contradiction
      | some xy =>
        obtain ⟨x,y⟩ := xy
        rw [hs] at he
        cases he
        exact chooseMin (t := t') h hl hv hs

end Aux.M19PartF
