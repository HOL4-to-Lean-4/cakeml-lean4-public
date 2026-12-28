import CakeML.Aux.M19PartF.Pointer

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

noncomputable def resultA (c : config) (t : state α C F) (l d : Nat) (x y r : word α) :=
  if word_and r (n2w 12) = n2w 0 then
    some (if decode_length c r = n2w 0 then cmpW (word_lsr x 1) (tagOf c r) else n2w 0,l,d)
  else numResult c t l d x y

noncomputable def resultB (c : config) (t : state α C F) (l d : Nat) (x y r : word α) :=
  if word_and r (n2w 12) = n2w 0 then some (n2w 2,l,d)
  else numResult c t l d x y

theorem mixADone (h : Ready c t l wck B)
    (h0 : get_var 0 t = some (Loc l1 l2)) (hx : get_var 2 t = some (Word x))
    (hy : get_var 4 t = some (Word y)) (hbit : word_bit 0 y)
    (hh : word_header c t.store y t.mdomain t.memory = some (a,r1))
    (he : resultA c t l wck x y r1 = some (z,k,k')) :
    Done t l1 l2 z k B (mixA c) := by
  have hd := haveDim h.1
  have hl := loadHeader h.1.2.2.1 h.1.2.2.2.1 (haveGood h.1) hy hh
  let u := set_var 1 (Word r1) t
  have h1 : get_var 1 u = some (Word r1) := regSet ..
  have h2 : get_var 2 u = some (Word x) := regKeep hx
  simp only [mixA,list_Seq]
  apply stepSet (assignStep hl)
  unfold resultA at he
  split at he
  · next ht =>
    cases he
    apply via ((testImm h1 12 12).trans (if_pos ht))
    apply stepSet (assignStep (eLen (t := u) h.1 h1))
    let v := set_var 6 (Word (decode_length c r1)) u
    have h6 : get_var 6 v = some (Word (decode_length c r1)) := regSet ..
    split
    · next hz =>
      apply via ((ifZero h6).trans (if_pos hz))
      have ha : word_exp v (.Var 2) = some (Word x) := by rw [word_exp]; exact regKeep h2
      apply stepSet (assignStep (shiftNat .Lsr ha (by omega : 1 < dimindex α)))
      let p := set_var 6 (Word (word_lsr x 1)) v
      have h1' : get_var 1 p = some (Word r1) := by simp [p,v,u,wordProps.get_var_set_var]
      apply stepSet (assignStep (eTag (t := p) h.1 h1'))
      let q := set_var 8 (Word (tagOf c r1)) p
      apply doneCmp (t := q) _ h.2.1 h.2.2.1
      all_goals simp [q,p,v,u,wordProps.get_var_set_var,h0]
    · next hz =>
      apply via ((ifZero h6).trans (if_neg hz))
      exact doneAns (t := v) (by simp [v,u,wordProps.get_var_set_var,h0]) h.2.1 h.2.2.1 0
  · next ht =>
    apply via ((testImm h1 12 12).trans (if_neg ht))
    exact numDone (t := u) h (regKeep h0) h2 (regKeep hy) (fun _ => hbit) he

theorem mixBDone (h : Ready c t l wck B)
    (h0 : get_var 0 t = some (Loc l1 l2)) (hx : get_var 2 t = some (Word x))
    (hy : get_var 4 t = some (Word y)) (hbit : word_bit 0 x)
    (hh : word_header c t.store x t.mdomain t.memory = some (a,r1))
    (he : resultB c t l wck x y r1 = some (z,k,k')) :
    Done t l1 l2 z k B (mixB c) := by
  have hl := loadHeader h.1.2.2.1 h.1.2.2.2.1 (haveGood h.1) hx hh
  let u := set_var 1 (Word r1) t
  have h1 : get_var 1 u = some (Word r1) := regSet ..
  simp only [mixB,list_Seq]
  apply stepSet (assignStep hl)
  unfold resultB at he
  split at he
  · next ht =>
    cases he
    apply via ((testImm h1 12 12).trans (if_pos ht))
    exact doneAns (t := u) (regKeep h0) h.2.1 h.2.2.1 2
  · next ht =>
    apply via ((testImm h1 12 12).trans (if_neg ht))
    exact numDone (t := u) h (regKeep h0) (regKeep hx) (regKeep hy) (fun e => False.elim (e hbit)) he

theorem orStep (hx : get_var 2 t = some (Word x)) (hy : get_var 4 t = some (Word y)) :
    evaluate (.Assign 1 (.Op .Or [.Var 2,.Var 4]),t) = (none,set_var 1 (Word (word_or x y)) t) := by
  apply assignStep
  simp [word_exp,hx,hy,the_words,word_op,word_or,n2w]

theorem orBit (x y : word α) : ¬word_bit 0 (word_or x y) ↔ ¬word_bit 0 x ∧ ¬word_bit 0 y := by
  have hd : 0 < dimindex α := by unfold dimindex;split <;> omega
  simp [word_bit,fcp_index,hd,word_or]

theorem ifLt (hx : get_var 2 t = some (Word x)) (hy : get_var 4 t = some (Word y)) :
    evaluate (.If .Less 2 (.Reg 4) p q,t) =
      if word_lt x y then evaluate (p,t) else evaluate (q,t) := by
  rw [evaluate,hx,get_var_imm,hy]
  simp only [word_cmp]

theorem signedDone (h : Ready c t l wck B)
    (h0 : get_var 0 t = some (Loc l1 l2)) (hx : get_var 2 t = some (Word x))
    (hy : get_var 4 t = some (Word y)) (hne : x ≠ y) :
    Done t l1 l2 (word_cmp_res (w2i x) (w2i y)) l B cmpSigned := by
  have hne' : w2i x ≠ w2i y := by
    intro hxy
    apply hne
    have he : (w2w x : word α) = w2w y := by
      rw [← i2w_w2i_same_width (α := α) x rfl,hxy,i2w_w2i_same_width _ rfl]
    simpa [w2w,n2w,w2n] using he
  unfold cmpSigned
  apply via ((ifRegs hx hy).trans (if_neg hne))
  rw [word_cmp_res,if_neg hne']
  split
  · next he =>
    apply via ((ifLt hx hy).trans (if_pos ((Aux.M12PartF.word_lt_w2i _ _).mpr he)))
    exact doneAns h0 h.2.1 h.2.2.1 0
  · next he =>
    apply via ((ifLt hx hy).trans (if_neg (mt (Aux.M12PartF.word_lt_w2i _ _).mp he)))
    exact doneAns h0 h.2.1 h.2.2.1 2

theorem valueCaseProof (l : Nat) (il : ∀ n, n < l → ListCase α C F n) :
    ValueCase α C F l := by
  intro c t d l1 l2 k k' x y z B he h _ h0 hx hy
  rw [eqProgram]
  rw [word_eq] at he
  by_cases hxy : x = y
  · rw [if_pos hxy] at he
    cases he
    apply finishSeq
    apply via ((ifRegs hx hy).trans (if_pos hxy))
    exact doneAns h0 h.2.1 h.2.2.1 1
  · have hne := hxy
    rw [if_neg hne] at he
    apply stepSkip ((ifRegs hx hy).trans ((if_neg hne).trans (skipEv t)))
    apply stepSet (orStep hx hy)
    let u := set_var 1 (Word (word_or x y)) t
    have h1 : get_var 1 u = some (Word (word_or x y)) := regSet ..
    have h0' : get_var 0 u = some (Loc l1 l2) := regKeep h0
    have hx' : get_var 2 u = some (Word x) := regKeep hx
    have hy' : get_var 4 u = some (Word y) := regKeep hy
    have hu : Ready c u l d B := h
    by_cases hsmall : ¬word_bit 0 x ∧ ¬word_bit 0 y
    · rw [if_pos hsmall] at he
      cases he
      apply finishSeq
      apply via ((ifBit h1).trans (if_pos ((orBit x y).mpr hsmall)))
      exact signedDone hu h0' hx' hy' hne
    · have hbig := hsmall
      rw [if_neg hbig] at he
      apply stepSkip ((ifBit h1).trans ((if_neg (mt (orBit x y).mp hbig)).trans (skipEv u)))
      by_cases hleft : ¬word_bit 0 x
      · rw [if_pos hleft] at he
        have hright : word_bit 0 y := not_not.mp (fun hy => hbig ⟨hleft,hy⟩)
        apply finishSeq
        apply via ((ifBit hx').trans (if_pos hleft))
        cases hh : word_header c t.store y t.mdomain t.memory with
        | none => rw [hh] at he; contradiction
        | some r =>
          obtain ⟨a,r1⟩ := r
          rw [hh] at he
          exact mixADone hu h0' hx' hy' hright hh he
      · rw [if_neg hleft] at he
        apply stepSkip ((ifBit hx').trans ((if_neg hleft).trans (skipEv u)))
        by_cases hright : ¬word_bit 0 y
        · rw [if_pos hright] at he
          apply finishSeq
          apply via ((ifBit hy').trans (if_pos hright))
          cases hh : word_header c t.store x t.mdomain t.memory with
          | none => rw [hh] at he; contradiction
          | some r =>
            obtain ⟨a,r1⟩ := r
            rw [hh] at he
            exact mixBDone hu h0' hx' hy' (not_not.mp hleft) hh he
        · rw [if_neg hright] at he
          apply stepSkip ((ifBit hy').trans ((if_neg hright).trans (skipEv u)))
          cases hh1 : word_header c t.store x t.mdomain t.memory with
          | none => rw [hh1] at he; contradiction
          | some v =>
            obtain ⟨a,r1⟩ := v
            cases hh2 : word_header c t.store y t.mdomain t.memory with
            | none => rw [hh1,hh2] at he; contradiction
            | some v =>
              obtain ⟨b,r2⟩ := v
              rw [hh1,hh2] at he
              exact ptrDone hu h0' hx' hy' (not_not.mp hleft) hh1 hh2 he il

theorem bothCases (l : Nat) : ValueCase α C F l ∧ ListCase α C F l := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    exact ⟨valueCaseProof l (fun n h => (ih n h).2),
      listCaseProof l (fun n h => (ih n h).1) (fun n h => (ih n h).2)⟩

end Aux.M19PartF
