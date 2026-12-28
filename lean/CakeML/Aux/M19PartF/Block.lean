import CakeML.Aux.M19PartF.Programs
import CakeML.Aux.M19PartF.List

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

noncomputable def tagOf (c : config) (r : word α) := word_lsr (word_and r (tag_mask c)) 4

noncomputable def tagResult (u v r s : word α) :=
  if ¬word_lo u (n2w 10) ∧ word_and u (n2w 1) = n2w 0 then n2w 2
  else if u = v then cmpW r s
  else if r = n2w 0 then n2w 0 else if s = n2w 0 then n2w 2 else cmpW u v

theorem ifTen (h : get_var i t = some (Word x)) :
    evaluate (.If .Lower i (.Imm 10) p q,t) =
      if word_lo x (n2w 10) then evaluate (p,t) else evaluate (q,t) := by
  rw [evaluate,h,get_var_imm,show (i2w 10 : word α) = n2w 10 from natWord 10]
  simp only [word_cmp]

theorem tagEnd (h : Ready c t l wck B)
    (h0 : get_var 0 t = some (Loc l1 l2)) (h6 : get_var 6 t = some (Word a))
    (h8 : get_var 8 t = some (Word b)) (h23 : get_var 23 t = some (Word x))
    (h43 : get_var 43 t = some (Word y)) :
    Done t l1 l2 (tagResult x y a b) l B
      (list_Seq [.If .Lower 23 (.Imm 10) .Skip (.If .Test 23 (.Imm 1) (answer 2) .Skip),
        .If .Equal 23 (.Reg 43) (cmpCode 6 8) .Skip,.If .Equal 6 (.Imm 0) (answer 0) .Skip,
        .If .Equal 8 (.Imm 0) (answer 2) .Skip,cmpCode 23 43]) := by
  simp only [list_Seq,tagResult]
  split
  · next he =>
    apply finishSeq
    apply via ((ifTen h23).trans (if_neg he.1))
    apply via ((testImm h23 1 1).trans (if_pos he.2))
    exact doneAns h0 h.2.1 h.2.2.1 2
  next hn =>
    apply stepSkip
    · rw [ifTen h23,testImm h23 1 1]
      split
      · exact skipEv t
      · next he =>
        rw [if_neg (fun hx => hn ⟨he,hx⟩)]
        exact skipEv t
    split
    · next he =>
      apply finishSeq
      apply via ((ifRegs h23 h43).trans (if_pos he))
      exact doneCmp h0 h.2.1 h.2.2.1 h6 h8
    next he =>
      apply stepSkip ((ifRegs h23 h43).trans ((if_neg he).trans (skipEv t)))
      split
      · next ha =>
        apply finishSeq
        apply via ((ifZero h6).trans (if_pos ha))
        exact doneAns h0 h.2.1 h.2.2.1 0
      next ha =>
        apply stepSkip ((ifZero h6).trans ((if_neg ha).trans (skipEv t)))
        split
        · next hb =>
          apply finishSeq
          apply via ((ifZero h8).trans (if_pos hb))
          exact doneAns h0 h.2.1 h.2.2.1 2
        next hb =>
          apply stepSkip ((ifZero h8).trans ((if_neg hb).trans (skipEv t)))
          exact doneCmp h0 h.2.1 h.2.2.1 h23 h43

theorem tagDone (h : Ready c t l wck B)
    (hf : HeapRegs t l1 l2 a b r1 r2)
    (h6 : get_var 6 t = some (Word x)) (h8 : get_var 8 t = some (Word y)) :
    Done t l1 l2 (tagResult (tagOf c r1) (tagOf c r2) x y) l B (tagCode c) := by
  obtain ⟨h0,_,_,h21,h41⟩ := hf
  simp only [tagCode,list_Seq]
  apply stepSet (assignStep (eTag h.1 h21))
  let u := set_var 23 (Word (tagOf c r1)) t
  have h41' : get_var 41 u = some (Word r2) := regKeep h41
  apply stepSet (assignStep (eTag (t := u) h.1 h41'))
  let v := set_var 43 (Word (tagOf c r2)) u
  apply tagEnd (c := c) (wck := wck) (t := v) h
  all_goals simp [v,u,tagOf,wordProps.get_var_set_var,h0,h6,h8]

theorem listDone (h : Ready c t l wck B) (ht : l ≠ 0)
    (hf : HeapRegs t l1 l2 a b r1 r2)
    (h6 : get_var 6 t = some (Word w))
    (he : word_eq_list c t.store t.mdomain t.memory (l-1) wck w (word_add a bytes_in_word)
      (word_add b bytes_in_word) = some (z,k,k')) (ih : ListCase α C F (l-1)) :
    Done t l1 l2 z k B (toListCode c) := by
  obtain ⟨h0,h20,h40,_,_⟩ := hf
  simp only [toListCode,list_Seq]
  apply stepSet (assignStep (eAdd h20 (bytesImm h.1)))
  let u := set_var 20 (Word (word_add a bytes_in_word)) t
  have h40' : get_var 40 u = some (Word b) := regKeep h40
  apply stepSet (assignStep (eAdd h40' (bytesImm h.1)))
  let v := set_var 40 (Word (word_add b bytes_in_word)) u
  apply tailList (t := v) h ht he ih
  simp [get_vars,v,u,wordProps.get_var_set_var,h0,h6]

noncomputable abbrev masked (c : config) (x : word α) := word_and x (word_or (tag_mask c) (n2w 2))

theorem checkClos (h : Setup c t) (h21 : get_var 21 t = some (Word x)) :
    evaluate (closureCheck c,t) =
    if masked c x = n2w (16*closure_tag+2) then evaluate (answer 1,set_var 1 (Word (masked c x)) t)
    else if masked c x = n2w (16*partial_app_tag+2) then evaluate (answer 1,set_var 1 (Word (masked c x)) t)
    else (none,set_var 1 (Word (masked c x)) t) := by
  have hm : (i2w (int_or (data_to_word.tag_mask c) 2) : word α) = word_or (tag_mask c) (n2w 2) := by
    rw [data_to_word_memoryProof.i2w_int_or,compiler_tag_mask_i2w c ⟨h.2.2.1,h.2.1⟩]
    exact congrArg _ (natWord 2)
  let u := set_var 1 (Word (masked c x)) t
  have h1 : get_var 1 u = some (Word (masked c x)) := regSet ..
  simp only [closureCheck,list_Seq]
  rw [seqStep (assignStep (eAnd h21 hm)),evaluate,fixEval,ifNat h1]
  split
  · next he =>
    have h0 : ∀ (t : state α C F), (evaluate (answer 1,t)).1 ≠ none := by
      intro v
      unfold answer
      have ha : evaluate (.Assign 2 (.Const 1),v) = (none,set_var 2 (Word (n2w 1)) v) := constStep 2 1 v
      rw [seqStep ha,evaluate]
      split <;> simp
    rw [if_neg (h0 _)]
  · rw [skipEv]
    simp only [if_true,ifNat h1,skipEv]
    rfl

noncomputable def blockTail (c : config) :=
  wordLang.Seq (.Assign 8 (ShiftN .Lsr (.Var 41) (lenShift c)))
      (.Seq (.If .Equal 21 (.Reg 41) (toListCode c) .Skip) (tagCode c))

noncomputable def blockRes (c : config) (t : state α C F) (l d : Nat) (a b r1 r2 : word α) :=
  if r1 = r2 then
    if l = 0 then none else word_eq_list c t.store t.mdomain t.memory (l-1) d (decode_length c r1)
      (word_add a bytes_in_word) (word_add b bytes_in_word)
  else some (tagResult (tagOf c r1) (tagOf c r2) (decode_length c r1) (decode_length c r2),l,d)

theorem tailBlockDone (h : Ready c t l wck B) (hf : HeapRegs t l1 l2 a b r1 r2)
    (h6 : get_var 6 t = some (Word (decode_length c r1)))
    (he : blockRes c t l wck a b r1 r2 = some (z,k,k'))
    (ih : ∀ n, n < l → ListCase α C F n) :
    Done t l1 l2 z k B (blockTail c) := by
  obtain ⟨h0,h20,h40,h21,h41⟩ := hf
  unfold blockTail
  apply stepSet (assignStep (eLen h.1 h41))
  let u := set_var 8 (Word (decode_length c r2)) t
  have hu : HeapRegs u l1 l2 a b r1 r2 := by
    simp [HeapRegs,u,wordProps.get_var_set_var,h0,h20,h40,h21,h41]
  have h6' : get_var 6 u = some (Word (decode_length c r1)) := regKeep h6
  have h21' := hu.2.2.2.1
  have h41' := hu.2.2.2.2
  unfold blockRes at he
  split at he
  · next heq =>
    split at he <;> try contradiction
    next hl =>
      apply finishSeq
      apply via ((ifRegs h21' h41').trans (if_pos heq))
      exact listDone (t := u) h hl hu h6' he (ih _ (by omega))
  · next hne =>
    cases he
    apply stepSkip ((ifRegs h21' h41').trans ((if_neg hne).trans (skipEv u)))
    exact tagDone (t := u) h hu h6' (regSet ..)

theorem blocksDone (h : Ready c t l wck B) (hf : HeapRegs t l1 l2 a b r1 r2)
    (he : (if word_is_clos c r1 then some (n2w 1,l,wck) else blockRes c t l wck a b r1 r2) =
      some (z,k,k')) (ih : ∀ n, n < l → ListCase α C F n) :
    Done t l1 l2 z k B (blocks c) := by
  obtain ⟨h0,h20,h40,h21,h41⟩ := hf
  unfold blocks
  apply stepSet (assignStep (eLen h.1 h21))
  let u := set_var 6 (Word (decode_length c r1)) t
  have hu : HeapRegs u l1 l2 a b r1 r2 := by
    simp [HeapRegs,u,wordProps.get_var_set_var,h0,h20,h40,h21,h41]
  have h6 : get_var 6 u = some (Word (decode_length c r1)) := regSet ..
  by_cases hz : decode_length c r1 = n2w 0
  · rw [if_neg (fun hc => hc.1 hz)] at he
    apply stepSkip ((ifZero h6).trans ((if_pos hz).trans (skipEv u)))
    exact tailBlockDone (t := u) h hu h6 he ih
  let v := set_var 1 (Word (masked c r1)) u
  have hv : HeapRegs v l1 l2 a b r1 r2 := by
    simp [HeapRegs,v,u,wordProps.get_var_set_var,h0,h20,h40,h21,h41]
  have hc := checkClos (t := u) h.1 hu.2.2.2.1
  split at he
  · next hcl =>
    cases he
    apply finishSeq
    apply via ((ifZero h6).trans (if_neg hz))
    have ha : evaluate (closureCheck c,u) = evaluate (answer 1,v) := by
      rw [hc]
      rcases hcl.2 with he|he
      · rw [if_pos he]
      · split <;> first | rfl | rw [if_pos he]
    exact ⟨_,_,_,ha.trans (evAnswer hv.1 1),h.2.2.1,h.2.1⟩
  · next hn =>
    have ha : evaluate (closureCheck c,u) = (none,v) := by
      rw [hc,if_neg (fun ha => hn ⟨hz,Or.inl ha⟩), if_neg (fun ha => hn ⟨hz,Or.inr ha⟩)]
    apply stepSet ((ifZero h6).trans ((if_neg hz).trans ha))
    exact tailBlockDone (t := v) h hv (regKeep h6) he ih

end Aux.M19PartF
