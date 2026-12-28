import CakeML.Aux.M19PartF.Block
import CakeML.Aux.M19PartF.String
import CakeML.Aux.M19PartF.Word64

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

noncomputable def numResult (c : config) (t : state α C F) (l d : Nat) (x y : word α) :=
  if l ≤ dimword α then none else
    OPTION_MAP (fun z => (z,l-dimword α,d)) (word_num_cmp c t.store t.mdomain t.memory x y)

theorem numDone (h : Ready c t l wck B)
    (h0 : get_var 0 t = some (Loc l1 l2)) (hx : get_var 2 t = some (Word x))
    (hy : get_var 4 t = some (Word y)) (hxy : ¬word_bit 0 x → word_bit 0 y)
    (he : numResult c t l wck x y = some (z,k,k')) :
    Done t l1 l2 z k B cmpCall := by
  unfold numResult at he
  split at he <;> try contradiction
  next ht =>
    cases hm : word_num_cmp c t.store t.mdomain t.memory x y with
    | none => simp [hm,OPTION_MAP] at he
    | some res =>
      rw [hm] at he
      cases he
      exact tailCompare h ht h0 hx hy hm hxy

noncomputable def otherResult (c : config) (t : state α C F) (l d : Nat) (x y a b r1 : word α) :=
  if ¬word_bit 2 r1 then some (n2w 2,l,d)
  else if ¬word_bit 3 r1 then
    if word_bit 4 r1 then some (n2w 2,l,d)
    else if l ≤ dimword α then none
    else OPTION_MAP (fun (u,v) => (cmpW u v,l-dimword α,d))
      (word_str_cmp False a b t.mdomain t.memory c.be c)
  else if word_and r1 (tag_mask c) = n2w (4*word64_tag) then wideResult c t l d a b
  else numResult c t l d x y

theorem otherDone (h : Ready c t l wck B) (hf : HeapRegs t l1 l2 a b r1 r2)
    (hx : get_var 2 t = some (Word x)) (hy : get_var 4 t = some (Word y)) (hbit : word_bit 0 x)
    (ha : t.mdomain a) (hb : t.mdomain b) (hme : t.memory a = Word r1) (hmf : t.memory b = Word r2)
    (he : otherResult c t l wck x y a b r1 = some (z,k,k')) :
    Done t l1 l2 z k B (otherCode c) := by
  have h0 := hf.1
  have h21 := hf.2.2.2.1
  have hd := haveDim h.1
  have hb2 : word_and r1 (n2w 4) = n2w 0 ↔ ¬word_bit 2 r1 := testPow (haveGood h.1) 2 (by omega) _
  have hb3 : word_and r1 (n2w 8) = n2w 0 ↔ ¬word_bit 3 r1 := testPow (haveGood h.1) 3 (by omega) _
  simp only [otherCode,list_Seq]
  unfold otherResult at he
  split at he
  · next hn =>
    cases he
    apply finishSeq
    apply via ((testImm h21 4 4).trans (if_pos (hb2.mpr hn)))
    exact doneAns h0 h.2.1 h.2.2.1 2
  next hn =>
    apply stepSkip ((testImm h21 4 4).trans ((if_neg (mt hb2.mp hn)).trans (skipEv t)))
    split at he
    · next hn' =>
      apply finishSeq
      apply via ((testImm h21 8 8).trans (if_pos (hb3.mpr hn')))
      exact strDone h hf ha hb hme hmf he
    next hn' =>
      apply stepSkip ((testImm h21 8 8).trans ((if_neg (mt hb3.mp hn')).trans (skipEv t)))
      have ht := compiler_tag_mask_i2w (α := α) c ⟨h.1.2.2.1,h.1.2.1⟩
      apply stepSet (assignStep (eAnd h21 ht))
      let u := set_var 1 (Word (word_and r1 (tag_mask c))) t
      have h1 : get_var 1 u = some (Word (word_and r1 (tag_mask c))) := regSet ..
      split at he
      · next heq =>
        apply finishSeq
        apply via ((ifNat h1 _).trans (if_pos heq))
        obtain ⟨h0,h20,h40,h21,h41⟩ := hf
        have hu : HeapRegs u l1 l2 a b r1 r2 := by
          simp [HeapRegs,u,wordProps.get_var_set_var,h0,h20,h40,h21,h41]
        exact wideDone (t := u) h hu he
      · next hne =>
        apply stepSkip ((ifNat h1 _).trans ((if_neg hne).trans (skipEv u)))
        exact numDone (t := u) h (regKeep h0) (regKeep hx) (regKeep hy) (fun e => False.elim (e hbit)) he

noncomputable def ptrResult (c : config) (t : state α C F) (l d : Nat) (x y a b r1 r2 : word α) :=
  if word_and r1 (n2w 12) = n2w 0 then
    if word_is_clos c r1 then some (n2w 1,l,d)
    else blockRes c t l d a b r1 r2
  else otherResult c t l d x y a b r1

theorem ptrDone (h : Ready c t l wck B)
    (h0 : get_var 0 t = some (Loc l1 l2))
    (hx : get_var 2 t = some (Word x)) (hy : get_var 4 t = some (Word y)) (hbit : word_bit 0 x)
    (hh1 : word_header c t.store x t.mdomain t.memory = some (a,r1))
    (hh2 : word_header c t.store y t.mdomain t.memory = some (b,r2))
    (he : ptrResult c t l wck x y a b r1 r2 = some (z,k,k'))
    (ih : ∀ n, n < l → ListCase α C F n) :
    Done t l1 l2 z k B (ptrCode c) := by
  obtain ⟨ha,hda,hma⟩ := headFacts hh1
  obtain ⟨hb,hdb,hmb⟩ := headFacts hh2
  unfold ptrCode
  apply stepSet (assignStep (getReal h.1 hx ha))
  let u := set_var 20 (Word a) t
  let v := set_var 40 (Word b) u
  let p := set_var 21 (Word r1) v
  let q := set_var 41 (Word r2) p
  apply stepSet (assignStep (getReal (t := u) h.1 (regKeep hy) hb))
  have h20 : get_var 20 v = some (Word a) := regKeep (regSet ..)
  have h40 : get_var 40 p = some (Word b) := regKeep (regSet ..)
  apply stepSet (eLoad h20 hda hma)
  apply stepSet (eLoad h40 hdb hmb)
  have hq : HeapRegs q l1 l2 a b r1 r2 := by
    simp [HeapRegs,q,p,v,u,wordProps.get_var_set_var,h0]
  have h21 := hq.2.2.2.1
  unfold ptrResult at he
  split at he
  · next ht =>
    apply finishSeq
    apply via ((testImm h21 12 12).trans (if_pos ht))
    exact blocksDone (t := q) h hq he ih
  · next ht =>
    apply stepSkip ((testImm h21 12 12).trans ((if_neg ht).trans (skipEv q)))
    have h2 : get_var 2 q = some (Word x) := by simp [q,p,v,u,wordProps.get_var_set_var,hx]
    have h4 : get_var 4 q = some (Word y) := by simp [q,p,v,u,wordProps.get_var_set_var,hy]
    exact otherDone (t := q) h hq h2 h4 hbit hda hdb hma hmb he

end Aux.M19PartF
