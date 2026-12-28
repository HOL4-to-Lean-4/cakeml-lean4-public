import CakeML.Aux.M19PartF.Call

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

def Ready (c : config) (t : state α C F) (l wck : Nat) (B : Option Nat) : Prop :=
  Setup c t ∧ l ≤ t.clock ∧ option_le t.stack_max B ∧ option_le (budget t wck) B

def ValueCase (α C F : Type) [Nonempty α] [Nonempty C] [Nonempty F] (l : Nat) :=
  ∀ {c : config} {t : state α C F} {wck l1 l2 k k' : Nat} {x y z : word α} {B : Option Nat},
    word_eq c t.store t.mdomain t.memory l wck x y = some (z,k,k') →
    Ready c t l wck B → sane_locals_size t →
    get_var 0 t = some (Loc l1 l2) → get_var 2 t = some (Word x) → get_var 4 t = some (Word y) →
    Done t l1 l2 z k B (Equal_code c)

def ListCase (α C F : Type) [Nonempty α] [Nonempty C] [Nonempty F] (l : Nat) :=
  ∀ {c : config} {t : state α C F} {wck l1 l2 k k' : Nat} {w a b z : word α} {B : Option Nat},
    word_eq_list c t.store t.mdomain t.memory l wck w a b = some (z,k,k') →
    Ready c t l wck B → sane_locals_size t →
    get_var 0 t = some (Loc l1 l2) → get_var 2 t = some (Word w) → get_var 4 t = some (Word a) →
    get_var 6 t = some (Word b) → Done t l1 l2 z k B (Equal1_code c)

theorem via (h : evaluate (p,t) = evaluate (q,t)) (e : Done t l1 l2 z k B q) :
    Done t l1 l2 z k B p := by
  unfold Done; rw [h]; exact e

theorem finishSeq (h : Done t l1 l2 z k B p) : Done t l1 l2 z k B (.Seq p q) := by
  obtain ⟨i,r,m,he,hm,hi⟩ := h
  refine ⟨i,r,m,?_,hm,hi⟩
  rw [evaluate,fixEval,he]
  simp only [reduceCtorEq,if_false]

theorem stepSet {w : word_loc α} (h : evaluate (p,t) = (none,set_var i w t))
    (e : Done (set_var i w t) l1 l2 z k B q) : Done t l1 l2 z k B (.Seq p q) := by
  obtain ⟨i,r,m,he,hm,hi⟩ := e
  exact ⟨_,_,_,(seqStep h).trans he,hm,hi⟩

theorem stepSkip (h : evaluate (p,t) = (none,t)) (e : Done t l1 l2 z k B q) :
    Done t l1 l2 z k B (.Seq p q) := via (seqStep h) e

theorem skipEv (t : state α C F) : evaluate (.Skip,t) = (none,t) := by rw [evaluate]

theorem regSet (x : word_loc α) (i : Nat) (t : state α C F) :
    get_var i (set_var i x t) = some x := by simp [wordProps.get_var_set_var]

theorem regKeep {x : word_loc α} (h : get_var i t = some x) {w : word_loc α}
    (hij : i ≠ j := by decide) : get_var i (set_var j w t) = some x := by
  rw [wordProps.get_var_set_var,if_neg hij,h]

theorem doneAns (h0 : get_var 0 t = some (Loc l1 l2)) (hk : k ≤ t.clock)
    (hm : option_le t.stack_max B) (n : Nat) :
    Done t l1 l2 (n2w n) k B (answer (int_of_num n)) :=
  ⟨_,_,_,evAnswer h0 n,hm,hk⟩

theorem doneCmp (h0 : get_var 0 t = some (Loc l1 l2)) (hk : k ≤ t.clock)
    (hm : option_le t.stack_max B) (hi : get_var i t = some (Word x)) (hj : get_var j t = some (Word y)) :
    Done t l1 l2 (cmpW x y) k B (cmpCode i j) :=
  ⟨_,_,_,runCmp h0 hi hj,hm,hk⟩

theorem ifNat (h : get_var i t = some (Word x)) (n : Nat) :
    evaluate (.If .Equal i (.Imm (Int.ofNat n)) p q,t) =
      if x = n2w n then evaluate (p,t) else evaluate (q,t) := by
  rw [ifEq h,show (i2w (Int.ofNat n) : word α) = n2w n from natWord n]

theorem ifTestNat (h : get_var i t = some (Word x)) (n : Nat) :
    evaluate (.If .Test i (.Imm (Int.ofNat n)) p q,t) =
      if word_and x (n2w n) = n2w 0 then evaluate (p,t) else evaluate (q,t) := ifTest h n

theorem testPow (hd : good_dimindex α) (n : Nat) (hn : n < dimindex α) (w : word α) :
    (word_and w (n2w (2^n)) = n2w 0) ↔ ¬word_bit n w := by
  have hn' : n ≤ dimindex α - 1 := by omega
  simp only [word_bit,hn',true_and,fcp_index,if_pos hn]
  constructor
  · intro he
    have hb := congrArg (fun v => BitVec.getLsbD v n) he
    simp only [word_and,BitVec.getLsbD_and,n2w,BitVec.getLsbD_ofNat,Nat.testBit_two_pow,
      hn,decide_true,Bool.true_and,Bool.and_true,Nat.testBit_zero] at hb
    simp [hb]
  · intro he
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h : i = n
    · subst i
      rw [word_and,BitVec.getLsbD_and, Bool.not_eq_true _ |>.mp he]
      simp [n2w]
    · simp [word_and,n2w,BitVec.getLsbD_ofNat,Nat.testBit_two_pow,h,Ne.symm h]

theorem eLoad (hg : get_var i t = some (Word a)) (hd : t.mdomain a) (hm : t.memory a = Word x) :
    evaluate (.Assign j (.Load (.Var i)),t) = (none,set_var j (Word x) t) := by
  apply assignStep
  simp [word_exp,hg,mem_load,hd,hm]

theorem eAnd (hg : get_var i t = some (Word x)) {n : Int} (hn : i2w n = y) :
    word_exp t (.Op .And [.Var i,.Const n]) = some (Word (word_and x y)) := by
  simp [word_exp,hg,the_words,word_op,hn,word_and,n2w,BitVec.neg_one_eq_allOnes]

theorem eAdd (hg : get_var i t = some (Word x)) {n : Int} (hn : i2w n = y) :
    word_exp t (.Op .Add [.Var i,.Const n]) = some (Word (word_add x y)) := by
  simp [word_exp,hg,the_words,word_op,hn,word_add,n2w]

theorem eLen (h : Setup c t) (hg : get_var i t = some (Word x)) :
    word_exp t (.Shift .Lsr (.Var i) (.Const (int_of_num (arch_width_bits c.arch_width - c.len_size)))) =
      some (Word (word_gcFunctions.decode_length c x)) := by
  obtain ⟨_,_,hw,_,_,_,_,_,hn,hl,_⟩ := h
  rw [hw]
  exact shiftNat .Lsr (by rw [word_exp,hg]) (by omega : dimindex α - c.len_size < dimindex α)

theorem eTag (h : Setup c t) (hg : get_var i t = some (Word x)) :
    word_exp t (.Shift .Lsr (.Op .And [.Var i,.Const (data_to_word.tag_mask c)]) (.Const (int_of_num 4))) =
      some (Word (word_lsr (word_and x (tag_mask c)) 4)) := by
  obtain ⟨_,hs,hw,_,_,_,_,_,_,_,_⟩ := h
  exact shiftNat .Lsr (eAnd hg (compiler_tag_mask_i2w c ⟨hw,hs⟩)) (by omega : 4 < dimindex α)

theorem bytesImm (h : Setup c t) : (i2w (Int.ofNat (arch_bytes c.arch_width)) : word α) = bytes_in_word :=
  (natWord _).trans (arch_bytes_word c h.2.2.1)

theorem tailDone {loc : Nat} {args : List Nat} {ws : List (word_loc α)}
    {md : backend_common.metadata}
    (hg : get_vars args t = some ws) (hc : lookup loc t.code = some (ws.length,p,md))
    (ht : t.clock ≠ 0) (h : Done (call_env ws (lookup loc t.stack_size) (dec_clock t)) l1 l2 z k B p) :
    Done t l1 l2 z k B (.Call none (some loc) args none) := by
  obtain ⟨ck,perm,sm,he,hm,hk⟩ := h
  refine ⟨ck,perm,sm,?_,hm,hk⟩
  rw [evaluate,hg]
  simp only [bad_dest_args,reduceCtorEq,false_and, if_false,add_ret_loc,find_code,hc,if_true,ht,
    he,bad_fun_return]
  <;> rfl

theorem tailBound (h : Ready c t l wck B) {loc : Nat} (hb : option_le (lookup loc t.stack_size) (largest t.stack_size))
    (ws : List (word_loc α)) :
    option_le (call_env ws (lookup loc t.stack_size) (dec_clock t)).stack_max B := by
  change option_le (OPTION_MAP2 max t.stack_max (plus (stack_size t.stack) (lookup loc t.stack_size))) B
  rw [capMax]
  exact capLe h.2.2.1 (transLe (addLe (transLe hb (oneLe _ _)) _) h.2.2.2)

theorem tailList (h : Ready c t l wck B) (ht : l ≠ 0)
    (he : word_eq_list c t.store t.mdomain t.memory (l-1) wck w a b = some (z,k,k'))
    (ih : ListCase α C F (l-1)) {args : List Nat}
    (hg : get_vars args t = some [Loc l1 l2,Word w,Word a,Word b]) :
    Done t l1 l2 z k B (.Call none (some Equal1_location) args none) := by
  obtain ⟨md,hc⟩ := h.1.2.2.2.2.2.1
  have hl := h.2.1
  apply tailDone (p := Equal1_code c) hg hc (by omega)
  have hb : option_le (lookup Equal1_location t.stack_size) (largest t.stack_size) :=
    transLe (leftLe _ _) (rightLe _ _)
  apply ih (t := call_env [Loc l1 l2,Word w,Word a,Word b] (lookup Equal1_location t.stack_size) (dec_clock t)) he
  · exact ⟨h.1,Nat.sub_le_sub_right hl 1,tailBound h hb _,h.2.2.2⟩
  · exact Or.inr rfl
  all_goals simp [get_var,call_env,misc.fromList2,FOLDL,Aux.lookup_insert]

theorem tailCompare (h : Ready c t l wck B) (ht : ¬l ≤ dimword α)
    (h0 : get_var 0 t = some (Loc l1 l2)) (hx : get_var 2 t = some (Word x)) (hy : get_var 4 t = some (Word y))
    (he : word_num_cmp c t.store t.mdomain t.memory x y = some z)
    (hb : ¬word_bit 0 x → word_bit 0 y) :
    Done t l1 l2 z (l - dimword α) B (.Call none (some Compare_location) [0,2,4] none) := by
  obtain ⟨_,_,hw,hs,_,_,⟨md,hc⟩,hcompare,hz,hlt,hd⟩ := h.1
  have hl := h.2.1
  have hg : get_vars [0,2,4] t = some [Loc l1 l2,Word x,Word y] := by simp [get_vars,h0,hx,hy]
  apply tailDone (p := Compare_code c) hg hc (by omega)
  let u := call_env [Loc l1 l2,Word x,Word y] (lookup Compare_location t.stack_size) (dec_clock t)
  have hu : u.clock = t.clock - 1 := rfl
  obtain ⟨k,sm,hev,hsm,hclk⟩ := Compare_code_word_num_cmp c u x y z l1 l2
    ⟨he,hb,hw,hs,hz,hlt,hcompare,by simp [u,get_var,call_env,misc.fromList2,FOLDL,Aux.lookup_insert],
     by simp [u,get_var,call_env,misc.fromList2,FOLDL,Aux.lookup_insert],
     by simp [u,get_var,call_env,misc.fromList2,FOLDL,Aux.lookup_insert],by omega,hd⟩
  have h1 : option_le (lookup Compare_location t.stack_size) (largest t.stack_size) :=
    transLe (transLe (leftLe _ _) (rightLe _ _)) (rightLe _ _)
  have h2 : option_le (lookup Compare1_location t.stack_size) (largest t.stack_size) :=
    transLe (transLe (rightLe _ _) (rightLe _ _)) (rightLe _ _)
  refine ⟨k,u.permute,sm,hev,transLe hsm (capLe (tailBound h h1 _) ?_),by omega⟩
  exact transLe (addLe (transLe h2 (oneLe _ _)) _) h.2.2.2

end Aux.M19PartF
