import CakeML.Aux.M19PartF.Run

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

noncomputable def listNames : spt Unit := sptree.list_insert [0,2,4,6] LN

def Four (t : state α C F) (l1 l2 : Nat) (w a b : word α) :=
  get_var 0 t = some (Loc l1 l2) ∧ get_var 2 t = some (Word w) ∧
  get_var 4 t = some (Word a) ∧ get_var 6 t = some (Word b)

theorem cutFour (h : Four t l1 l2 w a b) :
    ∃ env, cut_envs (listNames,LN) t.locals = some env ∧
      Four {t with locals := sptree.union env.2 env.1} l1 l2 w a b ∧ domain listNames ≠ EMPTY := by
  obtain ⟨h0,h2,h4,h6⟩ := h
  unfold get_var at *
  have hn : ∀ i, domain listNames i ↔ i ∈ [0,2,4,6] := by
    intro i; rw [listNames,domain_list_insert_thm]
    simp [UNION,LIST_TO_SET,Aux.domain_iff, Aux.lookup_LN]
  have hs : SUBSET (domain listNames) (domain t.locals) := by
    intro i hi
    rw [hn] at hi
    rw [Aux.domain_iff]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> exact ⟨_,by assumption⟩
  have he : SUBSET (domain (LN : spt Unit)) (domain t.locals) := by
    simp [SUBSET,Aux.domain_iff,Aux.lookup_LN]
  refine ⟨(sptree.inter t.locals listNames,sptree.inter t.locals (LN : spt Unit)),?_,?_,?_⟩
  · simp [cut_envs,cut_names,hs,he]
  · have keep : ∀ i, i ∈ [0,2,4,6] → lookup i (sptree.union (sptree.inter t.locals (LN : spt Unit))
        (sptree.inter t.locals listNames)) = lookup i t.locals := by
      intro i hi
      obtain ⟨_,hu⟩ := (Aux.domain_iff listNames i).mp ((hn i).mpr hi)
      simp [Aux.lookup_union,Aux.lookup_inter,Aux.lookup_LN,hu]
    simp only [Four,get_var,keep 0 (by decide),keep 2 (by decide),keep 4 (by decide),keep 6 (by decide),
      h0,h2,h4,h6,true_and]
  · intro heq
    have hz := (hn 0).mpr (by decide)
    rw [heq] at hz
    exact hz

theorem valueSpec (ih : ValueCase α C F l) :
    EqSpec c t l1 l2 l wck x y z k k' := by
  intro he h hl hsz
  exact ih he ⟨h,hl,leftLe ..,rightLe ..⟩ (Or.inl hsz)

theorem nestedBudget (h : Ready c t l wck B) (hs : sane_locals_size t) (hn : wck ≠ 0) :
    option_le (plus (plus (stack_size t.stack) t.locals_size)
      (eq_code_stack_max (wck-1+1) t.stack_size)) B := by
  have hl : option_le t.locals_size (largest t.stack_size) := by
    rcases hs with he|he <;> rw [he]
    · exact leftLe _ _
    · exact transLe (leftLe _ _) (rightLe _ _)
  rw [addAssoc, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
  apply transLe _ h.2.2.2
  apply addLe
  change option_le (plus t.locals_size (OPTION_MAP (wck * ·) (largest t.stack_size)))
    (OPTION_MAP ((wck+1) * ·) (largest t.stack_size))
  cases he : largest t.stack_size <;> cases hu : t.locals_size <;>
    simp [he,hu,option_le,plus,OPTION_MAP,OPTION_MAP2,Nat.succ_mul] at hl ⊢ <;> omega

noncomputable def nextList (c : config) : prog :=
  list_Seq [.If .Equal 5 (.Imm 1) .Skip (.Return 0 [5]),
    .Assign 2 (.Op .Sub [.Var 2,.Const 1]),
    .Assign 4 (.Op .Add [.Var 4,.Const (Int.ofNat (arch_bytes c.arch_width))]),
    .Assign 6 (.Op .Add [.Var 6,.Const (Int.ofNat (arch_bytes c.arch_width))]),
    .Call none (some Equal1_location) [0,2,4,6] none]

theorem ifOne (hg : get_var i t = some (Word x)) :
    evaluate (.If .Equal i (.Imm 1) p q,t) =
      if x = n2w 1 then evaluate (p,t) else evaluate (q,t) := ifNat hg 1

theorem ifZero (hg : get_var i t = some (Word x)) :
    evaluate (.If .Equal i (.Imm 0) p q,t) =
      if x = n2w 0 then evaluate (p,t) else evaluate (q,t) := ifNat hg 0

theorem advanceList (h : Ready c t l wck B) (ht : l ≠ 0) (hf : Four t l1 l2 w a b)
    (h5 : get_var 5 t = some (Word (n2w 1)))
    (he : word_eq_list c t.store t.mdomain t.memory (l-1) wck
      (word_sub w (n2w 1)) (word_add a bytes_in_word) (word_add b bytes_in_word) = some (z,k,k'))
    (ih : ListCase α C F (l-1)) :
    Done t l1 l2 z k B (nextList c) := by
  obtain ⟨h0,h2,h4,h6⟩ := hf
  simp only [nextList,list_Seq]
  apply stepSkip ((ifOne h5).trans ((if_pos rfl).trans (skipEv t)))
  apply stepSet (subStep h2)
  let u := set_var 2 (Word (word_sub w (n2w 1))) t
  have h4' : get_var 4 u = some (Word a) := regKeep h4
  apply stepSet (assignStep (eAdd h4' (bytesImm h.1)))
  let v := set_var 4 (Word (word_add a bytes_in_word)) u
  have h6' : get_var 6 v = some (Word b) := by simp [v,u,wordProps.get_var_set_var,h6]
  apply stepSet (assignStep (eAdd h6' (bytesImm h.1)))
  let t' := set_var 6 (Word (word_add b bytes_in_word)) v
  apply tailList (t := t') h ht he ih
  simp [get_vars,t',v,u,wordProps.get_var_set_var,h0]

theorem stopList (h0 : get_var 0 t = some (Loc l1 l2)) (h5 : get_var 5 t = some (Word z))
    (hz : z ≠ n2w 1) (h : Ready c t l wck B) : Done t l1 l2 z l B (nextList c) := by
  simp only [nextList,list_Seq]
  apply finishSeq
  apply via ((ifOne h5).trans (if_neg hz))
  refine ⟨t.clock,t.permute,t.stack_max,?_,h.2.2.1,h.2.1⟩
  rw [evaluate]
  simp [get_vars,h0,h5,flush_state]

noncomputable def listCall : prog :=
  .Call (some ([5],(listNames,LN),.Skip,Equal1_location,2)) (some Equal_location) [1,3] none

theorem listContinue {mid : word α} {lk wk : Nat}
    (h : Ready c t l wck B) (hs : sane_locals_size t)
    (hl : l ≠ 0) (hw : wck ≠ 0) (hf : Four t l1 l2 w a b)
    (hg : get_vars [1,3] t = some [Word x,Word y])
    (he : word_eq c t.store t.mdomain t.memory (l-1) (wck-1) x y = some (mid,lk,wk))
    (hh : (if ¬mid = n2w 1 then some (mid,lk,wck)
           else if lk = 0 then none else word_eq_list c t.store t.mdomain t.memory (lk-1) wck
             (word_sub w (n2w 1)) (word_add a bytes_in_word) (word_add b bytes_in_word)) = some (z,k,k'))
    (iv : ValueCase α C F (l-1)) (il : ∀ n, n < l → ListCase α C F n) :
    Done t l1 l2 z k B (.Seq listCall (nextList c)) := by
  obtain ⟨env,hc,hfour,hne⟩ := cutFour hf
  obtain ⟨md,hcode⟩ := h.1.2.2.2.2.1
  have ht := h.2.1
  have hd := enterDone (t := t) (env := env) (l1 := Equal1_location) (l2 := 2)
    (valueSpec iv) he h.1 (Nat.sub_le_sub_right ht 1) h.2.2.1 (nestedBudget h hs hw)
  obtain ⟨ck,perm,sm,hev,hm,hk,hck⟩ := evalCall (d := 5) hcode hg hne hc (by omega) hd
  let u := set_var 5 (Word mid) {t with locals := sptree.union env.2 env.1,clock := ck,permute := perm,stack_max := sm}
  have hu : Ready c u lk wck B := ⟨h.1,hk,hm,h.2.2.2⟩
  have h5 : get_var 5 u = some (Word mid) := regSet .. 
  have hu4 : Four u l1 l2 w a b := by
    unfold Four get_var at hfour
    simp only [Four,get_var,u,set_var,Aux.lookup_insert]
    simpa using hfour
  have done : Done u l1 l2 z k B (nextList c) := by
    split at hh
    · next hne' =>
      cases hh
      exact stopList hu4.1 h5 hne' hu
    · next hmid =>
      split at hh <;> try contradiction
      next hp =>
        have hle := (word_eq_LESS_EQ.1 _ _ _ _ _ _ _ _ _ _ _ he).1
        rw [not_not.mp hmid] at h5
        exact advanceList hu hp hu4 h5 hh (il _ (by omega))
  obtain ⟨ck',perm',sm',hr,hm',hk'⟩ := done
  refine ⟨ck',perm',sm',?_,hm',hk'⟩
  rw [evaluate,fixEval]
  unfold listCall
  rw [hev]
  exact hr

theorem listCaseProof (l : Nat) (iv : ∀ n, n < l → ValueCase α C F n)
    (il : ∀ n, n < l → ListCase α C F n) : ListCase α C F l := by
  intro c t d l1 l2 k k' w a b z B he h hs h0 h2 h4 h6
  rw [word_eq_list] at he
  change Done _ _ _ _ _ _ (.Seq (.If .Equal 2 (.Imm 0) (answer 1) .Skip)
    (.Seq (.Assign 1 (.Load (.Var 4))) (.Seq (.Assign 3 (.Load (.Var 6)))
      (.Seq listCall (nextList c)))))
  split at he
  · next hw =>
    cases he
    apply finishSeq
    apply via ((ifZero h2).trans (if_pos hw))
    exact doneAns h0 h.2.1 h.2.2.1 1
  next hw =>
    split at he <;> try contradiction
    next hd =>
      have ha := not_not.mp (fun hn => hd (Or.inl hn))
      have hb := not_not.mp (fun hn => hd (Or.inr (Or.inl hn)))
      have hl : l ≠ 0 := fun hz => hd (Or.inr (Or.inr (Or.inl hz)))
      have hz : d ≠ 0 := fun he => hd (Or.inr (Or.inr (Or.inr he)))
      cases hx : t.memory a with
      | Loc _ _ => simp [hx] at he
      | Word x =>
        cases hy : t.memory b with
        | Loc _ _ => simp [hx,hy] at he
        | Word y =>
          simp only [hx,hy] at he
          rw [fix_clock_word_eq] at he
          cases hm : word_eq c t.store t.mdomain t.memory (l-1) (d-1) x y with
          | none => rw [hm] at he; contradiction
          | some r =>
            obtain ⟨mid,lk,wk⟩ := r
            rw [hm] at he
            apply stepSkip ((ifZero h2).trans ((if_neg hw).trans (skipEv t)))
            apply stepSet (eLoad h4 ha hx)
            let u := set_var 1 (Word x) t
            have h6' : get_var 6 u = some (Word b) := regKeep h6
            apply stepSet (eLoad h6' hb hy)
            let v := set_var 3 (Word y) u
            have hf : Four v l1 l2 w a b := by
              simp [Four,v,u,wordProps.get_var_set_var,h0,h2,h4,h6]
            have hg : get_vars [1,3] v = some [Word x,Word y] := by
              simp [get_vars,v,u,wordProps.get_var_set_var]
            exact listContinue (t := v) h hs hl hz hf hg hm he (iv _ (by omega)) il

end Aux.M19PartF
