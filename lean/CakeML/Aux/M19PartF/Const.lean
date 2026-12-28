import CakeML.Aux.M19PartF.Rel
open HOL Classical wordSem data_to_word_memoryProof data_to_word_gcProof
open data_to_word_assign_commonProof
open data_to_word (config adjust_var real_addr shift_length list_Seq)
open asm (arch_bytes arch_width_bits)
open misc (good_dimindex)
open dataSem (v Boolv do_stack do_lim_safe do_app do_app_aux)
open semanticPrimitives (Rval Cmp_val)
open closLang (BlockOp)
namespace Aux.M19PartF

variable {α C F : Type} [Nonempty α] [Nonempty C] [Nonempty F]
  {t : wordSem.state α C F} {s : dataSem.state C F} {c : config} {l1 l2 : Nat}
  {locs : List (Nat × Nat)} {op : closLang.op} {vs : List v}

open data_to_word (part_to_words assign_EqualConst MemEqList)

theorem temp5 (h : state_rel c l1 l2 s t none locs) (x : word_loc α) :
    state_rel c l1 l2 s (wordSem.set_var 5 x t) none locs := by
  rw [state_rel_thm] at h ⊢
  obtain ⟨a,b,d,e,f,g,i,j,k,l,m,n,o,p,q,r,u,v,w,z,y⟩ := h
  refine ⟨a,b,d,e,f,g,i,j,k,l,m,?_,?_,p,q,r,u,v,w,z,?_⟩
  · intro _
    change sptree.lookup 0 (sptree.insert 5 x _) = _
    rw [Aux.lookup_insert_ne _ _ _ _ (by decide)]
    exact n rfl
  · intro a ha
    change IS_SOME (sptree.lookup (adjust_var a) (sptree.insert 5 x _))
    rw [Aux.lookup_insert_ne _ _ _ _ (by unfold adjust_var; omega)]
    exact o a ha
  · simp only [wordSem.set_var,inter_insert_ODD_adjust_set_alt _ _ _ 5 (by simp [ODD])]
    exact y

def Writes (c : config) (l1 l2 : Nat) (s : dataSem.state C F) (t : wordSem.state α C F)
    (locs : List (Nat × Nat)) (d : Nat) (b : Prop) (p : wordLang.prog) : Prop :=
  ∃ r, evaluate (p,t) = (none,r) ∧ state_rel c l1 l2 (dataSem.set_var d (Boolv b) s) r none locs

variable {d i : Nat} {x a : word α} {b : Prop} {e : wordLang.exp}

theorem writesZero (h : state_rel c l1 l2 s t none locs) (hb : ¬b) :
    Writes c l1 l2 s t locs d b (.Assign (adjust_var d) (.Const 0)) := by
  refine ⟨_,constStep _ 0 t,?_⟩
  simpa only [boolW,if_neg hb] using storeBool d b h

theorem writesEq (h : state_rel c l1 l2 s t none locs) (hx : get_var i t = some (Word x))
    (k : Int) (he : (x = i2w k) = b) :
    Writes c l1 l2 s t locs d b
      (.If .Equal i (.Imm k) (.Assign (adjust_var d) (.Const 2)) (.Assign (adjust_var d) (.Const 0))) := by
  refine ⟨_,?_,storeBool d b h⟩
  rw [ifEq hx]
  unfold boolW
  subst b
  split
  · exact constStep _ 2 t
  · exact constStep _ 0 t

noncomputable def checkWords (c : config) (d : Nat) (e : wordLang.exp) (ws : List Int) :=
  list_Seq [.Assign 1 (.Const 0),.Assign 3 e, MemEqList c 0 ws,.Assign (adjust_var d) (.Var 1)]

theorem writesMem (h : state_rel c l1 l2 s t none locs) (ws : List Int)
    (he : word_exp (wordSem.set_var 1 (Word (n2w 0)) t) e = some (Word a))
    (hm : word_mem_eq a (MAP i2w ws) t.mdomain t.memory = some b) :
    Writes c l1 l2 s t locs d b (checkWords c d e ws) := by
  let t1 := wordSem.set_var 1 (Word (n2w 0)) t
  let t3 := wordSem.set_var 3 (Word a) t1
  have h3 : state_rel c l1 l2 s t3 none locs := by
    unfold t3 t1 wordSem.set_var
    rw [state_rel_insert_3,state_rel_insert_1]
    exact h
  have hw := (envFacts h).2.2.1
  have ha : word_add a (i2w 0) = a := by
    rw [show (i2w 0 : word α) = n2w 0 from natWord 0]
    simp [word_add, n2w]
  obtain ⟨z,hz⟩ := memEq (t := t3) (x := a) c ws 0 b (by rw [ha];exact hm) hw
    (by simp [t3,wordProps.get_var_set_var])
  let t5 := if ¬ws = [] then wordSem.set_var 5 z t3 else t3
  let r := if b then wordSem.set_var 1 (Word (n2w 2)) t5 else t5
  have hev : evaluate (MemEqList c 0 ws,t3) = (none,r) := by
    rw [hz]
    unfold r t5
    by_cases hb : b <;> by_cases hw : ws = [] <;> simp only [hb,hw, if_true, if_false, not_true_eq_false, not_false_eq_true] <;> rfl
  have hr : state_rel c l1 l2 s r none locs := by
    have h5 : state_rel c l1 l2 s t5 none locs := by
      unfold t5; split
      · exact temp5 h3 z
      · exact h3
    unfold r; split
    · unfold wordSem.set_var; rw [state_rel_insert_1]; exact h5
    · exact h5
  have hget : get_var 1 r = some (Word (boolW b)) := by
    unfold r t5 t3 t1 boolW
    split <;> split <;> simp [wordProps.get_var_set_var]
  refine ⟨_,?_,storeBool d b hr⟩
  unfold checkWords
  simp only [list_Seq]
  have h0 : evaluate (.Assign 1 (.Const 0),t) = (none,t1) := constStep 1 0 t
  have ha3 : evaluate (.Assign 3 e,t1) = (none,t3) := assignStep he
  rw [seqStep h0,seqStep ha3,seqStep hev (by unfold r t5; split <;> split <;> rfl)
    (by unfold r t5; split <;> split <;> rfl)]
  exact assignStep (by rw [word_exp,hget])

theorem word64Parts {w : word64} (hw : arch_width_bits c.arch_width = dimindex α) :
    let ws := if c.arch_width = asm.Arch32 then
      [Int.ofNat (w2n w / 2 ^ 32), Int.ofNat (w2n w % 2 ^ 32)] else [Int.ofNat (w2n w)]
    (MAP i2w ws : List (word α)) = if dimindex α < 64 then
       [word_extract 63 32 w, word_extract 31 0 w] else [word_extract 63 0 w] := by
  have hn : w2n w < 2 ^ 64 := by simpa only [Aux.dimindex_64] using w.isLt
  have he : w2n w / 2 ^ 32 < 2 ^ 32 := by omega
  have hn' : w2n w < 2 ^ dimindex (Fin 64) := w.isLt
  have hm : w2n w / 2 ^ 32 < 2 ^ dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
  have hr : w2n w % 2 ^ 32 < 2 ^ dimindex (Fin 64) := by rw [Aux.dimindex_64]; omega
  have hi : ∀ n, (i2w (Int.ofNat n) : word α) = n2w n := natWord
  cases ha : c.arch_width <;> rw [ha] at hw <;> simp only [arch_width_bits] at hw <;>
    simp only [MAP, List.map_cons, List.map_nil, hi, ← hw, word_extract, word_bits, BITS, w2w,
      show 32 < 64 by decide, show ¬64 < 64 by decide, if_true, if_false, Nat.pow_zero, Nat.div_one] <;>
    simp only [w2n,n2w,BitVec.toNat_ofNat,Aux.dimindex_64,List.cons.injEq,and_true] <;>
    unfold w2n at hn he hm hr hn' <;> try (constructor <;> congr 1 <;> omega)
  simp only [reduceCtorEq,if_false,List.map_cons,List.map_nil,hi,n2w,List.cons.injEq,and_true]
  congr 1; omega

theorem strRound (xs : List word8) (str : mlstring.mlstring) :
    (str = mlstring.implode (MAP (CHR ∘ w2n) xs)) =
      (xs = MAP (n2w ∘ ORD) (mlstring.explode str)) := by
  have h1 : ∀ x : word8, (n2w (ORD (CHR (w2n x))) : word8) = x := by
    intro x
    have hx : w2n x < 256 := by simpa only [Aux.dimindex_8] using x.isLt
    rw [CHR,dif_pos hx]
    change BitVec.ofNat _ x.toNat = x
    simp
  have h2 : ∀ x : char, CHR (w2n (n2w (ORD x) : word8)) = x := by
    intro x
    have hx : ORD x < 256 := x.val.isLt
    unfold w2n n2w
    rw [BitVec.toNat_ofNat,Aux.dimindex_8,Nat.mod_eq_of_lt hx,CHR,dif_pos hx]
    rfl
  apply propext
  constructor
  · intro h
    rw [h,mlstring.explode_implode]
    clear h
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [MAP,List.map_cons, Function.comp_apply,h1,List.cons.injEq,true_and]; exact ih
  · intro h
    rw [h]
    have he : ∀ l : List char, MAP (CHR ∘ w2n) (MAP ((n2w : Nat → word8) ∘ ORD) l) = l := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih => simp only [MAP,List.map_cons, Function.comp_apply,h2,List.cons.injEq,true_and]; exact ih
    rw [he,mlstring.implode_explode]

theorem offsetAddr (h : state_rel c l1 l2 s t none locs)
    (hx : get_var (adjust_var i) t = some (Word x)) (ha : get_real_addr c t.store x = some a) :
    word_exp (wordSem.set_var 1 (Word (n2w 0)) t)
      (.Op .Add [real_addr c (adjust_var i),.Const (Int.ofNat (arch_bytes c.arch_width))]) =
      some (Word (word_add a bytes_in_word)) := by
  obtain ⟨hd,hs,hw,_⟩ := envFacts h
  have he : word_exp (wordSem.set_var 1 (Word (n2w 0)) t) (real_addr c (adjust_var i)) = some (Word a) :=
    word_exp_real_addr c t x a i ⟨ha,hs,hd,hw,hx⟩ _
  have hi : (i2w (Int.ofNat (arch_bytes c.arch_width)) : word α) = bytes_in_word :=
    (natWord _).trans (arch_bytes_word c hw)
  rw [word_exp]
  simp only [List.map_cons,List.map_nil,he,word_exp,hi,the_words,word_op]
  simp [word_add,n2w]

theorem const64 (n l d : Nat) (i : Nat) (u w : word64)
    (h : state_rel c l1 l2 s t none locs) (hg : dataSem.get_var i s.locals = some (.Word64 u)) :
    Writes c l1 l2 s t locs d (w = u) (assign_EqualConst (.W64 w) c n l d none i).1 := by
  obtain ⟨hd,_,hw,_⟩ := envFacts h
  obtain ⟨v,_,hv,hm⟩ := readVal h hg
  obtain ⟨x,a,ws,k,rfl,ha,he,hk,hs⟩ := memory_rel_Word64_const_test _ _ _ _ _ _ _ _ _ _ _ w ⟨hm,hd⟩
  let is := if c.arch_width = asm.Arch32 then
      [Int.ofNat (w2n w / 2 ^ 32), Int.ofNat (w2n w % 2 ^ 32)] else [Int.ofNat (w2n w)]
  have hw' : MAP i2w is = ws := by
    rw [show (MAP i2w is : List (word α)) = _ from word64Parts (w := w) hw]
    split at hs <;> simp [*,eq_comm]
  have hl : LENGTH ws = is.length := by rw [← hw']; simp [MAP,LENGTH]
  rw [hl] at hk
  rw [assign_EqualConst,part_to_words]
  dsimp only
  unfold is at hk
  rw [hk]
  simp only [not_true_eq_false,if_false,List.drop_succ_cons,List.drop_zero,List.map_map]
  apply writesMem h _ (offsetAddr h hv ha)
  simp only [Function.comp_def]
  rw [show is.map (fun x => x) = is by simp]
  change word_mem_eq _ (MAP i2w is) _ _ = _
  rw [hw',show (w = u) = (u = w) from propext eq_comm]
  exact he

theorem constStr (n l d i : Nat) (bl : Prop) (j : Nat) (bs : List word8) (str : mlstring.mlstring)
    (h : state_rel c l1 l2 s t none locs) (hg : dataSem.get_var i s.locals = some (.RefPtr bl j))
    (hb : sptree.lookup j s.refs = some (bvlSem.ByteArray True bs)) :
    Writes c l1 l2 s t locs d (bs = MAP (n2w ∘ ORD) (mlstring.explode str))
      (assign_EqualConst (.Str str) c n l d none i).1 := by
  obtain ⟨hd,hs,hw,_⟩ := envFacts h
  obtain ⟨v,_,hv,hm⟩ := readVal h hg
  have he := memory_rel_String_const_test _ _ _ _ _ _ _ _ _ _ _ _ _ str ⟨hm,hb,hd⟩
  dsimp only at he
  rw [← strRound,assign_EqualConst]
  cases hp : part_to_words c LN (.Str str) 0 with
  | none => exact writesZero h (he.1 hp)
  | some x =>
    obtain ⟨⟨rel,z⟩,ws⟩ := x
    have hr : rel = True := by
      rw [part_to_words] at hp
      split at hp <;> cases hp
      rfl
    subst rel
    obtain ⟨w,a,rfl,ha,hmem⟩ := he.2 _ _ hp
    simp only [not_true_eq_false,if_false]
    refine writesMem h (ws.map Prod.snd) (a := a)
      (word_exp_real_addr c t w a i ⟨ha,hs,hd,hw,hv⟩ _) ?_
    simpa only [MAP,List.map_map] using hmem

theorem intParts (j : Int) (hw : arch_width_bits c.arch_width = dimindex α)
    (hb : ¬data_to_word.small_int (dimindex α) j)
    (aux : ∀ (β : Type) [Nonempty β], dimindex α = dimindex β →
        (n2mw j.natAbs : List (word β)).map w2i = (n2mw j.natAbs : List (word α)).map w2i) :
    match part_to_words c LN (.Int j) 0 with
    | none => (bignum_words c j : Option (List (word α))) = none
    | some ((rel,_),ws) => rel ∧ (bignum_words c j : Option (List (word α))) =
         some (MAP i2w (ws.map Prod.snd)) := by
  have he : (if c.arch_width = asm.Arch32 then ((i2mw j : Prop × List word32).2.map w2i)
    else ((i2mw j : Prop × List word64).2.map w2i)) =
      ((i2mw j : Prop × List (word α)).2.map w2i) := by
    cases ha : c.arch_width <;> rw [ha] at hw <;> simp only [if_true,reduceCtorEq,if_false,i2mw]
    · exact aux _ (hw.symm.trans Aux.dimindex_32.symm)
    · exact aux _ (hw.symm.trans Aux.dimindex_64.symm)
  rw [part_to_words]
  dsimp only
  rw [hw, if_neg hb, he]
  simp only [bignum_words,i2mw,ite_self,List.length_map,LENGTH]
  cases hh : data_to_word.encode_header c (if j < 0 then 7 else 3) (n2mw j.natAbs : List (word α)).length
  · by_cases hj : j < 0 <;> simp [hj] at hh <;> simp [hj,hh]
  · have hi : ∀ n, (i2w (Int.ofNat n) : word α) = n2w n := natWord
    simp only [MAP,List.map_cons,hi,List.map_map,Function.comp_def,
      data_to_word_memoryProof.n2mw_w2i_i2w (α := α) (β := α) j.natAbs rfl]
    exact ⟨trivial,by
      have hr := data_to_word_memoryProof.n2mw_w2i_i2w (α := α) (β := α) j.natAbs rfl
      simp only [MAP,Function.comp_def] at hr
      rw [hr]
      by_cases hj : j < 0 <;> simp [hj] at hh <;> simp [hj,hh]⟩

theorem constInt (n l d i : Nat) (u j : Int)
    (h : state_rel c l1 l2 s t none locs) (hg : dataSem.get_var i s.locals = some (.Number u))
    (aux : ∀ (j : Nat) (β : Type) [Nonempty β], dimindex α = dimindex β →
        (n2mw j : List (word β)).map w2i = (n2mw j : List (word α)).map w2i) :
    Writes c l1 l2 s t locs d (j = u) (assign_EqualConst (.Int j) c n l d none i).1 := by
  obtain ⟨hd,hs,hw,_⟩ := envFacts h
  obtain ⟨v,_,hv,hm⟩ := readVal h hg
  obtain ⟨w,rfl⟩ := memory_rel_Number_IMP_Word _ _ _ _ _ _ _ _ _ _ _ hm
  have he := memory_rel_Number_const_test _ _ _ _ _ _ _ _ _ _ _ j ⟨hm,hd⟩
  rw [assign_EqualConst,show (j = u) = (u = j) from propext eq_comm]
  by_cases hj : data_to_word.small_int (dimindex α) j
  · rw [if_pos hj] at he
    rw [part_to_words, hw, if_pos hj]
    simp only [not_false_eq_true,if_true]
    apply writesEq h hv
    rw [compiler_Smallnum_i2w,← he]
    exact propext eq_comm
  rw [if_neg hj] at he
  have hp := intParts (c := c) j hw hj (aux j.natAbs)
  cases heq : part_to_words c LN (.Int j) 0 with
  | none =>
    rw [heq] at hp
    rw [hp] at he
    exact writesZero h he
  | some p =>
    obtain ⟨⟨rel,z⟩,ws⟩ := p
    rw [heq] at hp
    obtain ⟨hr,hh⟩ := hp
    rw [hh] at he
    simp only [hr,not_true_eq_false,if_false] at he ⊢
    unfold Writes
    rw [ifBit hv]
    split
    · next hn =>
        rw [if_pos hn] at he
        exact writesZero h he
    · next hn =>
        rw [if_neg hn] at he
        obtain ⟨a,ha,hm⟩ := he
        exact writesMem h _ (word_exp_real_addr c t w a i ⟨ha,hs,hd,hw,hv⟩ _) hm

theorem constAux {p : closLang.const_part} {y : v} {s' : dataSem.state C F}
    (h : do_app_aux (BlockOp (.EqualConst p)) vs s = Rval (y,s')) :
    ∃ x, vs = [x] ∧ s' = s ∧
    ((∃ j u, p = .Int j ∧ x = .Number u ∧ y = Boolv (j = u)) ∨
     (∃ j u, p = .W64 j ∧ x = .Word64 u ∧ y = Boolv (j = u)) ∨
     (∃ str b j bs, p = .Str str ∧ x = .RefPtr b j ∧
       sptree.lookup j s.refs = some (bvlSem.ByteArray True bs) ∧
       y = Boolv (bs = MAP (n2w ∘ ORD) (mlstring.explode str)))) := by
  simp only [do_app_aux] at h
  repeat' first | contradiction | split at h
  all_goals cases h
  · exact ⟨_,rfl,rfl,Or.inl ⟨_,_,rfl,rfl,rfl⟩⟩
  · next h =>
      refine ⟨_,rfl,rfl,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,?_,rfl⟩)⟩
      rw [← propext (iff_true_intro h)]
      assumption
  · exact ⟨_,rfl,rfl,Or.inr (Or.inl ⟨_,_,rfl,rfl,rfl⟩)⟩

theorem constGoal {p : closLang.const_part} {y : v} {s' : dataSem.state C F} {args : List Nat}
    (h : state_rel c l1 l2 s t none locs)
    (hg : dataSem.get_vars args s.locals = some vs)
    (ha : do_app (BlockOp (.EqualConst p)) vs s = Rval (y,s'))
    (n l d : Nat) (aux : ∀ (j : Nat) (β : Type) [Nonempty β], dimindex α = dimindex β →
        (n2mw j : List (word β)).map w2i = (n2mw j : List (word α)).map w2i) :
    ∃ r, evaluate ((data_to_word.assign c n l d (BlockOp (.EqualConst p)) args none).1,t) = (none,r) ∧
      state_rel c l1 l2 (dataSem.set_var d y s') r none locs := by
  rw [noSpace (by simp [dataLang.op_space_reset]) (by rfl)] at ha
  obtain ⟨x,rfl,rfl,hx⟩ := constAux ha
  obtain ⟨i,is,rfl,hi,ht⟩ := getCons hg
  have := getNil ht
  subst is
  have hp := prepRel (BlockOp (.EqualConst p)) [x] h
  rcases hx with ⟨j,u,rfl,rfl,rfl⟩ | ⟨j,u,rfl,rfl,rfl⟩ | ⟨str,b,j,bs,rfl,rfl,hb,rfl⟩
  · exact constInt n l d i u j hp hi aux
  · exact const64 n l d i u j hp hi
  · exact constStr n l d i b j bs str hp hi hb

end Aux.M19PartF
