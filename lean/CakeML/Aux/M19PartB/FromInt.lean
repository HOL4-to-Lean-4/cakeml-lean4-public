import CakeML.Aux.M19PartB.Digits

open Classical
noncomputable section
namespace Aux.M19PartB
open HOL data_to_word_memoryProof data_to_word_gcProof data_to_word_assign_commonProof
open data_to_word (adjust_var config shift_length small_int)
open wordSem (word_loc Word evaluate get_var set_var word_exp)
open dataSem (v)
open closLang (WordOp)
open stackLang (NextFree Globals HeapLength)
open sptree (lookup)
open misc (good_dimindex)
open asm (arch_width_bits)
open backendProps (option_le)
open semanticPrimitives (Rval)
variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
variable {c : config} {l1 l2 dest : Nat} {s s2 : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
  {locs : List (Nat × Nat)} {op : closLang.word_op} {xs : List v} {val : v} {k : Nat}

open set_sep (STAR fun2set)
open data_to_word (word64_tag encode_header list_Seq WriteWord64 WriteWord64_on_32 real_addr
  assign_WordFromInt ShiftVar)
open wordLang (ShiftN)
open wordSem (word_add_carry)

open wordSem (word_cmp get_var_imm)
variable {h : Nat} {i : Int}

theorem take_true {p q : wordLang.prog} {a b : Nat} {x : word α} {cmp : asm.cmp}
    (hv : get_var a t = some (Word x)) (hc : word_cmp cmp (Word x) (Word (n2w b)) = some True)
    (g : result c l1 l2 s2 t locs dest val p) :
    result c l1 l2 s2 t locs dest val (.If cmp a (.Imm (Int.ofNat b)) p q) := by
  rw [choose hv hc,if_pos trivial]
  exact g

theorem take_false {p q : wordLang.prog} {a b : Nat} {x : word α} {cmp : asm.cmp}
    (hv : get_var a t = some (Word x)) (hc : word_cmp cmp (Word x) (Word (n2w b)) = some False)
    (g : result c l1 l2 s2 t locs dest val q) :
    result c l1 l2 s2 t locs dest val (.If cmp a (.Imm (Int.ofNat b)) p q) := by
  rw [choose hv hc,if_neg (by simp)]
  exact g

theorem eval_neg {a : Nat} {x : word α} (hv : get_var a t = some (Word x)) :
    word_exp t (.Op .Sub [.Const 0,.Var a]) = some (Word (word_sub (n2w 0) x)) :=
  eval_bin .Sub (lit _ 0) (eval_var hv)

theorem eval_compl {a : Nat} {x : word α} (hv : get_var a t = some (Word x)) :
    word_exp t (.Op .Xor [.Const (-1),.Var a]) = some (Word (~~~x)) := by
  have he := eval_bin .Xor (show word_exp t (.Const (-1)) = some (Word (i2w (-1))) by rw [word_exp])
    (eval_var hv)
  change word_exp t _ = some (Word (word_xor (i2w (-1)) x)) at he
  rw [xor_neg] at he
  exact he

theorem prepend_carry {p : wordLang.prog} {a b : Nat} {x y z : word α}
    (hr : state_rel c l1 l2 s t none locs) (hod : a % 2 = 1)
    (hx : get_var 11 t = some (Word x)) (hy : get_var b t = some (Word y))
    (hz : get_var 13 t = some (Word z))
    (g : let r := word_add_carry x y z
         let t' := set_var 13 (Word r.2) (set_var a (Word r.1) t)
         state_rel c l1 l2 s t' none locs → result c l1 l2 s2 t' locs dest val p) :
    result c l1 l2 s2 t locs dest val (.Seq (.Inst (.Arith (.AddCarry a 11 b 13))) p) := by
  let r := word_add_carry x y z
  let t' := set_var 13 (Word r.2) (set_var a (Word r.1) t)
  have he : evaluate (.Inst (.Arith (.AddCarry a 11 b 13)),t) = (none,t') := by
    rw [evaluate]
    simp only [wordSem.inst,wordSem.get_vars,hx,hy,hz]
    all_goals rfl
  exact continue_at (ls := t'.locals) (seq_at (ls := t'.locals) he) (g (tmp (tmp hr hod) (by decide)))

abbrev neg_tail (c : config) (h dest : Nat) :=
  list_Seq [.Assign 5 (.Op .Xor [.Const (-1),.Var 5]), .Assign 9 (.Op .Xor [.Const (-1),.Var 9]),
    .Inst (.Arith (.AddCarry 15 11 5 13)), .Inst (.Arith (.AddCarry 19 11 9 13)),
    WriteWord64_on_32 c h dest 15 19]

theorem long_negative (n : Nat)
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 3) (hsp : 3 ≤ s.space)
    (hd : dimindex α = 32) (hh : encode_header c word64_tag 2 = some h)
    (h5 : get_var 5 t = some (Word (n2w n))) (h9 : get_var 9 t = some (Word (n2w (n / dimword α))))
    (h11 : get_var 11 t = some (Word (n2w 0))) (h13 : get_var 13 t = some (Word (n2w 1))) :
    result c l1 l2 s2 t locs dest (v.Word64 (word_sub (n2w 0) (n2w n))) (neg_tail c h dest) := by
  simp only [neg_tail,list_Seq]
  apply prepend hr (by decide) (eval_compl h5)
  intro hr1
  have h9' : get_var 9 (set_var 5 (Word (~~~n2w n)) t) = some (Word (n2w (n / dimword α))) := by
    unfold get_var at *
    simp [set_var,Aux.lookup_insert,h9]
  apply prepend hr1 (by decide) (eval_compl h9')
  intro hr2
  unfold get_var at h11 h13
  apply prepend_carry hr2 (x := n2w 0) (y := ~~~n2w n) (z := n2w 1) (by decide)
  · simp [get_var,set_var,Aux.lookup_insert,h11]
  · simp [get_var,set_var,Aux.lookup_insert]
  · simp [get_var,set_var,Aux.lookup_insert,h13]
  dsimp only
  intro hr3
  let r := word_add_carry (n2w 0 : word α) (~~~n2w n) (n2w 1)
  apply prepend_carry hr3 (x := n2w 0) (y := ~~~n2w (n / dimword α)) (z := r.2) (by decide)
  · simp [get_var,set_var,Aux.lookup_insert,h11]
  · simp [get_var,set_var,Aux.lookup_insert]
  · simp [get_var,set_var,Aux.lookup_insert,r]
  dsimp only
  intro hr4
  have eq := neg_pair hd n
  apply box32 hr4 ha hsp hd hh
  · rw [eq.1]
    simp [get_var,set_var,Aux.lookup_insert]
  · rw [eq.2]
    simp [get_var,set_var,Aux.lookup_insert,r]
  · decide
  · decide

abbrev single32 (c : config) (h dest : Nat) : wordLang.prog :=
  .If .Test 3 (.Imm 16)
    (.Seq (.Assign 9 (.Const 0)) (WriteWord64_on_32 c h dest 5 9))
    (.Seq (.Assign 9 (.Const (-1)))
       (.Seq (.Assign 5 (.Op .Sub [.Const 0,.Var 5])) (WriteWord64_on_32 c h dest 5 9)))

abbrev multi32 (c : config) (h dest : Nat) : wordLang.prog :=
  .If .Test 3 (.Imm 16)
    (.Seq (.Assign 9 (load2 c (.Var 1))) (WriteWord64_on_32 c h dest 5 9))
    (.Seq (.Assign 11 (.Const 0)) (.Seq (.Assign 13 (.Const 1))
      (.Seq (.Assign 9 (load2 c (.Var 1))) (neg_tail c h dest))))

theorem sign_test {head : word α} (hs : (word_and head (n2w 16) = n2w 0) = (0 ≤ i)) :
    word_cmp .Test (Word head) (Word (n2w 16)) = some (0 ≤ i) := by
  rw [word_cmp,← hs]

theorem single32_run (i : Int) (head : word α)
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 3) (hsp : 3 ≤ s.space)
    (hd : dimindex α = 32) (hh : encode_header c word64_tag 2 = some h)
    (h3 : get_var 3 t = some (Word head)) (h5 : get_var 5 t = some (Word (n2w (Num (ABS i)))))
    (hs : (word_and head (n2w 16) = n2w 0) = (0 ≤ i)) (hn : Num (ABS i) ≠ 0)
    (hlt : Num (ABS i) < dimword α) :
    result c l1 l2 s2 t locs dest (v.Word64 (i2w i)) (single32 c h dest) := by
  unfold single32
  erw [choose (b := 16) h3 (sign_test hs)]
  rw [sign_repr]
  by_cases hp : 0 ≤ i
  · simp only [if_pos hp]
    apply prepend hr (by decide) (lit _ 0)
    intro hr'
    unfold get_var at h5
    apply box32 hr' ha hsp hd hh <;>
      simp [get_var,set_var,Aux.lookup_insert,low_nat hd,high_nat hd,h5,Nat.div_eq_of_lt hlt]
  · simp only [if_neg hp]
    apply prepend hr (x := Word (i2w (-1))) (by decide) (by rw [word_exp])
    intro hr'
    unfold get_var at h5
    apply prepend hr' (by decide) (eval_neg (x := n2w (Num (ABS i))) (by
      simp [get_var,set_var,Aux.lookup_insert,h5]))
    intro hr''
    have eq := short_neg hd _ hn hlt
    apply box32 hr'' ha hsp hd hh
    · rw [eq.1]; simp [get_var,set_var,Aux.lookup_insert]
    · rw [eq.2]; simp [get_var,set_var,Aux.lookup_insert]
    · decide
    · decide

theorem multi32_run (i : Int) (head addr : word α)
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 3) (hsp : 3 ≤ s.space)
    (hd : dimindex α = 32) (hh : encode_header c word64_tag 2 = some h)
    (h1 : get_var 1 t = some (Word addr)) (h3 : get_var 3 t = some (Word head))
    (h5 : get_var 5 t = some (Word (n2w (Num (ABS i)))))
    (hs : (word_and head (n2w 16) = n2w 0) = (0 ≤ i))
    (dm : t.mdomain (word_add addr (word_lsl bytes_in_word 1)))
    (mm : t.memory (word_add addr (word_lsl bytes_in_word 1)) = Word (n2w (Num (ABS i) / dimword α))) :
    result c l1 l2 s2 t locs dest (v.Word64 (i2w i)) (multi32 c h dest) := by
  have hw := (get_mem hr).2.2.1
  unfold multi32
  erw [choose (b := 16) h3 (sign_test hs)]
  rw [sign_repr]
  unfold get_var at h5
  by_cases hp : 0 ≤ i
  · simp only [if_pos hp]
    apply prepend hr (by decide) (load2_eval hw (eval_var h1) dm mm)
    intro hr'
    apply box32 hr' ha hsp hd hh <;> simp [get_var,set_var,Aux.lookup_insert,low_nat hd,high_nat hd,h5]
  · simp only [if_neg hp]
    apply prepend hr (by decide) (lit _ 0)
    intro hr'
    apply prepend hr' (by decide) (lit _ 1)
    intro hr''
    apply prepend hr'' (x := Word (n2w (Num (ABS i) / dimword α))) (by decide)
    · refine load2_eval (x := addr) hw ?_ (by exact dm) (by exact mm)
      unfold get_var at h1
      simp [word_exp,get_var,set_var,Aux.lookup_insert,h1]
    intro hr3
    apply long_negative _ hr3 ha hsp hd hh <;> simp [get_var,set_var,Aux.lookup_insert,h5]

abbrev big32 (c : config) (a h dest : Nat) : wordLang.prog :=
  list_Seq [.Assign 1 (real_addr c (adjust_var a)),.Assign 3 (.Load (.Var 1)),
    .Assign 5 (load c (.Var 1)),
    .Assign 7 (ShiftVar (arch_width_bits c.arch_width) .Lsr 3 (arch_width_bits c.arch_width-c.len_size)),
    .If .Equal 7 (.Imm 1) (single32 c h dest) (multi32 c h dest)]

theorem big32_run (i : Int) (a : Nat)
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 3) (hsp : 3 ≤ s.space)
    (hd : dimindex α = 32) (hh : encode_header c word64_tag 2 = some h)
    (hv : dataSem.get_var a s.locals = some (v.Number i)) (hb : ¬small_int (dimindex α) i) :
    result c l1 l2 s2 t locs dest (v.Word64 (i2w i)) (big32 c a h dest) := by
  obtain ⟨hg,_,hw,_⟩ := get_mem hr
  obtain ⟨_,addr,head,_,_,he,h0,m0,h1,m1,hs,hl⟩ := big_fields i a hr hv hb
  simp only [big32,list_Seq]
  apply prepend hr (by decide) he
  intro hr1
  apply prepend hr1 (x := Word head) (by decide)
  · simp [word_exp,get_var,set_var,Aux.lookup_insert,wordSem.mem_load,h0,m0]
  intro hr2
  apply prepend hr2 (x := Word (n2w (Num (ABS i)))) (by decide)
  · refine load_eval (x := addr) hw ?_ (by exact h1) (by exact m1)
    simp [word_exp,get_var,set_var,Aux.lookup_insert]
  intro hr3
  apply prepend hr3 (x := Word (word_lsr head (dimindex α - c.len_size))) (by decide)
  · rw [hw,word_exp_set_var_ShiftVar_lemma]
    simp [set_var,Aux.lookup_insert,OPTION_MAP]
  intro hr4
  rcases hl hd with ⟨eq,lt⟩ | ⟨ne,dm,mm⟩
  · apply take_true (b := 1) (x := word_lsr head (dimindex α - c.len_size))
    · simp [get_var,set_var,Aux.lookup_insert]
    · simp [word_cmp,eq]
    apply single32_run i head hr4 ha hsp hd hh _ _ hs (nonzero_mag hg i hb) lt <;>
      simp [get_var,set_var,Aux.lookup_insert]
  · apply take_false (b := 1) (x := word_lsr head (dimindex α - c.len_size))
    · simp [get_var,set_var,Aux.lookup_insert]
    · simp [word_cmp,ne]
    refine multi32_run i head addr hr4 ha hsp hd hh ?_ ?_ ?_ hs dm mm <;>
      simp [get_var,set_var,Aux.lookup_insert]

abbrev pre64 (c : config) (a : Nat) : wordLang.prog :=
  .If .Test (adjust_var a) (.Imm 1)
    (.Assign 3 (ShiftN .Asr (.Var (adjust_var a)) 1))
    (.Seq (data_to_word.LoadBignum c 1 3 (adjust_var a))
      (.If .Test 1 (.Imm 16) .Skip (.Assign 3 (.Op .Sub [.Const 0,.Var 3]))))

theorem pre64_run (i : Int) (a : Nat) (hr : state_rel c l1 l2 s t none locs)
    (hd : dimindex α = 64) (hv : dataSem.get_var a s.locals = some (v.Number i)) :
    ∃ ls, evaluate (pre64 c a,t) = (none,{t with locals := ls}) ∧
      state_rel c l1 l2 s {t with locals := ls} none locs ∧
      get_var 3 {t with locals := ls} = some (Word (i2w i)) := by
  obtain ⟨hg,_,hw,_⟩ := get_mem hr
  have g1 : get_var_imm (.Imm 1) t = some (Word (n2w 1)) := by rw [get_var_imm,show (i2w 1 : word α) = n2w 1 from imm 1]
  unfold pre64
  by_cases hs : small_int (dimindex α) i
  · obtain ⟨v,hv',hm⟩ := mem_arg hr hv
    have eq := memory_rel_Number_IMP _ _ _ _ _ _ _ _ _ _ _ ⟨hg,hs,hm⟩
    rw [eq] at hv'
    have hc : word_cmp .Test (Word (Smallnum i : word α)) (Word (n2w 1)) = some True := by
      rw [word_cmp,BitVec.and_comm]; exact congrArg some (eq_true (Smallnum_bits i))
    rw [branch hv' g1 hc,if_pos trivial]
    have he := eval_shift .Asr 1 (eval_var hv') (by omega)
    rw [semanticPrimitivesProps.shift_lookup,(small_int_Smallnum_asr i ⟨hg,hs⟩).1] at he
    rw [evaluate,he]
    exact ⟨_,rfl,tmp hr (i := 3) (w := Word (i2w i)) (by decide),Aux.lookup_insert_same _ _ _⟩
  · obtain ⟨ptr,addr,head,hptr,ht,he,h0,m0,h1,m1,hsg,_⟩ := big_fields i a hr hv hs
    have hc : word_cmp .Test (Word ptr) (Word (n2w 1)) = some False := by
      rw [word_cmp]; exact congrArg some (eq_false ht)
    rw [branch hptr g1 hc,if_neg (by simp)]
    let t1 := set_var 3 (Word addr) t
    let t2 := set_var 1 (Word head) t1
    let t3 := set_var 3 (Word (n2w (Num (ABS i)))) t2
    have hr3 : state_rel c l1 l2 s t3 none locs := tmp (tmp (tmp hr (by decide)) (by decide)) (by decide)
    have el : evaluate (data_to_word.LoadBignum c 1 3 (adjust_var a),t) = (none,t3) := by
      simp only [data_to_word.LoadBignum,list_Seq]
      rw [step_assign _ _ _ _ _ he]
      have eh : word_exp t1 (.Load (.Var 3)) = some (Word head) := by
        simp [t1,word_exp,get_var,set_var,Aux.lookup_insert,wordSem.mem_load,h0,m0]
      rw [step_assign _ _ _ _ _ eh,evaluate]
      have ea : word_exp t2 (.Var 3) = some (Word addr) := by
        simp [t2,t1,word_exp,get_var,set_var,Aux.lookup_insert]
      rw [load_eval (t := t2) (y := n2w (Num (ABS i))) hw ea h1 m1]
    have h3 : get_var 3 t3 = some (Word (n2w (Num (ABS i)))) := Aux.lookup_insert_same _ _ _
    have hh : get_var 1 t3 = some (Word head) := by simp [t3,t2,get_var,set_var,Aux.lookup_insert]
    have g : get_var_imm (.Imm 16) t3 = some (Word (n2w 16)) := by
      rw [get_var_imm,show (i2w 16 : word α) = n2w 16 from imm 16]
    rw [seq_at (ls := t3.locals) el]
    erw [branch hh g (sign_test hsg)]
    rw [sign_repr]
    by_cases hp : 0 ≤ i
    · simp only [if_pos hp]
      exact ⟨t3.locals,by rw [evaluate]; rfl,hr3,h3⟩
    · simp only [if_neg hp]
      erw [evaluate,eval_neg h3]
      exact ⟨_,rfl,tmp hr3 (i := 3) (w := Word (word_sub (n2w 0) (n2w (Num (ABS i))))) (by decide),
        Aux.lookup_insert_same _ _ _⟩

theorem from64 (i : Int) (a : Nat)
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 3) (hsp : 3 ≤ s.space)
    (hd : dimindex α = 64) (hh : encode_header c word64_tag 1 = some h)
    (hv : dataSem.get_var a s.locals = some (v.Number i)) :
    result c l1 l2 s2 t locs dest (v.Word64 (i2w i))
      (.Seq (pre64 c a) (WriteWord64 c h dest 3)) := by
  obtain ⟨ls,he,hr',h3⟩ := pre64_run i a hr hd hv
  rw [pos64 hd] at h3
  exact continue_at (seq_at he) (box64 hr' ha hsp hd hh h3 (by decide))

abbrev small32 (c : config) (a h dest : Nat) :=
  list_Seq [.Assign 3 (ShiftN .Asr (.Var (adjust_var a)) 1),
    .Assign 5 (ShiftN .Asr (.Var (adjust_var a)) 31),WriteWord64_on_32 c h dest 3 5]

theorem from32 (i : Int) (a : Nat)
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 3) (hsp : 3 ≤ s.space)
    (hd : dimindex α = 32) (hh : encode_header c word64_tag 2 = some h)
    (hv : dataSem.get_var a s.locals = some (v.Number i)) :
    result c l1 l2 s2 t locs dest (v.Word64 (i2w i))
      (.If .Test (adjust_var a) (.Imm 1) (small32 c a h dest) (big32 c a h dest)) := by
  have hg : good_dimindex α := Or.inl hd
  by_cases hs : small_int (dimindex α) i
  · obtain ⟨v,hv',hm⟩ := mem_arg hr hv
    have eq := memory_rel_Number_IMP _ _ _ _ _ _ _ _ _ _ _ ⟨hg,hs,hm⟩
    rw [eq] at hv'
    apply take_true (b := 1) hv'
    · rw [word_cmp,BitVec.and_comm]
      exact congrArg some (eq_true (Smallnum_bits i))
    simp only [small32,list_Seq]
    have he := eval_shift .Asr 1 (eval_var hv') (by omega)
    rw [semanticPrimitivesProps.shift_lookup,(small_int_Smallnum_asr i ⟨hg,hs⟩).1,low32 hd] at he
    apply prepend hr (by decide) he
    intro hr'
    have hv'' : get_var (adjust_var a) (set_var 3 (Word (lo (i2w i))) t) = some (Word (Smallnum i)) := by
      have hn : adjust_var a ≠ 3 := by unfold adjust_var; omega
      unfold get_var at hv' ⊢
      simp [set_var,Aux.lookup_insert,hn,Ne.symm hn,hv']
    have he' := eval_shift .Asr 31 (eval_var hv'') (by omega)
    rw [semanticPrimitivesProps.shift_lookup,high_small hd i hs] at he'
    apply prepend hr' (by decide) he'
    intro hr''
    apply box32 hr'' ha hsp hd hh <;> simp [get_var,set_var,Aux.lookup_insert]
  · obtain ⟨ptr,_,_,hptr,ht,_⟩ := big_fields i a hr hv hs
    apply take_false (b := 1) hptr
    · rw [word_cmp]; exact congrArg some (eq_false ht)
    exact big32_run i a hr ha hsp hd hh hv hs

theorem from_int (l a : Nat) (i : Int)
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 3) (hsp : 3 ≤ s.space)
    (hf : s2.safe_for_space → 1 < s.limits.length_limit)
    (hv : dataSem.get_var a s.locals = some (v.Number i)) :
    result c l1 l2 s2 t locs dest (v.Word64 (i2w i))
      (assign_WordFromInt c 0 l dest none a).1 := by
  obtain ⟨hg,_,hw,_⟩ := get_mem hr
  unfold assign_WordFromInt
  rcases hg with hd | hd
  · simp only [if_pos (show arch_width_bits c.arch_width < 64 by omega)]
    cases hh : encode_header c word64_tag 2 with
    | none => exact no_header hr ha hf (by unfold word64_tag; decide) (by decide) hh
    | some h =>
      simp only [show ¬ (2:Nat) = 1 by decide, ↓reduceIte]
      exact from32 i a hr ha hsp hd hh hv
  · simp only [if_neg (show ¬ arch_width_bits c.arch_width < 64 by omega)]
    cases hh : encode_header c word64_tag 1 with
    | none => exact no_header hr ha hf (by unfold word64_tag; decide) (by decide) hh
    | some h =>
      simp only [↓reduceIte]
      exact from64 i a hr ha hsp hd hh hv

end Aux.M19PartB
