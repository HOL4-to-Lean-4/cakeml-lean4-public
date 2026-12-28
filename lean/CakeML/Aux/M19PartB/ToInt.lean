import CakeML.Aux.M19PartB.Box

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

open data_to_word (word64_tag encode_header list_Seq WriteWord64 WriteWord64_on_32 real_addr
  assign_WordToInt assign_WordFromInt ShiftVar)
open asm (arch_bytes)
open wordLang (ShiftN)
open wordSem (get_var_imm word_cmp)

theorem choose {p q : wordLang.prog} {a : Nat} {b : Nat} {x : word α}
    {cmp : asm.cmp} {P : Prop} [Decidable P]
    (h : get_var a t = some (Word x))
    (e : word_cmp cmp (Word x) (Word (n2w b)) = some P) :
    result c l1 l2 s2 t locs dest val (.If cmp a (.Imm (Int.ofNat b)) p q) =
      result c l1 l2 s2 t locs dest val (if P then p else q) := by
  have g : get_var_imm (.Imm (Int.ofNat b)) t = some (Word (n2w b)) := by rw [get_var_imm,imm]
  unfold result
  rw [branch h g e]

theorem write_big1 (w : word α) {a h : Nat} (hr : state_rel c l1 l2 s t none locs)
    (ha : after s s2 3) (hsp : 3 ≤ s.space)
    (hh : encode_header c 3 1 = some h)
    (hbig : ¬small_int (dimindex α) (int_of_num (w2n w)))
    (hv : get_var a t = some (Word w)) (hne : a ≠ 1) :
    result c l1 l2 s2 t locs dest (v.Number (int_of_num (w2n w))) (WriteWord64 c h dest a) := by
  obtain ⟨hg,hs,hw,_,hl,hm⟩ := get_mem hr
  have digits := digits_one w (big_one w hbig hg)
  obtain ⟨u,curr,m,hu,hc,hst,hmem⟩ :=
    IMP_memory_rel_bignum_alt c t.be (THE s.tstamps) s.refs s.space _ _ _ [] (roots s t)
      (int_of_num (w2n w)) [w] False h ⟨hm,hg,hbig,by
        simp only [Bignum,i2mw,int_of_num,Int.natAbs_natCast,digits,
          show ¬ ((w2n w : Nat) : Int) < 0 by omega,eq_false]
        all_goals rfl, show 1 < s.space by omega, by rw [three hg]; exact hh⟩
  have he := write1 c t a dest h u curr w m hw hs hu hc hv hne hst
  apply from_write (β := Unit) (sp := s.space - 2) hr ha (by omega)
  exact install _ _ _ _ _ t s.locals (rest s t) dest _ _ m _ _ _ _ he hmem hl

theorem write_big2 (x y : word α) {h : Nat} (hr : state_rel c l1 l2 s t none locs)
    (ha : after s s2 3) (hsp : 3 ≤ s.space) (hd : dimindex α = 32)
    (hh : encode_header c 3 2 = some h) (hn : y ≠ n2w 0)
    (hx : get_var 11 t = some (Word x)) (hy : get_var 13 t = some (Word y)) :
    result c l1 l2 s2 t locs dest (v.Number (int_of_num (w2n y * dimword α + w2n x)))
      (WriteWord64_on_32 c h dest 13 11) := by
  obtain ⟨hg,hs,hw,_,hl,hm⟩ := get_mem hr
  have digits := digits_two x y hn
  obtain ⟨u,curr,m,hu,hc,hst,hmem⟩ :=
    IMP_memory_rel_bignum_alt c t.be (THE s.tstamps) s.refs s.space _ _ _ [] (roots s t)
      (int_of_num (w2n y * dimword α + w2n x)) [x,y] False h ⟨hm,hg,big_two x y hn hd,by
        simp only [Bignum,i2mw,int_of_num,Int.natAbs_natCast,digits,
          show ¬ ((w2n y * dimword α + w2n x : Nat) : Int) < 0 by omega,eq_false]
        all_goals rfl, show 2 < s.space by omega, by rw [three hg]; exact hh⟩
  have he := write2 c t 11 13 dest h u curr x y m hw hs hu hc hx (by decide) hy (by decide) hst
  apply from_write (β := Unit) (sp := s.space - 3) hr ha (by omega)
  exact install _ _ _ _ _ t s.locals (rest s t) dest _ _ m _ _ _ _ he hmem hl

theorem small_test (w : word α) (hg : good_dimindex α) :
    (word_lsr w (dimindex α-2) = n2w 0) = small_int (dimindex α) (int_of_num (w2n w)) := by
  have eq : ∀ x y : word α, (x = y) = (x.toNat = y.toNat) :=
    fun _ _ => propext ⟨congrArg _,BitVec.eq_of_toNat_eq⟩
  rw [eq]
  simp only [small_int,int_of_num,Int.ofNat_eq_coe,word_lsr,w2n,n2w,BitVec.toNat_ofNat,
    Nat.zero_mod,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rcases hg with h|h <;> simp only [h] <;> apply propext <;> omega

theorem number_case (w : word α) {a h n : Nat} (hr : state_rel c l1 l2 s t none locs)
    (ha : after s s2 3) (hsp : 3 ≤ s.space)
    (hh : encode_header c 3 1 = some h) (hn : n = dimindex α-2)
    (hv : get_var a t = some (Word w)) (hne : a ≠ 1) :
    result c l1 l2 s2 t locs dest (v.Number (int_of_num (w2n w)))
      (.Seq (.Assign 1 (ShiftN .Lsr (.Var a) n))
        (.If .Equal 1 (.Imm 0) (.Assign (adjust_var dest) (ShiftN .Lsl (.Var a) 1))
          (WriteWord64 c h dest a))) := by
  subst n
  have hg := (get_mem hr).1
  have hb : 1 < dimindex α := by unfold good_dimindex at hg; omega
  apply prepend hr (by decide) (eval_shift .Lsr _ (eval_var hv) (by omega))
  intro hr'
  have hv' : get_var a (set_var 1 (Word (word_lsr w (dimindex α-2))) t) = some (Word w) := by
    unfold get_var at *
    simp [set_var,Aux.lookup_insert,hne,Ne.symm hne,hv]
  erw [choose (b := 0) (cmp := .Equal) (a := 1) (x := word_lsr w (dimindex α-2)) (P := small_int (dimindex α) (int_of_num (w2n w)))
    (by simp [get_var,set_var,Aux.lookup_insert,semanticPrimitivesProps.shift_lookup]) (by rw [word_cmp,small_test w hg])]
  split
  · rename_i hsmall
    apply small_result hr' ha _ hsmall
    have eql : word_lsl w 1 = n2w (2*w2n w) := by
      apply BitVec.eq_of_toNat_eq
      simp [word_lsl,n2w,w2n,Nat.shiftLeft_eq,Nat.mul_comm]
    erw [evaluate,eval_shift .Lsl 1 (eval_var hv') hb]
    simp only [semanticPrimitivesProps.shift_lookup,eql]
  · exact write_big1 w hr' ha hsp hh (by assumption) hv' hne

theorem to32 (w : word (Fin 64)) {h h1 : Nat}
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 3) (hsp : 3 ≤ s.space)
    (hd : dimindex α = 32)
    (hh : encode_header c 3 2 = some h) (hh1 : encode_header c 3 1 = some h1)
    (hx : get_var 11 t = some (Word (lo w))) (hy : get_var 13 t = some (Word (hi w))) :
    result c l1 l2 s2 t locs dest (v.Number (int_of_num (w2n w)))
      (.If .NotEqual 13 (.Imm 0) (WriteWord64_on_32 c h dest 13 11)
        (.Seq (.Assign 1 (ShiftN .Lsr (.Var 11) 30))
          (.If .Equal 1 (.Imm 0) (.Assign (adjust_var dest) (ShiftN .Lsl (.Var 11) 1))
            (data_to_word.WriteWord32_on_32 c h1 dest 11)))) := by
  have eq : w2n (hi w : word α) * dimword α + w2n (lo w : word α) = w2n w := by
    simp only [dimword,w2n,hi_val hd,lo_val hd,hd]
    omega
  erw [choose (b := 0) (cmp := .NotEqual) (P := (hi w : word α) ≠ n2w 0) hy rfl]
  split
  · rename_i hn
    rw [← eq]
    exact write_big2 _ _ hr ha hsp hd hh hn hx hy
  · rename_i hn
    have hz := Classical.byContradiction (p := (hi w : word α) = n2w 0) hn
    rw [hz] at eq
    simp [w2n,n2w] at eq
    have he := number_case (lo w) (dest := dest) (n := 30) hr ha hsp hh1 (by omega) hx (by decide)
    simpa only [w2n,eq] using he

theorem to_int (l a : Nat) (w : word (Fin 64))
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 3) (hsp : 3 ≤ s.space)
    (hf : s2.safe_for_space → 1 < s.limits.length_limit)
    (h1 : dataSem.get_var a s.locals = some (v.Word64 w)) :
    result c l1 l2 s2 t locs dest (v.Number (int_of_num (w2n w)))
      (assign_WordToInt c 0 l dest none a).1 := by
  obtain ⟨hg,_,hw,_⟩ := get_mem hr
  rcases hg with hd | hd
  · simp only [assign_WordToInt,hw,hd,if_pos (show 32 < 64 by decide)]
    cases hh : encode_header c 3 2 with
    | none => exact no_header hr ha hf (by decide) (by decide) hh
    | some h =>
      simp only [show ¬(2:Nat) = 1 by decide,↓reduceIte]
      cases hh1 : encode_header c 3 1 with
      | none => exact no_header hr ha hf (by decide) (by decide) hh1
      | some h' =>
        obtain ⟨x,hx,dm,mm,dm',mm'⟩ := payload32 hr h1 hd
        simp only [list_Seq]
        apply prepend hr (by decide) hx
        intro hr'
        apply prepend hr' (x := Word (hi w)) (by decide)
        · refine load_eval (x := x) hw ?_ (by exact dm) (by exact mm)
          simp [word_exp,get_var,set_var,Aux.lookup_insert]
        intro hr''
        apply prepend hr'' (x := Word (lo w)) (by decide)
        · refine load2_eval (x := x) hw ?_ (by exact dm') (by exact mm')
          simp [word_exp,get_var,set_var,Aux.lookup_insert]
        intro hr3
        apply to32 w hr3 ha hsp hd hh hh1 <;> simp [get_var,set_var,Aux.lookup_insert]
  · simp only [assign_WordToInt,hw,hd,if_neg (show ¬64 < 64 by decide)]
    cases hh : encode_header c 3 1 with
    | none => exact no_header hr ha hf (by decide) (by decide) hh
    | some h =>
      simp only [↓reduceIte,list_Seq,data_to_word.LoadWord64]
      obtain ⟨x,hx,dm,mm⟩ := payload64 hr h1 hd
      apply prepend hr (by decide) (load_eval hw hx dm mm)
      intro hr'
      have he : w2n (w2w w : word α) = w2n w := by
        have hw' : w.toNat < 2^64 := by simpa only [Aux.dimindex_64] using w.isLt
        simp [w2w,w2n,n2w,hd,Nat.mod_eq_of_lt hw']
      rw [← he]
      exact number_case _ (a := 3) (n := 62) hr' ha hsp hh (by omega)
        (by simp [get_var,set_var,Aux.lookup_insert]) (by decide)

end Aux.M19PartB
