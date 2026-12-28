import CakeML.Aux.M19PartB.ToInt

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

theorem sign_repr (i : Int) :
    (i2w i : word α) = if 0 ≤ i then n2w (Num (ABS i)) else word_sub (n2w 0) (n2w (Num (ABS i))) := by
  by_cases h : i < 0
  · simp only [i2w,ABS,if_pos h,if_neg (show ¬0 ≤ i by omega),word_sub,BitVec.sub_eq_add_neg,
      show (n2w 0 : word α) = 0#(dimindex α) by rfl,BitVec.zero_add]
  · simp only [i2w,ABS,if_neg h,if_pos (show 0 ≤ i by omega)]

theorem pos64 (hd : dimindex α = 64) (i : Int) :
    (i2w i : word α) = w2w (i2w i : word (Fin 64)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [sign_repr,w2w,w2n]
  split <;> simp only [word_sub,n2w,BitVec.toNat_ofNat,BitVec.toNat_sub,hd,Aux.dimindex_64] <;> omega

theorem low32 (hd : dimindex α = 32) (i : Int) :
    (i2w i : word α) = lo (i2w i) := by
  apply BitVec.eq_of_toNat_eq
  rw [lo_val hd,sign_repr,sign_repr]
  split <;> simp only [word_sub,n2w,BitVec.toNat_ofNat,BitVec.toNat_sub,hd,Aux.dimindex_64] <;> omega

theorem high_small (hd : dimindex α = 32) (i : Int) (hs : small_int (dimindex α) i) :
    word_asr (Smallnum i : word α) 31 = hi (i2w i) := by
  have ms := small_int_Smallnum_msb i ⟨Or.inl hd, hs⟩
  have ms' : (Smallnum i : word α).msb = true ↔ i < 0 := by
    rw [BitVec.msb_eq_getLsbD_last]
    unfold word_msb fcp_index int_of_num at ms
    rw [if_pos (by omega)] at ms
    exact Iff.of_eq ms
  have hw : word_asr (Smallnum i : word α) 31 =
      if i < 0 then BitVec.allOnes (dimindex α) else n2w 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have eq : (Smallnum i : word α).getLsbD 31 = (Smallnum i : word α).msb := by
      rw [BitVec.msb_eq_getLsbD_last,show dimindex α - 1 = 31 by omega]
    rw [word_asr,BitVec.getLsbD_sshiftRight]
    by_cases h : i < 0
    · rw [if_pos h]
      simp only [BitVec.getLsbD_allOnes, hj, decide_true]
      grind
    · rw [if_neg h]
      simp only [n2w,BitVec.getLsbD_ofNat,Nat.zero_testBit,Bool.and_false]
      grind
  rw [hw]
  apply BitVec.eq_of_toNat_eq
  rw [hi_val hd,sign_repr]
  unfold small_int at hs
  rw [hd] at hs
  simp only [Int.ofNat_eq_coe] at hs
  have hi' : Num (ABS i) = i.natAbs := by
    have he : ABS i = (i.natAbs : Int) := by unfold ABS; split <;> omega
    rw [he,Aux.M12PartD.Num_ofNat]
  rw [hi']
  repeat' split
  all_goals simp only [word_sub,n2w,BitVec.toNat_ofNat,BitVec.toNat_sub,BitVec.toNat_allOnes,
    hd,Aux.dimindex_64] <;> omega

theorem low_nat (hd : dimindex α = 32) (n : Nat) :
    (lo (n2w n) : word α) = n2w n := by
  apply BitVec.eq_of_toNat_eq
  rw [lo_val hd]
  simp only [n2w,BitVec.toNat_ofNat,hd,Aux.dimindex_64]
  omega

theorem high_nat (hd : dimindex α = 32) (n : Nat) :
    (hi (n2w n) : word α) = n2w (n / dimword α) := by
  apply BitVec.eq_of_toNat_eq
  rw [hi_val hd]
  simp only [dimword,n2w,BitVec.toNat_ofNat,hd,Aux.dimindex_64]
  omega

theorem short_neg (hd : dimindex α = 32) (n : Nat) (hn : n ≠ 0) (hlt : n < dimword α) :
    (lo (word_sub (n2w 0) (n2w n)) : word α) = word_sub (n2w 0) (n2w n) ∧
    (hi (word_sub (n2w 0) (n2w n)) : word α) = i2w (-1) := by
  unfold dimword at hlt
  rw [hd] at hlt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [lo_val hd,hi_val hd,neg_one,word_sub,n2w,BitVec.toNat_ofNat,BitVec.toNat_sub,
      BitVec.toNat_allOnes,hd,Aux.dimindex_64] <;> omega

theorem neg_pair (hd : dimindex α = 32) (n : Nat) :
    let l := word_add_carry (n2w 0 : word α) (~~~n2w n) (n2w 1)
    let h := word_add_carry (n2w 0 : word α) (~~~n2w (n / dimword α)) l.2
    lo (word_sub (n2w 0) (n2w n)) = l.1 ∧ hi (word_sub (n2w 0) (n2w n)) = h.1 := by
  have h := halves_Sub hd (n2w 0) (n2w n)
  simpa only [closSem.opw_lookup,low_nat hd,high_nat hd,Nat.zero_div] using h

theorem second_word {a : word α} {u z : word_loc α} {xs : List (word_loc α)}
    {m : word α → word_loc α} {dm : word α → Prop} {ff : set (set (word α × word_loc α))}
    (h : STAR (misc.word_list a (u::z::xs)) ff (fun2set (m,dm))) :
    dm (a + bytes_in_word) ∧ m (a + bytes_in_word) = z := by
  rw [misc.word_list,misc.word_list] at h
  obtain ⟨s1,s2,⟨eq,_⟩,⟨s3,s4,⟨eq',_⟩,_,⟨s5,s6,⟨eq'',_⟩,hs,_⟩⟩,_⟩ := h
  have hx : fun2set (m,dm) (a+bytes_in_word,z) := by
    change UNION s1 s2 = _ at eq
    change UNION s3 s4 = _ at eq'
    change UNION s5 s6 = _ at eq''
    rw [← eq]
    left
    rw [← eq']
    right
    rw [← eq'']
    left
    unfold set_sep.one at hs
    rw [hs]
    exact .inl rfl
  obtain ⟨b,hb,hdb⟩ := hx
  cases hb
  exact ⟨hdb,rfl⟩

theorem limb_info (hd : dimindex α = 32) (n : Nat) (hn : n ≠ 0)
    (a : word α) (head : word α) {ff : set (set (word α × word_loc α))}
    (h : STAR (misc.word_list (word_add a bytes_in_word)
      (MAP (Word : word α → word_loc α) (n2mw n))) ff (fun2set (t.memory,t.mdomain)))
    (hlen : LENGTH (n2mw n : List (word α)) < dimword α)
    (he : word_gcFunctions.decode_length c head = n2w (LENGTH (n2mw n : List (word α)))) :
    (word_lsr head (dimindex α - c.len_size) = n2w 1 ∧ n < dimword α) ∨
    (word_lsr head (dimindex α - c.len_size) ≠ n2w 1 ∧
     t.mdomain (word_add a (word_lsl bytes_in_word 1)) ∧
     t.memory (word_add a (word_lsl bytes_in_word 1)) = Word (n2w (n / dimword α))) := by
  unfold word_gcFunctions.decode_length at he
  rw [he]
  have hp : 0 < dimword α := Nat.two_pow_pos _
  by_cases hlt : n < dimword α
  · left
    rw [n2mw, if_neg hn, Nat.div_eq_of_lt hlt, n2mw,if_pos rfl]
    exact ⟨rfl,hlt⟩
  have hn' : n / dimword α ≠ 0 := fun h => hlt ((Nat.div_eq_zero_iff_lt hp).mp h)
  have decomp : (n2mw n : List (word α)) =
      n2w (n % dimword α) :: n2w ((n / dimword α) % dimword α) :: n2mw (n / dimword α / dimword α) := by
    rw [n2mw,if_neg hn,n2mw,if_neg hn']
  right
  constructor
  · intro e
    have hl := congrArg BitVec.toNat e
    have h1 : 1 < dimword α := by unfold dimword; rw [hd]; decide
    unfold dimword at hlen h1
    simp only [n2w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,Nat.mod_eq_of_lt h1] at hl
    simp [decomp,LENGTH] at hl
  · rw [decomp] at h
    have hx := second_word h
    have hdigit : (n2w ((n / dimword α) % dimword α) : word α) = n2w (n / dimword α) := by
      apply BitVec.eq_of_toNat_eq
      simp [n2w,dimword]
    have hbytes : word_lsl (bytes_in_word : word α) 1 = word_mul bytes_in_word (n2w 2) := by
      apply BitVec.eq_of_toNat_eq
      simp only [word_lsl,word_mul,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_mul,
        Nat.pow_one,n2w,BitVec.toNat_ofNat,Nat.mul_mod_mod]
    rw [hbytes,← plus_two]
    rw [hdigit] at hx
    exact hx

theorem nonzero_mag (hg : good_dimindex α) (i : Int) (h : ¬small_int (dimindex α) i) :
    Num (ABS i) ≠ 0 := by
  have he : ABS i = (i.natAbs : Int) := by unfold ABS; split <;> omega
  rw [he,Aux.M12PartD.Num_ofNat]
  simp only [small_int,Int.ofNat_eq_coe] at h
  rcases hg with h'|h' <;> rw [h'] at h <;> omega

theorem big_fields (i : Int) (a : Nat) (hr : state_rel c l1 l2 s t none locs)
    (hv : dataSem.get_var a s.locals = some (v.Number i)) (hb : ¬small_int (dimindex α) i) :
    ∃ ptr addr head,
      get_var (adjust_var a) t = some (Word ptr) ∧ word_and ptr (n2w 1) ≠ n2w 0 ∧
      word_exp t (real_addr c (adjust_var a)) = some (Word addr) ∧
      t.mdomain addr ∧ t.memory addr = Word head ∧
      t.mdomain (word_add addr bytes_in_word) ∧
      t.memory (word_add addr bytes_in_word) = Word (n2w (Num (ABS i))) ∧
      (word_and head (n2w 16) = n2w 0) = (0 ≤ i) ∧
      (dimindex α = 32 →
       ((word_lsr head (dimindex α - c.len_size) = n2w 1 ∧ Num (ABS i) < dimword α) ∨
        (word_lsr head (dimindex α - c.len_size) ≠ n2w 1 ∧
         t.mdomain (word_add addr (word_lsl bytes_in_word 1)) ∧
         t.memory (word_add addr (word_lsl bytes_in_word 1)) = Word (n2w (Num (ABS i) / dimword α))))) := by
  obtain ⟨hg,hs,hw,_⟩ := get_mem hr
  obtain ⟨v,hget,hm⟩ := mem_arg hr hv
  obtain ⟨ff,ptr,head,addr,_,rfl,ht,he,hd,hm0,_,_,_,_,hl,hd1,hm1,hsg,_,hln,hdec⟩ :=
    memory_rel_Number_bignum_IMP_ALT (β := Unit) _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hb,hg⟩
  exact ⟨ptr,addr,head,hget,ht,get_real_addr_lemma _ _ _ _ _ ⟨hs,hg,hw,hget,he⟩,hd,hm0,hd1,hm1,hsg,
    fun h => limb_info h _ (nonzero_mag hg _ hb) addr head hl hln hdec⟩

end Aux.M19PartB
