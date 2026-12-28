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
  assign_WordOpW64 assign_WordFromWord ShiftVar)
open asm (arch_bytes)
open wordLang (ShiftN)
open closSem (opw_lookup)

theorem op_box (o : backend_common.opw) (l a b : Nat) (x y : word (Fin 64))
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 3) (hsp : 3 ≤ s.space)
    (hf : s2.safe_for_space → 1 < s.limits.length_limit)
    (h1 : dataSem.get_var a s.locals = some (v.Word64 x))
    (h2 : dataSem.get_var b s.locals = some (v.Word64 y)) :
    result c l1 l2 s2 t locs dest (v.Word64 (opw_lookup o x y))
      (assign_WordOpW64 o c 0 l dest none a b).1 := by
  obtain ⟨hg,_,hw,_⟩ := get_mem hr
  rcases hg with hd | hd
  · have hw' := hw.trans hd
    simp only [assign_WordOpW64,hw',show ¬(32 : Nat) = 64 by decide,↓reduceIte]
    cases hh : encode_header c word64_tag 2 with
    | none => exact no_header hr ha hf (by unfold word64_tag; decide) (by decide) hh
    | some h =>
      obtain ⟨u,hu,du,mu,du',mu'⟩ := payload32 hr h1 hd
      simp only [list_Seq]
      apply prepend hr (by decide) hu
      intro hr1
      obtain ⟨z,hz,dz,mz,dz',mz'⟩ := payload32 hr1 h2 hd
      apply prepend hr1 (by decide) hz
      intro hr2
      apply prepend hr2 (x := Word (hi x)) (by decide)
      · refine load_eval (x := u) hw ?_ (by exact du) (by exact mu)
        simp [word_exp,get_var,set_var,Aux.lookup_insert]
      intro hr3
      apply prepend hr3 (x := Word (lo x)) (by decide)
      · refine load2_eval (x := u) hw ?_ (by exact du') (by exact mu')
        simp [word_exp,get_var,set_var,Aux.lookup_insert]
      intro hr4
      apply prepend hr4 (x := Word (hi y)) (by decide)
      · refine load_eval (x := z) hw ?_ (by exact dz) (by exact mz)
        simp [word_exp,get_var,set_var,Aux.lookup_insert]
      intro hr5
      apply prepend hr5 (x := Word (lo y)) (by decide)
      · refine load2_eval (x := z) hw ?_ (by exact dz') (by exact mz')
        simp [word_exp,get_var,set_var,Aux.lookup_insert]
      intro hr6
      apply use_op32 hr6 ha hsp hd hh <;> simp [set_var,Aux.lookup_insert]
  · have hw' := hw.trans hd
    simp only [assign_WordOpW64,hw',↓reduceIte]
    cases hh : encode_header c word64_tag 1 with
    | none => exact no_header hr ha hf (by unfold word64_tag; decide) (by decide) hh
    | some h =>
      obtain ⟨u,hu,du,mu⟩ := payload64 hr h1 hd
      obtain ⟨z,hz,dz,mz⟩ := payload64 hr h2 hd
      have he := eval_bin o (load_eval hw hu du mu) (load_eval hw hz dz mz)
      rw [w2w_op hd] at he
      apply prepend hr (x := Word (w2w (opw_lookup o x y))) (by decide)
      · cases o <;> exact he
      intro hr'
      exact box64 hr' ha hsp hd hh (by simp [get_var,set_var,Aux.lookup_insert]) (by decide)

theorem down_byte (hg : good_dimindex α) (w : word (Fin 8)) :
    word_lsr (byte w : word α) 1 = n2w (w2n w) := by
  have hb := byte_bound w
  apply BitVec.eq_of_toNat_eq
  simp only [word_lsr,byte,n2w,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  rcases hg with h|h <;> simp only [h] <;> omega

theorem widen_byte (w : word (Fin 8)) :
    (w2w (w2w w : word (Fin 64)) : word α) = n2w (w2n w) ∧
    (lo (w2w w) : word α) = n2w (w2n w) ∧ (hi (w2w w) : word α) = n2w 0 := by
  have hb := byte_bound w
  unfold w2n at hb
  simp only [lo,hi,w2w,word_extract,word_bits,BITS,n2w,w2n,BitVec.toNat_ofNat,Aux.dimindex_64]
  have h64 : w.toNat % 2^64 = w.toNat := Nat.mod_eq_of_lt (by omega)
  simp [h64, Nat.mod_eq_of_lt (show w.toNat < 2^32 by omega),Nat.div_eq_of_lt (show w.toNat < 2^32 by omega)]

theorem mask_byte (hd : good_dimindex α) (x : word α) (w : word (Fin 64))
    (hx : x.toNat % 256 = w.toNat % 256) :
    word_lsl (word_and x (n2w 255)) 1 = (byte (w2w w) : word α) := by
  have hmask : x.toNat &&& 255 = x.toNat % 256 :=
    Nat.and_two_pow_sub_one_eq_mod x.toNat 8
  apply BitVec.eq_of_toNat_eq
  simp only [byte,w2w,w2n,word_lsl,word_and,n2w,BitVec.toNat_shiftLeft,BitVec.toNat_and,
    BitVec.toNat_ofNat,Nat.shiftLeft_eq,Aux.dimindex_8]
  rcases hd with h|h <;> simp only [h] <;> simp [hmask,hx,Nat.mul_comm]

theorem narrow (w : word (Fin 64)) (x : word α) (hr : state_rel c l1 l2 s t none locs)
    (ha : after s s2 k) (h : get_var 1 t = some (Word x)) (hx : x.toNat % 256 = w.toNat % 256) :
    result c l1 l2 s2 t locs dest (v.Number (int_of_num (w2n (w2w w : word (Fin 8)))))
      (.Seq (.Assign 1 (.Op .And [.Var 1,.Const 255]))
        (.Assign (adjust_var dest) (ShiftVar (arch_width_bits c.arch_width) .Lsl 1 1))) := by
  obtain ⟨hg,_,hw,_⟩ := get_mem hr
  apply prepend hr (x := Word (word_and x (n2w 255))) (by decide)
  · exact eval_bin .Andw (eval_var h) (lit t 255)
  intro hr'
  apply byte_result hr' ha
  rw [hw,word_exp_set_var_ShiftVar_lemma]
  simp only [set_var,Aux.lookup_insert_same,OPTION_MAP,Option.map_some,mask_byte hg x w hx]

theorem from_byte (l a : Nat) (w : word (Fin 8)) {b : Prop} (hb : ¬b)
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 3) (hsp : 3 ≤ s.space)
    (hf : s2.safe_for_space → 1 < s.limits.length_limit)
    (h1 : dataSem.get_var a s.locals = some (v.Number (int_of_num (w2n w)))) :
    result c l1 l2 s2 t locs dest (v.Word64 (w2w w))
      (assign_WordFromWord b c 0 l dest none a).1 := by
  obtain ⟨hg,_,hw,_⟩ := get_mem hr
  have hv := get_small hr h1 (byte_bound w)
  have hdim : 1 < dimindex α := by unfold good_dimindex at hg; omega
  have he := eval_shift .Lsr 1 (eval_var hv) hdim
  change word_exp t _ = some (Word (word_lsr (byte w) 1)) at he
  rw [down_byte hg] at he
  have hwide := widen_byte (α := α) w
  rcases hg with hd | hd
  · simp only [assign_WordFromWord, if_neg hb, hw, hd, if_pos (show 32 < 64 by decide)]
    cases hh : encode_header c word64_tag 2 with
    | none => exact no_header hr ha hf (by unfold word64_tag; decide) (by decide) hh
    | some h =>
      simp only [show ¬(2:Nat) = 1 by decide,↓reduceIte,list_Seq]
      apply prepend hr (by decide) he
      intro hr'
      apply prepend hr' (x := Word (n2w 0)) (by decide) (lit _ 0)
      intro hr''
      apply box32 hr'' ha hsp hd hh <;> simp [get_var,set_var,Aux.lookup_insert,hwide.2.1,hwide.2.2]
  · simp only [assign_WordFromWord, if_neg hb, hw, hd, if_neg (show ¬64 < 64 by decide)]
    cases hh : encode_header c word64_tag 1 with
    | none => exact no_header hr ha hf (by unfold word64_tag; decide) (by decide) hh
    | some h =>
      simp only [↓reduceIte,list_Seq]
      apply prepend hr (by decide) he
      intro hr'
      apply box64 hr' ha hsp hd hh <;> simp [get_var,set_var,Aux.lookup_insert,hwide.1]

theorem to_byte (l a : Nat) (w : word (Fin 64)) {b : Prop} (hb : b)
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 0)
    (h1 : dataSem.get_var a s.locals = some (v.Word64 w)) :
    result c l1 l2 s2 t locs dest (v.Number (int_of_num (w2n (w2w w : word (Fin 8)))))
      (assign_WordFromWord b c 0 l dest none a).1 := by
  obtain ⟨hg,_,hw,_⟩ := get_mem hr
  simp only [assign_WordFromWord,if_pos hb,list_Seq]
  rcases hg with hd | hd
  · have hw' : c.arch_width = .Arch32 := by rw [arch_width_eq32]; exact hw.trans hd
    rw [if_pos hw']
    obtain ⟨x,hx,_,_,dm,mm⟩ := payload32 hr h1 hd
    apply prepend hr (by decide) hx
    intro hr'
    apply prepend hr' (x := Word (lo w)) (by decide)
    · refine load2_eval (x := x) hw ?_ (by exact dm) (by exact mm)
      simp [word_exp,get_var,set_var,Aux.lookup_insert]
    intro hr''
    exact narrow w (lo w) hr'' ha (by simp [get_var,set_var,Aux.lookup_insert])
      (by rw [lo_val hd]; omega)
  · have hw' : c.arch_width ≠ .Arch32 := by intro h; rw [arch_width_eq32,hw,hd] at h; contradiction
    rw [if_neg hw']
    obtain ⟨x,hx,dm,mm⟩ := payload64 hr h1 hd
    apply prepend hr (by decide) hx
    intro hr'
    apply prepend hr' (x := Word (w2w w)) (by decide)
    · refine load_eval (x := x) hw ?_ (by exact dm) (by exact mm)
      simp [word_exp,get_var,set_var,Aux.lookup_insert]
    intro hr''
    exact narrow w (w2w w) hr'' ha (by simp [get_var,set_var,Aux.lookup_insert])
      (by simp only [w2w,n2w,w2n,BitVec.toNat_ofNat,hd]; omega)

end Aux.M19PartB
