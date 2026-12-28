import CakeML.Aux.M19PartB.Byte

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

open data_to_word (word64_tag encode_header list_Seq WriteWord64 WriteWord64_on_32 real_addr)
open asm (arch_bytes)
open wordSem (mem_load)
open wordLang (ShiftN)
open closSem (opw_lookup)

theorem tmp {i : Nat} {w : word_loc α} (hr : state_rel c l1 l2 s t none locs)
    (hi : i % 2 = 1) : state_rel c l1 l2 s (set_var i w t) none locs := by
  rw [state_rel_thm] at hr ⊢
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,hm⟩ := hr
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,?_,?_,h14,h15,h16,h17,h18,h19,h20,?_⟩
  · simpa [set_var,Aux.lookup_insert,show i ≠ 0 by omega,show 0 ≠ i by omega] using h12
  · intro n hn
    have he : adjust_var n ≠ i := by unfold adjust_var; omega
    simpa [set_var,Aux.lookup_insert,he,Ne.symm he] using h13 n hn
  · have odd (n : Nat) : ODD (2*n+1) := by
      induction n with
      | zero => simp [ODD]
      | succ n ih => rw [Nat.mul_succ]; exact fun h => h ih
    have eq := join_env_locals_insert_odd i s.locals w t.locals
      (by rw [show i = 2*(i/2)+1 by omega]; apply odd)
    unfold join_env_locals at eq
    simpa only [set_var,eq] using hm

theorem continue_at {p q : wordLang.prog} {ls : spt (word_loc α)}
    (h : evaluate (p,t) = evaluate (q,{t with locals := ls}))
    (g : result c l1 l2 s2 {t with locals := ls} locs dest val q) :
    result c l1 l2 s2 t locs dest val p := by
  unfold result
  rw [h]
  exact g

theorem seq_at {p q : wordLang.prog} {ls : spt (word_loc α)}
    (h : evaluate (p,t) = (none,{t with locals := ls})) :
    evaluate (.Seq p q,t) = evaluate (q,{t with locals := ls}) := by
  rw [evaluate,h]
  simp [wordSem.fix_clock]

theorem branch {p q : wordLang.prog} {a : Nat} {b : asm.reg_imm} {x y : word_loc α}
    {cmp : asm.cmp} {P : Prop} [Decidable P]
    (h : get_var a t = some x) (g : wordSem.get_var_imm b t = some y)
    (e : wordSem.word_cmp cmp x y = some P) :
    evaluate (.If cmp a b p q,t) = evaluate ((if P then p else q),t) := by
  rw [evaluate]
  simp only [h,g,e]
  by_cases hp : P <;> simp [hp]

theorem no_header {tag n : Nat} (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 k)
    (hf : s2.safe_for_space → 1 < s.limits.length_limit)
    (ht : tag ≤ 11) (hn : n ≤ 2) (he : encode_header c tag n = none) :
    result c l1 l2 s2 t locs dest val data_to_word.GiveUp := by
  apply abandon hr ha
  intro h
  obtain ⟨hg,_,hw,hl,_,hm⟩ := get_mem hr
  have hl' := hl ▸ hf h
  have hb : c.len_size + 9 < dimindex α := (memory_rel_len_size _ _ _ _ _ _ _ _ _ hm).2
  have htag : 2^4 ≤ 2^(dimindex α - c.len_size - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h8 : 2^8 ≤ 2^dimindex α := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2^2 ≤ 2^(dimindex α - 4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlen : 2^2 ≤ 2^c.len_size := Nat.pow_le_pow_right (by decide) (by omega)
  rw [encode_header,hw,if_pos (by omega)] at he
  contradiction

theorem from_write {p : wordLang.prog} {sp : Nat} {β : Type}
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 3) (hle : s.space - 3 ≤ sp)
    (he : ∃ nf m ls, ∃ _ : β, evaluate (p,t) =
      (none,{t with locals := ls,store := FUPDATE t.store (NextFree,nf),memory := m}) ∧
      memory_rel c t.be (THE s.tstamps) s.refs sp (FUPDATE t.store (NextFree,nf)) m t.mdomain
        (join_env_locals (sptree.insert dest val s.locals) ls ++ rest s t) ∧
      (∀ n, IS_SOME (lookup n s.locals) → IS_SOME (lookup (adjust_var n) ls)) ∧
      IS_SOME (lookup (adjust_var dest) ls) ∧ lookup 0 ls = lookup 0 t.locals) :
    result c l1 l2 s2 t locs dest val p := by
  obtain ⟨nf,m,ls,_,ev,hm,hl,hd,h0⟩ := he
  exact finish hr ha ev (.inr ⟨_,rfl⟩) (memory_rel_less_space _ _ _ _ _ _ _ _ _ _ ⟨hm,hle⟩) hl hd h0

theorem box64 {src header : Nat} {w : word (Fin 64)} (hr : state_rel c l1 l2 s t none locs)
    (ha : after s s2 3) (hsp : 3 ≤ s.space) (hd : dimindex α = 64)
    (hh : encode_header c word64_tag 1 = some header)
    (hv : get_var src t = some (Word (w2w w))) (hne : src ≠ 1) :
    result c l1 l2 s2 t locs dest (v.Word64 w) (WriteWord64 c header dest src) := by
  obtain ⟨hg,hs,hw,_,hl,hm⟩ := get_mem hr
  obtain ⟨a, curr, m, hn, hc, hst, hmem⟩ :=
    memory_rel_Word64_alt c t.be (THE s.tstamps) s.refs s.space _ _ _ [] (roots s t)
      w [Word (w2w w)] header ⟨hm,hg,by
        have eq : (word_extract 63 0 w : word α) = w2w w := by
          apply BitVec.eq_of_toNat_eq
          have hw' : w.toNat < 2^64 := by simpa only [Aux.dimindex_64] using w.isLt
          simp only [word_extract,word_bits,BITS,w2w,n2w,w2n,BitVec.toNat_ofNat,hd,Aux.dimindex_64]
          omega
        rw [Word64Rep,if_neg (by omega),eq]
        all_goals rfl, show 1 < s.space by omega, hh⟩
  have he := write1 c t src dest header a curr _ m hw hs hn hc hv hne hst
  apply from_write (β := Unit) (sp := s.space - 2) hr ha (by omega)
  exact install _ _ _ _ _ t s.locals (rest s t) dest _ _ m _ _ _ _ he hmem hl

theorem box32 {src1 src2 header : Nat} {w : word (Fin 64)} (hr : state_rel c l1 l2 s t none locs)
    (ha : after s s2 3) (hsp : 3 ≤ s.space) (hd : dimindex α = 32)
    (hh : encode_header c word64_tag 2 = some header)
    (hv : get_var src1 t = some (Word (lo w))) (hv2 : get_var src2 t = some (Word (hi w)))
    (hne : src1 ≠ 1) (hne2 : src2 ≠ 1) :
    result c l1 l2 s2 t locs dest (v.Word64 w) (WriteWord64_on_32 c header dest src1 src2) := by
  obtain ⟨hg,hs,hw,_,hl,hm⟩ := get_mem hr
  obtain ⟨a, curr, m, hn, hc, hst, hmem⟩ :=
    memory_rel_Word64_alt c t.be (THE s.tstamps) s.refs s.space _ _ _ [] (roots s t)
      w [Word (hi w),Word (lo w)] header ⟨hm,hg,by
        rw [Word64Rep,if_pos (by omega)]
        all_goals rfl, show 2 < s.space by omega, hh⟩
  have he := write2 c t src2 src1 dest header a curr _ _ m hw hs hn hc hv2 hne2 hv hne hst
  apply from_write (β := Unit) (sp := s.space - 3) hr ha (by omega)
  exact install _ _ _ _ _ t s.locals (rest s t) dest _ _ m _ _ _ _ he hmem hl

abbrev load (c : config) (e : wordLang.exp) :=
  wordLang.exp.Load (.Op .Add [e,.Const (Int.ofNat (arch_bytes c.arch_width))])

abbrev load2 (c : config) (e : wordLang.exp) :=
  wordLang.exp.Load (.Op .Add [e,.Const (Int.ofNat (2*arch_bytes c.arch_width))])

theorem load_eval {x y : word α} {e : wordLang.exp}
    (hw : arch_width_bits c.arch_width = dimindex α) (h : word_exp t e = some (Word x))
    (hd : t.mdomain (word_add x bytes_in_word)) (hm : t.memory (word_add x bytes_in_word) = Word y) :
    word_exp t (load c e) = some (Word y) := by
  have hz (a : word α) : word_add a (n2w 0) = a := BitVec.add_zero a
  simp only [load,word_exp,List.map_cons,List.map_nil,h,imm,arch_bytes_word c hw,wordSem.the_words,
    wordSem.word_op,List.foldr_cons,List.foldr_nil,hz,Option.map_some,mem_load,if_pos hd,hm]

theorem load2_eval {x y : word α} {e : wordLang.exp}
    (hw : arch_width_bits c.arch_width = dimindex α) (h : word_exp t e = some (Word x))
    (hd : t.mdomain (word_add x (word_lsl bytes_in_word 1)))
    (hm : t.memory (word_add x (word_lsl bytes_in_word 1)) = Word y) :
    word_exp t (load2 c e) = some (Word y) := by
  have hz (a : word α) : word_add a (n2w 0) = a := BitVec.add_zero a
  have eq : (n2w (2*arch_bytes c.arch_width) : word α) = word_lsl bytes_in_word 1 := by
    rw [arch_bytes_scaled_word c 2 hw, word_mul, BitVec.mul_comm]
    apply BitVec.eq_of_toNat_eq
    simp only [word_lsl,n2w,BitVec.toNat_mul,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq,Nat.pow_one,Nat.mul_mod_mod]
  simp only [load2,word_exp,List.map_cons,List.map_nil,h,imm,eq,wordSem.the_words,
    wordSem.word_op,List.foldr_cons,List.foldr_nil,hz,Option.map_some,mem_load,if_pos hd,hm]

theorem payload64 {a : Nat} {w : word (Fin 64)} (hr : state_rel c l1 l2 s t none locs)
    (hv : dataSem.get_var a s.locals = some (v.Word64 w)) (hd : dimindex α = 64) :
    ∃ x, word_exp t (real_addr c (adjust_var a)) = some (Word x) ∧
      t.mdomain (word_add x bytes_in_word) ∧ t.memory (word_add x bytes_in_word) = Word (w2w w) := by
  obtain ⟨hg,hs,hw,_⟩ := get_mem hr
  obtain ⟨v,hget,hm⟩ := mem_arg hr hv
  obtain ⟨ptr,x,_,rfl,hr',_,_,_,_,_,hdm,he⟩ :=
    memory_rel_Word64_IMP _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hg⟩
  rw [if_neg (by omega)] at he
  refine ⟨x,get_real_addr_lemma _ _ _ _ _ ⟨hs,hg,hw,hget,hr'⟩,hdm,?_⟩
  rw [he.1]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hw' : w.toNat < 2^64 := by simpa only [Aux.dimindex_64] using w.isLt
  simp only [word_extract,word_bits,BITS,w2w,n2w,w2n,BitVec.toNat_ofNat,hd,Aux.dimindex_64]
  omega

theorem payload32 {a : Nat} {w : word (Fin 64)} (hr : state_rel c l1 l2 s t none locs)
    (hv : dataSem.get_var a s.locals = some (v.Word64 w)) (hd : dimindex α = 32) :
    ∃ x, word_exp t (real_addr c (adjust_var a)) = some (Word x) ∧
      t.mdomain (word_add x bytes_in_word) ∧ t.memory (word_add x bytes_in_word) = Word (hi w) ∧
      t.mdomain (word_add x (word_lsl bytes_in_word 1)) ∧
      t.memory (word_add x (word_lsl bytes_in_word 1)) = Word (lo w) := by
  obtain ⟨hg,hs,hw,_⟩ := get_mem hr
  obtain ⟨v,hget,hm⟩ := mem_arg hr hv
  obtain ⟨ptr,x,_,rfl,hr',_,_,_,_,_,hdm,he⟩ :=
    memory_rel_Word64_IMP _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hg⟩
  rw [if_pos (by omega)] at he
  exact ⟨x,get_real_addr_lemma _ _ _ _ _ ⟨hs,hg,hw,hget,hr'⟩,hdm,he.1,he.2.1,he.2.2.1⟩

theorem prepend {i : Nat} {x : word_loc α} {e : wordLang.exp} {q : wordLang.prog}
    (hr : state_rel c l1 l2 s t none locs) (hi : i % 2 = 1)
    (h : word_exp t e = some x)
    (g : state_rel c l1 l2 s (set_var i x t) none locs → result c l1 l2 s2 (set_var i x t) locs dest val q) :
    result c l1 l2 s2 t locs dest val (.Seq (.Assign i e) q) :=
  continue_at (ls := sptree.insert i x t.locals) (step_assign _ _ _ _ _ h) (g (tmp hr hi))

theorem lit (t : wordSem.state α γ ffi) (n : Nat) :
    word_exp t (.Const (Int.ofNat n)) = some (Word (n2w n)) := by rw [word_exp,imm]

theorem w2w_op (hd : dimindex α = 64) (o : backend_common.opw) (x y : word (Fin 64)) :
    opw_lookup o (w2w x : word α) (w2w y) = w2w (opw_lookup o x y) := by
  have hx : x.toNat < 2^64 := by simpa only [Aux.dimindex_64] using x.isLt
  have hy : y.toNat < 2^64 := by simpa only [Aux.dimindex_64] using y.isLt
  cases o
  all_goals first
    | (apply BitVec.eq_of_toNat_eq
       simp only [opw_lookup, word_add,word_sub,w2w,n2w,w2n,BitVec.toNat_ofNat,BitVec.toNat_add,
         BitVec.toNat_sub, hd,Aux.dimindex_64]
       omega)
    | (apply BitVec.eq_of_getLsbD_eq
       intro i h
       rw [hd] at h
       simp only [opw_lookup,word_and,word_or,word_xor,w2w,n2w,w2n,BitVec.getLsbD_ofNat,
         BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.testBit_toNat,hd,h,
         decide_true,Bool.true_and])

theorem use_op32 {x y : word (Fin 64)} {o : backend_common.opw} {header : Nat}
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 3) (hsp : 3 ≤ s.space)
    (hd : dimindex α = 32) (hh : encode_header c word64_tag 2 = some header)
    (h11 : lookup 11 t.locals = some (Word (hi x))) (h13 : lookup 13 t.locals = some (Word (lo x)))
    (h21 : lookup 21 t.locals = some (Word (hi y))) (h23 : lookup 23 t.locals = some (Word (lo y))) :
    result c l1 l2 s2 t locs dest (v.Word64 (opw_lookup o x y))
      (.Seq (data_to_word.WordOp64_on_32 o) (WriteWord64_on_32 c header dest 33 31)) := by
  obtain ⟨u,z,ev⟩ := run_op t x y o hd h11 h13 h21 h23
  let w := opw_lookup o x y
  let t' := set_var 31 (Word (hi w)) (set_var 33 (Word (lo w)) (set_var 27 u (set_var 29 z t)))
  have h' : state_rel c l1 l2 s t' none locs :=
    tmp (tmp (tmp (tmp hr (by decide)) (by decide)) (by decide)) (by decide)
  apply continue_at (ls := t'.locals) (seq_at (ls := t'.locals) ev)
  exact box32 (w := w) h' ha hsp hd hh (by simp [t',get_var,set_var,Aux.lookup_insert])
    (by simp [t',get_var,set_var,Aux.lookup_insert]) (by decide) (by decide)

end Aux.M19PartB
