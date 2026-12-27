import CakeML.Aux.M20PartF.Trigger

noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
namespace Aux.M20PartF

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
open wordSem (Word Loc word_loc)
variable {α β γ : Type}

open word_gcFunctions
open asm (arch_width arch_width_bits arch_bytes arch_shift)
open backend_common (word_shift)
open data_to_word (config)

variable (conf : config) (k : Nat) (a i pa ib pb old : word α)
    (m : word α → word_loc α) (dm : HOL.set (word α))

theorem data_eq :
    word_gen_gc_move_data conf (k+1) (a,i,pa,ib,pb,old,m,dm) =
    if a = pa then (i,pa,ib,pb,m,True) else
      let c := dm a ∧ wordSem.isWord (m a)
      let l := word_gcFunctions.decode_length conf (wordSem.theWord (m a))
      if word_bit 2 (wordSem.theWord (m a)) then
        let a' := a + (l+1) * bytes_in_word
        let (i1,p1,b1,d1,m1,c1) := word_gen_gc_move_data conf k (a',i,pa,ib,pb,old,m,dm)
        (i1,p1,b1,d1,m1,c ∧ c1)
      else
        let (a',i1,p1,b1,d1,m1,c1) := word_gen_gc_move_list conf (a+bytes_in_word,l,i,pa,ib,pb,old,m,dm)
        let (i2,p2,b2,d2,m2,c2) := word_gen_gc_move_data conf k (a',i1,p1,b1,d1,old,m1,dm)
        (i2,p2,b2,d2,m2,c ∧ c1 ∧ c2) := by
  rfl


theorem refs_eq (stop : word α) :
    word_gen_gc_move_refs conf (k+1) (a,stop,i,pa,ib,pb,old,m,dm) =
    if a = stop then (a,i,pa,ib,pb,m,True) else
      let c := dm a ∧ wordSem.isWord (m a)
      let l := word_gcFunctions.decode_length conf (wordSem.theWord (m a))
      let (a',i1,p1,b1,d1,m1,c1) := word_gen_gc_move_list conf (a+bytes_in_word,l,i,pa,ib,pb,old,m,dm)
      let (z,i2,p2,b2,d2,m2,c2) := word_gen_gc_move_refs conf k (a',stop,i1,p1,b1,d1,old,m1,dm)
      (z,i2,p2,b2,d2,m2,c ∧ c1 ∧ c2) := by
  rfl

def Run (p : prog) (s t : state α β γ) : Prop :=
  t.clock = s.clock ∧ ∃ d, evaluate (p,{s with clock := s.clock+d}) = (none,t)

theorem run_seq {p q : prog} {s u t : state α β γ}
    (h : Run p s u) (h' : Run q u t) : Run (.Seq p q) s t := by
  obtain ⟨hu,d,hd⟩ := h
  obtain ⟨ht,e,he⟩ := h'
  refine ⟨ht.trans hu,d+e,?_⟩
  have hd' := evaluate_add_clock p _ _ _ e hd (by simp)
  have hle : u.clock + e ≤ s.clock + d + e := by omega
  rw [evaluate]
  simp only [← Nat.add_assoc,fix_clock,hd',Nat.min_eq_right hle,↓reduceIte,he]

theorem run_if {p q : prog} {s t : state α β γ} {c : asm.cmp} {j : Nat} {v : asm.reg_imm}
    {x y : word_loc α} {P : Prop} [Decidable P]
    (hx : get_var j s = some x) (hy : get_var_imm v s = some y)
    (h : wordSem.word_cmp c x y = some P) (hr : Run (if P then p else q) s t) :
    Run (.If c j v p q) s t := by
  obtain ⟨hc,d,hd⟩ := hr
  refine ⟨hc,d,?_⟩
  rw [evaluate]
  have hy' : get_var_imm v {s with clock := s.clock + d} = some y := by cases v <;> exact hy
  have hx' : get_var j {s with clock := s.clock + d} = some x := hx
  simp only [hx',hy',h]
  split at hd <;> rename_i hh <;> simp [hh,hd]

theorem loop_stop {p : prog} {s : state α β γ} {c : asm.cmp} {j r : Nat}
    {x y : word_loc α} (hx : get_var j s = some x) (hy : get_var r s = some y)
    (h : wordSem.word_cmp c x y = some False) :
    Run (While c j (.Reg r) p) s s := by
  refine ⟨rfl,0,?_⟩
  simp [While,evaluate,get_var_imm,hx,hy,h,fix_clock,cont_loop,exit_loop]

theorem loop_step {p : prog} {s u t : state α β γ} {c : asm.cmp} {j r : Nat}
    {x y : word_loc α} (hx : get_var j s = some x) (hy : get_var r s = some y)
    (h : wordSem.word_cmp c x y = some True) (hb : Run p s u)
    (ht : Run (While c j (.Reg r) p) u t) :
    Run (While c j (.Reg r) p) s t := by
  obtain ⟨hu,d,hd⟩ := hb
  obtain ⟨ht,e,he⟩ := ht
  refine ⟨ht.trans hu,d+(e+1),?_⟩
  have hd' := evaluate_add_clock p _ _ _ (e+1) hd (by simp)
  have hle : u.clock + (e+1) ≤ s.clock+d+(e+1) := by omega
  have hx' : get_var j {s with clock := s.clock+d+(e+1)} = some x := hx
  have hy' : get_var r {s with clock := s.clock+d+(e+1)} = some y := hy
  rw [Nat.add_assoc s.clock d (e+1)] at hd' hx' hy' hle
  rw [While,evaluate]
  simp only [fix_clock]
  have hi : evaluate (.If c j (.Reg r) p (.Break 0),{s with clock := s.clock+(d+(e+1))}) =
      (none,{u with clock := u.clock+(e+1)}) := by
    rw [evaluate]
    simp only [hx',get_var_imm,hy',h,↓reduceIte,hd']
  simp only [hi,cont_loop,↓reduceIte,Nat.min_eq_right hle,dec_clock]
  rw [if_neg (by omega)]
  simpa only [← Nat.add_assoc,Nat.add_sub_cancel,While] using he

theorem bit2 (x : word α) (h : 2 < dimindex α) :
    (x &&& n2w 4 = n2w 0) = ¬word_bit 2 x := by
  simp only [word_bit,fcp_index,if_pos h,show 2 ≤ dimindex α - 1 by omega,true_and]
  apply propext
  constructor
  · intro hx
    have := congrArg (fun v : word α => v.getLsbD 2) hx
    simp only [n2w,BitVec.getLsbD_and,BitVec.getLsbD_ofNat,h,decide_true] at this
    simpa [show Nat.testBit 4 2 = true by decide] using this
  · intro hx
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [n2w, BitVec.getLsbD_and,BitVec.getLsbD_ofNat,hj,
      show 4 = 2^2 by decide, Nat.testBit_two_pow]
    by_cases hj' : 2 = j <;> simp_all



theorem data_zero :
    word_gen_gc_move_data conf 0 (a,i,pa,ib,pb,old,m,dm) =
    if a = pa then (i,pa,ib,pb,m,True) else (i,pa,ib,pb,m,False) := by rfl

theorem refs_zero (stop : word α) :
    word_gen_gc_move_refs conf 0 (a,stop,i,pa,ib,pb,old,m,dm) =
    if a = stop then (a,i,pa,ib,pb,m,True) else (a,i,pa,ib,pb,m,False) := by rfl

theorem temp_eq (j l : Nat) (hj : j < 32) (hl : l < 32) :
    (Temp (n2w j) = Temp (n2w l)) = (j = l) := by
  simp only [store_name.Temp.injEq,n2w,← BitVec.toNat_inj,BitVec.toNat_ofNat,
    Aux.dimindex_fin 5 (by decide),show 2^5 = 32 by decide,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hl]

theorem in_dom {X Y : Type} {r : fmap X Y} {x : X} (h : IN x (FDOM r)) :
    ∃ v, FLOOKUP r x = some v := Option.isSome_iff_exists.mp h

theorem dom_of {X Y : Type} {r : fmap X Y} {x : X} {v : Y} (h : FLOOKUP r x = some v) :
    IN x (FDOM r) := Option.isSome_iff_exists.mpr ⟨v,h⟩

theorem restore {X Y : Type} {r : fmap X Y} {x : X} {v : Y} (h : FLOOKUP r x = some v) :
    FUPDATE r (x,v) = r := by
  apply Aux.fmap_ext
  intro y
  by_cases e : y = x
  · subst y; simp [FUPDATE]; exact h.symm
  · simp [FUPDATE,e]

def regs9 (r : fmap Nat (word_loc α)) (x0 x1 x2 x3 x4 x5 x6 x7 x8 : word_loc α) :=
  FUPDATE_LIST r [(0,x0),(1,x1),(2,x2),(3,x3),(4,x4),(5,x5),(6,x6),(7,x7),(8,x8)]

def temps4 (r : fmap store_name (word_loc α)) (x0 x1 x2 x3 : word_loc α) :=
  FUPDATE_LIST r [(Temp (n2w 0),x0),(Temp (n2w 1),x1),(Temp (n2w 2),x2),(Temp (n2w 3),x3)]

theorem regs9_id {r : fmap Nat (word_loc α)} {a b c d e f g h i}
    (h0 : FLOOKUP r 0 = some a) (h1 : FLOOKUP r 1 = some b)
    (h2 : FLOOKUP r 2 = some c) (h3 : FLOOKUP r 3 = some d)
    (h4 : FLOOKUP r 4 = some e) (h5 : FLOOKUP r 5 = some f)
    (h6 : FLOOKUP r 6 = some g) (h7 : FLOOKUP r 7 = some h) (h8 : FLOOKUP r 8 = some i) :
    regs9 r a b c d e f g h i = r := by
  simp [regs9,FUPDATE_LIST,restore h0,restore h1,restore h2,restore h3,restore h4,restore h5,
    restore h6,restore h7,restore h8]

theorem temps4_id {r : fmap store_name (word_loc α)} {a b c d}
    (h0 : FLOOKUP r (Temp (n2w 0)) = some a) (h1 : FLOOKUP r (Temp (n2w 1)) = some b)
    (h2 : FLOOKUP r (Temp (n2w 2)) = some c) (h3 : FLOOKUP r (Temp (n2w 3)) = some d) :
    temps4 r a b c d = r := by
  simp [temps4,FUPDATE_LIST,restore h0,restore h1,restore h2,restore h3]

theorem regs9_over (r : fmap Nat (word_loc α)) (a b c d e f g h i A B C D E F G H I : word_loc α) :
    regs9 (regs9 r a b c d e f g h i) A B C D E F G H I = regs9 r A B C D E F G H I := by
  apply Aux.fmap_ext
  intro j
  change FLOOKUP _ j = FLOOKUP _ j
  simp only [regs9,FUPDATE_LIST,List.foldl_cons,List.foldl_nil,lookup_update]
  by_cases hj : j = 8
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 7
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 6
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 5
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 4
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 3
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 2
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 1
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 0
  · simp only [if_pos hj]
  simp only [if_neg hj]

theorem temps4_over (r : fmap store_name (word_loc α)) (a b c d A B C D : word_loc α) :
    temps4 (temps4 r a b c d) A B C D = temps4 r A B C D := by
  apply Aux.fmap_ext
  intro j
  change FLOOKUP _ j = FLOOKUP _ j
  simp only [temps4,FUPDATE_LIST,List.foldl_cons,List.foldl_nil,lookup_update]
  by_cases hj : j = Temp (n2w 3)
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = Temp (n2w 2)
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = Temp (n2w 1)
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = Temp (n2w 0)
  · simp only [if_pos hj]
  simp only [if_neg hj]

def adv (s : state α β γ) (l x : word α) := set_var 8 (Word x) (set_var 7 (Word l) s)

theorem regs9_adv (s : state α β γ) (l x : word α) (A B C D E F G H I : word_loc α) :
    regs9 (adv s l x).regs A B C D E F G H I = regs9 s.regs A B C D E F G H I := by
  apply Aux.fmap_ext
  intro j
  change FLOOKUP _ j = FLOOKUP _ j
  simp only [adv,set_var,regs9,FUPDATE_LIST,List.foldl_cons,List.foldl_nil,lookup_update]
  by_cases hj : j = 8
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 7
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 6
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 5
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 4
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 3
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 2
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 1
  · simp only [if_pos hj]
  simp only [if_neg hj]
  by_cases hj : j = 0
  · simp only [if_pos hj]
  simp only [if_neg hj]

def walk (aw : arch_width) (conf : config) (p : prog) :=
  Seq (load_inst 7 8)
    (If .Test 7 (.Imm 4)
      (Seq (right_shift_inst 7 (arch_width_bits aw - conf.len_size))
        (Seq (add_bytes_in_word_inst aw 8) p))
      (list_Seq [right_shift_inst 7 (arch_width_bits aw - conf.len_size),
                 add_1_inst 7,left_shift_inst 7 (arch_shift aw),add_inst 8 7]))

theorem imm_size (aw : arch_width) (ha : arch_width_bits aw = dimindex α) :
    i2w (↑(arch_bytes aw)) = (bytes_in_word : word α) := by
  change i2w (Int.ofNat _) = _
  rw [i2w_nat,bytes_in_word]
  have h : dimindex α / 8 = arch_bytes aw := by rw [← ha]; cases aw <;> rfl
  rw [h]

theorem imm_nat (n : Nat) : (i2w (↑n) : word α) = n2w n := i2w_nat n

theorem lsr_val (v : word α) (n : Nat) (hn : n < dimindex α) :
    wordSem.word_sh .Lsr v (w2n (n2w n : word α)) = some (v >>> n) := by
  have h := Nat.lt_trans hn (Nat.lt_two_pow_self (n := dimindex α))
  simp [wordSem.word_sh,w2n,n2w,Nat.mod_eq_of_lt h,Nat.not_le_of_lt hn,word_lsr]

theorem lsl_val (v : word α) (aw : arch_width) (ha : arch_width_bits aw = dimindex α)
    (hm : ∀ w : word α, word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) :
    wordSem.word_sh .Lsl v (w2n (n2w (arch_shift aw) : word α)) = some (v * bytes_in_word) := by
  have hn : arch_shift aw < dimindex α := by rw [← ha]; cases aw <;> decide
  have he : arch_shift aw = word_shift (dimindex α) := by rw [← ha]; cases aw <;> rfl
  have h := Nat.lt_trans hn (Nat.lt_two_pow_self (n := dimindex α))
  simp only [wordSem.word_sh,w2n,n2w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,
    Nat.not_le_of_lt hn,and_false,↓reduceIte]
  rw [he]
  exact congrArg some (hm v)


theorem load7 (s : state α β γ) (x : word α) (ha : get_var 8 s = some (Word a))
    (hd : s.mdomain a) (hx : s.memory a = Word x) :
    Run (load_inst 7 8) s (set_var 7 (Word x) s) := by
  change FLOOKUP s.regs 8 = _ at ha
  have hi : (i2w 0 : word α) = n2w 0 := i2w_nat 0
  refine ⟨rfl,0,?_⟩
  simp [load_inst,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,put_twice,ha,hi,hd,hx,word_add,n2w]

theorem shift7 (aw : arch_width) (s : state α β γ) (x : word α)
    (ha : arch_width_bits aw = dimindex α) (hn : conf.len_size ≠ 0) :
    Run (right_shift_inst 7 (arch_width_bits aw - conf.len_size)) (set_var 7 (Word x) s)
      (set_var 7 (Word (word_gcFunctions.decode_length conf x)) s) := by
  have ht : dimindex α - conf.len_size < dimindex α := by
    have : 0 < dimindex α := by rw [← ha]; cases aw <;> decide
    omega
  refine ⟨rfl,0,?_⟩
  have hs := lsr_val x _ ht
  simp at hs
  simp [right_shift_inst,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,put_twice, ha, imm_nat,hs,
    word_gcFunctions.decode_length,word_lsr]

theorem inc8 (aw : arch_width) (s : state α β γ) (l : word α)
    (ha : arch_width_bits aw = dimindex α) (hv : get_var 8 s = some (Word a)) :
    Run (add_bytes_in_word_inst aw 8) (set_var 7 (Word l) s) (adv s l (a + bytes_in_word)) := by
  change FLOOKUP s.regs 8 = _ at hv
  refine ⟨rfl,0,?_⟩
  simp [add_bytes_in_word_inst,adv,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,put_twice,hv,imm_size aw ha,word_add]

theorem skip8 (aw : arch_width) (s : state α β γ) (l : word α)
    (ha : arch_width_bits aw = dimindex α) (hv : get_var 8 s = some (Word a))
    (hm : ∀ w : word α, word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word) :
    Run (Seq (add_1_inst 7) (Seq (left_shift_inst 7 (arch_shift aw)) (add_inst 8 7)))
      (set_var 7 (Word l) s) (adv s ((l+1)*bytes_in_word) (a+(l+1)*bytes_in_word)) := by
  change FLOOKUP s.regs 8 = _ at hv
  have hi : (i2w 1 : word α) = 1 := i2w_nat 1
  refine ⟨rfl,0,?_⟩
  have hs := lsl_val (l + 1) aw ha hm
  simp at hs
  simp [add_1_inst,left_shift_inst,add_inst,adv,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,put_twice,
    hv,hi,imm_nat,hs,word_add]

theorem walk_bit (aw : arch_width) (s : state α β γ) (p : prog) (x : word α)
    (ha : arch_width_bits aw = dimindex α) (hn : conf.len_size ≠ 0)
    (hv : get_var 8 s = some (Word a)) (hd : s.mdomain a) (hx : s.memory a = Word x)
    (hm : ∀ w : word α, word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word)
    (hb : word_bit 2 x) :
    let d := (word_gcFunctions.decode_length conf x + 1) * bytes_in_word
    Run (walk aw conf p) s (adv s d (a+d)) := by
  apply run_seq (load7 a s x hv hd hx)
  have hc : wordSem.word_cmp .Test (Word x) (Word (i2w 4)) = some False := by
    rw [wordSem.word_cmp,show (i2w 4 : word α) = n2w 4 from i2w_nat 4,bit2 _ (by rw [← ha]; cases aw <;> decide)]
    simp [hb]
  apply run_if (x := Word x) (y := Word (i2w 4)) (P := False) _ _ hc
  · rw [if_neg id]
    exact run_seq (shift7 conf aw s x ha hn) (skip8 a aw s _ ha hv hm)
  · simp [get_var,set_var,lookup_update]
  · rfl

theorem walk_list (aw : arch_width) (s t : state α β γ) (p : prog) (x : word α)
    (ha : arch_width_bits aw = dimindex α) (hn : conf.len_size ≠ 0)
    (hv : get_var 8 s = some (Word a)) (hd : s.mdomain a) (hx : s.memory a = Word x)
    (hb : ¬word_bit 2 x)
    (hp : Run p (adv s (word_gcFunctions.decode_length conf x) (a+bytes_in_word)) t) :
    Run (walk aw conf p) s t := by
  apply run_seq (load7 a s x hv hd hx)
  have hc : wordSem.word_cmp .Test (Word x) (Word (i2w 4)) = some True := by
    rw [wordSem.word_cmp,show (i2w 4 : word α) = n2w 4 from i2w_nat 4,bit2 _ (by rw [← ha]; cases aw <;> decide)]
    simp [hb]
  apply run_if (x := Word x) (y := Word (i2w 4)) (P := True) _ _ hc
  · rw [if_pos trivial]
    exact run_seq (shift7 conf aw s x ha hn) (run_seq (inc8 a aw s _ ha hv) hp)
  · simp [get_var,set_var,lookup_update]
  · rfl

end Aux.M20PartF
