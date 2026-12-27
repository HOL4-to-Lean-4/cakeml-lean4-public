import CakeML.Aux.M20PartE.Bits

noncomputable section
namespace Aux.M20PartE
open Classical HOL stackSem stackLang asm stack_alloc backend_common
open wordSem (word_loc Word)
open word_gcFunctions
open data_to_word (config shift_length small_shift_length)
variable {α C F : Type} {s t u : state α C F} {p q : prog}


def Run (s : state α C F) (p : prog) (t : state α C F) : Prop :=
  t.clock = s.clock ∧ ∃ k, evaluate (p,{s with clock := s.clock + k}) = (none,t)

theorem done (h : t.clock = s.clock) (e : evaluate (p,s) = (none,t)) : Run s p t :=
  ⟨h,0,e⟩

theorem more (h : Run s p t) (n : Nat) :
    ∃ k, evaluate (p,{s with clock := s.clock + k}) = (none,{t with clock := t.clock+n}) ∧
      t.clock+n ≤ s.clock+k := by
  obtain ⟨hc,k,he⟩ := h
  exact ⟨k+n,by rw [← Nat.add_assoc]; exact stackProps.evaluate_add_clock _ _ _ _ _ he (by simp),by omega⟩

theorem seq (h : Run s p t) (g : Run t q u) : Run s (Seq p q) u := by
  obtain ⟨hc,n,he⟩ := g
  obtain ⟨k,hk,hl⟩ := more h n
  refine ⟨hc.trans h.1,k,?_⟩
  rw [evaluate]
  simp only [hk,fix_clock, Nat.min_eq_right hl, if_true]
  exact he

def TestAt (s : state α C F) (c : cmp) (r : Nat) (a : reg_imm) (P : Prop) :=
  ∃ x y, get_var r s = some x ∧ get_var_imm a s = some y ∧ wordSem.word_cmp c x y = some P

variable {c : cmp} {r : Nat} {a : reg_imm} {P : Prop}

theorem cond (h : TestAt s c r a P) (n : Nat) (p q : prog) [Decidable P] :
    evaluate (If c r a p q,{s with clock := n}) =
      evaluate ((if P then p else q),{s with clock := n}) := by
  obtain ⟨x,y,hx,hy,hc⟩ := h
  have h1 : get_var r {s with clock := n} = some x := hx
  have h2 : get_var_imm a {s with clock := n} = some y := by cases a <;> exact hy
  rw [evaluate]
  by_cases hp : P <;> simp only [h1,h2,hc,hp,if_true,if_false]

theorem yes (h : TestAt s c r a P) (hp : P) (g : Run s p t) : Run s (If c r a p q) t :=
  ⟨g.1,by obtain ⟨k,hk⟩ := g.2; exact ⟨k, by rw [cond h, if_pos hp]; exact hk⟩⟩

theorem no (h : TestAt s c r a P) (hp : ¬P) (g : Run s q t) : Run s (If c r a p q) t :=
  ⟨g.1,by obtain ⟨k,hk⟩ := g.2; exact ⟨k, by rw [cond h, if_neg hp]; exact hk⟩⟩

theorem stop (h : TestAt s c r a P) (hp : ¬P) : Run s (While c r a p) s := by
  refine done ?_ ?_
  · rfl
  unfold While
  rw [evaluate, show evaluate (If c r a p (Break 0), s) =
      evaluate (Break 0,s) by simpa only [if_neg hp] using cond h s.clock p (Break 0)]
  rw [evaluate]
  simp [cont_loop,exit_loop,fix_clock]

theorem step (h : TestAt s c r a P) (hp : P) (g : Run s p t)
    (f : Run t (While c r a p) u) : Run s (While c r a p) u := by
  obtain ⟨hc,n,he⟩ := f
  obtain ⟨k,hk,hl⟩ := more g (n+1)
  refine ⟨hc.trans g.1,k,?_⟩
  unfold While
  rw [evaluate, cond h, if_pos hp]
  rw [← Nat.add_assoc] at hl
  simp only [hk,fix_clock,Nat.min_eq_right hl,cont_loop,if_true,dec_clock,
    ← Nat.add_assoc, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  exact he

theorem skip (s : state α C F) : Run s Skip s := done rfl (by rw [evaluate])

theorem imm (n : Nat) : i2w (Int.ofNat n) = (n2w n : word α) := by
  have he : Num (Int.ofNat n) = n := by
    have h := Classical.epsilon_spec (p := fun j : Nat =>
        if 0 ≤ Int.ofNat n then Int.ofNat n = (j : Int) else Int.ofNat n = -(j : Int))
      (show ∃ j : Nat, if 0 ≤ Int.ofNat n then Int.ofNat n = (j : Int) else Int.ofNat n = -(j : Int)
        from ⟨n, by simp⟩)
    change (if 0 ≤ Int.ofNat n then Int.ofNat n = (Num (Int.ofNat n) : Int) else _) at h
    apply Int.ofNat_inj.mp
    simpa using h.symm
  rw [i2w, if_neg (by simp), he]

theorem cmpImm {x : word_loc α} {n : Nat} (hx : get_var r s = some x)
    (hc : wordSem.word_cmp c x (Word (n2w n)) = some P) :
    TestAt s c r (.Imm (Int.ofNat n)) P :=
  ⟨_,_,hx,by rw [get_var_imm, imm],hc⟩

theorem cmpReg {x y : word_loc α} {j : Nat} (hx : get_var r s = some x)
    (hy : get_var j s = some y) (hc : wordSem.word_cmp c x y = some P) :
    TestAt s c r (.Reg j) P :=
  ⟨_,_,hx,by rw [get_var_imm]; exact hy,hc⟩

theorem mov {x : word_loc α} {j : Nat} (h : get_var j s = some x) :
    Run s (move r j) (set_var r x s) := by
  refine done ?_ ?_
  · rfl
  unfold move
  rw [evaluate]
  simp [stackSem.inst, h]

theorem load {x : word α} {j : Nat} (h : get_var j s = some (Word x)) (hd : s.mdomain x) :
    Run s (load_inst r j) (set_var r (s.memory x) s) := by
  refine done ?_ ?_
  · rfl
  unfold load_inst
  rw [evaluate]
  simp [stackSem.inst,word_exp,h,wordSem.word_op,word_add,show (i2w 0 : word α) = n2w 0 from imm 0,mem_load, hd]

theorem save {x : word α} {v : word_loc α} {j : Nat}
    (h : get_var j s = some (Word x)) (hv : get_var r s = some v) (hd : s.mdomain x) :
    Run s (store_inst r j) {s with memory := UPDATE x v s.memory} := by
  refine done ?_ ?_
  · rfl
  unfold store_inst
  rw [evaluate]
  simp [stackSem.inst,word_exp,h,hv,wordSem.word_op,word_add,show (i2w 0 : word α) = n2w 0 from imm 0,mem_store,hd]


theorem addR {x y : word α} {j : Nat} (h : get_var r s = some (Word x))
    (g : get_var j s = some (Word y)) :
    Run s (add_inst r j) (set_var r (Word (x + y)) s) := by
  refine done ?_ ?_
  · rfl
  unfold add_inst
  rw [evaluate]
  simp [stackSem.inst,assign,set_word,word_exp,h,g,wordSem.word_op,word_add]

theorem subR {x y : word α} {j : Nat} (h : get_var r s = some (Word x))
    (g : get_var j s = some (Word y)) :
    Run s (sub_inst r j) (set_var r (Word (x - y)) s) := by
  refine done ?_ ?_
  · rfl
  unfold sub_inst
  rw [evaluate]
  simp [stackSem.inst,assign,set_word,word_exp,h,g,wordSem.word_op]

theorem andR {x y : word α} {j : Nat} (h : get_var r s = some (Word x))
    (g : get_var j s = some (Word y)) :
    Run s (and_inst r j) (set_var r (Word (x &&& y)) s) := by
  refine done ?_ ?_
  · rfl
  unfold and_inst
  rw [evaluate]
  simp [stackSem.inst,assign,set_word,word_exp,h,g,wordSem.word_op,word_and]
  rw [BitVec.neg_one_eq_allOnes, BitVec.and_allOnes]

theorem orR {x y : word α} {j : Nat} (h : get_var r s = some (Word x))
    (g : get_var j s = some (Word y)) (hne : r ≠ j) :
    Run s (or_inst r j) (set_var r (Word (x ||| y)) s) := by
  refine done ?_ ?_
  · rfl
  unfold or_inst
  rw [evaluate]
  simp [stackSem.inst,assign,set_word,word_exp,h,g,wordSem.word_op,word_or,hne]

theorem xorR {x y : word α} {j : Nat} (h : get_var r s = some (Word x))
    (g : get_var j s = some (Word y)) :
    Run s (xor_inst r j) (set_var r (Word (x ^^^ y)) s) := by
  refine done ?_ ?_
  · rfl
  unfold xor_inst
  rw [evaluate]
  simp [stackSem.inst,assign,set_word,word_exp,h,g,wordSem.word_op,word_xor]

theorem addOne {x : word α} (h : get_var r s = some (Word x)) :
    Run s (add_1_inst r) (set_var r (Word (x + 1)) s) := by
  refine done ?_ ?_
  · rfl
  unfold add_1_inst
  rw [evaluate]
  simp [stackSem.inst,assign,set_word,word_exp,h,wordSem.word_op,word_add,show (i2w 1 : word α) = 1 from imm 1]

theorem subOne {x : word α} (h : get_var r s = some (Word x)) :
    Run s (sub_1_inst r) (set_var r (Word (x - 1)) s) := by
  refine done ?_ ?_
  · rfl
  unfold sub_1_inst
  rw [evaluate]
  simp [stackSem.inst,assign,set_word,word_exp,h,wordSem.word_op,show (i2w 1 : word α) = 1 from imm 1]

theorem arch (aw : arch_width) (ha : arch_width_bits aw = dimindex α) :
    arch_bytes aw = dimindex α / 8 ∧ arch_shift aw = word_shift (dimindex α) ∧
      misc.good_dimindex α := by
  unfold misc.good_dimindex
  rw [← ha]
  cases aw <;> decide

theorem bump {x : word α} {aw : arch_width} (h : get_var r s = some (Word x))
    (ha : arch_width_bits aw = dimindex α) :
    Run s (add_bytes_in_word_inst aw r) (set_var r (Word (x + bytes_in_word)) s) := by
  refine done ?_ ?_
  · rfl
  unfold add_bytes_in_word_inst
  rw [evaluate]
  simp [stackSem.inst,assign,set_word,word_exp,h,wordSem.word_op,word_add]
  have eb : (i2w (↑(arch_bytes aw)) : word α) = bytes_in_word :=
    (imm (arch_bytes aw)).trans (congrArg n2w (arch aw ha).1)
  rw [eb]

theorem constant {n : Nat} :
    Run s (const_inst r (Int.ofNat n)) (set_var r (Word (n2w n)) s) := by
  refine done ?_ ?_
  · rfl
  unfold const_inst
  rw [evaluate]
  simp only [stackSem.inst,assign,set_word,word_exp,imm,Option.map_some]

theorem readS {x : word_loc α} {n : store_name} (hs : s.use_store = true)
    (h : FLOOKUP s.store n = some x) : Run s (Get r n) (set_var r x s) := by
  refine done ?_ ?_
  · rfl
  rw [evaluate]
  simp [h, hs]

theorem writeS {x : word_loc α} {n : store_name} (hs : s.use_store = true)
    (h : get_var r s = some x) : Run s (Set n r) (set_store n x s) := by
  refine done ?_ ?_
  · rfl
  rw [evaluate]
  simp [h, hs]

theorem leftR {x : word α} {n : Nat} (h : get_var r s = some (Word x))
    (hn : n < dimindex α) :
    Run s (left_shift_inst r n) (set_var r (Word (word_lsl x n)) s) := by
  refine done ?_ ?_
  · rfl
  have hn' : (n2w n : word α).toNat = n :=
    Nat.mod_eq_of_lt (Nat.lt_trans hn (Nat.lt_two_pow_self))
  unfold left_shift_inst
  rw [evaluate]
  simp only [stackSem.inst,assign,set_word,word_exp,h,imm,w2n,hn',wordSem.word_sh,
    if_neg (show ¬(n ≠ 0 ∧ n ≥ dimindex α) by omega), Option.map_some]

theorem rightR {x : word α} {n : Nat} (h : get_var r s = some (Word x))
    (hn : n < dimindex α) :
    Run s (right_shift_inst r n) (set_var r (Word (word_lsr x n)) s) := by
  refine done ?_ ?_
  · rfl
  have hn' : (n2w n : word α).toNat = n :=
    Nat.mod_eq_of_lt (Nat.lt_trans hn (Nat.lt_two_pow_self))
  unfold right_shift_inst
  rw [evaluate]
  simp only [stackSem.inst,assign,set_word,word_exp,h,imm,w2n,hn',wordSem.word_sh,
    if_neg (show ¬(n ≠ 0 ∧ n ≥ dimindex α) by omega), Option.map_some]

theorem finish (h : Run s p t) (e : t = u) : Run s p u := e ▸ h

theorem lookUpd {A B : Type} (f : fmap A B) (x y : A) (v : B) :
    FLOOKUP (FUPDATE f (x,v)) y = if y = x then some v else FLOOKUP f y := rfl

theorem regVal {v : word_loc α} (h : get_var r s = some v) : FLOOKUP s.regs r = some v := h

theorem regDom {v : word_loc α} (h : get_var r s = some v) : IN r (FDOM s.regs) := by
  change (get_var r s).isSome = true
  rw [h]; rfl

theorem domVal {A B : Type} {f : fmap A B} {x : A} (h : IN x (FDOM f)) :
    ∃ v, FLOOKUP f x = some v := Option.isSome_iff_exists.mp h

theorem fmapExt {A B : Type} {f g : fmap A B} (h : ∀ k, FLOOKUP f k = FLOOKUP g k) : f = g := by
  cases f; cases g
  congr
  exact funext h

theorem putSame {A B : Type} {f : fmap A B} {x : A} {v : B} (h : FLOOKUP f x = some v) :
    FUPDATE f (x,v) = f := by
  apply fmapExt
  intro k
  rw [lookUpd]
  split
  · subst k; exact h.symm
  · rfl

theorem putPut {A B : Type} (f : fmap A B) (x : A) (u v : B) :
    FUPDATE (FUPDATE f (x,u)) (x,v) = FUPDATE f (x,v) := by
  apply fmapExt
  intro k
  simp only [lookUpd]
  split <;> rfl

theorem putSwap {A B : Type} (f : fmap A B) (x y : A) (u v : B) (h : y ≠ x) :
    FUPDATE (FUPDATE f (x,u)) (y,v) = FUPDATE (FUPDATE f (y,v)) (x,u) := by
  apply fmapExt
  intro k
  simp only [lookUpd]
  split <;> split <;> first | rfl | grind

theorem putReg {B : Type} (f : fmap Nat B) (x y : Nat) (u v : B) (h : y < x) :
    FUPDATE (FUPDATE f (x,u)) (y,v) = FUPDATE (FUPDATE f (y,v)) (x,u) :=
  putSwap _ _ _ _ _ (Nat.ne_of_lt h)

theorem putTemp {B : Type} (f : fmap store_name B) (x y : Nat) (u v : B) (h : y < x) (hx : x < 32) :
    FUPDATE (FUPDATE f (Temp (n2w x),u)) (Temp (n2w y),v) =
      FUPDATE (FUPDATE f (Temp (n2w y),v)) (Temp (n2w x),u) := by
  apply putSwap
  intro he
  have he' := congrArg BitVec.toNat (store_name.Temp.inj he)
  simp [n2w, Aux.dimindex_fin 5 (by decide)] at he'
  omega

end Aux.M20PartE
