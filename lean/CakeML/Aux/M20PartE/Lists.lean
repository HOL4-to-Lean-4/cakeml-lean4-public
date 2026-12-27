import CakeML.Aux.M20PartE.Frame
noncomputable section
namespace Aux.M20PartE
open Classical HOL stackSem stackLang asm stack_alloc backend_common
open wordSem (word_loc Word)
open word_gcFunctions
open data_to_word (config shift_length small_shift_length)
variable {α C F : Type} {s t u : state α C F} {p q : prog}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2048


def listCode (aw : arch_width) (p : prog) :=
  While NotEqual 7 (Imm 0) (list_Seq [load_inst 5 8,sub_1_inst 7,p,store_inst 5 8,add_bytes_in_word_inst aw 8])

def Copies (s : state α C F) (g : Bool) (aw : arch_width) (p : prog) (a l : word α)
    (h : Heap α) (a' : word α) (h' : Heap α) : Prop :=
  ∀ (t : state α C F), t.mdomain = s.mdomain → t.store = s.store → t.use_store = s.use_store →
    ∀ x, ∃ y, Run (frame t g h x (Word l) (Word a)) (listCode aw p)
      (frame t g h' y (Word (n2w 0)) (Word a'))

variable {aw : arch_width} {conf : config} {old a l a' : word α}
  {h h' h1 : Heap α} {g : Bool} {w : word_loc α}

theorem copyNil : Copies s g aw p a 0 h a h := by
  intro t _ _ _ x
  refine ⟨x, stop (cmpImm (n := 0) (x := Word (0 : word α)) (P := (0 : word α) ≠ 0)
    (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) rfl) (by simp)⟩

theorem copyCons (ha : arch_width_bits aw = dimindex α) (hl : l ≠ 0)
    (hd : s.mdomain a) (hm : Moved s g p (h.mem a) h w h1)
    (hc : Copies s g aw p (a + bytes_in_word) (l-1) {h1 with mem := UPDATE a w h1.mem} a' h') :
    Copies s g aw p a l h a' h' := by
  intro t hD hS hU x
  obtain ⟨y,hy,hb⟩ := hm t hD hS hU x (Word (l-1)) (Word a)
  subst w
  obtain ⟨z,hz⟩ := hc t hD hS hU y
  have da : t.mdomain a := hD.symm ▸ hd
  refine ⟨z,step (cmpImm (n := 0) (x := Word l) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) rfl) hl ?_ hz⟩
  simp only [list_Seq]
  refine seq (load (x := a) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) da) ?_
  refine seq (subOne (x := l) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  simp (disch := decide) only [set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
  refine seq hb ?_
  refine seq (save (x := a) (v := y.r5) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) da) ?_
  refine finish (bump (x := a) (by simp [get_var, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) ha) ?_
  simp (disch := decide) only [set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
  rfl

theorem subOneLength (hn : l ≠ 0) : w2n l = w2n (l-1) + 1 := by
  have h : l.toNat ≠ 0 := fun e => hn (BitVec.eq_of_toNat_eq e)
  have h2 : 1 < 2 ^ dimindex α := by have := l.isLt; omega
  have he : (1 : word α).toNat = 1 := Nat.mod_eq_of_lt h2
  unfold w2n
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), he]
  omega


theorem word_gc_moveListStep {i pa : word α} {m : word α → word_loc α}
    {dm : word α → Prop} (hn : l ≠ 0) :
    word_gc_move_list conf (a,l,i,pa,old,m,dm) =
      if l = 0 then (a,i,pa,m,True) else
      let (w,i1,pa1,m1,c1) := word_gc_move conf (m a,i,pa,old,m,dm)
      let (a2,i2,pa2,m2,c2) := word_gc_move_list conf
        (a + bytes_in_word,l-1,i1,pa1,old,UPDATE a w m1,dm)
      (a2,i2,pa2,m2,dm a ∧ c1 ∧ c2) := by
  simp only [word_gc_move_list]
  rw [subOneLength hn]
  rfl

theorem word_gc_moveCopies (b : Base s aw conf old)
    {i pa i2 pa2 : word α} {m m2 : word α → word_loc α}
    (hm : word_gc_move_list conf (a,l,i,pa,old,m,s.mdomain) =
      (a',i2,pa2,m2,True)) :
    Copies s false aw (word_gc_move_code aw conf) a l (heap i pa m) a' (heap i2 pa2 m2) := by
  generalize hlen : w2n l = n
  induction n using Nat.strongRecOn generalizing a l i pa m with
  | ind n ih =>
    by_cases hn : l = 0
    · subst l
      have he : word_gc_move_list conf (a,0,i,pa,old,m,s.mdomain) = (a,i,pa,m,True) := by rfl
      rw [he] at hm
      cases hm
      exact copyNil
    rw [word_gc_moveListStep hn,if_neg hn] at hm
    generalize h1 : word_gc_move _ _ = z at hm
    obtain ⟨w,i1,pa1,m1,c1⟩ := z
    dsimp only at hm
    generalize h2 : word_gc_move_list _ _ = z at hm
    obtain ⟨a3,i3,pa3,m3,c2⟩ := z
    simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at hm
    obtain ⟨rfl,rfl,rfl,rfl,hd,hc1,hc2⟩ := hm
    have := eq_true hc1
    have := eq_true hc2
    subst c1 c2
    exact copyCons b.params.width hn hd (word_gc_moveMoved b h1)
      (ih _ (by have := subOneLength hn; omega) h2 rfl)


theorem word_gen_gc_moveListStep {i pa ib pb : word α} {m : word α → word_loc α}
    {dm : word α → Prop} (hn : l ≠ 0) :
    word_gen_gc_move_list conf (a,l,i,pa,ib, pb, old,m,dm) =
      if l = 0 then (a,i,pa,ib, pb, m,True) else
      let (w,i1,pa1,ib1, pb1, m1,c1) := word_gen_gc_move conf (m a,i,pa,ib, pb, old,m,dm)
      let (a2,i2,pa2,ib2, pb2, m2,c2) := word_gen_gc_move_list conf
        (a + bytes_in_word,l-1,i1,pa1,ib1, pb1, old,UPDATE a w m1,dm)
      (a2,i2,pa2,ib2, pb2, m2,dm a ∧ c1 ∧ c2) := by
  simp only [word_gen_gc_move_list]
  rw [subOneLength hn]
  rfl

theorem word_gen_gc_moveCopies (b : Base s aw conf old)
    {i pa ib pb ib2 pb2 i2 pa2 : word α} {m m2 : word α → word_loc α}
    (hm : word_gen_gc_move_list conf (a,l,i,pa,ib, pb, old,m,s.mdomain) =
      (a',i2,pa2,ib2, pb2, m2,True)) :
    Copies s true aw (word_gen_gc_move_code aw conf) a l (heap i pa m ib pb) a' (heap i2 pa2 m2 ib2 pb2) := by
  generalize hlen : w2n l = n
  induction n using Nat.strongRecOn generalizing a l i pa ib pb m with
  | ind n ih =>
    by_cases hn : l = 0
    · subst l
      have he : word_gen_gc_move_list conf (a,0,i,pa,ib, pb, old,m,s.mdomain) = (a,i,pa,ib, pb, m,True) := by rfl
      rw [he] at hm
      cases hm
      exact copyNil
    rw [word_gen_gc_moveListStep hn,if_neg hn] at hm
    generalize h1 : word_gen_gc_move _ _ = z at hm
    obtain ⟨w,i1,pa1,ib1, pb1, m1,c1⟩ := z
    dsimp only at hm
    generalize h2 : word_gen_gc_move_list _ _ = z at hm
    obtain ⟨a3,i3,pa3,ib3,pb3,m3,c2⟩ := z
    simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at hm
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,hd,hc1,hc2⟩ := hm
    have := eq_true hc1
    have := eq_true hc2
    subst c1 c2
    exact copyCons b.params.width hn hd (word_gen_gc_moveMoved b h1)
      (ih _ (by have := subOneLength hn; omega) h2 rfl)


theorem word_gen_gc_partial_moveListStep {i pa gs rs : word α} {m : word α → word_loc α}
    {dm : word α → Prop} (hn : l ≠ 0) :
    word_gen_gc_partial_move_list conf (a,l,i,pa,old,m,dm, gs, rs) =
      if l = 0 then (a,i,pa,m,True) else
      let (w,i1,pa1,m1,c1) := word_gen_gc_partial_move conf (m a,i,pa,old,m,dm, gs, rs)
      let (a2,i2,pa2,m2,c2) := word_gen_gc_partial_move_list conf
        (a + bytes_in_word,l-1,i1,pa1,old,UPDATE a w m1,dm, gs, rs)
      (a2,i2,pa2,m2,dm a ∧ c1 ∧ c2) := by
  simp only [word_gen_gc_partial_move_list]
  rw [subOneLength hn]
  rfl

theorem word_gen_gc_partial_moveCopies (b : Base s aw conf old)
    {i pa gs rs i2 pa2 : word α} {m m2 : word α → word_loc α}
    (hg : FLOOKUP s.store (Temp (n2w 0)) = some (Word gs))
    (hr : FLOOKUP s.store (Temp (n2w 1)) = some (Word rs))
    (hm : word_gen_gc_partial_move_list conf (a,l,i,pa,old,m,s.mdomain, gs, rs) =
      (a',i2,pa2,m2,True)) :
    Copies s false aw (word_gen_gc_partial_move_code aw conf) a l (heap i pa m) a' (heap i2 pa2 m2) := by
  generalize hlen : w2n l = n
  induction n using Nat.strongRecOn generalizing a l i pa m with
  | ind n ih =>
    by_cases hn : l = 0
    · subst l
      have he : word_gen_gc_partial_move_list conf (a,0,i,pa,old,m,s.mdomain, gs, rs) = (a,i,pa,m,True) := by rfl
      rw [he] at hm
      cases hm
      exact copyNil
    rw [word_gen_gc_partial_moveListStep hn,if_neg hn] at hm
    generalize h1 : word_gen_gc_partial_move _ _ = z at hm
    obtain ⟨w,i1,pa1,m1,c1⟩ := z
    dsimp only at hm
    generalize h2 : word_gen_gc_partial_move_list _ _ = z at hm
    obtain ⟨a3,i3,pa3,m3,c2⟩ := z
    simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at hm
    obtain ⟨rfl,rfl,rfl,rfl,hd,hc1,hc2⟩ := hm
    have := eq_true hc1
    have := eq_true hc2
    subst c1 c2
    exact copyCons b.params.width hn hd (word_gen_gc_partial_moveMoved b hg hr h1)
      (ih _ (by have := subOneLength hn; omega) h2 rfl)

end Aux.M20PartE
