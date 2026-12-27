import CakeML.Aux.M20PartF.Basic

noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
namespace Aux.M20PartF

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
open wordSem (Word Loc word_loc)
variable {α β γ : Type}

theorem i2w_nat (n : Nat) : (i2w (Int.ofNat n) : word α) = n2w n := by
  rw [i2w,if_neg (show ¬Int.ofNat n < 0 from Int.not_lt.mpr (Int.natCast_nonneg _)),num_nat]

theorem lookup_update {X Y : Type} (f : fmap X Y) (i j : X) (x : Y) :
    FLOOKUP (FUPDATE f (i,x)) j = if j = i then some x else FLOOKUP f j := rfl

theorem put_twice {X Y : Type} (m : fmap X Y) (k : X) (u v : Y) :
    FUPDATE (FUPDATE m (k,u)) (k,v) = FUPDATE m (k,v) := by
  apply Aux.fmap_ext
  intro i
  by_cases h : i = k <;> simp [FUPDATE,h]

theorem put_comm {X Y : Type} (m : fmap X Y) {i j : X} (u v : Y) (h : i ≠ j) :
    FUPDATE (FUPDATE m (i,u)) (j,v) = FUPDATE (FUPDATE m (j,v)) (i,u) := by
  apply Aux.fmap_ext
  intro k
  by_cases e : k = i
  · simp [FUPDATE,e,h]
  · simp [FUPDATE,e]

theorem trigger (aw : asm.arch_width) (e b : Nat) (gs : List Nat) (s : state α β γ)
    (ib endh w : word α) (hu : s.use_store = true) (hd : ALL_DISTINCT [1,4,7,b,e])
    (hb : FLOOKUP s.regs b = some (Word ib)) (he : FLOOKUP s.regs e = some (Word endh))
    (hw : FLOOKUP s.store AllocSize = some (Word w))
    (hg : (i2w (data_to_word.get_gen_size aw gs) : word α) = word_gcFunctions.word_gen_size gs)
    (hm : byte_aligned w = (w &&& (n2w (asm.arch_bytes aw - 1)) = n2w 0)) :
    ∃ r7 r1 r4, evaluate (SetNewTrigger aw e b gs,s) =
      (none, {s with
        regs := FUPDATE (FUPDATE (FUPDATE s.regs (1,r1)) (7,r7)) (4,r4),
        store := FUPDATE s.store (TriggerGC, Word (ib + word_gcFunctions.new_trig (endh-ib) w gs))}) := by
  simp [ALL_DISTINCT] at hd
  obtain ⟨⟨a1,a2⟩,⟨a3,a4⟩,⟨a5,a6⟩,_⟩ := hd
  simp [Ne.symm a1,Ne.symm a2,Ne.symm a3,Ne.symm a4,Ne.symm a5,Ne.symm a6,
    SetNewTrigger,list_Seq,const_inst,move,sub_inst,add_inst,evaluate,fix_clock,
    inst,assign,word_exp,get_var,set_var,set_word,set_store,get_var_imm,lookup_update,
    hu,hw,he,hb,hg,i2w_nat,wordSem.word_op,wordSem.word_cmp,Option.map_some,
    List.map_cons,List.map_nil,List.all_cons,List.all_nil,Option.isSome_some,
    List.filterMap_cons,List.filterMap_nil,id_eq,List.foldr_cons,List.foldr_nil,
    Nat.min_self, Bool.true_and, ↓reduceIte,not_true_eq_false]
  have hm' : (w &&& i2w (↑(asm.arch_bytes aw - 1) : Int) = n2w 0) = byte_aligned w := by
    rw [hm]
    change (w &&& i2w (Int.ofNat _) = _) = _
    rw [i2w_nat]
  have back (a : word α) : n2w (w2n a) = a := by simp [n2w,w2n]
  have back' : ib + (endh - ib) = endh := by rw [BitVec.add_comm,BitVec.sub_add_cancel]
  simp only [hm', word_lo, word_gcFunctions.new_trig, put_twice,
    put_comm (i := 4) (j := 7) _ _ _ (by decide),
    put_comm (i := 4) (j := 1) _ _ _ (by decide),
    put_comm (i := 7) (j := 1) _ _ _ (by decide), word_add]
  by_cases h : w2n (word_gcFunctions.word_gen_size gs : word α) < w2n w
  · rw [if_pos h, if_neg (Nat.not_le.mpr h)]
    split
    · simp only [back,back']
      exact ⟨_,_,_,rfl⟩
    · split
      · rw [BitVec.add_comm w ib]
        exact ⟨_,_,_,rfl⟩
      · simp only [back,back']
        exact ⟨_,_,_,rfl⟩
  · rw [if_neg h, if_pos (Nat.le_of_not_lt h)]
    split
    · rename_i hlt
      rw [Nat.min_eq_left (Nat.le_of_lt hlt),back,back']
      exact ⟨_,_,_,rfl⟩
    · rename_i hlt
      rw [Nat.min_eq_right (Nat.le_of_not_lt hlt),back,BitVec.add_comm ib]
      exact ⟨_,_,_,rfl⟩
end Aux.M20PartF
