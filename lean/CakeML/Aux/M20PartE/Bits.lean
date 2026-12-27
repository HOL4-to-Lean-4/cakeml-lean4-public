import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackAlloc
import CakeML.Prelude.M16Library

noncomputable section
namespace Aux.M20PartE
open Classical HOL stackSem wordSem word_gcFunctions

variable {α β : Type}

theorem bools (bs : List Bool) :
    (bs.map (fun b => b = true)).map (fun p => decide p) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [ih]

theorem filterLen {bs : List Bool} {s t r : List α}
    (h : filter_bitmap bs s = some (t,r)) : s.length = bs.length + r.length := by
  induction bs generalizing s t with
  | nil => simp [filter_bitmap] at h; simp [h]
  | cons b bs ih =>
    cases s with
    | nil => cases b <;> simp [filter_bitmap] at h
    | cons x xs =>
      cases b <;> simp [filter_bitmap] at h
      · have := ih h
        simp only [List.length_cons]; omega
      · obtain ⟨u,hu,_⟩ := h
        have := ih hu
        simp only [List.length_cons]; omega

theorem mapLen {bs : List Bool} {s t r q a : List α}
    (h : map_bitmap bs t s = some (a,q,r)) : a.length = bs.length ∧ s.length = bs.length + r.length := by
  induction bs generalizing s t a with
  | nil => simp [map_bitmap] at h; simp [← h.1, h.2.2]
  | cons b bs ih =>
    cases s with
    | nil => cases b <;> cases t <;> simp [map_bitmap] at h
    | cons x xs =>
      cases b <;> cases t <;> simp [map_bitmap] at h
      all_goals
        obtain ⟨u,v,w,hu,he⟩ := h
        obtain ⟨rfl,rfl,rfl⟩ := he
        obtain ⟨_,_⟩ := ih hu
        simp only [List.length_cons]; omega

theorem filterCat (a b : List Bool) (s : List α) :
    filter_bitmap (a ++ b) s = (filter_bitmap a s).bind fun p =>
      (filter_bitmap b p.2).map fun q => (p.1 ++ q.1,q.2) := by
  induction a generalizing s with
  | nil => simp [filter_bitmap]
  | cons x a ih =>
    cases x <;> cases s <;> simp [filter_bitmap, ih, Option.bind_map, Function.comp_def]

theorem mapCat {bs : List Bool} {s t r u : List α}
    (hf : filter_bitmap bs s = some (t,r)) (hl : u.length = t.length) :
    ∃ hd, map_bitmap bs u s = some (hd,[],r) ∧
      ∀ (bs' : List Bool) (v : List α), map_bitmap (bs ++ bs') (u ++ v) s =
        (map_bitmap bs' v r).map fun p => (hd ++ p.1,p.2) := by
  induction bs generalizing s t u with
  | nil =>
    simp [filter_bitmap] at hf
    obtain ⟨rfl,rfl⟩ := hf
    simp at hl
    subst u
    exact ⟨[],rfl,by simp⟩
  | cons b bs ih =>
    cases s with
    | nil => cases b <;> simp [filter_bitmap] at hf
    | cons x xs =>
      cases b
      · obtain ⟨hd,h1,h2⟩ := ih (s := xs) hf hl
        exact ⟨x::hd, by simp [map_bitmap,h1], by simp [map_bitmap,h2,Function.comp_def]⟩
      · simp [filter_bitmap] at hf
        obtain ⟨a,ha,rfl⟩ := hf
        cases u with
        | nil => simp at hl
        | cons y ys =>
          obtain ⟨hd,h1,h2⟩ := ih ha (Nat.succ.inj hl)
          exact ⟨y::hd, by simp [map_bitmap,h1], by simp [map_bitmap,h2,Function.comp_def]⟩

theorem encFuel (bm : List (word α)) (s : List (word_loc β)) (n k : Nat)
    (hn : s.length < n) (hk : s.length < k) :
    enc_stack_fuel n s bm = enc_stack_fuel k s bm := by
  induction n generalizing k s with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases s with
      | nil => rfl
      | cons w ws =>
        cases w with
        | Loc => rfl
        | Word w =>
          simp only [enc_stack_fuel]
          split
          · rfl
          split
          · rfl
          split
          · rfl
          next h =>
            have := filterLen h
            simp only [List.length_cons] at hn hk
            rw [ih _ k (by omega) (by omega)]

theorem decFuel (bm : List (word α)) (t s : List (word_loc β)) (n k : Nat)
    (hn : s.length < n) (hk : s.length < k) :
    dec_stack_fuel n bm t s = dec_stack_fuel k bm t s := by
  induction n generalizing k s t with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases s with
      | nil => rfl
      | cons w ws =>
        cases w with
        | Loc => rfl
        | Word w =>
          simp only [dec_stack_fuel]
          split
          · rfl
          split
          · rfl
          split
          · rfl
          next h =>
            have := (mapLen h).2
            simp only [List.length_cons] at hn hk
            rw [ih _ _ k (by omega) (by omega)]


theorem refStep (k : Nat) (conf : data_to_word.config) (pb i pa old : word α)
    (m : word α → word_loc α) (dm : word α → Prop) (c : Prop) (gs rs re : word α) :
    word_gen_gc_partial_move_ref_list (k+1) conf (pb,i,pa,old,m,dm,c,gs,rs,re) =
      if pb = re then (i,pa,m,c) else
      let r := word_gen_gc_partial_move_list conf
        (pb + bytes_in_word, decode_length conf (theWord (m pb)),i,pa,old,m,dm,gs,rs)
      word_gen_gc_partial_move_ref_list k conf
        (r.1,r.2.1,r.2.2.1,old,r.2.2.2.1,dm,(c ∧ dm pb ∧ isWord (m pb)) ∧ r.2.2.2.2,gs,rs,re) := by
  rfl


theorem refZero (conf : data_to_word.config) (pb i pa old : word α)
    (m : word α → word_loc α) (dm : word α → Prop) (c : Prop) (gs rs re : word α) :
    word_gen_gc_partial_move_ref_list 0 conf (pb,i,pa,old,m,dm,c,gs,rs,re) =
      if pb = re then (i,pa,m,c) else (i,pa,m,False) := by rfl

theorem minusOne (x y : word α) : word_add (word_mul (word_2comp (n2w 1)) x) y = y - x := by
  change -(1#(dimindex α)) * x + y = y - x
  rw [BitVec.neg_mul, BitVec.one_mul, BitVec.add_comm, BitVec.sub_eq_add_neg]

theorem minusRight (x y : word α) : word_add y (word_mul (word_2comp (n2w 1)) x) = y - x := by
  exact (BitVec.add_comm ..).trans (minusOne x y)


theorem genSucc {A : Type} (f : Nat → A) (n : Nat) :
    GENLIST f (n+1) = f 0 :: GENLIST (fun i => f (1+i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [GENLIST, ih, GENLIST.eq_2, Nat.add_comm 1 n]
    rfl

theorem genCongr {A : Type} (f g : Nat → A) (n : Nat)
    (h : ∀ i, i < n → f i = g i) : GENLIST f n = GENLIST g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [GENLIST, GENLIST.eq_2, h n (by omega), ih (fun i hi => h i (by omega))]

theorem genMap {A B : Type} (f : Nat → A) (g : A → B) (n : Nat) :
    GENLIST (fun i => g (f i)) n = (GENLIST f n).map g := by
  induction n with
  | zero => rfl
  | succ n ih => 
    rw [GENLIST.eq_2, GENLIST.eq_2, ih]
    generalize GENLIST f n = l
    induction l with
    | nil => rfl
    | cons a as ihl => simp [SNOC, ihl]

theorem bitStep (w : word α) (h : 1 < bit_length w) (hb : bit_length w ≤ dimindex α)
    (hs : bit_length w - 1 = bit_length (word_lsr w 1)) :
    GENLIST (fcp_index w) (bit_length w - 1) =
      fcp_index w 0 :: GENLIST (fcp_index (word_lsr w 1)) (bit_length (word_lsr w 1) - 1) := by
  rw [show bit_length w - 1 = (bit_length (word_lsr w 1) - 1) + 1 by omega, genSucc]
  congr 1
  apply genCongr
  intro i hi
  simp only [fcp_index, if_pos (show 1+i < dimindex α by omega), if_pos (show i < dimindex α by omega),
    word_lsr, BitVec.getLsbD_ushiftRight]

theorem nextDrop (w : word α) (bs : List (word β)) (v : word β) (vs : List (word β))
    (hw : w ≠ 0) (hl : bs.length < dimword α - 1)
    (hd : bs.drop (w2n (w-1)) = v :: vs) :
    full_read_bitmap bs (Word (w+1)) = read_bitmap vs := by
  have hw' : w.toNat ≠ 0 := fun e => hw (BitVec.eq_of_toNat_eq e)
  have hn : 1 < 2 ^ dimindex α := by unfold dimword at hl; omega
  have one : (1 : word α).toNat = 1 := Nat.mod_eq_of_lt hn
  have he : (w-1).toNat = w.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by exact BitVec.le_def.mpr (by omega)), one]
  have hlen := congrArg List.length hd
  simp only [List.length_drop, List.length_cons, w2n, he] at hlen
  unfold dimword at hl
  have hw1 : w + 1 ≠ 0 := by
    intro e
    have hh := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, one, Nat.mod_eq_of_lt (by omega)] at hh
    change w.toNat + 1 = 0 at hh
    omega
  have hv := congrArg List.tail hd
  simp only [List.tail_drop, List.tail_cons, w2n, he, Nat.sub_add_cancel (by omega : 1 ≤ w.toNat)] at hv
  simp only [full_read_bitmap, if_neg hw1, BitVec.add_sub_cancel, w2n, hv]

theorem addSub (a b : word α) : a + (b - a) = b := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]


theorem encStep (bm : List (word α)) (s : List (word_loc β)) (w : word β)
    (hw : w ≠ 0) :
    stackSem.enc_stack bm (Word w :: s) = (full_read_bitmap bm (Word w)).bind fun bs =>
      (filter_bitmap bs s).bind fun p => (stackSem.enc_stack bm p.2).map (p.1 ++ ·) := by
  rw [stackSem.enc_stack, stackSem.enc_stack_fuel, if_neg hw]
  cases h : full_read_bitmap bm (Word w) with
  | none => rfl
  | some bs =>
    dsimp only [Option.bind_some]
    cases hf : filter_bitmap bs s with
    | none => rfl
    | some p =>
      obtain ⟨t,r⟩ := p
      have := filterLen hf
      dsimp only [Option.bind_some, stackSem.enc_stack, List.length_cons]
      rw [encFuel bm r (s.length + 1) (r.length + 1) (by omega) (by omega)]

theorem decStep (bm : List (word α)) (t s : List (word_loc β)) (w : word β)
    (hw : w ≠ 0) :
    stackSem.dec_stack bm t (Word w :: s) = (full_read_bitmap bm (Word w)).bind fun bs =>
      (map_bitmap bs t s).bind fun p => (stackSem.dec_stack bm p.2.1 p.2.2).map (fun r => Word w :: p.1 ++ r) := by
  rw [stackSem.dec_stack, stackSem.dec_stack_fuel, if_neg hw]
  cases h : full_read_bitmap bm (Word w) with
  | none => rfl
  | some bs =>
    dsimp only [Option.bind_some]
    cases hm : map_bitmap bs t s with
    | none => rfl
    | some p =>
      obtain ⟨a,u,r⟩ := p
      have := (mapLen hm).2
      dsimp only [Option.bind_some, stackSem.dec_stack, List.length_cons]
      rw [decFuel bm u r (s.length + 1) (r.length + 1) (by omega) (by omega)]

theorem decMap {bs : List Bool} {s t r u : List α}
    (hf : filter_bitmap bs s = some (t,r)) (hl : u.length = t.length) :
    ∃ hd, map_bitmap bs u s = some (hd,[],r) ∧
      ∀ v, map_bitmap bs (u ++ v) s = some (hd,v,r) := by
  obtain ⟨hd,h1,h2⟩ := mapCat hf hl
  exact ⟨hd,h1,fun v => by simpa [map_bitmap] using h2 [] v⟩

theorem readStep (y : word α) (ys : List (word α)) (h : word_msb y → bit_length y = dimindex α) :
    read_bitmap (y :: ys) =
      let bs := (GENLIST (fcp_index y) (bit_length y - 1)).map fun p => decide p
      if word_msb y then (read_bitmap ys).map (bs ++ ·) else some bs := by
  have conv (n : Nat) : GENLIST (fun i => if fcp_index y i then true else false) n =
      (GENLIST (fcp_index y) n).map (fun p => decide p) := by
    rw [← genMap]
    apply genCongr
    intro i _
    simp
  rw [read_bitmap]
  by_cases hy : word_msb y <;> simp only [hy, conv, if_true, if_false, h]

end Aux.M20PartE
