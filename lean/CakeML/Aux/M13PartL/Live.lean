import CakeML.Aux.M13PartL.Frames

/-! The live bitmap written by `wLive`: reading back a written bitmap, and the frame condition. -/

open Classical
noncomputable section
namespace Aux.M13PartL
open HOL

/-! ### Reading back a bitmap -/

theorem btw_testBit : ∀ (ys : List Bool) (i : Nat),
    (word_to_stack.bits_to_word ys).testBit i = ys[i]?.getD false
  | [], i => by simp [word_to_stack.bits_to_word]
  | b :: ys, 0 => by
    cases b <;> simp only [word_to_stack.bits_to_word, Nat.testBit_zero, List.getElem?_cons_zero,
      Option.getD_some, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
  | b :: ys, i+1 => by
    have := btw_testBit ys i
    cases b <;> simp only [word_to_stack.bits_to_word, Nat.testBit_succ, List.getElem?_cons_succ]
    · rw [show 2 * word_to_stack.bits_to_word ys / 2 = word_to_stack.bits_to_word ys by omega, this]
    · rw [show (2 * word_to_stack.bits_to_word ys + 1) / 2 = word_to_stack.bits_to_word ys by omega, this]

theorem btw_lt : ∀ ys : List Bool, word_to_stack.bits_to_word ys < 2 ^ ys.length
  | [] => by simp [word_to_stack.bits_to_word]
  | b :: ys => by
    have := btw_lt ys
    rw [List.length_cons, Nat.pow_succ]
    cases b <;> simp only [word_to_stack.bits_to_word] <;> omega

section
variable {α : Type}

theorem btw_toNat (ys : List Bool) (h : ys.length ≤ dimindex α) :
    (n2w (word_to_stack.bits_to_word ys) : word α).toNat = word_to_stack.bits_to_word ys := by
  show _ % 2 ^ dimindex α = _
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (btw_lt ys) (Nat.pow_le_pow_right (by decide) h))

theorem btw_index (ys : List Bool) (h : ys.length ≤ dimindex α) (i : Nat) (hi : i < dimindex α) :
    fcp_index (n2w (word_to_stack.bits_to_word ys) : word α) i ↔ ys[i]? = some true := by
  unfold fcp_index
  rw [if_pos hi, BitVec.getLsbD, btw_toNat ys h, btw_testBit]
  cases ys[i]? with
  | none => simp
  | some b => simp

theorem genlist_index (bs ex : List Bool) (h : (bs ++ ex).length ≤ dimindex α) (n : Nat) (hn : n = bs.length)
    (hd : n ≤ dimindex α) :
    GENLIST (fun i => if fcp_index (n2w (word_to_stack.bits_to_word (bs ++ ex)) : word α) i then true else false) n =
      bs := by
  subst hn
  rw [Aux.GENLIST_eq]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_map, List.getElem_range]
  by_cases hb : bs[i] = true
  · rw [if_pos ((btw_index _ h i (by omega)).2 (by
      rw [List.getElem?_append_left h2, List.getElem?_eq_getElem h2, hb])), hb]
  · rw [if_neg (fun hc => hb (by
      have := (btw_index _ h i (by omega)).1 hc
      rw [List.getElem?_append_left h2, List.getElem?_eq_getElem h2] at this
      exact Option.some.inj this))]
    exact (Bool.eq_false_iff.2 hb).symm

theorem read_go (hd : 2 ≤ dimindex α) (rest : List (word α)) :
    ∀ (fuel : Nat) (bs : List Bool), bs.length < fuel →
      stackSem.read_bitmap
        ((word_to_stack.word_list.go (dimindex α - 1) fuel (bs ++ [true])).map (n2w (α := α)) ++ rest) = some bs := by
  intro fuel
  induction fuel with
  | zero => intro bs h; omega
  | succ fuel ih =>
    intro bs h
    rw [word_to_stack.word_list.go, if_neg (by omega)]
    by_cases hl : (bs ++ [true]).length ≤ dimindex α - 1
    · rw [if_pos (.inl hl)]
      have hl' : bs.length + 1 ≤ dimindex α - 1 := by simpa using hl
      have hle : (bs ++ [true]).length ≤ dimindex α := by omega
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      have hm : ¬ word_msb (n2w (word_to_stack.bits_to_word (bs ++ [true])) : word α) := by
        unfold word_msb
        rw [btw_index _ hle _ (by omega), List.getElem?_eq_none hl]
        simp
      have htb : (word_to_stack.bits_to_word (bs ++ [true])).testBit bs.length = true := by
        rw [btw_testBit]; simp
      have hge := Nat.ge_two_pow_of_testBit htb
      have hlt := btw_lt (bs ++ [true])
      rw [List.length_append, List.length_singleton] at hlt
      have hpos : 0 < 2 ^ bs.length := Nat.pow_pos (by decide)
      have hbl : stackSem.bit_length (n2w (word_to_stack.bits_to_word (bs ++ [true])) : word α) =
          bs.length + 1 := by
        unfold stackSem.bit_length
        rw [if_neg]
        · show Nat.log2 (n2w (word_to_stack.bits_to_word (bs ++ [true])) : word α).toNat + 1 = _
          rw [btw_toNat _ hle, (Nat.log2_eq_iff (by omega)).2 ⟨hge, hlt⟩]
        · intro he
          have := congrArg BitVec.toNat he
          rw [btw_toNat _ hle] at this
          simp at this
          omega
      rw [stackSem.read_bitmap, if_neg hm, hbl, genlist_index bs [true] hle _ (by omega) (by omega)]
    · rw [if_neg (by omega)]
      have hl' : dimindex α - 1 ≤ bs.length := by
        simp only [List.length_append, List.length_singleton] at hl; omega
      have htl : (bs.take (dimindex α - 1)).length = dimindex α - 1 := by
        rw [List.length_take]; omega
      have hle : (bs.take (dimindex α - 1) ++ [true]).length ≤ dimindex α := by
        rw [List.length_append, htl, List.length_singleton]; omega
      rw [List.take_append_of_le_length hl', List.drop_append_of_le_length hl']
      simp only [List.map_cons, List.cons_append]
      have hm : word_msb (n2w (word_to_stack.bits_to_word (bs.take (dimindex α - 1) ++ [true])) : word α) := by
        unfold word_msb
        rw [btw_index _ hle _ (by omega), List.getElem?_append_right (by omega), htl]
        simp
      rw [stackSem.read_bitmap, if_pos hm, genlist_index _ _ hle _ htl.symm (by omega),
        show fuel + 1 - 1 = fuel from rfl, ih _ (by rw [List.length_drop]; omega)]
      simp

theorem read_word_list (hd : 2 ≤ dimindex α) (rest : List (word α)) (bs : List Bool) :
    stackSem.read_bitmap
      ((word_to_stack.word_list (bs ++ [true]) (dimindex α - 1)).map (n2w (α := α)) ++ rest) = some bs := by
  unfold word_to_stack.word_list
  exact read_go hd rest _ bs (by simp; omega)
end

theorem full_read {α β : Type} (bm : List (word α)) (n : Nat) (bits : List Bool)
    (h : stackSem.read_bitmap (bm.drop n) = some bits) (hn : n + 1 < dimword β) :
    stackSem.full_read_bitmap bm (wordSem.Word (i2w (Int.ofNat (n + 1)) : word β)) = some bits := by
  have hw : (i2w (Int.ofNat (n + 1)) : word β) = BitVec.ofNat (dimindex β) (n + 1) := by
    unfold i2w
    rw [if_neg (by simp only [Int.ofNat_eq_natCast]; omega)]
    have hnum : ∀ m : Nat, Num (Int.ofNat m) = m := by
      intro m
      have := Classical.epsilon_spec (p := fun n : Nat =>
        if 0 ≤ (Int.ofNat m) then (Int.ofNat m) = (n : Int) else (Int.ofNat m) = -(n : Int))
        ⟨m, by
          dsimp only
          split
          · rfl
          · rename_i hc; exact absurd (Int.natCast_nonneg m) hc⟩
      split at this
      · exact (Int.ofNat.inj this).symm
      · rename_i hc; exact absurd (Int.natCast_nonneg m) hc
    rw [hnum]
  have h1 : (BitVec.ofNat (dimindex β) (n + 1)).toNat = n + 1 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  have h2 : BitVec.ofNat (dimindex β) (n + 1) - 1 = BitVec.ofNat (dimindex β) n := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  unfold stackSem.full_read_bitmap
  dsimp only
  rw [hw, if_neg (by
    intro he
    have := congrArg BitVec.toNat he
    rw [h1] at this
    simp at this), h2]
  show stackSem.read_bitmap (bm.drop (BitVec.ofNat (dimindex β) n).toNat) = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ dimindex β by unfold dimword at hn; omega), h]

/-! ### The bits of the live set -/

theorem write_bitmap_bits (d : Nat) (live : num_set) (k f' : Nat) :
    ∃ bits : List Bool, word_to_stack.write_bitmap d live k f' = word_to_stack.word_list (bits ++ [true]) (d - 1) ∧
      bits.length = f' ∧
      ∀ i, i < f' → (bits[i]? = some true ↔ ∃ y, sptree.domain live y ∧ i = f' - 1 - (y / 2 - k)) ∧
        (bits[i]? = some true ∨ bits[i]? = some false) := by
  refine ⟨_, rfl, by rw [Aux.GENLIST_eq]; simp, ?_⟩
  intro i hi
  have hg : ∀ g : Nat → Bool, (GENLIST g f')[i]? = some (g i) := by
    intro g; rw [Aux.GENLIST_eq]; simp [hi]
  rw [hg]
  have key : i ∈ (sptree.toAList live).map (fun p => f' - 1 - (p.1 / 2 - k)) ↔
      ∃ y, sptree.domain live y ∧ i = f' - 1 - (y / 2 - k) := by
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨y, u⟩, h, rfl⟩
      exact ⟨y, (Aux.domain_iff _ _).2 ⟨u, (Aux.M12PartC.mem_toAList _ _ _).1 h⟩, rfl⟩
    · rintro ⟨y, h, rfl⟩
      obtain ⟨u, h⟩ := (Aux.domain_iff _ _).1 h
      exact ⟨(y, u), (Aux.M12PartC.mem_toAList _ _ _).2 h, rfl⟩
  rw [← key]
  split
  · rename_i h
    exact ⟨⟨fun _ => h, fun _ => rfl⟩, .inl rfl⟩
  · rename_i h
    exact ⟨⟨fun e => by simp at e, fun e => (h e).elim⟩, .inr rfl⟩

/-! ### Index lists and filters -/

theorem lv_ixl_get {α : Type} (n : Nat) : ∀ (xs : List α) (i : Nat),
    (ixl xs n)[i]? = xs[i]?.map (fun v => (n + xs.length - 1 - i, v))
  | [], i => by simp [ixl]
  | x :: xs, 0 => by simp [ixl]
  | x :: xs, i+1 => by
    simp only [ixl, List.getElem?_cons_succ, lv_ixl_get n xs i, List.length_cons]
    congr 1
    funext v
    congr 1
    omega

theorem lv_ixl_lt {α : Type} (n : Nat) (xs : List α) : ∀ p ∈ ixl xs n, p.1 < n + xs.length := by
  induction xs with
  | nil => intro p hp; cases hp
  | cons x xs ih =>
    intro p hp
    rw [List.length_cons]
    rcases List.mem_cons.1 hp with rfl | hp
    · dsimp only; omega
    · have := ih p hp; omega

theorem lv_ixl_pw {α : Type} (n : Nat) (xs : List α) : (ixl xs n).Pairwise (fun x y => x.1 > y.1) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact List.pairwise_cons.2 ⟨fun p hp => lv_ixl_lt n xs p hp, ih⟩

theorem lv_fb {α : Type} : ∀ (bits : List Bool) (xs : List α), bits.length = xs.length →
    ∃ q, stackSem.filter_bitmap bits xs = some (q, []) ∧ q.Sublist xs ∧
      ∀ a, a ∈ q ↔ ∃ i : Nat, bits[i]? = some true ∧ xs[i]? = some a
  | [], [], _ => ⟨[], rfl, List.Sublist.refl _, by simp⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | b :: bits, x :: xs, h => by
    obtain ⟨q, h1, h2, h3⟩ := lv_fb bits xs (by simpa using h)
    cases b with
    | false =>
      refine ⟨q, h1, h2.cons _, fun a => ?_⟩
      rw [h3]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i+1, by simpa using hi⟩
      · rintro ⟨i, hi⟩
        cases i with
        | zero => simp at hi
        | succ i => exact ⟨i, by simpa using hi⟩
    | true =>
      refine ⟨x :: q, by simp [stackSem.filter_bitmap, h1], h2.cons₂ _, fun a => ?_⟩
      rw [List.mem_cons, h3]
      constructor
      · rintro (rfl | ⟨i, hi⟩)
        · exact ⟨0, by simp⟩
        · exact ⟨i+1, by simpa using hi⟩
      · rintro ⟨i, hi⟩
        cases i with
        | zero => left; simpa using hi.2.symm
        | succ i => right; exact ⟨i, by simpa using hi⟩

/-! ### The frame condition -/

theorem cut_inv {α β γ : Type} {ns : num_map β × num_map γ} {env : num_map α}
    {envs : num_map α × num_map α}
    (h1 : wordSem.cut_names ns.1 env = some envs.1) (h2 : wordSem.cut_names ns.2 env = some envs.2) :
    (∀ x v, sptree.lookup x envs.1 = some v ↔ sptree.domain ns.1 x ∧ sptree.lookup x env = some v) ∧
    (∀ x v, sptree.lookup x envs.2 = some v ↔ sptree.domain ns.2 x ∧ sptree.lookup x env = some v) ∧
    (∀ x, sptree.domain ns.2 x → ∃ v, sptree.lookup x env = some v) := by
  have key : ∀ {δ : Type} (n : num_map δ) (e : num_map α), wordSem.cut_names n env = some e →
      (∀ x v, sptree.lookup x e = some v ↔ sptree.domain n x ∧ sptree.lookup x env = some v) ∧
      (∀ x, sptree.domain n x → ∃ v, sptree.lookup x env = some v) := by
    intro δ n e h
    unfold wordSem.cut_names at h
    split at h
    · rename_i hs
      cases h
      refine ⟨?_, fun x hx => (Aux.domain_iff _ _).1 (hs x hx)⟩
      intro x v
      rw [Aux.lookup_inter, Aux.domain_iff]
      cases sptree.lookup x n <;> simp
    · cases h
  exact ⟨(key _ _ h1).1, (key _ _ h2).1, (key _ _ h2).2⟩

theorem live_frame {α β γ : Type} (k f' : Nat) (ns : num_map β × num_map γ)
    (env : num_map (wordSem.word_loc α)) (envs : num_map (wordSem.word_loc α) × num_map (wordSem.word_loc α))
    (h1 : wordSem.cut_names ns.1 env = some envs.1) (h2 : wordSem.cut_names ns.2 env = some envs.2)
    (hk1 : ∀ x, sptree.domain ns.1 x → k ≤ x / 2) (hk2 : ∀ x, sptree.domain ns.2 x → k ≤ x / 2)
    (frame : List (wordSem.word_loc α)) (hf : frame.length = f')
    (henv : ∀ x v, sptree.lookup x env = some v → x % 2 = 0 ∧ (k ≤ x / 2 →
      x / 2 < k + f' ∧ frame[f' - 1 - (x / 2 - k)]? = some v))
    (n : Option Nat) (hn : n.getD (f' + 1) = f' + 1)
    (bits : List Bool) (hbl : bits.length = f')
    (hb : ∀ i, i < f' → (bits[i]? = some true ↔ ∃ y, sptree.domain ns.2 y ∧ i = f' - 1 - (y / 2 - k)) ∧
        (bits[i]? = some true ∨ bits[i]? = some false)) :
    fOK k n (sptree.toAList envs.1) (wordSem.env_to_list envs.2 (fun _ n => n)).1 bits frame := by
  obtain ⟨c1, c2, c3⟩ := cut_inv h1 h2
  refine ⟨?_, ?_, by rw [hf]; exact hn⟩
  · rintro x v ⟨hx, hx'⟩
    rw [Aux.M12PartC.alookup_toAList, c1] at hx
    rw [Aux.M12PartC.e2l_lookup] at hx'
    obtain ⟨he, hx2⟩ := henv x v hx.2
    have hkx := hk1 x hx.1
    obtain ⟨hlt, hfr⟩ := hx2 hkx
    refine ⟨by omega, ?_, ?_⟩
    · rw [Aux.oEL_eq, hbl, show k + f' - (x / 2 + 1) = f' - 1 - (x / 2 - k) by omega]
      obtain ⟨b1, b2⟩ := hb (f' - 1 - (x / 2 - k)) (by omega)
      rcases b2 with b2 | b2
      · exfalso
        obtain ⟨y, hy, e⟩ := b1.1 b2
        obtain ⟨w, hw⟩ := c3 y hy
        obtain ⟨hey, hy2⟩ := henv y w hw
        have hky := hk2 y hy
        have := (hy2 hky).1
        have hxy : y = x := by omega
        subst hxy
        rw [(c2 y w).2 ⟨hy, hw⟩] at hx'
        cases hx'
      · exact b2
    · rw [ixl_lookup _ _ _ (by omega), hf, show k + f' - (x / 2 + 1) = f' - 1 - (x / 2 - k) by omega]
      exact hfr
  · obtain ⟨q, q1, q2, q3⟩ := lv_fb bits (ixl frame k) (by rw [ixl_length, hbl, hf])
    rw [q1]
    congr 2
    have hs := (sorted_pw _).1 (e2l_id_sorted envs.2)
    have hmem : ∀ p ∈ (wordSem.env_to_list envs.2 (fun _ n => n)).1,
        sptree.domain ns.2 p.1 ∧ sptree.lookup p.1 env = some p.2 := by
      intro p hp
      rw [← c2]
      exact (Aux.M12PartC.mem_toAList _ _ _).1 ((Aux.M12PartC.e2l_perm envs.2 _).mem_iff.1 hp)
    have hpq : q.Pairwise (fun x y => x.1 > y.1) := (lv_ixl_pw k frame).sublist q2
    have hpl : ((wordSem.env_to_list envs.2 (fun _ n => n)).1.map (fun p => (p.1 / 2, p.2))).Pairwise
        (fun x y => x.1 > y.1) := by
      rw [List.pairwise_map]
      refine hs.imp_of_mem ?_
      intro a b ha hb' hab
      have e1 := (henv _ _ (hmem a ha).2).1
      have e2 := (henv _ _ (hmem b hb').2).1
      dsimp only
      omega
    apply pw_perm_eq hpq hpl
    rw [List.perm_ext_iff_of_nodup (nodup_of_fst (pw_nodup hpq)) (nodup_of_fst (pw_nodup hpl))]
    rintro ⟨m, v⟩
    rw [q3, List.mem_map]
    constructor
    · rintro ⟨i, hi1, hi2⟩
      have hif : i < f' := by
        rcases Nat.lt_or_ge i f' with h | h
        · exact h
        · rw [List.getElem?_eq_none (by omega)] at hi1; cases hi1
      obtain ⟨y, hy, rfl⟩ := (hb i hif).1.1 hi1
      obtain ⟨w, hw⟩ := c3 y hy
      obtain ⟨hey, hy2⟩ := henv y w hw
      have hky := hk2 y hy
      obtain ⟨hlt, hfr⟩ := hy2 hky
      rw [lv_ixl_get, hfr, hf] at hi2
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi2
      obtain ⟨hm, rfl⟩ := hi2
      refine ⟨(y, w), ?_, ?_⟩
      · exact (Aux.M12PartC.e2l_perm envs.2 _).mem_iff.2
          ((Aux.M12PartC.mem_toAList _ _ _).2 ((c2 y w).2 ⟨hy, hw⟩))
      · simp only [Prod.mk.injEq, and_true]
        omega
    · rintro ⟨⟨y, w⟩, hp, he⟩
      cases he
      obtain ⟨hy, hw⟩ := hmem _ hp
      dsimp only at hy hw
      obtain ⟨hey, hy2⟩ := henv y w hw
      have hky := hk2 y hy
      obtain ⟨hlt, hfr⟩ := hy2 hky
      refine ⟨f' - 1 - (y / 2 - k), (hb _ (by omega)).1.2 ⟨y, hy, rfl⟩, ?_⟩
      rw [lv_ixl_get, hfr, hf]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      omega

end Aux.M13PartL
