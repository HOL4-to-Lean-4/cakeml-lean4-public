import CakeML.Compiler.Backend.Proofs.LabFilterProof
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.Semantics.TargetProps
import CakeML.Aux.PartA.Spt

noncomputable section
namespace Aux.M17PartL
open Classical HOL labLang labProps labSem lab_to_target backend_common

theorem sections {motive : List sec → Prop}
    (case1 : motive [])
    (case2 : ∀ k md rest, motive rest → motive (Section k [] md :: rest))
    (case3 : ∀ k a xs md rest, motive (Section k xs md :: rest) →
      motive (Section k (a :: xs) md :: rest))
    (code : List sec) : motive code := by
  induction code with
  | nil => exact case1
  | cons s rest ih =>
    obtain ⟨k, ls, md⟩ := s
    induction ls with
    | nil => exact case2 _ _ _ ih
    | cons a xs ih' => exact case3 _ _ _ _ _ ih'


theorem labelSections (code : List sec) :
    IMAGE Prod.fst (get_code_labels code) = LIST_TO_SET (MAP Section_num code) := by
  funext n
  apply propext
  simp only [IMAGE, get_code_labels, BIGUNION, LIST_TO_SET, MAP, List.mem_map]
  constructor
  · rintro ⟨p, rfl, _, ⟨⟨k, ls, md⟩, rfl, h⟩, hp⟩
    refine ⟨Section k ls md, h, ?_⟩
    rcases hp with rfl | ⟨j, rfl, _⟩ <;> rfl
  · rintro ⟨⟨k, ls, md⟩, h, rfl⟩
    exact ⟨(k, 0), rfl, _, ⟨Section k ls md, rfl, h⟩, Or.inl rfl⟩

theorem insertDomain {α : Type} (k : Nat) (v : α) (t : spt α) :
    sptree.domain (sptree.insert k v t) = INSERT k (sptree.domain t) := by
  funext n
  apply propext
  by_cases h : n = k <;> simp [INSERT, Aux.domain_iff, Aux.lookup_insert, h]

theorem againNums (p : Nat) (labs : spt (spt Nat)) (ffis : List ffi.ffiname)
    (enc : asm.asm → List word8) (code : List sec) :
    MAP Section_num (enc_secs_again p labs ffis enc code).1 = MAP Section_num code := by
  induction code generalizing p with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨k, ls, md⟩ := s
    simp only [enc_secs_again, MAP, List.map_cons, Section_num] at ih ⊢
    rw [ih]

theorem updateNums (p : Nat) (code : List sec) :
    MAP Section_num (upd_lab_len p code) = MAP Section_num code := by
  induction code generalizing p with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨k, ls, md⟩ := s
    simp only [upd_lab_len, MAP, List.map_cons, Section_num] at ih ⊢
    rw [ih]

theorem encodeNums (enc : asm.asm → List word8) (code : List sec) :
    MAP Section_num (enc_sec_list enc code) = MAP Section_num code := by
  simp only [enc_sec_list, MAP, List.map_map]
  apply List.map_congr_left
  intro s _
  cases s
  rfl

theorem alignedNat {α : Type} (k n : Nat) (h : 2 ^ k ∣ n) :
    aligned k (n2w n : word α) := by
  have hm : 2 ^ k ∣ n % 2 ^ dimindex α := by
    by_cases hk : k ≤ dimindex α
    · exact Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 hk) |>.mpr h
    · have e := Nat.pow_dvd_pow 2 (show dimindex α ≤ k by omega)
      rw [Nat.mod_eq_zero_of_dvd (Nat.dvd_trans e h)]
      exact Nat.dvd_zero _
  have bound : n % 2 ^ dimindex α < 2 ^ (dimindex α - 1 + 1) :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (by omega))
  unfold aligned align word_slice SLICE MOD_2EXP w2n n2w
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, Nat.mod_eq_zero_of_dvd hm, Nat.sub_zero]
  apply BitVec.eq_of_toNat_eq
  simp

theorem freshEq {α : Type} (x : α) (xs : List α) :
    list_add_if_fresh x xs = if x ∈ xs then xs else xs ++ [x] := by
  induction xs with
  | nil => simp [list_add_if_fresh]
  | cons y ys ih =>
    by_cases h : x = y <;> by_cases hx : x ∈ ys <;> simp [list_add_if_fresh, h, ih, hx]

theorem freshAppend {α : Type} (x : α) (ys xs : List α) :
    list_add_if_fresh x (ys ++ FILTER (fun n => ¬MEM n ys) xs) =
      ys ++ FILTER (fun n => ¬MEM n ys) (list_add_if_fresh x xs) := by
  by_cases hy : x ∈ ys <;> by_cases hx : x ∈ xs <;>
    simp [freshEq, Aux.FILTER_eq, MEM, hy, hx]


open ffi (ExtCall SharedMem ffiname)

theorem minIndex (a b : List ffiname)
    (ha : ∀ x ∈ a, ∃ s, x = ExtCall s) (hb : ∀ x ∈ b, ∃ op, x = SharedMem op) :
    targetSem.mmio_pcs_min_index (a ++ b) = some a.length := by
  let P := fun i : Nat => i ≤ LENGTH (a ++ b) ∧
    (∀ j, j < i → ∃ s, EL j (a ++ b) = ExtCall s) ∧
    ∀ j, i ≤ j ∧ j < LENGTH (a ++ b) → ∃ op, EL j (a ++ b) = SharedMem op
  have good : P a.length := by
    refine ⟨by simp [LENGTH], ?_, ?_⟩
    · intro j hj
      rw [Aux.EL_eq _ _ (by simp; omega), List.getElem_append_left hj]
      exact ha _ (List.getElem_mem ..)
    · rintro j ⟨hle, hlt⟩
      rw [Aux.EL_eq _ _ hlt, List.getElem_append_right hle]
      exact hb _ (List.getElem_mem ..)
  have mono : ∀ i j, P i → P j → i ≤ j := by
    intro i j hi hj
    apply Classical.byContradiction
    intro h
    obtain ⟨s, he⟩ := hi.2.1 j (by omega)
    obtain ⟨op, hs⟩ := hj.2.2 j ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (by omega) hi.1⟩
    rw [he] at hs
    contradiction
  change option_some P = _
  unfold option_some
  split
  · rename_i ex
    congr 1
    have hp := Classical.epsilon_spec ex
    exact Nat.le_antisymm (mono _ _ hp good) (mono _ _ good hp)
  · rename_i h
    exact False.elim (h ⟨_, good⟩)


theorem spanLength (pos : Nat → Nat → List sec → Nat) (ok : Nat → List sec → Prop)
    (nil : ∀ p, pos 0 p [] = p)
    (empty : ∀ p k md rest, ok p (Section k [] md :: rest) →
      ok p rest ∧ ∀ i, pos i p (Section k [] md :: rest) = pos i p rest)
    (step : ∀ p k a xs md rest, ok p (Section k (a :: xs) md :: rest) →
      line_length a = LENGTH (line_bytes a) ∧
      ok (p + line_length a) (Section k xs md :: rest) ∧
      ∀ i, pos i p (Section k (a :: xs) md :: rest) =
        if is_Label a then pos i (p + line_length a) (Section k xs md :: rest)
        else if i = 0 then p else pos (i - 1) (p + line_length a) (Section k xs md :: rest))
    (code : List sec) (p : Nat) (h : ok p code) :
    pos 0 p code = p ∧ ∀ i l, asm_fetch_aux i code = some l →
      pos (i + 1) p code = LENGTH (line_bytes l) + pos i p code := by
  induction code using sections generalizing p with
  | case1 => exact ⟨nil _, by simp [asm_fetch_aux]⟩
  | case2 k md rest ih =>
    obtain ⟨ht, e⟩ := empty _ _ _ _ h
    simpa only [e, asm_fetch_aux] using ih p ht
  | case3 k a xs md rest ih =>
    obtain ⟨ha, ht, e⟩ := step _ _ _ _ _ _ h
    obtain ⟨zero, next⟩ := ih _ ht
    by_cases hl : is_Label a
    · have hz : line_length a = 0 := by
        rw [ha]
        cases a <;> simp [is_Label, line_bytes, LENGTH] at hl ⊢
      constructor
      · rw [e, if_pos hl, zero, hz, Nat.add_zero]
      · intro i l hf
        rw [e, e i, if_pos hl, if_pos hl]
        exact next i l (by simpa [asm_fetch_aux, hl] using hf)
    · constructor
      · simp [e, hl]
      · intro i l hf
        cases i with
        | zero =>
          simp [asm_fetch_aux, hl] at hf
          subst l
          rw [e, e 0]
          simp [hl, zero, ← ha, Nat.add_comm]
        | succ i =>
          simp [asm_fetch_aux, hl] at hf
          simpa only [e, hl, if_false, Nat.succ_ne_zero, Nat.add_sub_cancel]
            using next i l hf

theorem similarFetch (sim : List sec → List sec → Prop) (R : line → line → Prop)
    (cons : ∀ k xs md rest code, sim (Section k xs md :: rest) code →
      ∃ ys md' tail, code = Section k ys md' :: tail ∧ LIST_REL R xs ys ∧ sim rest tail)
    (join : ∀ k xs ys md md' rest tail, LIST_REL R xs ys → sim rest tail →
      sim (Section k xs md :: rest) (Section k ys md' :: tail))
    (lab : ∀ x y, R x y → is_Label x = is_Label y)
    (src dst : List sec) (i : Nat) (l : line)
    (hs : sim src dst) (hf : asm_fetch_aux i src = some l) :
    ∃ y, asm_fetch_aux i dst = some y ∧ R l y := by
  induction src using sections generalizing dst i with
  | case1 => simp [asm_fetch_aux] at hf
  | case2 k md rest ih =>
    obtain ⟨ys, md', tail, rfl, h, ht⟩ := cons _ _ _ _ _ hs
    cases ys with
    | cons => simp [LIST_REL] at h
    | nil =>
      rw [asm_fetch_aux] at hf
      simpa only [asm_fetch_aux] using ih _ _ ht hf
  | case3 k a xs md rest ih =>
    obtain ⟨ys, md', tail, rfl, h, ht⟩ := cons _ _ _ _ _ hs
    cases ys with
    | nil => simp [LIST_REL] at h
    | cons b ys =>
      rw [LIST_REL] at h
      have h' := join k _ _ md md' _ _ h.2 ht
      rw [asm_fetch_aux, lab _ _ h.1] at hf
      simp only [asm_fetch_aux]
      split at hf
      · rename_i hb
        simpa only [hb, if_true] using ih _ _ h' hf
      · rename_i hb
        split at hf
        · rename_i hi
          cases hf
          exact ⟨b, by simp [hi, hb], h.1⟩
        · rename_i hi
          simpa only [hb, hi, if_false] using ih _ _ h' hf

theorem disjointSpan {α β γ : Type} (mc : targetSem.machine_config α β γ)
    (t : asmSem.asm_state α) (p : word α) (n len : Nat)
    (pc : t.pc = word_add p (n2w n))
    (h : DISJOINT (LIST_TO_SET mc.ffi_entry_pcs)
      (GSPEC fun a => (word_add (word_add p (n2w a)) (n2w n), a < len))) :
    targetProps.ffi_entry_pcs_disjoint mc t len := by
  unfold targetProps.ffi_entry_pcs_disjoint
  rw [pc]
  have swap (a : Nat) : word_add (word_add p (n2w n)) (n2w a) =
      word_add (word_add p (n2w a)) (n2w n) := by
    unfold word_add
    rw [BitVec.add_assoc, BitVec.add_comm (n2w n : word α), ← BitVec.add_assoc]
  simpa only [swap] using h

end Aux.M17PartL
