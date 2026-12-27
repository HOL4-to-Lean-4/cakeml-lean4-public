import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackAlloc
import CakeML.Prelude.M16Library
import CakeML.Aux.M12PartE.Basic

noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
namespace Aux.M20PartF

theorem max_eq (a b : Nat) : MAX a b = max a b := by
  unfold MAX
  split <;> omega


theorem lab_max (q : prog) (u : Nat) : ∀ a, next_lab q a = max a (next_lab q 0) := by
  induction q, u using next_lab.induct <;> intro a
  case case8 t _ _ _ _ _ _ _ _ =>
    rw [next_lab.eq_8, next_lab.eq_8] <;> first | assumption | omega
  case case1 p q hq hp | case2 p q hq hp =>
    simp only [next_lab]
    rw [hp, hp (next_lab q 0), hq]
    omega
  case case6 q _ _ _ _ ih =>
    simp only [next_lab, max_eq]
    rw [ih, ih (max 0 _)]
    omega
  case case7 q _ _ _ _ q' _ l3 hq' hq =>
    simp only [next_lab, max_eq]
    rw [hq, hq (next_lab q' (max _ 0)), hq', hq' (max _ 0)]
    omega
  all_goals simp only [next_lab, max_eq] <;> first | apply_assumption | omega

theorem bitmap {α : Type} (bs : List Bool) (ws q r tail hd ts rs : List α)
    (hf : filter_bitmap bs ws = some (q,r))
    (hm : map_bitmap bs (q ++ tail) ws = some (hd,ts,rs)) :
    ts = tail ∧ r = rs ∧ ws = hd ++ r := by
  induction bs generalizing ws q hd with
  | nil =>
    simp [filter_bitmap] at hf
    obtain ⟨rfl,rfl⟩ := hf
    simp [map_bitmap] at hm
    obtain ⟨rfl,rfl,rfl⟩ := hm
    simp
  | cons b bs ih =>
    cases ws with
    | nil => cases b <;> simp [filter_bitmap] at hf
    | cons w ws =>
      cases b
      · simp only [map_bitmap, Option.map_eq_some_iff] at hm
        obtain ⟨⟨d,t,s⟩, hm, he⟩ := hm
        cases he
        obtain ⟨h₁,h₂,h₃⟩ := ih ws q d hf hm
        exact ⟨h₁,h₂, by simp [h₃]⟩
      · rw [filter_bitmap, Option.map_eq_some_iff] at hf
        obtain ⟨⟨d,t⟩, hf, he⟩ := hf
        cases he
        simp only [List.cons_append, map_bitmap, Option.map_eq_some_iff] at hm
        obtain ⟨⟨e,u,v⟩, hm, he⟩ := hm
        cases he
        obtain ⟨h₁,h₂,h₃⟩ := ih ws d e hf hm
        exact ⟨h₁,h₂, by simp [h₃]⟩

theorem num_nat (n : Nat) : Num (Int.ofNat n) = n := by
  have h := Classical.epsilon_spec (p := fun m : Nat => if 0 ≤ Int.ofNat n then Int.ofNat n = ↑m else Int.ofNat n = -↑m) ⟨n, by simp⟩
  change (if 0 ≤ Int.ofNat n then Int.ofNat n = ↑(Num (Int.ofNat n)) else _) at h
  apply Eq.symm
  apply Int.ofNat.inj
  simpa using h


theorem labels (n p : Nat) (e : prog) :
    SUBSET (get_labels e) (get_labels (comp n p e).1) := by
  fun_induction comp n p e
  case case9 => exact fun _ h => h
  all_goals
    simp_all only [get_labels, SUBSET, UNION, INSERT, EMPTY]
    grind

theorem roundtrip {α β : Type} (bs : List (word α)) (k : Nat)
    (ws ts out : List (wordSem.word_loc β))
    (he : enc_stack_fuel k ws bs = some ts)
    (hd : dec_stack_fuel k bs ts ws = some out) : ws = out := by
  induction k generalizing ws ts out with
  | zero => cases ws <;> simp [enc_stack_fuel] at he
  | succ k ih =>
    cases ws with
    | nil => simp [enc_stack_fuel] at he
    | cons w ws =>
      cases w with
      | Loc => simp [enc_stack_fuel] at he
      | Word w =>
        simp only [enc_stack_fuel] at he
        simp only [dec_stack_fuel] at hd
        by_cases hw : w = 0
        · simp [hw] at he
          obtain ⟨rfl,rfl⟩ := he
          simpa [hw] using hd
        rw [if_neg hw] at he hd
        split at he <;> try contradiction
        rename_i bits hb
        rw [hb] at hd
        split at he <;> try contradiction
        rename_i q r hf
        obtain ⟨tail,h₁,rfl⟩ := Option.map_eq_some_iff.mp he
        simp only at hd
        split at hd <;> try contradiction
        rename_i d t s hm
        obtain ⟨rfl,rfl,hw'⟩ := bitmap bits ws q r tail d t s hf hm
        obtain ⟨rest,h₂,rfl⟩ := Option.map_eq_some_iff.mp hd
        rw [hw', ih _ _ _ h₁ h₂]
        rfl

theorem map_length {α : Type} (bs : List Bool) (ws ts hd t r : List α)
    (hm : map_bitmap bs ts ws = some (hd,t,r)) : hd.length + r.length = ws.length := by
  induction bs generalizing ws ts hd with
  | nil =>
    simp [map_bitmap] at hm
    obtain ⟨rfl,rfl,rfl⟩ := hm
    simp
  | cons b bs ih =>
    cases b <;> cases ws <;> cases ts <;> simp [map_bitmap, Option.map_eq_some_iff] at hm
    all_goals
      obtain ⟨d,u,v,hh,rfl,rfl,rfl⟩ := hm
      have := ih _ _ _ hh
      simp
      omega

theorem decode_length {α β : Type} (bs : List (word α)) (k : Nat)
    (ws ts out : List (wordSem.word_loc β))
    (hd : dec_stack_fuel k bs ts ws = some out) : out.length = ws.length := by
  induction k generalizing ws ts out with
  | zero => cases ws <;> simp [dec_stack_fuel] at hd
  | succ k ih =>
    cases ws with
    | nil => simp [dec_stack_fuel] at hd
    | cons w ws =>
      cases w <;> simp only [dec_stack_fuel] at hd
      · split at hd
        · split at hd <;> simp_all
        split at hd <;> try contradiction
        split at hd <;> try contradiction
        rename_i d t r hm
        obtain ⟨rest,hr,rfl⟩ := Option.map_eq_some_iff.mp hd
        simp [ih _ _ _ hr, map_length _ _ _ _ _ _ hm]
      · contradiction


theorem gc_len {α β γ : Type} (s t : state α β γ) (hg : gc s = some t) :
    t.stack.length = s.stack.length := by
  unfold gc at hg
  split at hg <;> try contradiction
  split at hg <;> try contradiction
  split at hg <;> try contradiction
  obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp hg
  unfold dec_stack at hst
  simp only [List.length_append, List.length_take, decode_length _ _ _ _ _ hst, List.length_drop]
  omega

theorem log_two (k : Nat) : LOG2 (2 ^ k) = k := by
  have hp : 2^k < 2^(k+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold LOG2 LOG
  rw [if_pos ⟨by decide, Nat.pow_pos (by decide)⟩]
  have bound := Classical.epsilon_spec
    (p := fun n : Nat => 2 ^ n ≤ 2 ^ k ∧ 2 ^ k < 2 ^ (n+1)) ⟨k,Nat.le_refl _,hp⟩
  exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound.1)
    (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp bound.2))

theorem mask {α : Type} (w : word α) (k : Nat) (h : k < dimindex α) :
    aligned k w = (word_and w (n2w (2^k - 1)) = n2w 0) := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt h)
  have hm : 2^k - 1 < 2^dimindex α := by have := Nat.two_pow_pos k; omega
  have hw := w.isLt
  have hw' : w.toNat - w.toNat % 2^k < 2^dimindex α := by omega
  simp only [aligned, align, word_slice, SLICE, MOD_2EXP, w2n, word_and, n2w,
    ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_and,
    Nat.sub_add_cancel (by omega : 1 ≤ dimindex α), Nat.mod_eq_of_lt hw,
    Nat.mod_eq_of_lt hw', Nat.mod_eq_of_lt hm, Nat.and_two_pow_sub_one_eq_mod, Nat.zero_mod]
  have := Nat.mod_le w.toNat (2^k)
  apply propext
  omega


theorem compiled_lookup {α : Type} (xs : List (Nat × prog × α)) (a : Nat) (y : prog × α) :
    ALOOKUP xs a = some y →
      ALOOKUP (MAP prog_comp xs) a = some (Prod.fst (comp a (next_lab (Prod.fst y) 2) (Prod.fst y)), Prod.snd y) := by
  induction xs with
  | nil => simp [ALOOKUP]
  | cons hd tl ih =>
    rcases hd with ⟨k, q, md⟩
    by_cases h : k = a
    · subst k
      simp [MAP, ALOOKUP, prog_comp]
      rintro rfl
      exact ⟨rfl,rfl⟩
    · simpa [MAP, ALOOKUP, prog_comp, h] using ih

theorem extract_bound (p : prog) (u : Nat) (e : Nat × Nat) :
    e ∈ extract_labels p → e.2 < next_lab p 2 := by
  induction p, u using next_lab.induct
  case case8 t u hs hi hl h0 h1 h2 h3 =>
    cases t
    case Seq => exact (hs _ _ rfl).elim
    case If => exact (hi _ _ _ _ _ rfl).elim
    case Loop => exact (hl _ rfl).elim
    case Call a dest b =>
      rcases a with _ | ⟨q,i,j,k⟩ <;> rcases b with _ | ⟨q',l,m⟩
      · exact (h0 _ rfl).elim
      · exact (h1 _ _ _ _ rfl).elim
      · exact (h2 _ _ _ _ _ rfl).elim
      · exact (h3 _ _ _ _ _ _ _ _ rfl).elim
    all_goals simp [extract_labels]
  case case1 p q hq hp | case2 p q hq hp =>
    simp only [extract_labels, List.mem_append, next_lab]
    rw [lab_max p 0, lab_max q 0]
    rw [lab_max p 0] at hp
    rw [lab_max q 0] at hq
    grind
  case case6 q _ _ _ _ ih =>
    simp only [extract_labels, List.mem_cons, next_lab, max_eq]
    rw [lab_max q 0]
    rw [lab_max q 0] at ih
    grind
  case case7 q _ _ _ _ q' _ _ ih₂ ih₁ =>
    simp only [extract_labels, List.mem_append, List.mem_cons, next_lab, max_eq]
    rw [lab_max q 0, lab_max q' 0]
    rw [lab_max q 0] at ih₁
    rw [lab_max q' 0] at ih₂
    grind
  all_goals simp_all [extract_labels, next_lab]


theorem alook_comp {α : Type} (xs : List (Nat × prog × α)) (a : Nat) :
    ALOOKUP (MAP prog_comp xs) a = (ALOOKUP xs a).map (fun y => ((comp a (next_lab y.1 2) y.1).1, y.2)) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, q, md⟩
    by_cases h : k = a
    · subst k; simp [MAP, ALOOKUP, prog_comp]
    · simpa [MAP, ALOOKUP, prog_comp, h] using ih

theorem compile_code (aw : asm.arch_width) (c : data_to_word.config)
    (xs : List (Nat × prog × backend_common.metadata)) :
    sptree.fromAList (compile aw c (sptree.toAList (sptree.fromAList xs))) =
    sptree.fromAList (compile aw c xs) := by
  apply Aux.M3PartA.tree_eq_of_lookup (Aux.M12PartE.wf_fromAList _) (Aux.M12PartE.wf_fromAList _)
  intro k
  simp only [Aux.lookup_fromAList, compile, stubs, List.singleton_append, ALOOKUP,
    alook_comp, Aux.M12PartE.ALOOKUP_toAList]

theorem comp_bound (n m sp : Nat) (p : prog) (hs : 10 ≤ sp) :
    reg_bound p sp → reg_bound (comp n m p).1 sp := by
  fun_induction comp n m p <;> simp_all only [reg_bound] <;> grind

theorem comp_args (n m : Nat) (p : prog) :
    call_args p 1 2 3 4 0 → call_args (comp n m p).1 1 2 3 4 0 := by
  fun_induction comp n m p <;> simp_all only [call_args] <;> grind

end Aux.M20PartF
