/-
  Auxiliary (certificates of the translated programs, part A): certificates of the string functions that are
  called by other string functions.
-/
import CakeML.Aux.MCUPartA.BasisCerts

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog std_prelude StringProg
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ : Type}

theorem scat_cert : Arrow STRING_TYPE (Arrow STRING_TYPE STRING_TYPE) mlstring.strcat strcat_v := by
  refine clA fun x u h => funA fun y w g => ?_
  cert_go []
  rfl

theorem extract_cert :
    Arrow STRING_TYPE (Arrow NUM (Arrow (OPTION_TYPE NUM) STRING_TYPE)) mlstring.extract extract_v := by
  refine clA fun s u1 h1 => funA fun i u2 h2 => funA fun o u3 h3 => ?_
  refine ifE (p := strlen s ≤ i) (by cert_syn []) (fun e => ?_) (fun e => ?_)
  · refine congrE (strE _) ?_
    exact (if_pos e).symm
  · cases o with
    | none =>
      obtain rfl : u3 = _ := h3
      refine matV rfl rfl (congrE (substrE (varE rfl h1) (varE rfl h2)
        (numSub (n := i) (by omega) (strlenE (varE rfl h1)) (varE rfl h2)) (by omega)) ?_)
      exact (if_neg e).symm
    | some k =>
      obtain ⟨u4, rfl, h4⟩ := h3
      have hm : i + MIN (strlen s - i) k ≤ strlen s := by unfold MIN; split <;> omega
      refine matV rfl rfl (congrE (substrE (n := MIN (strlen s - i) k) (varE rfl h1) (varE rfl h2)
        (apE (apE (varE rfl (arr2 min_cert))
          (numSub (by omega) (strlenE (varE rfl h1)) (varE rfl h2))) (varE rfl h4)) hm) ?_)
      exact (if_neg e).symm

theorem translate_aux_cert (A : α → v → Prop) (f : char → α) (s : mlstring) : ∀ n i, n = 0 ∨ i + n ≤ strlen s →
    Ap (Arrow CHAR A f) (Ap (STRING_TYPE s) (Ap (NUM i) (Ap (NUM n) (LIST_TYPE A (translate_aux f s i n)))))
      translate_aux_v := by
  unfold translate_aux_v
  intro n
  induction n with
  | zero =>
    intro i _
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => ?_
    refine ifE (p := 0 = 0) (by cert_syn []) (fun _ => nilE rfl) (fun e => (e rfl).elim)
  | succ n ih =>
    intro i hi
    have hi : i + (n + 1) ≤ strlen s := by omega
    have ih := ih (i + 1) (by omega)
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => ?_
    refine ifE (p := n + 1 = 0) (by cert_syn []) (fun e => by omega) (fun _ => ?_)
    refine consE rfl (apE (varE rfl (arr1 h1)) (strsubE (varE rfl h2) (varE rfl h3) (by omega))) ?_
    have hn : n + 1 - 1 = n := by omega
    exact apE (apE (apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl h2)) (numAdd (varE rfl h3) (litNum 1 (by decide))))
      (congrE (numSub (by omega) (varE rfl h4) (litNum 1 (by decide))) hn)

theorem splitl_aux_cert (p : char → Prop) (s : mlstring) : ∀ k i, strlen s - i = k →
    Ap (Arrow CHAR BOOL p) (Ap (STRING_TYPE s) (Ap (NUM i) (PAIR_TYPE STRING_TYPE STRING_TYPE (splitl_aux p s i))))
      splitl_aux_v := by
  unfold splitl_aux_v
  intro k
  induction k with
  | zero =>
    intro i hi
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    refine ifE (p := i < strlen s ∧ p (strsub s i)) (andG (by cert_syn []) fun h => by omega)
      (fun h => by omega) (fun h => ?_)
    rw [splitl_aux, dif_neg h]
    cert_syn [extract_cert]
  | succ k ih =>
    intro i hi
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    refine ifE (p := i < strlen s ∧ p (strsub s i)) (andG (by cert_syn []) fun h =>
      apE (varE rfl (arr1 h1)) (strsubE (varE rfl h2) (varE rfl h3) h)) (fun h => ?_) (fun h => ?_)
    · rw [splitl_aux, dif_pos h]
      have ih := ih (i + 1) (by omega)
      exact apE (apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl h2)) (numAdd (varE rfl h3) (litNum 1 (by decide)))
    · rw [splitl_aux, dif_neg h]
      cert_syn [extract_cert]

theorem tokens_aux_cert (p : char → Prop) (s : mlstring) (n : Nat) : ∀ k i j, n - j = k →
    tokens_alt_aux_side p s i j n →
    Ap (Arrow CHAR BOOL p) (Ap (STRING_TYPE s) (Ap (NUM i) (Ap (NUM j) (Ap (NUM n)
      (LIST_TYPE STRING_TYPE (tokens_alt_aux p s i j n)))))) tokens_alt_aux_v := by
  unfold tokens_alt_aux_v
  intro k
  induction k with
  | zero =>
    intro i j hk hs
    have hj : ¬ j < n := by omega
    rw [tokens_alt_aux_side, if_neg hj] at hs
    rw [tokens_alt_aux, dif_neg hj]
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => funE fun u5 h5 => ?_
    refine ifE (p := j < n) (by cert_syn []) (fun h => (hj h).elim) (fun _ => ?_)
    refine ifE (p := i = j) (by cert_syn []) (fun h => ?_) (fun h => ?_)
    · rw [if_pos h]
      exact nilE rfl
    · rw [if_neg h]
      have h6 : i ≤ j ∧ j ≤ strlen s := by omega
      exact consE rfl (substrE (varE rfl h2) (varE rfl h3) (numSub h6.1 (varE rfl h4) (varE rfl h3)) (by omega)) (nilE rfl)
  | succ k ih =>
    intro i j hk hs
    have hj : j < n := by omega
    rw [tokens_alt_aux_side, if_pos hj] at hs
    obtain ⟨hl, hs⟩ := hs
    rw [tokens_alt_aux, dif_pos hj]
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => funE fun u5 h5 => ?_
    refine ifE (p := j < n) (by cert_syn []) (fun _ => ?_) (fun h => (h hj).elim)
    refine ifE (p := p (strsub s j)) (apE (varE rfl (arr1 h1)) (strsubE (varE rfl h2) (varE rfl h4) hl))
      (fun h => ?_) (fun h => ?_)
    · rw [if_pos h] at hs ⊢
      obtain ⟨hij, hs⟩ := hs
      have ih := ih (j + 1) (j + 1) (by omega) hs
      refine ifE (p := i = j) (by cert_syn []) (fun e => ?_) (fun e => ?_)
      · subst e
        rw [if_pos rfl]
        exact apE (apE (apE (apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl h2))
          (numAdd (varE rfl h3) (litNum 1 (by decide)))) (numAdd (varE rfl h4) (litNum 1 (by decide)))) (varE rfl h5)
      · rw [if_neg e]
        refine consE rfl (substrE (varE rfl h2) (varE rfl h3) (numSub hij (varE rfl h4) (varE rfl h3)) (by omega)) ?_
        exact apE (apE (apE (apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl h2))
          (numAdd (varE rfl h4) (litNum 1 (by decide)))) (numAdd (varE rfl h4) (litNum 1 (by decide)))) (varE rfl h5)
    · rw [if_neg h] at hs ⊢
      have ih := ih i (j + 1) (by omega) hs
      exact apE (apE (apE (apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl h2))
          (varE rfl h3)) (numAdd (varE rfl h4) (litNum 1 (by decide)))) (varE rfl h5)

theorem fields_aux_cert (p : char → Prop) (s : mlstring) (n : Nat) : ∀ k i j, n - j = k →
    fields_alt_aux_side p s i j n →
    Ap (Arrow CHAR BOOL p) (Ap (STRING_TYPE s) (Ap (NUM i) (Ap (NUM j) (Ap (NUM n)
      (LIST_TYPE STRING_TYPE (fields_alt_aux p s i j n)))))) fields_alt_aux_v := by
  unfold fields_alt_aux_v
  intro k
  induction k with
  | zero =>
    intro i j hk hs
    have hj : ¬ j < n := by omega
    rw [fields_alt_aux_side, if_neg hj] at hs
    rw [fields_alt_aux, dif_neg hj]
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => funE fun u5 h5 => ?_
    refine ifE (p := j < n) (by cert_syn []) (fun h => (hj h).elim) (fun _ => ?_)
    exact consE rfl (substrE (varE rfl h2) (varE rfl h3) (numSub hs.1 (varE rfl h4) (varE rfl h3)) (by omega)) (nilE rfl)
  | succ k ih =>
    intro i j hk hs
    have hj : j < n := by omega
    rw [fields_alt_aux_side, if_pos hj] at hs
    obtain ⟨hl, hs⟩ := hs
    rw [fields_alt_aux, dif_pos hj]
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => funE fun u5 h5 => ?_
    refine ifE (p := j < n) (by cert_syn []) (fun _ => ?_) (fun h => (h hj).elim)
    refine ifE (p := p (strsub s j)) (apE (varE rfl (arr1 h1)) (strsubE (varE rfl h2) (varE rfl h4) hl))
      (fun h => ?_) (fun h => ?_)
    · rw [if_pos h] at hs ⊢
      obtain ⟨hij, hs⟩ := hs
      have ih := ih (j + 1) (j + 1) (by omega) hs
      refine consE rfl (substrE (varE rfl h2) (varE rfl h3) (numSub hij (varE rfl h4) (varE rfl h3)) (by omega)) ?_
      exact apE (apE (apE (apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl h2))
        (numAdd (varE rfl h4) (litNum 1 (by decide)))) (numAdd (varE rfl h4) (litNum 1 (by decide)))) (varE rfl h5)
    · rw [if_neg h] at hs ⊢
      have ih := ih i (j + 1) (by omega) hs
      exact apE (apE (apE (apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl h2))
          (varE rfl h3)) (numAdd (varE rfl h4) (litNum 1 (by decide)))) (varE rfl h5)

theorem tokens_side_ok (p : char → Prop) (s : mlstring) : ∀ k i j, strlen s - j = k → i ≤ j → j ≤ strlen s →
    tokens_alt_aux_side p s i j (strlen s) := by
  intro k
  induction k with
  | zero =>
    intro i j hk hi hj
    rw [tokens_alt_aux_side, if_neg (by omega)]
    exact Or.inr ⟨hi, hj⟩
  | succ k ih =>
    intro i j hk hi hj
    rw [tokens_alt_aux_side, if_pos (by omega)]
    refine ⟨by omega, ?_⟩
    split
    · exact ⟨hi, ih _ _ (by omega) (Nat.le_refl _) (by omega)⟩
    · exact ih _ _ (by omega) (by omega) (by omega)

theorem fields_side_ok (p : char → Prop) (s : mlstring) : ∀ k i j, strlen s - j = k → i ≤ j → j ≤ strlen s →
    fields_alt_aux_side p s i j (strlen s) := by
  intro k
  induction k with
  | zero =>
    intro i j hk hi hj
    rw [fields_alt_aux_side, if_neg (by omega)]
    exact ⟨hi, hj⟩
  | succ k ih =>
    intro i j hk hi hj
    rw [fields_alt_aux_side, if_pos (by omega)]
    refine ⟨by omega, ?_⟩
    split
    · exact ⟨hi, ih _ _ (by omega) (Nat.le_refl _) (by omega)⟩
    · exact ih _ _ (by omega) (by omega) (by omega)

theorem findi_cert (p : char → Prop) (s : mlstring) : ∀ k i, strlen s - i = k →
    Ap (Arrow CHAR BOOL p) (Ap (NUM i) (Ap (STRING_TYPE s) (OPTION_TYPE NUM (str_findi p i s)))) str_findi_v := by
  unfold str_findi_v
  intro k
  induction k with
  | zero =>
    intro i hi
    have h : ¬ i < strlen s := by omega
    rw [str_findi, dif_neg h]
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    exact ifE (p := i < strlen s) (by cert_syn []) (fun e => (h e).elim) (fun _ => noneE rfl)
  | succ k ih =>
    intro i hi
    have h : i < strlen s := by omega
    rw [str_findi, dif_pos h]
    have ih := ih (i + 1) (by omega)
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    refine ifE (p := i < strlen s) (by cert_syn []) (fun _ => ?_) (fun e => (e h).elim)
    exact ifT (apE (varE rfl (arr1 h1)) (strsubE (varE rfl h3) (varE rfl h2) h)) (someE rfl (varE rfl h2))
      (apE (apE (apE (varE rfl ih) (varE rfl h1)) (numAdd (varE rfl h2) (litNum 1 (by decide)))) (varE rfl h3))

theorem there_cert (x y : mlstring) : ∀ n i j, isstringthere_aux_side x y i j n →
    Ap (STRING_TYPE x) (Ap (STRING_TYPE y) (Ap (NUM i) (Ap (NUM j) (Ap (NUM n)
      (BOOL (isStringThere_aux x y i j n)))))) isstringthere_aux_v := by
  unfold isstringthere_aux_v
  intro n
  induction n with
  | zero =>
    intro i j _
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => funE fun u5 h5 => ?_
    exact ifE (p := 0 = 0) (by cert_syn []) (fun _ => trueE) (fun e => (e rfl).elim)
  | succ n ih =>
    intro i j hs
    obtain ⟨hj, hi, hs⟩ := hs
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => funE fun u5 h5 => ?_
    refine ifE (p := n + 1 = 0) (by cert_syn []) (fun e => by omega) (fun _ => ?_)
    refine ifE (p := strsub x i = strsub y j)
      (charEq (strsubE (varE rfl h1) (varE rfl h3) hi) (strsubE (varE rfl h2) (varE rfl h4) hj)) (fun e => ?_) (fun e => ?_)
    · have ih := ih _ _ (hs e)
      rw [isStringThere_aux, if_pos e]
      exact apE (apE (apE (apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl h2)) (numAdd (varE rfl h3) (litNum 1 (by decide))))
        (numAdd (varE rfl h4) (litNum 1 (by decide))))
        (congrE (numSub (by omega) (varE rfl h5) (litNum 1 (by decide))) (show n + 1 - 1 = n by omega))
    · rw [isStringThere_aux, if_neg e]
      exact falseE

theorem there_side_ok (x y : mlstring) : ∀ n i j, i + n ≤ strlen x → j + n ≤ strlen y →
    isstringthere_aux_side x y i j n := by
  intro n
  induction n with
  | zero => intro i j _ _; trivial
  | succ n ih =>
    intro i j hi hj
    exact ⟨by omega, by omega, fun _ => ih _ _ (by omega) (by omega)⟩

theorem substring_aux_cert (x y : mlstring) (m : Nat) : ∀ n i, issubstring_aux_side x y m i n →
    Ap (STRING_TYPE x) (Ap (STRING_TYPE y) (Ap (NUM m) (Ap (NUM i) (Ap (NUM n)
      (BOOL (isSubstring_aux x y m i n)))))) issubstring_aux_v := by
  unfold issubstring_aux_v
  intro n
  induction n with
  | zero =>
    intro i _
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => funE fun u5 h5 => ?_
    exact ifE (p := 0 = 0) (by cert_syn []) (fun _ => falseE) (fun e => (e rfl).elim)
  | succ n ih =>
    intro i hs
    obtain ⟨h0, hs⟩ := hs
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => funE fun u5 h5 => ?_
    refine ifE (p := n + 1 = 0) (by cert_syn []) (fun e => by omega) (fun _ => ?_)
    refine ifE (p := isStringThere_aux x y 0 i m)
      (apE (apE (apE (apE (apE (varE rfl (there_cert x y m 0 i h0)) (varE rfl h1)) (varE rfl h2)) (litNum 0 (by decide)))
        (varE rfl h4)) (varE rfl h3)) (fun e => ?_) (fun e => ?_)
    · rw [isSubstring_aux, if_pos e]
      exact trueE
    · have ih := ih _ (hs e)
      rw [isSubstring_aux, if_neg e]
      exact apE (apE (apE (apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl h2)) (varE rfl h3))
        (numAdd (varE rfl h4) (litNum 1 (by decide))))
        (congrE (numSub (by omega) (varE rfl h5) (litNum 1 (by decide))) (show n + 1 - 1 = n by omega))

theorem substring_side_ok (x y : mlstring) : ∀ n i, i + n + strlen x ≤ strlen y + 1 →
    issubstring_aux_side x y (strlen x) i n := by
  intro n
  induction n with
  | zero => intro i _; trivial
  | succ n ih =>
    intro i hi
    exact ⟨there_side_ok _ _ _ _ _ (by omega) (by omega), fun _ => ih _ (by omega)⟩

theorem eqOrdering : EqualityType ORDERING_TYPE := by
  refine ⟨?_, ?_, ?_⟩
  · intro x u h
    obtain rfl : u = _ := h
    cases x <;> simp [ORDERING_v, no_closures]
  · rintro x u y w ⟨h, g⟩
    obtain rfl : u = _ := h
    obtain rfl : w = _ := g
    cases x <;> cases y <;> simp [ORDERING_v]
  · rintro x u y w ⟨h, g⟩
    obtain rfl : u = _ := h
    obtain rfl : w = _ := g
    cases x <;> cases y <;> simp [ORDERING_v, types_match, types_match_list, ctor_same_type, same_type]

theorem collate_aux_cert (f : char → char → ordering) (x y : mlstring) (o : ordering) : ∀ n i,
    collate_aux_side f x y o i n →
    Ap (Arrow CHAR (Arrow CHAR ORDERING_TYPE) f) (Ap (STRING_TYPE x) (Ap (STRING_TYPE y) (Ap (ORDERING_TYPE o)
      (Ap (NUM i) (Ap (NUM n) (ORDERING_TYPE (mlstring.collate_aux f x y o i n))))))) collate_aux_v := by
  unfold collate_aux_v
  intro n
  induction n with
  | zero =>
    intro i _
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => funE fun u5 h5 =>
      funE fun u6 h6 => ?_
    exact ifE (p := 0 = 0) (by cert_syn []) (fun _ => varE rfl h4) (fun e => (e rfl).elim)
  | succ n ih =>
    intro i hs
    obtain ⟨hy, hx, hs⟩ := hs
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => funE fun u5 h5 =>
      funE fun u6 h6 => ?_
    refine ifE (p := n + 1 = 0) (by cert_syn []) (fun e => by omega) (fun _ => ?_)
    refine ifE (p := f (strsub x i) (strsub y i) = EQUAL)
      (polyEq eqOrdering (apE (apE (varE rfl (arr2 h1)) (strsubE (varE rfl h2) (varE rfl h5) hx))
        (strsubE (varE rfl h3) (varE rfl h5) hy)) (equalE rfl)) (fun e => ?_) (fun e => ?_)
    · have ih := ih _ (hs e)
      rw [mlstring.collate_aux, if_pos e]
      exact apE (apE (apE (apE (apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl h2)) (varE rfl h3)) (varE rfl h4))
        (numAdd (varE rfl h5) (litNum 1 (by decide))))
        (congrE (numSub (by omega) (varE rfl h6) (litNum 1 (by decide))) (show n + 1 - 1 = n by omega))
    · rw [mlstring.collate_aux, if_neg e]
      exact apE (apE (varE rfl (arr2 h1)) (strsubE (varE rfl h2) (varE rfl h5) hx))
        (strsubE (varE rfl h3) (varE rfl h5) hy)

theorem collate_side_ok (f : char → char → ordering) (x y : mlstring) (o : ordering) : ∀ n i,
    i + n ≤ strlen x → i + n ≤ strlen y → collate_aux_side f x y o i n := by
  intro n
  induction n with
  | zero => intro i _ _; trivial
  | succ n ih =>
    intro i hi hj
    exact ⟨by omega, by omega, fun _ => ih _ (by omega) (by omega)⟩

theorem escape_seq_cert : Arrow CHAR (OPTION_TYPE STRING_TYPE) mlstring.char_escape_seq char_escape_seq_v := by
  refine clA fun x u h => ?_
  unfold char_escape_seq
  refine ifD (charEq (varE rfl h) (charE _)) (fun _ => someE rfl (strE _)) fun _ => ?_
  refine ifD (charEq (varE rfl h) (charE _)) (fun _ => someE rfl (strE _)) fun _ => ?_
  refine ifD (charEq (varE rfl h) (charE _)) (fun _ => someE rfl (strE _)) fun _ => ?_
  refine ifD (charEq (varE rfl h) (charE _)) (fun _ => someE rfl (strE _)) fun _ => ?_
  exact noneE rfl

theorem escaped_cert : Arrow CHAR (LIST_TYPE CHAR) mlstring.char_escaped char_escaped_v := by
  refine clA fun x u h => ?_
  refine matE (P := OPTION_TYPE STRING_TYPE (char_escape_seq x))
    (apE (varE rfl (arr1 escape_seq_cert)) (varE rfl h)) fun w hw => ?_
  unfold char_escaped
  cases e : char_escape_seq x with
  | none =>
    rw [e] at hw
    obtain rfl : w = _ := hw
    exact ⟨_, _, rfl, consE rfl (varE rfl h) (nilE rfl)⟩
  | some s =>
    rw [e] at hw
    obtain ⟨z, rfl, hz⟩ := hw
    exact ⟨_, _, rfl, explodeE (varE rfl hz)⟩

end Aux.MCUPartA
