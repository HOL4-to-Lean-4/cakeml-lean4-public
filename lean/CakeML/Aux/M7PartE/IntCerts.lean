/-
  Auxiliary (milestone 7, part E): certificates of the basis functions on options, integers and strings
  that the examples and the s-expression reader call.
-/
import CakeML.Aux.M7PartE.Cert
import CakeML.Basis.StringProg
import CakeML.Basis.IntProg

noncomputable section
open Classical
namespace Aux.M7PartE
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog std_prelude
open ml_translator hiding Eq And
open OptionProg IntProg StringProg
open mlint (toChar num_to_chars exp_for_dec_enc int_to_string fromChar fromChars fromChars_range)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ : Type}

/-! options -/

theorem noneE {A : α → v → Prop} {env : sem_env v}
    (h : getName env.c (Short (mlit "None")) = some (0, TypeStamp (mlit "None") 2 0)) :
    Eval env (ast.Con (some (Short (mlit "None"))) []) (OPTION_TYPE A none) := con0 h rfl

theorem someE {A : α → v → Prop} {env : sem_env v} {a : exp} {x : α}
    (h : getName env.c (Short (mlit "Some")) = some (1, TypeStamp (mlit "Some") 2 1))
    (ha : Eval env a (A x)) :
    Eval env (ast.Con (some (Short (mlit "Some"))) [a]) (OPTION_TYPE A (some x)) :=
  con1 h ha fun u hu => ⟨u, rfl, hu⟩

macro_rules | `(tactic| cert_con) => `(tactic| apply noneE rfl)
macro_rules | `(tactic| cert_con) => `(tactic| apply someE rfl)

theorem is_some_cert (A : α → v → Prop) :
    Arrow (OPTION_TYPE A) BOOL (fun o => o ≠ none) is_some_v := by
  refine clA fun o u h => ?_
  cases o with
  | none =>
    obtain rfl : u = _ := h
    cert_go []
    simp
  | some x =>
    obtain ⟨w, rfl, hw⟩ := h
    cert_go []
    simp

theorem the_cert (A : α → v → Prop) (x : α) : Ap (OPTION_TYPE A (some x)) (A x) the_v := by
  refine clE ?_
  rintro u ⟨w, rfl, hw⟩
  exact matV rfl rfl (varE rfl hw)

theorem option_map_cert (A : α → v → Prop) (B : β → v → Prop) :
    Arrow (Arrow A B) (Arrow (OPTION_TYPE A) (OPTION_TYPE B)) Option.map option_map_v := by
  refine clA fun f u1 h1 => funA fun o u2 h2 => ?_
  cases o with
  | none =>
    obtain rfl : u2 = _ := h2
    cert_go []
    rfl
  | some x =>
    obtain ⟨w, rfl, hw⟩ := h2
    cert_go []
    rfl

theorem option_map2_cert (A : α → v → Prop) (B : β → v → Prop) (C : γ → v → Prop) :
    Arrow (Arrow A (Arrow B C)) (Arrow (OPTION_TYPE A) (Arrow (OPTION_TYPE B) (OPTION_TYPE C)))
      OPTION_MAP2 option_map2_v := by
  refine clA fun f u1 h1 => funA fun o u2 h2 => funA fun q u3 h3 => ?_
  refine ifE (p := (o ≠ none) ∧ (q ≠ none)) (by cert_syn [is_some_cert A, is_some_cert B])
    (fun h => ?_) (fun h => ?_)
  · cases o with
    | none => exact (h.1 rfl).elim
    | some x =>
      cases q with
      | none => exact (h.2 rfl).elim
      | some y =>
        cert_go [the_cert A x, the_cert B y]
        rfl
  · have e : OPTION_MAP2 f o q = none := by
      cases o <;> cases q <;> simp_all [OPTION_MAP2]
    rw [e]
    cert_go []
    rfl

/-- the composition of the standard prelude -/
theorem o_cert (A : α → v → Prop) (B : β → v → Prop) (C : γ → v → Prop) :
    Arrow (Arrow B C) (Arrow (Arrow A B) (Arrow A C)) (fun f g x => f (g x)) o_1_v := by
  refine clA fun f u1 h1 => funA fun g u2 h2 => funA fun x u3 h3 => ?_
  cert_go []
  rfl

/-! decimal digits -/

theorem dec_small {n : Nat} (h : n < 10) : num_to_dec_string n = [toChar n] := by
  rw [mlint.toChar_HEX n (by omega), num_to_dec_string, n2s, n2l, dif_pos (Or.inl h), Nat.mod_eq_of_lt h]
  rfl

theorem dec_step {n : Nat} (h : 10 ≤ n) :
    num_to_dec_string n = num_to_dec_string (n / 10) ++ [toChar (n % 10)] := by
  rw [mlint.toChar_HEX (n % 10) (by omega)]
  simp only [num_to_dec_string, n2s]
  rw [n2l, dif_neg (by omega)]
  simp

theorem tochar_cert (n : Nat) (hn : n < 10) : Ap (NUM n) (CHAR (toChar n)) tochar_v := by
  refine clE fun u h => ?_
  refine ifE (p := n < 10) (numLt (varE rfl h) (litNum 10 (by decide))) (fun _ => ?_) (fun e => (e hn).elim)
  have h0 : ORD (CHR 48) = 48 := rfl
  refine congrE (T := CHAR) (chrE (numAdd (ordE (charE _)) (varE rfl h)) (by omega)) ?_
  rw [toChar, if_pos hn]
  rfl

theorem exp_cert : NUM exp_for_dec_enc exp_for_dec_enc_v := rfl

theorem num_to_chars_cert (i j k : Nat) (acc : string) :
    Ap (NUM i) (Ap (NUM j) (Ap (NUM k) (Ap (LIST_TYPE CHAR acc) (LIST_TYPE CHAR (num_to_chars i j k acc)))))
      num_to_chars_v := by
  unfold num_to_chars_v
  induction i, j, k, acc using num_to_chars_side.induct with
  | case1 i k acc ih =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => ?_
    refine ifE (p := 0 = 0) (numEq (varE rfl h2) (litNum 0 (by decide))) (fun _ => ?_) (fun e => (e rfl).elim)
    apply congrE
    · cert_syn [ih, exp_cert]
    · refine congrArg (fun m => num_to_dec_string m ++ acc) ?_
      show i % 100000000 + k + i / 100000000 * 100000000 = k + i * 1
      omega
  | case2 i j k acc hj hk =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => ?_
    refine ifE (p := j = 0) (numEq (varE rfl h2) (litNum 0 (by decide))) (fun e => (hj e).elim) (fun _ => ?_)
    refine ifE (p := k < 10 ∧ i = 0) (andE (numLt (varE rfl h3) (litNum 10 (by decide)))
      (numEq (varE rfl h1) (litNum 0 (by decide)))) (fun _ => ?_) (fun e => (e hk).elim)
    apply congrE
    · cert_syn [tochar_cert k hk.1]
    · rw [num_to_chars, hk.2, Nat.zero_mul, Nat.add_zero, dec_small hk.1]
      rfl
  | case3 i j k acc hj hk ih =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => ?_
    refine ifE (p := j = 0) (numEq (varE rfl h2) (litNum 0 (by decide))) (fun e => (hj e).elim) (fun _ => ?_)
    refine ifE (p := k < 10 ∧ i = 0) (andE (numLt (varE rfl h3) (litNum 10 (by decide)))
      (numEq (varE rfl h1) (litNum 0 (by decide)))) (fun e => (hk e).elim) (fun _ => ?_)
    have h1j : 1 ≤ j := by omega
    apply congrE
    · cert_syn [ih, tochar_cert (k % 10) (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      have hp : i * 10 ^ (j + 1) = 10 * (i * 10 ^ j) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
      have hx : i ≠ 0 → 1 ≤ i * 10 ^ j := fun h =>
        Nat.mul_pos (Nat.pos_of_ne_zero h) (Nat.pow_pos (by decide))
      simp only [num_to_chars, Nat.add_sub_cancel]
      rw [hp]
      generalize i * 10 ^ j = x at *
      have hn : 10 ≤ k + 10 * x := by
        by_cases hi : i = 0
        · have : ¬ k < 10 := fun h => hk ⟨h, hi⟩
          omega
        · have := hx hi
          omega
      rw [dec_step hn, show (k + 10 * x) / 10 = k / 10 + x by omega, show (k + 10 * x) % 10 = k % 10 by omega]
      simp

theorem num_toNat {i : Int} (h : 0 ≤ i) : Num i = i.toNat := by
  have := Aux.M3PartC.num_nat i.toNat
  rwa [Int.toNat_of_nonneg h] at this

theorem int_to_string_cert : Arrow CHAR (Arrow INT STRING_TYPE) int_to_string int_to_string_v := by
  refine clA fun c u1 h1 => funA fun i u2 h2 => ?_
  refine ifE (p := 0 ≤ i) (intLe (intE 0) (varE rfl h2)) (fun e => ?_) (fun e => ?_)
  · have h3 : NUM i.toNat u2 := by
      show u2 = Litv (IntLit ↑i.toNat)
      rw [Int.toNat_of_nonneg e]
      exact h2
    clear h2
    apply congrE
    · cert_syn [num_to_chars_cert _ _ _ _]
    · rw [int_to_string, if_pos e, num_toNat e]
      rfl
  · apply congrE
    · cert_syn [num_to_chars_cert _ _ _ _]
    · rw [int_to_string, if_neg e, Aux.M3PartC.num_abs]
      rfl

theorem tostring_cert : Arrow INT STRING_TYPE mlint.toString tostring_v := by
  refine clA fun i u h => ?_
  cert_go [int_to_string_cert]
  rfl

/-! reading numbers -/

theorem fromchar_cert : Arrow CHAR (OPTION_TYPE NUM) fromChar fromchar_v := by
  refine clA fun c u h => ?_
  refine letE (P := NUM (ORD c)) (by cert_syn []) fun w hw => ?_
  rw [fromChar_thm]
  refine ifE (p := 48 ≤ ORD c ∧ ORD c ≤ 57) (andE (numLe (litNum 48 (by decide)) (varE rfl hw))
    (numLe (varE rfl hw) (litNum 57 (by decide)))) (fun e => ?_) (fun e => ?_)
  · have h1 : 48 ≤ ORD c := e.1
    apply congrE
    · cert_syn []
    · exact (if_pos e).symm
  · apply congrE
    · cert_syn []
    · exact (if_neg e).symm

theorem fromchars_range_cert (l : Nat) (s : mlstring) : ∀ n, l + n ≤ strlen s →
    Ap (NUM l) (Ap (NUM n) (Ap (STRING_TYPE s) (OPTION_TYPE NUM (fromChars_range l n s)))) fromchars_range_v := by
  unfold fromchars_range_v
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    refine ifE (p := n = 0) (numEq (varE rfl h2) (litNum 0 (by decide))) (fun e => ?_) (fun e => ?_)
    · subst e
      apply congrE
      · cert_syn []
      · rfl
    · have hn1 : 1 ≤ n := by omega
      have hlt : l + (n - 1) < strlen s := by omega
      have ih := ih (n - 1) (by omega) (by omega)
      have e : fromChars_range l n s = OPTION_MAP2 (· + ·) ((fromChars_range l (n - 1) s).map (· * 10))
          (fromChar (strsub s (l + (n - 1)))) := by
        cases n with
        | zero => exact (e rfl).elim
        | succ n => rfl
      rw [e]
      refine letE (P := OPTION_TYPE NUM ((fromChars_range l (n - 1) s).map (· * 10))) ?_ fun w1 g1 =>
        letE (P := OPTION_TYPE NUM (fromChar (strsub s (l + (n - 1))))) ?_ fun w2 g2 => ?_
      · refine apE (apE (varE rfl (arr2 (option_map_cert NUM NUM))) (funA fun x u hu => ?_)) ?_
        · exact congrE (numMul (litNum 10 (by decide)) (varE rfl hu)) (Nat.mul_comm _ _)
        · cert_syn [ih]
      · cert_syn [fromchar_cert]
      · exact apE (apE (apE (varE rfl (arr3 (option_map2_cert NUM NUM NUM)))
          (funA fun x _ hx => funA fun y _ hy => numAdd (varE rfl hx) (varE rfl hy))) (varE rfl g1)) (varE rfl g2)

theorem fromchars_cert (s : mlstring) : ∀ n, n ≤ strlen s →
    Ap (NUM n) (Ap (STRING_TYPE s) (OPTION_TYPE NUM (fromChars n s))) fromchars_v := by
  unfold fromchars_v
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    refine ifE (p := n = 0) (numEq (varE rfl h1) (litNum 0 (by decide))) (fun e => ?_) (fun e => ?_)
    · rw [fromChars, if_pos e]
      apply congrE
      · cert_syn []
      · rfl
    refine ifE (p := n ≤ 8) (numLe (varE rfl h1) (litNum 8 (by decide))) (fun e8 => ?_) (fun e8 => ?_)
    · rw [fromChars, if_neg e, if_pos (show n ≤ mlint.padLen_DEC from e8)]
      cert_syn [fromchars_range_cert 0 s n (by omega)]
    · have h8 : 8 ≤ n := by omega
      have ih := ih (n - 8) (by omega) (by omega)
      have e3 : fromChars n s = OPTION_MAP2 (· + ·) ((fromChars (n - 8) s).map (· * 100000000))
          (fromChars_range (n - 8) 8 s) := by
        rw [fromChars, if_neg e, if_neg (show ¬ n ≤ mlint.padLen_DEC from e8)]
        rfl
      rw [e3]
      refine letE (P := NUM (n - 8)) (by cert_syn []) fun w1 g1 =>
        letE (P := OPTION_TYPE NUM ((fromChars (n - 8) s).map (· * 100000000))) ?_ fun w2 g2 =>
        letE (P := OPTION_TYPE NUM (fromChars_range (n - 8) 8 s)) ?_ fun w3 g3 => ?_
      · refine apE (apE (varE rfl (arr2 (option_map_cert NUM NUM))) (funA fun x u hu => ?_)) ?_
        · exact congrE (numMul (litNum 100000000 (by decide)) (varE rfl hu)) (Nat.mul_comm _ _)
        · cert_syn [ih]
      · cert_syn [fromchars_range_cert (n - 8) s 8 (by omega)]
      · exact apE (apE (apE (varE rfl (arr3 (option_map2_cert NUM NUM NUM)))
          (funA fun x _ hx => funA fun y _ hy => numAdd (varE rfl hx) (varE rfl hy))) (varE rfl g2)) (varE rfl g3)

theorem fromstring_cert : Arrow STRING_TYPE (OPTION_TYPE INT) mlint.fromString fromstring_v := by
  refine clA fun s u h => ?_
  refine ifE (p := strlen s = 0) (numEq (strlenE (varE rfl h)) (litNum 0 (by decide))) (fun e => ?_) (fun e => ?_)
  · rw [mlint.fromString]
    simp only [if_pos e]
    apply congrE
    · cert_syn []
    · rfl
  have h0 : 0 < strlen s := by omega
  have h1 : 1 ≤ strlen s := by omega
  have h2 : 1 + (strlen s - 1) ≤ strlen s := by omega
  have hl : strlen s - 1 ≤ strlen (substring s 1 (strlen s - 1)) := by
    cases s with
    | implode s =>
      have h0 : 0 < s.length := h0
      show s.length - 1 ≤ (if 1 + (s.length - 1) ≤ s.length then SEG (s.length - 1) 1 s
        else if 1 ≤ s.length then DROP 1 s else []).length
      have h2 : 1 + (s.length - 1) ≤ s.length := h2
      rw [if_pos h2, Aux.PD_SEG_eq _ _ _ h2, List.length_take, List.length_drop]
      omega
  refine ifE (p := strsub s 0 = CHR 126 ∨ strsub s 0 = CHR 45) (orE
    (charEq (strsubE (varE rfl h) (litNum 0 (by decide)) h0) (charE _))
    (charEq (strsubE (varE rfl h) (litNum 0 (by decide)) h0) (charE _))) (fun e1 => ?_) (fun e1 => ?_)
  · have he : mlint.fromString s =
        (fromChars (strlen s - 1) (substring s 1 (strlen s - 1))).map (fun x : Nat => -(x : Int)) := by
      rw [mlint.fromString]
      simp only [if_neg e]
      refine (if_pos e1).trans ?_
      cases fromChars (strlen s - 1) (substring s 1 (strlen s - 1)) <;> rfl
    rw [he]
    refine apE (apE (P := Arrow NUM INT fun n => -(n : Int)) (varE rfl (arr2 (option_map_cert NUM INT)))
      (apE (P := Arrow NUM INT fun n => (n : Int)) (Q := Arrow NUM INT fun n => -(n : Int))
        (apE (P := Arrow INT INT fun x => -x) (varE rfl (arr2 (o_cert NUM INT INT))) (funA (f := fun x : Int => -x) fun x u hu => ?_))
        (funA (f := fun n : Nat => (n : Int)) fun x u hu => varE rfl hu))) ?_
    · exact congrE (intSub (intE 0) (varE rfl hu)) (Int.zero_sub x)
    · cert_syn [fromchars_cert _ _ hl]
  refine ifE (p := strsub s 0 = CHR 43)
    (charEq (strsubE (varE rfl h) (litNum 0 (by decide)) h0) (charE _)) (fun e2 => ?_) (fun e2 => ?_)
  · have he : mlint.fromString s =
        (fromChars (strlen s - 1) (substring s 1 (strlen s - 1))).map Int.ofNat := by
      rw [mlint.fromString]
      simp only [if_neg e]
      exact (if_neg e1).trans (if_pos e2)
    rw [he]
    refine apE (apE (varE rfl (arr2 (option_map_cert NUM INT)))
      (funA (f := Int.ofNat) fun x u hu => varE rfl hu)) ?_
    cert_syn [fromchars_cert _ _ hl]
  · have he : mlint.fromString s = (fromChars (strlen s) s).map Int.ofNat := by
      rw [mlint.fromString]
      simp only [if_neg e]
      exact (if_neg e1).trans (if_neg e2)
    rw [he]
    refine apE (apE (varE rfl (arr2 (option_map_cert NUM INT)))
      (funA (f := Int.ofNat) fun x u hu => varE rfl hu)) ?_
    cert_syn [fromchars_cert s _ (Nat.le_refl _)]

/-! strings -/

theorem strcat_cert : Arrow STRING_TYPE (Arrow STRING_TYPE STRING_TYPE) strcat strcat_v := by
  refine clA fun s u1 h1 => funA fun t u2 h2 => ?_
  cert_go []
  rfl

end Aux.M7PartE
