import CakeML.Basis.Pure.Mlstring
import CakeML.Basis.Pure.Mlvector
import CakeML.Prelude.Toto
import CakeML.Prelude.Int
import CakeML.Prelude.Gcd

noncomputable section
open Classical
namespace mlint
open HOL mlstring

/- HOL4: smallnum_add (x:num) y = x + y -/
def smallnum_add (x y : Nat) := x + y

/- HOL4: smallnum_add_vec (x:num) y (witness:'a vector) = x + y -/
def smallnum_add_vec {α : Type} (x y : Nat) (_witness : regexp_compiler.vector α) := x + y

/- HOL4: smallnum_add_str (x:num) y (witness:mlstring) = x + y -/
def smallnum_add_str (x y : Nat) (_witness : mlstring) := x + y

/- HOL4: smallnum_sub (x:num) y = x - y -/
def smallnum_sub (x y : Nat) := x - y

/- HOL4: smallnum_sub_vec (x:num) y (witness:'a vector) = x - y -/
def smallnum_sub_vec {α : Type} (x y : Nat) (_witness : regexp_compiler.vector α) := x - y

/- HOL4: smallnum_sub_str (x:num) y (witness:mlstring) = x - y -/
def smallnum_sub_str (x y : Nat) (_witness : mlstring) := x - y

/- HOL4: smallnum_mul (x:num) y = x * y -/
def smallnum_mul (x y : Nat) := x * y

/- HOL4: smallnum_mul_vec (x:num) y (witness:'a vector) = x * y -/
def smallnum_mul_vec {α : Type} (x y : Nat) (_witness : regexp_compiler.vector α) := x * y

/- HOL4: smallnum_mul_str (x:num) y (witness:mlstring) = x * y -/
def smallnum_mul_str (x y : Nat) (_witness : mlstring) := x * y

/- HOL4: smallnum_div (x:num) y = x DIV y -/
def smallnum_div (x y : Nat) := x / y

/- HOL4: smallnum_div_vec (x:num) y (witness:'a vector) = x DIV y -/
def smallnum_div_vec {α : Type} (x y : Nat) (_witness : regexp_compiler.vector α) := x / y

/- HOL4: smallnum_div_str (x:num) y (witness:mlstring) = x DIV y -/
def smallnum_div_str (x y : Nat) (_witness : mlstring) := x / y

/- HOL4: smallnum_mod (x:num) y = x MOD y -/
def smallnum_mod (x y : Nat) := x % y

/- HOL4: smallnum_mod_vec (x:num) y (witness:'a vector) = x MOD y -/
def smallnum_mod_vec {α : Type} (x y : Nat) (_witness : regexp_compiler.vector α) := x % y

/- HOL4: smallnum_mod_str (x:num) y (witness:mlstring) = x MOD y -/
def smallnum_mod_str (x y : Nat) (_witness : mlstring) := x % y

/- HOL4: smallnum_lt (x:num) y = (x < y) -/
def smallnum_lt (x y : Nat) := x < y

/- HOL4: smallnum_lt_vec (x:num) y (witness:'a vector) = (x < y) -/
def smallnum_lt_vec {α : Type} (x y : Nat) (_witness : regexp_compiler.vector α) := x < y

/- HOL4: smallnum_lt_str (x:num) y (witness:mlstring) = (x < y) -/
def smallnum_lt_str (x y : Nat) (_witness : mlstring) := x < y

/- HOL4: smallnum_le (x:num) y = (x <= y) -/
def smallnum_le (x y : Nat) := x ≤ y

/- HOL4: smallnum_le_vec (x:num) y (witness:'a vector) = (x <= y) -/
def smallnum_le_vec {α : Type} (x y : Nat) (_witness : regexp_compiler.vector α) := x ≤ y

/- HOL4: smallnum_le_str (x:num) y (witness:mlstring) = (x <= y) -/
def smallnum_le_str (x y : Nat) (_witness : mlstring) := x ≤ y

/- HOL4: smallnum_gt (x:num) y = (x > y) -/
def smallnum_gt (x y : Nat) := x > y

/- HOL4: smallnum_gt_vec (x:num) y (witness:'a vector) = (x > y) -/
def smallnum_gt_vec {α : Type} (x y : Nat) (_witness : regexp_compiler.vector α) := x > y

/- HOL4: smallnum_gt_str (x:num) y (witness:mlstring) = (x > y) -/
def smallnum_gt_str (x y : Nat) (_witness : mlstring) := x > y

/- HOL4: smallnum_ge (x:num) y = (x >= y) -/
def smallnum_ge (x y : Nat) := x ≥ y

/- HOL4: smallnum_ge_vec (x:num) y (witness:'a vector) = (x >= y) -/
def smallnum_ge_vec {α : Type} (x y : Nat) (_witness : regexp_compiler.vector α) := x ≥ y

/- HOL4: smallnum_ge_str (x:num) y (witness:mlstring) = (x >= y) -/
def smallnum_ge_str (x y : Nat) (_witness : mlstring) := x ≥ y

/- HOL4: smallnum_eq (x:num) y = (x = y) -/
def smallnum_eq (x y : Nat) := x = y

/- HOL4: smallnum_eq_vec (x:num) y (witness:'a vector) = (x = y) -/
def smallnum_eq_vec {α : Type} (x y : Nat) (_witness : regexp_compiler.vector α) := x = y

/- HOL4: smallnum_eq_str (x:num) y (witness:mlstring) = (x = y) -/
def smallnum_eq_str (x y : Nat) (_witness : mlstring) := x = y

/- HOL4: smallint_add (x:int) y = x + y -/
def smallint_add (x y : Int) := x + y

/- HOL4: smallint_add_vec (x:int) y (witness:'a vector) = x + y -/
def smallint_add_vec {α : Type} (x y : Int) (_witness : regexp_compiler.vector α) := x + y

/- HOL4: smallint_add_str (x:int) y (witness:mlstring) = x + y -/
def smallint_add_str (x y : Int) (_witness : mlstring) := x + y

/- HOL4: smallint_sub (x:int) y = x - y -/
def smallint_sub (x y : Int) := x - y

/- HOL4: smallint_sub_vec (x:int) y (witness:'a vector) = x - y -/
def smallint_sub_vec {α : Type} (x y : Int) (_witness : regexp_compiler.vector α) := x - y

/- HOL4: smallint_sub_str (x:int) y (witness:mlstring) = x - y -/
def smallint_sub_str (x y : Int) (_witness : mlstring) := x - y

/- HOL4: smallint_mul (x:int) y = x * y -/
def smallint_mul (x y : Int) := x * y

/- HOL4: smallint_mul_vec (x:int) y (witness:'a vector) = x * y -/
def smallint_mul_vec {α : Type} (x y : Int) (_witness : regexp_compiler.vector α) := x * y

/- HOL4: smallint_mul_str (x:int) y (witness:mlstring) = x * y -/
def smallint_mul_str (x y : Int) (_witness : mlstring) := x * y

/- HOL4: smallint_div (x:int) y = x / y -/
def smallint_div (x y : Int) := HOL.int_div x y

/- HOL4: smallint_div_vec (x:int) y (witness:'a vector) = x / y -/
def smallint_div_vec {α : Type} (x y : Int) (_witness : regexp_compiler.vector α) := HOL.int_div x y

/- HOL4: smallint_div_str (x:int) y (witness:mlstring) = x / y -/
def smallint_div_str (x y : Int) (_witness : mlstring) := HOL.int_div x y

/- HOL4: smallint_mod (x:int) y = x % y -/
def smallint_mod (x y : Int) := HOL.int_mod x y

/- HOL4: smallint_mod_vec (x:int) y (witness:'a vector) = x % y -/
def smallint_mod_vec {α : Type} (x y : Int) (_witness : regexp_compiler.vector α) := HOL.int_mod x y

/- HOL4: smallint_mod_str (x:int) y (witness:mlstring) = x % y -/
def smallint_mod_str (x y : Int) (_witness : mlstring) := HOL.int_mod x y

/- HOL4: smallint_lt (x:int) y = (x < y) -/
def smallint_lt (x y : Int) := x < y

/- HOL4: smallint_lt_vec (x:int) y (witness:'a vector) = (x < y) -/
def smallint_lt_vec {α : Type} (x y : Int) (_witness : regexp_compiler.vector α) := x < y

/- HOL4: smallint_lt_str (x:int) y (witness:mlstring) = (x < y) -/
def smallint_lt_str (x y : Int) (_witness : mlstring) := x < y

/- HOL4: smallint_le (x:int) y = (x <= y) -/
def smallint_le (x y : Int) := x ≤ y

/- HOL4: smallint_le_vec (x:int) y (witness:'a vector) = (x <= y) -/
def smallint_le_vec {α : Type} (x y : Int) (_witness : regexp_compiler.vector α) := x ≤ y

/- HOL4: smallint_le_str (x:int) y (witness:mlstring) = (x <= y) -/
def smallint_le_str (x y : Int) (_witness : mlstring) := x ≤ y

/- HOL4: smallint_gt (x:int) y = (x > y) -/
def smallint_gt (x y : Int) := x > y

/- HOL4: smallint_gt_vec (x:int) y (witness:'a vector) = (x > y) -/
def smallint_gt_vec {α : Type} (x y : Int) (_witness : regexp_compiler.vector α) := x > y

/- HOL4: smallint_gt_str (x:int) y (witness:mlstring) = (x > y) -/
def smallint_gt_str (x y : Int) (_witness : mlstring) := x > y

/- HOL4: smallint_ge (x:int) y = (x >= y) -/
def smallint_ge (x y : Int) := x ≥ y

/- HOL4: smallint_ge_vec (x:int) y (witness:'a vector) = (x >= y) -/
def smallint_ge_vec {α : Type} (x y : Int) (_witness : regexp_compiler.vector α) := x ≥ y

/- HOL4: smallint_ge_str (x:int) y (witness:mlstring) = (x >= y) -/
def smallint_ge_str (x y : Int) (_witness : mlstring) := x ≥ y

/- HOL4: smallint_eq (x:int) y = (x = y) -/
def smallint_eq (x y : Int) := x = y

/- HOL4: smallint_eq_vec (x:int) y (witness:'a vector) = (x = y) -/
def smallint_eq_vec {α : Type} (x y : Int) (_witness : regexp_compiler.vector α) := x = y

/- HOL4: smallint_eq_str (x:int) y (witness:mlstring) = (x = y) -/
def smallint_eq_str (x y : Int) (_witness : mlstring) := x = y

/- HOL4: toChar digit = if digit < 10 then CHR (ORD #"0" + digit)
  else CHR (ORD #"A" + digit - 10) -/
def toChar (digit : Nat) : char :=
  if digit < 10 then CHR (ORD (chr '0') + digit) else CHR (ORD (chr 'A') + digit - 10)

/- HOL4: exp_for_dec_enc = 8n -/
def exp_for_dec_enc : Nat := 8

/- HOL4: padLen_DEC = exp_for_dec_enc -/
def padLen_DEC := exp_for_dec_enc

/- HOL4: maxSmall_DEC = 10n ** exp_for_dec_enc -/
def maxSmall_DEC : Nat := 10 ^ exp_for_dec_enc

/- HOL4: num_to_chars i 0 k acc = num_to_chars (i DIV ^exp_tm)
        exp_for_dec_enc ((i MOD ^exp_tm) + k) acc /\
  num_to_chars i (SUC j) k acc = (if k < 10 /\ i = 0 then toChar k :: acc
        else num_to_chars i j (k DIV 10) (toChar (k MOD 10) :: acc)) -/
def num_to_chars (i j k : Nat) (acc : HOL.string) :=
  num_to_dec_string (k + i * 10 ^ j) ++ acc

/- HOL4: int_to_string neg_char i =
    (if 0i <= i
        then implode (num_to_chars (Num i) 0 0 [])
        else implode (neg_char :: num_to_chars (Num (ABS i)) 0 0 [])) -/
def int_to_string (neg_char : char) (i : Int) : mlstring :=
  if 0 ≤ i then implode (num_to_chars (Num i) 0 0 [])
  else implode (neg_char :: num_to_chars i.natAbs 0 0 [])

/- HOL4: toString i = int_to_string #"~" i -/
def toString : Int → mlstring := int_to_string (chr '~')

/- HOL4: num_to_str (n:num) = toString (&n) -/
def num_to_str (n : Nat) : mlstring := mlint.toString (n : Int)

/- HOL4: fromChar_unsafe char = ORD char - ORD #"0" -/
def fromChar_unsafe (c : char) := ORD c - ORD (chr '0')

/- HOL4: fromChar char =
    case char of
      | #"0" => SOME 0n
      | #"1" => SOME 1n
      | #"2" => SOME 2n
      | #"3" => SOME 3n
      | #"4" => SOME 4n
      | #"5" => SOME 5n
      | #"6" => SOME 6n
      | #"7" => SOME 7n
      | #"8" => SOME 8n
      | #"9" => SOME 9n
      | _    => NONE -/
def fromChar (c : char) : Option Nat :=
  if isDigit c then some (fromChar_unsafe c) else none

/- HOL4: fromChars_range_unsafe l 0       str = 0 ∧
  fromChars_range_unsafe l (SUC n) str =
    fromChars_range_unsafe l n str * 10 + fromChar_unsafe (strsub str (l + n)) -/
def fromChars_range_unsafe (l : Nat) : Nat → mlstring → Nat
  | 0, _ => 0
  | n+1, s => fromChars_range_unsafe l n s * 10 + fromChar_unsafe (strsub s (l + n))

/- HOL4: fromChars_range l 0       str = SOME 0 ∧
  fromChars_range l (SUC n) str =
    let rest = OPTION_MAP ($* 10n) (fromChars_range l n str) and
        head = fromChar (strsub str (l + n))
    in OPTION_MAP2 $+ rest head -/
def fromChars_range (l : Nat) : Nat → mlstring → Option Nat
  | 0, _ => some 0
  | n+1, s => OPTION_MAP2 (· + ·) ((fromChars_range l n s).map (· * 10))
      (fromChar (strsub s (l + n)))

/- HOL4: fromChars_unsafe 0 str = 0n ∧ 
  fromChars_unsafe n str =
    if n ≤ padLen_DEC
    then fromChars_range_unsafe 0 n str
    else let n'    = n - padLen_DEC;
             front = fromChars_unsafe n' str * maxSmall_DEC;
             back  = fromChars_range_unsafe n' padLen_DEC str
         in front + back -/
def fromChars_unsafe (n : Nat) (s : mlstring) : Nat :=
  if n = 0 then 0
  else if n ≤ padLen_DEC then fromChars_range_unsafe 0 n s
  else
    let k := n - padLen_DEC
    fromChars_unsafe k s * maxSmall_DEC + fromChars_range_unsafe k padLen_DEC s
termination_by n
decreasing_by simp_all [padLen_DEC, exp_for_dec_enc] <;> omega

/- HOL4: fromChars 0 str = NONE ∧ 
  fromChars n str =
    if n ≤ padLen_DEC
    then fromChars_range 0 n str
    else let n'    = n - padLen_DEC;
             front = OPTION_MAP ($* maxSmall_DEC) (fromChars n' str);
             back  = fromChars_range n' padLen_DEC str
         in OPTION_MAP2 $+ front back -/
def fromChars (n : Nat) (s : mlstring) : Option Nat :=
  if n = 0 then none
  else if n ≤ padLen_DEC then fromChars_range 0 n s
  else
    let k := n - padLen_DEC
    OPTION_MAP2 (· + ·) ((fromChars k s).map (· * maxSmall_DEC)) (fromChars_range k padLen_DEC s)
termination_by n
decreasing_by simp_all [padLen_DEC, exp_for_dec_enc] <;> omega

/- HOL4: fromString_unsafe str =
    if strlen str = 0
    then 0i
    else if strsub str 0 = #"~"
      then ~&fromChars_unsafe (strlen str - 1)
                              (substring str 1 (strlen str - 1))
      else &fromChars_unsafe (strlen str) str -/
def fromString_unsafe (s : mlstring) : Int :=
  let n := strlen s
  if n = 0 then 0 else if strsub s 0 = chr '~' then
    -(fromChars_unsafe (n - 1) (substring s 1 (n - 1)) : Int)
  else (fromChars_unsafe n s : Int)

/- HOL4: fromString str =
    if strlen str = 0
    then (NONE : int option)
    else if strsub str 0 = #"~" ∨
            strsub str 0 = #"-"
      then OPTION_MAP ($~ o $&)
             (fromChars (strlen str - 1)
                        (substring str 1 (strlen str - 1)))
    else if strsub str 0 = #"+"
      then OPTION_MAP $&
             (fromChars (strlen str - 1)
                        (substring str 1 (strlen str - 1)))
      else OPTION_MAP $& (fromChars (strlen str) str) -/
def fromString (s : mlstring) : Option Int :=
  let n := strlen s
  let tail := fun () => fromChars (n - 1) (substring s 1 (n - 1))
  if n = 0 then none else if strsub s 0 = chr '~' ∨ strsub s 0 = chr '-' then
    (tail ()).map (fun x => -(x : Int))
  else if strsub s 0 = chr '+' then (tail ()).map Int.ofNat
  else (fromChars n s).map Int.ofNat

/- HOL4: fromNatString str =
    case fromString str of
      NONE => NONE
    | SOME i => if 0 <= i then SOME (Num i) else NONE -/
def fromNatString (s : mlstring) := (fromString s).bind fun i =>
  if 0 ≤ i then some (Num i) else none

/- HOL4: int_cmp i (j:int) = if i < j then LESS else
                      if j < i then GREATER else EQUAL -/
def int_cmp (i j : Int) : ordering :=
  if i < j then .LESS else if j < i then .GREATER else .EQUAL

/- HOL4: num_gcd a b = if a = 0n then b else num_gcd (b MOD a) a -/
def num_gcd := HOL.gcd

/- HOL4: int_gcd (m:int) (n:int) = & num_gcd (Num (ABS m)) (Num (ABS n)) :int -/
def int_gcd (m n : Int) : Int := (num_gcd m.natAbs n.natAbs : Nat)

set_option autoImplicit false

end mlint

namespace Aux.M3PartC
open HOL

theorem num_nat (n : Nat) : Num (n : Int) = n := by
  have h := Classical.epsilon_spec (p := fun k : Nat => (n : Int) = (k : Int)) ⟨n, rfl⟩
  exact (Int.ofNat_inj.mp h).symm

theorem num_abs (i : Int) : Num (ABS i) = i.natAbs := by
  have h : ABS i = (i.natAbs : Int) := by
    cases i <;> simp [ABS] <;> omega
  rw [h, num_nat]

theorem decimal_nonempty (n : Nat) : num_to_dec_string n ≠ [] := by
  simp only [num_to_dec_string, n2s, List.reverse_eq_nil_iff, List.map_eq_nil_iff]
  rw [n2l]
  split <;> simp

theorem decimal_digits (n : Nat) : ∀ c ∈ num_to_dec_string n, isDigit c := by
  intro c hc
  change c ∈ ((n2l 10 n).map HEX).reverse at hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
  have bound := Aux.n2l_lt 10 (by decide) n d hd
  rw [HEX, if_pos bound]
  simp [isDigit, CHR, ORD, show 48 + d < 256 by omega]
  <;> omega

theorem decimal_roundtrip (n : Nat) : num_from_dec_string (num_to_dec_string n) = n := by
  simp only [num_from_dec_string, num_to_dec_string, s2n, n2s, List.reverse_reverse, List.map_map]
  rw [List.map_congr_left (l := n2l 10 n) (f := UNHEX ∘ HEX) (g := id) (fun d hd => Aux.UNHEX_HEX d (by have := Aux.n2l_lt 10 (by decide) n d hd; omega))]
  simpa using Aux.l2n_n2l 10 (by decide) n

end Aux.M3PartC

namespace mlint
open HOL mlstring

/- HOL4: d < 16 ⇒ (toChar d = HEX d) -/
theorem toChar_HEX :
    ∀ d, d < 16 → toChar d = HEX d := by
  intro d h
  have h0 : ORD (chr '0') = 48 := rfl
  have hA : ORD (chr 'A') = 65 := rfl
  by_cases hd : d < 10 <;> simp [toChar, HEX, h0, hA, h, hd]
  congr 1 <;> omega

/- HOL4: padLen_DEC = 8 -/
theorem padLen_DEC_eq :
    padLen_DEC = 8 := by
  rfl

/- HOL4: maxSmall_DEC = 100000000 -/
theorem maxSmall_DEC_def :
    maxSmall_DEC = 100000000 := by
  rfl

/- HOL4: y MOD n = 0n ==> (x + y < n <=> x < n /\ y = 0) -/
theorem add_lt_divisible_iff :
    ∀ (y : Nat) n x, y % n = 0 → (x + y < n ↔ x < n ∧ y = 0) := by
  intro y n x h
  constructor
  · intro hx
    rw [Nat.mod_eq_of_lt (by omega)] at h
    exact ⟨by omega, h⟩
  · rintro ⟨hx, rfl⟩
    simpa using hx

/- HOL4: !i j k acc.
    num_to_chars i j k acc =
    num_to_dec_string (k + (i * (10 ** j))) ++ acc -/
theorem num_to_chars_thm :
    ∀ i j k acc, num_to_chars i j k acc = STRCAT (HOL.num_to_dec_string (k + i * 10 ^ j)) acc := by
  intros; rfl

/- HOL4: ∀i. toString i =
      if 0 ≤ i then implode (num_to_chars (Num i) 0 0 "") else implode (STRING #"~" (num_to_chars (Num (ABS i)) 0 0 "")) -/
theorem toString_def :
    ∀ i, mlint.toString i = (if 0 ≤ i then implode (num_to_chars (Num i) 0 0 (HOL.lit "")) else implode (STRING
      (HOL.chr '~') (num_to_chars (Num (ABS i)) 0 0 (HOL.lit "")))) := by
  intro i
  rw [Aux.M3PartC.num_abs]
  rfl

/- HOL4: int_to_string neg_char i =
  implode ((if i < 0i then [neg_char] else []) ++ num_to_dec_string (Num (ABS i))) -/
theorem int_to_string_thm :
    ∀ neg_char i, int_to_string neg_char i = implode ((if i < 0 then [neg_char] else []) ++ HOL.num_to_dec_string
      (Num (ABS i))) := by
  intro c i
  rw [Aux.M3PartC.num_abs]
  cases i with
  | ofNat n => simp [int_to_string, num_to_chars, Aux.M3PartC.num_nat]
  | negSucc n => simp [int_to_string, num_to_chars]

/- HOL4: toString i = implode ((if i < 0i then "~" else "") ++ num_to_dec_string (Num (ABS i))) -/
theorem toString_thm :
    ∀ i, mlint.toString i = implode ((if i < 0 then (HOL.lit "~") else (HOL.lit "")) ++ HOL.num_to_dec_string (Num
      (ABS i))) := by
  exact int_to_string_thm (chr '~')

/- HOL4: num_to_str n = implode (num_to_dec_string n) -/
theorem num_to_str_thm :
    ∀ n, num_to_str n = implode (HOL.num_to_dec_string n) := by
  intro n
  simp [num_to_str, mlint.toString, int_to_string, num_to_chars, Aux.M3PartC.num_nat]

/- HOL4: ∀char. isDigit char ⇒ fromChar char = SOME (fromChar_unsafe char) -/
theorem fromChar_eq_unsafe :
    ∀ char, isDigit char → fromChar char = some (fromChar_unsafe char) := by
  intro c h; simp [fromChar, h]

/- HOL4: ∀str l r. EVERY isDigit str ∧ l + r <= STRLEN str ⇒
     fromChars_range l r (strlit str) =
     SOME (fromChars_range_unsafe l r (strlit str)) -/
theorem fromChars_range_eq_unsafe :
    ∀ str l r, EVERY isDigit str ∧ l + r ≤ STRLEN str → fromChars_range l r (implode str) = some (fromChars_range_unsafe
      l r (implode str)) := by
  intro xs l r ⟨digits, bound⟩
  induction r with
  | zero => rfl
  | succ r ih =>
    have hb : l + r < xs.length := by change l + (r+1) ≤ xs.length at bound; omega
    have hd : isDigit (strsub (implode xs) (l+r)) := by
      rw [strsub, Aux.EL_eq _ _ hb]
      exact (Aux.EVERY_iff _ _).1 digits _ (List.getElem_mem ..)
    simp [fromChars_range, fromChars_range_unsafe, ih (by omega), fromChar_eq_unsafe _ hd, OPTION_MAP2]

/- HOL4: ∀n s. EVERY isDigit (explode s) ∧ n ≤ strlen s ∧ n ≥ 1 ⇒
    fromChars n s = SOME (fromChars_unsafe n s) -/
theorem fromChars_eq_unsafe :
    ∀ n s, EVERY isDigit (explode s) ∧ n ≤ strlen s ∧ n ≥ 1 → fromChars n s = some (fromChars_unsafe n s) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨xs⟩ ⟨digits,bound,pos⟩
    rw [explode_thm] at digits
    change n ≤ xs.length at bound
    rw [fromChars, fromChars_unsafe]
    simp only [if_neg (show n ≠ 0 by omega)]
    by_cases hn : n ≤ padLen_DEC
    · simp only [if_pos hn]
      exact fromChars_range_eq_unsafe xs 0 n ⟨digits,by simpa using bound⟩
    · simp only [if_neg hn]
      have hk : n - padLen_DEC < n := by rw [padLen_DEC_eq] at *; omega
      rw [ih _ hk (implode xs) ⟨by rwa [explode_thm], by change n-padLen_DEC ≤ xs.length; omega, by omega⟩,
        fromChars_range_eq_unsafe xs _ _ ⟨digits, by change n-padLen_DEC+padLen_DEC ≤ xs.length; omega⟩]
      rfl

/- HOL4: ∀m r s. r ≤ m ⇒
    fromChars_range_unsafe 0 r s =
      fromChars_range_unsafe 0 r (substring s 0 m) -/
theorem fromChars_range_unsafe_0_substring_thm :
    ∀ m r s, r ≤ m → fromChars_range_unsafe 0 r s = fromChars_range_unsafe 0 r (substring s 0 m) := by
  intro m r s h
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [fromChars_range_unsafe, Nat.zero_add, strsub_substring_0_thm r m s (by omega), ih (by omega)]

/- HOL4: ∀m n s. m ≠ 0 ∧ m < n
    ⇒ fromChars_range_unsafe 0 n s =
        10 ** m * fromChars_range_unsafe    0    (n - m) s
        +         fromChars_range_unsafe (n - m)    m    s -/
theorem fromChars_range_unsafe_split :
    ∀ m n s, m ≠ 0 ∧ m < n → fromChars_range_unsafe 0 n s = 10 ^ m * fromChars_range_unsafe 0 (n - m) s + fromChars_range_unsafe
      (n - m) m s := by
  intro m n s hm
  have aux (a b : Nat) : fromChars_range_unsafe 0 (a + b) s =
      10 ^ b * fromChars_range_unsafe 0 a s + fromChars_range_unsafe a b s := by
    induction b with
    | zero => simp [fromChars_range_unsafe]
    | succ b ih =>
      simp only [Nat.add_succ, fromChars_range_unsafe, Nat.zero_add, ih, Nat.pow_succ]
      change fromChars_range_unsafe 0 (a+b) s * 10 + _ = _
      rw [ih]
      simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]
  simpa [Nat.sub_add_cancel (show m ≤ n by omega)] using aux (n-m) m

/- HOL4: ∀ h. isDigit h ⇒ fromChar_unsafe h = num_from_dec_string [h] -/
theorem fromChar_unsafe_thm :
    ∀ h, isDigit h → fromChar_unsafe h = HOL.num_from_dec_string (STRING h (HOL.lit "")) := by
  intro c hc
  change ORD c - 48 = UNHEX c % 10 + 10 * 0
  unfold isDigit at hc
  rw [UNHEX, if_pos hc]
  omega

/- HOL4: ∀str. EVERY isDigit str ⇒
    fromChars_range_unsafe 0 (STRLEN str) (strlit str) =
      num_from_dec_string str -/
theorem fromChars_range_unsafe_thm :
    ∀ str, EVERY isDigit str → fromChars_range_unsafe 0 (STRLEN str) (implode str) = HOL.num_from_dec_string str := by
  intro xs hd
  have aux (k : Nat) (hk : k ≤ xs.length) : fromChars_range_unsafe 0 k (implode xs) =
      num_from_dec_string (xs.take k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hlt : k < xs.length := by omega
      have digit := (Aux.EVERY_iff _ _).1 hd xs[k] (List.getElem_mem ..)
      have hv : UNHEX xs[k] = fromChar_unsafe xs[k] := if_pos digit
      rw [fromChars_range_unsafe, Nat.zero_add, ih (by omega), strsub, Aux.EL_eq _ _ hlt,
        List.take_succ_eq_append_getElem hlt]
      simp only [num_from_dec_string, s2n, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, l2n, hv]
      unfold fromChar_unsafe isDigit at *
      change 48 ≤ ORD xs[k] ∧ ORD xs[k] ≤ 57 at digit
      change _ = (ORD xs[k] - 48) % 10 + _
      rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
      rw [show ORD (chr '0') = 48 from rfl, Nat.mul_comm (l2n _ _)]
  simpa using aux xs.length (Nat.le_refl _)

/- HOL4: ∀n s. n ≤ (strlen s) ⇒ fromChars_unsafe n s = fromChars_range_unsafe 0 n s -/
theorem fromChars_range_unsafe_eq :
    ∀ n s, n ≤ strlen s → fromChars_unsafe n s = fromChars_range_unsafe 0 n s := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hs
    rw [fromChars_unsafe]
    split
    · rename_i hz; subst n; rfl
    split
    · rfl
    · dsimp only
      rw [ih (n - padLen_DEC) (by simp [padLen_DEC_eq] at *; omega) s (by omega),
        fromChars_range_unsafe_split padLen_DEC n s ⟨by decide, by omega⟩]
      simp [maxSmall_DEC_def, padLen_DEC_eq, Nat.mul_comm]

/- HOL4: ∀str. (HD str ≠ #"~" ⇒ EVERY isDigit str) ∧
         (HD str = #"~" ⇒ EVERY isDigit (DROP 1 str)) ⇒
         fromString_unsafe (strlit str) =
           if HD str = #"~"
           then ~&num_from_dec_string (DROP 1 str)
           else &num_from_dec_string str -/
theorem fromString_unsafe_thm :
    ∀ str, (HD str ≠ (HOL.chr '~') → EVERY isDigit str) ∧ (HD str = (HOL.chr '~') →
      EVERY isDigit (DROP 1 str)) → fromString_unsafe (implode str) = (if HD str = (HOL.chr '~') then -(Int.ofNat
      (HOL.num_from_dec_string (DROP 1 str))) else (Int.ofNat (HOL.num_from_dec_string str))) := by
  intro str h
  have parse (xs : HOL.string) (hd : EVERY isDigit xs) :
      fromChars_unsafe xs.length (implode xs) = num_from_dec_string xs := by
    rw [fromChars_range_unsafe_eq xs.length (implode xs) (Nat.le_refl _), fromChars_range_unsafe_thm xs hd]
  cases str with
  | nil => simp [fromString_unsafe, strlen_implode, LENGTH, DROP, num_from_dec_string, s2n, l2n]
  | cons x xs =>
    change (x ≠ _ → _) ∧ (x = _ → EVERY isDigit xs) at h
    simp only [fromString_unsafe, strlen_implode, LENGTH, List.length_cons, Nat.succ_ne_zero,
      if_false, strsub, EL, HD, Aux.PD_substring_eq, Nat.add_sub_cancel, List.drop_succ_cons,
      List.drop_zero, List.take_length, DROP]
    by_cases he : x = chr '~'
    · simp [he, parse xs (h.2 he)]
    · simpa only [if_neg he] using congrArg Int.ofNat (parse (x::xs) (h.1 he))

/- HOL4: (EVERY isDigit (DROP 1 str') ⇒ fromChars_range_unsafe 0 (STRLEN str' − 1) (implode (DROP 1 str')) = toNum (DROP 1 str')) ∧ (EVERY isDigit (h::t) ⇒ fromChars_range_unsafe 0 (SUC (STRLEN t)) (implode (h::t)) = toNum (h::t)) -/
theorem fromChars_range_lemma :
    ∀ str' h t, (EVERY isDigit (DROP 1 str') → fromChars_range_unsafe 0 (STRLEN str' - 1) (implode (DROP 1 str'))
      = HOL.num_from_dec_string (DROP 1 str')) ∧ (EVERY isDigit (h :: t) → fromChars_range_unsafe 0 (Nat.succ
      (STRLEN t)) (implode (h :: t)) = HOL.num_from_dec_string (h :: t)) := by
  intro s h t
  constructor
  · simpa [STRLEN, DROP] using fromChars_range_unsafe_thm (DROP 1 s)
  · exact fromChars_range_unsafe_thm (h :: t)

/- HOL4: ∀str.
    str ≠ "" ∧
    (HD str ≠ #"~" ∧ HD str ≠ #"-" ∧ HD str ≠ #"+" ⇒ EVERY isDigit str) ∧
    (HD str = #"~" ∨ HD str = #"-" ∨ HD str = #"+" ⇒ EVERY isDigit (DROP 1 str) ∧ STRLEN str ≥ 2) ⇒
      fromString (strlit str) = SOME
        if HD str = #"~" ∨ HD str = #"-"
        then ~&num_from_dec_string (DROP 1 str)
        else if HD str = #"+"
        then &num_from_dec_string (DROP 1 str)
        else &num_from_dec_string str -/
theorem fromString_thm :
    ∀ str, str ≠ (HOL.lit "") ∧ (HD str ≠ (HOL.chr '~') ∧ HD str ≠ (HOL.chr '-') ∧
      HD str ≠ (HOL.chr '+') → EVERY isDigit str) ∧ (HD str = (HOL.chr '~') ∨
      HD str = (HOL.chr '-') ∨ HD str = (HOL.chr '+') → EVERY isDigit (DROP 1 str) ∧
      STRLEN str ≥ 2) → fromString (implode str) = some (if HD str = (HOL.chr '~') ∨
      HD str = (HOL.chr '-') then -(Int.ofNat (HOL.num_from_dec_string (DROP 1 str))) else if HD str = (HOL.chr
      '+') then (Int.ofNat (HOL.num_from_dec_string (DROP 1 str))) else (Int.ofNat (HOL.num_from_dec_string
      str))) := by
  intro xs
  have parse (ys : HOL.string) (hd : EVERY isDigit ys) (hne : ys ≠ []) :
      fromChars ys.length (implode ys) = some (num_from_dec_string ys) := by
    rw [fromChars_eq_unsafe, fromChars_range_unsafe_eq, fromChars_range_unsafe_thm ys hd]
    · exact Nat.le_refl _
    · exact ⟨by simpa [explode_thm] using hd, Nat.le_refl _, by cases ys <;> simp_all⟩
  cases xs with
  | nil => rintro ⟨hn, _⟩; exact False.elim (hn rfl)
  | cons x xs =>
    rintro ⟨_, plain, signed⟩
    change (x ≠ _ ∧ x ≠ _ ∧ x ≠ _ → _) at plain
    change (x = _ ∨ x = _ ∨ x = _ → EVERY isDigit xs ∧ xs.length + 1 ≥ 2) at signed
    simp only [fromString, strlen_implode, LENGTH, List.length_cons, Nat.succ_ne_zero, if_false,
      strsub, EL, HD, Nat.add_sub_cancel, Aux.PD_substring_eq, List.drop_succ_cons, List.drop_zero, List.take_length,
      DROP]
    by_cases neg : x = chr '~' ∨ x = chr '-'
    · have hs := signed (neg.elim Or.inl (fun h => Or.inr (Or.inl h)))
      simp [neg, parse xs hs.1 (by intro e; simp [e] at hs)]
    · by_cases pos : x = chr '+'
      · have hs := signed (Or.inr (Or.inr pos))
        simp only [if_neg neg, if_pos pos, parse xs hs.1 (by intro e; simp [e] at hs)]
        rfl
      · have hd := plain ⟨fun h => neg (.inl h), fun h => neg (.inr h), pos⟩
        simp only [if_neg neg, if_neg pos]
        exact congrArg (Option.map Int.ofNat) (parse (x::xs) hd (by simp))

/- HOL4: ∀str.
    str ≠ "" ∧ (HD str ≠ #"~" ∧ HD str ≠ #"-" ∧ HD str ≠ #"+" ⇒ EVERY isDigit str) ∧
    (HD str = #"~" ∨ HD str = #"-" ∨ HD str = #"+" ⇒ EVERY isDigit (DROP 1 str) ∧ STRLEN str ≥ 2) ⇒
    fromString (implode str) =
    SOME
      (if HD str = #"~" ∨ HD str = #"-" then (-&toNum (DROP 1 str))
       else if HD str = #"+" then (&toNum (DROP 1 str))
       else (&toNum str)) -/
theorem fromString_eq_unsafe :
    ∀ str, str ≠ (HOL.lit "") ∧ (HD str ≠ (HOL.chr '~') ∧ HD str ≠ (HOL.chr '-') ∧
      HD str ≠ (HOL.chr '+') → EVERY isDigit str) ∧ (HD str = (HOL.chr '~') ∨
      HD str = (HOL.chr '-') ∨ HD str = (HOL.chr '+') → EVERY isDigit (DROP 1 str) ∧
      STRLEN str ≥ 2) → fromString (implode str) = some (if HD str = (HOL.chr '~') ∨
      HD str = (HOL.chr '-') then -(Int.ofNat (HOL.num_from_dec_string (DROP 1 str))) else if HD str = (HOL.chr
      '+') then (Int.ofNat (HOL.num_from_dec_string (DROP 1 str))) else (Int.ofNat (HOL.num_from_dec_string
      str))) := by
  exact fromString_thm

/- HOL4: 0 ≤ n ⇒ fromString (strlit (num_to_dec_string (Num n))) = SOME n -/
theorem fromString_toString_Num :
    ∀ n, 0 ≤ n → fromString (implode (HOL.num_to_dec_string (Num n))) = some n := by
  intro i hi
  cases i with
  | negSucc n => omega
  | ofNat n =>
    change fromString (implode (num_to_dec_string (Num (n : Int)))) = some (n : Int)
    rw [Aux.M3PartC.num_nat]
    have hdigit : isDigit (HD (num_to_dec_string n)) := by
      cases he : num_to_dec_string n with
      | nil => exact (Aux.M3PartC.decimal_nonempty n he).elim
      | cons x xs => exact Aux.M3PartC.decimal_digits n x (by simp [he])
    have ht : HD (num_to_dec_string n) ≠ chr '~' := fun h => (by unfold isDigit; decide : ¬ isDigit (chr '~')) (h ▸ hdigit)
    have hm : HD (num_to_dec_string n) ≠ chr '-' := fun h => (by unfold isDigit; decide : ¬ isDigit (chr '-')) (h ▸ hdigit)
    have hp : HD (num_to_dec_string n) ≠ chr '+' := fun h => (by unfold isDigit; decide : ¬ isDigit (chr '+')) (h ▸ hdigit)
    have hd := (Aux.EVERY_iff _ _).2 (Aux.M3PartC.decimal_digits n)
    have hn := Aux.M3PartC.decimal_nonempty n
    have rt := Aux.M3PartC.decimal_roundtrip n
    rw [fromString_thm]
    · simp [ht, hm, hp, rt]
    · exact ⟨hn, fun _ => hd, fun h => False.elim (h.elim ht (fun q => q.elim hm hp))⟩

/- HOL4: HD (toString (i : num)) = c ==> isDigit c -/
theorem fromString_helper :
    ∀ i c, HD (HOL.num_to_dec_string i) = c → isDigit c := by
  rintro i _ rfl
  have hn := Aux.M3PartC.decimal_nonempty i
  have hd := Aux.M3PartC.decimal_digits i
  cases he : num_to_dec_string i with
  | nil => exact (hn he).elim
  | cons x xs => exact hd x (by simp [he])

/- HOL4: HD (toString (i : num)) = c ==> isDigit c -/
theorem fromString_hd :
    ∀ i c, HD (HOL.num_to_dec_string i) = c → isDigit c := by
  exact fromString_helper

/- HOL4: STRLEN (toString (i : num)) + 1 ≥ 2 -/
theorem toString_len :
    ∀ i, STRLEN (HOL.num_to_dec_string i) + 1 ≥ 2 := by
  intro i
  have h := Aux.M3PartC.decimal_nonempty i
  change (num_to_dec_string i).length + 1 ≥ 2
  cases he : num_to_dec_string i <;> simp_all

/- HOL4: ¬ (HD (toString (i:num)) = #"~") ∧
  ¬ (HD (toString (i:num)) = #"-") ∧
  ¬ (HD (toString (i:num)) = #"+") -/
theorem toString_len_1 :
    ∀ i, ¬ (HD (HOL.num_to_dec_string i) = (HOL.chr '~')) ∧ ¬ (HD (HOL.num_to_dec_string i) = (HOL.chr '-')) ∧
      ¬ (HD (HOL.num_to_dec_string i) = (HOL.chr '+')) := by
  intro i
  have h := fromString_helper i _ rfl
  constructor
  · intro e; rw [e] at h; exact (by unfold isDigit; decide : ¬ isDigit (chr '~')) h
  constructor
  · intro e; rw [e] at h; exact (by unfold isDigit; decide : ¬ isDigit (chr '-')) h
  · intro e; rw [e] at h; exact (by unfold isDigit; decide : ¬ isDigit (chr '+')) h

/- HOL4: neg_char = #"~" \/ neg_char = #"-" ==>
  fromString (int_to_string neg_char i) = SOME i -/
theorem fromString_int_to_string :
    ∀ neg_char i, neg_char = (HOL.chr '~') ∨ neg_char = (HOL.chr '-') → fromString (int_to_string neg_char i) =
      some i := by
  intro sign i hs
  cases i with
  | ofNat n =>
    simpa [int_to_string, num_to_chars] using fromString_toString_Num (n : Int) (by omega)
  | negSucc n =>
    let ds := num_to_dec_string (n+1)
    have hd : EVERY isDigit ds := (Aux.EVERY_iff _ _).2 (Aux.M3PartC.decimal_digits _)
    have hn : ds ≠ [] := Aux.M3PartC.decimal_nonempty _
    have p : num_from_dec_string ds = n+1 := Aux.M3PartC.decimal_roundtrip _
    have hneg : HD (sign :: ds) = chr '~' ∨ HD (sign :: ds) = chr '-' := hs
    simp only [int_to_string, Int.negSucc_not_nonneg, if_false, num_to_chars, Nat.pow_zero, Nat.mul_one, Nat.zero_add, List.append_nil, Int.natAbs_negSucc]
    change fromString (implode (sign :: ds)) = some (Int.negSucc n)
    rw [fromString_thm]
    · simpa [hneg, DROP, p] using (show -(Int.ofNat (n+1)) = Int.negSucc n from rfl)
    · refine ⟨List.cons_ne_nil _ _, ?_, fun _ => ⟨hd, ?_⟩⟩
      · rintro ⟨a,b,_⟩; exact False.elim (hneg.elim a b)
      · exact toString_len _

/- HOL4: !i:int. fromString (toString i) = SOME i -/
theorem fromString_toString :
    ∀ i, fromString (mlint.toString i) = some i := by
  intro i
  exact fromString_int_to_string _ i (Or.inl rfl)

/- HOL4: !n:num. fromNatString (toString n) = SOME n -/
theorem fromNatString_toString :
    ∀ n, fromNatString (num_to_str n) = some n := by
  intro n
  simp [fromNatString, num_to_str, fromString_toString, Aux.M3PartC.num_nat]

/- HOL4: IS_SOME (fromChar c) ⇔ isDigit c -/
theorem fromChar_IS_SOME_IFF :
    ∀ c, IS_SOME (fromChar c) ↔ isDigit c := by
  intro c
  by_cases h : isDigit c <;> simp [fromChar, h, IS_SOME]

/- HOL4: ∀s x y. (x + y ≤ strlen s) ⇒ (IS_SOME (fromChars_range x y s) ⇔ EVERY isDigit (TAKE y (DROP x (explode s)))) -/
theorem fromChars_range_IS_SOME_IFF :
    ∀ s x y, x + y ≤ strlen s → (IS_SOME (fromChars_range x y s) ↔ EVERY isDigit (TAKE y (DROP x (explode s)))) := by
  rintro ⟨xs⟩ x y hy
  rw [explode_thm]
  change x + y ≤ xs.length at hy
  induction y with
  | zero => simp [fromChars_range, IS_SOME, EVERY, TAKE]
  | succ y ih =>
    have h : y < (xs.drop x).length := by simp; omega
    have hxy : x + y < xs.length := by omega
    have key : EVERY isDigit ((xs.drop x).take (y+1)) ↔
        EVERY isDigit ((xs.drop x).take y) ∧ isDigit (strsub (implode xs) (x+y)) := by
      rw [List.take_succ_eq_append_getElem h, strsub, Aux.EL_eq _ _ hxy]
      simp [Aux.EVERY_iff, List.getElem_drop]
      grind
    change IS_SOME _ ↔ EVERY isDigit ((xs.drop x).take (y+1))
    rw [key, ← ih (by omega)]
    rw [fromChars_range]
    cases ha : fromChars_range x y (implode xs) <;>
      by_cases hd : isDigit (strsub (implode xs) (x+y)) <;>
      simp [fromChar, hd, OPTION_MAP2, IS_SOME]

/- HOL4: ∀n s. n ≤ strlen s ∧ n ≥ 1 ⇒ (IS_SOME (fromChars n s) ⇔ EVERY isDigit (TAKE n (explode s))) -/
theorem fromChars_IS_SOME_IFF :
    ∀ n s, n ≤ strlen s ∧ n ≥ 1 → (IS_SOME (fromChars n s) ↔ EVERY isDigit (TAKE n (explode s))) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s ⟨bound, pos⟩
    rw [fromChars, if_neg (by omega)]
    split
    · simpa [DROP] using fromChars_range_IS_SOME_IFF s 0 n (by simpa using bound)
    · rename_i hn
      let k := n-padLen_DEC
      have he : k+padLen_DEC = n := by dsimp [k]; omega
      have hk : k < n := by dsimp [k]; rw [padLen_DEC_eq] at *; omega
      have ha := ih k hk s ⟨by omega, by dsimp [k]; omega⟩
      have hb := fromChars_range_IS_SOME_IFF s k padLen_DEC (by omega)
      have hl : TAKE n (explode s) = TAKE k (explode s) ++ TAKE padLen_DEC (DROP k (explode s)) := by
        rw [← he]
        exact (List.take_add ..)
      rw [hl]
      have combine (a b : HOL.string) : EVERY isDigit (a++b) ↔ EVERY isDigit a ∧ EVERY isDigit b := by
        simp [Aux.EVERY_iff]
        grind
      rw [combine, ← ha, ← hb]
      change IS_SOME (OPTION_MAP2 _ ((fromChars k s).map _) (fromChars_range k padLen_DEC s)) ↔ _
      cases fromChars k s <;> cases fromChars_range k padLen_DEC s <;> simp [IS_SOME, OPTION_MAP2]

/- HOL4: ~isDigit c /\ c <> #"+" /\ c <> #"~" /\ c <> #"-" ==>
   fromString (implode (STRING c x)) = NONE -/
theorem fromString_EQ_NONE :
    ∀ c x, ¬ isDigit c ∧ c ≠ (HOL.chr '+') ∧ c ≠ (HOL.chr '~') ∧ c ≠ (HOL.chr '-') →
      fromString (implode (STRING c x)) = none := by
  rintro c xs ⟨hd,hp,ht,hm⟩
  let ys := c :: xs
  have hs := fromChars_IS_SOME_IFF ys.length (implode ys) ⟨Nat.le_refl _, by simp [ys]⟩
  have hn : fromChars ys.length (implode ys) = none := by
    cases h : fromChars ys.length (implode ys) with
    | none => rfl
    | some n =>
      have he := hs.1 (by rw [h]; trivial)
      simp [explode_thm, TAKE, ys, EVERY, hd] at he
  have hn' : fromChars (xs.length+1) (implode (c::xs)) = none := hn
  simp [fromString, strlen_implode, LENGTH, STRING, strsub, EL, HD, hp, ht, hm, hn']

/- HOL4: TotOrd int_cmp -/
theorem TotOrd_int_cmp :
    TotOrd int_cmp := by
  unfold TotOrd
  constructor
  · intro a b; unfold int_cmp; repeat' split <;> simp_all <;> omega
  constructor
  · intro a b; unfold int_cmp; repeat' split <;> simp_all <;> omega
  · have less (a b : Int) : int_cmp a b = .LESS ↔ a < b := by
      unfold int_cmp
      repeat' split <;> simp_all
    intro a b c h k
    exact (less _ _).2 (Int.lt_trans ((less _ _).1 h) ((less _ _).1 k))

/- HOL4: num_gcd = gcd -/
theorem num_gcd_eq_gcd :
    num_gcd = HOL.gcd := by
  rfl

/- HOL4: num_to_str n0 = num_to_str n1 ⇔ n0 = n1:num -/
theorem num_to_str_11 :
    ∀ n0 n1, num_to_str n0 = num_to_str n1 ↔ n0 = n1 := by
  intro n m
  constructor
  · intro h
    have := congrArg fromNatString h
    simpa [fromNatString_toString] using this
  · rintro rfl; rfl

/- HOL4: num_to_str (i:num) = strlit s ⇒ s ≠ "" -/
theorem num_to_str_not_nil :
    ∀ i s, num_to_str i = implode s → s ≠ (HOL.lit "") := by
  intro i s h
  rw [num_to_str_thm] at h
  cases h
  exact Aux.M3PartC.decimal_nonempty i

/- HOL4: i < 10 ⇒ 48 ≤ ORD (HEX (i:num)) -/
theorem ORD_HEX_BOUND1 :
    ∀ i, i < 10 → 48 ≤ ORD (HEX i) := by
  intro i hi
  simp [HEX, hi, ORD, CHR, show 48 + i < 256 by omega]

/- HOL4: i < 10 ⇒ ORD (HEX (i:num)) ≤ 57 -/
theorem ORD_HEX_BOUND2 :
    ∀ i, i < 10 → ORD (HEX i) ≤ 57 := by
  intro i hi
  simp [HEX, hi, ORD, CHR, show 48 + i < 256 by omega]
  <;> omega

/- HOL4: num_to_str (i:num) = strlit s ⇒ EVERY (λx. 48 ≤ ORD x ∧ ORD x ≤ 57) s -/
theorem num_to_str_every :
    ∀ i s, num_to_str i = implode s → EVERY (fun x => 48 ≤ ORD x ∧ ORD x ≤ 57) s := by
  intro i s h
  rw [num_to_str_thm] at h
  cases h
  exact (Aux.EVERY_iff _ _).2 (Aux.M3PartC.decimal_digits i)

/- HOL4: toString (i:num) = strlit s ⇒
  ∃x xs. s = x :: xs ∧ 48 ≤ ORD x ∧ ORD x ≤ 57 ∧ EVERY (λx. 48 ≤ ORD x ∧ ORD x ≤ 57) xs -/
theorem num_to_str_imp_cons :
    ∀ i s, num_to_str i = implode s → (∃ x xs, s = STRING x xs ∧ 48 ≤ ORD x ∧ ORD x ≤ 57 ∧
      EVERY (fun x => 48 ≤ ORD x ∧ ORD x ≤ 57) xs) := by
  intro i s hs
  have hn := num_to_str_not_nil i s hs
  have hd := num_to_str_every i s hs
  cases s with
  | nil => exact False.elim (hn rfl)
  | cons x xs => exact ⟨x, xs, rfl, hd.1.1, hd.1.2, hd.2⟩

/- HOL4: STRCAT s1 (STRING x1 xs1) = STRCAT s2 (STRING x2 xs2) ∧
  toString n1 = strlit s1 ∧
  toString n2 = strlit s2 ∧
  ~(48 ≤ ORD x1 ∧ ORD x1 ≤ 57) ∧
  ~(48 ≤ ORD x2 ∧ ORD x2 ≤ 57) ⇒
  n1 = n2 ∧ x1::xs1 = x2::xs2 -/
theorem num_to_str_APPEND_11 :
    ∀ s1 x1 xs1 s2 x2 xs2 n1 n2, STRCAT s1 (STRING x1 xs1) = STRCAT s2 (STRING x2 xs2) ∧
      num_to_str n1 = implode s1 ∧ num_to_str n2 = implode s2 ∧ ¬ (48 ≤ ORD x1 ∧
      ORD x1 ≤ 57) ∧ ¬ (48 ≤ ORD x2 ∧ ORD x2 ≤ 57) → n1 = n2 ∧ STRING x1 xs1 = STRING x2 xs2 := by
  rintro s1 x1 xs1 s2 x2 xs2 n1 n2 ⟨h,hn1,hn2,hx1,hx2⟩
  let D := fun c => 48 ≤ ORD c ∧ ORD c ≤ 57
  have split_at (l : HOL.string) (x : char) (xs : HOL.string) (hd : EVERY D l) (hx : ¬ D x) :
      (l ++ x :: xs).takeWhile (fun c => decide (D c)) = l := by
    induction l with
    | nil => simp [hx]
    | cons a l ih =>
      obtain ⟨ha,hl⟩ := hd
      simp [ha, ih hl]
  change s1 ++ x1 :: xs1 = s2 ++ x2 :: xs2 at h
  have hs := congrArg (List.takeWhile (fun c => decide (D c))) h
  rw [split_at s1 x1 xs1 (num_to_str_every _ _ hn1) hx1,
      split_at s2 x2 xs2 (num_to_str_every _ _ hn2) hx2] at hs
  subst s2
  exact ⟨(num_to_str_11 _ _).1 (hn1.trans hn2.symm), List.append_cancel_left h⟩

end mlint

end
