/-
  HOL4 library: fcp (dimindex), words, integer_word, bitstring (v2w), alignment, byte.
  HOL4 `'a word` is `HOL.word α := BitVec (dimindex α)`. HOL4 numeric types (:8, :64, ...) are
  `Fin n` (so `dimindex (Fin n) = n` for `n ≥ 1`). Word literals `5w` are Lean numerals `(5 : word α)`.
-/
import CakeML.Prelude.Int
import CakeML.Prelude.PredSet
open Classical

noncomputable section

namespace HOL

/- HOL4: fcp$dimindex: dimindex (:'a) = if FINITE univ(:'a) then CARD univ(:'a) else 1
   (HOL4 types are nonempty, so this is >= 1; `max 1` keeps that true for empty Lean types). -/
def dimindex (α : Type) : Nat :=
  if FINITE (UNIV : set α) then max 1 (CARD (UNIV : set α)) else 1

/- HOL4: words$word (type 'a word = bool[('a)], the finite cartesian product of dimindex(:'a) bits) -/
abbrev word (α : Type) : Type := BitVec (dimindex α)

/- HOL4 numeric type abbreviations used by CakeML -/
abbrev word1 := word (Fin 1)
abbrev word8 := word (Fin 8)
abbrev word32 := word (Fin 32)
abbrev word64 := word (Fin 64)

/- HOL4: words$dimword: dimword (:'a) = 2 ** dimindex (:'a) -/
def dimword (α : Type) : Nat := 2 ^ dimindex α
/- HOL4: words$INT_MIN: INT_MIN (:'a) = 2 ** (dimindex(:'a) - 1) -/
def INT_MIN (α : Type) : Nat := 2 ^ (dimindex α - 1)
/- HOL4: words$INT_MAX: INT_MAX (:'a) = INT_MIN (:'a) - 1 -/
def INT_MAX (α : Type) : Nat := INT_MIN α - 1
/- HOL4: words$UINT_MAX: UINT_MAX (:'a) = dimword (:'a) - 1 -/
def UINT_MAX (α : Type) : Nat := dimword α - 1

/- HOL4: words$n2w: n2w n = FCP i. BIT i n  (i.e. n MOD dimword) -/
abbrev n2w {α : Type} (n : Nat) : word α := BitVec.ofNat (dimindex α) n
/- HOL4: words$w2n: w2n w = SUM (dimindex(:'a)) (\i. SBIT (w ' i) i) -/
abbrev w2n {α : Type} (w : word α) : Nat := w.toNat
/- HOL4: words$w2w: w2w (w:'a word) = n2w (w2n w) : 'b word -/
def w2w {α β : Type} (w : word α) : word β := n2w (w2n w)
/- HOL4: words$word_T (UINT_MAXw): word_T = n2w (UINT_MAX(:'a)) -/
def word_T {α : Type} : word α := n2w (UINT_MAX α)
abbrev UINT_MAXw {α : Type} : word α := word_T
/- HOL4: words$word_L (INT_MINw): word_L = n2w (INT_MIN(:'a)) -/
def word_L {α : Type} : word α := n2w (INT_MIN α)
/- HOL4: words$word_H (INT_MAXw): word_H = n2w (INT_MAX(:'a)) -/
def word_H {α : Type} : word α := n2w (INT_MAX α)

/- HOL4: word arithmetic and logic (words$word_add (+), word_sub (-), word_mul ( * ), word_2comp (unary -),
   word_1comp (~), word_and (&&), word_or (||), word_xor (??, ⊕)). All are the BitVec operations. -/
abbrev word_add {α : Type} (a b : word α) : word α := a + b
abbrev word_sub {α : Type} (a b : word α) : word α := a - b
abbrev word_mul {α : Type} (a b : word α) : word α := a * b
abbrev word_2comp {α : Type} (a : word α) : word α := -a
abbrev word_1comp {α : Type} (a : word α) : word α := ~~~a
abbrev word_and {α : Type} (a b : word α) : word α := a &&& b
abbrev word_or {α : Type} (a b : word α) : word α := a ||| b
abbrev word_xor {α : Type} (a b : word α) : word α := a ^^^ b
/- HOL4: words$word_lsl (<<): w << n = FCP i. i < dimindex(:'a) /\ n <= i /\ w ' (i - n) -/
abbrev word_lsl {α : Type} (w : word α) (n : Nat) : word α := w <<< n
/- HOL4: words$word_lsr (>>>): w >>> n = FCP i. i + n < dimindex(:'a) /\ w ' (i + n) -/
abbrev word_lsr {α : Type} (w : word α) (n : Nat) : word α := w >>> n
/- HOL4: words$word_asr (>>): w >> n = FCP i. if dimindex(:'a) <= i + n then word_msb w else w ' (i + n) -/
abbrev word_asr {α : Type} (w : word α) (n : Nat) : word α := BitVec.sshiftRight w n
/- HOL4: words$word_ror (#>>): w #>> x = FCP i. w ' ((x + i) MOD dimindex(:'a)) -/
abbrev word_ror {α : Type} (w : word α) (n : Nat) : word α := BitVec.rotateRight w n
/- HOL4: words$word_rol (#<<): w #<< x = w #>> (dimindex(:'a) - x MOD dimindex(:'a)) -/
def word_rol {α : Type} (w : word α) (n : Nat) : word α := word_ror w (dimindex α - n % dimindex α)

local instance dimindex_fin_nonempty (α : Type) : Nonempty (Fin (dimindex α)) :=
  ⟨⟨0, by unfold dimindex; split <;> omega⟩⟩
/- HOL4: fcp$finite_index: finite_index = @f:num->'a. !x:'a. ?!n. n < dimindex(:'a) /\ f n = x.
   A bit of a HOL4 word is named by an element of the index type, and `finite_index i` is such an element also for
   i >= dimindex(:'a), but HOL4 can't prove which. Here the element is a position below `dimindex α`; only positions outside use it. -/
opaque finite_index {α : Type} : Nat → Fin (dimindex α)
/- HOL4: fcp$fcp_index (written w ' i): fcp_index x i = dest_cart x (finite_index i): bit i of w.
   For i >= dimindex(:'a) it is some bit of w, the same position for every w. -/
def fcp_index {α : Type} (w : word α) (i : Nat) : Prop :=
  if i < dimindex α then w.getLsbD i = true else w.getLsbD (finite_index (α := α) i).val = true
/- HOL4: words$word_msb: word_msb w = w ' (dimindex(:'a) - 1) -/
def word_msb {α : Type} (w : word α) : Prop := fcp_index w (dimindex α - 1)
/- HOL4: words$word_lsb: word_lsb w = w ' 0 -/
def word_lsb {α : Type} (w : word α) : Prop := fcp_index w 0
/- HOL4: words$word_bit: word_bit b w = b <= dimindex(:'a) - 1 /\ w ' b -/
def word_bit {α : Type} (b : Nat) (w : word α) : Prop := b ≤ dimindex α - 1 ∧ fcp_index w b
/- HOL4: fcp$FCP_UPDATE (written (a :+ b) w): (a :+ b) = \m. FCP c. if a = c then b else m ' c -/
def FCP_UPDATE {α : Type} (a : Nat) (b : Prop) (w : word α) : word α :=
  if a < dimindex α then (if b then w ||| ((1 : word α) <<< a) else w &&& ~~~((1 : word α) <<< a)) else w

/- HOL4: words$word_lo (<+), word_ls (<=+), word_hi (>+), word_hs (>=+): unsigned comparisons on w2n -/
def word_lo {α : Type} (a b : word α) : Prop := w2n a < w2n b
def word_ls {α : Type} (a b : word α) : Prop := w2n a ≤ w2n b
def word_hi {α : Type} (a b : word α) : Prop := w2n a > w2n b
def word_hs {α : Type} (a b : word α) : Prop := w2n a ≥ w2n b
/- HOL4: words$word_lt (<): word_lt a b = let (sa,sb) = (word_msb a,word_msb b) in if sa = sb then w2n a < w2n b else sa
   (similarly word_le (<=), word_gt (>), word_ge (>=)) -/
def word_lt {α : Type} (a b : word α) : Prop :=
  if word_msb a = word_msb b then w2n a < w2n b else word_msb a
def word_le {α : Type} (a b : word α) : Prop :=
  if word_msb a = word_msb b then w2n a ≤ w2n b else word_msb a
def word_gt {α : Type} (a b : word α) : Prop :=
  if word_msb a = word_msb b then w2n a > w2n b else word_msb b
def word_ge {α : Type} (a b : word α) : Prop :=
  if word_msb a = word_msb b then w2n a ≥ w2n b else word_msb b

/- HOL4: integer_word$i2w: i2w i = if i < 0 then -(n2w (Num (-i))) else n2w (Num i) -/
def i2w {α : Type} (i : Int) : word α := if i < 0 then -(n2w (Num (-i))) else n2w (Num i)
/- HOL4: integer_word$w2i: w2i w = if word_msb w then -&w2n (-w) else &w2n w -/
def w2i {α : Type} (w : word α) : Int := if word_msb w then -((w2n (-w) : Nat) : Int) else ((w2n w : Nat) : Int)
/- HOL4: words$sw2sw: sw2sw (w:'a word) :'b word = n2w (SIGN_EXTEND (dimindex(:'a)) (dimindex(:'b)) (w2n w));
   equivalently i2w (w2i w) -/
def sw2sw {α β : Type} (w : word α) : word β := i2w (w2i w)

/- HOL4: bit$SLICE: SLICE h l n = MOD_2EXP (SUC h) n - MOD_2EXP l n -/
def SLICE (h l n : Nat) : Nat := MOD_2EXP (h + 1) n - MOD_2EXP l n
/- HOL4: words$word_bits (written (h -- l) w): FCP i. i + l <= MIN h (dimindex(:'a) - 1) /\ w ' (i + l);
   equivalently n2w (BITS h l (w2n w)) -/
def word_bits {α : Type} (h l : Nat) (w : word α) : word α := n2w (BITS h l (w2n w))
/- HOL4: words$word_slice (written (h '' l) w): FCP i. l <= i /\ i <= MIN h (dimindex(:'a) - 1) /\ w ' i;
   equivalently n2w (SLICE h l (w2n w)) -/
def word_slice {α : Type} (h l : Nat) (w : word α) : word α := n2w (SLICE h l (w2n w))
/- HOL4: words$word_extract (written (h >< l) w): word_extract h l w = w2w (word_bits h l w) -/
def word_extract {α β : Type} (h l : Nat) (w : word α) : word β := w2w (word_bits h l w)
/- HOL4: words$word_join: word_join (v:'a word) (w:'b word) =
     let cv = (w2w v):('a + 'b) word and cw = (w2w w):('a + 'b) word in (cv << dimindex (:'b)) || cw -/
def word_join {α β : Type} (v : word α) (w : word β) : word (Sum α β) :=
  let cv : word (Sum α β) := w2w v
  let cw : word (Sum α β) := w2w w
  (cv <<< dimindex β) ||| cw
/- HOL4: words$word_concat (written v @@ w): word_concat (v:'a word) (w:'b word) = w2w (word_join v w).
   For finite index types it is the number w2n v * 2 ** dimindex(:'b) + w2n w (`Aux.word_concat_eq` in Aux/PartA/Concat.lean).
   For an infinite index type the join has width 1, as in HOL4, and bits are lost. -/
def word_concat {α β γ : Type} (v : word α) (w : word β) : word γ := w2w (word_join v w)

/- HOL4: bitstring$v2w: v2w (l : bitstring) = FCP i. testbit i l (most significant bit first) -/
def v2w {α : Type} (l : List Prop) : word α :=
  n2w (l.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0)

/-! alignment -/

/- HOL4: alignment$align: align p (w: 'a word) = (dimindex (:'a) - 1 '' p) w -/
def align {α : Type} (p : Nat) (w : word α) : word α := word_slice (dimindex α - 1) p w
/- HOL4: alignment$aligned: aligned p w = (align p w = w) -/
def aligned {α : Type} (p : Nat) (w : word α) : Prop := align p w = w
/- HOL4: alignment$byte_align: byte_align (w: 'a word) = align (LOG2 (dimindex(:'a) DIV 8)) w -/
def byte_align {α : Type} (w : word α) : word α := align (LOG2 (dimindex α / 8)) w
/- HOL4: alignment$byte_aligned: byte_aligned (w: 'a word) = aligned (LOG2 (dimindex(:'a) DIV 8)) w -/
def byte_aligned {α : Type} (w : word α) : Prop := aligned (LOG2 (dimindex α / 8)) w

/-! byte -/

/- HOL4: byte$byte_index: byte_index (a:'a word) is_bigendian =
     let d = dimindex (:'a) DIV 8 in
       if is_bigendian then 8 * ((d - 1) - w2n a MOD d) else 8 * (w2n a MOD d) -/
def byte_index {α : Type} (a : word α) (is_bigendian : Prop) : Nat :=
  let d := dimindex α / 8
  if is_bigendian then 8 * ((d - 1) - w2n a % d) else 8 * (w2n a % d)
/- HOL4: byte$get_byte: get_byte (a:'a word) (w:'a word) is_bigendian = (w2w (w >>> byte_index a is_bigendian)):word8 -/
def get_byte {α : Type} (a w : word α) (is_bigendian : Prop) : word8 :=
  w2w (w >>> byte_index a is_bigendian)
/- HOL4: byte$word_slice_alt: (word_slice_alt h l (w:'a word) :'a word) = FCP i. l <= i /\ i < h /\ w ' i -/
def word_slice_alt {α : Type} (h l : Nat) (w : word α) : word α := n2w (MOD_2EXP h (w2n w) - MOD_2EXP l (w2n w))
/- HOL4: byte$set_byte: set_byte (a:'a word) (b:word8) (w:'a word) is_bigendian =
     let i = byte_index a is_bigendian in
       (word_slice_alt (dimindex (:'a)) (i + 8) w || w2w b << i || word_slice_alt i 0 w) -/
def set_byte {α : Type} (a : word α) (b : word8) (w : word α) (is_bigendian : Prop) : word α :=
  let i := byte_index a is_bigendian
  word_slice_alt (dimindex α) (i + 8) w ||| (w2w b : word α) <<< i ||| word_slice_alt i 0 w
/- HOL4: byte$bytes_in_word: bytes_in_word = n2w (dimindex (:'a) DIV 8):'a word -/
def bytes_in_word {α : Type} : word α := n2w (dimindex α / 8)
/- HOL4: byte$word_of_bytes -/
def word_of_bytes {α : Type} (be : Prop) (a : word α) : List word8 → word α
  | [] => 0
  | b :: bs => set_byte a b (word_of_bytes be (a + 1) bs) be
/- HOL4: byte$word_to_bytes_aux / word_to_bytes -/
def word_to_bytes_aux {α : Type} : Nat → word α → Prop → List word8
  | 0, _, _ => []
  | n + 1, w, be => word_to_bytes_aux n w be ++ [get_byte (n2w n) w be]
def word_to_bytes {α : Type} (w : word α) (be : Prop) : List word8 :=
  word_to_bytes_aux (dimindex α / 8) w be

end HOL

end
