import CakeML.Basis.ListProgSaved
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace bitstring
open HOL

/- HOL4: ∀v n. replicate v n = FLAT (GENLIST (K v) n) -/
def _root_.HOL.replicate (v : List Prop) (n : Nat) : List Prop := FLAT (GENLIST (K v) n)

/- HOL4: ∀n v. zero_extend n v = PAD_LEFT F n v -/
def _root_.HOL.zero_extend (n : Nat) (v : List Prop) : List Prop := PAD_LEFT False n v

/- HOL4: ∀n v. fixwidth n v = (let l = LENGTH v in if l < n then zero_extend n v else DROP (l − n) v) -/
def _root_.HOL.fixwidth (n : Nat) (v : List Prop) : List Prop :=
  let l := LENGTH v;
  if l < n then zero_extend n v else DROP (l - n) v

/- HOL4: ∀v m. shiftr v m = TAKE (LENGTH v − m) v -/
def _root_.HOL.shiftr (v : List Prop) (m : Nat) : List Prop := TAKE (LENGTH v - m) v

/- HOL4: ∀h l v. field h l v = fixwidth (SUC h − l) (shiftr v l) -/
def _root_.HOL.field (h : Nat) (l : Nat) (v : List Prop) : List Prop := fixwidth (Nat.succ h - l) (shiftr v l)

/- HOL4: ∀b v. testbit b v ⇔ field b b v = [T] -/
def _root_.HOL.testbit (b : Nat) (v : List Prop) : Prop := field b b v = [True]

/- HOL4: ∀w. w2v w = GENLIST (λi. w ' (dimindex (:α) − 1 − i)) (dimindex (:α)) -/
def _root_.HOL.w2v {α : Type} (w : word α) : List Prop :=
  GENLIST (fun i => fcp_index w (dimindex α - 1 - i)) (dimindex α)

/- HOL4: v2s = MAP (λb. if b then #"1" else #"0") -/
def _root_.HOL.v2s : List Prop → List char := MAP fun b => if b then CHR 49 else CHR 48

/- HOL4: ∀n. rev_count_list n = GENLIST (λi. n − 1 − i) n -/
def _root_.HOL.rev_count_list (n : Nat) : List Nat := GENLIST (fun i => n - 1 - i) n

/- HOL4: ∀f v. modify f v = MAP (UNCURRY f) (ZIP (rev_count_list (LENGTH v),v)) -/
def _root_.HOL.modify (f : Nat → Prop → Prop) (v : List Prop) : List Prop :=
  MAP (fun (x, x_1) => f x x_1) (ZIP (rev_count_list (LENGTH v), v))

/- HOL4: ∀h l s. field_insert h l s = modify (λi. COND (l ≤ i ∧ i ≤ h) (testbit (i − l) s)) -/
def _root_.HOL.field_insert (h : Nat) (l : Nat) (s : List Prop) : List Prop → List Prop :=
  HOL.modify fun i x => if l ≤ i ∧ i ≤ h then testbit (i - l) s else x

/- HOL4: ∀v m.
    rotate v m = (let l = LENGTH v; x = m MOD l in if l = 0 ∨ x = 0 then v else field (x − 1) 0 v ⧺ field (l − 1) x v) -/
def _root_.HOL.rotate (v : List Prop) (m : Nat) : List Prop :=
  let l := LENGTH v;
  let x := m % l;
  if l = 0 ∨ x = 0 then v else APPEND (field (x - 1) 0 v) (field (l - 1) x v)

/- HOL4: (∀a. bitify a [] = a) ∧ (∀l a. bitify a (F::l) = bitify (0::a) l) ∧ ∀l a. bitify a (T::l) = bitify (1::a) l -/
def _root_.HOL.bitify : List Nat → List Prop → List Nat
  | a, [] => a
  | a, b :: l => if b then (bitify (1 :: a) l) else (bitify (0 :: a) l)

/- HOL4: ∀l. v2n l = l2n 2 (bitify [] l) -/
def _root_.HOL.v2n (l : List Prop) : Nat := l2n 2 (bitify [] l)

/- HOL4: ∀v m. shiftl v m = PAD_RIGHT F (LENGTH v + m) v -/
def _root_.HOL.shiftl (v : List Prop) (m : Nat) : List Prop := PAD_RIGHT False (LENGTH v + m) v

/- HOL4: ∀f v1 v2.
    bitwise f v1 v2 = (let m = MAX (LENGTH v1) (LENGTH v2) in MAP (UNCURRY f) (ZIP (fixwidth m v1,fixwidth m v2))) -/
def _root_.HOL.bitwise (f : Prop → Prop → Prop) (v1 : List Prop) (v2 : List Prop) : List Prop :=
  let m := MAX (LENGTH v1) (LENGTH v2);
  MAP (fun (x, x_1) => f x x_1) (ZIP (fixwidth m v1, fixwidth m v2))

/- HOL4: bxor = bitwise (λx y. x ⇎ y) -/
def _root_.HOL.bxor : List Prop → List Prop → List Prop := bitwise fun x y => ¬x = y

end bitstring
