import CakeML.Prelude.Int
import CakeML.Prelude.List

open Classical
noncomputable section
namespace int_bitwise

/- HOL4: int_not i = 0 - i - 1 -/
def int_not (i : Int) : Int := 0 - i - 1

/- HOL4: bits_of_num n = if n=0 then [] else ODD n :: bits_of_num (n DIV 2) -/
def bits_of_num : Nat → List Prop
  | 0 => []
  | n+1 => ((n+1) % 2 = 1) :: bits_of_num ((n+1) / 2)
termination_by n => n
decreasing_by omega

/- HOL4: bits_of_int i = if i<0 then (MAP (~) (bits_of_num (Num (int_not i))),T) else (bits_of_num (Num i),F) -/
def bits_of_int (i : Int) : List Prop × Prop :=
  if i < 0 then ((bits_of_num (int_not i).natAbs).map Not, True) else (bits_of_num i.natAbs, False)

/- HOL4: num_of_bits []=0, num_of_bits (F::bs)=2*num_of_bits bs, num_of_bits (T::bs)=1+2*num_of_bits bs -/
def num_of_bits : List Prop → Nat
  | [] => 0
  | b :: bs => if b then 1 + 2 * num_of_bits bs else 2 * num_of_bits bs

/- HOL4: int_of_bits (bs,rest) = if rest then int_not (&(num_of_bits (MAP (~) bs))) else &(num_of_bits bs) -/
def int_of_bits (p : List Prop × Prop) : Int :=
  if p.2 then int_not (num_of_bits (p.1.map Not) : Int) else (num_of_bits p.1 : Int)

/- HOL4: bits_bitwise f equations -/
def bits_bitwise (f : Prop → Prop → Prop) : (List Prop × Prop) → (List Prop × Prop) → List Prop × Prop
  | ([],r1), ([],r2) => ([], f r1 r2)
  | ([],r1), (b2::bs2,r2) => let (bs,r) := bits_bitwise f ([],r1) (bs2,r2); (f r1 b2 :: bs,r)
  | (b1::bs1,r1), ([],r2) => let (bs,r) := bits_bitwise f (bs1,r1) ([],r2); (f b1 r2 :: bs,r)
  | (b1::bs1,r1), (b2::bs2,r2) => let (bs,r) := bits_bitwise f (bs1,r1) (bs2,r2); (f b1 b2 :: bs,r)
termination_by p q => p.1.length + q.1.length
decreasing_by
  simp_wf
  all_goals simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero]
  all_goals omega

/- HOL4: int_bitwise f i j = int_of_bits (bits_bitwise f (bits_of_int i) (bits_of_int j)) -/
def int_bitwise (f : Prop → Prop → Prop) (i j : Int) : Int := int_of_bits (bits_bitwise f (bits_of_int i) (bits_of_int j))

/- HOL4: int_and = int_bitwise (/) -/
def int_and (i j : Int) : Int := int_bitwise (fun a b => a ∧ b) i j
/- HOL4: int_or = int_bitwise (\/) -/
def int_or (i j : Int) : Int := int_bitwise (fun a b => a ∨ b) i j
/- HOL4: int_xor = int_bitwise (<>) -/
def int_xor (i j : Int) : Int := int_bitwise (fun a b => a ↔ ¬ b) i j

end int_bitwise
