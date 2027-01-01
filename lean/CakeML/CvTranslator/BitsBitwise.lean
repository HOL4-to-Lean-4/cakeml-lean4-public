import CakeML.Prelude.IntBitwise
/-!
HOL4's `int_bitwise$bits_bitwise` is polymorphic in the types of both lists and of the result. The prelude has only its instance at `Prop`,
the one that `int_and`, `int_or` and `int_xor` use. The replay of HOL4's proofs needs the general function.
-/
namespace int_bitwise

/- HOL4: bits_bitwise f ([],r1) ([],r2) = ([],f r1 r2) ∧
   bits_bitwise f ([],r1) (b2::bs2,r2) = (let (bs,r) = bits_bitwise f ([],r1) (bs2,r2) in (f r1 b2::bs,r)) ∧
   bits_bitwise f (b1::bs1,r1) ([],r2) = (let (bs,r) = bits_bitwise f (bs1,r1) ([],r2) in (f b1 r2::bs,r)) ∧
   bits_bitwise f (b1::bs1,r1) (b2::bs2,r2) = (let (bs,r) = bits_bitwise f (bs1,r1) (bs2,r2) in (f b1 b2::bs,r)) -/
def bits_bitwise_gen {γ : Type} [Nonempty γ] {α : Type} [Nonempty α] {β : Type} [Nonempty β] (f : α → β → γ) :
    (List α × α) → (List β × β) → List γ × γ
  | ([], r1), ([], r2) => ([], f r1 r2)
  | ([], r1), (b2 :: bs2, r2) => let (bs, r) := bits_bitwise_gen f ([], r1) (bs2, r2); (f r1 b2 :: bs, r)
  | (b1 :: bs1, r1), ([], r2) => let (bs, r) := bits_bitwise_gen f (bs1, r1) ([], r2); (f b1 r2 :: bs, r)
  | (b1 :: bs1, r1), (b2 :: bs2, r2) => let (bs, r) := bits_bitwise_gen f (bs1, r1) (bs2, r2); (f b1 b2 :: bs, r)
termination_by p q => p.1.length + q.1.length
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- at `Prop` it is the function of the prelude -/
theorem bits_bitwise_gen_prop (f : Prop → Prop → Prop) (p q : List Prop × Prop) : bits_bitwise_gen f p q = bits_bitwise f p q := by
  fun_induction bits_bitwise f p q <;> simp_all [bits_bitwise_gen]

end int_bitwise
