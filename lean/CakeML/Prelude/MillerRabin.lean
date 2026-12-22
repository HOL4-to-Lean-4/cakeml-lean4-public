/-
  Constants of the HOL4 example theories used by `example_primality_test` (Miller-Rabin primality test):
  `state_transformer$BIND`, `extra_num$log2`, `sequence$shd/stl`, `prob$prob_while_cut/many`,
  `prob_uniform$prob_unif/prob_uniform_cut`, `expMod$...` and `miller_rabin$...`. Added by milestone 7.
-/
import CakeML.Prelude.Core
import CakeML.Prelude.List
import CakeML.Prelude.StateTransformer

noncomputable section
open Classical
open HOL (EVEN)

namespace state_transformer

/- HOL4: state_transformer$BIND (g: ('b, 'a) M) (f: 'b -> ('c, 'a) M) = UNCURRY f o g -/
def BIND {α β γ : Type} (g : α → β × α) (f : β → α → γ × α) (s : α) : γ × α := f (g s).1 (g s).2

end state_transformer

namespace extra_num

/- HOL4: extra_num$log2: (log2 0 = 0) /\ (log2 n = SUC (log2 (n DIV 2))) -/
def log2 : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.succ (log2 ((n + 1) / 2))
termination_by n => n
decreasing_by omega

end extra_num

namespace sequence

/- HOL4: sequence$shd (f : num -> 'a) = f 0 -/
def shd {α : Type} (f : Nat → α) : α := f 0
/- HOL4: sequence$stl (f : num -> 'a) n = f (SUC n) -/
def stl {α : Type} (f : Nat → α) (n : Nat) : α := f (Nat.succ n)

end sequence

namespace prob
open state_transformer

/- HOL4: prob$prob_while_cut: (prob_while_cut c b 0 a = UNIT a) /\
   (prob_while_cut c b (SUC n) a = if c a then BIND (b a) (prob_while_cut c b n) else UNIT a) -/
def prob_while_cut {α β : Type} (c : β → Prop) (b : β → α → β × α) : Nat → β → α → β × α
  | 0, a => UNIT a
  | n + 1, a => if c a then BIND (b a) (prob_while_cut c b n) else UNIT a

/- HOL4: prob$many f n = prob_while_cut I (K f) n T -/
def many {α : Type} (f : α → Prop × α) (n : Nat) : α → Prop × α :=
  prob_while_cut (fun x : Prop => x) (fun _ => f) n True

end prob

namespace prob_uniform

/- HOL4: prob_uniform$prob_unif: (prob_unif 0 s = (0:num, s)) /\
   (prob_unif n s = let (m, s') = prob_unif (n DIV 2) s
                    in (if shd s' then 2 * m + 1 else 2 * m, stl s')) -/
def prob_unif : Nat → (Nat → Prop) → Nat × (Nat → Prop)
  | 0, s => (0, s)
  | n + 1, s =>
    let r := prob_unif ((n + 1) / 2) s
    (if sequence.shd r.2 then 2 * r.1 + 1 else 2 * r.1, sequence.stl r.2)
termination_by n => n
decreasing_by omega

private structure prob_uniform_cut_outside where
  fn : Nat → (Nat → Prop) → Nat × (Nat → Prop)
/-- values of `prob_uniform_cut` at a zero bound, for which HOL4 saves no equation -/
private def prob_uniform_cut_out : prob_uniform_cut_outside := Classical.choice ⟨⟨fun _ s => (0, s)⟩⟩

/- HOL4: prob_uniform$prob_uniform_cut: (prob_uniform_cut 0 (SUC n) s = (0, s)) /\
   (prob_uniform_cut (SUC t) (SUC n) s =
    let (res, s') = prob_unif n s
    in if res < SUC n then (res, s') else prob_uniform_cut t (SUC n) s') -/
def prob_uniform_cut : Nat → Nat → (Nat → Prop) → Nat × (Nat → Prop)
  | t, 0, s => prob_uniform_cut_out.fn t s
  | 0, _ + 1, s => (0, s)
  | t + 1, n + 1, s =>
    let r := prob_unif n s
    if r.1 < Nat.succ n then (r.1, r.2) else prob_uniform_cut t (n + 1) r.2

end prob_uniform

namespace expMod

/- HOL4: expMod$exp_mod_step b n k acc =
    if k = 0 then (acc * b ** n) MOD k
    else if n = 0 then acc MOD k
    else exp_mod_step ((b * b) MOD k) (n DIV 2) k
           (if EVEN n then acc else (acc * b) MOD k) -/
def exp_mod_step (b n k acc : Nat) : Nat :=
  if k = 0 then (acc * b ^ n) % k
  else if _h : n = 0 then acc % k
  else exp_mod_step ((b * b) % k) (n / 2) k (if EVEN n then acc else (acc * b) % k)
termination_by n
decreasing_by omega

/- HOL4: expMod$exp_mod_binary a n m = exp_mod_step a n m 1 -/
def exp_mod_binary (a n m : Nat) : Nat := exp_mod_step a n m 1

end expMod

namespace miller_rabin
open extra_num prob prob_uniform expMod

/- HOL4: miller_rabin$factor_twos n =
         if 0 < n /\ EVEN n then
           let (r, s) = factor_twos (n DIV 2) in (SUC r, s)
         else (0, n) -/
def factor_twos (n : Nat) : Nat × Nat :=
  if _h : 0 < n ∧ EVEN n then
    let r := factor_twos (n / 2)
    (Nat.succ r.1, r.2)
  else (0, n)
termination_by n
decreasing_by omega

/- HOL4: miller_rabin$witness_tail: (witness_tail n a 0 = ~(a = 1)) /\
   (witness_tail n a (SUC r) =
      let a2 = (a * a) MOD n
      in if a2 = 1 then ~(a = 1) /\ ~(a = n - 1) else witness_tail n a2 r) -/
def witness_tail (n : Nat) : Nat → Nat → Prop
  | a, 0 => ¬ (a = 1)
  | a, r + 1 =>
    let a2 := (a * a) % n
    if a2 = 1 then ¬ (a = 1) ∧ ¬ (a = n - 1) else witness_tail n a2 r

/- HOL4: miller_rabin$witness n a =
   let (r, s) = factor_twos (n - 1) in witness_tail n (exp_mod_binary a s n) r -/
def witness (n a : Nat) : Prop :=
  let r := factor_twos (n - 1)
  witness_tail n (exp_mod_binary a r.2 n) r.1

/- HOL4: miller_rabin$miller_rabin_1 n s =
     if n = 2 then (T, s)
     else if (n = 1) \/ EVEN n then (F, s)
     else
       let (a, s') = prob_uniform_cut (2 * log2 (n - 1)) (n - 2) s
       in (~witness n (a + 2), s') -/
def miller_rabin_1 (n : Nat) (s : Nat → Prop) : Prop × (Nat → Prop) :=
  if n = 2 then (True, s)
  else if n = 1 ∨ EVEN n then (False, s)
  else
    let r := prob_uniform_cut (2 * log2 (n - 1)) (n - 2) s
    (¬ witness n (r.1 + 2), r.2)

/- HOL4: miller_rabin$miller_rabin n t = many (miller_rabin_1 n) t -/
def miller_rabin (n t : Nat) : (Nat → Prop) → Prop × (Nat → Prop) := many (miller_rabin_1 n) t

end miller_rabin
