import CakeML.Prelude.M21LibraryB
import CakeML.L3MachineCode.X64.Model.X64

/-! Constants of HOL4 theories outside CakeML that milestone 22 uses first. Written by a program and compared with HOL4 by the kernel. -/
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace words
open HOL

/- HOL4: ∀x y carry_in.
    add_with_carry (x,y,carry_in) =
    (let
       unsigned_sum = w2n x + w2n y + if carry_in then 1 else 0;
       result = n2w unsigned_sum;
       carry_out = (w2n result ≠ unsigned_sum) and
       overflow = ((word_msb x ⇔ word_msb y) ∧ (word_msb x ⇎ word_msb result))
     in
       (result,carry_out,overflow)) -/
def _root_.HOL.add_with_carry {α : Type} : word α × word α × Prop → word α × Prop × Prop
  | (x, y, carry_in) =>
    let unsigned_sum := w2n x + w2n y + if carry_in then 1 else 0;
    let result := n2w unsigned_sum;
    let carry_out := ¬w2n result = unsigned_sum;
    let overflow := word_msb x = word_msb y ∧ ¬word_msb x = word_msb result;
    (result, carry_out, overflow)

end words


namespace byte
open HOL

/- HOL4: (∀be. words_of_bytes be [] = []) ∧
  ∀v3 v2 be.
    words_of_bytes be (v2::v3) =
    (let
       xs = TAKE (MAX 1 (w2n bytes_in_word)) (v2::v3);
       ys = DROP (MAX 1 (w2n bytes_in_word)) (v2::v3)
     in
       word_of_bytes be 0w xs::words_of_bytes be ys) -/
def words_of_bytes {α : Type} : Prop → List (word (Fin 8)) → List (word α)
  | be, [] => []
  | be, v2 :: v3 =>
    let xs := TAKE (MAX 1 (w2n (bytes_in_word : word α))) (v2 :: v3);
    let ys := DROP (MAX 1 (w2n (bytes_in_word : word α))) (v2 :: v3);
    word_of_bytes be (n2w 0) xs :: words_of_bytes be ys
  termination_by _ bs => List.length bs
  decreasing_by
    have h : ∀ n, 1 ≤ MAX 1 n := fun n => by unfold MAX; split <;> omega
    simp only [DROP, List.length_drop, List.length_cons]
    exact Nat.sub_lt (Nat.succ_pos _) (h _)

end byte


namespace prog
open HOL
open set_sep (STAR)

/- HOL4: ∀instr c. CODE_POOL instr c = (λs. s = BIGUNION (IMAGE instr c)) -/
def CODE_POOL {β α : Type} (instr : β → α → Prop) (c : β → Prop) : (α → Prop) → Prop :=
  fun s => s = BIGUNION (IMAGE instr c)

/- HOL4: ∀p less to_set state. SEP_REFINE p less to_set state ⇔ ∃s. less s state ∧ p (to_set s) -/
def SEP_REFINE {α β γ : Type} (p : α → Prop) (less : β → γ → Prop) (to_set : β → α) (state : γ) : Prop :=
  ∃ s, less s state ∧ p (to_set s)

/- HOL4: ∀R seq state.
    rel_sequence R seq state ⇔
    seq 0 = state ∧ ∀n. if ∃x. R (seq n) x then R (seq n) (seq (SUC n)) else seq (SUC n) = seq n -/
def rel_sequence {α : Type} (R : α → α → Prop) (seq : Nat → α) (state : α) : Prop :=
  seq 0 = state ∧ ∀ (n : Nat), if ∃ x, R (seq n) x then R (seq n) (seq (Nat.succ n)) else seq (Nat.succ n) = seq n

/- HOL4: ∀to_set next instr less allow p q.
    RUN (to_set,next,instr,less,allow) p q ⇔
    ∀state r.
      SEP_REFINE (p * r) less to_set state ∨ allow state ⇒
      ∀seq. rel_sequence next seq state ⇒ ∃i. SEP_REFINE (q * r) less to_set (seq i) ∨ allow (seq i) -/
def RUN {α β γ : Type} : (α → β → Prop) × (α → α → Prop) × (γ → β → Prop) × (α → α → Prop) × (α → Prop) → ((β → Prop) → Prop) → ((β → Prop) → Prop) → Prop
  | (to_set, next, instr, less, allow), p, q =>
    ∀ (state : α) (r : (β → Prop) → Prop),
      SEP_REFINE (STAR p r) less to_set state ∨ allow state →
        ∀ (seq : Nat → α), rel_sequence next seq state → ∃ i, SEP_REFINE (STAR q r) less to_set (seq i) ∨ allow (seq i)

/- HOL4: ∀to_set next instr less allow p c q.
    SPEC (to_set,next,instr,less,allow) p c q ⇔
    RUN (to_set,next,instr,less,allow) (CODE_POOL instr c * p) (CODE_POOL instr c * q) -/
def SPEC {α β γ : Type} : (α → β → Prop) × (α → α → Prop) × (γ → β → Prop) × (α → α → Prop) × (α → Prop) → ((β → Prop) → Prop) → (γ → Prop) → ((β → Prop) → Prop) → Prop
  | (to_set, next, instr, less, allow), p, c, q =>
    RUN (to_set, next, instr, less, allow) (STAR (CODE_POOL instr c) p) (STAR (CODE_POOL instr c) q)

end prog


namespace x64_step
open HOL

/- HOL4: ∀m a. read_mem32 m a = m (a + 3w) @@ m (a + 2w) @@ m (a + 1w) @@ m a -/
def read_mem32 (m : word (Fin 64) → word (Fin 8)) (a : word (Fin 64)) : word (Fin 32) :=
  word_concat (m (word_add a (n2w 3)))
    (word_concat (m (word_add a (n2w 2))) (word_concat (m (word_add a (n2w 1))) (m a) : word (Fin 16)) : word (Fin 24))

/- HOL4: ∀m a. read_mem16 m a = m (a + 1w) @@ m a -/
def read_mem16 (m : word (Fin 64) → word (Fin 8)) (a : word (Fin 64)) : word (Fin 16) :=
  word_concat (m (word_add a (n2w 1))) (m a)

/- HOL4: ∀m a.
    read_mem64 m a =
    m (a + 7w) @@ m (a + 6w) @@ m (a + 5w) @@ m (a + 4w) @@ m (a + 3w) @@ m (a + 2w) @@ m (a + 1w) @@ m a -/
def read_mem64 (m : word (Fin 64) → word (Fin 8)) (a : word (Fin 64)) : word (Fin 64) :=
  word_concat (m (word_add a (n2w 7)))
    (word_concat (m (word_add a (n2w 6)))
        (word_concat (m (word_add a (n2w 5)))
            (word_concat (m (word_add a (n2w 4)))
                (word_concat (m (word_add a (n2w 3)))
                    (word_concat (m (word_add a (n2w 2))) (word_concat (m (word_add a (n2w 1))) (m a) : word (Fin 16)) :
                      word (Fin 24)) :
                  word (Fin 32)) :
              word (Fin 40)) :
          word (Fin 48)) :
      word (Fin 56))

/- HOL4: ∀r. RegNot4or5 r = if (2 >< 0) r = 4w ∨ (2 >< 0) r = 5w then 0w else r -/
def RegNot4or5 (r : word (Fin 4)) : word (Fin 4) :=
  if (word_extract 2 0 r : word (Fin 3)) = n2w 4 ∨ (word_extract 2 0 r : word (Fin 3)) = n2w 5 then n2w 0 else r

/- HOL4: ∀r. RegNot4 r = if (2 >< 0) r = 4w then 0w else r -/
def RegNot4 (r : word (Fin 4)) : word (Fin 4) :=
  if (word_extract 2 0 r : word (Fin 3)) = n2w 4 then n2w 0 else r

end x64_step
