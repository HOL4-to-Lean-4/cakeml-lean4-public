import CakeML.Prelude.McMultiwordPrimitives
import CakeML.Prelude.TailrecLibrary

open Classical
noncomputable section

namespace multiword

/- HOL4 library: multiword$Add | Sub | Mul | Div | Mod | Lt | Eq | Dec -/
inductive mw_op where
  | Add | Sub | Mul | Div | Mod | Lt | Eq | Dec
  deriving Inhabited

export mw_op (Add Sub Mul Div Mod Lt Eq Dec)

/- HOL4 library: multiword$b2n b = if b then 1 else 0 -/
def b2n (b : Prop) : Nat := if b then 1 else 0

/- HOL4 library: multiword$int_op -/
def int_op : mw_op → Int → Int → Int
  | .Add, i, j => i + j
  | .Sub, i, j => i - j
  | .Mul, i, j => i * j
  | .Div, i, j => HOL.int_div i j
  | .Mod, i, j => HOL.int_mod i j
  | .Lt, i, j => if i < j then 1 else 0
  | .Eq, i, j => if i = j then 1 else 0
  | .Dec, _, _ => 0

end multiword

namespace mc_multiword
open HOL

abbrev W (α : Type) := HOL.word α
abbrev WL (α : Type) := List (W α)

/- HOL4 library: mc_multiword$int_op_rep -/
/- HOL4: mc_multiword$int_op_rep Add = 0w, Sub = 1w, Lt = 2w, Eq = 3w,
   Mul = 4w, Div = 5w, Mod = 6w, Dec = 7w -/
def int_op_rep {α : Type} : multiword.mw_op → W α
  | .Add => n2w 0 | .Sub => n2w 1 | .Lt => n2w 2 | .Eq => n2w 3
  | .Mul => n2w 4 | .Div => n2w 5 | .Mod => n2w 6 | .Dec => n2w 7

/- HOL4 library: generated mc_multiword tail-recursive routines. -/
/- HOL4: mc_multiword$mc_adj_cmp compares the two top words and stores 0w or 1w. -/
def mc_adj_cmp {α : Type} : (W α × W α × W α) → (W α × W α × W α)
  | (r0,r3,r8) => (r0,r3,if r0 = r3 then r8 else if HOL.word_lo r3 r0 then n2w 1 else n2w 0)
def mc_adj_cmp_pre {α : Type} (_ : W α × W α × W α) : Prop := True
/- HOL4: mc_multiword$mc_cmp2 computes the comparison flag for two words. -/
def mc_cmp2 {α : Type} : (W α × W α × W α × W α) → (W α × W α × W α × W α × W α)
  | (r0,r2,r10,r11) =>
      let r1 := if r2 = r11 then (if r0 = r10 then n2w 0 else if HOL.word_lo r10 r0 then n2w 1 else n2w 0)
        else if HOL.word_lo r11 r2 then n2w 1 else n2w 0
      (r0,r1,r2,r10,r11)
def mc_cmp2_pre {α : Type} (_ : W α × W α × W α × W α) : Prop := True
/- HOL4: mc_multiword$mc_div_max xs ys zs =
   2 * LENGTH ys + 2 * LENGTH zs + 5 + dimindex(:α) +
   LENGTH xs * (dimword(:α) + 2 * LENGTH ys + 4) -/
def mc_div_max {α : Type} (xs ys zs : WL α) : Nat :=
  2 * ys.length + 2 * zs.length + 5 + HOL.dimindex α +
    xs.length * (HOL.dimword α + 2 * ys.length + 4)
/- HOL4: mc_multiword$mc_div_r1 performs one single-word division when valid. -/
def mc_div_r1 {α : Type} : (W α × W α × W α) → (W α × W α × W α)
  | (r0,r1,r2) =>
      if HOL.word_lo r2 r1 then let (q,r) := HOL.single_div r2 r0 r1; (q,r1,r)
      else (~~~(n2w 0),r1,r2)
def mc_div_r1_pre {α : Type} (x : W α × W α × W α) : Prop :=
  if HOL.word_lo x.2.2 x.2.1 then HOL.single_div_pre x.2.2 x.1 x.2.1 else True
/- HOL4: mc_multiword$mc_header (s,xs) = n2w (LENGTH xs * 2) + if s then 1w else 0w -/
def mc_header {α : Type} : (Prop × WL α) → W α
  | (s,xs) => n2w (xs.length * 2) + if s then n2w 1 else n2w 0
/- HOL4: mc_multiword$mc_idiv_mod_header updates the sign/header bit. -/
def mc_idiv_mod_header {α : Type} : (W α × W α) → W α
  | (r6,r11) => if r6 = n2w 0 then r6 else
      let r6 := r6 <<< 1
      if r11 &&& n2w 1 = n2w 0 then r6 else r6 + n2w 1
def mc_idiv_mod_header_pre {α : Type} (_ : W α × W α) : Prop := True
/- HOL4: mc_multiword$mc_isub_flip flips the low bit when the carry is nonzero. -/
def mc_isub_flip {α : Type} : (W α × W α) → (W α × W α)
  | (r1,r3) => (if r3 = n2w 0 then r1 else r1 ^^^ n2w 1, r3)
def mc_isub_flip_pre {α : Type} (_ : W α × W α) : Prop := True
/- HOL4: mc_multiword$mc_sub1 r6 = if r6 = 0w then r6 else r6 - 1w -/
def mc_sub1 {α : Type} (r6 : W α) : W α := if r6 = n2w 0 then r6 else r6 - n2w 1
def mc_sub1_pre {α : Type} (_ : W α) : Prop := True
/- HOL4: mc_multiword$single_sub_word delegates to single_sub with a word carry. -/
def single_sub_word {α : Type} (w1 w2 c : W α) : W α × W α := HOL.single_sub_word w1 w2 c


def mc_add_loop1_step {α : Type}
    (x : Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) : (Sum (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) × Prop) :=
  let (l,r1,r3,r8,r9,r10,xs,ys,zs) := x
  if r1 = n2w 1 then
    let r1 := n2w 0
    (.inr (l,r1,r3,r8,r9,r10,xs,ys,zs), True)
  else
    let r1 := r1 - n2w 1
    let cond := w2n r10 < xs.length
    let r8 := HOL.EL (w2n r10) xs
    let cond := cond ∧ w2n r10 < ys.length
    let r9 := HOL.EL (w2n r10) ys
    let cond := cond ∧ (r3 ≠ n2w 0 → r3 = n2w 1)
    let (r8,r3) := single_add_word r8 r9 r3
    let cond := cond ∧ w2n r10 < zs.length
    let zs := HOL.LUPDATE r8 (w2n r10) zs
    let r10 := r10 + n2w 1
    (.inl (l - 1,r1,r3,r8,r9,r10,xs,ys,zs), cond ∧ l ≠ 0)

def mc_add_loop2_step {α : Type}
    (x : Nat × W α × W α × W α × W α × W α × WL α × WL α) : (Sum (Nat × W α × W α × W α × W α × W α × WL α × WL α) (Nat × W α × W α × W α × W α × W α × WL α × WL α) × Prop) :=
  let (l,r1,r3,r8,r9,r10,xs,zs) := x
  if r1 = n2w 1 then
    let r1 := n2w 0
    (.inr (l,r1,r3,r8,r9,r10,xs,zs), True)
  else
    let r1 := r1 - n2w 1
    let cond := w2n r10 < xs.length
    let r8 := HOL.EL (w2n r10) xs
    let cond := cond ∧ (r3 ≠ n2w 0 → r3 = n2w 1)
    let (r8,r3) := single_add_word r8 r9 r3
    let cond := cond ∧ w2n r10 < zs.length
    let zs := HOL.LUPDATE r8 (w2n r10) zs
    let r10 := r10 + n2w 1
    (.inl (l - 1,r1,r3,r8,r9,r10,xs,zs), cond ∧ l ≠ 0)

def mc_add_loop1 {α : Type} (x : Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) := tailrec.SHORT_TAILREC mc_add_loop1_step x
def mc_add_loop1_pre {α : Type} (x : Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) : Prop := tailrec.SHORT_TAILREC_PRE mc_add_loop1_step x
def mc_add_loop2 {α : Type} (x : Nat × W α × W α × W α × W α × W α × WL α × WL α) := tailrec.SHORT_TAILREC mc_add_loop2_step x
def mc_add_loop2_pre {α : Type} (x : Nat × W α × W α × W α × W α × W α × WL α × WL α) : Prop := tailrec.SHORT_TAILREC_PRE mc_add_loop2_step x

def mc_add_loop_step {α : Type}
    (x : Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) : (Sum (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) × Prop) :=
  let (l,r1,r2,r8,r9,r10,xs,ys,zs) := x
  let r1 := r1 + n2w 1
  let r2 := r2 + n2w 1
  let r3 := n2w 0
  let cond := mc_add_loop1_pre (l - 1,r1,r3,r8,r9,r10,xs,ys,zs) ∧ l ≠ 0
  let (l,r1,r3,r8,r9,r10,xs,ys,zs) := mc_add_loop1 (l - 1,r1,r3,r8,r9,r10,xs,ys,zs)
  let r1 := r2
  let r9 := n2w 0
  let cond := cond ∧ mc_add_loop2_pre (l - 1,r1,r3,r8,r9,r10,xs,zs) ∧ l ≠ 0
  let (l,r1,r3,r8,r9,r10,xs,zs) := mc_add_loop2 (l - 1,r1,r3,r8,r9,r10,xs,zs)
  if r3 = n2w 0 then
    (.inr (l,r1,r2,r8,r9,r10,xs,ys,zs), cond)
  else
    let r8 := n2w 1
    let cond := cond ∧ w2n r10 < zs.length
    let zs := HOL.LUPDATE r8 (w2n r10) zs
    let r10 := r10 + n2w 1
    (.inr (l,r1,r2,r8,r9,r10,xs,ys,zs), cond)

def mc_add_loop {α : Type} (x : Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) := tailrec.SHORT_TAILREC mc_add_loop_step x
def mc_add_loop_pre {α : Type} (x : Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) : Prop := tailrec.SHORT_TAILREC_PRE mc_add_loop_step x

def mc_add_step {α : Type}
    (x : Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) : (Sum (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) × Prop) :=
  let (l,r1,r2,r8,r9,r10,xs,ys,zs) := x
  let r2 := r2 - r1
  let cond := mc_add_loop_pre (l,r1,r2,r8,r9,r10,xs,ys,zs)
  let (l,r1,r2,r8,r9,r10,xs,ys,zs) := mc_add_loop (l,r1,r2,r8,r9,r10,xs,ys,zs)
  (.inr (l,r1,r2,r8,r9,r10,xs,ys,zs), cond)

def mc_add {α : Type} (x : Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) := tailrec.SHORT_TAILREC mc_add_step x
def mc_add_pre {α : Type} (x : Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) : Prop := tailrec.SHORT_TAILREC_PRE mc_add_step x

def mc_add1_step {α : Type} (x : Nat × W α × W α × W α × WL α) : (Sum (Nat × W α × W α × W α × WL α) (Nat × W α × WL α) × Prop) :=
  let (l,r2,r10,r11,zs) := x
  if r10 = r11 then
    let r0 := n2w 1
    let cond := w2n r10 < zs.length
    let zs := HOL.LUPDATE r0 (w2n r10) zs
    let r11 := r11 + n2w 1
    (.inr (l,r11,zs),cond)
  else
    let cond := w2n r10 < zs.length
    let r0 := HOL.EL (w2n r10) zs
    if r0 = r2 then
      let r0 := n2w 0
      let zs := HOL.LUPDATE r0 (w2n r10) zs
      let r10 := r10 + n2w 1
      (.inl (l - 1,r2,r10,r11,zs),cond ∧ l ≠ 0)
    else
      let r0 := r0 + n2w 1
      let zs := HOL.LUPDATE r0 (w2n r10) zs
      (.inr (l,r11,zs),cond)
def mc_add1 {α : Type} (x : Nat × W α × W α × W α × WL α) := tailrec.SHORT_TAILREC mc_add1_step x
def mc_add1_pre {α : Type} (x : Nat × W α × W α × W α × WL α) : Prop := tailrec.SHORT_TAILREC_PRE mc_add1_step x

def mc_add1_call_step {α : Type} (x : Nat × W α × W α × W α × WL α) : (Sum (Nat × W α × W α × W α × WL α) (Nat × W α × WL α) × Prop) :=
  let (l,r2,r6,r11,zs) := x
  if r2 = n2w 0 then (.inr (l,r11,zs), True)
  else if r6 = n2w 0 then (.inr (l,r11,zs), True)
  else
    let r2 := n2w 0
    let r10 := r2
    let r2 := ~~~r2
    let cond := mc_add1_pre (l - 1,r2,r10,r11,zs) ∧ l ≠ 0
    let (l,r11,zs) := mc_add1 (l - 1,r2,r10,r11,zs)
    (.inr (l,r11,zs),cond)
def mc_add1_call {α : Type} (x : Nat × W α × W α × W α × WL α) := tailrec.SHORT_TAILREC mc_add1_call_step x
def mc_add1_call_pre {α : Type} (x : Nat × W α × W α × W α × WL α) : Prop := tailrec.SHORT_TAILREC_PRE mc_add1_call_step x

def mc_adjust_aux_step {α : Type}
    (x : Nat × W α × W α × W α × W α × W α × W α × W α × W α × WL α × WL α) : (Sum (Nat × W α × W α × W α × W α × W α × W α × W α × W α × WL α × WL α) (Nat × W α × W α × W α × W α × W α × W α × WL α × WL α) × Prop) :=
  let (l,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs) := x
  if r9 = r11 then
    let r0 := r12
    let cond := w2n r10 < zs.length
    let r3 := HOL.EL (w2n r10) zs
    let r10 := r10 + n2w 1
    let (r0,r3,r8) := mc_adj_cmp (r0,r3,r8)
    (.inr (l,r6,r7,r8,r9,r10,r11,ys,zs),cond)
  else
    let r0 := r6
    let cond := w2n r11 < ys.length
    let r2 := HOL.EL (w2n r11) ys
    let cond := cond ∧ mc_single_mul_pre (r0,r1,r2)
    let (r0,r1,r2) := mc_single_mul (r0,r1,r2)
    let r1 := r12
    let r12 := r2
    let r2 := r0
    let r0 := r7
    let cond := cond ∧ mc_single_mul_pre (r0,r1,r2)
    let (r0,r1,r2) := mc_single_mul (r0,r1,r2)
    let r1 := r12
    let r12 := r2
    let cond := cond ∧ w2n r10 < zs.length
    let r3 := HOL.EL (w2n r10) zs
    let (r0,r3,r8) := mc_adj_cmp (r0,r3,r8)
    let r11 := r11 + n2w 1
    let r10 := r10 + n2w 1
    (.inl (l - 1,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs),cond ∧ l ≠ 0)
def mc_adjust_aux {α : Type} (x : Nat × W α × W α × W α × W α × W α × W α × W α × W α × WL α × WL α) := tailrec.SHORT_TAILREC mc_adjust_aux_step x
def mc_adjust_aux_pre {α : Type} (x : Nat × W α × W α × W α × W α × W α × W α × W α × W α × WL α × WL α) : Prop := tailrec.SHORT_TAILREC_PRE mc_adjust_aux_step x

def mc_calc_d_step {α : Type} (x : Nat × W α × W α) : (Sum (Nat × W α × W α) (Nat × W α) × Prop) :=
  let (l,r1,r2) := x
  if HOL.word_lt r1 (n2w 0) then (.inr (l,r2), True)
  else
    let r1 := r1 + r1
    let r2 := r2 + r2
    (.inl (l - 1,r1,r2), l ≠ 0)
def mc_calc_d {α : Type} (x : Nat × W α × W α) := tailrec.SHORT_TAILREC mc_calc_d_step x
def mc_calc_d_pre {α : Type} (x : Nat × W α × W α) : Prop := tailrec.SHORT_TAILREC_PRE mc_calc_d_step x

def mc_cmp_step {α : Type} (x : Nat × W α × WL α × WL α) : (Sum (Nat × W α × WL α × WL α) (Nat × W α × WL α × WL α) × Prop) :=
  let (l,r10,xs,ys) := x
  if r10 = n2w 0 then (.inr (l,r10,xs,ys), True)
  else
    let r10 := r10 - n2w 1
    let cond := w2n r10 < xs.length
    let r8 := HOL.EL (w2n r10) xs
    let cond := cond ∧ w2n r10 < ys.length
    let r9 := HOL.EL (w2n r10) ys
    if r8 = r9 then (.inl (l - 1,r10,xs,ys),cond ∧ l ≠ 0)
    else if word_lo r8 r9 then (.inr (l,n2w 1,xs,ys),cond)
    else (.inr (l,n2w 2,xs,ys),cond)
def mc_cmp {α : Type} (x : Nat × W α × WL α × WL α) := tailrec.SHORT_TAILREC mc_cmp_step x
def mc_cmp_pre {α : Type} (x : Nat × W α × WL α × WL α) : Prop := tailrec.SHORT_TAILREC_PRE mc_cmp_step x

def mc_compare_step {α : Type} (x : Nat × W α × W α × WL α × WL α) : (Sum (Nat × W α × W α × WL α × WL α) (Nat × W α × WL α × WL α) × Prop) :=
  let (l,r10,r11,xs,ys) := x
  if word_lo r10 r11 then (.inr (l,n2w 1,xs,ys), True)
  else if word_lo r11 r10 then (.inr (l,n2w 2,xs,ys), True)
  else
    let cond := mc_cmp_pre (l - 1,r10,xs,ys) ∧ l ≠ 0
    let (l,r10,xs,ys) := mc_cmp (l - 1,r10,xs,ys)
    (.inr (l,r10,xs,ys),cond)
def mc_compare {α : Type} (x : Nat × W α × W α × WL α × WL α) := tailrec.SHORT_TAILREC mc_compare_step x
def mc_compare_pre {α : Type} (x : Nat × W α × W α × WL α × WL α) : Prop := tailrec.SHORT_TAILREC_PRE mc_compare_step x

def mc_copy_down_step {α : Type} (x : Nat × W α × W α × W α × WL α) : (Sum (Nat × W α × W α × W α × WL α) (Nat × WL α) × Prop) :=
  let (l,r8,r10,r11,zs) := x
  if r8 = n2w 0 then (.inr (l,zs), True)
  else
    let cond := w2n r10 < zs.length
    let r0 := HOL.EL (w2n r10) zs
    let r8 := r8 - n2w 1
    let r10 := r10 + n2w 1
    let cond := cond ∧ w2n r11 < zs.length
    let zs := HOL.LUPDATE r0 (w2n r11) zs
    let r11 := r11 + n2w 1
    (.inl (l - 1,r8,r10,r11,zs),cond ∧ l ≠ 0)
def mc_copy_down {α : Type} (x : Nat × W α × W α × W α × WL α) := tailrec.SHORT_TAILREC mc_copy_down_step x
def mc_copy_down_pre {α : Type} (x : Nat × W α × W α × W α × WL α) : Prop := tailrec.SHORT_TAILREC_PRE mc_copy_down_step x

def mc_copy_over_step {α : Type} (x : Nat × W α × WL α × WL α) : (Sum (Nat × W α × WL α × WL α) (Nat × WL α × WL α) × Prop) :=
  let (l,r10,xs,zs) := x
  if r10 = n2w 0 then (.inr (l,xs,zs), True)
  else
    let r10 := r10 - n2w 1
    let cond := w2n r10 < xs.length
    let r0 := HOL.EL (w2n r10) xs
    let cond := cond ∧ w2n r10 < zs.length
    let zs := HOL.LUPDATE r0 (w2n r10) zs
    (.inl (l - 1,r10,xs,zs),cond ∧ l ≠ 0)
def mc_copy_over {α : Type} (x : Nat × W α × WL α × WL α) := tailrec.SHORT_TAILREC mc_copy_over_step x
def mc_copy_over_pre {α : Type} (x : Nat × W α × WL α × WL α) : Prop := tailrec.SHORT_TAILREC_PRE mc_copy_over_step x

def mc_mul_zero_step {α : Type} (x : Nat × W α × W α × WL α) : (Sum (Nat × W α × W α × WL α) (Nat × W α × WL α) × Prop) :=
  let (l,r0,r10,zs) := x
  if r10 = n2w 0 then (.inr (l,r10,zs), True)
  else
    let r10 := r10 - n2w 1
    let cond := w2n r10 < zs.length
    let zs := HOL.LUPDATE r0 (w2n r10) zs
    (.inl (l - 1,r0,r10,zs),cond ∧ l ≠ 0)
def mc_mul_zero {α : Type} (x : Nat × W α × W α × WL α) := tailrec.SHORT_TAILREC mc_mul_zero_step x

def mc_div0_step {α : Type}
    (x : Nat × W α × W α × W α × WL α × WL α × WL α) : (Sum (Nat × W α × W α × W α × WL α × WL α × WL α) (Nat × W α × W α × W α × WL α × WL α × WL α) × Prop) :=
  let (l,r0,r1,r3,xs,ys,zs) := x
  let r6 := r0
  if r3 = n2w 0 then
    let r0 := n2w 0
    (.inr (l,r0,r3,r6,xs,ys,zs), True)
  else
    let r11 := r0
    let r10 := r1
    let r0 := n2w 0
    let cond := tailrec.SHORT_TAILREC_PRE mc_mul_zero_step (l - 1,r0,r10,zs) ∧ l ≠ 0
    let (l,r10,zs) := mc_mul_zero (l - 1,r0,r10,zs)
    let r10 := r11
    let cond := cond ∧ mc_copy_over_pre (l - 1,r10,xs,zs) ∧ l ≠ 0
    let (l,xs,zs) := mc_copy_over (l - 1,r10,xs,zs)
    let r0 := r1
    (.inr (l,r0,r3,r6,xs,ys,zs),cond)
def mc_div0 {α : Type} (x : Nat × W α × W α × W α × WL α × WL α × WL α) := tailrec.SHORT_TAILREC mc_div0_step x

def mc_simple_div_step {α : Type}
    (x : Nat × W α × W α × W α × WL α × WL α) : (Sum (Nat × W α × W α × W α × WL α × WL α) (Nat × W α × W α × W α × WL α × WL α) × Prop) :=
  let (l,r2,r9,r10,xs,zs) := x
  if r10 = n2w 0 then (.inr (l,r2,r9,r10,xs,zs), True)
  else
    let r10 := r10 - n2w 1
    let cond := w2n r10 < xs.length
    let r0 := HOL.EL (w2n r10) xs
    let cond := cond ∧ mc_single_div_pre (r0,r2,r9)
    let (r0,r2,r9) := mc_single_div (r0,r2,r9)
    let cond := cond ∧ w2n r10 < zs.length
    let zs := HOL.LUPDATE r0 (w2n r10) zs
    (.inl (l - 1,r2,r9,r10,xs,zs),cond ∧ l ≠ 0)
def mc_simple_div {α : Type} (x : Nat × W α × W α × W α × WL α × WL α) := tailrec.SHORT_TAILREC mc_simple_div_step x

def mc_div1_step {α : Type}
    (x : Nat × W α × W α × W α × WL α × WL α × WL α) : (Sum (Nat × W α × W α × W α × WL α × WL α × WL α) (Nat × W α × W α × W α × WL α × WL α × WL α) × Prop) :=
  let (l,r0,r1,r3,xs,ys,zs) := x
  let r14 := r3
  let r2 := n2w 0
  let r10 := r2
  let cond := w2n r10 < ys.length
  let r9 := HOL.EL (w2n r10) ys
  let r10 := r0
  let r8 := r0
  let cond := cond ∧ tailrec.SHORT_TAILREC_PRE mc_simple_div_step (l - 1,r2,r9,r10,xs,zs) ∧ l ≠ 0
  let (l,r2,r9,r10,xs,zs) := mc_simple_div (l - 1,r2,r9,r10,xs,zs)
  let r6 := n2w 0
  let r0 := r8
  let r3 := r14
  if r3 = n2w 0 then
    if r2 = n2w 0 then (.inr (l,r0,r3,r6,xs,ys,zs),cond)
    else (.inr (l,r0,r3,n2w 1,xs,ys,zs),cond)
  else
    let r0 := n2w 1
    let r10 : W α := n2w 0
    let cond := cond ∧ w2n r10 < zs.length
    let zs := HOL.LUPDATE r2 (w2n r10) zs
    if r2 = n2w 0 then (.inr (l,r0,r3,r6,xs,ys,zs),cond)
    else (.inr (l,r0,r3,n2w 1,xs,ys,zs),cond)
def mc_div1 {α : Type} (x : Nat × W α × W α × W α × WL α × WL α × WL α) := tailrec.SHORT_TAILREC mc_div1_step x

def mc_fix_step {α : Type} (x : Nat × W α × W α × WL α) : (Sum (Nat × W α × W α × WL α) (Nat × W α × W α × WL α) × Prop) :=
  let (l,r8,r10,zs) := x
  if r10 = n2w 0 then (.inr (l,r8,r10,zs), True)
  else
    let r10 := r10 - n2w 1
    let cond := w2n r10 < zs.length
    let r8 := HOL.EL (w2n r10) zs
    if r8 = n2w 0 then (.inl (l - 1,r8,r10,zs),cond ∧ l ≠ 0)
    else let r10 := r10 + n2w 1; (.inr (l,r8,r10,zs),cond)
def mc_fix {α : Type} (x : Nat × W α × W α × WL α) := tailrec.SHORT_TAILREC mc_fix_step x

def mc_simple_div1_step {α : Type} (x : Nat × W α × W α × W α × WL α) : (Sum (Nat × W α × W α × W α × WL α) (Nat × W α × W α × W α × WL α) × Prop) :=
  let (l,r2,r9,r10,zs) := x
  if r10 = n2w 0 then (.inr (l,r2,r9,r10,zs), True)
  else
    let r10 := r10 - n2w 1
    let cond := w2n r10 < zs.length
    let r0 := HOL.EL (w2n r10) zs
    let cond := cond ∧ mc_single_div_pre (r0,r2,r9)
    let (r0,r2,r9) := mc_single_div (r0,r2,r9)
    let zs := HOL.LUPDATE r0 (w2n r10) zs
    (.inl (l - 1,r2,r9,r10,zs),cond ∧ l ≠ 0)
def mc_simple_div1 {α : Type} (x : Nat × W α × W α × W α × WL α) := tailrec.SHORT_TAILREC mc_simple_div1_step x

def mc_div2_step {α : Type}
    (x : Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) : (Sum (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) (Nat × W α × W α × W α × WL α × WL α × WL α) × Prop) :=
  let (l,r7,r8,r10,r11,r18,xs,ys,zs) := x
  let r9 := r7
  let r2 := n2w 0
  let cond := tailrec.SHORT_TAILREC_PRE mc_simple_div1_step (l - 1,r2,r9,r10,zs) ∧ l ≠ 0
  let (l,r2,r9,r10,zs) := mc_simple_div1 (l - 1,r2,r9,r10,zs)
  let r9 := r11
  let r10 := r9
  let r7 := r8
  let cond := cond ∧ tailrec.SHORT_TAILREC_PRE mc_fix_step (l - 1,r8,r10,zs) ∧ l ≠ 0
  let (l,r8,r10,zs) := mc_fix (l - 1,r8,r10,zs)
  let r6 := r10
  let r10 := r9
  let r3 := r18
  let r8 := r7
  if r3 = n2w 0 then
    let r11 := n2w 0
    let cond := cond ∧ mc_copy_down_pre (l - 1,r8,r10,r11,zs) ∧ l ≠ 0
    let (l,zs) := mc_copy_down (l - 1,r8,r10,r11,zs)
    let r0 := r7
    (.inr (l,r0,r3,r6,xs,ys,zs),cond)
  else
    let r0 := r9
    (.inr (l,r0,r3,r6,xs,ys,zs),cond)
def mc_div2 {α : Type} (x : Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) := tailrec.SHORT_TAILREC mc_div2_step x


def mc_div_adjust_step {α : Type} (x : Nat × W α × W α × W α × W α × WL α × WL α) : (Sum (Nat × W α × W α × W α × W α × WL α × WL α) (Nat × W α × W α × W α × W α × W α × WL α × WL α) × Prop) :=
  let (l,r6,r7,r9,r10,ys,zs) := x
  let r1 := n2w 0
  let r8 := r1
  let r11 := r1
  let r12 := r1
  let cond := mc_adjust_aux_pre (l - 1,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs) ∧ l ≠ 0
  let (l,r6,r7,r8,r9,r10,r11,ys,zs) := mc_adjust_aux (l - 1,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs)
  if r7 = n2w 0 then (.inr (l,r6,r7,r9,r10,r11,ys,zs),cond)
  else if r8 = n2w 0 then (.inr (l,r6,r7,r9,r10,r11,ys,zs),cond)
  else let r7 := r7 - n2w 1; (.inr (l,r6,r7,r9,r10,r11,ys,zs),cond)
def mc_div_adjust {α : Type} (x : Nat × W α × W α × W α × W α × WL α × WL α) := tailrec.SHORT_TAILREC mc_div_adjust_step x

def mc_div_test_step {α : Type} (x : Nat × W α × W α × W α × W α × W α × W α) : (Sum (Nat × W α × W α × W α × W α × W α × W α) (Nat × W α × W α × W α × W α × W α × W α) × Prop) :=
  let (l,r6,r7,r8,r9,r10,r11) := x
  let cond := mc_cmp_mul2_pre (r6,r7,r8,r9,r10,r11)
  let (r0,r6,r7,r8,r9,r10,r11) := mc_cmp_mul2 (r6,r7,r8,r9,r10,r11)
  if r0 = n2w 0 then (.inr (l,r6,r7,r8,r9,r10,r11),cond)
  else
    let r6 := mc_sub1 r6
    let r0 := r6
    let r1 := n2w 0
    let r2 := r8
    let r3 := r1
    let cond := cond ∧ mc_single_mul_add_pre (r0,r1,r2,r3)
    let (r0,r1,r2,r3) := mc_single_mul_add (r0,r1,r2,r3)
    let r2 := r2 + n2w 1
    let (r0,r1,r2,r10,r11) := mc_cmp2 (r0,r2,r10,r11)
    if r1 = n2w 0 then (.inr (l,r6,r7,r8,r9,r10,r11),cond)
    else (.inl (l - 1,r6,r7,r8,r9,r10,r11),cond ∧ l ≠ 0)
def mc_div_test {α : Type} (x : Nat × W α × W α × W α × W α × W α × W α) := tailrec.SHORT_TAILREC mc_div_test_step x

def mc_div_guess_step {α : Type} (x : Nat × W α × W α × W α × W α × W α) : (Sum (Nat × W α × W α × W α × W α × W α) (Nat × W α × W α × W α × W α × W α × W α) × Prop) :=
  let (l,r7,r8,r9,r10,r11) := x
  let r0 := r10
  let r1 := r8
  let r2 := r11
  let cond := mc_div_r1_pre (r0,r1,r2)
  let (r0,r1,r2) := mc_div_r1 (r0,r1,r2)
  let r6 := r0
  let cond := cond ∧ tailrec.SHORT_TAILREC_PRE mc_div_test_step (l - 1,r6,r7,r8,r9,r10,r11) ∧ l ≠ 0
  let (l,r6,r7,r8,r9,r10,r11) := mc_div_test (l - 1,r6,r7,r8,r9,r10,r11)
  (.inr (l,r6,r7,r8,r9,r10,r11),cond)
def mc_div_guess {α : Type} (x : Nat × W α × W α × W α × W α × W α) := tailrec.SHORT_TAILREC mc_div_guess_step x

def mc_div_sub_A {α : Type} (x : W α × W α × W α) : W α × W α × W α :=
  let (r0,r3,r8) := x
  let (r3,r8) := single_sub_word r3 r0 r8
  (r0,r3,r8)

def mc_div_sub {α : Type} (x : W α × W α × W α) : W α × W α × W α := mc_div_sub_A x
def mc_div_sub_pre {α : Type} (x : W α × W α × W α) : Prop := x.2.2 ≠ n2w 0 → x.2.2 = n2w 1

def mc_div_sub_loop_step {α : Type}
    (x : Nat × W α × W α × W α × W α × W α × W α × W α × W α × WL α × WL α) : (Sum (Nat × W α × W α × W α × W α × W α × W α × W α × W α × WL α × WL α) (Nat × W α × W α × W α × W α × W α × WL α × WL α) × Prop) :=
  let (l,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs) := x
  if r9 = r11 then
    let r0 := r12
    let cond := w2n r10 < zs.length
    let r3 := HOL.EL (w2n r10) zs
    let cond := cond ∧ (r8 ≠ n2w 0 → r8 = n2w 1)
    let (r0,r3,r8) := mc_div_sub_A (r0,r3,r8)
    let r1 := r3
    let zs := HOL.LUPDATE r1 (w2n r10) zs
    let r10 := r10 + n2w 1
    (.inr (l,r6,r7,r9,r10,r11,ys,zs),cond)
  else
    let r0 := r6
    let cond := w2n r11 < ys.length
    let r2 := HOL.EL (w2n r11) ys
    let cond := cond ∧ mc_single_mul_pre (r0,r1,r2)
    let (r0,r1,r2) := mc_single_mul (r0,r1,r2)
    let r1 := r12
    let r12 := r2
    let r2 := r0
    let r0 := r7
    let cond := cond ∧ mc_single_mul_pre (r0,r1,r2)
    let (r0,r1,r2) := mc_single_mul (r0,r1,r2)
    let r1 := r12
    let r12 := r2
    let cond := cond ∧ w2n r10 < zs.length
    let r3 := HOL.EL (w2n r10) zs
    let cond := cond ∧ (r8 ≠ n2w 0 → r8 = n2w 1)
    let (r0,r3,r8) := mc_div_sub_A (r0,r3,r8)
    let r0 := r1
    let r1 := r3
    let zs := HOL.LUPDATE r1 (w2n r10) zs
    let r1 := r0
    let r11 := r11 + n2w 1
    let r10 := r10 + n2w 1
    (.inl (l - 1,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs),cond ∧ l ≠ 0)
def mc_div_sub_loop {α : Type} (x : Nat × W α × W α × W α × W α × W α × W α × W α × W α × WL α × WL α) := tailrec.SHORT_TAILREC mc_div_sub_loop_step x

def mc_div_loop_step {α : Type}
    (x : Nat × W α × W α × W α × W α × W α × W α × WL α × WL α) : (Sum (Nat × W α × W α × W α × W α × W α × W α × WL α × WL α) (Nat × W α × W α × W α × W α × W α × W α × WL α × WL α) × Prop) :=
  let (l,r7,r9,r10,r11,r14,r15,ys,zs) := x
  if r10 = n2w 0 then (.inr (l,r7,r9,r10,r11,r14,r15,ys,zs), True)
  else
    let r6 := r14
    let r3 := r15
    let r14 := r7
    let r15 := r9
    let r16 := r10
    let r10 := r10 + r9
    let r10 := r10 - n2w 1
    let cond := w2n r10 < zs.length
    let r0 := HOL.EL (w2n r10) zs
    let r10 := r10 - n2w 1
    let cond := cond ∧ w2n r10 < zs.length
    let r1 := HOL.EL (w2n r10) zs
    let r10 := r10 - n2w 1
    let cond := cond ∧ w2n r10 < zs.length
    let r2 := HOL.EL (w2n r10) zs
    let r11 := r0
    let r10 := r1
    let r9 := r2
    let r7 := r3
    let r8 := r6
    let cond := cond ∧ tailrec.SHORT_TAILREC_PRE mc_div_guess_step (l,r7,r8,r9,r10,r11)
    let (l,r6,r7,r8,r9,r10,r11) := mc_div_guess (l,r7,r8,r9,r10,r11)
    let r0 := r6
    let r6 := r14
    let r9 := r15
    let r10 := r16
    let r10 := r10 - n2w 1
    let r15 := r7
    let r14 := r8
    let r7 := r0
    let cond := cond ∧ tailrec.SHORT_TAILREC_PRE mc_div_adjust_step (l,r6,r7,r9,r10,ys,zs)
    let (l,r6,r7,r9,r10,r11,ys,zs) := mc_div_adjust (l,r6,r7,r9,r10,ys,zs)
    let r10 := r10 - r9
    let r10 := r10 - n2w 1
    let r1 := n2w 0
    let r8 := n2w 1
    let r11 := n2w 0
    let r12 := n2w 0
    let cond := cond ∧ tailrec.SHORT_TAILREC_PRE mc_div_sub_loop_step (l - 1,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs) ∧ l ≠ 0
    let (l,r6,r7,r9,r10,r11,ys,zs) := mc_div_sub_loop (l - 1,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs)
    let r10 := r10 - n2w 1
    let cond := cond ∧ w2n r10 < zs.length
    let zs := HOL.LUPDATE r7 (w2n r10) zs
    let r10 := r10 - r9
    let r7 := r6
    (.inl (l - 1,r7,r9,r10,r11,r14,r15,ys,zs),cond ∧ l ≠ 0)
def mc_div_loop {α : Type} (x : Nat × W α × W α × W α × W α × W α × W α × WL α × WL α) := tailrec.SHORT_TAILREC mc_div_loop_step x

def mc_mul_by_single {α : Type} :
    (Nat × W α × W α × W α × W α × W α × WL α × WL α) →
    (Nat × W α × W α × W α × W α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × WL α × WL α)) (fun (l,r1,r8,r9,r10,r11,xs,zs) =>
    if r9 = r11 then
      let cond := w2n r10 < zs.length
      let zs := HOL.LUPDATE r1 (w2n r10) zs
      let r10 := r10 + n2w 1
      (Sum.inr (l,r1,r8,r9,r10,xs,zs), cond)
    else
      let cond := w2n r11 < xs.length
      let r2 := HOL.EL (w2n r11) xs
      let r0 := r8
      let r3 := n2w 0
      let cond := cond ∧ mc_single_mul_add_pre (r0,r1,r2,r3)
      let (r0,r1,r2,r3) := mc_single_mul_add (r0,r1,r2,r3)
      let cond := cond ∧ w2n r10 < zs.length
      let zs := HOL.LUPDATE r0 (w2n r10) zs
      let r1 := r2
      let r10 := r10 + n2w 1
      let r11 := r11 + n2w 1
      (Sum.inl (l - 1,r1,r8,r9,r10,r11,xs,zs), cond ∧ l ≠ 0))

def mc_mul_by_single_pre {α : Type} :
    (Nat × W α × W α × W α × W α × W α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × WL α × WL α)) (fun (l,r1,r8,r9,r10,r11,xs,zs) =>
    if r9 = r11 then
      let cond := w2n r10 < zs.length
      let zs := HOL.LUPDATE r1 (w2n r10) zs
      let r10 := r10 + n2w 1
      (Sum.inr (l,r1,r8,r9,r10,xs,zs), cond)
    else
      let cond := w2n r11 < xs.length
      let r2 := HOL.EL (w2n r11) xs
      let r0 := r8
      let r3 := n2w 0
      let cond := cond ∧ mc_single_mul_add_pre (r0,r1,r2,r3)
      let (r0,r1,r2,r3) := mc_single_mul_add (r0,r1,r2,r3)
      let cond := cond ∧ w2n r10 < zs.length
      let zs := HOL.LUPDATE r0 (w2n r10) zs
      let r1 := r2
      let r10 := r10 + n2w 1
      let r11 := r11 + n2w 1
      (Sum.inl (l - 1,r1,r8,r9,r10,r11,xs,zs), cond ∧ l ≠ 0))

def mc_top_two {α : Type} :
    (Nat × W α × W α × W α × W α × W α × W α × WL α) →
    (Nat × W α × W α × W α × W α × W α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × W α × W α × W α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α)) (fun (l,r0,r1,r3,r8,r9,r11,ys) =>
    if r9 = r11 then
      let r1 := r3
      (Sum.inr (l,r0,r1,r8,r9,r11,ys), True)
    else
      let r3 := r0
      let cond := w2n r11 < ys.length
      let r2 := HOL.EL (w2n r11) ys
      let r0 := r8
      let cond := cond ∧ mc_single_mul_pre (r0,r1,r2)
      let (r0,r1,r2) := mc_single_mul (r0,r1,r2)
      let r1 := r2
      let r11 := r11 + n2w 1
      (Sum.inl (l - 1,r0,r1,r3,r8,r9,r11,ys), cond ∧ l ≠ 0))

def mc_top_two_pre {α : Type} :
    (Nat × W α × W α × W α × W α × W α × W α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × W α × W α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α)) (fun (l,r0,r1,r3,r8,r9,r11,ys) =>
    if r9 = r11 then
      let r1 := r3
      (Sum.inr (l,r0,r1,r8,r9,r11,ys), True)
    else
      let r3 := r0
      let cond := w2n r11 < ys.length
      let r2 := HOL.EL (w2n r11) ys
      let r0 := r8
      let cond := cond ∧ mc_single_mul_pre (r0,r1,r2)
      let (r0,r1,r2) := mc_single_mul (r0,r1,r2)
      let r1 := r2
      let r11 := r11 + n2w 1
      (Sum.inl (l - 1,r0,r1,r3,r8,r9,r11,ys), cond ∧ l ≠ 0))

def mc_fix_pre {α : Type} :
    (Nat × W α × W α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × WL α)) (β := (Nat × W α × W α × WL α)) (fun (l,r8,r10,zs) =>
    if r10 = n2w 0 then (Sum.inr (l,r8,r10,zs), True)
    else
      let r10 := r10 - n2w 1
      let cond := w2n r10 < zs.length
      let r8 := HOL.EL (w2n r10) zs
      if r8 = n2w 0 then (Sum.inl (l - 1,r8,r10,zs), cond ∧ l ≠ 0)
      else
        let r10 := r10 + n2w 1
        (Sum.inr (l,r8,r10,zs), cond))

def mc_simple_div1_pre {α : Type} :
    (Nat × W α × W α × W α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × WL α)) (β := (Nat × W α × W α × W α × WL α)) (fun (l,r2,r9,r10,zs) =>
    if r10 = n2w 0 then (Sum.inr (l,r2,r9,r10,zs), True)
    else
      let r10 := r10 - n2w 1
      let cond := w2n r10 < zs.length
      let r0 := HOL.EL (w2n r10) zs
      let cond := cond ∧ mc_single_div_pre (r0,r2,r9)
      let (r0,r2,r9) := mc_single_div (r0,r2,r9)
      let zs := HOL.LUPDATE r0 (w2n r10) zs
      (Sum.inl (l - 1,r2,r9,r10,zs), cond ∧ l ≠ 0))

def mc_simple_div_pre {α : Type} :
    (Nat × W α × W α × W α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × WL α × WL α)) (fun (l,r2,r9,r10,xs,zs) =>
    if r10 = n2w 0 then (Sum.inr (l,r2,r9,r10,xs,zs), True)
    else
      let r10 := r10 - n2w 1
      let cond := w2n r10 < xs.length
      let r0 := HOL.EL (w2n r10) xs
      let cond := cond ∧ mc_single_div_pre (r0,r2,r9)
      let (r0,r2,r9) := mc_single_div (r0,r2,r9)
      let cond := cond ∧ w2n r10 < zs.length
      let zs := HOL.LUPDATE r0 (w2n r10) zs
      (Sum.inl (l - 1,r2,r9,r10,xs,zs), cond ∧ l ≠ 0))

def mc_div_sub_aux1 {α : Type} :
    (Nat × W α × W α × W α × W α × W α × WL α × WL α) →
    (Nat × W α × W α × W α × W α × W α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α × WL α)) (fun (l,r1,r4,r8,r9,r10,ys,zs) =>
    if r1 = n2w 1 then
      let r1 := n2w 0
      (Sum.inr (l,r1,r4,r8,r9,r10,ys,zs), True)
    else
      let r1 := r1 - n2w 1
      let cond := w2n r10 < ys.length
      let r8 := HOL.EL (w2n r10) ys
      let cond := cond ∧ w2n r10 < zs.length
      let r9 := HOL.EL (w2n r10) zs
      let cond := cond ∧ (r4 ≠ n2w 0 → r4 = n2w 1)
      let (r8,r4) := single_sub_word r8 r9 r4
      let zs := HOL.LUPDATE r8 (w2n r10) zs
      let r10 := r10 + n2w 1
      (Sum.inl (l - 1,r1,r4,r8,r9,r10,ys,zs), cond ∧ l ≠ 0))

def mc_div_sub_aux1_pre {α : Type} :
    (Nat × W α × W α × W α × W α × W α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α × WL α)) (fun (l,r1,r4,r8,r9,r10,ys,zs) =>
    if r1 = n2w 1 then
      let r1 := n2w 0
      (Sum.inr (l,r1,r4,r8,r9,r10,ys,zs), True)
    else
      let r1 := r1 - n2w 1
      let cond := w2n r10 < ys.length
      let r8 := HOL.EL (w2n r10) ys
      let cond := cond ∧ w2n r10 < zs.length
      let r9 := HOL.EL (w2n r10) zs
      let cond := cond ∧ (r4 ≠ n2w 0 → r4 = n2w 1)
      let (r8,r4) := single_sub_word r8 r9 r4
      let zs := HOL.LUPDATE r8 (w2n r10) zs
      let r10 := r10 + n2w 1
      (Sum.inl (l - 1,r1,r4,r8,r9,r10,ys,zs), cond ∧ l ≠ 0))

def mc_div_sub_aux {α : Type} :
    (Nat × W α × W α × W α × WL α × WL α) →
    (Nat × W α × W α × W α × W α × W α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α × WL α)) (fun (l,r1,r8,r9,ys,zs) =>
    let r10 := n2w 0
    let r1 := r1 + n2w 1
    let r4 := n2w 1
    let cond := mc_div_sub_aux1_pre (l - 1,r1,r4,r8,r9,r10,ys,zs) ∧ l ≠ 0
    let (l,r1,r4,r8,r9,r10,ys,zs) := mc_div_sub_aux1 (l - 1,r1,r4,r8,r9,r10,ys,zs)
    (Sum.inr (l,r1,r4,r8,r9,r10,ys,zs), cond))

def mc_div_sub_aux_pre {α : Type} :
    (Nat × W α × W α × W α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α × WL α)) (fun (l,r1,r8,r9,ys,zs) =>
    let r10 := n2w 0
    let r1 := r1 + n2w 1
    let r4 := n2w 1
    let cond := mc_div_sub_aux1_pre (l - 1,r1,r4,r8,r9,r10,ys,zs) ∧ l ≠ 0
    let (l,r1,r4,r8,r9,r10,ys,zs) := mc_div_sub_aux1 (l - 1,r1,r4,r8,r9,r10,ys,zs)
    (Sum.inr (l,r1,r4,r8,r9,r10,ys,zs), cond))

def mc_div_sub1 {α : Type} :
    (Nat × W α × W α × W α × WL α × WL α) →
    (Nat × W α × W α × W α × W α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × WL α × WL α)) (fun (l,r1,r8,r9,ys,zs) =>
    let cond := mc_div_sub_aux_pre (l,r1,r8,r9,ys,zs)
    let (l,r1,r4,r8,r9,r10,ys,zs) := mc_div_sub_aux (l,r1,r8,r9,ys,zs)
    (Sum.inr (l,r1,r8,r9,r10,ys,zs), cond))

def mc_div_sub1_pre {α : Type} :
    (Nat × W α × W α × W α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × WL α × WL α)) (fun (l,r1,r8,r9,ys,zs) =>
    let cond := mc_div_sub_aux_pre (l,r1,r8,r9,ys,zs)
    let (l,r1,r4,r8,r9,r10,ys,zs) := mc_div_sub_aux (l,r1,r8,r9,ys,zs)
    (Sum.inr (l,r1,r8,r9,r10,ys,zs), cond))

def mc_div_sub_call {α : Type} :
    (Nat × W α × W α × W α × WL α × WL α) → (Nat × W α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × WL α × WL α)) (fun (l,r1,r2,r6,ys,zs) =>
    if r2 = n2w 0 then (Sum.inr (l,r6,ys,zs), True)
    else if r6 = n2w 0 then (Sum.inr (l,r6,ys,zs), True)
    else
      let r8 := r6
      let r9 := r6
      let r3 := r1
      let cond := mc_div_sub1_pre (l,r1,r8,r9,ys,zs)
      let (l,r1,r8,r9,r10,ys,zs) := mc_div_sub1 (l,r1,r8,r9,ys,zs)
      let r10 := r3
      let cond := cond ∧ mc_fix_pre (l - 1,r8,r10,zs) ∧ l ≠ 0
      let (l,r8,r10,zs) := mc_fix (l - 1,r8,r10,zs)
      let r6 := r10
      (Sum.inr (l,r6,ys,zs), cond))

def mc_div_sub_call_pre {α : Type} :
    (Nat × W α × W α × W α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × WL α × WL α)) (fun (l,r1,r2,r6,ys,zs) =>
    if r2 = n2w 0 then (Sum.inr (l,r6,ys,zs), True)
    else if r6 = n2w 0 then (Sum.inr (l,r6,ys,zs), True)
    else
      let r8 := r6
      let r9 := r6
      let r3 := r1
      let cond := mc_div_sub1_pre (l,r1,r8,r9,ys,zs)
      let (l,r1,r8,r9,r10,ys,zs) := mc_div_sub1 (l,r1,r8,r9,ys,zs)
      let r10 := r3
      let cond := cond ∧ mc_fix_pre (l - 1,r8,r10,zs) ∧ l ≠ 0
      let (l,r8,r10,zs) := mc_fix (l - 1,r8,r10,zs)
      let r6 := r10
      (Sum.inr (l,r6,ys,zs), cond))

def mc_div_sub_loop_pre {α : Type} :
    (Nat × W α × W α × W α × W α × W α × W α × W α × W α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × W α × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α × WL α)) (fun (l,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs) =>
    if r9 = r11 then
      let r0 := r12
      let cond := w2n r10 < zs.length
      let r3 := HOL.EL (w2n r10) zs
      let cond := cond ∧ mc_div_sub_pre (r0,r3,r8)
      let (r0,r3,r8) := mc_div_sub (r0,r3,r8)
      let r1 := r3
      let zs := HOL.LUPDATE r1 (w2n r10) zs
      let r10 := r10 + n2w 1
      (Sum.inr (l,r6,r7,r9,r10,r11,ys,zs), cond)
    else
      let r0 := r6
      let cond := w2n r11 < ys.length
      let r2 := HOL.EL (w2n r11) ys
      let cond := cond ∧ mc_single_mul_pre (r0,r1,r2)
      let (r0,r1,r2) := mc_single_mul (r0,r1,r2)
      let r1 := r12
      let r12 := r2
      let r2 := r0
      let r0 := r7
      let cond := cond ∧ mc_single_mul_pre (r0,r1,r2)
      let (r0,r1,r2) := mc_single_mul (r0,r1,r2)
      let r1 := r12
      let r12 := r2
      let cond := cond ∧ w2n r10 < zs.length
      let r3 := HOL.EL (w2n r10) zs
      let cond := cond ∧ mc_div_sub_pre (r0,r3,r8)
      let (r0,r3,r8) := mc_div_sub (r0,r3,r8)
      let r0 := r1
      let r1 := r3
      let zs := HOL.LUPDATE r1 (w2n r10) zs
      let r1 := r0
      let r11 := r11 + n2w 1
      let r10 := r10 + n2w 1
      (Sum.inl (l - 1,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs), cond ∧ l ≠ 0))

def mc_div_test_pre {α : Type} :
    (Nat × W α × W α × W α × W α × W α × W α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × W α × W α)) (β := (Nat × W α × W α × W α × W α × W α × W α)) (fun (l,r6,r7,r8,r9,r10,r11) =>
    let cond := mc_cmp_mul2_pre (r6,r7,r8,r9,r10,r11)
    let (r0,r6,r7,r8,r9,r10,r11) := mc_cmp_mul2 (r6,r7,r8,r9,r10,r11)
    if r0 = n2w 0 then (Sum.inr (l,r6,r7,r8,r9,r10,r11), cond)
    else
      let r6 := mc_sub1 r6
      let r0 := r6
      let r1 := n2w 0
      let r2 := r8
      let r3 := r1
      let cond := cond ∧ mc_single_mul_add_pre (r0,r1,r2,r3)
      let (r0,r1,r2,r3) := mc_single_mul_add (r0,r1,r2,r3)
      let r2 := r2 + n2w 1
      let (r0,r1,r2,r10,r11) := mc_cmp2 (r0,r2,r10,r11)
      if r1 = n2w 0 then (Sum.inr (l,r6,r7,r8,r9,r10,r11), cond)
      else (Sum.inl (l - 1,r6,r7,r8,r9,r10,r11), cond ∧ l ≠ 0))

def mc_div_guess_pre {α : Type} :
    (Nat × W α × W α × W α × W α × W α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × W α)) (β := (Nat × W α × W α × W α × W α × W α × W α)) (fun (l,r7,r8,r9,r10,r11) =>
    let r0 := r10
    let r1 := r8
    let r2 := r11
    let cond := mc_div_r1_pre (r0,r1,r2)
    let (r0,r1,r2) := mc_div_r1 (r0,r1,r2)
    let r6 := r0
    let cond := cond ∧ mc_div_test_pre (l - 1,r6,r7,r8,r9,r10,r11) ∧ l ≠ 0
    let (l,r6,r7,r8,r9,r10,r11) := mc_div_test (l - 1,r6,r7,r8,r9,r10,r11)
    (Sum.inr (l,r6,r7,r8,r9,r10,r11), cond))

def mc_div_adjust_pre {α : Type} :
    (Nat × W α × W α × W α × W α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α × WL α)) (fun (l,r6,r7,r9,r10,ys,zs) =>
    let r1 := n2w 0
    let r8 := r1
    let r11 := r1
    let r12 := r1
    let cond := mc_adjust_aux_pre (l - 1,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs) ∧ l ≠ 0
    let (l,r6,r7,r8,r9,r10,r11,ys,zs) := mc_adjust_aux (l - 1,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs)
    if r7 = n2w 0 then (Sum.inr (l,r6,r7,r9,r10,r11,ys,zs), cond)
    else if r8 = n2w 0 then (Sum.inr (l,r6,r7,r9,r10,r11,ys,zs), cond)
    else
      let r7 := r7 - n2w 1
      (Sum.inr (l,r6,r7,r9,r10,r11,ys,zs), cond))

def mc_div_loop_pre {α : Type} :
    (Nat × W α × W α × W α × W α × W α × W α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × W α × WL α × WL α)) (fun (l,r7,r9,r10,r11,r14,r15,ys,zs) =>
    if r10 = n2w 0 then (Sum.inr (l,r7,r9,r10,r11,r14,r15,ys,zs), True)
    else
      let r6 := r14
      let r3 := r15
      let r14 := r7
      let r15 := r9
      let r16 := r10
      let r10 := r10 + r9
      let r10 := r10 - n2w 1
      let cond := w2n r10 < zs.length
      let r0 := HOL.EL (w2n r10) zs
      let r10 := r10 - n2w 1
      let cond := cond ∧ w2n r10 < zs.length
      let r1 := HOL.EL (w2n r10) zs
      let r10 := r10 - n2w 1
      let cond := cond ∧ w2n r10 < zs.length
      let r2 := HOL.EL (w2n r10) zs
      let r11 := r0
      let r10 := r1
      let r9 := r2
      let r7 := r3
      let r8 := r6
      let cond := cond ∧ mc_div_guess_pre (l,r7,r8,r9,r10,r11)
      let (l,r6,r7,r8,r9,r10,r11) := mc_div_guess (l,r7,r8,r9,r10,r11)
      let r0 := r6
      let r6 := r14
      let r9 := r15
      let r10 := r16
      let r10 := r10 - n2w 1
      let r15 := r7
      let r14 := r8
      let r7 := r0
      let cond := cond ∧ mc_div_adjust_pre (l,r6,r7,r9,r10,ys,zs)
      let (l,r6,r7,r9,r10,r11,ys,zs) := mc_div_adjust (l,r6,r7,r9,r10,ys,zs)
      let r10 := r10 - r9
      let r10 := r10 - n2w 1
      let r1 := n2w 0
      let r8 := r1
      let r8 := n2w 1
      let r11 := r1
      let r12 := r1
      let cond := cond ∧ mc_div_sub_loop_pre (l - 1,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs) ∧ l ≠ 0
      let (l,r6,r7,r9,r10,r11,ys,zs) := mc_div_sub_loop (l - 1,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs)
      let r10 := r10 - n2w 1
      let cond := cond ∧ w2n r10 < zs.length
      let zs := HOL.LUPDATE r7 (w2n r10) zs
      let r10 := r10 - r9
      let r7 := r6
      (Sum.inl (l - 1,r7,r9,r10,r11,r14,r15,ys,zs), cond ∧ l ≠ 0))

def mc_div2_pre {α : Type} :
    (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × W α × W α × WL α × WL α × WL α)) (fun (l,r7,r8,r10,r11,r18,xs,ys,zs) =>
    let r9 := r7
    let r2 := n2w 0
    let cond := mc_simple_div1_pre (l - 1,r2,r9,r10,zs) ∧ l ≠ 0
    let (l,r2,r9,r10,zs) := mc_simple_div1 (l - 1,r2,r9,r10,zs)
    let r9 := r11
    let r10 := r9
    let r7 := r8
    let cond := cond ∧ mc_fix_pre (l - 1,r8,r10,zs) ∧ l ≠ 0
    let (l,r8,r10,zs) := mc_fix (l - 1,r8,r10,zs)
    let r6 := r10
    let r10 := r9
    let r3 := r18
    let r8 := r7
    if r3 = n2w 0 then
      let r11 := n2w 0
      let cond := cond ∧ mc_copy_down_pre (l - 1,r8,r10,r11,zs) ∧ l ≠ 0
      let (l,zs) := mc_copy_down (l - 1,r8,r10,r11,zs)
      let r0 := r7
      (Sum.inr (l,r0,r3,r6,xs,ys,zs), cond)
    else
      let r0 := r9
      (Sum.inr (l,r0,r3,r6,xs,ys,zs), cond))

def mc_div3 {α : Type} :
    (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) →
    (Nat × W α × W α × W α × WL α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × W α × W α × WL α × WL α × WL α)) (fun (l,r2,r7,r9,r18,r19,xs,ys,zs) =>
    let r1 := n2w 0
    let r8 := r2
    let r10 := r1
    let r11 := r1
    let cond := mc_mul_by_single_pre (l - 1,r1,r8,r9,r10,r11,xs,zs) ∧ l ≠ 0
    let (l,r1,r8,r9,r10,xs,zs) := mc_mul_by_single (l - 1,r1,r8,r9,r10,r11,xs,zs)
    let r1 := n2w 0
    let cond := cond ∧ w2n r10 < zs.length
    let zs := HOL.LUPDATE r1 (w2n r10) zs
    let r0 := n2w 0
    let r1 := r0
    let r3 := r0
    let r11 := r0
    let r9 := r7
    let cond := cond ∧ mc_top_two_pre (l - 1,r0,r1,r3,r8,r9,r11,ys) ∧ l ≠ 0
    let (l,r0,r1,r8,r9,r11,ys) := mc_top_two (l - 1,r0,r1,r3,r8,r9,r11,ys)
    let r7 := r8
    let r11 := r9
    let r10 := r19
    let r10 := r10 - r9
    let r10 := r10 + n2w 2
    let r14 := r0
    let r15 := r1
    let r17 := r10
    let cond := cond ∧ mc_div_loop_pre (l - 1,r7,r9,r10,r11,r14,r15,ys,zs) ∧ l ≠ 0
    let (l,r7,r9,r10,r11,r14,r15,ys,zs) := mc_div_loop (l - 1,r7,r9,r10,r11,r14,r15,ys,zs)
    let r8 := r17
    let r11 := r9
    let r10 := r9
    let cond := cond ∧ mc_div2_pre (l,r7,r8,r10,r11,r18,xs,ys,zs)
    let (l,r0,r3,r6,xs,ys,zs) := mc_div2 (l,r7,r8,r10,r11,r18,xs,ys,zs)
    (Sum.inr (l,r0,r3,r6,xs,ys,zs), cond))

def mc_div3_pre {α : Type} :
    (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × W α × W α × WL α × WL α × WL α)) (fun (l,r2,r7,r9,r18,r19,xs,ys,zs) =>
    let r1 := n2w 0
    let r8 := r2
    let r10 := r1
    let r11 := r1
    let cond := mc_mul_by_single_pre (l - 1,r1,r8,r9,r10,r11,xs,zs) ∧ l ≠ 0
    let (l,r1,r8,r9,r10,xs,zs) := mc_mul_by_single (l - 1,r1,r8,r9,r10,r11,xs,zs)
    let r1 := n2w 0
    let cond := cond ∧ w2n r10 < zs.length
    let zs := HOL.LUPDATE r1 (w2n r10) zs
    let r0 := n2w 0
    let r1 := r0
    let r3 := r0
    let r11 := r0
    let r9 := r7
    let cond := cond ∧ mc_top_two_pre (l - 1,r0,r1,r3,r8,r9,r11,ys) ∧ l ≠ 0
    let (l,r0,r1,r8,r9,r11,ys) := mc_top_two (l - 1,r0,r1,r3,r8,r9,r11,ys)
    let r7 := r8
    let r11 := r9
    let r10 := r19
    let r10 := r10 - r9
    let r10 := r10 + n2w 2
    let r14 := r0
    let r15 := r1
    let r17 := r10
    let cond := cond ∧ mc_div_loop_pre (l - 1,r7,r9,r10,r11,r14,r15,ys,zs) ∧ l ≠ 0
    let (l,r7,r9,r10,r11,r14,r15,ys,zs) := mc_div_loop (l - 1,r7,r9,r10,r11,r14,r15,ys,zs)
    let r8 := r17
    let r11 := r9
    let r10 := r9
    let cond := cond ∧ mc_div2_pre (l,r7,r8,r10,r11,r18,xs,ys,zs)
    let (l,r0,r3,r6,xs,ys,zs) := mc_div2 (l,r7,r8,r10,r11,r18,xs,ys,zs)
    (Sum.inr (l,r0,r3,r6,xs,ys,zs), cond))

def mc_mul_zero_pre {α : Type} :
    (Nat × W α × W α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × WL α)) (β := (Nat × W α × WL α)) (fun (l,r0,r10,zs) =>
    if r10 = n2w 0 then (Sum.inr (l,r10,zs), True)
    else
      let r10 := r10 - n2w 1
      let cond := w2n r10 < zs.length
      let zs := HOL.LUPDATE r0 (w2n r10) zs
      (Sum.inl (l - 1,r0,r10,zs), cond ∧ l ≠ 0))

def mc_div0_pre {α : Type} :
    (Nat × W α × W α × W α × WL α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × W α × W α × WL α × WL α × WL α)) (fun (l,r0,r1,r3,xs,ys,zs) =>
    let r6 := r0
    if r3 = n2w 0 then
      let r0 := n2w 0
      (Sum.inr (l,r0,r3,r6,xs,ys,zs), True)
    else
      let r11 := r0
      let r10 := r1
      let r0 := n2w 0
      let cond := mc_mul_zero_pre (l - 1,r0,r10,zs) ∧ l ≠ 0
      let (l,r10,zs) := mc_mul_zero (l - 1,r0,r10,zs)
      let r10 := r11
      let cond := cond ∧ mc_copy_over_pre (l - 1,r10,xs,zs) ∧ l ≠ 0
      let (l,xs,zs) := mc_copy_over (l - 1,r10,xs,zs)
      let r0 := r1
      (Sum.inr (l,r0,r3,r6,xs,ys,zs), cond))

def mc_div1_pre {α : Type} :
    (Nat × W α × W α × W α × WL α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × W α × W α × WL α × WL α × WL α)) (fun (l,r0,r1,r3,xs,ys,zs) =>
    let r14 := r3
    let r2 := n2w 0
    let r10 := r2
    let cond := w2n r10 < ys.length
    let r9 := HOL.EL (w2n r10) ys
    let r10 := r0
    let r8 := r0
    let cond := cond ∧ mc_simple_div_pre (l - 1,r2,r9,r10,xs,zs) ∧ l ≠ 0
    let (l,r2,r9,r10,xs,zs) := mc_simple_div (l - 1,r2,r9,r10,xs,zs)
    let r6 := n2w 0
    let r0 := r8
    let r3 := r14
    if r3 = n2w 0 then
      if r2 = n2w 0 then (Sum.inr (l,r0,r3,r6,xs,ys,zs), cond)
      else
        let r6 := n2w 1
        (Sum.inr (l,r0,r3,r6,xs,ys,zs), cond)
    else
      let r0 := n2w 1
      let r10 : W α := n2w 0
      let cond := cond ∧ w2n r10 < zs.length
      let zs := HOL.LUPDATE r2 (w2n r10) zs
      if r2 = n2w 0 then (Sum.inr (l,r0,r3,r6,xs,ys,zs), cond)
      else
        let r6 := n2w 1
        (Sum.inr (l,r0,r3,r6,xs,ys,zs), cond))

def mc_div_pre {α : Type} :
    (Nat × W α × W α × W α × WL α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × W α × W α × WL α × WL α × WL α)) (fun (l,r0,r1,r3,xs,ys,zs) =>
    if HOL.word_lo r0 r1 then
      let cond := mc_div0_pre (l,r0,r1,r3,xs,ys,zs)
      let (l,r0,r3,r6,xs,ys,zs) := mc_div0 (l,r0,r1,r3,xs,ys,zs)
      (Sum.inr (l,r0,r3,r6,xs,ys,zs), cond)
    else if r1 = n2w 1 then
      let cond := mc_div1_pre (l,r0,r1,r3,xs,ys,zs)
      let (l,r0,r3,r6,xs,ys,zs) := mc_div1 (l,r0,r1,r3,xs,ys,zs)
      (Sum.inr (l,r0,r3,r6,xs,ys,zs), cond)
    else
      let r18 := r3
      let r19 := r0
      let r7 := r1
      let r9 := r0
      let r10 := r1
      let r10 := r10 - n2w 1
      let cond := w2n r10 < ys.length
      let r1 := HOL.EL (w2n r10) ys
      let r2 := n2w 1
      let cond := cond ∧ mc_calc_d_pre (l - 1,r1,r2) ∧ l ≠ 0
      let (l,r2) := mc_calc_d (l - 1,r1,r2)
      let cond := cond ∧ mc_div3_pre (l,r2,r7,r9,r18,r19,xs,ys,zs)
      let (l,r0,r3,r6,xs,ys,zs) := mc_div3 (l,r2,r7,r9,r18,r19,xs,ys,zs)
      (Sum.inr (l,r0,r3,r6,xs,ys,zs), cond))

def mc_div {α : Type} :
    (Nat × W α × W α × W α × WL α × WL α × WL α) →
    (Nat × W α × W α × W α × WL α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × W α × W α × WL α × WL α × WL α)) (fun (l,r0,r1,r3,xs,ys,zs) =>
    if HOL.word_lo r0 r1 then
      let cond := mc_div0_pre (l,r0,r1,r3,xs,ys,zs)
      let (l,r0,r3,r6,xs,ys,zs) := mc_div0 (l,r0,r1,r3,xs,ys,zs)
      (Sum.inr (l,r0,r3,r6,xs,ys,zs), cond)
    else if r1 = n2w 1 then
      let cond := mc_div1_pre (l,r0,r1,r3,xs,ys,zs)
      let (l,r0,r3,r6,xs,ys,zs) := mc_div1 (l,r0,r1,r3,xs,ys,zs)
      (Sum.inr (l,r0,r3,r6,xs,ys,zs), cond)
    else
      let r18 := r3
      let r19 := r0
      let r7 := r1
      let r9 := r0
      let r10 := r1
      let r10 := r10 - n2w 1
      let cond := w2n r10 < ys.length
      let r1 := HOL.EL (w2n r10) ys
      let r2 := n2w 1
      let cond := cond ∧ mc_calc_d_pre (l - 1,r1,r2) ∧ l ≠ 0
      let (l,r2) := mc_calc_d (l - 1,r1,r2)
      let cond := cond ∧ mc_div3_pre (l,r2,r7,r9,r18,r19,xs,ys,zs)
      let (l,r0,r3,r6,xs,ys,zs) := mc_div3 (l,r2,r7,r9,r18,r19,xs,ys,zs)
      (Sum.inr (l,r0,r3,r6,xs,ys,zs), cond))

/- HOL4 library definition mc_multiword$mc_iadd1. -/
def mc_iadd1 {α : Type} : (W α × W α × WL α × WL α) → (W α × W α × W α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (W α × W α × WL α × WL α)) (β := (W α × W α × W α × WL α × WL α))
    (fun (r1,r2,xs,ys) =>
       (let
          r0 := (n2w 0);
          if word_lo r1 r2 then (let (xs,ys) := (ys,xs); let r0 := (n2w 1); (Sum.inr (r1,r2,r0,xs,ys),True))
          else (let r8 := r1; let r1 := r2; let r2 := r8; (Sum.inr (r1,r2,r0,xs,ys),True))))

/- HOL4 library definition mc_multiword$mc_iadd2. -/
def mc_iadd2 {α : Type} : (W α × W α × W α × W α × WL α × WL α) → (W α × W α × W α × W α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (W α × W α × W α × W α × WL α × WL α)) (β := (W α × W α × W α × W α × WL α × WL α))
    (fun (r1,r2,r10,r12,xs,ys) =>
       (let
          r0 := (n2w 0);
          if r10 = (n2w 1) then (let (xs,ys) := (ys,xs); let r12 := r12 ^^^ (n2w 1); let r0 := (n2w 1); (Sum.inr (r1,r2,r0,r12,xs,ys),True))
          else (let r8 := r1; let r1 := r2; let r2 := r8; (Sum.inr (r1,r2,r0,r12,xs,ys),True))))

/- HOL4 library definition mc_multiword$mc_iadd3. -/
def mc_iadd3 {α : Type} : (W α × WL α × WL α) → (WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (W α × WL α × WL α)) (β := (WL α × WL α))
    (fun (r0,xs,ys) => if r0 = (n2w 0) then (Sum.inr (xs,ys),True) else (let (xs,ys) := (ys,xs); (Sum.inr (xs,ys),True)))

/- HOL4 library definition mc_multiword$mc_sub_loop1. -/
def mc_sub_loop1 {α : Type} : (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) → (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α))
    (fun (l,r1,r3,r8,r9,r10,xs,ys,zs) =>
       if r1 = (n2w 1) then (let r1 := (n2w 0); (Sum.inr (l,r1,r3,r8,r9,r10,xs,ys,zs),True))
       else
         (let
            r1 := r1 - (n2w 1);
            let cond := (w2n r10 < xs.length);
            let r8 := (EL (w2n r10) xs);
            let cond := (cond ∧ w2n r10 < ys.length);
            let r9 := (EL (w2n r10) ys);
            let cond := (cond ∧ (r3 ≠ (n2w 0) → r3 = (n2w 1)));
            let (r8,r3) := single_sub_word r8 r9 r3;
            let cond := (cond ∧ w2n r10 < zs.length);
            let zs := (LUPDATE r8 (w2n r10) zs);
            let r10 := r10 + (n2w 1);
            (Sum.inl (l - 1,r1,r3,r8,r9,r10,xs,ys,zs),cond ∧ l ≠ 0)))

/- HOL4 library definition mc_multiword$mc_sub_loop2. -/
def mc_sub_loop2 {α : Type} : (Nat × W α × W α × W α × W α × W α × WL α × WL α) → (Nat × W α × W α × W α × W α × W α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α × WL α))
    (fun (l,r1,r3,r8,r9,r10,xs,zs) =>
       if r1 = (n2w 1) then (let r1 := (n2w 0); (Sum.inr (l,r1,r3,r8,r9,r10,xs,zs),True))
       else
         (let
            r1 := r1 - (n2w 1);
            let cond := (w2n r10 < xs.length);
            let r8 := (EL (w2n r10) xs);
            let cond := (cond ∧ (r3 ≠ (n2w 0) → r3 = (n2w 1)));
            let (r8,r3) := single_sub_word r8 r9 r3;
            let cond := (cond ∧ w2n r10 < zs.length);
            let zs := (LUPDATE r8 (w2n r10) zs);
            let r10 := r10 + (n2w 1);
            (Sum.inl (l - 1,r1,r3,r8,r9,r10,xs,zs),cond ∧ l ≠ 0)))

/- HOL4 library definition mc_multiword$mc_sub_loop1_pre. -/
def mc_sub_loop1_pre {α : Type} : (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α))
    (fun (l,r1,r3,r8,r9,r10,xs,ys,zs) =>
       if r1 = (n2w 1) then (let r1 := (n2w 0); (Sum.inr (l,r1,r3,r8,r9,r10,xs,ys,zs),True))
       else
         (let
            r1 := r1 - (n2w 1);
            let cond := (w2n r10 < xs.length);
            let r8 := (EL (w2n r10) xs);
            let cond := (cond ∧ w2n r10 < ys.length);
            let r9 := (EL (w2n r10) ys);
            let cond := (cond ∧ (r3 ≠ (n2w 0) → r3 = (n2w 1)));
            let (r8,r3) := single_sub_word r8 r9 r3;
            let cond := (cond ∧ w2n r10 < zs.length);
            let zs := (LUPDATE r8 (w2n r10) zs);
            let r10 := r10 + (n2w 1);
            (Sum.inl (l - 1,r1,r3,r8,r9,r10,xs,ys,zs),cond ∧ l ≠ 0)))

/- HOL4 library definition mc_multiword$mc_sub_loop2_pre. -/
def mc_sub_loop2_pre {α : Type} : (Nat × W α × W α × W α × W α × W α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α × WL α))
    (fun (l,r1,r3,r8,r9,r10,xs,zs) =>
       if r1 = (n2w 1) then (let r1 := (n2w 0); (Sum.inr (l,r1,r3,r8,r9,r10,xs,zs),True))
       else
         (let
            r1 := r1 - (n2w 1);
            let cond := (w2n r10 < xs.length);
            let r8 := (EL (w2n r10) xs);
            let cond := (cond ∧ (r3 ≠ (n2w 0) → r3 = (n2w 1)));
            let (r8,r3) := single_sub_word r8 r9 r3;
            let cond := (cond ∧ w2n r10 < zs.length);
            let zs := (LUPDATE r8 (w2n r10) zs);
            let r10 := r10 + (n2w 1);
            (Sum.inl (l - 1,r1,r3,r8,r9,r10,xs,zs),cond ∧ l ≠ 0)))

/- HOL4 library definition mc_multiword$mc_sub_loop. -/
def mc_sub_loop {α : Type} : (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) → (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α))
    (fun (l,r1,r2,r8,r9,r10,xs,ys,zs) =>
       (let
          r1 := r1 + (n2w 1);
          let r2 := r2 + (n2w 1);
          let r3 := (n2w 1);
          let r8 := r8 - (n2w 0);
          let cond := (mc_sub_loop1_pre (l - 1,r1,r3,r8,r9,r10,xs,ys,zs) ∧ l ≠ 0);
          let (l,r1,r3,r8,r9,r10,xs,ys,zs) := mc_sub_loop1 (l - 1,r1,r3,r8,r9,r10,xs,ys,zs);
          let r1 := r2;
          let r9 := (n2w 0);
          let cond := (cond ∧ mc_sub_loop2_pre (l - 1,r1,r3,r8,r9,r10,xs,zs) ∧ l ≠ 0);
          let (l,r1,r3,r8,r9,r10,xs,zs) := mc_sub_loop2 (l - 1,r1,r3,r8,r9,r10,xs,zs);
          (Sum.inr (l,r1,r2,r8,r9,r10,xs,ys,zs),cond)))

/- HOL4 library definition mc_multiword$mc_sub_loop_pre. -/
def mc_sub_loop_pre {α : Type} : (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α))
    (fun (l,r1,r2,r8,r9,r10,xs,ys,zs) =>
       (let
          r1 := r1 + (n2w 1);
          let r2 := r2 + (n2w 1);
          let r3 := (n2w 1);
          let r8 := r8 - (n2w 0);
          let cond := (mc_sub_loop1_pre (l - 1,r1,r3,r8,r9,r10,xs,ys,zs) ∧ l ≠ 0);
          let (l,r1,r3,r8,r9,r10,xs,ys,zs) := mc_sub_loop1 (l - 1,r1,r3,r8,r9,r10,xs,ys,zs);
          let r1 := r2;
          let r9 := (n2w 0);
          let cond := (cond ∧ mc_sub_loop2_pre (l - 1,r1,r3,r8,r9,r10,xs,zs) ∧ l ≠ 0);
          let (l,r1,r3,r8,r9,r10,xs,zs) := mc_sub_loop2 (l - 1,r1,r3,r8,r9,r10,xs,zs);
          (Sum.inr (l,r1,r2,r8,r9,r10,xs,ys,zs),cond)))

/- HOL4 library definition mc_multiword$mc_sub. -/
def mc_sub {α : Type} : (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) → (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α))
    (fun (l,r1,r2,r8,r9,r10,xs,ys,zs) =>
       (let
          r2 := r2 - r1;
          let cond := mc_sub_loop_pre (l,r1,r2,r8,r9,r10,xs,ys,zs);
          let (l,r1,r2,r8,r9,r10,xs,ys,zs) := mc_sub_loop (l,r1,r2,r8,r9,r10,xs,ys,zs);
          let cond := (cond ∧ mc_fix_pre (l - 1,r8,r10,zs) ∧ l ≠ 0);
          let (l,r8,r10,zs) := mc_fix (l - 1,r8,r10,zs);
          (Sum.inr (l,r1,r2,r8,r9,r10,xs,ys,zs),cond)))

/- HOL4 library definition mc_multiword$mc_sub_pre. -/
def mc_sub_pre {α : Type} : (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α))
    (fun (l,r1,r2,r8,r9,r10,xs,ys,zs) =>
       (let
          r2 := r2 - r1;
          let cond := mc_sub_loop_pre (l,r1,r2,r8,r9,r10,xs,ys,zs);
          let (l,r1,r2,r8,r9,r10,xs,ys,zs) := mc_sub_loop (l,r1,r2,r8,r9,r10,xs,ys,zs);
          let cond := (cond ∧ mc_fix_pre (l - 1,r8,r10,zs) ∧ l ≠ 0);
          let (l,r8,r10,zs) := mc_fix (l - 1,r8,r10,zs);
          (Sum.inr (l,r1,r2,r8,r9,r10,xs,ys,zs),cond)))

/- HOL4 library definition mc_multiword$mc_iadd. -/
def mc_iadd {α : Type} : (Nat × W α × W α × WL α × WL α × WL α) → (Nat × W α × WL α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × WL α × WL α × WL α))
    (fun (l,r1,r2,xs,ys,zs) =>
       (let
          r10 := r1;
          let r10 := r10 &&& (n2w 1);
          let r11 := r2;
          let r11 := r11 &&& (n2w 1);
          if r10 = r11 then
            (let
               r1 := r1 >>> 1;
               let r2 := r2 >>> 1;
               let (r1,r2,r0,xs,ys) := mc_iadd1 (r1,r2,xs,ys);
               let r8 := (n2w 0);
               let r9 := r8;
               let r10 := r8;
               let cond := mc_add_pre (l,r1,r2,r8,r9,r10,xs,ys,zs);
               let (l,r1,r2,r8,r9,r10,xs,ys,zs) := mc_add (l,r1,r2,r8,r9,r10,xs,ys,zs);
               let (xs,ys) := mc_iadd3 (r0,xs,ys);
               let r10 := r10 <<< 1;
               let r10 := r10 + r11;
               (Sum.inr (l,r10,xs,ys,zs),cond))
          else
            (let
               r12 := r10;
               let r10 := r1;
               let r10 := r10 >>> 1;
               let r11 := r2;
               let r11 := r11 >>> 1;
               let cond := mc_compare_pre (l,r10,r11,xs,ys);
               let (l,r10,xs,ys) := mc_compare (l,r10,r11,xs,ys);
               if r10 = (n2w 0) then (Sum.inr (l,r10,xs,ys,zs),cond)
               else
                 (let
                    (r1,r2,r0,r12,xs,ys) := mc_iadd2 (r1,r2,r10,r12,xs,ys);
                    let r8 := (n2w 0);
                    let r9 := r8;
                    let r10 := r8;
                    let r1 := r1 >>> 1;
                    let r2 := r2 >>> 1;
                    let cond := (cond ∧ mc_sub_pre (l,r1,r2,r8,r9,r10,xs,ys,zs));
                    let (l,r1,r2,r8,r9,r10,xs,ys,zs) := mc_sub (l,r1,r2,r8,r9,r10,xs,ys,zs);
                    let (xs,ys) := mc_iadd3 (r0,xs,ys);
                    let r10 := r10 <<< 1;
                    let r10 := r10 + r12;
                    (Sum.inr (l,r10,xs,ys,zs),cond)))))

/- HOL4 library definition mc_multiword$mc_iadd1_pre. -/
def mc_iadd1_pre {α : Type} : (W α × W α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (W α × W α × WL α × WL α)) (β := (W α × W α × W α × WL α × WL α))
    (fun (r1,r2,xs,ys) =>
       (let
          r0 := (n2w 0);
          if word_lo r1 r2 then (let (xs,ys) := (ys,xs); let r0 := (n2w 1); (Sum.inr (r1,r2,r0,xs,ys),True))
          else (let r8 := r1; let r1 := r2; let r2 := r8; (Sum.inr (r1,r2,r0,xs,ys),True))))

/- HOL4 library definition mc_multiword$mc_iadd2_pre. -/
def mc_iadd2_pre {α : Type} : (W α × W α × W α × W α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (W α × W α × W α × W α × WL α × WL α)) (β := (W α × W α × W α × W α × WL α × WL α))
    (fun (r1,r2,r10,r12,xs,ys) =>
       (let
          r0 := (n2w 0);
          if r10 = (n2w 1) then (let (xs,ys) := (ys,xs); let r12 := r12 ^^^ (n2w 1); let r0 := (n2w 1); (Sum.inr (r1,r2,r0,r12,xs,ys),True))
          else (let r8 := r1; let r1 := r2; let r2 := r8; (Sum.inr (r1,r2,r0,r12,xs,ys),True))))

/- HOL4 library definition mc_multiword$mc_iadd3_pre. -/
def mc_iadd3_pre {α : Type} : (W α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (W α × WL α × WL α)) (β := (WL α × WL α))
    (fun (r0,xs,ys) => if r0 = (n2w 0) then (Sum.inr (xs,ys),True) else (let (xs,ys) := (ys,xs); (Sum.inr (xs,ys),True)))

/- HOL4 library definition mc_multiword$mc_iadd_pre. -/
def mc_iadd_pre {α : Type} : (Nat × W α × W α × WL α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × WL α × WL α × WL α))
    (fun (l,r1,r2,xs,ys,zs) =>
       (let
          r10 := r1;
          let r10 := r10 &&& (n2w 1);
          let r11 := r2;
          let r11 := r11 &&& (n2w 1);
          if r10 = r11 then
            (let
               r1 := r1 >>> 1;
               let r2 := r2 >>> 1;
               let (r1,r2,r0,xs,ys) := mc_iadd1 (r1,r2,xs,ys);
               let r8 := (n2w 0);
               let r9 := r8;
               let r10 := r8;
               let cond := mc_add_pre (l,r1,r2,r8,r9,r10,xs,ys,zs);
               let (l,r1,r2,r8,r9,r10,xs,ys,zs) := mc_add (l,r1,r2,r8,r9,r10,xs,ys,zs);
               let (xs,ys) := mc_iadd3 (r0,xs,ys);
               let r10 := r10 <<< 1;
               let r10 := r10 + r11;
               (Sum.inr (l,r10,xs,ys,zs),cond))
          else
            (let
               r12 := r10;
               let r10 := r1;
               let r10 := r10 >>> 1;
               let r11 := r2;
               let r11 := r11 >>> 1;
               let cond := mc_compare_pre (l,r10,r11,xs,ys);
               let (l,r10,xs,ys) := mc_compare (l,r10,r11,xs,ys);
               if r10 = (n2w 0) then (Sum.inr (l,r10,xs,ys,zs),cond)
               else
                 (let
                    (r1,r2,r0,r12,xs,ys) := mc_iadd2 (r1,r2,r10,r12,xs,ys);
                    let r8 := (n2w 0);
                    let r9 := r8;
                    let r10 := r8;
                    let r1 := r1 >>> 1;
                    let r2 := r2 >>> 1;
                    let cond := (cond ∧ mc_sub_pre (l,r1,r2,r8,r9,r10,xs,ys,zs));
                    let (l,r1,r2,r8,r9,r10,xs,ys,zs) := mc_sub (l,r1,r2,r8,r9,r10,xs,ys,zs);
                    let (xs,ys) := mc_iadd3 (r0,xs,ys);
                    let r10 := r10 <<< 1;
                    let r10 := r10 + r12;
                    (Sum.inr (l,r10,xs,ys,zs),cond)))))

/- HOL4 library definition mc_multiword$mc_idiv0. -/
def mc_idiv0 {α : Type} : (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) → (Nat × W α × WL α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × WL α × WL α × WL α))
    (fun (l,r0,r3,r6,r11,r20,xs,ys,zs) =>
       if r3 = (n2w 0) then
         (let
            r10 := r0;
            let r8 := r10;
            let cond := (mc_fix_pre (l - 1,r8,r10,zs) ∧ l ≠ 0);
            let (l,r8,r10,zs) := mc_fix (l - 1,r8,r10,zs);
            let r11 := r10;
            let r2 := r20;
            let r3 := r2;
            let cond := (cond ∧ mc_add1_call_pre (l,r2,r6,r11,zs));
            let (l,r11,zs) := mc_add1_call (l,r2,r6,r11,zs);
            if r11 = (n2w 0) then (Sum.inr (l,r11,xs,ys,zs),cond)
            else (let r11 := r11 <<< 1; let r11 := r11 + r3; (Sum.inr (l,r11,xs,ys,zs),cond)))
       else
         (let
            r2 := r20;
            let r1 := r11;
            let r1 := r1 >>> 1;
            let cond := mc_div_sub_call_pre (l,r1,r2,r6,ys,zs);
            let (l,r6,ys,zs) := mc_div_sub_call (l,r1,r2,r6,ys,zs);
            let r6 := mc_idiv_mod_header (r6,r11);
            let r11 := r6;
            (Sum.inr (l,r11,xs,ys,zs),cond)))

/- HOL4 library definition mc_multiword$mc_idiv0_pre. -/
def mc_idiv0_pre {α : Type} : (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × WL α × WL α × WL α))
    (fun (l,r0,r3,r6,r11,r20,xs,ys,zs) =>
       if r3 = (n2w 0) then
         (let
            r10 := r0;
            let r8 := r10;
            let cond := (mc_fix_pre (l - 1,r8,r10,zs) ∧ l ≠ 0);
            let (l,r8,r10,zs) := mc_fix (l - 1,r8,r10,zs);
            let r11 := r10;
            let r2 := r20;
            let r3 := r2;
            let cond := (cond ∧ mc_add1_call_pre (l,r2,r6,r11,zs));
            let (l,r11,zs) := mc_add1_call (l,r2,r6,r11,zs);
            if r11 = (n2w 0) then (Sum.inr (l,r11,xs,ys,zs),cond)
            else (let r11 := r11 <<< 1; let r11 := r11 + r3; (Sum.inr (l,r11,xs,ys,zs),cond)))
       else
         (let
            r2 := r20;
            let r1 := r11;
            let r1 := r1 >>> 1;
            let cond := mc_div_sub_call_pre (l,r1,r2,r6,ys,zs);
            let (l,r6,ys,zs) := mc_div_sub_call (l,r1,r2,r6,ys,zs);
            let r6 := mc_idiv_mod_header (r6,r11);
            let r11 := r6;
            (Sum.inr (l,r11,xs,ys,zs),cond)))

/- HOL4 library definition mc_multiword$mc_idiv. -/
def mc_idiv {α : Type} : (Nat × W α × W α × W α × WL α × WL α × WL α) → (Nat × W α × WL α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × WL α × WL α × WL α))
    (fun (l,r3,r10,r11,xs,ys,zs) =>
       (let
          r0 := r10 >>> 1;
          let r1 := r11 >>> 1;
          let r10 := r10 ^^^ r11;
          let r10 := r10 &&& (n2w 1);
          let r20 := r10;
          let r21 := r11;
          let cond := mc_div_pre (l,r0,r1,r3,xs,ys,zs);
          let (l,r0,r3,r6,xs,ys,zs) := mc_div (l,r0,r1,r3,xs,ys,zs);
          let r11 := r21;
          let cond := (cond ∧ mc_idiv0_pre (l,r0,r3,r6,r11,r20,xs,ys,zs));
          let (l,r11,xs,ys,zs) := mc_idiv0 (l,r0,r3,r6,r11,r20,xs,ys,zs);
          (Sum.inr (l,r11,xs,ys,zs),cond)))

/- HOL4 library definition mc_multiword$mc_idiv_pre. -/
def mc_idiv_pre {α : Type} : (Nat × W α × W α × W α × WL α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × WL α × WL α × WL α))
    (fun (l,r3,r10,r11,xs,ys,zs) =>
       (let
          r0 := r10 >>> 1;
          let r1 := r11 >>> 1;
          let r10 := r10 ^^^ r11;
          let r10 := r10 &&& (n2w 1);
          let r20 := r10;
          let r21 := r11;
          let cond := mc_div_pre (l,r0,r1,r3,xs,ys,zs);
          let (l,r0,r3,r6,xs,ys,zs) := mc_div (l,r0,r1,r3,xs,ys,zs);
          let r11 := r21;
          let cond := (cond ∧ mc_idiv0_pre (l,r0,r3,r6,r11,r20,xs,ys,zs));
          let (l,r11,xs,ys,zs) := mc_idiv0 (l,r0,r3,r6,r11,r20,xs,ys,zs);
          (Sum.inr (l,r11,xs,ys,zs),cond)))

/- HOL4 library definition mc_multiword$mc_imul1. -/
def mc_imul1 {α : Type} : (W α × W α) → (W α × W α × W α) :=
  tailrec.SHORT_TAILREC (α := (W α × W α)) (β := (W α × W α × W α))
    (fun (r10,r11) => if r10 = r11 then (let r13 := (n2w 0); (Sum.inr (r10,r11,r13),True)) else (let r13 := (n2w 1); (Sum.inr (r10,r11,r13),True)))

/- HOL4 library definition mc_multiword$mc_mul_pass. -/
def mc_mul_pass {α : Type} : (Nat × W α × W α × W α × W α × W α × WL α × WL α) → (Nat × W α × W α × W α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × WL α × WL α))
    (fun (l,r1,r8,r9,r10,r11,ys,zs) =>
       if r9 = r11 then
         (let cond := (w2n r10 < zs.length); let zs := (LUPDATE r1 (w2n r10) zs); let r10 := r10 + (n2w 1); (Sum.inr (l,r1,r9,r10,ys,zs),cond))
       else
         (let
            cond := (w2n r10 < zs.length);
            let r3 := (EL (w2n r10) zs);
            let cond := (cond ∧ w2n r11 < ys.length);
            let r2 := (EL (w2n r11) ys);
            let r0 := r8;
            let cond := (cond ∧ mc_single_mul_add_pre (r0,r1,r2,r3));
            let (r0,r1,r2,r3) := mc_single_mul_add (r0,r1,r2,r3);
            let zs := (LUPDATE r0 (w2n r10) zs);
            let r1 := r2;
            let r10 := r10 + (n2w 1);
            let r11 := r11 + (n2w 1);
            (Sum.inl (l - 1,r1,r8,r9,r10,r11,ys,zs),cond ∧ l ≠ 0)))

/- HOL4 library definition mc_multiword$mc_mul_pass_pre. -/
def mc_mul_pass_pre {α : Type} : (Nat × W α × W α × W α × W α × W α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × W α × WL α × WL α)) (β := (Nat × W α × W α × W α × WL α × WL α))
    (fun (l,r1,r8,r9,r10,r11,ys,zs) =>
       if r9 = r11 then
         (let cond := (w2n r10 < zs.length); let zs := (LUPDATE r1 (w2n r10) zs); let r10 := r10 + (n2w 1); (Sum.inr (l,r1,r9,r10,ys,zs),cond))
       else
         (let
            cond := (w2n r10 < zs.length);
            let r3 := (EL (w2n r10) zs);
            let cond := (cond ∧ w2n r11 < ys.length);
            let r2 := (EL (w2n r11) ys);
            let r0 := r8;
            let cond := (cond ∧ mc_single_mul_add_pre (r0,r1,r2,r3));
            let (r0,r1,r2,r3) := mc_single_mul_add (r0,r1,r2,r3);
            let zs := (LUPDATE r0 (w2n r10) zs);
            let r1 := r2;
            let r10 := r10 + (n2w 1);
            let r11 := r11 + (n2w 1);
            (Sum.inl (l - 1,r1,r8,r9,r10,r11,ys,zs),cond ∧ l ≠ 0)))

/- HOL4 library definition mc_multiword$mc_mul. -/
def mc_mul {α : Type} : (Nat × W α × W α × W α × W α × WL α × WL α × WL α) → (Nat × W α × WL α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × WL α × WL α × WL α))
    (fun (l,r7,r9,r10,r12,xs,ys,zs) =>
       if r7 = (n2w 0) then (let r10 := r10 + r9; (Sum.inr (l,r10,xs,ys,zs),True))
       else
         (let
            r7 := r7 - (n2w 1);
            let cond := (w2n r12 < xs.length);
            let r8 := (EL (w2n r12) xs);
            let r12 := r12 + (n2w 1);
            let r11 := (n2w 0);
            let r1 := r11;
            let cond := (cond ∧ mc_mul_pass_pre (l - 1,r1,r8,r9,r10,r11,ys,zs) ∧ l ≠ 0);
            let (l,r1,r9,r10,ys,zs) := mc_mul_pass (l - 1,r1,r8,r9,r10,r11,ys,zs);
            let r10 := r10 - r9;
            (Sum.inl (l - 1,r7,r9,r10,r12,xs,ys,zs),cond ∧ l ≠ 0)))

/- HOL4 library definition mc_multiword$mc_mul_pre. -/
def mc_mul_pre {α : Type} : (Nat × W α × W α × W α × W α × WL α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × WL α × WL α × WL α))
    (fun (l,r7,r9,r10,r12,xs,ys,zs) =>
       if r7 = (n2w 0) then (let r10 := r10 + r9; (Sum.inr (l,r10,xs,ys,zs),True))
       else
         (let
            r7 := r7 - (n2w 1);
            let cond := (w2n r12 < xs.length);
            let r8 := (EL (w2n r12) xs);
            let r12 := r12 + (n2w 1);
            let r11 := (n2w 0);
            let r1 := r11;
            let cond := (cond ∧ mc_mul_pass_pre (l - 1,r1,r8,r9,r10,r11,ys,zs) ∧ l ≠ 0);
            let (l,r1,r9,r10,ys,zs) := mc_mul_pass (l - 1,r1,r8,r9,r10,r11,ys,zs);
            let r10 := r10 - r9;
            (Sum.inl (l - 1,r7,r9,r10,r12,xs,ys,zs),cond ∧ l ≠ 0)))

/- HOL4 library definition mc_multiword$mc_imul. -/
def mc_imul {α : Type} : (Nat × W α × W α × WL α × WL α × WL α) → (Nat × W α × WL α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × WL α × WL α × WL α))
    (fun (l,r1,r2,xs,ys,zs) =>
       (let
          r10 := (n2w 0);
          if r1 = (n2w 0) then (Sum.inr (l,r10,xs,ys,zs),True)
          else if r2 = (n2w 0) then (Sum.inr (l,r10,xs,ys,zs),True)
          else
            (let
               r0 := (n2w 0);
               let r10 := r2;
               let r10 := r10 >>> 1;
               let cond := (mc_mul_zero_pre (l - 1,r0,r10,zs) ∧ l ≠ 0);
               let (l,r10,zs) := mc_mul_zero (l - 1,r0,r10,zs);
               let r10 := r1;
               let r10 := r10 &&& (n2w 1);
               let r11 := r2;
               let r11 := r11 &&& (n2w 1);
               let (r10,r11,r13) := mc_imul1 (r10,r11);
               let r7 := r1;
               let r7 := r7 >>> 1;
               let r9 := r2;
               let r9 := r9 >>> 1;
               let r10 := (n2w 0);
               let r12 := (n2w 0);
               let cond := (cond ∧ mc_mul_pre (l - 1,r7,r9,r10,r12,xs,ys,zs) ∧ l ≠ 0);
               let (l,r10,xs,ys,zs) := mc_mul (l - 1,r7,r9,r10,r12,xs,ys,zs);
               let r8 := (n2w 0);
               let cond := (cond ∧ mc_fix_pre (l - 1,r8,r10,zs) ∧ l ≠ 0);
               let (l,r8,r10,zs) := mc_fix (l - 1,r8,r10,zs);
               let r10 := r10 <<< 1;
               let r10 := r10 + r13;
               (Sum.inr (l,r10,xs,ys,zs),cond))))

/- HOL4 library definition mc_multiword$mc_imul1_pre. -/
def mc_imul1_pre {α : Type} : (W α × W α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (W α × W α)) (β := (W α × W α × W α))
    (fun (r10,r11) => if r10 = r11 then (let r13 := (n2w 0); (Sum.inr (r10,r11,r13),True)) else (let r13 := (n2w 1); (Sum.inr (r10,r11,r13),True)))

/- HOL4 library definition mc_multiword$mc_imul_pre. -/
def mc_imul_pre {α : Type} : (Nat × W α × W α × WL α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × WL α × WL α × WL α))
    (fun (l,r1,r2,xs,ys,zs) =>
       (let
          r10 := (n2w 0);
          if r1 = (n2w 0) then (Sum.inr (l,r10,xs,ys,zs),True)
          else if r2 = (n2w 0) then (Sum.inr (l,r10,xs,ys,zs),True)
          else
            (let
               r0 := (n2w 0);
               let r10 := r2;
               let r10 := r10 >>> 1;
               let cond := (mc_mul_zero_pre (l - 1,r0,r10,zs) ∧ l ≠ 0);
               let (l,r10,zs) := mc_mul_zero (l - 1,r0,r10,zs);
               let r10 := r1;
               let r10 := r10 &&& (n2w 1);
               let r11 := r2;
               let r11 := r11 &&& (n2w 1);
               let (r10,r11,r13) := mc_imul1 (r10,r11);
               let r7 := r1;
               let r7 := r7 >>> 1;
               let r9 := r2;
               let r9 := r9 >>> 1;
               let r10 := (n2w 0);
               let r12 := (n2w 0);
               let cond := (cond ∧ mc_mul_pre (l - 1,r7,r9,r10,r12,xs,ys,zs) ∧ l ≠ 0);
               let (l,r10,xs,ys,zs) := mc_mul (l - 1,r7,r9,r10,r12,xs,ys,zs);
               let r8 := (n2w 0);
               let cond := (cond ∧ mc_fix_pre (l - 1,r8,r10,zs) ∧ l ≠ 0);
               let (l,r8,r10,zs) := mc_fix (l - 1,r8,r10,zs);
               let r10 := r10 <<< 1;
               let r10 := r10 + r13;
               (Sum.inr (l,r10,xs,ys,zs),cond))))

/- HOL4 library definition mc_multiword$mc_iop. -/
def mc_iop {α : Type} : (Nat × W α × W α × W α × WL α × WL α × WL α) → (Nat × W α × WL α × WL α × WL α) :=
  tailrec.SHORT_TAILREC (α := (Nat × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × WL α × WL α × WL α))
    (fun (l,r0,r1,r3,xs,ys,zs) =>
       if word_lo r3 (n2w 2) then
         (let
            (r1,r3) := mc_isub_flip (r1,r3);
            let r2 := r1;
            let r1 := r0;
            let cond := mc_iadd_pre (l,r1,r2,xs,ys,zs);
            let (l,r10,xs,ys,zs) := mc_iadd (l,r1,r2,xs,ys,zs);
            (Sum.inr (l,r10,xs,ys,zs),cond))
       else if r3 = (n2w 4) then
         (let
            r2 := r1;
            let r1 := r0;
            let cond := mc_imul_pre (l,r1,r2,xs,ys,zs);
            let (l,r10,xs,ys,zs) := mc_imul (l,r1,r2,xs,ys,zs);
            (Sum.inr (l,r10,xs,ys,zs),cond))
       else
         (let
            r3 := r3 - (n2w 5);
            let r10 := r0;
            let r11 := r1;
            let cond := mc_idiv_pre (l,r3,r10,r11,xs,ys,zs);
            let (l,r11,xs,ys,zs) := mc_idiv (l,r3,r10,r11,xs,ys,zs);
            let r10 := r11;
            (Sum.inr (l,r10,xs,ys,zs),cond)))

/- HOL4 library definition mc_multiword$mc_iop_pre. -/
def mc_iop_pre {α : Type} : (Nat × W α × W α × W α × WL α × WL α × WL α) → Prop :=
  tailrec.SHORT_TAILREC_PRE (α := (Nat × W α × W α × W α × WL α × WL α × WL α)) (β := (Nat × W α × WL α × WL α × WL α))
    (fun (l,r0,r1,r3,xs,ys,zs) =>
       if word_lo r3 (n2w 2) then
         (let
            (r1,r3) := mc_isub_flip (r1,r3);
            let r2 := r1;
            let r1 := r0;
            let cond := mc_iadd_pre (l,r1,r2,xs,ys,zs);
            let (l,r10,xs,ys,zs) := mc_iadd (l,r1,r2,xs,ys,zs);
            (Sum.inr (l,r10,xs,ys,zs),cond))
       else if r3 = (n2w 4) then
         (let
            r2 := r1;
            let r1 := r0;
            let cond := mc_imul_pre (l,r1,r2,xs,ys,zs);
            let (l,r10,xs,ys,zs) := mc_imul (l,r1,r2,xs,ys,zs);
            (Sum.inr (l,r10,xs,ys,zs),cond))
       else
         (let
            r3 := r3 - (n2w 5);
            let r10 := r0;
            let r11 := r1;
            let cond := mc_idiv_pre (l,r3,r10,r11,xs,ys,zs);
            let (l,r11,xs,ys,zs) := mc_idiv (l,r3,r10,r11,xs,ys,zs);
            let r10 := r11;
            (Sum.inr (l,r10,xs,ys,zs),cond)))

/- HOL4 library definition mc_multiword$mwi_divmod_alt_def.
   The local functions expand its otherwise unavailable multiword dependencies. -/
def mwi_divmod_alt {α β : Type} (w : W β) (s_xs t_ys : Prop × WL α) : Prop × WL α :=
  let mw_fix : WL α → WL α :=
    tailrec.SHORT_TAILREC (fun xs =>
      if xs ≠ [] ∧ LAST xs = n2w 0 then (Sum.inl (FRONT xs),True)
      else (Sum.inr xs,True))
  let mw_add : WL α → WL α → Prop → WL α × Prop := fun xs =>
    xs.foldr (fun x next ys c =>
      let (z,c1) := single_add x (HD ys) c
      let (zs,c2) := next (TL ys) c1
      (z::zs,c2)) (fun _ c => ([],c))
  let mw_sub : WL α → WL α → Prop → WL α × Prop := fun xs =>
    xs.foldr (fun x next ys c =>
      let (y,ys) := if ys = [] then (n2w 0,[]) else (HD ys,TL ys)
      let (z,c1) := single_sub x y c
      let (zs,c2) := next ys c1
      (z::zs,c2)) (fun _ c => ([],c))
  let mw_addv : WL α → WL α → Prop → WL α := fun xs =>
    xs.foldr (fun x next ys c =>
      let (y,ys2) := if ys = [] then (n2w 0,ys) else (HD ys,TL ys)
      let (z,c1) := single_add x y c
      z :: next ys2 c1) (fun _ c => if c then [n2w 1] else [])
  let mw_cmp : WL α → WL α → Option Prop := fun xs ys =>
    tailrec.SHORT_TAILREC (fun (xs,ys) =>
      if xs = [] then (Sum.inr none,True)
      else if LAST xs = LAST ys then (Sum.inl (FRONT xs,FRONT ys),True)
      else (Sum.inr (some (word_lo (LAST xs) (LAST ys))),True)) (xs,ys)
  let mw_mul_pass : W α → WL α → WL α → W α → WL α := fun x ys =>
    ys.foldr (fun y next zs k =>
      let (x1,kc) := single_mul x y k
      let (zs1,_) := mw_add [x1,kc] [HD zs,n2w 0] False
      let (y1,k1) := (HD zs1,HD (TL zs1))
      y1 :: next (TL zs) k1) (fun _ k => [k])
  let mw_mul_by_single : W α → WL α → WL α := fun x ys =>
    mw_mul_pass x ys (List.replicate ys.length (n2w 0)) (n2w 0)
  let mw_simple_div : W α → WL α → W α → WL α × W α × Prop := fun x xs y =>
    xs.foldr (fun x1 next x =>
      let c1 := word_lo x y
      let (q,r) := single_div x x1 y
      let (qs,r,c) := next r
      (q::qs,r,c ∧ c1)) (fun x => ([],x,True)) x
  let calc_d : W α × W α → W α := fun vd =>
    tailrec.SHORT_TAILREC (fun (v1,d) =>
      if v1 = n2w 0 ∨ word_msb v1 then (Sum.inr d,True)
      else (Sum.inl (v1 * n2w 2,d * n2w 2),True)) vd
  let mw_div_test : W α → W α → W α → W α → W α → W α → W α :=
    fun q u1 u2 u3 v1 v2 =>
      tailrec.SHORT_TAILREC (fun q =>
        if mw_cmp [u3,u2,u1] (mw_mul_by_single q [v2,v1]) = some True then
          let q2 := n2w (w2n q - 1)
          let s := single_mul q2 v1 (n2w 0)
          if mw_cmp [u2,u1] (mw_add [s.1,s.2] [n2w 0,n2w 1] False).1 = some True
          then (Sum.inl q2,True) else (Sum.inr q2,True)
        else (Sum.inr q,True)) q
  let mw_div_guess : WL α → WL α → W α := fun us ys =>
    let q := if w2n (HD us) < w2n (HD ys) then
        (single_div (HD us) (HD (TL us)) (HD ys)).1
      else n2w (dimword α - 1)
    mw_div_test q (HD us) (HD (TL us)) (HD (TL (TL us))) (HD ys) (HD (TL ys))
  let mw_div_adjust : W α → WL α → WL α → W α := fun q zs ys =>
    if mw_cmp zs (mw_mul_by_single q ys) = some True then n2w (w2n q - 1) else q
  let mw_div_aux : WL α → WL α → WL α → WL α × WL α := fun zs1 zs2 ys =>
    let (qs,rs) := zs1.reverse.foldr (fun x next zs2 =>
      let zs2 := x :: zs2
      let q := mw_div_guess zs2.reverse ys.reverse
      let q := mw_div_adjust q zs2 ys
      let zs2 := (mw_sub zs2 (mw_mul_by_single q ys) True).1
      let (qs,rs) := next (FRONT zs2)
      (q::qs,rs)) (fun zs2 => ([],zs2)) zs2
    (qs,rs)
  let mw_div : WL α → WL α → WL α × WL α × Prop := fun xs ys =>
    let xs := mw_fix xs
    let ys := mw_fix ys
    if xs.length < ys.length then
      ([],xs ++ List.replicate (ys.length - xs.length) (n2w 0),True)
    else if ys.length = 1 then
      let (qs,r,c) := mw_simple_div (n2w 0) xs.reverse (HD ys)
      (qs.reverse,[r],c)
    else
      let d := calc_d (LAST ys,n2w 1)
      let xs := mw_mul_by_single d xs ++ [n2w 0]
      let xs1 := BUTLASTN ys.length xs
      let xs2 := LASTN ys.length xs
      let ys := FRONT (mw_mul_by_single d ys)
      let (qs,rs) := mw_div_aux xs1 xs2 ys
      let (rs,_,c) := mw_simple_div (n2w 0) rs.reverse d
      (qs.reverse,rs.reverse,c)
  let (s,xs) := s_xs
  let (t,ys) := t_ys
  let (res,rem,_) := mw_div xs ys
  let res := mw_fix res
  let rem := mw_fix rem
  let res := if s = t then res else if rem = [] then res else mw_addv res [] True
  let res_sign := if res = [] then False else ¬(s = t)
  let rem := if s = t then rem else if rem = [] then rem else mw_fix (mw_sub ys rem True).1
  let mod_sign := if rem = [] then False else t
  if w = n2w 0 then (res_sign,res) else (mod_sign,rem)

end mc_multiword
