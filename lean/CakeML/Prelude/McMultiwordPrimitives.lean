import CakeML.Prelude.Multiword

open Classical
noncomputable section

namespace mc_multiword
open HOL

/- HOL4: mc_multiword$mc_single_mul =
  SHORT_TAILREC (λ(r0,r1,r2).
    (let cond = T;
         (r0,r2) = single_mul r0 r2 0w;
         (r0,r4) = single_add_word r0 r1 0w;
         (r2,r4) = single_add_word r2 0w r4
     in (INR (r0,r1,r2),cond))) -/
def mc_single_mul {α : Type} (x : word α × word α × word α) : word α × word α × word α :=
  let (r0,r1,r2) := x
  let (r0,r2) := single_mul r0 r2 (n2w 0)
  let (r0,r4) := single_add_word r0 r1 (n2w 0)
  let (r2,_) := single_add_word r2 (n2w 0) r4
  (r0,r1,r2)

/- HOL4: mc_multiword$mc_single_mul_pre =
  SHORT_TAILREC_PRE (λ(r0,r1,r2).
    (let cond = T;
         (r0,r2) = single_mul r0 r2 0w;
         (r0,r4) = single_add_word r0 r1 0w;
         (r2,r4) = single_add_word r2 0w r4
     in (INR (r0,r1,r2),cond))) -/
def mc_single_mul_pre {α : Type} (_ : word α × word α × word α) : Prop := True

/- HOL4: mc_multiword$mc_single_mul_add =
  SHORT_TAILREC (λ(r0,r1,r2,r3).
    (let cond = T;
         (r0,r2) = single_mul r0 r2 0w;
         (r0,r4) = single_add_word r0 r1 0w;
         (r2,r4) = single_add_word r2 0w r4;
         (r0,r4) = single_add_word r0 r3 0w;
         (r2,r4) = single_add_word r2 0w r4
     in (INR (r0,r1,r2,r3),cond))) -/
def mc_single_mul_add {α : Type} (x : word α × word α × word α × word α) :
    word α × word α × word α × word α :=
  let (r0,r1,r2,r3) := x
  let (r0,r2) := single_mul r0 r2 (n2w 0)
  let (r0,r4) := single_add_word r0 r1 (n2w 0)
  let (r2,_) := single_add_word r2 (n2w 0) r4
  let (r0,r4) := single_add_word r0 r3 (n2w 0)
  let (r2,_) := single_add_word r2 (n2w 0) r4
  (r0,r1,r2,r3)

/- HOL4: mc_multiword$mc_single_mul_add_pre =
  SHORT_TAILREC_PRE (λ(r0,r1,r2,r3).
    (let cond = T;
         (r0,r2) = single_mul r0 r2 0w;
         (r0,r4) = single_add_word r0 r1 0w;
         (r2,r4) = single_add_word r2 0w r4;
         (r0,r4) = single_add_word r0 r3 0w;
         (r2,r4) = single_add_word r2 0w r4
     in (INR (r0,r1,r2,r3),cond))) -/
def mc_single_mul_add_pre {α : Type} (_ : word α × word α × word α × word α) : Prop := True

/- HOL4: mc_multiword$mc_single_div =
  SHORT_TAILREC (λ(r0,r2,r9).
    (let cond = single_div_pre r2 r0 r9; (r0,r2) = single_div r2 r0 r9 in (INR (r0,r2,r9),cond))) -/
def mc_single_div {α : Type} (x : word α × word α × word α) : word α × word α × word α :=
  let (r0,r2,r9) := x
  let (r0,r2) := single_div r2 r0 r9
  (r0,r2,r9)

/- HOL4: mc_multiword$mc_single_div_pre =
  SHORT_TAILREC_PRE (λ(r0,r2,r9).
    (let cond = single_div_pre r2 r0 r9; (r0,r2) = single_div r2 r0 r9 in (INR (r0,r2,r9),cond))) -/
def mc_single_div_pre {α : Type} (x : word α × word α × word α) : Prop :=
  single_div_pre x.2.1 x.1 x.2.2

/- HOL4: mc_multiword$mc_mul_by_single2 =
  SHORT_TAILREC (λ(r6,r7,r8).
    (let r0 = r6; r1 = 0w; r2 = r7;
         cond = mc_single_mul_pre (r0,r1,r2);
         (r0,r1,r2) = mc_single_mul (r0,r1,r2);
         r12 = r0; r0 = r6; r1 = r2; r2 = r8;
         cond = (cond ∧ mc_single_mul_pre (r0,r1,r2));
         (r0,r1,r2) = mc_single_mul (r0,r1,r2);
         r3 = r2; r2 = r0; r1 = r12
     in (INR (r1,r2,r3,r6,r7,r8),cond))) -/
def mc_mul_by_single2 {α : Type} (x : word α × word α × word α) :
    word α × word α × word α × word α × word α × word α :=
  let (r6,r7,r8) := x
  let (r12,_,r2) := mc_single_mul (r6,n2w 0,r7)
  let (r0,_,r3) := mc_single_mul (r6,r2,r8)
  (r12,r0,r3,r6,r7,r8)

/- HOL4: mc_multiword$mc_mul_by_single2_pre =
  SHORT_TAILREC_PRE (λ(r6,r7,r8).
    (let r0 = r6; r1 = 0w; r2 = r7;
         cond = mc_single_mul_pre (r0,r1,r2);
         (r0,r1,r2) = mc_single_mul (r0,r1,r2);
         r12 = r0; r0 = r6; r1 = r2; r2 = r8;
         cond = (cond ∧ mc_single_mul_pre (r0,r1,r2));
         (r0,r1,r2) = mc_single_mul (r0,r1,r2);
         r3 = r2; r2 = r0; r1 = r12
     in (INR (r1,r2,r3,r6,r7,r8),cond))) -/
def mc_mul_by_single2_pre {α : Type} (_ : word α × word α × word α) : Prop := True

/- HOL4: mc_multiword$mc_cmp3 =
  SHORT_TAILREC (λ(r1,r2,r3,r9,r10,r11).
    (let r0 = 1w
     in if r3 = r11 then
       if r2 = r10 then
         if r1 = r9 then (let r0 = 0w in (INR (r0,r1,r2,r3,r9,r10,r11),T))
         else if r9 <₊ r1 then (INR (r0,r1,r2,r3,r9,r10,r11),T)
         else (let r0 = 0w in (INR (r0,r1,r2,r3,r9,r10,r11),T))
       else if r10 <₊ r2 then (INR (r0,r1,r2,r3,r9,r10,r11),T)
       else (let r0 = 0w in (INR (r0,r1,r2,r3,r9,r10,r11),T))
     else if r11 <₊ r3 then (INR (r0,r1,r2,r3,r9,r10,r11),T)
     else (let r0 = 0w in (INR (r0,r1,r2,r3,r9,r10,r11),T)))) -/
def mc_cmp3 {α : Type}
    (x : word α × word α × word α × word α × word α × word α) :
    word α × word α × word α × word α × word α × word α × word α :=
  let (r1,r2,r3,r9,r10,r11) := x
  let r0 := if r3 = r11 then
    if r2 = r10 then
      if r1 = r9 then n2w 0 else if word_lo r9 r1 then n2w 1 else n2w 0
    else if word_lo r10 r2 then n2w 1 else n2w 0
    else if word_lo r11 r3 then n2w 1 else n2w 0
  (r0,r1,r2,r3,r9,r10,r11)

/- HOL4: mc_multiword$mc_cmp3_pre =
  SHORT_TAILREC_PRE (λ(r1,r2,r3,r9,r10,r11).
    (let r0 = 1w
     in if r3 = r11 then
       if r2 = r10 then
         if r1 = r9 then (let r0 = 0w in (INR (r0,r1,r2,r3,r9,r10,r11),T))
         else if r9 <₊ r1 then (INR (r0,r1,r2,r3,r9,r10,r11),T)
         else (let r0 = 0w in (INR (r0,r1,r2,r3,r9,r10,r11),T))
       else if r10 <₊ r2 then (INR (r0,r1,r2,r3,r9,r10,r11),T)
       else (let r0 = 0w in (INR (r0,r1,r2,r3,r9,r10,r11),T))
     else if r11 <₊ r3 then (INR (r0,r1,r2,r3,r9,r10,r11),T)
     else (let r0 = 0w in (INR (r0,r1,r2,r3,r9,r10,r11),T)))) -/
def mc_cmp3_pre {α : Type}
    (_ : word α × word α × word α × word α × word α × word α) : Prop := True

/- HOL4: mc_multiword$mc_cmp_mul2 =
  SHORT_TAILREC (λ(r6,r7,r8,r9,r10,r11).
    (let cond = mc_mul_by_single2_pre (r6,r7,r8);
         (r1,r2,r3,r6,r7,r8) = mc_mul_by_single2 (r6,r7,r8);
         (r0,r1,r2,r3,r9,r10,r11) = mc_cmp3 (r1,r2,r3,r9,r10,r11)
     in (INR (r0,r6,r7,r8,r9,r10,r11),cond))) -/
def mc_cmp_mul2 {α : Type}
    (x : word α × word α × word α × word α × word α × word α) :
    word α × word α × word α × word α × word α × word α × word α :=
  let (r6,r7,r8,r9,r10,r11) := x
  let (r1,r2,r3,r6,r7,r8) := mc_mul_by_single2 (r6,r7,r8)
  let (r0,_,_,_,r9,r10,r11) := mc_cmp3 (r1,r2,r3,r9,r10,r11)
  (r0,r6,r7,r8,r9,r10,r11)

/- HOL4: mc_multiword$mc_cmp_mul2_pre =
  SHORT_TAILREC_PRE (λ(r6,r7,r8,r9,r10,r11).
    (let cond = mc_mul_by_single2_pre (r6,r7,r8);
         (r1,r2,r3,r6,r7,r8) = mc_mul_by_single2 (r6,r7,r8);
         (r0,r1,r2,r3,r9,r10,r11) = mc_cmp3 (r1,r2,r3,r9,r10,r11)
     in (INR (r0,r6,r7,r8,r9,r10,r11),cond))) -/
def mc_cmp_mul2_pre {α : Type}
    (_ : word α × word α × word α × word α × word α × word α) : Prop := True

end mc_multiword
