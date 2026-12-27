import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Encoders.Arm8.Arm8Target
import CakeML.Aux.M16PartW.Encoder

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace arm8Prog
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open arm8_target (arm8_config)
open asm (asm_config)
open semanticPrimitives (v)

/- HOL4: ∀w b.
    ct_curr b w =
    if (1w && w ≠ 0w ⇔ b) ∨ if b then w = 0w else w = 0xFFFFFFFFFFFFFFFFw then 0 else 1 + ct_curr b (w ⋙ 1) -/
def ct_curr : Prop → word (Fin 64) → Nat
  | b, w =>
    if (¬word_and (n2w 1) w = n2w 0) = b ∨ if b then w = n2w 0 else w = n2w 18446744073709551615 then 0
    else (1 : Nat) + ct_curr b (word_lsr w 1)
  termination_by _ w => w2n w
  decreasing_by
    rename_i h
    refine w2n_lsr_lt _ fun h0 => h ?_
    subst h0
    by_cases hb : b
    · right; simp [hb]
    · left; simp [hb, word_and, n2w]

/- HOL4: ASM_ASM_CONFIG_TYPE arm8_config arm8_config_v -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def arm8_config_v : v := (HOL.Aux.specPick fun x => ASM_ASM_CONFIG_TYPE arm8_config x).val

end arm8Prog

namespace arm8Prog
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open arm8 (CountTrailing MachineCode)
open arm8_target (arm8_config)
open asm (asm_config)
open semanticPrimitives (v)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  split <;> simp_all

/- HOL4: (if IS_SOME a then b else c) = case a of NONE => c | SOME v => b -/
theorem IS_SOME_rw {β α : Type} (a : Option β) (b : α) (c : α) :
    (if IS_SOME a then b else c) =
      match a with
      | none => c
      | some _ => b := by
  cases a <;> simp [IS_SOME]

/- HOL4: v2w [P] = if P then 1w else 0w -/
theorem v2w_rw {α : Type} (P : Prop) : (v2w [P] : word α) = if P then n2w 1 else n2w 0 := by
  by_cases h : P <;> simp [v2w, h]

/- HOL4: ∀v f. (case case v of (n,imms,immr) => ARM8 (f n imms immr) of ARM8 w => g w | BadCode v3 => h) = case v of (n,imms,immr) => g (f n imms immr) -/
theorem exh_machine_code {δ γ β α : Type} (g : word (Fin 32) → δ) (h : δ) (v : α × β × γ) (f : α → β → γ → word (Fin 32)) :
    (match
        match v with
        | (n, v1) =>
          match v1 with
          | (imms, immr) => MachineCode.ARM8 (f n imms immr) with
      | .ARM8 w => g w
      | .BadCode _ => h) =
      match v with
      | (n, v1) =>
        match v1 with
        | (imms, immr) => g (f n imms immr) := by
  obtain ⟨_, _, _⟩ := v
  rfl

/- HOL4: LIST_BIND (case P of NONE => a | SOME v => b v) f = case P of NONE => LIST_BIND a f | SOME v => LIST_BIND (b v) f -/
theorem LIST_BIND_option {γ β α : Type} (P : Option γ) (a : List β) (b : γ → List β) (f : β → List α) :
    LIST_BIND
        (match P with
        | none => a
        | some v => b v)
        f =
      match P with
      | none => LIST_BIND a f
      | some v => LIST_BIND (b v) f := by
  cases P <;> rfl

/- HOL4: LIST_BIND (case P of (l,r) => a l r) f = case P of (l,r) => LIST_BIND (a l r) f -/
theorem LIST_BIND_pair {δ γ β α : Type} (P : γ × δ) (a : γ → δ → List β) (f : β → List α) :
    LIST_BIND
        (match P with
        | (l, r) => a l r)
        f =
      match P with
      | (l, r) => LIST_BIND (a l r) f := by
  cases P
  rfl

/- HOL4: ∀a. ¬a = -1w ⊕ a -/
theorem notw {α : Type} (a : word α) : word_1comp a = word_xor (word_2comp (n2w 1)) a := by
  change ~~~a = -1 ^^^ a
  have h : (-1 : BitVec (dimindex α)) = ~~~0 := by
    rw [show (-1 : BitVec (dimindex α)) = BitVec.allOnes _ from BitVec.neg_one_eq_allOnes]
    ext i
    simp
  rw [h]
  ext i
  simp

/- HOL4: ∀i. Num i = Num (ABS i) -/
theorem Num_shift_abs (i : Int) : Num i = Num (ABS i) := by
  unfold Num ABS
  congr 1
  funext n
  apply propext
  repeat' split
  all_goals omega

/- HOL4: ∀b w. CountTrailing (b,w) = ct_curr b w -/
theorem CountTrailing_eq (b : Prop) (w : word (Fin 64)) : CountTrailing (b, w) = ct_curr b w := by
  have zeroBit : word_bit 0 w = (¬word_and (n2w 1) w = n2w 0) := by
    have h : 0 < dimindex (Fin 64) := by rw [_root_.Aux.dimindex_64]; decide
    simp only [word_bit, fcp_index, if_pos h, Nat.zero_le, true_and]
    change (w.getLsbD 0 = true) = (¬ (1 : BitVec (dimindex (Fin 64))) &&& w = 0)
    apply propext
    constructor
    · intro hw he
      have := congrArg (fun x : BitVec (dimindex (Fin 64)) => x.getLsbD 0) he
      simp [h] at this hw
      exact Bool.noConfusion (hw.symm.trans this)
    · intro hn
      by_cases hw : w.getLsbD 0 = true
      · exact hw
      exfalso
      apply hn
      simp [h] at hw
      ext i
      by_cases hi : i = 0 <;> simp [hi, hw]
  have ones : (word_2comp (n2w 1) : word (Fin 64)) = n2w 18446744073709551615 := by
    change -BitVec.ofNat (dimindex (Fin 64)) 1 = BitVec.ofNat _ 18446744073709551615
    rw [_root_.Aux.dimindex_64]
    decide
  rw [CountTrailing, ct_curr, zeroBit, ones]
  split <;> split <;> first | rfl | rw [CountTrailing_eq b (word_lsr w 1)]
  termination_by w2n w
  decreasing_by
  all_goals
    refine w2n_lsr_lt _ fun h0 => ?_
    subst w
    simp_all [word_and, n2w]

/- HOL4: ∀a. ¬a = -1w ⊕ a -/
theorem notw_2 {α : Type} (a : word α) : word_1comp a = word_xor (word_2comp (n2w 1)) a := by
  exact notw a

/- HOL4: (if len < 1 then NONE else f (Num len)) = if len < 1 then NONE else f (Num (ABS len)) -/
theorem Num_rw {α : Type} (len : Int) (f : Nat → Option α) :
    (if len < int_of_num 1 then none else f (Num len)) = if len < int_of_num 1 then none else f (Num (ABS len)) := by
  rw [Num_shift_abs len]

/- HOL4: ASM_ASM_CONFIG_TYPE arm8_config arm8_config_v -/
theorem arm8_config_v_thm : ASM_ASM_CONFIG_TYPE arm8_config arm8_config_v := by
  obtain ⟨c,hc⟩ := _root_.Aux.M16PartW.makeCtx _root_.Aux.M16PartW.labels
  obtain ⟨enc,henc⟩ := _root_.Aux.M16PartW.encoderRealized hc
  obtain ⟨imm,himm⟩ := _root_.Aux.M16PartW.validRealized hc
  apply (HOL.Aux.specPick _).property
  unfold arm8_config ASM_ASM_CONFIG_TYPE
  let pair := ml_translator.PAIR_v ml_translator.INT_v ml_translator.INT_v
  exact ⟨_, semanticPrimitives.Conv
      (some (semanticPrimitives.TypeStamp (mlstring.mlit "Armv8") 68 1)) [],
    enc, ml_translator.BOOL_v False, ml_translator.NUM_v 2,
    std_prelude.OPTION_v ml_translator.NUM_v (some 30),
    ml_translator.LIST_v ml_translator.NUM_v [18, 26, 31],
    ml_translator.NUM_v 32, ml_translator.NUM_v 32, ml_translator.BOOL_v False, imm,
    pair (-4351,4350), pair (-4351,4350), pair (-256,4095),
    pair (-134217728,134217727), pair (-1048572,1048579), pair (-2147483648,2147483647),
    rfl, rfl, henc, rfl, rfl, ⟨_,rfl,rfl⟩,
    ⟨_,_,rfl,rfl,_,_,rfl,rfl,_,_,rfl,rfl,rfl⟩, rfl, rfl, rfl, himm,
    ⟨_,_,rfl,rfl,rfl⟩, ⟨_,_,rfl,rfl,rfl⟩, ⟨_,_,rfl,rfl,rfl⟩,
    ⟨_,_,rfl,rfl,rfl⟩, ⟨_,_,rfl,rfl,rfl⟩, ⟨_,_,rfl,rfl,rfl⟩⟩

end arm8Prog
