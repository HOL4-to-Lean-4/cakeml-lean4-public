import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Encoders.X64.X64Target
import CakeML.Aux.M16PartV.Encoder

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace x64Prog
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (asm_config)
open semanticPrimitives (v)
open x64_target (x64_config)

/- HOL4: ASM_ASM_CONFIG_TYPE x64_config x64_config_v -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def x64_config_v : v := (HOL.Aux.specPick fun x => ASM_ASM_CONFIG_TYPE x64_config x).val

end x64Prog

namespace x64Prog
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (asm_config)
open ast (shift)
open semanticPrimitives (v)
open x64 (Zbinop_name Zbinop_name2num Zreg Zreg2num Zrm is_rax num2Zreg)
open x64_target (total_num2Zreg x64_config x64_sh)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: v2w [P] = if P then 1w else 0w -/
theorem v2w_rw {α : Type} (P : Prop) : (v2w [P] : word α) = if P then n2w 1 else n2w 0 := by
  by_cases h : P <;> simp [v2w, h]

/- HOL4: Zreg2num (total_num2Zreg n) = if n < 16 then n else 0 -/
theorem zreg2num_totalnum2zerg (n : Nat) : Zreg2num (total_num2Zreg n) = if n < 16 then n else 0 := by
  unfold total_num2Zreg
  split
  · rename_i h
    have e : ∀ i : Fin 16, Zreg2num (num2Zreg i.val) = i.val := by decide
    exact e ⟨n, h⟩
  · rfl

/- HOL4: Zreg2num (num2Zreg (n MOD 8)) = n MOD 8 -/
theorem zreg2num_num2zerg_MOD8 (n : Nat) : Zreg2num (num2Zreg (n % 8)) = n % 8 := by
  have h : n % 8 < 16 := by omega
  simpa only [total_num2Zreg, if_pos h] using zreg2num_totalnum2zerg (n % 8)

/- HOL4: n2w (n MOD 8) ⋙ 3 = 0w ∧ n2w (n MOD 8) && 7w = n2w (n MOD 8) ∧ BITS 3 0 (n MOD 8) = n MOD 8 -/
theorem n2w_MOD8_simps (n : Nat) :
    (word_lsr (n2w (n % (8 : Nat))) 3 : word (Fin 4)) = n2w 0 ∧
      (word_and (n2w (n % (8 : Nat))) (n2w 7) : word (Fin 4)) = n2w (n % (8 : Nat)) ∧
        BITS 3 0 (n % (8 : Nat)) = n % (8 : Nat) := by
  suffices ∀ i : Fin 8, (word_lsr (n2w i.val) 3 : word (Fin 4)) = n2w 0 ∧
      (word_and (n2w i.val) (n2w 7) : word (Fin 4)) = n2w i.val ∧
      BITS 3 0 i.val = i.val from this ⟨n % 8, by omega⟩
  unfold word_lsr word_and n2w word
  rw [_root_.Aux.dimindex_fin 4 (by decide)]
  decide

/- HOL4: ∀s. Zbinop_name2num (x64_sh s) = case s of Lsl => 12 | Lsr => 13 | Asr => 15 | Ror => 9 -/
theorem Zbinop_name2num_x64_sh (s : shift) :
    Zbinop_name2num (x64_sh s) =
      match s with
      | .Lsl => 12
      | .Lsr => 13
      | .Asr => 15
      | .Ror => 9 := by
  cases s <;> rfl

/- HOL4: ∀s. x64_sh s ≠ Ztest -/
theorem x64_sh_notZtest (s : shift) : ¬x64_sh s = Zbinop_name.Ztest := by
  cases s <;> simp [x64_sh]

/- HOL4: (if P then Ztest else Zcmp) = Ztest ⇔ P -/
theorem exh_if_collapse (P : Prop) :
    ((if P then Zbinop_name.Ztest else Zbinop_name.Zcmp) = Zbinop_name.Ztest) = P := by
  by_cases h : P <;> simp [h]

/- HOL4: is_rax (Zr (total_num2Zreg n)) ⇔ n = 0 ∨ n ≥ 16 -/
theorem is_rax_zr_thm (n : Nat) : is_rax (Zrm.Zr (total_num2Zreg n)) = (n = 0 ∨ n ≥ 16) := by
  have e (r : Zreg) : is_rax (.Zr r) = (Zreg2num r = 0) := by
    cases r <;> simp [is_rax, Zreg2num]
  rw [e, zreg2num_totalnum2zerg]
  apply propext
  split <;> omega

/- HOL4: total_num2Zreg n = RCX ⇔ n = 1 -/
theorem eq_rcx_thm (n : Nat) : (total_num2Zreg n = Zreg.RCX) = (n = 1) := by
  have e (r : Zreg) : (r = Zreg.RCX) = (Zreg2num r = 1) := by
    cases r <;> simp [Zreg2num]
  rw [e, zreg2num_totalnum2zerg]
  apply propext
  split <;> omega

/- HOL4: (case if P then l1 else l2 of [] => A | v2::v3 => B (v2::v3)) =
  if P then case l1 of [] => A | v2::v3 => B (v2::v3) else case l2 of [] => A | v2::v3 => B (v2::v3) -/
theorem case_ifs {β α : Type} (P : Prop) (l1 : List β) (l2 : List β) (A : α) (B : List β → α) :
    (match if P then l1 else l2 with
      | [] => A
      | v2 :: v3 => B (v2 :: v3)) =
      if P then
        match l1 with
        | [] => A
        | v2 :: v3 => B (v2 :: v3)
      else
        match l2 with
        | [] => A
        | v2 :: v3 => B (v2 :: v3) := by
  by_cases h : P <;> simp [h]

/- HOL4: (case if P then SOME (a,b,c) else NONE of NONE => A | SOME (a,b,c) => B a b c) = if P then B a b c else A -/
theorem case_ifs2 {δ γ β α : Type} (P : Prop) (a : β) (b : γ) (c : δ) (A : α) (B : β → γ → δ → α) :
    (match if P then some (a, b, c) else none with
      | none => A
      | some v =>
        match v with
        | (a, v2) =>
          match v2 with
          | (b, c) => B a b c) =
      if P then B a b c else A := by
  by_cases h : P <;> simp [h]

/- HOL4: (if P then [x] else []) ≠ [] ⇔ P -/
theorem if_neq {α : Type} (P : Prop) (x : α) : (¬(if P then [x] else []) = []) = P := by
  by_cases h : P <;> simp [h]

/- HOL4: (if 1w && n2w (if n < 16 then n else 0) ⋙ 3 = 1w then 1w else 0w) = 1w && n2w (if n < 16 then n else 0) ⋙ 3 -/
theorem simp_rw (n : Nat) :
    (if (word_and (n2w 1) (word_lsr (n2w (if n < 16 then n else 0)) 3) : word (Fin 4)) = n2w 1 then n2w 1 else n2w 0 :
        word (Fin 4)) =
      word_and (n2w 1) (word_lsr (n2w (if n < 16 then n else 0)) 3) := by
  unfold word_and word_lsr n2w word
  rw [_root_.Aux.dimindex_fin 4 (by decide)]
  generalize (BitVec.ofNat 4 (if n < 16 then n else 0)) = x
  revert x
  decide

/- HOL4: list_CASE (LIST_BIND (if P then A else B) f) nil_case cons_case =
  if P then list_CASE (LIST_BIND A f) nil_case cons_case else list_CASE (LIST_BIND B f) nil_case cons_case -/
theorem LIST_BIND_rw {γ β α : Type} (P : Prop) (A : List γ) (B : List γ) (f : γ → List β) (nil_case : α) (cons_case : β → List β → α) :
    (match LIST_BIND (if P then A else B) f with
      | [] => nil_case
      | x :: x_1 => cons_case x x_1) =
      if P then
        match LIST_BIND A f with
        | [] => nil_case
        | x :: x_1 => cons_case x x_1
      else
        match LIST_BIND B f with
        | [] => nil_case
        | x :: x_1 => cons_case x x_1 := by
  by_cases h : P <;> simp [h]

/- HOL4: (λ(a,b). f a b) (if P then A else B) = if P then (λ(a,b). f a b) A else (λ(a,b). f a b) B -/
theorem COND_RAND_pair {γ β α : Type} (f : β → γ → α) (P : Prop) (A : β × γ) (B : β × γ) :
    (let (a, b) := if P then A else B;
      f a b) =
      if P then
        let (a, b) := A;
        f a b
      else
        let (a, b) := B;
        f a b := by
  by_cases h : P <;> simp [h]

/- HOL4: (case a ++ [b; c] ++ d of [] => x | v2::v3 => v2::v3) = a ++ [b; c] ++ d -/
theorem case_append {α : Type} (a : List α) (b : α) (c : α) (d : List α) (x : List α) :
    (match APPEND (APPEND a [b, c]) d with
      | [] => x
      | v2 :: v3 => v2 :: v3) =
      APPEND (APPEND a [b, c]) d := by
  cases a <;> rfl

/- HOL4: (case a ++ [b; c] of [] => e | v2::v3 => v2::v3) = a ++ [b; c] -/
theorem case_append2 {α : Type} (a : List α) (b : α) (c : α) (e : List α) :
    (match APPEND a [b, c] with
      | [] => e
      | v2 :: v3 => v2 :: v3) =
      APPEND a [b, c] := by
  cases a <;> rfl

/- HOL4: ASM_ASM_CONFIG_TYPE x64_config x64_config_v -/
theorem x64_config_v_thm : ASM_ASM_CONFIG_TYPE x64_config x64_config_v := by
  open ml_translator ast «namespace» mlstring semanticPrimitives ag32Prog in
    have valid : ∃ w, Arrow (std_prelude.SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE)
        (Arrow INT BOOL) x64_config.valid_imm w := by
      let n := mlit "i"
      let arg := Var (Short n)
      let le := fun x y => App (Test (Compare Leq) IntT) [x, y]
      let body := Log Andalso (le (Lit (IntLit (-2147483648))) arg)
        (le arg (Lit (IntLit 2147483647)))
      refine ⟨Closure default n (Fun n body), _root_.Aux.M5PartA.funIff.mp ?_⟩
      apply Eval_Fun
      intro u b _
      apply Eval_Fun
      intro v i hi
      have arg_eval (env : sem_env semanticPrimitives.v) : ml_translator.Eval (ml_prog.write n v env) arg (INT i) :=
        Eval_Var_Short _ _ hi n _ (by rw [_root_.Aux.M5PartA.lookupWrite, if_pos rfl])
      exact Eval_And _ _ _ True True _ _
        ⟨fun _ => Eval_INT_LESS_EQ _ _ _ _ _ (Eval_Val_INT _ _) (arg_eval _),
         fun _ => Eval_INT_LESS_EQ _ _ _ _ _ (arg_eval _) (Eval_Val_INT _ _)⟩ ⟨trivial, fun _ => trivial⟩
    obtain ⟨w, hw⟩ := valid
    obtain ⟨v, hv⟩ := _root_.Aux.M16PartV.encoder
    refine (HOL.Aux.specPick (fun v => ASM_ASM_CONFIG_TYPE x64_config v)).property ?_
    unfold x64_config ASM_ASM_CONFIG_TYPE
    exact ⟨_, _, v, _, _, _, _, _, _, _, w, _, _, _, _, _, _, rfl, rfl, hv, rfl, rfl, rfl,
      ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩, rfl, rfl, rfl, hw,
      ⟨_, _, rfl, rfl, rfl⟩,
      ⟨_, _, rfl, rfl, rfl⟩,
      ⟨_, _, rfl, rfl, rfl⟩,
      ⟨_, _, rfl, rfl, rfl⟩,
      ⟨_, _, rfl, rfl, rfl⟩,
      ⟨_, _, rfl, rfl, rfl⟩⟩

end x64Prog
