import CakeML.Aux.M16PartW.Finite

noncomputable section
namespace Aux.M16PartW
open Classical HOL mlstring semanticPrimitives «namespace» evaluate ml_translator
open ast (exp pat)
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

open arm8_target arm8 ag32Prog

variable {c : Ctx}

theorem encodedField (n m : Nat) (h : (n2w n : word (Fin 6)) = n2w m)
    (sm : (n < 2 ^ dimindex (Fin 6)) = (m < 2 ^ dimindex (Fin 6)))
    (s : Prop) (wm tm : word (Fin 64)) (r d : word (Fin 5)) :
    arm8_encode (.Data (.«BitfieldMove@64» (n2w 1,True,s,wm,tm,n,63,r,d))) =
    arm8_encode (.Data (.«BitfieldMove@64» (n2w 1,True,s,wm,tm,m,63,r,d))) := by
  have fits (k : Nat) :
      (k = w2n (n2w k : word (Fin 6))) = (k < 2 ^ dimindex (Fin 6)) := by
    change (k = k % (2 ^ dimindex (Fin 6))) = _
    apply propext
    exact ⟨fun e => e.symm ▸ Nat.mod_lt k (Nat.pow_pos (by decide)),
      fun h => (Nat.mod_eq_of_lt h).symm⟩
  have eq : (n = w2n (n2w m : word (Fin 6))) = (m = w2n (n2w m : word (Fin 6))) := by
    rw [← h]
    exact (fits n).trans (sm.trans (by rw [h]; exact (fits m).symm))
  unfold arm8_encode
  simp only [Encode, e_data, h, eq]

theorem shiftEnc (s : ast.shift) (a b : Nat) (i j : Int)
    (h : (n2w (Num i) : word (Fin 6)) = n2w (Num j))
    (sm : (Num i < 2 ^ dimindex (Fin 6)) = (Num j < 2 ^ dimindex (Fin 6))) :
    arm8_enc (.Inst (.Arith (.Shift s a b (.Imm i)))) =
      arm8_enc (.Inst (.Arith (.Shift s a b (.Imm j)))) := by
  cases s <;> simp only [arm8_enc, Function.comp_apply, arm8_ast, h]
  all_goals
    cases he : (DecodeBitMasks (n2w 1, n2w 63, n2w (Num j), False) :
      Option (word (Fin 64) × word (Fin 64))) with
    | none => rfl
    | some p =>
      rcases p with ⟨wm,tm⟩
      simp only [C, LIST_BIND, List.map_cons, encodedField _ _ h sm]

def encOut (i : asm.asm) := output (LIST_v WORD_v (arm8_enc i))

theorem divProgram (h : Ready c) (a b d f : exp) :
    Solvable c (Input NUM a fun q => Input NUM b fun r => Input NUM d fun x => Input NUM f fun y =>
      encOut (.Inst (.Arith (.IDiv q r x y)))) := by
  let X := fun z : Nat × Nat × Nat × Nat => fun ρ : Env =>
    Run ρ a (NUM_v z.1) ∧ Run ρ b (NUM_v z.2.1) ∧ Run ρ d (NUM_v z.2.2.1) ∧ Run ρ f (NUM_v z.2.2.2)
  let A := fun z : Nat × Nat × Nat × Nat =>
    asm.asm.Inst (.Arith (.IDiv z.1 z.2.1 z.2.2.1 z.2.2.2))
  let M := 2 ^ dimindex (Fin 5)
  have hm : 0 < M := Nat.pow_pos (by decide)
  let obs := fun z : Nat × Nat × Nat × Nat =>
    (z.1 % M,z.2.1 % M,z.2.2.1 % M,z.2.2.2 % M,
      z.1 < z.2.2.1,z.2.2.1 < z.1,z.1 < z.2.2.2,z.2.2.2 < z.1)
  have low (l r : exp) (i j : Nat × Nat × Nat × Nat → Nat)
      (hl : ∀ z ρ, X z ρ → Run ρ l (NUM_v (i z)))
      (hr : ∀ z ρ, X z ρ → Run ρ r (NUM_v (j z))) :
      SplitOn X (fun z => i z < j z) := by
    apply bitTest (.App (.Test (.Compare .Lt) .IntT) [l,r])
    intro z ρ hz
    simpa only [Int.ofNat_lt] using runLt (i := i z) (j := j z) (hl z ρ hz) (hr z ρ hz)
  have ho : SplitOn X obs := by
    unfold obs
    refine together (residue a (fun _ _ h => h.1) _ hm) ?_
    refine together (residue b (fun _ _ h => h.2.1) _ hm) ?_
    refine together (residue d (fun _ _ h => h.2.2.1) _ hm) ?_
    refine together (residue f (fun _ _ h => h.2.2.2) _ hm) ?_
    refine together (low a d _ _ (fun _ _ h => h.1) (fun _ _ h => h.2.2.1)) ?_
    refine together (low d a _ _ (fun _ _ h => h.2.2.1) (fun _ _ h => h.1)) ?_
    refine together (low a f _ _ (fun _ _ h => h.1) (fun _ _ h => h.2.2.2)) ?_
    exact low f a _ _ (fun _ _ h => h.2.2.2) (fun _ _ h => h.1)
  apply restrictSol (ho c (fun z => encOut (A z)) ?_)
  · rintro ρ v ⟨q,_,rfl,hq,r,_,rfl,hr,x,_,rfl,hx,y,_,rfl,hy,hv⟩
    exact ⟨(q,r,x,y),⟨hq,hr,hx,hy⟩,hv⟩
  intro t
  by_cases ht : ∃ z, obs z = t
  · obtain ⟨⟨q,r,x,y⟩,rfl⟩ := ht
    apply restrictSol (solBytes h (arm8_enc (A (q,r,x,y))))
    rintro ρ v ⟨⟨q',r',x',y'⟩,_,he,hv⟩
    simp only [obs, Prod.mk.injEq] at he
    obtain ⟨hq,hr,hx,hy,h1,h2,h3,h4⟩ := he
    have reg (n m : Nat) (hh : n % M = m % M) : (n2w n : word (Fin 5)) = n2w m :=
      BitVec.eq_of_toNat_eq hh
    have flag : (q' = x' ∨ q' = y') = (q = x ∨ q = y) := by
      have eq (a b : Nat) : (a = b) = (¬ a < b ∧ ¬ b < a) := by apply propext; omega
      simp only [eq, h1, h2, h3, h4]
    simpa only [A, encOut, output, arm8_enc, Function.comp_apply, arm8_ast,
      reg _ _ hq, reg _ _ hr, reg _ _ hx, reg _ _ hy, flag] using hv
  · exact emptySol (by rintro ρ v ⟨z,_,hz,_⟩; exact ht ⟨z,hz⟩)

set_option linter.unusedSimpArgs false in
theorem arithProgram (h : Ready c) (e : exp) :
    Solvable c (Input ASM_ARITH_TYPE e (fun a => encOut (.Inst (.Arith a)))) := by
  apply split_arith h
  case f9 => exact divProgram h _ _ _ _
  case' f0 => apply split_binop h; intro op; apply split_reg_imm h
  case' f1 => apply split_shift h; intro s; apply split_reg_imm h
  all_goals
    repeat' first
      | (apply numStep
         · intro x y eq
           simp only [encOut, arm8_enc, Function.comp_apply, arm8_ast, eq,
             arm8_load_store_ast, arm8_load_store_ast16, arm8_load_store_ast32]
         intro _)
      | (apply intStep
         · intro x y eq hx h6 sm
           first
           | solve | simp only [encOut, shiftEnc _ _ _ x y h6 sm]
           | simp only [encOut, arm8_enc, Function.comp_apply, arm8_ast, eq, hx, int_of_num,
               show int_of_num 1 = 1 from rfl]
         intro _)
      | exact solBytes h _

set_option linter.unusedSimpArgs false in
theorem fpProgram (h : Ready c) (e : exp) :
    Solvable c (Input ASM_FP_TYPE e (fun a => encOut (.Inst (.FP a)))) := by
  apply split_fp h
  all_goals
    repeat' first
      | (apply numStep
         · intro x y eq
           simp only [encOut, arm8_enc, Function.comp_apply, arm8_ast, eq,
             arm8_load_store_ast, arm8_load_store_ast16, arm8_load_store_ast32]
         intro _)
      | (apply intStep
         · intro x y eq hx h6 sm
           first
           | solve | simp only [encOut, shiftEnc _ _ _ x y h6 sm]
           | simp only [encOut, arm8_enc, Function.comp_apply, arm8_ast, eq, hx, int_of_num,
               show int_of_num 1 = 1 from rfl]
         intro _)
      | exact solBytes h _

set_option linter.unusedSimpArgs false in
theorem instProgram (h : Ready c) (e : exp) :
    Solvable c (Input ASM_INST_TYPE e (fun a => encOut (.Inst a))) := by
  apply split_inst h
  case f2 => exact arithProgram h _
  case f4 => exact fpProgram h _
  case' f3 => apply split_memop h; intro m; apply split_addr h; cases m
  all_goals
    repeat' first
      | (apply numStep
         · intro x y eq
           simp only [encOut, arm8_enc, Function.comp_apply, arm8_ast, eq,
             arm8_load_store_ast, arm8_load_store_ast16, arm8_load_store_ast32]
         intro _)
      | (apply intStep
         · intro x y eq hx h6 sm
           first
           | solve | simp only [encOut, shiftEnc _ _ _ x y h6 sm]
           | simp only [encOut, arm8_enc, Function.comp_apply, arm8_ast, eq, hx, int_of_num,
               show int_of_num 1 = 1 from rfl]
         intro _)
      | exact solBytes h _

set_option linter.unusedSimpArgs false in
theorem asmProgram (h : Ready c) (e : exp) :
    Solvable c (Input ASM_ASM_TYPE e encOut) := by
  apply split_asm h
  case f0 => exact instProgram h _
  case' f2 => apply split_cmp h; intro cmp; apply split_reg_imm h
  all_goals
    repeat' first
      | (apply numStep
         · intro x y eq
           simp only [encOut, arm8_enc, Function.comp_apply, arm8_ast, eq,
             arm8_load_store_ast, arm8_load_store_ast16, arm8_load_store_ast32]
         intro _)
      | (apply intStep
         · intro x y eq hx h6 sm
           first
           | solve | simp only [encOut, shiftEnc _ _ _ x y h6 sm]
           | simp only [encOut, arm8_enc, Function.comp_apply, arm8_ast, eq, hx, int_of_num,
               show int_of_num 1 = 1 from rfl]
         intro _)
      | exact solBytes h _

theorem encoderRealized (h : Ready c) :
    ∃ a, Arrow ASM_ASM_TYPE (LIST_TYPE WORD) arm8_enc a := by
  obtain ⟨a,ha⟩ := asmProgram h (arg (mlit ""))
  refine ⟨Closure ⟨nsEmpty,c⟩ (mlit "") a, closure ?_⟩
  intro x y hy
  exact ⟨_, ha (bind ⟨nsEmpty,c⟩ (mlit "") y) rfl _ ⟨x,y,hy,runArg _ _ _,rfl⟩, typedBytes _⟩

end Aux.M16PartW
