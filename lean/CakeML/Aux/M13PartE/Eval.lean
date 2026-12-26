import CakeML.Compiler.Backend.WordCse
import CakeML.Compiler.Backend.Semantics.WordProps

open Classical
noncomputable section
namespace Aux.M13PartE
open HOL wordLang wordSem word_cse
open asm (inst arith memop)

variable {α C F : Type}

theorem setInj (r : Nat) (x w : word_loc α) (s : wordSem.state α C F)
    (h : set_var r x s = set_var r w s) : x = w := by
  have := congrArg (fun z => sptree.lookup r z.locals) h
  simpa [set_var, Aux.lookup_insert_same] using this

/-- The value computed by a storable arithmetic instruction. -/
def arithVal (a : arith) (s : wordSem.state α C F) : Option (word_loc α) :=
  match a with
  | .Binop op _ r2 (.Reg r3) => word_exp s (.Op op [.Var r2, .Var r3])
  | .Binop op _ r2 (.Imm i) => word_exp s (.Op op [.Var r2, .Const i])
  | .Shift sh _ r2 (.Imm i) => word_exp s (.Shift sh (.Var r2) (.Const i))
  | .Div _ r2 r3 =>
    match get_vars [r3, r2] s with
    | some [.Word q, .Word w] => if q = HOL.n2w 0 then none else some (.Word (BitVec.sdiv w q))
    | _ => none
  | _ => none

theorem arithRun (a : arith) (s : wordSem.state α C F) (h : can_mem_arith a) :
    evaluate (.Inst (.Arith a), s) =
      match arithVal a s with
      | none => (some Error, s)
      | some w => (none, set_var (firstRegOfArith a) w s) := by
  cases a with
  | Binop op x y ri =>
    cases ri <;> unfold evaluate <;> simp only [wordSem.inst, assign, arithVal, firstRegOfArith] <;>
      generalize word_exp s _ = e <;> cases e <;> rfl
  | Shift op x y ri =>
    cases ri with
    | Reg r => simp [can_mem_arith] at h
    | Imm i =>
      unfold evaluate; simp only [wordSem.inst, assign, arithVal, firstRegOfArith]
      generalize word_exp s _ = e; cases e <;> rfl
  | Div x y z =>
    unfold evaluate; simp only [wordSem.inst, arithVal, firstRegOfArith]
    generalize get_vars [z, y] s = e
    rcases e with _ | _ | ⟨_ | _, _ | ⟨_ | _, _ | _⟩⟩ <;> try rfl
    rename_i q w
    by_cases hz : q = HOL.n2w 0 <;> simp [hz]
  | _ => simp [can_mem_arith] at h

theorem arithIff (a : arith) (s : wordSem.state α C F) (w : word_loc α) (h : can_mem_arith a) :
    evaluate (.Inst (.Arith a), s) = (none, set_var (firstRegOfArith a) w s) ↔
      arithVal a s = some w := by
  rw [arithRun a s h]
  cases arithVal a s with
  | none => simp
  | some x =>
    simp only [Prod.mk.injEq, true_and, Option.some.injEq]
    exact ⟨setInj _ _ _ _, fun e => by rw [e]⟩

theorem valAgree (a : arith) (s t : wordSem.state α C F)
    (h : ∀ x ∈ arithReads a, get_var x t = get_var x s) : arithVal a t = arithVal a s := by
  cases a with
  | Binop op x y ri =>
    cases ri <;> simp only [arithReads, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at h <;> simp [arithVal, word_exp, h]
  | Shift op x y ri =>
    cases ri <;> simp only [arithReads, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at h <;> simp [arithVal, word_exp, h]
  | Div x y z =>
    simp only [arithReads, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at h
    simp [arithVal, get_vars, h]
  | _ => rfl

theorem arithReadsAgree (a : arith) (s t : wordSem.state α C F) (w : word_loc α)
    (hc : can_mem_arith a) (h : ∀ x ∈ arithReads a, get_var x t = get_var x s) :
    evaluate (.Inst (.Arith a), t) = (none, set_var (firstRegOfArith a) w t) ↔
      evaluate (.Inst (.Arith a), s) = (none, set_var (firstRegOfArith a) w s) := by
  rw [arithIff a t w hc, arithIff a s w hc, valAgree a s t h]

theorem getSet (n x : Nat) (v : word_loc α) (s : wordSem.state α C F) (h : x ≠ n) :
    get_var x (set_var n v s) = get_var x s := by
  simp [get_var, set_var, Aux.lookup_insert, h]

theorem getUnset (n x : Nat) (s : wordSem.state α C F) (h : x ≠ n) :
    get_var x (unset_var n s) = get_var x s := by
  simp [get_var, unset_var, Aux.lookup_delete, h]

end Aux.M13PartE
