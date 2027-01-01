import CakeML.Compiler.Repl.ReplModuleProg
/-! # `char_cons_v` represents `char_cons`

HOL4's translator proves this automatically. The proof here is written by hand: it runs the two closures, and Lean's kernel looks up the constructor `::`
in the environment of the REPL module. -/
open Lean Meta Elab Tactic in
/-- closes `a = b` by giving the kernel the reflexivity proof, without a check by the elaborator -/
elab "repl_module_kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (t, a, _) := (← g.getType).eq? | throwError "no equation"
  g.assign (mkApp2 (mkConst ``Eq.refl [← getLevel t]) t a)
/-! `ALOOKUP` compares with a classical test, which does not compute; `look` is the same with the decidable one. -/
namespace Aux.ReplModuleValue
open «namespace»
def alook {α β : Type} [DecidableEq α] : List (α × β) → α → Option β
  | [], _ => none
  | (a, b) :: l, x => if a = x then some b else alook l x
theorem alook_eq {α β : Type} [DecidableEq α] (l : List (α × β)) (x : α) : HOL.ALOOKUP l x = alook l x := by
  induction l with
  | nil => rfl
  | cons h t ih => obtain ⟨a, b⟩ := h; simp only [HOL.ALOOKUP, alook, ih]
def look {m n v : Type} [DecidableEq m] [DecidableEq n] : «namespace».«namespace» m n v → «namespace».id m n → Option v
  | .Bind v _, .Short n => alook v n
  | .Bind _ m, .Long mn i => match alook m mn with | none => none | some e => look e i
theorem look_eq {m n v : Type} [DecidableEq m] [DecidableEq n] (e : «namespace».«namespace» m n v) (i : «namespace».id m n) : «namespace».nsLookup e i = look e i := by
  induction i generalizing e with
  | Short n => cases e; simp [«namespace».nsLookup, look, alook_eq]
  | Long mn i ih => cases e with | Bind v m => simp only [«namespace».nsLookup, look, alook_eq, ih]; cases alook m mn <;> rfl
deriving instance DecidableEq for mlstring.mlstring
instance : DecidableEq ast.modN := inferInstanceAs (DecidableEq mlstring.mlstring)
instance : DecidableEq ast.conN := inferInstanceAs (DecidableEq mlstring.mlstring)
end Aux.ReplModuleValue
set_option maxRecDepth 1000000
open HOL mlstring ast semanticPrimitives ml_translator ml_prog «namespace»
noncomputable def Aux.ReplModuleValue.E0 : sem_env v :=
  merge_env empty_env (merge_env repl_moduleProg.repl_moduleProg_env_17 (merge_env repl_moduleProg.repl_moduleProg_env_13 init_env))
theorem Aux.ReplModuleValue.cons0 : Aux.ReplModuleValue.look Aux.ReplModuleValue.E0.c (Short (implode (lit "::"))) =
    some (2, TypeStamp (implode (lit "::")) 1 1) := by repl_module_kernel_rfl

theorem Aux.ReplModuleValue.closure {env : sem_env v} {n : mlstring} {e : exp} {P : v → Prop} (h : Eval env (Fun n e) P) : P (Closure env n e) := by
  obtain ⟨w, _, _, ⟨_, _, _, he⟩, hw⟩ := h [] (fun _ _ => False)
  rw [evaluate.evaluate_def.2.2.2.2.2.2.2.1] at he
  cases he
  exact hw

/- HOL4: ⊢ (CHAR --> LIST_TYPE CHAR --> LIST_TYPE CHAR) char_cons char_cons_v -/
theorem repl_moduleProg.char_cons_v_thm :
    Arrow CHAR (Arrow (LIST_TYPE CHAR) (LIST_TYPE CHAR)) repl_moduleProg.char_cons repl_moduleProg.char_cons_v := by
  unfold repl_moduleProg.char_cons_v
  refine Aux.ReplModuleValue.closure (Eval_Fun _ _ _ _ _ _ fun u x hx => Eval_Fun _ _ _ _ _ _ fun w l hl => ?_)
  refine Eval_Con _ _ _ [(CHAR x, _), (LIST_TYPE CHAR l, _)] (TypeStamp (implode (lit "::")) 1 1) ⟨?_, ?_, ?_⟩
  · unfold lookup_cons
    exact (Aux.ReplModuleValue.look_eq _ _).trans Aux.ReplModuleValue.cons0
  · refine ⟨?_, ?_, trivial⟩
    · refine (Eval_Var_SIMP _ _ _ _ _).mpr ?_
      rw [if_neg (by decide)]
      refine (Eval_Var_SIMP _ _ _ _ _).mpr ?_
      rw [if_pos rfl]; exact hx
    · refine (Eval_Var_SIMP _ _ _ _ _).mpr ?_
      rw [if_pos rfl]; exact hl
  · intro vals h
    match vals, h with
    | [a, b], ⟨ha, hb, _⟩ => exact ⟨a, b, rfl, ha, hb⟩
