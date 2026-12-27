import CakeML.Aux.M16PartZ.Probes

noncomputable section
namespace Aux.M16PartZ
open Classical HOL semanticPrimitives mlstring ml_prog «namespace» ast
open ml_translator hiding Eq And
open Aux.M5PartA
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

-- Keep the low 64 bits and distinguish all numbers below the modulus.
def modulus : Nat := 18446744073709551616

def cap (x : Nat) := if x < modulus then x else x % modulus + modulus

def clip (x : Int) : Int :=
  if x < 0 then -(cap x.natAbs : Int) else cap x.natAbs

theorem capBound (x : Nat) : cap x < 2 * modulus := by
  unfold cap modulus
  split <;> omega

theorem coverNat : Covers cap :=
  ⟨List.range (2 * modulus), fun x => List.mem_range.mpr (capBound x)⟩

theorem coverInt : Covers clip := by
  obtain ⟨xs,h⟩ := coverNat
  refine ⟨xs.map (fun n : Nat => -(n : Int)) ++ xs.map (fun n : Nat => (n : Int)), fun i => ?_⟩
  unfold clip
  split
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h i.natAbs, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h i.natAbs, rfl⟩)

theorem numAbs (i : Int) : Num i = i.natAbs := by
  have h := epsilon_spec (show ∃ n : Nat, if 0 ≤ i then i = (n : Int) else i = -(n : Int)
    from ⟨i.natAbs, by split <;> omega⟩)
  change (if 0 ≤ i then i = (Num i : Int) else i = -(Num i : Int)) at h
  split at h <;> omega

def capExpr (e : exp) : exp :=
  let m := Lit (IntLit modulus)
  If (App (Test (Compare Lt) IntT) [e,m]) e
    (App (Arith ast.Add IntT) [App (Arith (ast.Mod RoundDown) IntT) [e,m],m])

theorem capEval {env : sem_env v} {e : exp} {n : Nat} (h : Eval env e (NUM n)) :
    Eval env (capExpr e) (NUM (cap n)) := by
  have hm : Eval env (Lit (IntLit modulus)) (NUM modulus) := litEval rfl
  apply ifBool (Eval_NUM_LESS env _ _ n modulus h hm)
  · intro hs; rw [cap, if_pos hs]; exact h
  · intro hs
    rw [cap, if_neg hs]
    exact Eval_NUM_ADD env _ _ _ _ (Eval_NUM_MOD env _ _ _ _ h hm (by change modulus ≠ 0; decide)) hm

def absExpr (e : exp) : exp :=
  Let (some (mlit "k")) e
    (If (App (Test (Compare Lt) IntT) [Var (.Short (mlit "k")), Lit (IntLit 0)])
      (App (Arith ast.Sub IntT) [Lit (IntLit 0), Var (.Short (mlit "k"))]) (Var (.Short (mlit "k"))))

def clipExpr (e : exp) : exp :=
  let a := capExpr (absExpr e)
  If (App (Test (Compare Lt) IntT) [e,Lit (IntLit 0)])
    (App (Arith ast.Sub IntT) [Lit (IntLit 0),a]) a

theorem clipEval {env : sem_env v} {e : exp} {i : Int} (h : Eval env e (INT i)) :
    Eval env (clipExpr e) (INT (clip i)) := by
  have ha : Eval env (absExpr e) (NUM i.natAbs) := by
    have eq : Num (ABS i) = i.natAbs := by rw [numAbs, ABS]; split <;> omega
    rw [← eq]
    exact Eval_Num_ABS env e i h
  have hcap : Eval env (capExpr (absExpr e)) (INT (cap i.natAbs)) := capEval ha
  apply ifBool (Eval_INT_LESS env _ _ i 0 h (litEval rfl))
  · intro hi
    rw [clip, if_pos hi, ← Int.zero_sub]
    exact Eval_INT_SUB env _ _ _ _ (litEval rfl) hcap
  · intro hi; rw [clip, if_neg hi]; exact hcap

theorem detectNat (x : Nat) : Detect NUM cap x := by
  refine ⟨[], fun c _ => ⟨App (Test ast.Equal IntT)
    [Lit (IntLit (cap x)), capExpr (Var (.Short (mlit "")))], ?_⟩⟩
  intro y u hy env _ hv
  exact Eval_NUM_EQ env _ _ _ _ (litEval rfl) (capEval (Eval_Var_general env _ _ hy _ hv))

theorem detectInt (x : Int) : Detect INT clip x := by
  refine ⟨[], fun c _ => ⟨App (Test ast.Equal IntT)
    [Lit (IntLit (clip x)), clipExpr (Var (.Short (mlit "")))], ?_⟩⟩
  intro y u hy env _ hv
  exact Eval_INT_EQ env _ _ _ _ (litEval rfl) (clipEval (Eval_Var_general env _ _ hy _ hv))

end Aux.M16PartZ
