import CakeML.Compiler.Backend.Semantics.BvlSem

open Classical
noncomputable section
namespace Aux.M10PartC
open HOL bvl bvlSem
open semanticPrimitives (result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
set_option maxHeartbeats 2000000

theorem extendEval {κ φ : Type} (extra : List v)
    (p : List exp × List v × state κ φ) :
    (evaluate p).1 ≠ Rerr (Rabort Rtype_error) →
    evaluate (p.1,p.2.1 ++ extra,p.2.2) = evaluate p := by
  have el (n : Nat) (env : List v) (h : n < env.length) :
      EL n (env ++ extra) = EL n env := by
    induction n generalizing env <;> cases env <;> simp_all [EL, HD, TL]
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11⟩ := @evaluate_def κ φ
  induction p using evaluate.induct
  all_goals
    intro h
    simp only [fix_clock_evaluate,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,
      List.cons_append,List.append_assoc,LENGTH,List.length_append] at *
  all_goals try rfl
  all_goals try (split at h <;> (first | contradiction | (rename_i hh; rw [el _ _ (by omega)]; simp only [*,if_pos,if_neg]; grind)))
  all_goals try simp_all only [ne_eq,result.Rerr.injEq,reduceCtorEq,not_false_eq_true,true_implies,List.cons_append]
  all_goals grind (splits := 10)

def boost {κ φ : Type} (k : Nat) (s : state κ φ) := {s with clock := s.clock + k}

theorem boostEval {κ φ : Type} (k : Nat)
    (val : ∀ op args (s t : state κ φ) x, do_app op args s = Rval (x,t) →
      do_app op args (boost k s) = Rval (x,boost k t))
    (err : ∀ op args (s : state κ φ) e, do_app op args s = Rerr e →
      do_app op args (boost k s) = Rerr e)
    (p : List exp × List v × state κ φ) :
    (evaluate p).1 ≠ Rerr (Rabort Rtimeout_error) →
    evaluate (p.1,p.2.1,boost k p.2.2) = ((evaluate p).1,boost k (evaluate p).2) := by
  have clk (s : state κ φ) : (boost k s).clock = s.clock + k := rfl
  have refs (s : state κ φ) : (boost k s).refs = s.refs := rfl
  have code (s : state κ φ) : (boost k s).code = s.code := rfl
  have dec (s : state κ φ) (n : Nat) (h : n ≤ s.clock) :
      dec_clock n (boost k s) = boost k (dec_clock n s) := by
    simp only [dec_clock,boost]
    congr 1
    omega
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11⟩ := @evaluate_def κ φ
  induction p using evaluate.induct
  all_goals
    intro h
    simp only [fix_clock_evaluate,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,
      result.Rerr.injEq] at *
  all_goals try simp_all +zetaDelta only [clk,refs,code,ne_eq,result.Rerr.injEq,reduceCtorEq,not_false_eq_true,true_implies,ite_true,ite_false,
      show ∀ (s : state κ φ), s.clock ≠ 0 → s.clock + k ≠ 0 from by intros; omega,
      show ∀ (s : state κ φ) n, ¬ s.clock < n → ¬ s.clock + k < n from by intros; omega,
      show ∀ (s : state κ φ), s.clock ≠ 0 → dec_clock 1 (boost k s) = boost k (dec_clock 1 s) from
        fun s h => dec _ _ (by omega),
      show ∀ (s : state κ φ) n, ¬s.clock < n → dec_clock n (boost k s) = boost k (dec_clock n s) from
        fun s n h => dec _ _ (by omega)]
  all_goals try contradiction
  all_goals try rfl
  all_goals try assumption
  all_goals try rw [val _ _ _ _ _ (by assumption)]
  all_goals try (split <;> first | rfl | (exfalso; solve_by_elim))
  all_goals
    split
    · rename_i e
      exfalso
      have hh := congrArg Prod.fst e
      dsimp only at hh
      apply_assumption
      exact Prod.ext hh rfl
    · rfl
end Aux.M10PartC
