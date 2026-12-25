import CakeML.Aux.M10PartC.BvlEval

open Classical
noncomputable section
namespace Aux.M10PartC
open HOL bvl bvlSem
open semanticPrimitives (result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
set_option maxHeartbeats 2500000

theorem boostIO {κ φ : Type} (k : Nat)
    (R : state κ φ → state κ φ → Prop)
    (re : ∀ s, R s s)
    (tr : ∀ s t u, R s t → R t u → R s u)
    (ck : ∀ s t n, R s {t with clock := n} ↔ R s t)
    (ck' : ∀ s t n, R {s with clock := n} t ↔ R s t)
    (ev : ∀ xs env s, R s (evaluate (xs,env,s)).2)
    (app : ∀ op args s x t, do_app op args s = Rval (x,t) → R s t)
    (val : ∀ op args (s t : state κ φ) x, do_app op args s = Rval (x,t) →
      do_app op args (boost k s) = Rval (x,boost k t))
    (err : ∀ op args (s : state κ φ) e, do_app op args s = Rerr e →
      do_app op args (boost k s) = Rerr e)
    (sim : ∀ p : List exp × List v × state κ φ,
      (evaluate p).1 ≠ Rerr (Rabort Rtimeout_error) →
      evaluate (p.1,p.2.1,boost k p.2.2) = ((evaluate p).1,boost k (evaluate p).2))
    (p : List exp × List v × state κ φ) :
    R (evaluate p).2 (evaluate (p.1,p.2.1,boost k p.2.2)).2 := by
  have bk (s t) : R s (boost k t) ↔ R s t := ck _ _ _
  have clk (s : state κ φ) : (boost k s).clock = s.clock + k := rfl
  have refs (s : state κ φ) : (boost k s).refs = s.refs := rfl
  have code (s : state κ φ) : (boost k s).code = s.code := rfl
  have dec (s : state κ φ) (n : Nat) (h : n ≤ s.clock) :
      dec_clock n (boost k s) = boost k (dec_clock n s) := by
    simp only [dec_clock,boost]
    congr 1
    omega
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11⟩ := @evaluate_def κ φ
  suffices H : ∀ q : List exp × List v × state κ φ,
      R (evaluate q).2 (evaluate (q.1,q.2.1,boost k q.2.2)).2 ∧
      ((evaluate q).1 ≠ Rerr (Rabort Rtimeout_error) →
       evaluate (q.1,q.2.1,boost k q.2.2) = ((evaluate q).1,boost k (evaluate q).2)) from (H p).1
  intro q
  induction q using evaluate.induct
  all_goals
    refine ⟨?_,sim _⟩
    try simp only [fix_clock_evaluate,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11] at *
  all_goals try simp_all +zetaDelta only [clk,refs,code,ne_eq,result.Rerr.injEq,reduceCtorEq,
    not_false_eq_true,true_implies,ite_true,ite_false,re,bk,ck,ck']
  all_goals try (rw [err _ _ _ _ (by assumption)]; exact (bk _ _).mpr (re _))
  case case18 => rw [val _ _ _ _ _ (by assumption)]; exact (bk _ _).mpr (re _)
  all_goals try (rw [if_neg (by omega),dec _ _ (by omega)]; exact (And.left (by assumption : _ ∧ _)))
  all_goals try (rw [if_neg (by omega),dec _ _ (by omega)]; solve_by_elim [And.left])
  all_goals try (split <;> first
    | exact (bk _ _).mpr (re _)
    | exact (ck _ _ _).mpr (re _)
    | exact tr _ _ _ ((ck _ _ _).mpr ((bk _ _).mpr (re _))) (ev _ _ _))
  case case25 =>
    rename_i loc n env s _ _ _ _ _ _ _ _
    split
    · exact (ck s s 0).mpr (re _)
    · exact tr _ _ _ ((ck s s (s.clock+k-1)).mpr (re _)) (ev _ _ _)
  case case29 =>
    rename_i ticks dest xs env s0 vs s args x _ _ _ _
    split
    · exact (ck s s 0).mpr (re _)
    · exact tr _ _ _ ((ck s s (s.clock+k-(ticks+1))).mpr (re _)) (ev _ _ _)
  all_goals
    obtain ⟨hp,_⟩ := (by assumption : R _ _ ∧ _)
    repeat' split
  all_goals try exact hp
  all_goals try simp only [*] at hp
  all_goals try
    rename_i he
    have ev' (a b s r u) (h : evaluate (a,b,s) = (r,u)) : R s u := by
      have h' := ev a b s
      rw [h] at h'
      exact h'
    exact tr _ _ _ hp (ev' _ _ _ _ _ he)
  all_goals first
    | exact hp
    | exact tr _ _ _ hp (ev _ _ _)
    | exact tr _ _ _ hp (app _ _ _ _ _ (by assumption))
    | exact (ck _ _ _).mpr hp
    | exact tr _ _ _ ((ck _ _ _).mpr hp) (ev _ _ _)
    | done

end Aux.M10PartC
