import CakeML.Compiler.Backend.DataSimp
import CakeML.Compiler.Backend.Semantics.DataProps

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_simpProof
open HOL
open dataLang (Skip prog)
open dataProps (get_code_labels)
open dataSem (evaluate state v)
open data_simp (pSeq simp)
open semanticPrimitives (result)

/- HOL4: ∀c s. evaluate (Seq c Skip,s) = evaluate (c,s) -/
theorem evaluate_Seq_Skip {β α : Type} (c : prog) (s : state α β) :
    evaluate (dataLang.Seq c Skip, s) = evaluate (c, s) := by
  rw [(@dataSem.evaluateEqs α β).2.2.2.2.2.2.2.1]
  rcases evaluate (c, s) with ⟨_ | r, t⟩ <;> simp [dataSem.evaluateEqs]

/- HOL4: evaluate (pSeq c1 c2,s) = evaluate (Seq c1 c2,s) -/
theorem evaluate_pSeq {β α : Type} (c1 : prog) (c2 : prog) (s : state α β) :
    evaluate (pSeq c1 c2, s) = evaluate (dataLang.Seq c1 c2, s) := by
  cases c2 <;> first | rfl | exact (evaluate_Seq_Skip c1 s).symm

/- HOL4: (λ(res,s1). if res = NONE then evaluate (Skip,s1) else (res,s1)) x = x -/
theorem lam_skip_id {β α : Type} (x : Option (result (List v) v) × state α β) :
    (let (res, s1) := x;
      if res = none then evaluate (Skip, s1) else (res, s1)) =
      x := by
  rcases x with ⟨_ | r, t⟩ <;> simp [dataSem.evaluateEqs]

/- HOL4: ∀c1 s c2. evaluate (simp c1 c2,s) = evaluate (Seq c1 c2,s) -/
theorem evaluate_simp {β α : Type} (c1 : prog) (s : state α β) (c2 : prog) :
    evaluate (simp c1 c2, s) = evaluate (dataLang.Seq c1 c2, s) := by
  have seq := (@dataSem.evaluateEqs α β).2.2.2.2.2.2.2.1
  induction c1, c2 using data_simp.simp.induct generalizing s with
  | case1 => simp [data_simp.simp, dataSem.evaluateEqs]
  | case2 | case3 =>
    rw [data_simp.simp, seq]
    simp only [dataSem.evaluateEqs]
    (repeat' split) <;> simp_all
  | case4 a b c hb ha =>
    rw [data_simp.simp, ha, seq, seq, seq]
    rcases evaluate (a, s) with ⟨_ | r, t⟩ <;> simp [hb, seq]
  | case5 n a b c ha hb =>
    rw [data_simp.simp, evaluate_pSeq, seq, seq]
    have h : evaluate (dataLang.If n (simp a Skip) (simp b Skip), s) =
        evaluate (dataLang.If n a b, s) := by
      simp only [dataSem.evaluateEqs.2.2.2.2.2.2.2.2.1, ha, hb, evaluate_Seq_Skip]
    rw [h]
  | case6 ret dest args n handler c ih =>
    rw [data_simp.simp, evaluate_pSeq, seq, seq]
    have h : evaluate (dataLang.Call ret dest args (some (n, simp handler Skip)), s) =
        evaluate (dataLang.Call ret dest args (some (n, handler)), s) := by
      simp only [dataSem.evaluateEqs.2.2.2.2.2.2.2.2.2.2, IS_SOME, reduceCtorEq,
        if_false, ih, evaluate_Seq_Skip]
    rw [h]
  | case7 a b h1 h2 h3 h4 h5 h6 =>
    rw [data_simp.simp.eq_7 _ _ h1 h2 h3 h4 h5 h6, evaluate_pSeq]

/- HOL4: ∀c s. evaluate (simp c Skip,s) = evaluate (c,s) -/
theorem simp_correct {α β : Type} (c : prog) (s : state α β) : evaluate (simp c Skip, s) = evaluate (c, s) := by
  rw [evaluate_simp, evaluate_Seq_Skip]

/- HOL4: ∀x y. get_code_labels (simp x y) ⊆ get_code_labels x ∪ get_code_labels y -/
theorem get_code_labels_simp (x : prog) (y : prog) :
    SUBSET (get_code_labels (simp x y)) (UNION (get_code_labels x) (get_code_labels y)) := by
  have p (a b : prog) : get_code_labels (pSeq a b) = UNION (get_code_labels a) (get_code_labels b) := by
    cases b <;> try rfl
    funext x
    simp [pSeq, get_code_labels, UNION, EMPTY]
  induction x, y using data_simp.simp.induct with
  | case7 a b h1 h2 h3 h4 h5 h6 =>
    rw [data_simp.simp.eq_7 _ _ h1 h2 h3 h4 h5 h6, p]
    exact fun _ h => h
  | _ =>
    simp only [data_simp.simp, p, get_code_labels, SUBSET, UNION, EMPTY] at *
    grind

end data_simpProof
