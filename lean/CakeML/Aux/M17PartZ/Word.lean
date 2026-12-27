import CakeML.Aux.M17PartZ.Memory

noncomputable section
namespace Aux.M17PartZ
open HOL Classical sptree semanticPrimitives

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {α β : Type} {f : dataSem.v → bvlSem.v} [Laws f]
  {r : bviSem.state α β} {t : dataSem.state α β}

open Laws


theorem pairPred (i j : Int) :
    (fun (w₁, w₂) => i = (w2n (w₁ : word8) : Int) ∧ j = (w2n (w₂ : word8) : Int)) =
      (fun p : word8 × word8 => i = (w2n p.1 : Int) ∧ j = (w2n p.2 : Int)) := by
  funext p
  cases p
  rfl

theorem wordFrom (h : Rel f r t) (flag : Prop) :
    Sim f r t (.WordOp (.WordFromWord flag)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(i | w | _ | _ | _), (_ | ⟨_, _⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  · by_cases hf : flag <;> simp [bvlSem.do_app, bvlSem.do_word_app, hf, bvlSem.Error] at hu
    cases ha : option_some (fun w : word8 => i = (w2n w : Int)) with
    | none => simp [ha] at hu
    | some w =>
      simp only [ha] at hu
      cases hu
      refine ⟨_, _, ?_, (Laws.word _).symm, h⟩
      simp only [dataSem.do_app_aux, dataSem.do_word_app, int_of_num, if_neg hf, ha]
  · by_cases hf : flag <;> simp [bvlSem.do_app, bvlSem.do_word_app, hf, bvlSem.Error] at hu
    rcases hu with ⟨rfl, rfl⟩
    refine ⟨_, _, ?_, (num _).symm, h⟩
    simp [dataSem.do_app_aux, dataSem.do_word_app, hf]

theorem wordTest (h : Rel f r t) (a : ast.test)
    (h₁ : a ≠ .Compare .Gt) (h₂ : a ≠ .Compare .Geq) : Sim f r t (.WordOp (.WordTest .W8 a)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(i | _ | _ | _ | _), (_ | ⟨(j | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  by_cases hi : 0 ≤ i ∧ i < 256 ∧ 0 ≤ j ∧ j < 256 <;>
    simp only [bvlSem.do_app, bvlSem.do_word_app, hi, if_true, if_false, bvlSem.Error, reduceCtorEq] at hu
  rcases a with _ | (_ | _ | _ | _) | cmp <;> try contradiction
  all_goals
    cases hu
    refine ⟨_, _, ?_, (Laws.bool _).symm, h⟩
    simp [dataSem.do_app_aux, dataSem.do_word_app, int_of_num, hi, int_cmp]

theorem words (h : Rel f r t) (op : closLang.word_op)
    (h₁ : op ≠ .WordTest .W8 (.Compare .Gt)) (h₂ : op ≠ .WordTest .W8 (.Compare .Geq)) :
    Sim f r t (.WordOp op) := by
  match op with
  | .WordTest .W8 a => exact wordTest h a (fun h => h₁ (by rw [h])) (fun h => h₂ (by rw [h]))
  | .WordTest .W64 a =>
    intro z res s e
    obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
    exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  | .WordFromWord b => exact wordFrom h b
  | .WordOpw .W8 _ | .WordShiftVar .W8 _ =>
    intro z res s e
    obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
    rcases z with _ | ⟨(i | _ | _ | _ | _), (_ | ⟨(j | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩)⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
    cases ha : option_some (fun p : word8 × word8 => i = (w2n p.1 : Int) ∧ j = (w2n p.2 : Int)) with
    | none => simp [bvlSem.do_app, bvlSem.do_word_app, ha, bvlSem.Error] at hu
    | some w =>
      obtain ⟨w₁,w₂⟩ := w
      simp only [bvlSem.do_app, bvlSem.do_word_app, ha] at hu
      cases hu
      refine ⟨_, _, ?_, (num _).symm, h⟩
      simp only [dataSem.do_app_aux, dataSem.do_word_app, int_of_num, pairPred, ha]
  | .WordShift .W8 _ _ =>
    intro z res s e
    obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
    rcases z with _ | ⟨(i | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
    cases ha : option_some (fun w : word8 => i = (w2n w : Int)) with
    | none => simp [bvlSem.do_app, bvlSem.do_word_app, ha, bvlSem.Error] at hu
    | some w =>
      simp only [bvlSem.do_app, bvlSem.do_word_app, ha] at hu
      cases hu
      refine ⟨_, _, ?_, (num _).symm, h⟩
      simp only [dataSem.do_app_aux, dataSem.do_word_app, int_of_num, ha]
  | .WordOpw .W64 _ | .WordShiftVar .W64 _ | .FP_bop _ =>
    intro z res s e
    obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
    rcases z with _ | ⟨(_ | w | _ | _ | _), (_ | ⟨(_ | w' | _ | _ | _), (_ | ⟨_, _⟩)⟩)⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
    simp only [bvlSem.do_app, bvlSem.do_word_app] at hu
    cases hu
    exact ⟨_, _, rfl, (Laws.word _).symm, h⟩
  | .WordShift .W64 _ _ | .FP_uop _ =>
    intro z res s e
    obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
    rcases z with _ | ⟨(_ | w | _ | _ | _), (_ | ⟨_, _⟩)⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
    simp only [bvlSem.do_app, bvlSem.do_word_app] at hu
    cases hu
    exact ⟨_, _, rfl, (Laws.word _).symm, h⟩
  | .FP_top _ =>
    intro z res s e
    obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
    rcases z with _ | ⟨(_ | w | _ | _ | _), z⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
    rcases z with _ | ⟨(_ | w' | _ | _ | _), z⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
    rcases z with _ | ⟨(_ | w'' | _ | _ | _), (_ | ⟨_, _⟩)⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
    simp only [bvlSem.do_app, bvlSem.do_word_app] at hu
    cases hu
    exact ⟨_, _, rfl, (Laws.word _).symm, h⟩
  | .FP_cmp _ =>
    intro z res s e
    obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
    rcases z with _ | ⟨(_ | w | _ | _ | _), (_ | ⟨(_ | w' | _ | _ | _), (_ | ⟨_, _⟩)⟩)⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
    simp only [bvlSem.do_app, bvlSem.do_word_app] at hu
    cases hu
    exact ⟨_, _, rfl, (Laws.bool _).symm, h⟩
  | .WordFromInt =>
    intro z res s e
    obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
    rcases z with _ | ⟨(i | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
    simp only [bvlSem.do_app, bvlSem.do_word_app] at hu
    cases hu
    exact ⟨_, _, rfl, (Laws.word _).symm, h⟩
  | .WordToInt =>
    intro z res s e
    obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
    rcases z with _ | ⟨(_ | w | _ | _ | _), (_ | ⟨_, _⟩)⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
    simp only [bvlSem.do_app, bvlSem.do_word_app] at hu
    cases hu
    exact ⟨_, _, rfl, (num _).symm, h⟩

end Aux.M17PartZ
