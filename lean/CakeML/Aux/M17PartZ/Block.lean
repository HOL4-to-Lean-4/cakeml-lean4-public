import CakeML.Aux.M17PartZ.Global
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


theorem bLengthBlock (h : Rel f r t) : Sim f r t (.BlockOp .LengthBlock) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | ⟨ts, tag, xs⟩ | _ | _), (_ | ⟨_, _⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, LENGTH, List.length_map] at hu
  cases hu
  exact ⟨_, _, rfl, (num _).symm, h⟩

theorem bTagLenEq (h : Rel f r t) (n l : Nat) : Sim f r t (.BlockOp (.TagLenEq n l)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | ⟨ts, tag, xs⟩ | _ | _), (_ | ⟨_, _⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, LENGTH, List.length_map] at hu
  cases hu
  exact ⟨_, _, rfl, (Laws.bool _).symm, h⟩

theorem bTagEq (h : Rel f r t) (n : Nat) : Sim f r t (.BlockOp (.TagEq n)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | ⟨ts, tag, xs⟩ | _ | _), (_ | ⟨_, _⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, LENGTH, List.length_map] at hu
  cases hu
  exact ⟨_, _, rfl, (Laws.bool _).symm, h⟩

theorem bLenEq (h : Rel f r t) (n : Nat) : Sim f r t (.BlockOp (.LenEq n)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | ⟨ts, tag, xs⟩ | _ | _), (_ | ⟨_, _⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, LENGTH, List.length_map] at hu
  cases hu
  exact ⟨_, _, rfl, (Laws.bool _).symm, h⟩

theorem bBoundsCheckBlock (h : Rel f r t) : Sim f r t (.BlockOp .BoundsCheckBlock) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | ⟨ts, tag, xs⟩ | _ | _), (_ | ⟨(i | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, LENGTH, List.length_map] at hu
  cases hu
  exact ⟨_, _, rfl, (Laws.bool _).symm, h⟩

theorem bConstant (h : Rel f r t) (k : closLang.const) : Sim f r t (.BlockOp (.Constant k)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')

theorem bCons (h : Rel f r t) (n : Nat) : Sim f r t (.BlockOp (.Cons n)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  simp only [bvlSem.do_app] at hu
  cases hu
  simp only [dataSem.do_app_aux, dataSem.with_fresh_ts]
  split
  · subst z
    exact ⟨_, _, rfl, (block _ _ _).symm, h⟩
  · cases t.tstamps <;> exact ⟨_, _, rfl, (block _ _ _).symm, h⟩

theorem bConsExtend (h : Rel f r t) (n : Nat) : Sim f r t (.BlockOp (.ConsExtend n)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | ⟨ts, tag, xs⟩ | _ | _), z⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  rcases z with _ | ⟨(i | _ | _ | _ | _), z⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  rcases z with _ | ⟨(j | _ | _ | _ | _), z⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  rcases z with _ | ⟨(k | _ | _ | _ | _), ys⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, LENGTH, List.length_map] at hu
  split at hu <;> try contradiction
  rename_i hc
  cases hu
  simp only [dataSem.do_app_aux, int_of_num, LENGTH]
  split
  · rename_i he
    exact (hc he).elim
  unfold dataSem.with_fresh_ts
  cases t.tstamps <;>
    refine ⟨_, _, rfl, ?_, h⟩ <;>
    simp [block, APPEND, TAKE, DROP, List.map_take, List.map_drop]

theorem numInv {x : dataSem.v} {i : Int} (he : f x = .Number i) : x = .Number i := by
  cases x <;> simp [num, Laws.word, block, ptr, code] at he
  rw [he]

theorem bFromList (h : Rel f r t) (n : Nat) : Sim f r t (.BlockOp (.FromList n)) := by
  intro z res s e
  rcases z with _ | ⟨x, _ | ⟨y, _ | ⟨_,_⟩⟩⟩ <;>
    simp [bviSem.do_app, bviSem.do_app_aux] at e
  rw [listEq f y] at e
  cases hy : dataSem.v_to_list y with
  | none => simp [hy] at e
  | some ys =>
    by_cases hx : f x = .Number (ys.length : Int) <;> simp only [hy, Option.map_some,
      List.length_map, hx, if_true, if_false, ↓reduceIte, reduceCtorEq] at e
    cases e
    have hx' := numInv hx
    subst x
    cases ys <;> simp only [dataSem.do_app_aux, hy, int_of_num, LENGTH, dataSem.with_fresh_ts,
      List.length_nil, ↓reduceIte]
    · exact ⟨_, _, rfl, (block (f := f) 0 n []).symm, h⟩
    · cases t.tstamps <;> exact ⟨_, _, rfl, (block _ _ _).symm, h⟩

theorem bListAppend [Facts f] (h : Rel f r t) : Sim f r t (.BlockOp .ListAppend) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨x, (_ | ⟨y, (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, listEq] at hu
  cases hx : dataSem.v_to_list x with
  | none => simp [hx, bvlSem.Error] at hu
  | some xs =>
    cases hy : dataSem.v_to_list y with
    | none => simp [hx, hy, bvlSem.Error] at hu
    | some ys =>
      simp only [hx, hy, Option.map_some] at hu
      cases hu
      simp only [dataSem.do_app_aux, hx, hy, dataSem.with_fresh_ts]
      cases t.tstamps <;> refine ⟨_, _, rfl, ?_, h⟩ <;>
        rw [Facts.append (f := f) xs ys y _ hy, List.map_append]

end Aux.M17PartZ
