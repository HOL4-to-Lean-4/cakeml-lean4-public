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


theorem mapCopy (f : dataSem.v → bvlSem.v) (xs : List dataSem.v) (i n : Int) :
    copy_array (xs.map f, i) n none = (copy_array (xs,i) n none).map (List.map f) := by
  simp only [copy_array, TAKE, DROP, LENGTH, List.length_map]
  split <;> simp [List.map_take, List.map_drop]

theorem mapCopyInto (f : dataSem.v → bvlSem.v) (xs ys : List dataSem.v) (i n k : Int) :
    copy_array (xs.map f, i) n (some (ys.map f, k)) =
      (copy_array (xs,i) n (some (ys,k))).map (List.map f) := by
  simp only [copy_array, TAKE, DROP, LENGTH, List.length_map]
  split
  · rfl
  · split <;> simp [List.map_take, List.map_drop]

theorem mCopyByte (h : Rel f r t) : Sim f r t (.MemOp (.CopyByte True)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), z⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  rcases z with _ | ⟨(i | _ | _ | _ | _), z⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  rcases z with _ | ⟨(j | _ | _ | _ | _), z⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨c, q⟩), z⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  all_goals try
    rcases z with _ | ⟨(k | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  · simp only [bvlSem.do_app, proj, fresh h, if_true] at hu
    rw [refs h] at hu
    cases hp : lookup p t.refs with
    | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
    | some a =>
      cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
      rename_i flag ws
      cases hc : copy_array (ws, i) j none with
      | none => simp [hc] at hu
      | some ds =>
        simp only [hc] at hu
        cases hu
        refine ⟨_, _, ?_, (ptr _ _).symm, upd h _ (.ByteArray True ds)⟩
        simp [dataSem.do_app_aux, hp, hc]
  · simp [bvlSem.do_app, bvlSem.Error] at hu

theorem mCopyWord (h : Rel f r t) (flag : Prop) : Sim f r t (.MemOp (.CopyWord flag)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | ⟨ts, tag, xs⟩ | _ | ⟨b, p⟩), z⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  all_goals
    rcases z with _ | ⟨(i | _ | _ | _ | _), z⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  all_goals
    rcases z with _ | ⟨(j | _ | _ | _ | _), z⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  all_goals
    rcases z with _ | ⟨(_ | _ | _ | _ | ⟨c, q⟩), z⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  all_goals try
    rcases z with _ | ⟨(k | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  · by_cases hf : flag <;> simp only [bvlSem.do_app, proj, hf, if_true, if_false,
      bvlSem.Error, reduceCtorEq] at hu
    rw [mapCopy] at hu
    cases hc : copy_array (xs, i) j none with
    | none => simp [hc] at hu
    | some ds =>
      simp only [hc, Option.map_some] at hu
      cases hu
      simp only [dataSem.do_app_aux, if_pos hf, hc, dataSem.with_fresh_ts]
      split
      · subst ds
        exact ⟨_, _, rfl, (block _ _ _).symm, h⟩
      · cases t.tstamps <;> exact ⟨_, _, rfl, (block _ _ _).symm, h⟩
  · by_cases hf : flag <;> simp only [bvlSem.do_app, proj, hf, if_true, if_false,
      bvlSem.Error, reduceCtorEq] at hu
    rw [refs h q] at hu
    cases hq : lookup q t.refs with
    | none => simp [hq, OPTION_MAP, bvlSem.Error] at hu
    | some a =>
      cases a <;> simp only [hq, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
      rename_i ys
      rw [mapCopyInto] at hu
      cases hc : copy_array (xs, i) j (some (ys, k)) with
      | none => simp [hc] at hu
      | some ds =>
        simp only [hc, Option.map_some] at hu
        cases hu
        refine ⟨_, _, ?_, Laws.unit.symm, upd h q (.ValueArray ds)⟩
        simp only [dataSem.do_app_aux, if_neg hf, hq, hc]
  · by_cases hf : flag <;> simp only [bvlSem.do_app, proj, hf, if_true, if_false,
      bvlSem.Error, reduceCtorEq] at hu
    rw [refs h] at hu
    cases hp : lookup p t.refs with
    | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
    | some a =>
      cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
      rename_i a xs
      rw [mapCopy] at hu
      cases hc : copy_array (xs, i) j none with
      | none => simp [hc] at hu
      | some ds =>
        simp only [hc, Option.map_some] at hu
        cases hu
        simp only [dataSem.do_app_aux, if_pos hf, hp, hc, dataSem.with_fresh_ts]
        split
        · subst ds
          exact ⟨_, _, rfl, (block _ _ _).symm, h⟩
        · cases t.tstamps <;> exact ⟨_, _, rfl, (block _ _ _).symm, h⟩
  · by_cases hf : flag <;> simp only [bvlSem.do_app, proj, hf, if_true, if_false,
      bvlSem.Error, reduceCtorEq] at hu
    rw [refs h] at hu
    cases hp : lookup p t.refs with
    | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
    | some a =>
      cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
      rename_i a xs
      rw [refs h q] at hu
      cases hq : lookup q t.refs with
      | none => simp [hq, OPTION_MAP, bvlSem.Error] at hu
      | some a =>
        cases a <;> simp only [hq, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
        rename_i ys
        rw [mapCopyInto] at hu
        cases hc : copy_array (xs, i) j (some (ys, k)) with
        | none => simp [hc] at hu
        | some ds =>
          simp only [hc, Option.map_some] at hu
          cases hu
          refine ⟨_, _, ?_, Laws.unit.symm, upd h q (.ValueArray ds)⟩
          simp only [dataSem.do_app_aux, if_neg hf, hp, hq, hc]

end Aux.M17PartZ
