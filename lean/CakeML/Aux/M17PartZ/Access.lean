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

theorem mEl (h : Rel f r t) : Sim f r t (.MemOp .El) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | ⟨ts, tag, xs⟩ | _ | ⟨b, p⟩), (_ | ⟨(i | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  · simp only [bvlSem.do_app, LENGTH, List.length_map] at hu
    split at hu <;> try contradiction
    rename_i hi
    cases hu
    refine ⟨_, _, ?_, getMap xs (Num i) hi.2, h⟩
    simp [dataSem.do_app_aux, int_of_num, LENGTH, hi]
  · simp only [bvlSem.do_app, proj] at hu
    rw [refs h] at hu
    cases hp : lookup p t.refs with
    | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
    | some a =>
      cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
      rename_i ys
      split at hu <;> try contradiction
      rename_i hi
      cases hu
      have hlt : Num i < ys.length := by rw [numNat hi.1]; omega
      refine ⟨_, _, ?_, getMap ys (Num i) hlt, h⟩
      simp [dataSem.do_app_aux, hp, int_of_num, LENGTH, hi]

theorem bElemAt (h : Rel f r t) (i : Nat) : Sim f r t (.BlockOp (.ElemAt i)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | ⟨ts, tag, xs⟩ | _ | ⟨b, p⟩), (_ | ⟨_, _⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  · simp only [bvlSem.do_app, LENGTH, List.length_map] at hu
    split at hu <;> try contradiction
    rename_i hi
    cases hu
    refine ⟨_, _, ?_, getMap xs i hi, h⟩
    simp [dataSem.do_app_aux, int_of_num, LENGTH, hi]
  · simp only [bvlSem.do_app, proj] at hu
    rw [refs h] at hu
    cases hp : lookup p t.refs with
    | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
    | some a =>
      cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
      rename_i ys
      split at hu <;> try contradiction
      rename_i hi
      cases hu
      refine ⟨_, _, ?_, getMap ys i hi, h⟩
      simp [dataSem.do_app_aux, hp, int_of_num, LENGTH, hi]

theorem mStringCmp (h : Rel f r t) (flag : Prop) (cmp : ast.opb) :
    Sim f r t (.MemOp (.StringCmp flag cmp)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), (_ | ⟨(_ | _ | _ | _ | ⟨c, q⟩), (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [refs h p] at hu
  cases hp : lookup p t.refs with
  | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
  | some a =>
    cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
    rename_i fl bs
    rw [refs h q] at hu
    cases hq : lookup q t.refs with
    | none => simp [hq, OPTION_MAP, bvlSem.Error] at hu
    | some a =>
      cases a <;> simp only [hq, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
      rename_i flag' ds
      cases hu
      refine ⟨_, _, ?_, (Laws.bool _).symm, h⟩
      simp only [dataSem.do_app_aux, hp, hq] <;> rfl

theorem mXorByte (h : Rel f r t) : Sim f r t (.MemOp .XorByte) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), (_ | ⟨(_ | _ | _ | _ | ⟨c, q⟩), (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [refs h q] at hu
  cases hq : lookup q t.refs with
  | none => simp [hq, OPTION_MAP, bvlSem.Error] at hu
  | some a =>
    cases a <;> simp only [hq, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
    rename_i flag bs
    rw [refs h p] at hu
    cases hp : lookup p t.refs with
    | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
    | some a =>
      cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
      rename_i flag' ds
      cases hx : xor_bytes bs ds with
      | none => simp [hx] at hu
      | some xs =>
        simp only [hx] at hu
        cases hu
        refine ⟨_, _, ?_, Laws.unit.symm, upd h p (.ByteArray flag' xs)⟩
        simp only [dataSem.do_app_aux, hp, hq, hx]

theorem ffiCall (h : Rel f r t) (n : mlstring.mlstring) : Sim f r t (.FFI n) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), (_ | ⟨(_ | _ | _ | _ | ⟨c, q⟩), (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [refs h p] at hu
  cases hp : lookup p t.refs with
  | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
  | some a =>
    cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
    rename_i flag bs
    rw [refs h q] at hu
    cases hq : lookup q t.refs with
    | none => simp [hq, OPTION_MAP, bvlSem.Error] at hu
    | some a =>
      cases a <;> simp only [hq, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
      rename_i flag' ds
      split at hu <;> try contradiction
      rename_i hc
      have hb : flag := Classical.byContradiction fun hn => hc (.inl hn)
      have hd : ¬flag' := fun hn => hc (.inr hn)
      have hf : (bviSem.bvi_to_bvl r).ffi = t.ffi := h.2.2.2.2.2.2.1
      rw [hf] at hu
      cases ha : ffi.call_FFI t.ffi (.ExtCall n) bs ds with
      | FFI_final _ => simp [ha] at hu
      | FFI_return ff ys =>
        simp only [ha] at hu
        cases hu
        refine ⟨{t with refs := sptree.insert q (.ByteArray False ys) t.refs, ffi := ff},
          _, ?_, Laws.unit.symm, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
          (upd h q (.ByteArray False ys)).2.2.2.2.2.1, rfl, h.2.2.2.2.2.2.2⟩
        simp only [dataSem.do_app_aux, hp, hq, if_pos hb, if_neg hd, ha]

theorem bad (h : Rel f r t) (m : ast.thunk_mode) (x : dataSem.v) :
    bvlSem.bad_thunk_update m (f x) r.refs = dataSem.bad_thunk_update m x t.refs := by
  cases x with
  | RefPtr b p =>
    simp only [ptr, bvlSem.bad_thunk_update, dataSem.bad_thunk_update, bvlSem.dest_thunk,
      dataSem.dest_thunk]
    rw [refs h p]
    cases hp : lookup p t.refs with
    | none => simp [OPTION_MAP]
    | some v =>
      cases v <;> simp [conv, OPTION_MAP]
      rename_i mode _
      cases mode <;> by_cases hb : b <;> simp [hb]
  | _ => simp [bvlSem.bad_thunk_update, dataSem.bad_thunk_update, bvlSem.dest_thunk,
      dataSem.dest_thunk, num, Laws.word, block, code]

theorem allocThunk (h : Rel f r t) (m : ast.thunk_mode) : Sim f r t (.ThunkOp (.AllocThunk m)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨x, (_ | ⟨_, _⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj, fresh h, bad h] at hu
  split at hu <;> try contradiction
  rename_i hc
  cases hu
  refine ⟨_, _, ?_, (ptr _ _).symm, upd h _ (.Thunk m x)⟩
  simp only [dataSem.do_app_aux, if_neg hc]

theorem updateThunk (h : Rel f r t) (m : ast.thunk_mode) : Sim f r t (.ThunkOp (.UpdateThunk m)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), (_ | ⟨x, (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj, bad h] at hu
  split at hu <;> try contradiction
  rename_i hb
  split at hu <;> try contradiction
  rename_i hc
  rw [refs h] at hu
  cases hp : lookup p t.refs with
  | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
  | some a =>
    cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
    rename_i mode _
    cases mode <;> simp only [reduceCtorEq] at hu
    cases hu
    refine ⟨_, _, ?_, Laws.unit.symm, upd h p (.Thunk m x)⟩
    simp only [dataSem.do_app_aux, if_neg hb, if_neg hc, hp]

end Aux.M17PartZ
