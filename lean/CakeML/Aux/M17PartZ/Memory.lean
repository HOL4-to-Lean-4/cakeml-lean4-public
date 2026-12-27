import CakeML.Aux.M17PartZ.Basic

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

theorem via {op : closLang.op} {z : List bvlSem.v} {res : bvlSem.v} {s : bviSem.state α β}
    (e : bviSem.do_app op z r = Rval (res, s)) (hn : op ≠ .Install)
    (ha : bviSem.do_app_aux op z r = some none) :
    ∃ u, bvlSem.do_app op z (bviSem.bvi_to_bvl r) = Rval (res, u) ∧ s = bviSem.bvl_to_bvi u r := by
  rw [bviSem.do_app, if_neg hn, ha] at e
  cases he : bvlSem.do_app op z (bviSem.bvi_to_bvl r) with
  | Rerr er => cases er <;> simp [he] at e
  | Rval p =>
    obtain ⟨v,u⟩ := p
    simp [he] at e
    exact ⟨u, by rw [← e.1], e.2.symm⟩

theorem proj (r : bviSem.state α β) : (bviSem.bvi_to_bvl r).refs = r.refs := rfl

theorem numNat {i : Int} (hi : 0 ≤ i) : Num i = i.toNat := by
  have hx : i = (Num i : Int) := by
    unfold Num
    have h := Classical.epsilon_spec (p := fun n : Nat => if 0 ≤ i then i = (n : Int) else i = -(n : Int))
      ⟨i.toNat, by simp [hi]; omega⟩
    simpa only [if_pos hi] using h
  omega

theorem fresh (h : Rel f r t) :
    (LEAST fun p => ¬ p ∈ FDOM r.refs) = LEAST fun p => ¬ IN p (domain t.refs) :=
  Laws.least _ _ h.2.2.2.2.2.1

theorem mLength (h : Rel f r t) : Sim f r t (.MemOp .Length) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), (_ | ⟨_, _⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [refs h] at hu
  cases hp : lookup p t.refs with
  | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
  | some a =>
    cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
    cases hu
    refine ⟨t, _, ?_, (num _).symm, h⟩
    simp [dataSem.do_app_aux, hp, int_of_num, LENGTH]

theorem mLengthByte (h : Rel f r t) : Sim f r t (.MemOp .LengthByte) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), (_ | ⟨_, _⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [refs h] at hu
  cases hp : lookup p t.refs with
  | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
  | some a =>
    cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
    cases hu
    refine ⟨t, _, ?_, (num _).symm, h⟩
    simp [dataSem.do_app_aux, hp, int_of_num, LENGTH]

theorem mBoundsCheckArray (h : Rel f r t) : Sim f r t (.MemOp .BoundsCheckArray) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), (_ | ⟨(i | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [refs h] at hu
  cases hp : lookup p t.refs with
  | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
  | some a =>
    cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
    cases hu
    refine ⟨t, _, ?_, (Laws.bool _).symm, h⟩
    simp [dataSem.do_app_aux, hp, int_of_num, LENGTH]

theorem mBoundsCheckBit (h : Rel f r t) : Sim f r t (.MemOp .BoundsCheckBit) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), (_ | ⟨(i | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [refs h] at hu
  cases hp : lookup p t.refs with
  | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
  | some a =>
    cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
    cases hu
    refine ⟨t, _, ?_, (Laws.bool _).symm, h⟩
    simp [dataSem.do_app_aux, hp, int_of_num, LENGTH]

theorem mBoundsCheckByte (h : Rel f r t) (loose : Prop) : Sim f r t (.MemOp (.BoundsCheckByte loose)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), (_ | ⟨(i | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [refs h] at hu
  cases hp : lookup p t.refs with
  | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
  | some a =>
    cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
    cases hu
    refine ⟨t, _, ?_, (Laws.bool _).symm, h⟩
    by_cases hl : loose <;> simp [dataSem.do_app_aux, hp, hl, int_of_num, LENGTH]

theorem mDerefByte (h : Rel f r t) : Sim f r t (.MemOp .DerefByte) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), (_ | ⟨(i | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [refs h] at hu
  cases hp : lookup p t.refs with
  | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
  | some a =>
    cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
    split at hu <;> try contradiction
    rename_i hc
    cases hu
    refine ⟨t, _, ?_, (num _).symm, h⟩
    simp [dataSem.do_app_aux, hp, int_of_num, LENGTH, hc]

theorem mDerefBit (h : Rel f r t) : Sim f r t (.MemOp .DerefBit) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), (_ | ⟨(i | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [refs h] at hu
  cases hp : lookup p t.refs with
  | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
  | some a =>
    cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
    split at hu <;> try contradiction
    rename_i hc
    cases hu
    refine ⟨t, _, ?_, (Laws.bool _).symm, h⟩
    simp [dataSem.do_app_aux, hp, int_of_num, LENGTH, hc]
    rfl

theorem mScanByte (h : Rel f r t) (loose : Prop) : Sim f r t (.MemOp (.ScanByte loose)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(i | _ | _ | _ | _), z⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  rcases z with _ | ⟨(j | _ | _ | _ | _), z⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  rcases z with _ | ⟨(k | _ | _ | _ | _), z⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), (_ | ⟨_, _⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [refs h] at hu
  cases hp : lookup p t.refs with
  | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
  | some a =>
    cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
    split at hu <;> try contradiction
    rename_i hc
    cases hu
    refine ⟨t, _, ?_, (num _).symm, h⟩
    simp [dataSem.do_app_aux, hp, int_of_num, LENGTH, hc, eq_iff_iff]

theorem mUpdateByte (h : Rel f r t) : Sim f r t (.MemOp .UpdateByte) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), z⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  rcases z with _ | ⟨(i | _ | _ | _ | _), z⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  rcases z with _ | ⟨(j | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [refs h] at hu
  cases hp : lookup p t.refs with
  | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
  | some a =>
    cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
    split at hu <;> try contradiction
    rename_i flag bs hc
    cases hu
    refine ⟨_, _, ?_, Laws.unit.symm, upd h p (.ByteArray flag (LUPDATE (i2w j) (Num i) bs))⟩
    simp [dataSem.do_app_aux, hp, int_of_num, LENGTH, hc]

theorem mUpdate (h : Rel f r t) : Sim f r t (.MemOp .Update) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), (_ | ⟨(i | _ | _ | _ | _), (_ | ⟨x, (_ | ⟨_, _⟩)⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [refs h] at hu
  cases hp : lookup p t.refs with
  | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
  | some a =>
    cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
    split at hu <;> try contradiction
    rename_i xs hc
    rw [updateMap] at hu
    cases hu
    refine ⟨_, _, ?_, Laws.unit.symm, upd h p (.ValueArray (LUPDATE x (Num i) xs))⟩
    simp [dataSem.do_app_aux, hp, int_of_num, LENGTH, hc]


end Aux.M17PartZ
