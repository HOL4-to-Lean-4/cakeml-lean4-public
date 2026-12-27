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


theorem bEqual [Facts f] (h : Rel f r t) : Sim f r t (.BlockOp .Equal) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨x, (_ | ⟨y, (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [Facts.cmp _ _ _ _ h.2.2.2.2.2.1] at hu
  cases hc : dataSem.do_cmp t.refs x y <;> simp only [hc, bvlSem.Error, reduceCtorEq] at hu
  cases hu
  refine ⟨_, _, ?_, (Laws.bool _).symm, h⟩
  simp only [dataSem.do_app_aux, hc] <;> rfl

theorem bPolyCompare [Facts f] (h : Rel f r t) : Sim f r t (.BlockOp .PolyCompare) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨x, (_ | ⟨y, (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [Facts.cmp _ _ _ _ h.2.2.2.2.2.1] at hu
  cases hc : dataSem.do_cmp t.refs x y <;> simp only [hc, bvlSem.Error, reduceCtorEq] at hu
  cases hu
  refine ⟨_, _, ?_, (num _).symm, h⟩
  simp only [dataSem.do_app_aux, hc] <;> rfl

theorem bPtrEqual [Facts f] (h : Rel f r t) : Sim f r t (.BlockOp .PtrEqual) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨x, (_ | ⟨y, (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [Facts.cmp _ _ _ _ h.2.2.2.2.2.1] at hu
  cases hc : dataSem.do_cmp t.refs x y <;> simp only [hc, bvlSem.Error, reduceCtorEq] at hu
  have ho : (bviSem.bvi_to_bvl r).ptr_eq_oracle = t.ptr_eq_oracle := h.2.2.2.2.2.2.2.2.symm
  rw [ho] at hu
  cases hu
  refine ⟨{t with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (t.ptr_eq_oracle 0)) t.ptr_eq_oracle},
    _, ?_, (Laws.bool _).symm, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, rfl⟩
  simp only [dataSem.do_app_aux, hc] <;> rfl


theorem boolValues {v : bvlSem.v} (h : ¬(v ≠ bvlSem.Boolv True ∧ v ≠ bvlSem.Boolv False)) :
    ∃ b, v = bvlSem.Boolv b := by
  by_cases hv : v = bvlSem.Boolv True
  · exact ⟨_, hv⟩
  · exact ⟨False, Classical.byContradiction fun hn => h ⟨hv, hn⟩⟩

theorem boolEq (a b : Prop) : (bvlSem.Boolv a = bvlSem.Boolv b) = (a = b) := by
  by_cases ha : a <;> by_cases hb : b <;>
    simp [bvlSem.Boolv, backend_common.bool_to_tag, backend_common.true_tag, backend_common.false_tag, ha, hb]

theorem bBoolTest [Facts f] (h : Rel f r t) (test : ast.test) :
    Sim f r t (.BlockOp (.BoolTest test)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨x, (_ | ⟨y, (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app] at hu
  split at hu <;> try contradiction
  rename_i hx
  split at hu <;> try contradiction
  rename_i hy
  obtain ⟨a, ha⟩ := boolValues hx
  obtain ⟨d, hd⟩ := boolValues hy
  rw [ha, hd, boolEq] at hu
  cases hu
  refine ⟨_, _, ?_, (Laws.bool _).symm, h⟩
  simp only [dataSem.do_app_aux, Facts.dest x a ha, Facts.dest y d hd]

theorem bBoolNot [Facts f] (h : Rel f r t) : Sim f r t (.BlockOp .BoolNot) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨x, (_ | ⟨_, _⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app] at hu
  split at hu
  · rename_i hx
    cases hu
    refine ⟨_, _, ?_, (Laws.bool _).symm, h⟩
    simp [dataSem.do_app_aux, Facts.dest x True hx]
  · split at hu <;> try contradiction
    rename_i hx
    cases hu
    refine ⟨_, _, ?_, (Laws.bool _).symm, h⟩
    simp [dataSem.do_app_aux, Facts.dest x False hx]

theorem bEqualConst (h : Rel f r t) (c : closLang.const_part) :
    Sim f r t (.BlockOp (.EqualConst c)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨x, (_ | ⟨_, _⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  cases c with
  | Con _ _ =>
    exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  | Int _ | W64 _ =>
    cases x <;> simp only [num, Laws.word, code, ptr, block, bvlSem.do_app, bvlSem.Error, reduceCtorEq] at hu
    cases hu
    exact ⟨_, _, rfl, (Laws.bool _).symm, h⟩
  | Str _ =>
    cases x <;> simp only [num, Laws.word, code, ptr, block, bvlSem.do_app, bvlSem.Error, reduceCtorEq, proj] at hu
    rename_i b p
    rw [refs h] at hu
    cases hp : lookup p t.refs with
    | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
    | some a =>
      cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
      split at hu <;> try contradiction
      rename_i hb
      cases hu
      refine ⟨_, _, ?_, (Laws.bool _).symm, h⟩
      simp only [dataSem.do_app_aux, hp, if_pos hb]

theorem bBuild [Facts f] (h : Rel f r t) (ps : List closLang.const_part) :
    Sim f r t (.BlockOp (.Build ps)) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  cases z with
  | cons => exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  | nil =>
    obtain ⟨x,rs,he⟩ : ∃ x rs, bvlSem.do_build_const ps r.refs = (x, rs) :=
      ⟨(bvlSem.do_build_const ps r.refs).1, (bvlSem.do_build_const ps r.refs).2, rfl⟩
    simp only [List.map_nil, bvlSem.do_app, proj, he] at hu
    obtain ⟨y, tt, ts, hy, rfl, hr⟩ := Facts.build ps _ _ t.tstamps x rs (refs h) he
    cases hu
    refine ⟨_, y, ?_, rfl, replaceRefs h ts hr⟩
    simp only [dataSem.do_app_aux, hy]

end Aux.M17PartZ
