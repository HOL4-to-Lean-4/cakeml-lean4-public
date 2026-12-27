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

theorem replaceRefs (h : Rel f r t) {r' t'} (ts : Option Nat) (hr : Refs f r' t') :
    Rel f {r with refs := r'} {t with refs := t', tstamps := ts} := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_, h.2.2.2.2.2.2⟩
  intro n
  rw [Aux.lookup_map, ← M17PartT.omap]
  exact hr n

class Facts (f : dataSem.v → bvlSem.v) : Prop where
  dest : ∀ x b, f x = bvlSem.Boolv b → dataSem.dest_Boolv x = some b
  append : ∀ l vl v ts, dataSem.v_to_list v = some vl →
    f (dataSem.list_to_v ts v l) = bvlSem.list_to_v ((l ++ vl).map f)
  cmp : ∀ t x y r, (∀ n, FLOOKUP r n = lookup n (map (conv f) t)) →
    bvlSem.do_cmp r (f x) (f y) = dataSem.do_cmp t x y
  build : ∀ ps r t ts x r', Refs f r t → bvlSem.do_build_const ps r = (x, r') →
    ∃ y t' ts', dataSem.do_build_const ps t ts = (y,t',ts') ∧ x = f y ∧ Refs f r' t'
  finish : ∀ x r t ts v r', Refs f r t → bviSem.finalise_cons (f x) r = some (v,r') →
    ∃ y t' ts', dataSem.finalise_cons x t ts = some (y,t',ts') ∧ v = f y ∧ Refs f r' t'

theorem listEq (f : dataSem.v → bvlSem.v) [Laws f] (x : dataSem.v) :
    bvlSem.v_to_list (f x) = (dataSem.v_to_list x).map (List.map f) := by
  cases x with
  | Block ts tag xs =>
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩
    · simp [block, bvlSem.v_to_list, dataSem.v_to_list, apply_ite]
    · simp [block, bvlSem.v_to_list, dataSem.v_to_list]
    · rw [block (f := f)]
      cases hb : dataSem.v_to_list b <;>
        simp [bvlSem.v_to_list, dataSem.v_to_list, listEq f b, hb, apply_ite]
    · simp [block, bvlSem.v_to_list, dataSem.v_to_list]
  | _ => simp [num, Laws.word, code, ptr, bvlSem.v_to_list, dataSem.v_to_list]
termination_by sizeOf x

theorem gGlobal (h : Rel f r t) (i : Nat) : Sim f r t (.GlobOp (.Global i)) := by
  intro z res s e
  have hg := h.2.2.2.2.2.2.2.1
  cases z <;>
    simp [bviSem.do_app, bviSem.do_app_aux, hg] at e
  cases he : t.global with
  | none => simp [he] at e
  | some p =>
    simp only [he] at e
    rw [refs h p] at e
    cases hp : lookup p t.refs with
    | none => simp [hp, OPTION_MAP] at e
    | some a =>
      cases a <;> simp only [hp, OPTION_MAP, conv, List.length_map, reduceCtorEq] at e
      rename_i xs
      by_cases hi : i < xs.length <;> simp [hi] at e
      rcases e with ⟨rfl, rfl⟩
      refine ⟨_, _, ?_, getMap xs i hi, h⟩
      simp [dataSem.do_app_aux, he, hp, LENGTH, hi]

theorem gSetGlobal (h : Rel f r t) (i : Nat) : Sim f r t (.GlobOp (.SetGlobal i)) := by
  intro z res s e
  have hg := h.2.2.2.2.2.2.2.1
  rcases z with _ | ⟨x, _ | ⟨_,_⟩⟩ <;>
    simp [bviSem.do_app, bviSem.do_app_aux, hg] at e
  cases he : t.global with
  | none => simp [he] at e
  | some p =>
    simp only [he] at e
    rw [refs h p] at e
    cases hp : lookup p t.refs with
    | none => simp [hp, OPTION_MAP] at e
    | some a =>
      cases a <;> simp only [hp, OPTION_MAP, conv, List.length_map, reduceCtorEq] at e
      rename_i xs
      by_cases hi : i < xs.length <;> simp [hi] at e
      rcases e with ⟨rfl, rfl⟩
      rw [updateMap, ← he, ← hg]
      refine ⟨_, _, ?_, Laws.unit.symm, upd h p (.ValueArray (LUPDATE x i xs))⟩
      simp [dataSem.do_app_aux, he, hp, LENGTH, hi]

theorem globals (h : Rel f r t) (op : closLang.glob_op) : Sim f r t (.GlobOp op) := by
  have hg := h.2.2.2.2.2.2.2.1
  cases op with
  | Global n => exact gGlobal h n
  | SetGlobal n => exact gSetGlobal h n
  | AllocGlobal => intro z res s e; simp [bviSem.do_app, bviSem.do_app_aux] at e
  | GlobalsPtr =>
    intro z res s e
    cases z <;> cases he : t.global <;>
      simp [bviSem.do_app, bviSem.do_app_aux, hg, he] at e
    rcases e with ⟨rfl, rfl⟩
    refine ⟨_, _, ?_, (ptr _ _).symm, h⟩
    simp [dataSem.do_app_aux, he]
  | SetGlobalsPtr =>
    intro z res s e
    rcases z with _ | ⟨x, _ | ⟨_,_⟩⟩ <;> simp [bviSem.do_app, bviSem.do_app_aux] at e
    cases x <;> simp only [ptr, num, Laws.word, code, block, reduceCtorEq] at e
    rename_i b p
    by_cases hb : b <;> simp [hb] at e
    rcases e with ⟨rfl, rfl⟩
    refine ⟨{t with global := some p}, _, ?_, Laws.unit.symm, h.1, h.2.1, h.2.2.1,
      h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, rfl, h.2.2.2.2.2.2.2.2⟩
    simp [dataSem.do_app_aux, hb]

end Aux.M17PartZ
