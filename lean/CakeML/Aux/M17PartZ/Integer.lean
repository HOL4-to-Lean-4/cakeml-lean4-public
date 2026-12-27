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


theorem witness (h : Rel f r t) (x : dataSem.v) :
    bvlSem.smallnum_witness_length r.refs (f x) = dataSem.smallnum_witness_length t.refs x := by
  cases x with
  | RefPtr b p =>
    simp only [ptr, bvlSem.smallnum_witness_length, dataSem.smallnum_witness_length]
    rw [refs h p]
    cases hp : lookup p t.refs with
    | none => rfl
    | some a => cases a <;> simp [conv, OPTION_MAP, LENGTH]
  | Block ts tag xs =>
    have he := listEq f (.Block ts tag xs)
    rw [block (f := f)] at he
    simp only [block, bvlSem.smallnum_witness_length, dataSem.smallnum_witness_length, he]
    split
    · cases dataSem.v_to_list (.Block ts tag xs) <;>
        simp [MAX, LENGTH] <;> split <;> omega
    · rfl
  | _ => simp [num, code, Laws.word, bvlSem.smallnum_witness_length, dataSem.smallnum_witness_length]

theorem intConst (h : Rel f r t) (i : Int) : Sim f r t (.IntOp (.Const i)) := by
  intro z res s e
  cases z <;> by_cases hi : backend_common.small_enough_int i <;>
    simp [bviSem.do_app, bviSem.do_app_aux, hi] at e
  rcases e with ⟨rfl, rfl⟩
  refine ⟨_, _, ?_, (num _).symm, h⟩
  simp [dataSem.do_app_aux, dataSem.do_int_app, hi]

theorem intIsSmall (h : Rel f r t) (a : Prop) : Sim f r t (.IntOp (.IsSmallnum a)) := by
  intro z res s e
  rw [bviSem.do_app, if_neg (by simp)] at e
  rcases z with _ | ⟨(i | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at e <;>
    try exact absurd e (show Rerr (Rabort Rtype_error) ≠ Rval (res, s) from by intro h'; cases h')
  simp only [bviSem.do_app_aux, h.2.1] at e
  cases e
  exact ⟨_, _, rfl, (Laws.bool _).symm, h⟩

theorem intSmall (h : Rel f r t) (op : backend_common.smallnum_op) :
    Sim f r t (.IntOp (.Smallnum op)) := by
  intro z res s e
  rw [bviSem.do_app, if_neg (by simp)] at e
  rcases z with _ | ⟨(i | _ | _ | _ | _), (_ | ⟨(j | _ | _ | _ | _), zs⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at e <;>
    try exact absurd e (show Rerr (Rabort Rtype_error) ≠ Rval (res, s) from by intro h'; cases h')
  rcases zs with _ | ⟨x, _ | ⟨y,ys⟩⟩
  · simp only [List.map_nil, bviSem.do_app_aux, h.2.1] at e
    cases ha : backendProps.arch_smallnum_app t.arch_width op i j with
    | none => simp [ha] at e
    | some a =>
      cases a <;> simp only [ha] at e <;> cases e
      · refine ⟨_, _, ?_, (num _).symm, h⟩
        simp [dataSem.do_app_aux, ha]
      · refine ⟨_, _, ?_, (Laws.bool _).symm, h⟩
        simp [dataSem.do_app_aux, ha]
  · simp only [List.map_cons, List.map_nil, bviSem.do_app_aux, bvlSem.do_app, proj, witness h] at e
    cases hw : dataSem.smallnum_witness_length t.refs x with
    | none => simp [hw, bvlSem.Error] at e
    | some len =>
      cases ha : backendProps.bounded_smallnum_app (some len) op i j with
      | none => simp [hw, ha, bvlSem.Error] at e
      | some a =>
        cases a <;> simp only [hw, ha] at e <;> cases e
        · refine ⟨_, _, ?_, (num _).symm, h⟩
          simp [dataSem.do_app_aux, hw, ha]
        · refine ⟨_, _, ?_, (Laws.bool _).symm, h⟩
          simp [dataSem.do_app_aux, hw, ha]
  · exact absurd e (show Rerr (Rabort Rtype_error) ≠ Rval (res, s) from by intro h'; cases h')

theorem ints (h : Rel f r t) (op : closLang.int_op) (h₁ : op ≠ .Greater) (h₂ : op ≠ .GreaterEq) :
    Sim f r t (.IntOp op) := by
  cases op with
  | Const i => exact intConst h i
  | IsSmallnum a => exact intIsSmall h a
  | Smallnum op => exact intSmall h op
  | Greater | GreaterEq => contradiction
  | Add | Sub | Mult | Less | LessEq =>
    intro z res s e
    obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
    rcases z with _ | ⟨(i | _ | _ | _ | _), (_ | ⟨(j | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩)⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
    simp only [bvlSem.do_app, bvlSem.do_int_app] at hu
    cases hu
    first | exact ⟨_, _, rfl, (num _).symm, h⟩ | exact ⟨_, _, rfl, (Laws.bool _).symm, h⟩
  | Div | Mod =>
    intro z res s e
    obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
    rcases z with _ | ⟨(i | _ | _ | _ | _), (_ | ⟨(j | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩)⟩ <;>
      simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
      try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
    by_cases hj : j = 0 <;> simp [bvlSem.do_app, bvlSem.do_int_app, hj, bvlSem.Error] at hu
    rcases hu with ⟨rfl, rfl⟩
    refine ⟨_, _, ?_, (num _).symm, h⟩
    simp [dataSem.do_app_aux, dataSem.do_int_app, int_of_num, hj]

end Aux.M17PartZ
