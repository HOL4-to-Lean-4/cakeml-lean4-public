import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.DataLive

open Classical HOL dataSem
open semanticPrimitives (result Rval Rerr Rabort Rtype_error)
noncomputable section
namespace Aux.M17PartU
variable {α β : Type}

def copyLocal (s t : state α β) : state α β :=
  { s with
    locals := t.locals, locals_size := t.locals_size, stack := t.stack,
    stack_max := t.stack_max, safe_for_space := t.safe_for_space, peak_heap_length := t.peak_heap_length }

def matchesApp (s t : state α β) (r r' : result (v × state α β) v) : Prop :=
  match r with
  | .Rerr e => r' = Rerr e
  | .Rval (a, u) =>
    s.handler = u.handler ∧ s.stack = u.stack ∧
    ∃ safe peak smx lss, r' = Rval (a, { u with
      locals := t.locals, locals_size := lss,
      stack := t.stack, stack_max := smx, handler := t.handler, safe_for_space := safe,
      peak_heap_length := peak })

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem matchAux (op : closLang.op) (vs : List v) (s t : state α β) :
    matchesApp s (copyLocal s t) (do_app_aux op vs s) (do_app_aux op vs (copyLocal s t)) := by
  unfold do_app_aux with_fresh_ts
  dsimp only [copyLocal]
  repeat' split
  all_goals first | rfl | exact ⟨rfl, rfl, _, _, _, _, rfl⟩

theorem matchAuxOfEq (op : closLang.op) (vs : List v) (s t u w : state α β)
    (h : copyLocal u w = w) (hl : w.locals = t.locals) (hk : u.stack = s.stack)
    (hk' : w.stack = t.stack) (hh : u.handler = s.handler) (hh' : w.handler = t.handler) :
    matchesApp s t (do_app_aux op vs u) (do_app_aux op vs w) := by
  have ha := matchAux op vs u w
  rw [h] at ha
  unfold matchesApp at ha ⊢
  rw [hl, hk, hk', hh, hh'] at ha
  exact ha

set_option maxHeartbeats 2000000 in
theorem matchFull (op : closLang.op) (vs : List v) (s t : state α β) :
    matchesApp s (copyLocal s t) (do_app op vs s) (do_app op vs (copyLocal s t)) := by
  unfold do_app
  split
  · unfold do_install
    dsimp only [copyLocal]
    repeat' split
    all_goals first | rfl | exact ⟨rfl, rfl, _, _, _, _, rfl⟩
  split
  · rfl
  unfold do_space consume_space
  dsimp only [copyLocal]
  by_cases hr : dataLang.op_space_reset op
  · simp only [if_pos hr]
    apply matchAuxOfEq <;> rfl
  by_cases hz : data_space.op_space_req op (LENGTH vs) = 0
  · simp only [if_neg hr, if_pos hz]
    apply matchAuxOfEq <;> rfl
  by_cases hl : s.space < data_space.op_space_req op (LENGTH vs)
  · simp only [if_neg hr, if_neg hz, if_pos hl]
    rfl
  · simp only [if_neg hr, if_neg hz, if_neg hl]
    apply matchAuxOfEq <;> rfl

def pureResult (s : state α β) (r : result (v × state α β) v) : Prop :=
  match r with
  | .Rerr e => Rabort Rtype_error = e
  | .Rval (_, t) => ∃ safe smx, t = { s with stack_max := smx, safe_for_space := safe }

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem pureAux (op : closLang.op) (xs : List v) (s : state α β)
    (hp : data_live.is_pure op) : pureResult s (do_app_aux op xs s) := by
  cases op <;> try exact False.elim hp
  case' BlockOp b => cases b
  case' MemOp b => cases b
  case' GlobOp b => cases b
  all_goals try exact False.elim hp
  all_goals
    dsimp only [do_app_aux]
    repeat' split
  all_goals first | rfl | exact ⟨_, _, rfl⟩ | (subst_vars; exact False.elim hp)

theorem pureSpace (op : closLang.op) (xs : List v) (s : state α β)
    (hp : data_live.is_pure op)
    (hg : ¬ IN op (LIST_TO_SET [closLang.IntOp closLang.Greater, closLang.IntOp closLang.GreaterEq])) :
    do_space op xs s = some s := by
  have h : ¬dataLang.op_space_reset op ∧ data_space.op_space_req op (LENGTH xs) = 0 := by
    cases op <;> try exact False.elim hp
    case' IntOp i => cases i
    case' BlockOp b => cases b
    case' MemOp b => cases b
    case' WordOp w =>
      cases w
      case' WordOpw sz _ => cases sz
      case' WordShift sz _ _ => cases sz
      case' WordShiftVar sz _ => cases sz
    all_goals first
      | exact False.elim hp
      | exact ⟨id, rfl⟩
      | simp [IN, LIST_TO_SET] at hg
  simp only [do_space, if_neg h.1, if_pos h.2]

theorem pureFull (op : closLang.op) (xs : List v) (s : state α β)
    (hp : data_live.is_pure op) : pureResult s (do_app op xs s) := by
  unfold do_app
  split
  · subst op; exact False.elim hp
  split
  · rfl
  rename_i hg
  rw [pureSpace op xs s hp hg]
  have ha := pureAux op xs (do_stack op xs (do_lim_safe s op xs)) hp
  dsimp only
  unfold pureResult at ha ⊢
  exact ha

end Aux.M17PartU
