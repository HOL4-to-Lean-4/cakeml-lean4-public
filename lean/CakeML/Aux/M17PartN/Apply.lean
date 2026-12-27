import CakeML.Aux.M17PartN.App

noncomputable section
namespace Aux.M17PartN
open HOL dataSem
open semanticPrimitives (result error_result Rval Rerr Rabort Rtype_error Rffi_error)
open closLang (op FFI Install IntOp GreaterEq)
open semanticPrimitivesProps (map_result)
open dataLang (op_space_reset)
open data_space (op_space_req)
open misc (the)
open Classical

variable {α β : Type}

def frame (t s : state α β) : state α β :=
  { s with locals := t.locals, locals_size := t.locals_size, stack := t.stack }

def heapOK (o : op) (vs : List v) (s : state α β) : Prop :=
  if op_space_reset o then
    s.safe_for_space ∧ no_thunks_in_refs s.refs ∧
      size_of_heap_args vs s + space_consumed s o vs ≤ s.limits.heap_limit
  else s.safe_for_space

def peak (o : op) (vs : List v) (s : state α β) : Nat :=
  if op_space_reset o then
    MAX s.peak_heap_length (size_of_heap_args vs s + space_consumed s o vs)
  else s.peak_heap_length

def safe (o : op) (vs : List v) (s : state α β) : Prop :=
  if allowed_op o (LENGTH vs) then
    heapOK o vs s ∧ lim_safe s.limits o vs ∧
      the False (OPTION_MAP (GT.gt s.limits.stack_limit)
        (OPTION_MAP2 HAdd.hAdd (stack_consumed s.stack_frame_sizes s.limits o vs)
          (OPTION_MAP2 HAdd.hAdd (size_of_stack s.stack) s.locals_size)))
  else False

def post (o : op) (vs : List v) (t u : state α β) : state α β :=
  { frame t u with
    stack_max := (do_stack o vs t).stack_max
    safe_for_space := safe o vs t
    peak_heap_length := if o = Install then t.peak_heap_length
      else if IN o (LIST_TO_SET [IntOp closLang.Greater, IntOp GreaterEq]) then t.peak_heap_length
      else peak o vs t }

def keep (s u : state α β) : Prop :=
  u.stack = s.stack ∧ u.handler = s.handler ∧ u.locals = s.locals ∧ u.clock = s.clock ∧
    u.compile = s.compile ∧ u.locals_size = s.locals_size

def fullSpec (o : op) (vs : List v) (s t : state α β) (r r' : result (v × state α β) v) : Prop :=
  match r with
  | Rerr e => appError o e ∧ r' = Rerr e
  | Rval (q,u) => keep s u ∧ r' = Rval (q, post o vs (frame t s) u)

def ready (o : op) (vs : List v) (s : state α β) : state α β :=
  { s with
    space := if op_space_reset o then 0 else s.space - op_space_req o (LENGTH vs)
    safe_for_space := heapOK o vs s
    peak_heap_length := peak o vs s }

def prepare (o : op) (vs : List v) (s : state α β) : state α β :=
  do_stack o vs (do_lim_safe (ready o vs s) o vs)

theorem space_eq (o : op) (vs : List v) (s : state α β) :
    do_space o vs s =
      if ¬op_space_reset o ∧ s.space < op_space_req o (LENGTH vs) then none
      else some (ready o vs s) := by
  by_cases hr : op_space_reset o
  · simp [do_space, ready, hr, peak, heapOK]
  · by_cases hz : op_space_req o (LENGTH vs) = 0
    · simp [do_space, ready, hr, hz, peak, heapOK]
    · simp [do_space, ready, hr, hz, peak, heapOK, consume_space]

set_option maxHeartbeats 1000000 in
theorem prepare_safe (o : op) (vs : List v) (s : state α β) :
    (prepare o vs s).safe_for_space = safe o vs s := by
  by_cases h : allowed_op o (LENGTH vs)
  · simp only [prepare, do_stack, do_lim_safe, ready, safe, if_pos h]
    exact propext ⟨fun ⟨⟨l, a⟩, b⟩ => ⟨a, l, b⟩, fun ⟨a, l, b⟩ => ⟨⟨l, a⟩, b⟩⟩
  have hn : stack_consumed s.stack_frame_sizes s.limits o vs = none := by
    unfold allowed_op at h
    by_cases hi : o = Install
    · subst o
      rw [stack_consumed, allowed_op, if_neg h]
    · have hm := Classical.not_forall.mp (fun hh => h ⟨hi, hh⟩)
      obtain ⟨tag, ht⟩ := hm
      obtain ⟨i, hi'⟩ := Classical.not_forall.mp ht
      have heq := Classical.byContradiction hi'
      subst o
      rw [stack_consumed, allowed_op, if_neg h]
  simp [prepare, do_stack, do_lim_safe, ready, safe, h, hn, OPTION_MAP2, OPTION_MAP, the]

set_option maxHeartbeats 1000000 in
theorem installSpec (vs : List v) (s t : state α β) :
    fullSpec Install vs s t
      (do_install vs { s with stack_max := none, stack_frame_sizes := LN })
      (do_install vs { frame t s with stack_max := none, stack_frame_sizes := LN }) := by
  have hp (u : state α β) : post Install vs (frame t s) u =
      { frame t u with
        stack_max := none, safe_for_space := False,
        peak_heap_length := s.peak_heap_length } := by
    have hn : stack_consumed s.stack_frame_sizes s.limits Install vs = none := by
      rw [stack_consumed]
      simp [allowed_op]
    simp [post, frame, safe, do_stack, hn, allowed_op, OPTION_MAP2]
  unfold do_install
  dsimp only [frame]
  repeat' split
  all_goals first
    | exact ⟨Or.inl rfl, rfl⟩
    | (refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩; rw [hp]; rfl)

theorem runSpec (o : op) (vs : List v) (s t : state α β) :
    fullSpec o vs s t (do_app o vs s) (do_app o vs (frame t s)) := by
  unfold do_app
  split
  · subst o
    exact installSpec vs s t
  rename_i hi
  split
  · exact ⟨Or.inl rfl, rfl⟩
  rename_i hg
  rw [space_eq, space_eq]
  simp only [show (frame t s).space = s.space from rfl]
  by_cases hn : ¬op_space_reset o ∧ s.space < op_space_req o (LENGTH vs)
  · simp only [if_pos hn]
    exact ⟨Or.inl rfl, rfl⟩
  simp only [if_neg hn]
  let a := prepare o vs s
  let b := prepare o vs (frame t s)
  change fullSpec o vs s t (do_app_aux o vs a) (do_app_aux o vs b)
  have hf : (fun _ : Prop => b.safe_for_space) False = False ∨ lim_safe a.limits o vs := by
    by_cases h : lim_safe s.limits o vs
    · exact Or.inr h
    · left
      change (prepare o vs (frame t s)).safe_for_space = False
      rw [prepare_safe]
      simp [safe, frame, h]
  have ha := auxSpec o vs a b (fun _ => b.safe_for_space) hf
  change spec o a b (fun _ => b.safe_for_space) (do_app_aux o vs a) (do_app_aux o vs b) at ha
  cases he : do_app_aux o vs a with
  | Rerr e =>
    rw [he] at ha
    exact ha
  | Rval p =>
    rcases p with ⟨q,u⟩
    rw [he] at ha
    obtain ⟨⟨hs,hh,hl,hc,hc',hl',_,hspace,_⟩, heq⟩ := ha
    refine ⟨⟨hs,hh,hl,hc,hc',hl'⟩, ?_⟩
    rw [heq]
    change Rval (q, patch b (fun _ => b.safe_for_space) u) =
      (Rval (q, post o vs (frame t s) u) : result _ v)
    have hsafe : b.safe_for_space = safe o vs (frame t s) := prepare_safe _ _ _
    simp only [patch, post, frame, hsafe, if_neg hi, if_neg hg, hspace]
    rfl

theorem auxMap (o : op) (vs : List v) (s t : state α β)
    (g : state α β → state α β)
    (hg : ∀ u, stable s u → patch t id u = g u) :
    do_app_aux o vs (patch t id s) =
      map_result (fun (x,u) => (x, g u)) I (do_app_aux o vs s) := by
  have h := auxSpec o vs s t id (Or.inl rfl)
  cases he : do_app_aux o vs s with
  | Rerr e =>
    rw [he] at h
    rw [h.2]
    cases e <;> rfl
  | Rval p =>
    rcases p with ⟨q,u⟩
    rw [he] at h
    rw [h.2, hg u h.1]
    rfl

theorem appMap (o : op) (vs : List v) (s t : state α β)
    (g : state α β → state α β)
    (hg : ∀ u, keep s u → post o vs (frame t s) u = g u) :
    do_app o vs (frame t s) =
      map_result (fun (x,u) => (x, g u)) I (do_app o vs s) := by
  have h := runSpec o vs s t
  cases he : do_app o vs s with
  | Rerr e =>
    rw [he] at h
    rw [h.2]
    cases e <;> rfl
  | Rval p =>
    rcases p with ⟨q,u⟩
    rw [he] at h
    rw [h.2, hg u h.1]
    rfl

end Aux.M17PartN
