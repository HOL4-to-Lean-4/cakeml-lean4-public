import CakeML.Compiler.Backend.Semantics.DataSem

noncomputable section
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr Rabort Rraise Rtype_error Rtimeout_error Rffi_error result abort)
open dataLang (prog)
namespace Aux.M17PartY

variable {α β : Type}

-- The three fields restored by a jump, ignoring the size annotation.
abbrev Frame := spt v × List stack × Nat

def frame (s : state α β) : Frame := (s.locals, s.stack, s.handler)

def landing (xs : List stack) (h : Nat) : Option Frame :=
  if h < xs.length then
    match LASTN (h + 1) xs with
    | .Exc _ e n :: ys => some (e, ys, n)
    | _ => none
  else none

def targetOf (s : state α β) := landing s.stack s.handler

theorem target_jump (s : state α β) :
    targetOf s = (jump_exc s).map frame := by
  unfold targetOf landing jump_exc
  simp only [LENGTH]
  split
  · cases LASTN (s.handler + 1) s.stack with
    | nil => rfl
    | cons f _ => cases f <;> rfl
  · rfl

theorem lastn_full (xs : List stack) : LASTN xs.length xs = xs := by
  unfold LASTN
  rw [List.take_of_length_le (by simp), List.reverse_reverse]

theorem landing_env (xs : List stack) (h : Nat) (e : spt v) (l : Option Nat) :
    landing (.Env l e :: xs) h = landing xs h := by
  unfold landing
  simp only [List.length_cons]
  by_cases lt : h < xs.length
  · rw [if_pos (by omega), if_pos lt]
    have he : LASTN (h+1) (stack.Env l e :: xs) = LASTN (h+1) xs := by
      unfold LASTN
      rw [List.reverse_cons, List.take_append_of_le_length (by simp; omega)]
    rw [he]
  · rw [if_neg lt]
    split
    · have : h = xs.length := by omega
      subst h
      rw [show xs.length + 1 = (stack.Env l e :: xs).length from rfl, lastn_full]
    · rfl

theorem landing_exc (xs : List stack) (h : Nat) (e : spt v) (l : Option Nat) :
    landing (.Exc l e h :: xs) xs.length = some (e, xs, h) := by
  unfold landing
  rw [if_pos (by simp), show xs.length + 1 = (stack.Exc l e h :: xs).length from rfl, lastn_full]

-- Erase the frame and the four space accounting fields.
def core (s : state α β) : state α β :=
  { s with locals := .LN, stack := [], handler := 0, locals_size := none,
           stack_max := none, safe_for_space := True, peak_heap_length := 0 }

structure Same (s t : state α β) : Prop where
  rest : core s = core t
  loc : s.locals = t.locals
  hand : s.handler = t.handler
  len : s.stack.length = t.stack.length

variable {s t u w : state α β}

theorem Same.clock (h : Same s t) : s.clock = t.clock := by have e := congrArg state.clock h.rest; exact e
theorem Same.code (h : Same s t) : s.code = t.code := by have e := congrArg state.code h.rest; exact e
theorem Same.sizes (h : Same s t) : s.stack_frame_sizes = t.stack_frame_sizes :=
  by have e := congrArg state.stack_frame_sizes h.rest; exact e
theorem Same.refs (h : Same s t) : s.refs = t.refs := by have e := congrArg state.refs h.rest; exact e

theorem restore (h : core s = core t) :
    { s with locals := t.locals, stack := t.stack, handler := t.handler,
             locals_size := t.locals_size, stack_max := t.stack_max,
             safe_for_space := t.safe_for_space, peak_heap_length := t.peak_heap_length } = t :=
  by
    have he := congrArg (fun a => { a with
      locals := t.locals, stack := t.stack, handler := t.handler, locals_size := t.locals_size,
      stack_max := t.stack_max, safe_for_space := t.safe_for_space,
      peak_heap_length := t.peak_heap_length }) h
    exact he

theorem Same.replace (h : Same s t) :
    { s with stack := t.stack, locals_size := t.locals_size, stack_max := t.stack_max,
             safe_for_space := t.safe_for_space, peak_heap_length := t.peak_heap_length } = t := by
  have he := restore h.rest
  rw [← h.loc, ← h.hand] at he
  exact he


structure Stable (s t u w : state α β) : Prop extends Same u w where
  left : u.stack = s.stack
  right : w.stack = t.stack
  lh : u.handler = s.handler
  rh : w.handler = t.handler

abbrev Out (α β : Type) := Option (result (List v) v) × state α β

-- A propagated exception only has to be reproduced when the new stack
-- has a valid handler. A newly installed handler always satisfies this.
inductive Post (s t : state α β) : Out α β → Out α β → Prop where
  | bad {u y} : Post s t (some (Rerr (Rabort Rtype_error)), u) y
  | done {u w} : Stable s t u w → Post s t (none, u) (none, w)
  | ret {u w xs} : Stable s t u w → Post s t (some (Rval xs), u) (some (Rval xs), w)
  | stop {u w a} : Same u w → u.stack = [] → w.stack = [] →
      Post s t (some (Rerr (Rabort a)), u) (some (Rerr (Rabort a)), w)
  | raised {u y x} : targetOf s = some (frame u) →
      (∀ f, targetOf t = some f →
        ∃ w, y = (some (Rerr (Rraise x)), w) ∧ frame w = f ∧ core u = core w) →
      Post s t (some (Rerr (Rraise x)), u) y

variable {x y : Out α β}

theorem Same.stable (h : Same s t) : Stable s t s t := ⟨h, rfl, rfl, rfl, rfl⟩

theorem Stable.trans {a b : state α β} (h : Stable s t u w) (g : Stable u w a b) :
    Stable s t a b :=
  ⟨g.toSame, g.left.trans h.left, g.right.trans h.right, g.lh.trans h.lh, g.rh.trans h.rh⟩

theorem Stable.castPost (h : Stable s t u w) (p : Post u w x y) : Post s t x y := by
  cases p with
  | bad => exact .bad
  | done g => exact .done (h.trans g)
  | ret g => exact .ret (h.trans g)
  | stop g l r => exact .stop g l r
  | raised l r =>
    apply Post.raised
    · simpa only [targetOf, h.left, h.lh] using l
    · simpa only [targetOf, h.right, h.rh] using r

theorem Same.set (h : Same s t) (n : Nat) (z : v) :
    Stable s t (set_var n z s) (set_var n z t) :=
  ⟨⟨h.rest, by simp only [set_var, h.loc], h.hand, h.len⟩, rfl, rfl, rfl, rfl⟩

theorem Same.sets (h : Same s t) (ns : List Nat) (zs : List v) :
    Stable s t (set_vars ns zs s) (set_vars ns zs t) :=
  ⟨⟨h.rest, by simp only [set_vars, h.loc], h.hand, h.len⟩, rfl, rfl, rfl, rfl⟩

theorem Same.locals (h : Same s t) (e : spt v) :
    Stable s t { s with locals := e } { t with locals := e } :=
  ⟨⟨h.rest, rfl, h.hand, h.len⟩, rfl, rfl, rfl, rfl⟩

theorem Same.tick (h : Same s t) : Stable s t (dec_clock s) (dec_clock t) := by
  have he := congrArg dec_clock h.rest
  exact ⟨⟨he, h.loc, h.hand, h.len⟩, rfl, rfl, rfl, rfl⟩

theorem Same.space (h : Same s t) (k : Nat) :
    Stable s t (add_space s k) (add_space t k) := by
  have he := congrArg (fun a => { a with space := k }) h.rest
  exact ⟨⟨he, h.loc, h.hand, h.len⟩, rfl, rfl, rfl, rfl⟩

theorem Same.flush (h : Same s t) :
    Stable s t (flush_state False s) (flush_state False t) := by
  simp only [flush_state, if_false]
  exact ⟨⟨h.rest, rfl, h.hand, h.len⟩, rfl, rfl, rfl, rfl⟩

theorem Same.stop (h : Same u w) (a : abort) :
    Post s t (some (Rerr (Rabort a)), flush_state True u)
      (some (Rerr (Rabort a)), flush_state True w) := by
  simp only [flush_state, if_true]
  exact .stop ⟨h.rest, rfl, h.hand, rfl⟩ rfl rfl

theorem Same.jump (h : Same s t) (z : v) :
    Post s t
      (match jump_exc s with
       | none => (some (Rerr (Rabort Rtype_error)), s)
       | some a => (some (Rerr (Rraise z)), a))
      (match jump_exc t with
       | none => (some (Rerr (Rabort Rtype_error)), t)
       | some b => (some (Rerr (Rraise z)), b)) := by
  have eqCore : ∀ a b : state α β, jump_exc a = some b → core b = core a := by
    intro a b he
    unfold jump_exc at he
    split at he <;> try contradiction
    split at he <;> try contradiction
    split at he <;> cases he <;> rfl
  cases hs : jump_exc s with
  | none => exact .bad
  | some a =>
    refine Post.raised (by rw [target_jump, hs]; rfl) ?_
    intro f hf
    rw [target_jump] at hf
    cases ht : jump_exc t with
    | none => simp [ht] at hf
    | some b =>
      simp only [ht, Option.map_some, Option.some.injEq] at hf
      exact ⟨b, rfl, hf, (eqCore s a hs).trans (h.rest.trans (eqCore t b ht).symm)⟩


theorem Same.call (h : Same s t) (vs : List v) (sz : Option Nat) :
    Stable s t (call_env vs sz s) (call_env vs sz t) :=
  ⟨⟨h.rest, rfl, h.hand, h.len⟩, rfl, rfl, rfl, rfl⟩

theorem Same.push (h : Same s t) (e : spt v) (b : Prop) :
    Same (push_env e b s) (push_env e b t) := by
  unfold push_env
  split
  · exact ⟨h.rest, h.loc, h.len, congrArg Nat.succ h.len⟩
  · exact ⟨h.rest, h.loc, h.hand, congrArg Nat.succ h.len⟩

theorem Same.clear (h : Same u w) :
    Post s t (some (Rerr (Rabort Rtimeout_error)), { u with locals := .LN, stack := [] })
      (some (Rerr (Rabort Rtimeout_error)), { w with locals := .LN, stack := [] }) :=
  .stop ⟨h.rest, rfl, h.hand, rfl⟩ rfl rfl

theorem Stable.pop {e : spt v} {b : Prop} (h : Same s t)
    (g : Stable (push_env e b s) (push_env e b t) u w) :
    ∃ a d, pop_env u = some a ∧ pop_env w = some d ∧ Stable s t a d := by
  have ⟨hu, hw, lu, lw⟩ := And.intro g.left (And.intro g.right (And.intro g.lh g.rh))
  unfold pop_env
  rw [hu, hw]
  by_cases hb : b <;> simp only [push_env, hb, if_true, if_false] at lu lw ⊢
  · refine ⟨_, _, rfl, rfl, ?_⟩
    exact ⟨⟨g.rest, rfl, h.hand, h.len⟩, rfl, rfl, rfl, rfl⟩
  · refine ⟨_, _, rfl, rfl, ?_⟩
    exact ⟨⟨g.rest, rfl, g.hand, h.len⟩, rfl, rfl, lu, lw⟩

theorem target_push (s : state α β) (e : spt v) :
    targetOf (push_env e False s) = targetOf s := by
  simp only [targetOf, push_env, if_false, landing_env]

theorem target_handler (s : state α β) (e : spt v) :
    targetOf (push_env e True s) = some (e, s.stack, s.handler) := by
  simp only [targetOf, push_env, if_true, LENGTH, landing_exc]

def tailResult : Out α β → Out α β
  | (none, a) => (some (Rerr (Rabort Rtype_error)), a)
  | (some r, a) => (some r, a)

theorem Post.tail (p : Post s t x y) : Post s t (tailResult x) (tailResult y) := by
  cases p with
  | bad | done => exact .bad
  | ret g => exact .ret g
  | stop g l r => exact .stop g l r
  | raised l r =>
    refine .raised l fun f hf => ?_
    obtain ⟨b, rfl, hb, he⟩ := r f hf
    exact ⟨b, rfl, hb, he⟩

def seqResult (p : prog) (o : Out α β) : Out α β :=
  if o.1 = none then evaluate (p, o.2) else o

theorem Post.seq (p : Post s t x y) (c : prog)
    (ih : ∀ a b : state α β, a.clock ≤ s.clock → Same a b →
      Post a b (evaluate (c, a)) (evaluate (c, b))) (clk : x.2.clock ≤ s.clock) :
    Post s t (seqResult c x) (seqResult c y) := by
  cases p with
  | bad => simp only [seqResult, reduceCtorEq, if_false]; exact .bad
  | done h =>
    simp only [seqResult, if_true]
    exact h.castPost (ih _ _ clk h.toSame)
  | ret g => simp only [seqResult, reduceCtorEq, if_false]; exact .ret g
  | stop g l r => simp only [seqResult, reduceCtorEq, if_false]; exact .stop g l r
  | raised l r =>
    simp only [seqResult, reduceCtorEq, if_false]
    refine .raised l fun f hf => ?_
    obtain ⟨b, rfl, hb, he⟩ := r f hf
    exact ⟨b, by simp, hb, he⟩

end Aux.M17PartY
