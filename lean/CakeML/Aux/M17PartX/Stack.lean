import CakeML.Aux.M17PartX.Live
noncomputable section
open Classical
namespace Aux.M17PartX
open HOL sptree dataLang data_live
open dataSem (v state evaluate get_var get_vars set_var set_vars jump_exc cut_env
  call_env push_env pop_env dec_clock find_code flush_state evaluateAux_fix_clock)
open semanticPrimitives (result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
open backend_common (list_delete)
set_option linter.unusedVariables false
set_option maxHeartbeats 1500000
variable {α β : Type} {s t u w : state α β} {l m : num_set} {x : Nat}

-- The two executions enter the same code with identical arguments and frame size.
def Entry (s t : state α β) : Prop :=
  Rel s t LN ∧ s.locals = t.locals ∧ s.locals_size = t.locals_size

theorem enter (r : Rel s t l) (args : List v) (ss : Option Nat) :
    Entry (call_env args ss s) (call_env args ss t) :=
  ⟨⟨r.code, r.clock, r.space, r.arch, r.ffi, r.refs, r.glob, r.handler, r.len,
    r.comp, r.oracle, r.stamps, r.limits, r.sizes, r.ptr, fun _ _ => rfl⟩, rfl, rfl⟩

theorem changeMetrics (e : Entry s t) (c : prog) {q : Res}
    (h : evaluate (c,{s with stack := t.stack}) = (q,u)) :
    ∃ w, evaluate (c,t) = (q,w) ∧ w.stack = u.stack ∧ w.handler = u.handler ∧
      w.locals = u.locals ∧ Rel u w LN := by
  have et : {s with
      stack := t.stack, stack_max := t.stack_max,
      safe_for_space := t.safe_for_space, peak_heap_length := t.peak_heap_length} = t := by
    have r := e.1

    simp only [e.2.1, e.2.2, r.code, r.clock, r.space, r.arch, r.ffi, r.refs, r.glob,
      r.handler, r.comp, r.oracle, r.stamps, r.limits, r.sizes, r.ptr] <;> rfl
  obtain ⟨sm,safe,p,h'⟩ := dataProps.evaluate_smx_safe_peak_swap t.stack_max
    t.safe_for_space u _ q t.peak_heap_length c h
  change evaluate (c,{s with
      stack := t.stack, stack_max := t.stack_max,
      safe_for_space := t.safe_for_space, peak_heap_length := t.peak_heap_length}) = _ at h'
  rw [et] at h'
  exact ⟨_, h', rfl, rfl, rfl,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩⟩

def Frames (s t u w : state α β) (m : num_set) : result (List v) v → Prop
  | .Rval _ => u.stack = s.stack ∧ u.handler = s.handler ∧ w.stack = t.stack ∧ w.handler = t.handler
  | .Rerr (.Rraise _) =>
    Agree u.locals w.locals m ∧
    ∃ a b, jump_exc s = some a ∧ jump_exc t = some b ∧
      u.stack = a.stack ∧ u.handler = a.handler ∧ w.stack = b.stack ∧ w.handler = b.handler
  | .Rerr (.Rabort _) => True



theorem Rel.trans (r : Rel s t l) (q : Rel t u l) : Rel s u l :=
  ⟨r.code.trans q.code, r.clock.trans q.clock, r.space.trans q.space, r.arch.trans q.arch,
    r.ffi.trans q.ffi, r.refs.trans q.refs, r.glob.trans q.glob, r.handler.trans q.handler,
    r.len.trans q.len, r.comp.trans q.comp, r.oracle.trans q.oracle, r.stamps.trans q.stamps,
    r.limits.trans q.limits, r.sizes.trans q.sizes, r.ptr.trans q.ptr,
    fun k h => (r.env k h).trans (q.env k h)⟩

theorem transfer {c : prog} {q : result (List v) v} (e : Entry s t) (j : J s t m)
    (h : evaluate (c,s) = (some q,u)) (good : q ≠ Rerr (Rabort Rtype_error)) :
    ∃ w, evaluate (c,t) = (some q,w) ∧ Rel u w LN ∧ Frames s t u w m q := by
  have sw := dataProps.evaluate_stack_swap c s
  rw [h] at sw
  cases q with
  | Rval vs =>
    obtain ⟨hs,hh,go⟩ := sw
    obtain ⟨sz,f,sm,p,h'⟩ := go t.stack e.1.len
    obtain ⟨w,hw,ws,wh,_,rw'⟩ := changeMetrics e c h'
    refine ⟨w, hw, ?_, hs, hh, ws, wh.trans (hh.trans e.1.handler)⟩
    apply Rel.trans _ rw'
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,(congrArg List.length hs).trans e.1.len,
      rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  | Rerr err =>
    cases err with
    | Rraise x =>
      obtain ⟨a,ha,al,as',ah,go⟩ := sw
      obtain ⟨b,hb,bh,bl,be⟩ := j a ha
      have hb' := jumpCopy (u := {s with stack := t.stack}) hb rfl e.1.handler
      obtain ⟨sz,f,sm,p,h'⟩ := go t.stack _ ⟨hb',e.1.len⟩
      obtain ⟨w,hw,ws,wh,wl,rw'⟩ := changeMetrics e c h'
      refine ⟨w, hw, ?_, ?_, a,b,ha,hb,as'.symm,ah.symm,ws,wh⟩
      · apply Rel.trans _ rw'
        exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,ah.symm.trans bh,
          (congrArg List.length as'.symm).trans bl,rfl,rfl,rfl,rfl,rfl,rfl,
          fun k h => (absent k h).elim⟩
      · change w.locals = b.locals at wl
        rw [← al, wl]
        exact be
    | Rabort a =>
      cases a with
      | Rtype_error => exact (good rfl).elim
      | Rtimeout_error | Rffi_error =>
        obtain ⟨sz,f,sm,p,h'⟩ := sw.2 t.stack e.1.len
        obtain ⟨w,hw,_,_,_,rw'⟩ := changeMetrics e c h'
        refine ⟨w, hw, Rel.trans ?_ rw', trivial⟩
        exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

def start (s : state α β) (args : List v) (ss : Option Nat) (a : spt v) (flag : Prop) :=
  call_env args ss (push_env a flag (dec_clock s))

variable {a b : spt v} {args : List v} {ss : Option Nat} {flag : Prop}

theorem startEntry (r : Rel s t l) : Entry (start s args ss a flag) (start t args ss b flag) := by
  unfold start
  apply enter (l := l)
  unfold push_env
  split
  · exact ⟨r.code, (dec r).clock, r.space, r.arch, r.ffi, r.refs, r.glob, r.len,
      congrArg Nat.succ r.len, r.comp, r.oracle, r.stamps, r.limits, r.sizes, r.ptr, r.env⟩
  · exact ⟨r.code, (dec r).clock, r.space, r.arch, r.ffi, r.refs, r.glob, r.handler,
      congrArg Nat.succ r.len, r.comp, r.oracle, r.stamps, r.limits, r.sizes, r.ptr, r.env⟩

theorem jumpStart :
    jump_exc (start s args ss a True) =
      some (restore (start s args ss a True) {s with locals := a}) := by
  have allLast (xs : List dataSem.stack) : LASTN xs.length xs = xs := by
    simp [LASTN, List.take_of_length_le]
  simp only [jump_exc, start, call_env, push_env, dec_clock, if_true, LENGTH,
    List.length_cons, Nat.lt_succ_self]
  rw [show s.stack.length + 1 = (dataSem.stack.Exc s.locals_size a s.handler :: s.stack).length from rfl,
    allLast]
  rfl

theorem jumpPlain :
    jump_exc (start s args ss a False) =
      jump_exc {start s args ss a False with stack := s.stack} := by
  have st : (start s args ss a False).stack = dataSem.stack.Env s.locals_size a :: s.stack := by
    simp [start, call_env, push_env, dec_clock]
  have hd : (start s args ss a False).handler = s.handler := by
    simp [start, call_env, push_env, dec_clock]
  unfold jump_exc
  dsimp only
  rw [st, hd]
  simp only [LENGTH, List.length_cons]
  by_cases h : s.handler < s.stack.length
  · rw [if_pos (by omega), if_pos h]
    simp only [LASTN, List.reverse_cons, List.take_append_of_le_length
      (show s.handler + 1 ≤ s.stack.reverse.length by simp; omega)]
  · rw [if_neg h]
    split
    · have eq : s.handler = s.stack.length := by omega
      rw [eq]
      simp [LASTN, List.take_of_length_le]
    · rfl

theorem pushJ (r : Rel s t l) (j : J s t LN) (he : Agree a b m) :
    J (start s args ss a flag) (start t args ss b flag) (if flag then m else LN) := by
  by_cases h : flag
  · rw [eq_true h, if_pos trivial]
    intro z hz
    rw [jumpStart] at hz
    cases hz
    exact ⟨_, jumpStart, r.handler, r.len, he⟩
  · rw [eq_false h, if_neg id]
    intro z hz
    rw [jumpPlain] at hz
    rw [jumpPlain]
    apply j.copy (u := {start s args ss a False with stack := s.stack})
      (w := {start t args ss b False with stack := t.stack}) rfl _ rfl _ z hz <;>
      simp [start, call_env, push_env, dec_clock]

theorem popBoth (r : Rel s t l) (he : Agree a b m) (rw' : Rel u w LN)
    {vs : List v} {live : num_set} (fr : Frames (start s args ss a flag) (start t args ss b flag)
      u w live (Rval vs)) :
    ∃ z y, pop_env u = some z ∧ pop_env w = some y ∧ Rel z y m := by
  obtain ⟨us,uh,ws,wh⟩ := fr
  unfold pop_env
  rw [us,ws]
  by_cases hf : flag
  · simp only [start, call_env, push_env, dec_clock, if_pos hf]
    exact ⟨_,_,rfl,rfl,restored rw' (u := {s with locals := a}) (w := {t with locals := b})
      r.handler r.len he⟩
  · simp only [start, call_env, push_env, dec_clock, if_neg hf]
    exact ⟨_,_,rfl,rfl,⟨rw'.code,rw'.clock,rw'.space,rw'.arch,rw'.ffi,rw'.refs,rw'.glob,
      rw'.handler,r.len,rw'.comp,rw'.oracle,rw'.stamps,rw'.limits,rw'.sizes,rw'.ptr,he⟩⟩

theorem catchJ (j : J s t LN) {z : v}
    (fr : Frames (start s args ss a True) (start t args ss b True) u w l (Rerr (Rraise z))) :
    J (set_var x z u) (set_var x z w) LN := by
  obtain ⟨_,p,q,hp,hq,us,uh,ws,wh⟩ := fr
  rw [jumpStart] at hp hq
  cases hp
  cases hq
  exact j.copy us uh ws wh

theorem timeout (r : Rel s t l) :
    Rel {s with locals := LN, stack := []} {t with locals := LN, stack := []} LN :=
  ⟨r.code,r.clock,r.space,r.arch,r.ffi,r.refs,r.glob,r.handler,rfl,r.comp,r.oracle,
    r.stamps,r.limits,r.sizes,r.ptr,fun _ _ => rfl⟩

-- Reuse the callee comparison for all continuations. A missing result is a type error.
theorem afterEval {c : prog} (e : Entry s t) (j : J s t m)
    (f g : Out α β → Out α β)
    (empty : ∀ a, (f (none,a)).1 = some (Rerr (Rabort Rtype_error)))
    (err : ∀ a, (f (some (Rerr (Rabort Rtype_error)),a)).1 = some (Rerr (Rabort Rtype_error)))
    (cont : ∀ q u w, Rel u w LN → Frames s t u w m q →
      Sim l (f (some q,u)) (g (some q,w))) :
    Sim l (f (evaluate (c,s))) (g (evaluate (c,t))) := by
  generalize h : evaluate (c,s) = p
  rcases p with ⟨_|q,u⟩
  · exact fun ne => (ne (empty u)).elim
  · by_cases hq : q = Rerr (Rabort Rtype_error)
    · subst q
      exact fun ne => (ne (err u)).elim
    obtain ⟨w,hw,r,fr⟩ := transfer e j h hq
    rw [hw]
    exact cont q u w r fr

def tailResult : Out α β → Out α β
  | (none,a) => (some (Rerr (Rabort Rtype_error)),a)
  | (some q,a) => (some q,a)

theorem tailSim {c : prog} (r : Rel s t m) (j : J s t LN) :
    Sim l (tailResult (evaluate (c,call_env args ss (dec_clock s))))
      (tailResult (evaluate (c,call_env args ss (dec_clock t)))) := by
  apply afterEval (enter (dec r) args ss) (j.copy rfl rfl rfl rfl) tailResult tailResult
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact fun _ _ _ h _ => done h

end Aux.M17PartX

