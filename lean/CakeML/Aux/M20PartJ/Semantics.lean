import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackRemove
import CakeML.Aux.PartA.Spt

open Classical HOL asm backend_common stackLang stackProps stack_remove
noncomputable section
namespace Aux.M20PartJ
set_option linter.unusedSimpArgs false

open stackSem
variable {α C F : Type}
abbrev Outcome (α C F : Type) := Option (result α) × state α C F

def fails (x : Outcome α C F) :=
  x.1 ≠ some .TimeOut ∧ x.1 ≠ some (.Result (.Loc 1 0)) ∧
  (∀ w, x.1 ≠ some (.Halt (.Word w))) ∧ (∀ f, x.1 ≠ some (.FinalFFI f))

def ends (res : ffi.behaviour) (x : Outcome α C F) : Prop :=
  ∃ t r outcome, x = (some r,t) ∧
    (match r with
     | .FinalFFI e => outcome = .FFI_outcome e
     | .Halt w => outcome = if w = .Word 0 then .Success else .Resource_limit_hit
     | .Result _ => outcome = .Success
     | _ => False) ∧ res = .Terminate outcome t.ffi.io_events

def observe (e : Nat → Outcome α C F) : ffi.behaviour :=
  if ∃ k, fails (e k) then .Fail
  else
    match HOL.option_some (fun res => ∃ k, ends res (e k)) with
    | some res => res
    | none => .Diverge (HOL.build_lprefix_lub
        (HOL.IMAGE (fun k => HOL.llist.fromList (e k).2.ffi.io_events) HOL.UNIV))

theorem observe_eq (e f : Nat → Outcome α C F)
    (hz : (e 0).1 = some .TimeOut) (hf : (e 0).2.ffi = (f 0).2.ffi)
    (he : ∀ k, e (k+1) = f k) : observe e = observe f := by
  have ex (P : Outcome α C F → Prop) (h : ¬P (e 0)) :
      (∃ k, P (e k)) = (∃ k, P (f k)) := by
    apply propext
    constructor
    · rintro ⟨_|k,hk⟩
      · exact (h hk).elim
      · exact ⟨k, he k ▸ hk⟩
    · rintro ⟨k,hk⟩
      exact ⟨k+1, by rw [he]; exact hk⟩
  have et : (fun r => ∃ k, ends r (e k)) = (fun r => ∃ k, ends r (f k)) := by
    funext r
    apply ex
    rintro ⟨t, v, o, h, ht, _⟩
    rw [h] at hz
    cases hz
    exact ht
  have ei : IMAGE (fun k => HOL.llist.fromList (e k).2.ffi.io_events) UNIV =
      IMAGE (fun k => HOL.llist.fromList (f k).2.ffi.io_events) UNIV := by
    funext x
    apply propext
    constructor
    · rintro ⟨_|k,h,_⟩
      · exact ⟨0, by dsimp only; rw [← hf]; exact h, trivial⟩
      · exact ⟨k, by dsimp only; rw [← he]; exact h, trivial⟩
    · rintro ⟨k,h,_⟩
      exact ⟨k+1, by dsimp only; rw [he]; exact h, trivial⟩
  unfold observe
  rw [ex fails (fun h => h.1 hz), et, ei]

def wrap (k : Nat) (x : Outcome α C F) : Outcome α C F :=
  (if bad_fun_return x.1 then some .Error else x.1, {x.2 with clock := min k x.2.clock})

def run (s : state α C F) (n k : Nat) : Outcome α C F :=
  evaluate (.Call none (.inl n) none, {s with clock := k})

theorem run_step (s : state α C F) (n k : Nat) :
    run s n k =
      match sptree.lookup n s.code with
      | none => (some .Error, {s with clock := k})
      | some (p,_) =>
        if k = 0 then (some .TimeOut,empty_env {s with clock := k})
        else wrap (k-1) (evaluate (p,{s with clock := k-1})) := by
  unfold run
  rw [evaluate]
  simp only [find_code]
  cases sptree.lookup n s.code with
  | none => rfl
  | some z =>
    rcases z with ⟨p,md⟩
    simp only [Option.map_some, Option.isSome_none, Bool.false_eq_true, if_false, dec_clock]
    split
    · rfl
    · simp only [wrap,fix_clock]
      split <;> rfl

theorem wrap_run (s : state α C F) (n k : Nat) : wrap k (run s n k) = run s n k := by
  rw [run_step]
  cases sptree.lookup n s.code with
  | none => simp [wrap, bad_fun_return]
  | some z =>
    rcases z with ⟨p,md⟩
    simp only
    split
    · simp [wrap, bad_fun_return, empty_env]
    · generalize evaluate (p, {s with clock := k - 1}) = x
      obtain ⟨v,t⟩ := x
      have h : min k (min (k - 1) t.clock) = min (k - 1) t.clock := by omega
      simp only [wrap, h]
      split
      · simp [bad_fun_return]
      · simp_all only [if_neg]

theorem init_run (s t : state α C F) (p : prog) (start : Nat) (md : metadata)
    (h : sptree.lookup 0 s.code = some (.Seq p (.Call none (.inl start) none), md))
    (hi : ∀ k, evaluate (p,{s with clock := k}) = (none,{t with clock := k}))
    (hf : t.ffi = s.ffi) : semantics 0 s = semantics start t := by
  change observe (run s 0) = observe (run t start)
  apply observe_eq
  · rw [run_step, h]
    simp
  · rw [run_step, run_step, h]
    cases sptree.lookup start t.code <;> simp [empty_env,hf]
  · intro k
    rw [run_step, h]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [evaluate]
    simp only [hi, fix_clock, Nat.min_self, if_true]
    exact wrap_run t start k

end Aux.M20PartJ
