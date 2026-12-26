import CakeML.Aux.M13PartN.Obs
import CakeML.Aux.M13PartN.Eval
import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.Semantics.WordProps

/- The word and stack semantics as observations, and their comparison from a one-clock simulation. -/
open Classical
noncomputable section
namespace Aux.M13PartN
open HOL ffi
open ffi.behaviour ffi.outcome
variable {α C D F : Type}

/-- Same function as the result translation of the main file. -/
def cres : wordSem.result α → stackSem.result α
  | .Result w _ => .Result w
  | .Exception w _ => .Exception w
  | .TimeOut => .TimeOut
  | .NotEnoughSpace => .Halt (wordSem.Word 1)
  | .FinalFFI f => .FinalFFI f
  | .Break k => .Break k
  | .Continue k => .Continue k
  | .Error => .Error

def wout : Option (wordSem.result α) → Option outcome
  | some (.FinalFFI e) => some (FFI_outcome e)
  | some (.Result _ _) => some Success
  | some .NotEnoughSpace => some Resource_limit_hit
  | _ => none

def sout : Option (stackSem.result α) → Option outcome
  | some (.FinalFFI e) => some (FFI_outcome e)
  | some (.Halt w) => some (if w = .Word 0 then Success else Resource_limit_hit)
  | some (.Result _) => some Success
  | _ => none

def wev (s : wordSem.state α D F) (start k : Nat) :=
  wordSem.evaluate (.Call none (some start) [0] none, {s with clock := k})

def sev (t : stackSem.state α C F) (start k : Nat) :=
  stackSem.evaluate (.Call none (.inl start) none, {t with clock := k})

def wrun (s : wordSem.state α D F) (start : Nat) : Run :=
  fun k => (wout (wev s start k).1, (wev s start k).2.ffi.io_events)

def srun (t : stackSem.state α C F) (start : Nat) : Run :=
  fun k => (sout (sev t start k).1, (sev t start k).2.ffi.io_events)

def wgood (r : Option (wordSem.result α)) : Prop :=
  (∃ ys, r = some (.Result (.Loc 1 0) ys)) ∨ r = some .TimeOut ∨ r = some .NotEnoughSpace ∨
    ∃ e, r = some (.FinalFFI e)

def sgood (r : Option (stackSem.result α)) : Prop :=
  r = some .TimeOut ∨ r = some (.Result (.Loc 1 0)) ∨ (∃ w, r = some (.Halt (.Word w))) ∨
    ∃ e, r = some (.FinalFFI e)

theorem wsem {s : wordSem.state α D F} {start : Nat} (h : wordSem.semantics s start ≠ Fail) :
    wordSem.semantics s start = obs (wrun s start) ∧ ∀ k, wgood (wev s start k).1 := by
  unfold wordSem.semantics at h ⊢
  dsimp only at h ⊢
  split at h
  · exact (h rfl).elim
  · rename_i hf
    rw [if_neg hf]
    constructor
    · have e : term (wrun s start) = (fun res => ∃ (k : Nat) (t : wordSem.state α D F)
          (r : Option (wordSem.result α)) (oc : outcome),
          wordSem.evaluate (.Call none (some start) [0] none, { s with clock := k }) = (r,t) ∧
          (match r with
           | some (.FinalFFI e) => oc = FFI_outcome e
           | some (.Result _ _) => oc = Success
           | some .NotEnoughSpace => oc = Resource_limit_hit
           | _ => False) ∧ res = Terminate oc t.ffi.io_events) := by
        funext b
        apply propext
        constructor
        · rintro ⟨k, oc, h1, h2⟩
          refine ⟨k, _, _, oc, rfl, ?_, h2⟩
          change wout (wordSem.evaluate (.Call none (some start) [0] none, { s with clock := k })).1 = _ at h1
          revert h1
          generalize (wordSem.evaluate (.Call none (some start) [0] none, { s with clock := k })).1 = r
          intro h1
          rcases r with _ | r
          · cases h1
          · cases r <;> simp [wout] at h1 ⊢ <;> exact h1.symm
        · rintro ⟨k, t, r, oc, h1, h2, h3⟩
          refine ⟨k, oc, ?_, ?_⟩
          · change wout (wordSem.evaluate (.Call none (some start) [0] none, { s with clock := k })).1 = _
            rw [h1]
            rcases r with _ | r
            · cases h2
            · cases r <;> simp [wout] at h2 ⊢ <;> exact h2.symm
          · change _ = Terminate oc
              (wordSem.evaluate (.Call none (some start) [0] none, { s with clock := k })).2.ffi.io_events
            rw [h1]
            exact h3
      unfold obs
      rw [e]
      rfl
    · intro k
      have hk := fun x => hf ⟨k, x⟩
      have nb := word_call_none (some start) [0] none { s with clock := k } _ _ rfl
      change wgood (wordSem.evaluate (.Call none (some start) [0] none, { s with clock := k })).1
      revert hk nb
      generalize (wordSem.evaluate (.Call none (some start) [0] none, { s with clock := k })).1 = r
      intro hk nb
      rcases r with _ | r
      · exact (hk trivial).elim
      · cases r with
        | Result w ys =>
          have : w = .Loc 1 0 := Classical.byContradiction hk
          subst this
          exact .inl ⟨ys, rfl⟩
        | Exception => exact (hk trivial).elim
        | Error => exact (hk trivial).elim
        | Break => exact (nb trivial).elim
        | Continue => exact (nb trivial).elim
        | TimeOut => exact .inr (.inl rfl)
        | NotEnoughSpace => exact .inr (.inr (.inl rfl))
        | FinalFFI e => exact .inr (.inr (.inr ⟨e, rfl⟩))

theorem ssem {t : stackSem.state α C F} {start : Nat} (h : ∀ k, sgood (sev t start k).1) :
    stackSem.semantics start t = obs (srun t start) := by
  unfold stackSem.semantics
  dsimp only
  rw [if_neg]
  · have e : term (srun t start) = (fun res => ∃ (k : Nat) (t1 : stackSem.state α C F)
        (r : stackSem.result α) (outcome : outcome),
        stackSem.evaluate (.Call none (.inl start) none, {t with clock := k}) = (some r,t1) ∧
        (match r with
         | .FinalFFI e => outcome = .FFI_outcome e
         | .Halt w => outcome = if w = .Word 0 then .Success else .Resource_limit_hit
         | .Result _ => outcome = .Success
         | _ => False) ∧ res = .Terminate outcome t1.ffi.io_events) := by
      funext b
      apply propext
      constructor
      · rintro ⟨k, oc, h1, h2⟩
        change sout (stackSem.evaluate (.Call none (.inl start) none, {t with clock := k})).1 = _ at h1
        change b = Terminate oc
          (stackSem.evaluate (.Call none (.inl start) none, {t with clock := k})).2.ffi.io_events at h2
        cases e : stackSem.evaluate (.Call none (.inl start) none, {t with clock := k}) with
        | mk r t1 =>
          rw [e] at h1 h2
          rcases r with _ | r
          · cases h1
          · refine ⟨k, t1, r, oc, e, ?_, h2⟩
            cases r <;> simp [sout] at h1 ⊢ <;> exact h1.symm
      · rintro ⟨k, t1, r, oc, h1, h2, h3⟩
        refine ⟨k, oc, ?_, ?_⟩
        · change sout (stackSem.evaluate (.Call none (.inl start) none, {t with clock := k})).1 = _
          rw [h1]
          cases r <;> simp [sout] at h2 ⊢ <;> exact h2.symm
        · change _ = Terminate oc
            (stackSem.evaluate (.Call none (.inl start) none, {t with clock := k})).2.ffi.io_events
          rw [h1]
          exact h3
    unfold obs
    rw [e]
    rfl
  · rintro ⟨k, h1, h2, h3, h4⟩
    rcases h k with e | e | ⟨w, e⟩ | ⟨w, e⟩
    · exact h1 e
    · exact h2 e
    · exact h3 w e
    · exact h4 w e

/-- The comparison. Stability and monotonicity of the stack run are hypotheses. -/
theorem sem_main {s : wordSem.state α D F} {t : stackSem.state α C F} {start : Nat}
    (ne : (1 : word α) ≠ 0 ∧ (2 : word α) ≠ 0)
    (step : ∀ k, (wev s start k).1 ≠ some .Error → ∃ c,
      if (wev s start k).1.map cres = (sev t start (k+c)).1
      then (wev s start k).2.ffi = (sev t start (k+c)).2.ffi
      else (sev t start (k+c)).1 = some (.Halt (.Word 2)) ∧
        isPREFIX (sev t start (k+c)).2.ffi.io_events (wev s start k).2.ffi.io_events ∧
        (wev s start k).2.stack_max.getD ((wev s start k).2.stack_limit+1) > (wev s start k).2.stack_limit)
    (stab : ∀ k c, (sev t start k).1 ≠ some .TimeOut →
      (sev t start (k+c)).1 = (sev t start k).1 ∧ (sev t start (k+c)).2.ffi = (sev t start k).2.ffi)
    (monof : ∀ k c, isPREFIX (wev s start k).2.ffi.io_events (wev s start (k+c)).2.ffi.io_events)
    (monog : ∀ k c, isPREFIX (sev t start k).2.ffi.io_events (sev t start (k+c)).2.ffi.io_events)
    (nf : wordSem.semantics s start ≠ Fail) :
    stackSem.semantics start t = wordSem.semantics s start ∨
    ((∃ k, (wev s start k).2.stack_max.getD ((wev s start k).2.stack_limit+1) > (wev s start k).2.stack_limit) ∧
      semanticsProps.extend_with_resource_limit (INSERT (wordSem.semantics s start) EMPTY)
        (stackSem.semantics start t)) := by
  obtain ⟨hw, good⟩ := wsem nf
  have n1 : (wordSem.word_loc.Word (1 : word α)) ≠ .Word 0 := fun h => ne.1 (wordSem.word_loc.Word.inj h)
  have n2 : (wordSem.word_loc.Word (2 : word α)) ≠ .Word 0 := fun h => ne.2 (wordSem.word_loc.Word.inj h)
  have step' : ∀ k, ∃ c, sgood (sev t start (k+c)).1 ∧ (wrun s start k = srun t start (k+c) ∨
      ((wev s start k).2.stack_max.getD ((wev s start k).2.stack_limit+1) > (wev s start k).2.stack_limit ∧
       (srun t start (k+c)).1 = some Resource_limit_hit ∧
       isPREFIX (srun t start (k+c)).2 (wrun s start k).2)) := by
    intro k
    have g := good k
    obtain ⟨c, hc⟩ := step k (by
      rcases g with ⟨_, e⟩ | e | e | ⟨_, e⟩ <;> rw [e] <;> simp)
    refine ⟨c, ?_⟩
    split at hc
    · rename_i e
      have key : sgood (sev t start (k+c)).1 ∧ wout (wev s start k).1 = sout (sev t start (k+c)).1 := by
        rw [← e]
        rcases g with ⟨_, e⟩ | e | e | ⟨_, e⟩ <;> rw [e]
        · exact ⟨.inr (.inl rfl), rfl⟩
        · exact ⟨.inl rfl, rfl⟩
        · exact ⟨.inr (.inr (.inl ⟨_, rfl⟩)), congrArg some (if_neg n1).symm⟩
        · exact ⟨.inr (.inr (.inr ⟨_, rfl⟩)), rfl⟩
      exact ⟨key.1, .inl (Prod.ext key.2 (by change _ = _; unfold wrun srun; dsimp only; rw [hc]))⟩
    · obtain ⟨h1, h2, h3⟩ := hc
      refine ⟨by rw [h1]; exact .inr (.inr (.inl ⟨_, rfl⟩)), .inr ⟨h3, ?_, h2⟩⟩
      change sout (sev t start (k+c)).1 = _
      rw [h1]
      exact congrArg some (if_neg n2)
  have sg : ∀ k, sgood (sev t start k).1 := by
    intro k
    by_cases h : (sev t start k).1 = some .TimeOut
    · exact .inl h
    · obtain ⟨c, hc, _⟩ := step' k
      rw [(stab k c h).1] at hc
      exact hc
  rw [hw, ssem sg]
  apply obs_sim (fun k => ⟨_, (step' k).choose_spec.2⟩) _ monof monog
  intro k c h
  have := stab k c (by
    intro e
    apply h
    change sout (sev t start k).1 = none
    rw [e]
    rfl)
  exact Prod.ext (congrArg sout this.1) (congrArg (fun x => x.io_events) this.2)

theorem one_two_ne (h : 8 ≤ dimindex α) : (1 : word α) ≠ 0 ∧ (2 : word α) ≠ 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    have p : 2^1 ≤ 2 ^ dimindex α := Nat.pow_le_pow_right (by decide) (by omega)
    simp at this
    omega
  · intro h
    have := congrArg BitVec.toNat h
    have p : 2^2 ≤ 2 ^ dimindex α := Nat.pow_le_pow_right (by decide) (by omega)
    simp at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega

/-- As `sem_main`, with the clock facts of the two languages filled in. -/
theorem sem_glue {s : wordSem.state α D F} {t : stackSem.state α C F} {start : Nat}
    (hd : 8 ≤ dimindex α)
    (step : ∀ k, (wev s start k).1 ≠ some .Error → ∃ c,
      if (wev s start k).1.map cres = (sev t start (k+c)).1
      then (wev s start k).2.ffi = (sev t start (k+c)).2.ffi
      else (sev t start (k+c)).1 = some (.Halt (.Word 2)) ∧
        isPREFIX (sev t start (k+c)).2.ffi.io_events (wev s start k).2.ffi.io_events ∧
        (wev s start k).2.stack_max.getD ((wev s start k).2.stack_limit+1) > (wev s start k).2.stack_limit)
    (nf : wordSem.semantics s start ≠ Fail) :
    stackSem.semantics start t = wordSem.semantics s start ∨
    ((∃ k, (wev s start k).2.stack_max.getD ((wev s start k).2.stack_limit+1) > (wev s start k).2.stack_limit) ∧
      semanticsProps.extend_with_resource_limit (INSERT (wordSem.semantics s start) EMPTY)
        (stackSem.semantics start t)) := by
  haveI : Nonempty D := ⟨(s.compile_oracle 0).1⟩
  haveI : Nonempty F := ⟨s.ffi.ffi_state⟩
  refine sem_main (one_two_ne hd) step ?_ ?_ ?_ nf
  · intro k c h
    have := stackProps.evaluate_add_clock (.Call none (.inl start) none) {t with clock := k} _ _ c rfl h
    have h1 := congrArg Prod.fst this
    have h2 := congrArg (fun x => x.2.ffi) this
    exact ⟨h1, h2⟩
  · intro k c
    exact wordProps.evaluate_add_clock_io_events_mono (.Call none (some start) [0] none) {s with clock := k} c
  · intro k c
    exact stackProps.evaluate_add_clock_io_events_mono (.Call none (.inl start) none) {t with clock := k} c

end Aux.M13PartN
