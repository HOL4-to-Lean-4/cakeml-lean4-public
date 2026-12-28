import CakeML.Aux.M19PartN.Traces

noncomputable section
open Classical HOL
namespace Aux.M19PartN
open ffi (outcome behaviour io_event Fail Terminate Diverge Success FFI_outcome Resource_limit_hit)
open semanticPrimitives (Rval Rerr Rabort Rraise Rtype_error Rtimeout_error Rffi_error)
open wordSem (Result Loc FinalFFI TimeOut NotEnoughSpace)
open dataSem (initial_state)
variable {A C F : Type} [Nonempty A] [Nonempty C] [Nonempty F]

abbrev DR := Option (semanticPrimitives.result (List dataSem.v) dataSem.v)
abbrev dp (n : Nat) := dataLang.Call none (some n) [] none
abbrev wp (n : Nat) := wordLang.Call none (some n) [0] none

def dbad (r : DR) : Prop :=
  match r with
  | none => True
  | some x =>
    match x with
    | .Rval _ => False
    | .Rerr e => ¬e = Rabort Rtimeout_error ∧ ∀ f, ¬e = Rabort (Rffi_error f)

def dout : DR → Option outcome
  | some (.Rval _) => some Success
  | some (.Rerr (.Rabort (.Rffi_error e))) => some (FFI_outcome e)
  | _ => none

def wbad (r : Option (wordSem.result A)) : Prop :=
  match r with
  | some (.Exception _ _) => True
  | some (.Result ret _) => ret ≠ .Loc 1 0
  | some .Error | none => True
  | _ => False

def wout : Option (wordSem.result A) → Option outcome
  | some (.Result _ _) => some Success
  | some (.FinalFFI e) => some (FFI_outcome e)
  | some .NotEnoughSpace => some Resource_limit_hit
  | _ => none

abbrev de (s : dataSem.state C F) (n k : Nat) := dataSem.evaluate (dp n,{s with clock := k})
abbrev we (t : wordSem.state A C F) (n k : Nat) := wordSem.evaluate (wp n,{t with clock := k})

omit [Nonempty C] [Nonempty F] in
theorem dshift (s : dataSem.state C F) (n i j : Nat) (h : i ≤ j)
    (e : (de s n i).1 ≠ some (Rerr (Rabort Rtimeout_error))) :
    (de s n j).1 = (de s n i).1 ∧ (de s n j).2.ffi = (de s n i).2.ffi := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have p := dataProps.evaluate_add_clock (dp n) {s with clock := i} _ _
    ⟨(Prod.eta (de s n i)).symm, e⟩ k
  have a := congrArg Prod.fst p
  have b := congrArg (fun q => q.2.ffi) p
  exact ⟨a,b⟩

omit [Nonempty A] in
theorem wshift (t : wordSem.state A C F) (n i j : Nat) (h : i ≤ j)
    (e : (we t n i).1 ≠ some TimeOut) :
    (we t n j).1 = (we t n i).1 ∧ (we t n j).2.ffi = (we t n i).2.ffi := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have p := wordProps.evaluate_add_clock (wp n) {t with clock := i} _ _ k
    ⟨(Prod.eta (we t n i)).symm, e⟩
  have a := congrArg Prod.fst p
  have b := congrArg (fun q => q.2.ffi) p
  exact ⟨a,b⟩

def dt (s : dataSem.state C F) (n : Nat) : Trace where
  bad k := dbad (de s n k).1
  out k := dout (de s n k).1
  io k := (de s n k).2.ffi.io_events
  grows := by
    intro i j h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact dataProps.evaluate_add_clock_io_events_mono (dp n) {s with clock := i} k
  failure := by
    intro i j h g
    rw [(dshift s n i j h (by intro e; rw [e] at g; exact g.1 rfl)).1]
    exact g
  stable := by
    intro i j o h g
    obtain ⟨a,b⟩ := dshift s n i j h (by intro e; rw [e] at g; cases g)
    rw [a,b]
    exact ⟨g,rfl⟩

def wt (t : wordSem.state A C F) (n : Nat) : Trace where
  bad k := wbad (we t n k).1
  out k := wout (we t n k).1
  io k := (we t n k).2.ffi.io_events
  grows := by
    intro i j h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact wordProps.evaluate_add_clock_io_events_mono (wp n) {t with clock := i} k
  failure := by
    intro i j h g
    rw [(wshift t n i j h (by intro e; rw [e] at g; exact g)).1]
    exact g
  stable := by
    intro i j o h g
    obtain ⟨a,b⟩ := wshift t n i j h (by intro e; rw [e] at g; cases g)
    rw [a,b]
    exact ⟨g,rfl⟩

theorem wsem (t : wordSem.state A C F) (n : Nat) : wordSem.semantics t n = (wt t n).run := by
  unfold wordSem.semantics Trace.run
  dsimp only
  congr 1
  · generalize hb : option_some (wt t n).ends = z
    have eq : (fun res => ∃ (k : Nat) (s : wordSem.state A C F) (r : Option (wordSem.result A)) (oc : outcome),
        we t n k = (r,s) ∧
        (match r with
         | some (.FinalFFI e) => oc = FFI_outcome e
         | some (.Result _ _) => oc = Success
         | some .NotEnoughSpace => oc = Resource_limit_hit
         | _ => False) ∧ res = Terminate oc s.ffi.io_events) = (wt t n).ends := by
      funext b
      apply propext
      constructor
      · rintro ⟨k,s,r,o,h,g,rfl⟩
        refine ⟨k,o,?_⟩
        change wout (we t n k).1 = _ ∧ _ = Terminate _ (we t n k).2.ffi.io_events
        rw [h]
        rcases r with _ | r
        · exact g.elim
        cases r <;> simp_all only [wout, and_true] <;> first | contradiction | exact g.symm
      · rintro ⟨k,o,h,rfl⟩
        refine ⟨k,_,_,o,(Prod.eta (we t n k)).symm,?_,rfl⟩
        change wout (we t n k).1 = _ at h
        generalize (we t n k).1 = r at *
        rcases r with _ | r
        · cases h
        cases r <;> simp [wout] at h ⊢ <;> exact h.symm
    erw [(congrArg option_some eq).trans hb]
    cases z <;> rfl

variable (f : ffi.ffi_state F) (code : spt (Nat × dataLang.prog × backend_common.metadata))
  (co : Nat → C × List (Nat × Nat × dataLang.prog × backend_common.metadata))
  (cc : C → List (Nat × Nat × dataLang.prog × backend_common.metadata) →
    Option (mlstring.mlstring × List (word (Fin 64)) × C))
  (pe : Nat → Nat → Prop) (aw : asm.arch_width) (lim : dataSem.limits) (fs : spt Nat) (n : Nat)

theorem dsem : dataSem.semantics f code co cc pe aw lim fs n =
    (dt (initial_state f code co cc pe aw True lim fs 0) n).run := by
  let s := initial_state f code co cc pe aw True lim fs 0
  have eq : (fun res => ∃ k u r oc, de s n k = (some r,u) ∧
      (match r with
       | .Rval _ => oc = Success
       | .Rerr e => match e with
         | .Rraise _ => False
         | .Rabort a => match a with
           | .Rffi_error f => oc = FFI_outcome f
           | _ => False) ∧ res = Terminate oc u.ffi.io_events) = (dt s n).ends := by
    funext b
    apply propext
    constructor
    · rintro ⟨k,u,r,o,h,g,rfl⟩
      refine ⟨k,o,?_⟩
      change dout (de s n k).1 = _ ∧ _ = Terminate _ (de s n k).2.ffi.io_events
      rw [h]
      rcases r with vs | (v | (_ | _ | f)) <;> first | exact False.elim g | exact ⟨congrArg some g.symm,rfl⟩
    · rintro ⟨k,o,h,rfl⟩
      change dout (de s n k).1 = _ at h
      change ∃ _ _ _ _, _ ∧ _ ∧ Terminate o (de s n k).2.ffi.io_events = _
      generalize e : de s n k = p at h ⊢
      rcases p with ⟨_ | (vs | (v | (_ | _ | f))),u⟩ <;> simp [dout] at h
      · exact ⟨k,u,_,o,e,h.symm,rfl⟩
      · exact ⟨k,u,_,o,e,h.symm,rfl⟩
  unfold dataSem.semantics Trace.run
  dsimp only
  rw [← eq]
  rfl

end Aux.M19PartN
