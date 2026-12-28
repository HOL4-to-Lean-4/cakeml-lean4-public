import CakeML.Aux.M19PartN.Runs

noncomputable section
open Classical HOL
namespace Aux.M19PartN
open semanticPrimitives (Rval Rerr Rabort Rraise Rtype_error Rtimeout_error Rffi_error)
open wordSem (Result Loc FinalFFI TimeOut NotEnoughSpace Exception)
open dataSem (initial_state data_lang_safe_for_space)
open backendProps (option_le)
open data_to_wordProof (get_limits)
variable {A C F : Type} [Nonempty A] [Nonempty C] [Nonempty F]

/-- The entry-call guarantee at every source clock, allowing the compiled
program extra clock ticks. -/
def Bridge (s : dataSem.state C F) (t : wordSem.state A C F) (n : Nat) (gc : Prop) :=
  ∀ k r u, de s n k = (r,u) → r ≠ some (Rerr (Rabort Rtype_error)) →
    ∃ ck v q, we t n (k+ck) = (q,v) ∧ option_le v.stack_max u.stack_max ∧
      (q = some NotEnoughSpace → isPREFIX v.ffi.io_events u.ffi.io_events ∧ (gc → ¬ u.safe_for_space)) ∧
      (q ≠ some NotEnoughSpace → v.ffi = u.ffi ∧
        match r with
        | none => q = none
        | some x =>
          match x with
          | .Rval _ => ∃ w, q = some (Result (Loc 1 0) w)
          | .Rerr e =>
            match e with
            | .Rraise _ => ∃ a b, q = some (Exception a b)
            | .Rabort a =>
              match a with
              | .Rffi_error f => q = some (FinalFFI f)
              | _ => q = some TimeOut)

variable {s : dataSem.state C F} {t : wordSem.state A C F} {start : Nat} {gc : Prop}

theorem transfer (pr : Prop) (h : (dt s start).run ≠ ffi.Fail) (b : Bridge s t start gc)
    (safe : pr → gc ∧ ∀ i, (de s start i).2.safe_for_space) :
    IN (wt t start).run (semanticsProps.extend_with_resource_limit' pr
      (INSERT (dt s start).run EMPTY)) := by
  apply Trace.transfer h
  intro i
  have ok : ¬dbad (de s start i).1 := Trace.valid h i
  generalize hu : de s start i = y
  obtain ⟨r,u⟩ := y
  rw [hu] at ok
  change ¬dbad r at ok
  obtain ⟨ck,v,q,hv,_,hs,hr⟩ := b i r u hu (by rintro rfl; exact ok (by simp [dbad]))
  refine ⟨i+ck,Nat.le_add_right ..,?_⟩
  simp only [dt, wt, hu, hv]
  by_cases e : q = some NotEnoughSpace
  · subst q
    refine ⟨id, .inr ⟨?_,rfl,(hs rfl).1⟩⟩
    intro hp
    have su := (safe hp).2 i
    rw [hu] at su
    exact (hs rfl).2 (safe hp).1 su
  obtain ⟨ef,eq⟩ := hr e
  rw [ef]
  suffices ¬ wbad q ∧ wout q = dout r from ⟨this.1,.inl ⟨this.2,rfl⟩⟩
  rcases r with _ | (vs | (v' | (_ | _ | f)))
  · exact (ok trivial).elim
  · obtain ⟨w,rfl⟩ := eq
    exact ⟨fun g => g rfl,rfl⟩
  · exact (ok (by simp [dbad])).elim
  · exact (ok (by simp [dbad])).elim
  · rw [eq]; exact ⟨id,rfl⟩
  · rw [eq]; exact ⟨id,rfl⟩

omit [Nonempty A] in
theorem stack_bound (h : (dt s start).run ≠ ffi.Fail) (b : Bridge s t start gc)
    (safe : ∀ i, (de s start i).2.safe_for_space)
    (lim : s.limits.stack_limit = t.stack_limit)
    (init : option_le s.stack_max (some s.limits.stack_limit)) :
    wordSem.word_lang_safe_for_space t start := by
  intro i r v hv
  have ok : ¬dbad (de s start i).1 := Trace.valid h i
  generalize hu : de s start i = y
  obtain ⟨q,u⟩ := y
  rw [hu] at ok
  obtain ⟨ck,w,p,hw,le,_,_⟩ := b i q u hu (by rintro rfl; exact ok (by simp [dbad]))
  have su := safe i
  rw [hu] at su
  have lt := dataProps.evaluate_stack_max_le_stack_limit (dp start) {s with clock := i} q u ⟨hu,su,init⟩
  rw [dataProps.evaluate_stack_limit _ _ _ _ hu] at lt
  have grow := wordProps.evaluate_stack_max_only_grows _ _ _ _ _ _ ck ⟨hv,hw⟩
  have bound := backendProps.option_le_trans _ _ _ ⟨grow,backendProps.option_le_trans _ _ _ ⟨le,lt⟩⟩
  rw [wordProps.evaluate_stack_limit _ _ _ _ hv]
  change ∃ m, v.stack_max = some m ∧ m ≤ t.stack_limit
  rw [← lim]
  change option_le v.stack_max (some s.limits.stack_limit) at bound
  cases e : v.stack_max <;> rw [e] at bound
  · exact False.elim bound
  · exact ⟨_,rfl,bound⟩

variable (f : ffi.ffi_state F) (code : spt (Nat × dataLang.prog × backend_common.metadata))
  (co : Nat → C × List (Nat × Nat × dataLang.prog × backend_common.metadata))
  (cc : C → List (Nat × Nat × dataLang.prog × backend_common.metadata) →
    Option (mlstring.mlstring × List (word (Fin 64)) × C))
  (pe : Nat → Nat → Prop) (aw : asm.arch_width) (lim : dataSem.limits) (fs : spt Nat) (n : Nat)

theorem safe_eval (ha : aw = if lim.arch_64_bit then asm.Arch64 else asm.Arch32)
    (hs : data_lang_safe_for_space f pe code lim fs n) (i : Nat) :
    (de (initial_state f code co cc pe aw True lim fs 0) n i).2.safe_for_space := by
  subst aw
  let a := if lim.arch_64_bit then asm.Arch64 else asm.Arch32
  let u : dataSem.state Unit F := initial_state f code ARB ARB pe a True lim fs i
  let v := initial_state f code co cc pe a True lim fs i
  have e : dataProps.cc_co_only_diff u v := by
    simp only [dataProps.cc_co_only_diff,u,v,initial_state,and_self]
  obtain ⟨w,hw,he⟩ := dataProps.evaluate_cc_co_only_diff (dp n) u _ _ v
    ⟨(Prod.eta (dataSem.evaluate (dp n,u))).symm,hs i,e⟩
  change (dataSem.evaluate (dp n,v)).2.safe_for_space
  rw [hw]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq,_⟩ := he
  exact eq.mp (hs i)

end Aux.M19PartN
