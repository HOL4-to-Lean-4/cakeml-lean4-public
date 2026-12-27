import CakeML.Aux.M20PartQ.Base
import CakeML.Aux.M4PartA.Limits

noncomputable section
namespace Aux.M20PartU
open Classical HOL stackSem
open stackLang (prog)
open backend_common (metadata)
open stack_rawcall (comp_top collect_info compile)
open sptree (lookup fromAList)

variable {α C F : Type}

theorem codesCompile (xs : List (Nat × prog × metadata))
    (ok : M20PartQ.Ok (collect_info xs LN) (fromAList xs))
    (dom : sptree.domain (fromAList (compile xs)) = sptree.domain (fromAList xs)) :
    M20PartQ.Codes (fromAList xs) (fromAList (compile xs)) := by
  refine ⟨dom, ?_⟩
  intro n b e
  refine ⟨collect_info xs LN, ok, ?_⟩
  clear ok dom
  rw [Aux.lookup_fromAList] at e ⊢
  unfold compile
  generalize collect_info xs LN = i
  induction xs with
  | nil => simp [ALOOKUP] at e
  | cons x xs ih =>
    obtain ⟨k,p,m⟩ := x
    by_cases h : k = n
    · simp [ALOOKUP,h] at e
      subst b
      simp [ALOOKUP,h]
    · simp [ALOOKUP,h] at e ⊢
      exact ih e

def run (p : prog) (s : state α C F) (k : Nat) :=
  let z := evaluate (p,{s with clock := k})
  (z.1, z.2.ffi.io_events)

def bad (r : Option (result α)) : Prop :=
  r ≠ some .TimeOut ∧ r ≠ some (.Result (.Loc 1 0)) ∧
  (∀ w, r ≠ some (.Halt (.Word w))) ∧ (∀ f, r ≠ some (.FinalFFI f))

def outcome (r : result α) (o : ffi.outcome) : Prop :=
  match r with
  | .FinalFFI e => o = .FFI_outcome e
  | .Halt w => o = if w = .Word 0 then .Success else .Resource_limit_hit
  | .Result _ => o = .Success
  | _ => False

def terminates (z : Option (result α) × List ffi.io_event) (b : ffi.behaviour) : Prop :=
  ∃ r o, z.1 = some r ∧ outcome r o ∧ b = .Terminate o z.2

theorem normalize (z : Option (result α) × state α C F) (P : result α → ffi.outcome → Prop)
    (b : ffi.behaviour) :
    (∃ t r o, z = (some r,t) ∧ P r o ∧ b = .Terminate o t.ffi.io_events) ↔
    (∃ r o, z.1 = some r ∧ P r o ∧ b = .Terminate o z.2.ffi.io_events) := by
  constructor
  · rintro ⟨t,r,o,rfl,h⟩
    exact ⟨r,o,rfl,h⟩
  · rintro ⟨r,o,e,h⟩
    exact ⟨z.2,r,o,by rw [← e],h⟩

theorem noBad (s : state α C F) (start : Nat) (h : semantics start s ≠ .Fail) :
    ¬∃ k, bad (run (.Call none (.inl start) none) s k).1 := by
  intro e
  apply h
  unfold semantics
  dsimp only
  exact if_pos e

theorem stable (p : prog) (s : state α C F) (k d : Nat)
    (nt : (run p s k).1 ≠ some .TimeOut) : run p s (k+d) = run p s k := by
  have e := stackProps.evaluate_add_clock p {s with clock := k} _ _ d (Prod.eta _).symm nt
  unfold run
  dsimp only at e ⊢
  rw [e]

theorem transfer (p : prog) (s t : state α C F)
    (sim : ∀ k, ∃ d, run p t (k+d) = run p s k)
    (P : Option (result α) × List ffi.io_event → Prop)
    (nt : ∀ z, P z → z.1 ≠ some .TimeOut) :
    (∃ k, P (run p t k)) ↔ (∃ k, P (run p s k)) := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨d,e⟩ := sim k
    rw [stable p t k d (nt _ h)] at e
    exact ⟨k,e ▸ h⟩
  · rintro ⟨k,h⟩
    obtain ⟨d,e⟩ := sim k
    exact ⟨k+d,by rw [e]; exact h⟩

theorem traces (p : prog) (s t : state α C F)
    (sim : ∀ k, ∃ d, run p t (k+d) = run p s k) :
    build_lprefix_lub (IMAGE (fun k => llist.fromList (run p t k).2) UNIV) =
    build_lprefix_lub (IMAGE (fun k => llist.fromList (run p s k).2) UNIV) := by
  apply M4PartA.lub_eq (fun k => (run p t k).2) (fun k => (run p s k).2)
  · intro k
    obtain ⟨d,e⟩ := sim k
    refine ⟨k, ?_⟩
    rw [← e]
    exact stackProps.evaluate_add_clock_io_events_mono p {t with clock := k} d
  · intro k
    obtain ⟨d,e⟩ := sim k
    refine ⟨k+d, ?_⟩
    rw [e]
    exact (Aux.isPREFIX_iff _ _).2 (List.prefix_refl _)

def observe (p : prog) (s : state α C F) : ffi.behaviour :=
  if ∃ k, bad (run p s k).1 then .Fail
  else
    match option_some (fun b => ∃ k, terminates (run p s k) b) with
    | some b => b
    | none => .Diverge (build_lprefix_lub (IMAGE (fun k => llist.fromList (run p s k).2) UNIV))

theorem observe_eq (start : Nat) (s : state α C F) :
    semantics start s = observe (.Call none (.inl start) none) s := by
  unfold semantics
  dsimp only
  simp only [normalize]
  rfl

theorem preserve (start : Nat) (s t : state α C F)
    (sim : ∀ k, ∃ d, run (.Call none (.inl start) none) t (k+d) =
      run (.Call none (.inl start) none) s k) :
    semantics start t = semantics start s := by
  let p := prog.Call none (.inl start) none
  have fail := transfer p s t sim (fun z => bad z.1) (fun _ h => h.1)
  have term : (fun b => ∃ k, terminates (run p t k) b) =
      (fun b => ∃ k, terminates (run p s k) b) := by
    funext b
    apply propext
    apply transfer p s t sim (fun z => terminates z b)
    rintro z ⟨r,o,e,h,_⟩ ht
    rw [ht] at e
    cases e
    exact h
  rw [observe_eq, observe_eq]
  change observe p t = observe p s
  unfold observe
  rw [term, traces p s t sim]
  simp only [fail]

end Aux.M20PartU
