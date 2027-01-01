import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Backend.Proofs.BackendItreeProofDefs
import CakeML.Prelude.Itree
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.Semantics.TargetProps
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Backend.Proofs.BackendProof
import CakeML.Semantics.Proofs.PrimSemEnv
import CakeML.Semantics.AltSemantics.Proofs.AltSemantics
import CakeML.Compiler.Backend.Semantics.TargetItreeProps
import CakeML.Compiler.Backend.Semantics.TargetItreeEquiv
import CakeML.Semantics.AltSemantics.ItreeSemantics
import CakeML.Semantics.AltSemantics.Proofs.ItreeSemanticsProps
import CakeML.Semantics.AltSemantics.Proofs.ItreeSemanticsEquiv
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Backend
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Semantics
import CakeML.Compiler.Backend.StackToLab
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.Compiler.Backend.Semantics.TargetItreeSem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace backend_itreeProof
open HOL
open asm (asm_config)
open ast (dec)
open backend (compile)
open backendProof (backend_config_ok heap_regs mc_init_ok)
open ffi (FFI_diverged FFI_failed Fail Oracle_final Oracle_return Resource_limit_hit Terminate behaviour ffi_outcome ffi_state ffiname io_event oracle_result outcome)
open itree (Ret Vis itree)
open itree_semantics (Error itree_semantics safe_itree)
open itree_semanticsEquiv (itree_of)
open itree_semanticsProps (trace_prefix)
open lab_to_target (shmem_info_num)
open lab_to_targetProof (mc_conf_ok)
open semanticPrimitives (sem_env source_eval_state state v)
open semantics (semantics_determ)
open semanticsProps (extend_with_resource_limit')
open targetSem (installed machine_config machine_sem)
open target_itreeSem (machine_sem_itree)

open itree_semanticsProps (trace_prefix_SOME_mono trace_prefix_prefix)
open semanticsProps (isPREFIX_IMP_LPREFIX)
open alt_semantics (itree_semantics)
open targetProps (machine_sem_total)
open target_itreeEquiv (itree_machine_semantics)
open ffi (Diverge Success)
open primTypes (prim_sem_env)
open primSemEnv (prim_sem_env_eq)
open itree_semanticsEquiv (start_dstate start_env)
open backendProof (compile_correct_determ)

/-- An FFI call: its name, its configuration and the bytes that it sends. -/
abbrev ffi_call := ffiname × List (word (Fin 8)) × List (word (Fin 8))
/-- What the outside world answers: a final outcome or bytes. -/
abbrev ffi_input := ffi_outcome ⊕ List (word (Fin 8))

/-! Facts about interaction trees. -/

section trees
variable {A E R : Type} [Nonempty R]

theorem itree_cases (t : itree A E R) : (∃ r, t = Ret r) ∨ t = itree.Div ∨ ∃ e g, t = Vis e g := by
  have ext {s t : itree A E R} (h : s.obs = t.obs) : s = t := by cases s; cases t; cases h; rfl
  cases h : t.obs [] with
  | Return r =>
    refine .inl ⟨r, ext (funext fun p => ?_)⟩
    cases p with
    | nil => exact h
    | cons a p => exact t.valid [] a p (by simp [h])
  | Stuck =>
    refine .inr (.inl (ext (funext fun p => ?_)))
    cases p with
    | nil => exact h
    | cons a p => exact t.valid [] a p (by simp [h])
  | Event e =>
    refine .inr (.inr ⟨e, fun a => ⟨fun p => t.obs (a :: p), fun p => t.valid (a :: p)⟩, ext (funext fun p => ?_)⟩)
    cases p with
    | nil => exact h
    | cons a p => rfl

theorem Ret_11 (r s : R) : (Ret r : itree A E R) = Ret s ↔ r = s :=
  ⟨fun h => by simpa [Ret] using congrArg (fun t => t.obs []) h, fun h => h ▸ rfl⟩
theorem Ret_Div (r : R) : (Ret r : itree A E R) ≠ itree.Div :=
  fun h => by simpa [Ret, itree.Div] using congrArg (fun t => t.obs []) h
theorem Ret_Vis (r : R) (e : E) (g : A → itree A E R) : (Ret r : itree A E R) ≠ Vis e g :=
  fun h => by simpa [Ret, Vis] using congrArg (fun t => t.obs []) h
theorem Div_Vis (e : E) (g : A → itree A E R) : (itree.Div : itree A E R) ≠ Vis e g :=
  fun h => by simpa [itree.Div, Vis] using congrArg (fun t => t.obs []) h
theorem Vis_11 (e e' : E) (g g' : A → itree A E R) : Vis e g = Vis e' g' ↔ e = e' ∧ g = g' := by
  refine ⟨fun h => ⟨by simpa [Vis] using congrArg (fun t => t.obs []) h, funext fun a => ?_⟩, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  have h := congrArg (fun t => fun p => t.obs (a :: p)) h
  have ext {s t : itree A E R} (h : s.obs = t.obs) : s = t := by cases s; cases t; cases h; rfl
  exact ext h
end trees

attribute [local simp] Ret_11 Vis_11 Ret_Div Ret_Vis Div_Vis
@[local simp] theorem Div_Ret {A E R : Type} [Nonempty R] (r : R) : (itree.Div : itree A E R) ≠ Ret r := (Ret_Div r).symm
@[local simp] theorem Vis_Ret {A E R : Type} [Nonempty R] (r : R) (e : E) (g : A → itree A E R) : Vis e g ≠ Ret r := (Ret_Vis r e g).symm
@[local simp] theorem Vis_Div {A E R : Type} [Nonempty R] (e : E) (g : A → itree A E R) : Vis e g ≠ itree.Div := (Div_Vis e g).symm

/- HOL4: bisimilar_up_to_oom exact P a b ⇔ prune P exact a b -/
theorem prune_eq_bisimilar_up_to_oom {α β : Type} [Nonempty α] [Nonempty β] (exact : Prop) (P : α → Prop) (a : itree α β itree_semantics.result) (b : itree α β target_itreeSem.result) :
    bisimilar_up_to_oom exact P a b = prune P exact a b := by
  refine propext ⟨fun h => ?_, fun h xs => ?_⟩
  · refine prune.coinduct P (fun exact a b => bisimilar_up_to_oom exact P a b) (fun exact a b h => ?_) exact a b h
    have h0 := h [] trivial
    rw [same_up_to_oom] at h0
    rcases h0 with h0 | h0 | h0 | ⟨hex, h0⟩ | h0 | ⟨d, f, g, rfl, rfl, -⟩
    · exact .inl h0
    · exact .inr (.inl h0)
    · exact .inr (.inr (.inl h0))
    · exact .inr (.inr (.inr (.inl ⟨eq_false hex, h0⟩)))
    · exact .inr (.inr (.inr (.inr (.inl h0))))
    · refine .inr (.inr (.inr (.inr (.inr ⟨d, f, g, fun x hx xs hxs => ?_, rfl, rfl⟩))))
      have h := h (x :: xs) ⟨hx, hxs⟩
      rw [same_up_to_oom] at h
      simp only [Vis_11, Vis_Div, Vis_Ret, and_false, exists_false, false_or] at h
      obtain ⟨_, _, _, ⟨rfl, rfl⟩, ⟨-, rfl⟩, h⟩ := h
      exact h
  · induction xs generalizing a b with
    | nil => intro; rw [prune.functor_unfold] at h; rw [same_up_to_oom]; cases h <;> simp
    | cons x xs ih =>
      rintro ⟨hx, hxs⟩
      rw [prune.functor_unfold] at h; rw [same_up_to_oom]
      cases h with
      | rule6 d _ f g h => exact .inr (.inr (.inr (.inr (.inr ⟨d, f, g, rfl, rfl, ih _ _ (h x hx) hxs⟩))))
      | _ => simp

/- HOL4: (make_ffi l).oracle = list_oracle ∧ (make_ffi l).io_events = [] ∧ (make_ffi l).ffi_state = l -/
theorem make_ffi_simps (l : List (ffi_outcome ⊕ List (word (Fin 8)))) :
    ffi_state.oracle (make_ffi l) = list_oracle ∧
      ffi_state.io_events (make_ffi l) = [] ∧ ffi_state.ffi_state (make_ffi l) = l := ⟨rfl, rfl, rfl⟩

/- HOL4: list_oracle name l ws1 ws2 = case l of [] => Oracle_final FFI_diverged | INL l::rest => Oracle_final l | INR x::rest => Oracle_return rest x -/
theorem list_oracle_apply {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (name : α) (l : List (ffi_outcome ⊕ List (word (Fin 8)))) (ws1 : β) (ws2 : γ) :
    list_oracle name l ws1 ws2 =
      match l with
      | [] => Oracle_final FFI_diverged
      | v :: rest =>
        match v with
        | .inl l => Oracle_final l
        | .inr x => Oracle_return rest x := by
  rcases l with _ | ⟨_ | _, _⟩ <;> rfl

/- HOL4: (∀exact io. trace_rel exact (io,NONE) (io,NONE)) ∧ (∀exact io. trace_rel exact (io,SOME Termination) (io,SOME Termination)) ∧
  ∀e exact io r. trace_rel exact (io,SOME (FinalFFI e r)) (io,SOME (FinalFFI e r)) -/
theorem trace_rel_simps {α : Type} [Nonempty α] :
    (∀ (exact : Prop) (io : List α), trace_rel exact (io, none) (io, none)) ∧
      (∀ (exact : Prop) (io : List α),
          trace_rel exact (io, some itree_semantics.Termination) (io, some target_itreeSem.result.Termination)) ∧
        ∀ (e : ffiname × List (word (Fin 8)) × List (word (Fin 8))) (exact : Prop) (io : List α) (r : ffi_outcome),
          trace_rel exact (io, some (itree_semantics.FinalFFI e r)) (io, some (target_itreeSem.result.FinalFFI e r)) := ⟨.rule1, .rule2, .rule3⟩

/- HOL4: trace_rel exact a b ⇒ FST b ≼ FST a -/
theorem trace_rel_prefix {α : Type} [Nonempty α] (exact : Prop) (a : List α × Option itree_semantics.result) (b : List α × Option target_itreeSem.result) :
    trace_rel exact a b → isPREFIX (Prod.fst b) (Prod.fst a) := by
  intro h
  cases h with
  | rule4 io io' res h => exact h
  | _ => exact Hol4Facts.IS_PREFIX_REFL _

/- HOL4: trace_rel exact (io1::ios1,res1) (io2::ios2,res2) ⇔ io1 = io2 ∧ trace_rel exact (ios1,res1) (ios2,res2) -/
theorem trace_rel_CONS {α : Type} [Nonempty α] (exact : Prop) (io1 : α) (ios1 : List α) (res1 : Option itree_semantics.result) (io2 : α) (ios2 : List α) (res2 : Option target_itreeSem.result) :
    trace_rel exact (io1 :: ios1, res1) (io2 :: ios2, res2) = (io1 = io2 ∧ trace_rel exact (ios1, res1) (ios2, res2)) := by
  refine propext ⟨fun h => ?_, ?_⟩
  · cases h with
    | rule1 => exact ⟨rfl, .rule1 _ _⟩
    | rule2 => exact ⟨rfl, .rule2 _ _⟩
    | rule3 => exact ⟨rfl, .rule3 _ _ _ _⟩
    | rule4 _ _ _ h => exact ⟨h.1.symm, .rule4 _ _ _ h.2⟩
  · rintro ⟨rfl, h⟩
    cases h with
    | rule1 => exact .rule1 _ _
    | rule2 => exact .rule2 _ _
    | rule3 => exact .rule3 _ _ _ _
    | rule4 _ _ _ h => exact .rule4 _ _ _ ⟨rfl, h⟩

/- HOL4: (ffi_invariant f (ireturn x) ⇔ ∀e input. x ≠ f e input) ∧ (ffi_invariant f Div ⇔ T) ∧
  (ffi_invariant f (Vis e g) ⇔
   (∀outcome. g (INL outcome) = ireturn (f e outcome)) ∧ (∀input. LENGTH input ≠ LENGTH (SND (SND e)) ⇒ g (INR input) = ireturn (f e FFI_failed)) ∧
   ∀input. LENGTH input = LENGTH (SND (SND e)) ⇒ ffi_invariant f (g (INR input))) -/
theorem ffi_invariant_simps {ζ φ ε δ γ β α : Type} [Nonempty ζ] [Nonempty φ] [Nonempty ε] [Nonempty δ] [Nonempty γ] [Nonempty β] [Nonempty α] (f : α × β × List γ → ffi_outcome → δ) (x : δ) (e : α × β × List γ) (g : ffi_outcome ⊕ List ζ → itree (ffi_outcome ⊕ List ζ) (α × β × List γ) δ) :
    (ffi_invariant f (Ret x : itree (ffi_outcome ⊕ List ε) (α × β × List γ) δ) =
        ∀ (e : α × β × List γ) (input : ffi_outcome), ¬x = f e input) ∧
      ffi_invariant f (itree.Div : itree (ffi_outcome ⊕ List φ) (α × β × List γ) δ) = True ∧
        ffi_invariant f (Vis e g) =
          ((∀ (outcome : ffi_outcome), g (Sum.inl outcome) = Ret (f e outcome)) ∧
            (∀ (input : List ζ),
                ¬LENGTH input = LENGTH (Prod.snd (Prod.snd e)) → g (Sum.inr input) = Ret (f e FFI_failed)) ∧
              ∀ (input : List ζ), LENGTH input = LENGTH (Prod.snd (Prod.snd e)) → ffi_invariant f (g (Sum.inr input))) := by
  refine ⟨propext ⟨fun h => ?_, fun h => .rule1 _ _ h⟩, eq_true (.rule2 _), propext ⟨fun h => ?_, fun h => .rule3 _ _ _ h.1 h.2.1 h.2.2⟩⟩
  · rw [ffi_invariant.functor_unfold] at h
    generalize ht : (Ret x : itree (ffi_outcome ⊕ List ε) (α × β × List γ) δ) = t at h
    cases h <;> simp_all
  · rw [ffi_invariant.functor_unfold] at h
    generalize ht : Vis e g = t at h
    cases h <;> simp_all

/- HOL4: ffi_invariant FinalFFI (itree_of st env prog) -/
theorem ffi_invariant_itree_of {α : Type} [Nonempty α] (st : state α) (env : sem_env v) (prog : List dec) :
    ffi_invariant itree_semantics.FinalFFI (itree_of st env prog) := by
  refine ffi_invariant.coinduct _ (fun t => ∃ env e, t = itree_semantics.interp env e) ?_ _ ⟨_, _, rfl⟩
  rintro _ ⟨env, e, rfl⟩
  rw [itree_semanticsProps.interp]
  cases itree_semantics.step_until_halt env e with
  | Ret => exact .inl ⟨_, by simp, rfl⟩
  | Div => exact .inr (.inl rfl)
  | Err => exact .inl ⟨_, by simp, rfl⟩
  | Act dst a locs p dcs =>
    refine .inr (.inr ⟨_, _, fun _ => rfl, fun input h => ?_, fun input h => ?_, rfl⟩)
    · exact if_neg (Ne.symm h)
    · exact ⟨_, _, if_pos h.symm⟩

/- HOL4: ffi_invariant FinalFFI (machine_sem_itree (mc,ms)) -/
theorem ffi_invariant_machine_sem_itree {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (mc : machine_config α β γ) (ms : β) :
    ffi_invariant target_itreeSem.result.FinalFFI (machine_sem_itree (mc, ms)) := by
  refine ffi_invariant.coinduct _ (fun t => ∃ mc ms, t = machine_sem_itree (mc, ms)) ?_ _ ⟨_, _, rfl⟩
  rintro _ ⟨mc, ms, rfl⟩
  rw [target_itreeProps.machine_sem_itree]
  cases h : target_itreeSem.eval (mc, ms) with
  | Ret' r =>
    refine .inl ⟨r, ?_, rfl⟩
    rintro e out rfl
    rw [target_itreeProps.eval_alt_def] at h
    split at h
    · cases h
    · next k _ => exact target_itreeProps.eval_to'_Ret_FinalFFI k mc ms e out _ _ (Prod.ext h rfl)
  | Div' => exact .inr (.inl rfl)
  | Vis' e f =>
    refine .inr (.inr ⟨_, _, fun _ => rfl, fun input h => ?_, fun input h => ?_, rfl⟩)
    · exact if_neg (Ne.symm h)
    · exact ⟨_, _, if_pos h.symm⟩

/- HOL4: extend_with_resource_limit' exact behaviours behaviour ∧ (∀io. behaviour ≠ Terminate Resource_limit_hit io) ⇒
  behaviours behaviour -/
theorem extend_no_oom (exact : Prop) (behaviours : behaviour → Prop) (behaviour : ffi.behaviour) :
    (extend_with_resource_limit' exact behaviours behaviour ∧
        ∀ (io : List io_event), ¬behaviour = Terminate Resource_limit_hit io) →
      behaviours behaviour := by
  rintro ⟨h, hne⟩
  unfold extend_with_resource_limit' at h
  split at h
  · exact h
  · rcases h with (h | ⟨io, h, _⟩) | ⟨io, h, _⟩
    · exact h
    · exact (hne io h).elim
    · exact (hne io h).elim

/-- One step of `trace_prefix` at an FFI call. -/
theorem trace_prefix_Vis {φ R : Type} [Nonempty R] (n : Nat) (oc : ffiname → φ → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result φ) (st : φ)
    (s : ffiname) (conf ws : List (word (Fin 8)))
    (g : ffi_input → itree ffi_input ffi_call R) :
    trace_prefix (n + 1) (oc, st) (Vis (s, conf, ws) g) =
      match oc s st conf ws with
      | .Oracle_return st' ws' =>
        let (io, r) := trace_prefix n (oc, st') (g (.inr ws'))
        if ws.length ≠ ws'.length then (io, r) else (.IO_event s conf (ZIP (ws, ws')) :: io, r)
      | .Oracle_final out => trace_prefix n (oc, st) (g (.inl out)) := rfl

/- HOL4: ∀n P ffi io t. ffi_respects_convention P ffi ∧ safe_itree P t ⇒ trace_prefix n ffi t ≠ (io,SOME Error) -/
theorem safe_itree_trace_prefix_Error {α : Type} [Nonempty α] (n : Nat) (P : ffi_outcome ⊕ List (word (Fin 8)) → Prop) (ffi : (ffiname → α → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result α) × α) (io : List io_event) (t : itree (ffi_outcome ⊕ List (word (Fin 8))) (ffiname × List (word (Fin 8)) × List (word (Fin 8))) itree_semantics.result) :
    ffi_respects_convention P ffi ∧ safe_itree P t → ¬trace_prefix n ffi t = (io, some Error) := by
  rintro ⟨hffi, R, hR, hsafe⟩
  obtain ⟨oc, st⟩ := ffi
  induction n generalizing st io t with
  | zero => rintro ⟨⟩
  | succ n ih =>
    rcases hsafe t hR with rfl | ⟨e, f, rfl⟩ | rfl | ⟨⟨s, conf, ws⟩, rest, rfl, hrest⟩
    · rintro ⟨⟩
    · rintro ⟨⟩
    · rintro ⟨⟩
    · have hconv := hffi
      rw [ffi_respects_convention.functor_unfold] at hconv
      cases hconv with
      | rule1 _ _ h1 h2 h3 =>
        rw [trace_prefix_Vis]
        cases h : oc s st conf ws with
        | Oracle_final out => exact ih _ _ (hrest _ (h3 _ _ _ st [] out h)) _ hffi
        | Oracle_return st' ws' =>
          have ih := fun io => ih io (rest (.inr ws')) (hrest _ (h1 _ _ _ _ _ FFI_failed h)) st' (h2 _ _ _ _ _ FFI_failed h)
          intro h'
          have h' : (trace_prefix n (oc, st') (rest (.inr ws'))).2 = some Error := by
            dsimp only at h'; split at h' <;> exact congrArg Prod.snd h'
          exact ih _ (Prod.ext rfl h')

/-- `trace_rel` as a case distinction. -/
theorem trace_rel_iff {α : Type} [Nonempty α] (exact : Prop) (io io' : List α) (r : Option itree_semantics.result) (r' : Option target_itreeSem.result) :
    trace_rel exact (io, r) (io', r') ↔
      (io = io' ∧ (r = none ∧ r' = none ∨ r = some .Termination ∧ r' = some .Termination ∨
        ∃ e out, r = some (.FinalFFI e out) ∧ r' = some (.FinalFFI e out))) ∨
      ¬exact ∧ r' = some .OutOfMemory ∧ isPREFIX io' io := by
  constructor
  · intro h; cases h <;> simp_all
  · rintro (⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e, out, rfl, rfl⟩⟩ | ⟨h, rfl, h'⟩)
    · exact .rule1 _ _
    · exact .rule2 _ _
    · exact .rule3 _ _ _ _
    · exact eq_false h ▸ .rule4 _ _ _ h'

/-! With a finite list of FFI results, a trace is complete after `length + 2` steps. -/

theorem ffi_invariant_Vis {R : Type} [Nonempty R] {F : ffi_call → ffi_outcome → R}
    {e : ffi_call}
    {g : ffi_input → itree ffi_input ffi_call R} :
    ffi_invariant F (Vis e g) → (∀ out, g (.inl out) = Ret (F e out)) ∧
      (∀ y, ¬LENGTH y = LENGTH e.2.2 → g (.inr y) = Ret (F e FFI_failed)) ∧
      ∀ y, LENGTH y = LENGTH e.2.2 → ffi_invariant F (g (.inr y)) :=
  (ffi_invariant_simps (φ := Nat) (ε := Nat) F (F e FFI_failed) e g).2.2.mp

theorem ffi_invariant_Ret {R : Type} [Nonempty R] {F : ffi_call → ffi_outcome → R} {r : R} :
    ffi_invariant F (Ret r : itree ffi_input _ R) → ∀ e out, r ≠ F e out :=
  (ffi_invariant_simps (ζ := Nat) (φ := Nat) F r (.ExtCall default, [], []) (fun _ => itree.Div)).1.mp

section traces
variable {R : Type} [Nonempty R] {F : ffi_call → ffi_outcome → R}

theorem trace_Ret (n : Nat) (xs : List ffi_input) (r : R) :
    trace_prefix (n + 1) (list_oracle, xs) (Ret r) = ([], some r) := rfl
theorem trace_Div (n : Nat) (xs : List ffi_input) :
    trace_prefix (R := R) (n + 1) (list_oracle, xs) itree.Div = ([], none) := rfl

variable (n : Nat) {e : ffi_call}
  {g : ffi_input → itree ffi_input ffi_call R}
  (h : ffi_invariant F (Vis e g))
include h

theorem trace_Vis_nil : trace_prefix (n + 2) (list_oracle, []) (Vis e g) = ([], some (F e FFI_diverged)) := by
  obtain ⟨s, conf, ws⟩ := e
  have h := ffi_invariant_Vis h
  simp only [trace_prefix_Vis, list_oracle, h.1, trace_Ret]

theorem trace_Vis_inl (out : ffi_outcome) (xs : List ffi_input) :
    trace_prefix (n + 2) (list_oracle, .inl out :: xs) (Vis e g) = ([], some (F e out)) := by
  obtain ⟨s, conf, ws⟩ := e
  have h := ffi_invariant_Vis h
  simp only [trace_prefix_Vis, list_oracle, h.1, trace_Ret]

theorem trace_Vis_inr (y : List (word (Fin 8))) (xs : List ffi_input) :
    trace_prefix (n + 2) (list_oracle, .inr y :: xs) (Vis e g) =
      if y.length = e.2.2.length then
        (.IO_event e.1 e.2.1 (ZIP (e.2.2, y)) :: (trace_prefix (n + 1) (list_oracle, xs) (g (.inr y))).1,
          (trace_prefix (n + 1) (list_oracle, xs) (g (.inr y))).2)
      else ([], some (F e FFI_failed)) := by
  obtain ⟨s, conf, ws⟩ := e
  have h := ffi_invariant_Vis h
  rw [trace_prefix_Vis]
  by_cases hl : y.length = ws.length
  · simp [list_oracle, hl]
  · simp [list_oracle, h.2.1 y hl, trace_Ret, hl, Ne.symm hl]
end traces

theorem same_FinalFFI (exact : Prop) (e : ffi_call) (out : ffi_outcome) (xs : List ffi_input) :
    same_up_to_oom (β := ffi_call) exact (Ret (.FinalFFI e out)) (Ret (.FinalFFI e out)) xs := by
  rw [same_up_to_oom]; simp

theorem same_Vis (exact : Prop) (e : ffi_call) (f : ffi_input → itree ffi_input ffi_call itree_semantics.result)
    (g : ffi_input → itree ffi_input ffi_call target_itreeSem.result) (x : ffi_input) (xs : List ffi_input)
    (h : same_up_to_oom exact (f x) (g x) xs) : same_up_to_oom exact (Vis e f) (Vis e g) (x :: xs) := by
  rw [same_up_to_oom]
  exact .inr (.inr (.inr (.inr (.inr ⟨e, f, g, rfl, rfl, h⟩))))

theorem ZIP_left {α β : Type} {ws ws' : List α} {y : List β} (h : y.length = ws.length) (h' : y.length = ws'.length)
    (hz : ZIP (ws, y) = ZIP (ws', y)) : ws = ws' := by
  rw [← (Hol4Facts.MAP_ZIP ws y h.symm).1, hz, (Hol4Facts.MAP_ZIP ws' y h'.symm).1]

/-- Two trees agree on a list of FFI results if their complete traces do. -/
theorem same_up_to_oom_of_traces (exact : Prop) (xs : List ffi_input) (src : itree ffi_input ffi_call itree_semantics.result)
    (trgt : itree ffi_input ffi_call target_itreeSem.result)
    (hs : ffi_invariant itree_semantics.FinalFFI src) (ht : ffi_invariant target_itreeSem.result.FinalFFI trgt)
    (h : trace_rel exact (trace_prefix (xs.length + 2) (list_oracle, xs) src) (trace_prefix (xs.length + 2) (list_oracle, xs) trgt)) :
    same_up_to_oom exact src trgt xs := by
  induction xs generalizing src trgt with
  | nil =>
    rw [same_up_to_oom]
    rcases itree_cases src with ⟨r, rfl⟩ | rfl | ⟨e, f, rfl⟩ <;>
      rcases itree_cases trgt with ⟨r', rfl⟩ | rfl | ⟨e', g, rfl⟩ <;>
      first | replace hs := ffi_invariant_Ret hs | rw [trace_Vis_nil _ hs] at h | skip
    all_goals first | replace ht := ffi_invariant_Ret ht | rw [trace_Vis_nil _ ht] at h | skip
    all_goals simp [trace_Ret, trace_Div, trace_rel_iff] at h ⊢
    all_goals grind
  | cons x xs ih =>
    rcases x with out | y <;>
      rcases itree_cases src with ⟨r, rfl⟩ | rfl | ⟨e, f, rfl⟩ <;>
      rcases itree_cases trgt with ⟨r', rfl⟩ | rfl | ⟨e', g, rfl⟩ <;>
      first
      | replace hs := ffi_invariant_Ret hs
      | rw [List.length_cons, trace_Vis_inl _ hs] at h
      | rw [List.length_cons, trace_Vis_inr _ hs] at h
      | skip
    all_goals first
      | replace ht := ffi_invariant_Ret ht
      | rw [trace_Vis_inl _ ht] at h
      | rw [trace_Vis_inr _ ht] at h
      | rw [List.length_cons, trace_Vis_inl _ ht] at h
      | rw [List.length_cons, trace_Vis_inr _ ht] at h
      | skip
    case inl.inr.inr.inr.inr =>
      obtain rfl : e' = e := by simpa [trace_rel_iff, eq_comm] using h
      refine same_Vis _ _ _ _ _ _ ?_
      rw [(ffi_invariant_Vis hs).1, (ffi_invariant_Vis ht).1]
      exact same_FinalFFI _ _ _ _
    case inr.inr.inr.inr.inr =>
      split at h <;> split at h
      · next hl hl' =>
        rw [trace_rel_CONS] at h
        obtain ⟨hev, h⟩ := h
        obtain rfl : e = e' := by
          simp only [io_event.IO_event.injEq] at hev
          exact Prod.ext hev.1 (Prod.ext hev.2.1 (ZIP_left hl hl' hev.2.2))
        exact same_Vis _ _ _ _ _ _ (ih _ _ ((ffi_invariant_Vis hs).2.2 y hl) ((ffi_invariant_Vis ht).2.2 y hl') h)
      · simp [trace_rel_iff, isPREFIX] at h
      · simp [trace_rel_iff, isPREFIX] at h
      · next hl hl' =>
        obtain rfl : e' = e := by simpa [trace_rel_iff, eq_comm] using h
        refine same_Vis _ _ _ _ _ _ ?_
        rw [(ffi_invariant_Vis hs).2.1 y hl, (ffi_invariant_Vis ht).2.1 y hl]
        exact same_FinalFFI _ _ _ _
    all_goals rw [same_up_to_oom]
    all_goals (try split at h) <;> simp [trace_Ret, trace_Div, trace_rel_iff, isPREFIX] at h ⊢
    all_goals grind

/- HOL4: ∀exact ffi_st src trgt.
    ffi_invariant FinalFFI src ∧ ffi_invariant FinalFFI trgt ∧ EVERY P ffi_st ∧
    (∀n. trace_rel exact (trace_prefix n (list_oracle,ffi_st) src) (trace_prefix n (list_oracle,ffi_st) trgt)) ⇒
    same_up_to_oom exact src trgt ffi_st -/
theorem trace_rel_IMP_bisimilar_up_to_oom (P : ffi_outcome ⊕ List (word (Fin 8)) → Prop) (exact : Prop) (ffi_st : List (ffi_outcome ⊕ List (word (Fin 8)))) (src : itree (ffi_outcome ⊕ List (word (Fin 8))) (ffiname × List (word (Fin 8)) × List (word (Fin 8))) itree_semantics.result) (trgt : itree (ffi_outcome ⊕ List (word (Fin 8))) (ffiname × List (word (Fin 8)) × List (word (Fin 8))) target_itreeSem.result) :
    (ffi_invariant itree_semantics.FinalFFI src ∧
        ffi_invariant target_itreeSem.result.FinalFFI trgt ∧
          EVERY P ffi_st ∧
            ∀ (n : Nat),
              trace_rel exact (trace_prefix n (list_oracle, ffi_st) src) (trace_prefix n (list_oracle, ffi_st) trgt)) →
      same_up_to_oom exact src trgt ffi_st := fun ⟨hs, ht, _, h⟩ =>
  same_up_to_oom_of_traces _ _ _ _ hs ht (h _)

theorem LPREFIX_fromList {α : Type} {xs ys : List α} : LPREFIX (llist.fromList xs) (llist.fromList ys) ↔ isPREFIX xs ys :=
  (Aux.M5PartC.belowIff _ _).trans (Aux.M5PartC.belowList _ _)

theorem fromList_11 {α : Type} {xs ys : List α} (h : llist.fromList xs = llist.fromList ys) : xs = ys := by
  have h1 := LPREFIX_fromList.mp (h ▸ LPREFIX_fromList.mpr (Hol4Facts.IS_PREFIX_REFL xs) : LPREFIX (llist.fromList xs) (llist.fromList ys))
  have h2 := LPREFIX_fromList.mp (h ▸ LPREFIX_fromList.mpr (Hol4Facts.IS_PREFIX_REFL xs) : LPREFIX (llist.fromList ys) (llist.fromList xs))
  clear h
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => exact h2.elim
  | cons x xs ih => cases ys with | nil => exact h1.elim | cons y ys => rw [h1.1, ih h1.2 h2.2]

section complete
variable {R : Type} [Nonempty R] {F : ffi_call → ffi_outcome → R} {t : itree ffi_input ffi_call R}

theorem trace_complete (h : ffi_invariant F t) (xs : List ffi_input) (n : Nat) :
    trace_prefix (xs.length + 2 + n) (list_oracle, xs) t = trace_prefix (xs.length + 2) (list_oracle, xs) t := by
  induction xs generalizing t with
  | nil =>
    rw [show [].length + 2 + n = n + 2 by simp; omega]
    rcases itree_cases t with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
    · rfl
    · rfl
    · rw [trace_Vis_nil _ h, trace_Vis_nil _ h]
  | cons x xs ih =>
    rw [show (x :: xs).length + 2 + n = xs.length + 1 + n + 2 by simp; omega, List.length_cons]
    rcases itree_cases t with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
    · rfl
    · rfl
    · rcases x with out | y
      · rw [trace_Vis_inl _ h, trace_Vis_inl _ h]
      · rw [trace_Vis_inr _ h, trace_Vis_inr _ h]
        split
        · next hl =>
          rw [show xs.length + 1 + n + 1 = xs.length + 2 + n by omega, ih ((ffi_invariant_Vis h).2.2 y hl)]
        · rfl

theorem trace_some (h : ffi_invariant F t) {xs : List ffi_input} {n : Nat} {io : List io_event} {r : R}
    (hn : trace_prefix n (list_oracle, xs) t = (io, some r)) :
    trace_prefix (xs.length + 2) (list_oracle, xs) t = (io, some r) :=
  trace_complete h xs n ▸ trace_prefix_SOME_mono _ _ _ _ _ _ _ ⟨hn, Nat.le_add_left _ _⟩

theorem trace_none (h : ffi_invariant F t) {xs : List ffi_input} {S : set (llist io_event)} {l : llist io_event}
    (hn : ∀ n, ∃ io, trace_prefix n (list_oracle, xs) t = (io, none))
    (hS : ∀ v, S v ↔ ∃ io, llist.fromList io = v ∧ ∃ n res, trace_prefix n (list_oracle, xs) t = (io, res))
    (hl : lprefix_lub S l) :
    ∃ io, trace_prefix (xs.length + 2) (list_oracle, xs) t = (io, none) ∧ l = llist.fromList io := by
  obtain ⟨io, hio⟩ := hn (xs.length + 2)
  refine ⟨io, hio, Aux.M17PartC.lub_unique hl ⟨fun v hv => ?_, fun ub hub => hub _ ((hS _).mpr ⟨io, rfl, _, _, hio⟩)⟩⟩
  obtain ⟨io', rfl, n, res, hn⟩ := (hS v).mp hv
  exact isPREFIX_IMP_LPREFIX _ _ (trace_prefix_prefix _ _ _ _ _ _ _ _ _
    ⟨Nat.le_add_left n (xs.length + 2), hn, (trace_complete h xs n).trans hio⟩)

end complete

/-- What compiler correctness for one list of FFI results says about the complete traces. -/
theorem traces_related {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (st : state (List ffi_input)) (env : sem_env v) (prog : List dec)
    (mc : machine_config α β γ) (ms : β) (xs : List ffi_input) (exact : Prop) (hs : st.eval_state = none) (hffi : st.ffi = make_ffi xs)
    (hfail : ¬IN Fail (semantics_determ st env prog))
    (hsub : SUBSET (machine_sem mc (make_ffi xs) ms) (extend_with_resource_limit' exact (semantics_determ st env prog))) :
    trace_rel exact (trace_prefix (xs.length + 2) (list_oracle, xs) (itree_of st env prog))
      (trace_prefix (xs.length + 2) (list_oracle, xs) (machine_sem_itree (mc, ms))) := by
  have hinv := ffi_invariant_itree_of st env prog
  have hinv' := ffi_invariant_machine_sem_itree mc ms
  have hsem out l l' := itree_semantics st env prog out l l' hs
  simp only [itree_semanticsEquiv.itree_ffi, hffi, make_ffi_simps, List.nil_append] at hsem
  -- the source program's behaviour determines its complete trace
  have hT : ∀ out l, semantics_determ st env prog (Terminate out l) →
      ∃ res, trace_prefix (xs.length + 2) (list_oracle, xs) (itree_of st env prog) = (l, some res) ∧
        (out = Success ∧ res = .Termination ∨ ∃ s conf ws f, out = .FFI_outcome (.Final_event s conf ws f) ∧ res = .FinalFFI (s, conf, ws) f) := by
    intro out l h
    obtain ⟨n, _, res, hn, rfl, hres⟩ := (hsem out l LNIL).1.mp h
    refine ⟨res, trace_some hinv hn, ?_⟩
    split at hres
    · next h => exact .inl ⟨h, hres⟩
    · exact .inr hres
  have hD : ∀ l, semantics_determ st env prog (Diverge l) →
      ∃ io, trace_prefix (xs.length + 2) (list_oracle, xs) (itree_of st env prog) = (io, none) ∧ l = llist.fromList io := by
    intro l h
    obtain ⟨hn, hl⟩ := (hsem Success [] l).2.1.mp h
    exact trace_none hinv hn (fun _ => Iff.rfl) hl
  -- the machine has some behaviour
  obtain ⟨b, hb⟩ := machine_sem_total mc (make_ffi xs) ms
  have hb' := hsub b hb
  cases b with
  | Fail => exact (hfail (extend_no_oom _ _ _ ⟨hb', by simp⟩)).elim
  | Diverge l =>
    obtain ⟨io, hsrc, rfl⟩ := hD l (extend_no_oom _ _ _ ⟨hb', by simp⟩)
    rw [(itree_machine_semantics mc _ ms Success [] _).2.1] at hb
    obtain ⟨io', htrgt, heq⟩ := trace_none (xs := xs) hinv' hb.1 (fun v => by simp [GSPEC, make_ffi_simps, eq_comm]) hb.2
    rw [hsrc, htrgt, fromList_11 heq]
    exact .rule1 _ _
  | Terminate out l =>
    rw [(itree_machine_semantics mc _ ms out l LNIL).1] at hb
    obtain ⟨n, _, res, hn, rfl, hres⟩ := hb
    rw [trace_some (xs := xs) hinv' hn]
    by_cases hout : out = Resource_limit_hit
    · subst hout
      simp only [reduceCtorEq, if_false, if_true] at hres
      subst hres
      have hno l : ¬semantics_determ st env prog (Terminate Resource_limit_hit l) := fun h => by
        obtain ⟨_, _, ⟨⟨⟩, _⟩ | ⟨_, _, _, _, ⟨⟩, _⟩⟩ := hT _ _ h
      unfold extend_with_resource_limit' at hb'
      split at hb'
      · exact (hno _ hb').elim
      · next hex =>
        rw [eq_false hex]
        rcases hb' with (h | ⟨io, heq, out, l, h, hp⟩) | ⟨io, heq, l, h, hp⟩
        · exact (hno _ h).elim
        · cases heq
          obtain ⟨res, hsrc, _⟩ := hT _ _ h
          rw [hsrc]
          exact .rule4 _ _ _ hp
        · cases heq
          obtain ⟨io, hsrc, rfl⟩ := hD _ h
          rw [hsrc]
          exact .rule4 _ _ _ (LPREFIX_fromList.mp hp)
    · obtain ⟨res', hsrc, h⟩ := hT _ _ (extend_no_oom _ _ _ ⟨hb', by simp [hout]⟩)
      rw [hsrc]
      rcases h with ⟨rfl, rfl⟩ | ⟨s, conf, ws, f, rfl, rfl⟩
      · simp only [if_true] at hres
        subst hres
        exact .rule2 _ _
      · simp only [reduceCtorEq, if_false] at hres
        obtain ⟨_, _, _, _, ⟨⟩, rfl⟩ := hres
        exact .rule3 _ _ _ _

/- HOL4: s.eval_state = NONE ∧
  (∀f. ffi_respects_convention (inr P) (f.oracle,f.ffi_state) ⇒
       ∃po.
         Fail ∉ semantics_determ (s with <|ffi := f; ptr_eq_oracle := po|>) env prog ∧
         machine_sem mc f ms ⊆
         extend_with_resource_limit' safe_for_space
           (semantics_determ (s with <|ffi := f; ptr_eq_oracle := po|>) env prog)) ⇒
  ∀xs.
    EVERY (inr P) xs ⇒
    ∃po. same_up_to_oom safe_for_space (itree_of (s with ptr_eq_oracle := po) env prog) (machine_sem_itree (mc,ms)) xs -/
theorem oracle_IMP_itree_preservation {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (s : state δ) (P : List (word (Fin 8)) → Prop) (env : sem_env v) (prog : List dec) (mc : machine_config α β γ) (ms : β) (safe_for_space : Prop) :
    (state.eval_state s = none ∧
        ∀ (f : ffi_state (List (ffi_outcome ⊕ List (word (Fin 8))))),
          ffi_respects_convention (SUM_ALL (K True) P) (ffi_state.oracle f, ffi_state.ffi_state f) →
            ∃ po,
              ¬IN Fail (semantics_determ { { s with ptr_eq_oracle := po } with ffi := f } env prog) ∧
                SUBSET (machine_sem mc f ms)
                  (extend_with_resource_limit' safe_for_space
                    (semantics_determ { { s with ptr_eq_oracle := po } with ffi := f } env prog))) →
      ∀ (xs : List (ffi_outcome ⊕ List (word (Fin 8)))),
        EVERY (SUM_ALL (K True) P) xs →
          ∃ po,
            same_up_to_oom safe_for_space (itree_of { s with ptr_eq_oracle := po } env prog) (machine_sem_itree (mc, ms))
              xs := by
  rintro ⟨hs, h⟩ xs hxs
  obtain ⟨po, hfail, hsub⟩ := h (make_ffi xs) (by
    clear h
    induction xs with
    | nil => exact .rule1 _ _ _ (by rintro _ _ _ _ _ _ ⟨⟩) (by rintro _ _ _ _ _ _ ⟨⟩) (by rintro _ _ _ _ _ _ ⟨⟩; trivial)
    | cons x xs ih =>
      rcases x with out | y
      · exact .rule1 _ _ _ (by rintro _ _ _ _ _ _ ⟨⟩) (by rintro _ _ _ _ _ _ ⟨⟩) (by rintro _ _ _ _ _ _ ⟨⟩; trivial)
      · exact .rule1 _ _ _ (by rintro _ _ _ _ _ _ ⟨⟩; exact hxs.1) (by rintro _ _ _ _ _ _ ⟨⟩; exact ih hxs.2) (by rintro _ _ _ _ _ _ ⟨⟩))
  have hinv := ffi_invariant_itree_of { s with ptr_eq_oracle := po } env prog
  have hinv' := ffi_invariant_machine_sem_itree mc ms
  refine ⟨po, same_up_to_oom_of_traces _ _ _ _ hinv hinv' ?_⟩
  exact traces_related { { s with ptr_eq_oracle := po } with ffi := make_ffi xs } env prog mc ms xs safe_for_space hs rfl hfail hsub

/- HOL4: (∀po. safe_itree (inr P) (itree_semantics po prog)) ∧ compile asm_conf c prog = SOME (bytes,bitmaps,c') ∧
  backend_config_ok asm_conf c ∧ mc_conf_ok mc ∧ mc_init_ok asm_conf c mc ∧
  installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names (heap_regs c.stack_conf.reg_names) mc
    c'.lab_conf.shmem_extra ms ⇒
  ∀xs. EVERY (inr P) xs ⇒ ∃po. same_up_to_oom F (itree_semantics po prog) (machine_sem_itree (mc,ms)) xs -/
theorem itree_compile_correct {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (P : List (word (Fin 8)) → Prop) (prog : List dec) (asm_conf : asm_config) (c : backend.config) (bytes : List (word (Fin 8))) (bitmaps : List Nat) (c' : backend.config) (mc : machine_config α β γ) (cbspace : Nat) (data_sp : Nat) (ms : β) :
    (∀ (po : Nat → Nat → Prop), safe_itree (SUM_ALL (K True) P) (itree_semantics po prog)) ∧
        compile asm_conf c prog = some (bytes, bitmaps, c') ∧
          backend_config_ok asm_conf c ∧
            mc_conf_ok mc ∧
              mc_init_ok asm_conf c mc ∧
                installed bytes cbspace bitmaps data_sp (lab_to_target.config.ffi_names (backend.config.lab_conf c'))
                  (heap_regs (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf c))) mc
                  (lab_to_target.config.shmem_extra (backend.config.lab_conf c')) ms →
      ∀ (xs : List (ffi_outcome ⊕ List (word (Fin 8)))),
        EVERY (SUM_ALL (K True) P) xs →
          ∃ po, same_up_to_oom False (itree_semantics po prog) (machine_sem_itree (mc, ms)) xs := by
  rintro ⟨hsafe, hc, hb, hmc, hinit, hms⟩ xs hxs
  let f0 : ffi_state (List ffi_input) := make_ffi []
  let st0 : state (List ffi_input) := (THE (prim_sem_env f0)).1
  have hst (f : ffi_state (List ffi_input)) : (THE (prim_sem_env f)).1 = { st0 with ffi := f } := by simp only [st0, prim_sem_env_eq]; rfl
  have htree po eo (f : ffi_state (List ffi_input)) : itree_of { st0 with ptr_eq_oracle := po, eval_oracle := eo, ffi := f } itree_semantics.start_env prog =
      itree_semantics.itree_semantics po prog := by
    simp only [itree_of, itree_semantics.itree_semantics, ← start_dstate f0 po]; rfl
  have hnone : st0.eval_state = none := by simp only [st0, prim_sem_env_eq]; rfl
  suffices h : _ by
    obtain ⟨po, h⟩ := oracle_IMP_itree_preservation st0 P itree_semantics.start_env prog mc ms False ⟨hnone, h⟩ xs hxs
    exact ⟨po, htree po st0.eval_oracle st0.ffi ▸ h⟩
  intro f hf
  -- the program never fails, whatever the oracles are
  have hfail (po eo) : ¬semantics_determ { st0 with ptr_eq_oracle := po, eval_oracle := eo, ffi := f } itree_semantics.start_env prog Fail := by
    intro h
    obtain ⟨n, io, h⟩ := (itree_semantics { st0 with ptr_eq_oracle := po, eval_oracle := eo, ffi := f } _ prog Success [] LNIL hnone).2.2.mp h
    rw [htree] at h
    exact safe_itree_trace_prefix_Error n _ _ io _ ⟨hf, hsafe po⟩ h
  have h := compile_correct_determ _ _ _ _ _ _ mc cbspace data_sp ms f hc
  have henv := start_env f
  have hst := hst f
  generalize THE (prim_sem_env f) = p at h henv hst
  obtain ⟨_, _⟩ := p
  cases henv; cases hst
  obtain ⟨po, h⟩ := h ⟨fun ⟨po, eo, h⟩ => hfail po eo h, hb, hmc, hinit, hms⟩
  exact ⟨po, hfail po _, by simpa only [extend_with_resource_limit', if_false] using h⟩

end backend_itreeProof
