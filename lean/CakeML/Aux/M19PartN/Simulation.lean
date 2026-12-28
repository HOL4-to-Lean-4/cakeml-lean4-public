import CakeML.Aux.M19PartN.Runs
import CakeML.Aux.M19PartN.Pop
import CakeML.Compiler.Backend.Proofs.DataToWordAssignMiscProof
import CakeML.Compiler.Backend.Proofs.DataToWordAssignMemProof
import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProof
noncomputable section
open Classical HOL
namespace Aux.M19PartN
open semanticPrimitives (Rval Rerr Rabort Rraise Rtype_error Rtimeout_error Rffi_error)
open wordSem (Result Loc FinalFFI TimeOut NotEnoughSpace Exception Word word_loc)
open dataSem (v)
open data_to_word (config comp adjust_var adjust_sets)
open data_to_word_gcProof
open backendProps (option_le)
open sptree (lookup)
open Aux.M12PartC (ev_Seq ev_If evaluate_ck ev_Call_none ev_Call_some)
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

variable {A C F : Type} [Nonempty A] [Nonempty C] [Nonempty F]

abbrev WR (A : Type) := Option (wordSem.result A)
abbrev err : DR := some (Rerr (Rabort Rtype_error))
abbrev Regs := List (Nat × Nat)
abbrev GC (c : config) := ¬data_to_word.recordtype.config.seldef.gc_kind c = data_to_word.None

/-- Relate the two results when allocation succeeds. A raised exception also carries
the saved return location and the relation obtained by binding the exception value. -/
def Good (c : config) (i j : Nat) (ls : Regs) (t : wordSem.state A C F)
    (r : DR) (u : dataSem.state C F) (q : WR A) (z : wordSem.state A C F) : Prop :=
  match r with
  | none => state_rel c i j u z none ls ∧ q = none ∧ ptr_eq_link c u z
  | some x =>
    match x with
    | .Rval vs => ∃ ws, LENGTH ws = LENGTH vs ∧ state_rel c i j u z (some (ZIP (vs, ws))) ls ∧
        q = some (Result (Loc i j) ws) ∧ ptr_eq_link c u z
    | .Rerr e =>
      match e with
      | .Rraise a => z.ffi = u.ffi ∧ ptr_eq_link c u z ∧ ∃ w b d ll,
        q = some (Exception (mk_loc (wordSem.jump_exc t)) w) ∧
        (wordSem.jump_exc t ≠ none →
          LASTN (LENGTH u.stack + 1) ls = (b,d)::ll ∧
          ∀ m, state_rel c b d (dataSem.set_var m a u) (wordSem.set_var (adjust_var m) w z) none ll)
      | .Rabort a =>
        match a with
        | .Rffi_error f => q = some (FinalFFI f) ∧ z.ffi = u.ffi
        | _ => q = some TimeOut ∧ z.ffi = u.ffi

def Exhaust (c : config) (u : dataSem.state C F) (z : wordSem.state A C F) :=
  isPREFIX z.ffi.io_events u.ffi.io_events ∧ (GC c → ¬u.safe_for_space)

def Sim (c : config) (i j : Nat) (ls : Regs) (t : wordSem.state A C F)
    (p : wordLang.prog) (r : DR) (u : dataSem.state C F) : Prop :=
  ∃ z q, wordSem.evaluate (p,t) = (q,z) ∧ option_le z.stack_max u.stack_max ∧
    (q = some NotEnoughSpace → Exhaust c u z) ∧ (q ≠ some NotEnoughSpace → Good c i j ls t r u q z)

def Correct (c : config) (A : Type) [Nonempty A] (p : dataLang.prog) (s : dataSem.state C F) :=
  ∀ (n l i j : Nat) (r : DR) (u : dataSem.state C F) (t : wordSem.state A C F) (ls : Regs),
    dataSem.evaluate (p,s) = (r,u) → r ≠ err → state_rel c i j s t none ls →
      ptr_eq_link c s t → t.termdep > 1 → Sim c i j ls t (comp c n l p).1 r u

variable {c : config} {s u : dataSem.state C F} {t z : wordSem.state A C F}
  {n l i j : Nat} {ls : List (Nat × Nat)} {r : DR}
  {p : wordLang.prog} {q : Option (wordSem.result A)}

omit [Nonempty A] [Nonempty C] [Nonempty F] in
theorem bound {vs} (h : state_rel c i j s t vs ls) : option_le t.stack_max s.stack_max :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

omit [Nonempty A] [Nonempty C] [Nonempty F] in
theorem zero (h : state_rel c i j s t none ls) : lookup 0 t.locals = some (Loc i j) :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem exactSim (e : wordSem.evaluate (p,t) = (q,z)) (b : option_le z.stack_max u.stack_max)
    (ne : q ≠ some NotEnoughSpace) (g : Good c i j ls t r u q z) :
    Sim c i j ls t p r u := ⟨z,q,e,b,fun h => (ne h).elim,fun _ => g⟩

theorem doneSim (e : wordSem.evaluate (p,t) = (none,z)) (h : state_rel c i j u z none ls)
    (hp : ptr_eq_link c u z) : Sim c i j ls t p none u :=
  exactSim e (bound h) (by simp) ⟨h,rfl,hp⟩

theorem outSim (e : wordSem.evaluate (p,t) = (some NotEnoughSpace,z)) (b : option_le z.stack_max u.stack_max)
    (a : Exhaust c u z) : Sim c i j ls t p r u :=
  ⟨z,_,e,b,fun _ => a,fun h => (h rfl).elim⟩

theorem outLater {d : dataLang.prog} (e : wordSem.evaluate (p,t) = (some NotEnoughSpace,z))
    (b : option_le z.stack_max s.stack_max) (a : Exhaust c s z) (he : dataSem.evaluate (d,s) = (r,u)) :
    Sim c i j ls t p r u :=
  outSim e (backendProps.option_le_trans _ _ _ ⟨b,dataProps.evaluate_option_le_stack_max _ _ _ _ he⟩)
    ⟨Aux.M17PartQ.prefix_trans a.1 (dataProps.evaluate_io_events_mono _ _ _ _ he),
      fun hg hu => a.2 hg (dataProps.evaluate_safe_for_space_mono _ _ _ _ ⟨he,hu⟩)⟩

theorem goodChange {z' : wordSem.state A C F} (h : Good c i j ls z' r u q z)
    (hm : (mk_loc (wordSem.jump_exc z') : word_loc A) = mk_loc (wordSem.jump_exc t))
    (hn : wordSem.jump_exc t ≠ none → wordSem.jump_exc z' ≠ none) :
    Good c i j ls t r u q z := by
  rcases r with _ | (vs | (x | a))
  · exact h
  · exact h
  · obtain ⟨hf,hp,w,b,d,ll,e,g⟩ := h
    exact ⟨hf,hp,w,b,d,ll,by rw [e,hm],fun a => g (hn a)⟩
  · cases a <;> exact h

theorem rebase {z' : wordSem.state A C F} {p' : wordLang.prog}
    (he : wordSem.evaluate (p,t) = wordSem.evaluate (p',z'))
    (hm : (mk_loc (wordSem.jump_exc z') : word_loc A) = mk_loc (wordSem.jump_exc t))
    (hn : wordSem.jump_exc t ≠ none → wordSem.jump_exc z' ≠ none)
    (h : Sim c i j ls z' p' r u) : Sim c i j ls t p r u := by
  obtain ⟨v,w,e,b,a,g⟩ := h
  exact ⟨v,w,he.trans e,b,a,fun ne => goodChange (g ne) hm hn⟩

theorem same {p' : wordLang.prog} (he : wordSem.evaluate (p,t) = wordSem.evaluate (p',t))
    (h : Sim c i j ls t p' r u) : Sim c i j ls t p r u := rebase he rfl id h

omit [Nonempty A] [Nonempty C] [Nonempty F] in
theorem depth (e : wordSem.evaluate (p,t) = (q,z)) : z.termdep = t.termdep := by
  have h := (evaluate_ck p t).2
  rw [e] at h
  exact h

theorem goodResult (h : Good c i j ls t r u q z) (hr : r ≠ none) :
    ¬wordSem.bad_fun_return q := by
  rcases r with _ | (vs | (x | a))
  · contradiction
  · obtain ⟨_,_,_,e,_⟩ := h; rw [e]; exact id
  · obtain ⟨_,_,_,_,_,_,e,_⟩ := h; rw [e]; exact id
  · cases a <;> rw [h.1] <;> exact id

end Aux.M19PartN
