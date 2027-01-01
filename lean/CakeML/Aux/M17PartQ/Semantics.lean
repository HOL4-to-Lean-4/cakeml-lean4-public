import CakeML.Aux.PartA.PrefixLub
import CakeML.Aux.M17PartQ.EvalClock
noncomputable section
namespace Aux.M17PartQ
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise Rtimeout_error)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {α β : Type}

open ffi (behaviour io_event Diverge Terminate Fail Resource_limit_hit)
open Aux.M5PartC (belowIff belowList lubExists)

theorem lazy_prefix {xs ys : List α} (h : isPREFIX xs ys) :
    LPREFIX (llist.fromList xs) (llist.fromList ys) :=
  (belowIff _ _).mpr ((belowList _ _).mpr h)

theorem trace_lub (xs : List α) (f : Nat → List α)
    (start : isPREFIX xs (f 0))
    (mono : ∀ i j, i ≤ j → isPREFIX (f i) (f j)) :
    LPREFIX (llist.fromList xs)
      (build_lprefix_lub (IMAGE (fun k => llist.fromList (f k)) UNIV)) := by
  let traces := IMAGE (fun k => llist.fromList (f k)) UNIV
  have chain : lprefix_chain traces := by
    rintro _ _ ⟨i,rfl,_⟩ ⟨j,rfl,_⟩
    rcases Nat.le_total i j with h | h
    · exact .inl (lazy_prefix (mono i j h))
    · exact .inr (lazy_prefix (mono j i h))
  have lub : lprefix_lub traces (build_lprefix_lub traces) :=
    _root_.Aux.PrefixLub.build_lprefix_lub_thm chain
  have upper := lub.1 (llist.fromList (f 0)) ⟨0,rfl,trivial⟩
  exact (belowIff _ _).mpr fun n x h =>
    (belowIff _ _).mp upper n x ((belowList _ _).mpr start n x h)

theorem trace_eval (p : dataLang.prog) (init : Nat → state α β)
    (offset : ∀ i d, more d (init i) = init (i+d)) :
    LPREFIX (llist.fromList (init 0).ffi.io_events)
      (build_lprefix_lub (IMAGE (fun k =>
        llist.fromList (evaluate (p,init k)).2.ffi.io_events) UNIV)) := by
  refine trace_lub _ (fun k => (evaluate (p,init k)).2.ffi.io_events)
    (eval_events p (init 0)) ?_
  intro i j h
  have e := (eval_sim p (init i) (j-i)).events
  rw [offset, Nat.add_sub_of_le h] at e
  exact e

theorem chosen {P : α → Prop} {x : α} (h : option_some P = some x) : P x := by
  unfold option_some at h
  split at h
  next e =>
    cases h
    exact Classical.epsilon_spec e
  contradiction

def HasPrefix (xs : List io_event) : behaviour → Prop
  | Diverge l => LPREFIX (llist.fromList xs) l
  | Terminate _ ys => isPREFIX xs ys
  | Fail => True

theorem sem_prefix [Nonempty α] [Nonempty β] (f : ffi.ffi_state α)
    (code : spt (Nat × dataLang.prog × backend_common.metadata))
    (co : Nat → β × List (Nat × Nat × dataLang.prog × backend_common.metadata))
    (cc : β → List (Nat × Nat × dataLang.prog × backend_common.metadata) →
      Option (mlstring.mlstring × List (word (Fin 64)) × β))
    (pe : Nat → Nat → Prop) (aw : asm.arch_width) (lim : limits) (ss : spt Nat) (start : Nat) :
    HasPrefix f.io_events (dataSem.semantics f code co cc pe aw lim ss start) := by
  let p := dataLang.Call none (some start) [] none
  let init := initial_state f code co cc pe aw True lim ss
  unfold dataSem.semantics
  dsimp only
  split
  · trivial
  split
  · exact trace_eval p init (by intros; rfl)
  next res h =>
    obtain ⟨k,t,r,out,he,_,rfl⟩ := chosen h
    have g := eval_events p (init k)
    rw [show evaluate (p,init k) = (some r,t) from he] at g
    exact g

theorem resource_prefix {xs : List io_event} {b : behaviour} (h : HasPrefix xs b) :
    semanticsProps.implements (INSERT (Terminate Resource_limit_hit xs) EMPTY) (INSERT b EMPTY) := by
  rintro nofail _ (rfl | hfalse)
  · cases b with
    | Fail => exact False.elim (nofail (.inl rfl))
    | Terminate t ys => exact .inl (.inr ⟨xs,rfl,t,ys,.inl rfl,h⟩)
    | Diverge l => exact .inr ⟨xs,rfl,l,.inl rfl,h⟩
  · exact False.elim hfalse

end Aux.M17PartQ
