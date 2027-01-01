import CakeML.Aux.PartA.PrefixLub
import CakeML.Compiler.Backend.Proofs.DataToWordProofDefs
import CakeML.Compiler.Backend.Proofs.DataToWordGcProof
import CakeML.Compiler.Backend.Proofs.WordToWordProof
import CakeML.Compiler.Backend.Semantics.DataProps

noncomputable section
open Classical HOL
namespace Aux.M19PartN
open sptree (lookup domain)
open backend_common (metadata)

open ffi (outcome behaviour io_event Fail Terminate Diverge Resource_limit_hit)
open Aux.M5PartC (belowIff lubExists lext)
open Aux.M17PartQ (lazy_prefix prefix_trans)
open semanticsProps (extend_with_resource_limit')

structure Trace where
  bad : Nat → Prop
  out : Nat → Option outcome
  io : Nat → List io_event
  grows : ∀ i j, i ≤ j → isPREFIX (io i) (io j)
  failure : ∀ i j, i ≤ j → bad i → bad j
  stable : ∀ i j o, i ≤ j → out i = some o → out j = some o ∧ io j = io i

namespace Trace

def history (d : Trace) := IMAGE (fun k => llist.fromList (d.io k)) UNIV

def ends (d : Trace) (b : behaviour) := ∃ k o, d.out k = some o ∧ b = Terminate o (d.io k)

def run (d : Trace) : behaviour :=
  if ∃ k, d.bad k then Fail else
  match option_some d.ends with
  | none => Diverge (build_lprefix_lub d.history)
  | some b => b

theorem valid {d : Trace} (h : d.run ≠ Fail) (k : Nat) : ¬ d.bad k := by
  intro e
  exact h (if_pos ⟨k,e⟩)

theorem lub (d : Trace) : lprefix_lub d.history (build_lprefix_lub d.history) := by
  apply _root_.Aux.PrefixLub.build_lprefix_lub_thm
  rintro _ _ ⟨i,rfl,_⟩ ⟨j,rfl,_⟩
  rcases Nat.le_total i j with h | h
  · exact .inl (lazy_prefix (d.grows i j h))
  · exact .inr (lazy_prefix (d.grows j i h))

theorem upper {d w : Trace} (h : ∀ i, ∃ j, isPREFIX (d.io i) (w.io j)) :
    LPREFIX (build_lprefix_lub d.history) (build_lprefix_lub w.history) := by
  apply d.lub.2
  rintro _ ⟨i,rfl,_⟩
  obtain ⟨j,hj⟩ := h i
  have p := w.lub.1 _ ⟨j,rfl,trivial⟩
  exact (belowIff _ _).mpr fun n x a =>
    (belowIff _ _).mp p n x ((belowIff _ _).mp (lazy_prefix hj) n x a)

theorem finish {d : Trace} (h : ¬ ∃ k, d.bad k) {k o} (e : d.out k = some o) :
    d.run = Terminate o (d.io k) := by
  unfold run
  rw [if_neg h]
  cases he : option_some d.ends with
  | none =>
    have hx : ∃ b, d.ends b := ⟨_, k, o, e, rfl⟩
    simp [option_some, hx] at he
  | some b =>
    obtain ⟨i,p,g,rfl⟩ := Aux.M17PartQ.chosen he
    obtain ⟨a,c⟩ := d.stable k (max k i) o (Nat.le_max_left ..) e
    obtain ⟨b,f⟩ := d.stable i (max k i) p (Nat.le_max_right ..) g
    rw [Option.some.inj (b.symm.trans a), f.symm.trans c]

theorem limit {d : Trace} (h : d.run ≠ Fail) (i : Nat) {xs} (p : isPREFIX xs (d.io i)) :
    IN (Terminate Resource_limit_hit xs) (semanticsProps.extend_with_resource_limit (INSERT d.run EMPTY)) := by
  have hn : ¬ ∃ k, d.bad k := fun ⟨k,hk⟩ => valid h k hk
  unfold run
  rw [if_neg hn]
  cases he : option_some d.ends with
  | none =>
    refine .inr ⟨xs,rfl,_,.inl rfl,?_⟩
    have u := d.lub.1 _ ⟨i,rfl,trivial⟩
    exact (belowIff _ _).mpr fun n x a =>
      (belowIff _ _).mp u n x ((belowIff _ _).mp (lazy_prefix p) n x a)
  | some b =>
    obtain ⟨k,o,g,rfl⟩ := Aux.M17PartQ.chosen he
    refine .inl (.inr ⟨xs,rfl,o,d.io k,.inl rfl,prefix_trans p ?_⟩)
    have q := d.grows i (max i k) (Nat.le_max_left ..)
    rwa [(d.stable _ _ o (Nat.le_max_right ..) g).2] at q

/-- Every source clock has a matching target clock at least as large.
A resource failure may shorten the event list when precision is not required. -/
def Sim (d w : Trace) (precise : Prop) := ∀ i, ∃ j, i ≤ j ∧ ¬ w.bad j ∧
  ((w.out j = d.out i ∧ w.io j = d.io i) ∨
   (¬precise ∧ w.out j = some Resource_limit_hit ∧ isPREFIX (w.io j) (d.io i)))

theorem transfer {d w : Trace} {precise : Prop} (h : d.run ≠ Fail) (sim : Sim d w precise) :
    IN w.run (extend_with_resource_limit' precise (INSERT d.run EMPTY)) := by
  have hw : ¬ ∃ k, w.bad k := by
    rintro ⟨i,hi⟩
    obtain ⟨j,hj,hn,_⟩ := sim i
    exact hn (w.failure i j hj hi)
  by_cases m : ∀ i, ∃ j, i ≤ j ∧ w.out j = d.out i ∧ w.io j = d.io i
  · have eq : w.ends = d.ends := by
      funext b
      apply propext
      constructor
      · rintro ⟨i,o,g,rfl⟩
        obtain ⟨j,hj,e,f⟩ := m i
        obtain ⟨a,c⟩ := w.stable _ _ _ hj g
        exact ⟨i,o,e.symm.trans a,by rw [← f,c]⟩
      · rintro ⟨i,o,g,rfl⟩
        obtain ⟨j,_,e,f⟩ := m i
        exact ⟨j,o,e.trans g,by rw [f]⟩
    have p : LPREFIX (build_lprefix_lub w.history) (build_lprefix_lub d.history) := by
      apply upper
      intro i
      obtain ⟨j,hj,_,e⟩ := m i
      exact ⟨i,e ▸ w.grows i j hj⟩
    have q : LPREFIX (build_lprefix_lub d.history) (build_lprefix_lub w.history) := by
      apply upper
      intro i
      obtain ⟨j,_,_,e⟩ := m i
      exact ⟨j,by rw [e]; exact Aux.M17PartQ.prefix_self _⟩
    have el : build_lprefix_lub w.history = build_lprefix_lub d.history := by
      apply lext
      intro n
      cases a : (build_lprefix_lub w.history).rep n with
      | some x => exact ((belowIff _ _).mp p n x a).symm
      | none =>
        cases b : (build_lprefix_lub d.history).rep n with
        | none => rfl
        | some x => exact a.symm.trans ((belowIff _ _).mp q n x b)
    have hd : ¬ ∃ k, d.bad k := fun ⟨k,hk⟩ => valid h k hk
    have er : w.run = d.run := by unfold run; rw [if_neg hw,if_neg hd,eq,el]
    rw [er]
    unfold extend_with_resource_limit'
    split
    · exact .inl rfl
    · exact .inl (.inl (.inl rfl))
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp m
    obtain ⟨j,hj,_,e | ⟨np,g,p⟩⟩ := sim i
    · exact (hi ⟨j,hj,e⟩).elim
    rw [finish hw g, extend_with_resource_limit', if_neg np]
    exact limit h i p

end Trace
end Aux.M19PartN
