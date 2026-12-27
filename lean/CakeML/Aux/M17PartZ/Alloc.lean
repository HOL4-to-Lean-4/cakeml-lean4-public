import CakeML.Aux.M17PartZ.Global
import CakeML.Aux.M17PartZ.Memory

noncomputable section
namespace Aux.M17PartZ
open HOL Classical sptree semanticPrimitives

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {α β : Type} {f : dataSem.v → bvlSem.v} [Laws f]
  {r : bviSem.state α β} {t : dataSem.state α β}

open Laws


theorem replicates {γ : Type} (n : Nat) (x : γ) : REPLICATE n x = List.replicate n x := by
  induction n <;> simp [REPLICATE, List.replicate_succ, *]

theorem mRef (h : Rel f r t) : Sim f r t (.MemOp .Ref) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  simp only [bvlSem.do_app, proj, fresh h] at hu
  cases hu
  exact ⟨_, _, rfl, (ptr _ _).symm, upd h _ (.ValueArray z)⟩

theorem mConfigGC (h : Rel f r t) : Sim f r t (.MemOp .ConfigGC) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(i | _ | _ | _ | _), (_ | ⟨(j | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app] at hu
  cases hu
  exact ⟨_, _, rfl, Laws.unit.symm, h⟩

theorem mRefArray (h : Rel f r t) : Sim f r t (.MemOp .RefArray) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(i | _ | _ | _ | _), (_ | ⟨x, (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj, fresh h, replicates] at hu
  split at hu <;> try contradiction
  rename_i hi
  cases hu
  have h' := upd h (LEAST fun p => ¬ IN p (domain t.refs)) (.ValueArray (List.replicate (Num i) x))
  simp only [conv, List.map_replicate] at h'
  refine ⟨_, _, ?_, (ptr _ _).symm, h'⟩
  simp [dataSem.do_app_aux, int_of_num, hi, replicates]

theorem leastEq (h : Rel f r t) :
    (LEAST fun p => ¬ FDOM r.refs p) = LEAST fun p => ¬ IN p (domain t.refs) :=
  fresh h

theorem mRefByte (h : Rel f r t) (flag : Prop) : Sim f r t (.MemOp (.RefByte flag)) := by
  intro z res s e
  rw [bviSem.do_app, if_neg (by simp)] at e
  rcases z with _ | ⟨(i | _ | _ | _ | _), (_ | ⟨(j | _ | _ | _ | _), (_ | ⟨_, _⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at e <;>
    try exact absurd e (show Rerr (Rabort Rtype_error) ≠ Rval (res, s) from by intro h'; cases h')
  by_cases hi : 0 ≤ i ∧ (∃ w : word8, j = Int.ofNat (w2n w)) <;>
    simp only [bviSem.do_app_aux, hi, if_true, if_false, leastEq h, reduceCtorEq] at e
  cases e
  refine ⟨_, _, ?_, (ptr _ _).symm, upd h _ (.ByteArray flag (List.replicate i.toNat (i2w j)))⟩
  simp only [dataSem.do_app_aux, int_of_num, replicates, numNat hi.1]
  split
  · rfl
  · rename_i hn
    exact (hn hi).elim

theorem mMutCons (h : Rel f r t) (tag i : Nat) : Sim f r t (.MemOp (.MutCons tag i)) := by
  intro z res s e
  by_cases hi : i ≥ z.length <;>
    simp [bviSem.do_app, bviSem.do_app_aux, hi, leastEq h] at e
  rcases e with ⟨rfl, rfl⟩
  have h' := upd h (LEAST fun p => ¬ IN p (domain t.refs))
    (.MutBlock tag False (z.take i) (EL i z) (z.drop (i+1)))
  simp only [conv, List.map_take, List.map_drop, getMap z i (Nat.lt_of_not_ge hi)] at *
  refine ⟨_, _, ?_, (ptr _ _).symm, h'⟩
  simp [dataSem.do_app_aux, LENGTH, hi, TAKE, DROP]

theorem mUpdateCons (h : Rel f r t) : Sim f r t (.MemOp .UpdateCons) := by
  intro z res s e
  rw [bviSem.do_app, if_neg (by simp)] at e
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), (_ | ⟨(i | _ | _ | _ | _), (_ | ⟨x, (_ | ⟨_, _⟩)⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at e <;>
    try exact absurd e (show Rerr (Rabort Rtype_error) ≠ Rval (res, s) from by intro h'; cases h')
  simp only [bviSem.do_app_aux] at e
  rw [refs h p] at e
  cases hp : lookup p t.refs with
  | none => simp [hp, OPTION_MAP] at e
  | some a =>
    cases a <;> simp only [hp, OPTION_MAP, conv, List.length_map, reduceCtorEq] at e
    rename_i tag fin l y ys
    by_cases hi : i ≠ Int.ofNat l.length ∨ fin <;> simp only [hi, if_true, if_false, reduceCtorEq] at e
    cases e
    refine ⟨_, _, ?_, Laws.unit.symm, upd h p (.MutBlock tag False l x ys)⟩
    simp only [dataSem.do_app_aux, hp, int_of_num, LENGTH]
    split
    · rename_i he
      exact (hi he).elim
    · rfl

theorem mFinaliseCons [Facts f] (h : Rel f r t) : Sim f r t (.MemOp .FinaliseCons) := by
  intro z res s e
  rw [bviSem.do_app, if_neg (by simp)] at e
  rcases z with _ | ⟨x, (_ | ⟨_, _⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at e <;>
    try exact absurd e (show Rerr (Rabort Rtype_error) ≠ Rval (res, s) from by intro h'; cases h')
  cases he : bviSem.finalise_cons (f x) r.refs with
  | none => simp [bviSem.do_app_aux, he] at e
  | some w =>
    obtain ⟨v, rr⟩ := w
    simp only [bviSem.do_app_aux, he, Option.map_some] at e
    cases e
    obtain ⟨y, tt, ts, hy, rfl, hr⟩ := Facts.finish x _ _ t.tstamps _ rr (refs h) he
    refine ⟨_, y, ?_, rfl, replaceRefs h ts hr⟩
    simp [dataSem.do_app_aux, hy]

theorem mUpdateBit [Facts f] (h : Rel f r t) : Sim f r t (.MemOp .UpdateBit) := by
  intro z res s e
  obtain ⟨u, hu, rfl⟩ := via e (by simp) (by rfl)
  rcases z with _ | ⟨(_ | _ | _ | _ | ⟨b, p⟩), (_ | ⟨(i | _ | _ | _ | _), (_ | ⟨x, (_ | ⟨_, _⟩)⟩)⟩)⟩ <;>
    simp only [List.map_cons, List.map_nil, num, Laws.word, code, ptr, block] at hu <;>
    try exact absurd hu (show bvlSem.Error ≠ Rval (res, u) from by intro h'; cases h')
  simp only [bvlSem.do_app, proj] at hu
  rw [refs h] at hu
  cases hp : lookup p t.refs with
  | none => simp [hp, OPTION_MAP, bvlSem.Error] at hu
  | some a =>
    cases a <;> simp only [hp, OPTION_MAP, conv, bvlSem.Error, LENGTH, List.length_map, reduceCtorEq] at hu
    rename_i flag bs
    split at hu <;> try contradiction
    rename_i hc
    have hd : dataSem.dest_Boolv x = some (f x = bvlSem.Boolv True) := by
      rcases hc.2.2 with hx | hx
      · rw [Facts.dest x _ hx, hx]
        simp
      · rw [Facts.dest x _ hx, hx]
        simp [bvlSem.Boolv, backend_common.bool_to_tag, backend_common.true_tag, backend_common.false_tag]
    cases hu
    refine ⟨_, _, ?_, Laws.unit.symm, upd h p (.ByteArray flag
      (LUPDATE (FCP_UPDATE (Num i % 8) (f x = bvlSem.Boolv True) (EL (Num i / 8) bs)) (Num i / 8) bs))⟩
    simp [dataSem.do_app_aux, hp, hd, int_of_num, LENGTH, hc.1, hc.2.1]

end Aux.M17PartZ
