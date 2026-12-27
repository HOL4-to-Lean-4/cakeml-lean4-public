import CakeML.Aux.M20PartP.State

noncomputable section
namespace Aux.M20PartP
open Classical HOL stackLang stackSem stack_names misc
open backend_common (metadata)
open wordSem (word_loc)
variable {α C F : Type} {f : spt Nat}
variable {c : Compiler C} {s : state α C F}

theorem renMem (c : Compiler C) (f : spt Nat) (s : state α C F) :
    (ren c f s).memory = s.memory := rfl
theorem renDom (c : Compiler C) (f : spt Nat) (s : state α C F) :
    (ren c f s).mdomain = s.mdomain := rfl
theorem renBe (c : Compiler C) (f : spt Nat) (s : state α C F) :
    (ren c f s).be = s.be := rfl
theorem renFfi (c : Compiler C) (f : spt Nat) (s : state α C F) :
    (ren c f s).ffi = s.ffi := rfl
theorem renClk (c : Compiler C) (f : spt Nat) (s : state α C F) :
    (ren c f s).clock = s.clock := rfl
theorem renDec (c : Compiler C) (f : spt Nat) (s : state α C F) :
    dec_clock (ren c f s) = ren c f (dec_clock s) := rfl

set_option maxHeartbeats 1000000 in
theorem simFFI (L : Laws α F c f) (s : state α C F) (idx a b d e g) :
    Sim c f (.FFI idx a b d e g) s := by
  unfold Sim
  rw [comp, evaluate, evaluate]
  simp only [find_name, L.get, renMem, renDom, renBe, renFfi]
  split
  · split
    · split
      · rfl
      · have h := renRestrict L s s.ffi_save_regs
        simp only [post, ren] at h ⊢
        rw [h]
    · rfl
  · rfl

theorem simShared (L : Laws α F c f) (s : state α C F) (op r a off) :
    Sim c f (.ShMemOp op r (.Addr a off)) s := by
  unfold Sim
  rw [comp, evaluate, evaluate]
  simp only [find_name, word_exp, List.map_cons, List.map_nil, L.get, renClk,
    renDec, L.shm, renEmpty L]
  split
  · split <;> rfl
  · rfl

def leaf : prog → Prop
  | .Seq .. | .If .. | .Loop .. | .Call .. | .RawCall .. | .JumpLower .. | .Install .. => False
  | _ => True

set_option maxHeartbeats 2000000 in
theorem simLeaf (L : Laws α F c f) (p : prog) (h : Good c f s) (b : leaf p) : Sim c f p s := by
  cases p <;> try exact False.elim b
  case FFI => exact simFFI L _ _ _ _ _ _ _
  case ShMemOp op r a => cases a; exact simShared L _ _ _ _ _
  all_goals unfold Sim; rw [comp,evaluate,evaluate]
  case Inst i =>
    rw [L.ins]
    cases inst i s <;> rfl
  case Tick =>
    rw [renClk]
    split
    · rw [renEmpty L]; rfl
    · rfl
  case Halt =>
    simp only [find_name,L.get,renEmpty L]
    split <;> rfl
  case LocValue =>
    simp only [find_name, L.loc]
    split
    · rw [← L.put]; rfl
    · rfl
  case Return => simp only [find_name,L.get]; split <;> rfl
  case Raise => simp only [find_name,L.get]; split <;> rfl
  all_goals try rfl
  all_goals simp [ren, post, h.alloc, h.store, h.stack]

end Aux.M20PartP
