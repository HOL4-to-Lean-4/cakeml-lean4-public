import CakeML.Compiler.Backend.WordCse
import CakeML.Compiler.Backend.Semantics.WordConvs

open Classical
noncomputable section
namespace Aux.M13PartE
open HOL wordLang word_cse wordConvs

/-- Predicates that only look at the leaves of a program and accept every move. -/
structure Leafy (Q : prog → Prop) : Prop where
  move : ∀ a b, Q (.Move a b)
  must : ∀ p, Q (.MustTerminate p) ↔ Q p
  seq : ∀ p q, Q (.Seq p q) ↔ Q p ∧ Q q
  ite : ∀ c r ri p q, Q (.If c r ri p q) ↔ Q p ∧ Q q
  loop : ∀ n p e, Q (.Loop n p e) ↔ Q p

variable {Q : prog → Prop}

theorem leafyAux (h : Leafy Q) (data : knowledge) (r : Nat) (i : List Nat) (x : prog)
    (hx : Q x) : Q (add_to_data_aux data r i x).2 := by
  unfold add_to_data_aux
  repeat' first | split | exact hx | exact h.move _ _

theorem leafyLoad (h : Leafy Q) (data : knowledge) (r : Nat) (i : List Nat) (x : prog)
    (hx : Q x) : Q (add_to_load_aux data r i x).2 := by
  unfold add_to_load_aux
  repeat' first | split | exact hx | exact h.move _ _

theorem constSnd (data : knowledge) (r : Nat) (w : Int) :
    (add_to_data_const data r w).2 = .Inst (.Const r w) := by
  simp only [add_to_data_const]
  split <;> rfl

theorem leafyInst (h : Leafy Q) (data : knowledge) (i : asm.inst) (hx : Q (.Inst i)) :
    Q (word_cseInst data i).2 := by
  cases i with
  | Skip => exact hx
  | Const r w =>
    simp only [word_cseInst]
    split
    · exact hx
    · rw [constSnd]; exact hx
  | Arith a =>
    simp only [word_cseInst]
    split
    · exact leafyAux h _ _ _ _ hx
    · exact hx
  | Mem op r a =>
    cases a with
    | Addr a ofs =>
      simp only [word_cseInst]
      split
      · exact hx
      · split
        · exact hx
        · exact leafyLoad h _ _ _ _ hx
  | FP f => exact hx

theorem leafyCse (h : Leafy Q) : ∀ (p : prog) (data : knowledge), Q p → Q (word_cse data p).2
  | .MustTerminate p, data, hp => by
    rw [word_cse]
    exact (h.must _).mpr (leafyCse h p data ((h.must _).mp hp))
  | .Seq p q, data, hp => by
    rw [word_cse]
    exact (h.seq _ _).mpr ⟨leafyCse h p data ((h.seq _ _).mp hp).1,
      leafyCse h q _ ((h.seq _ _).mp hp).2⟩
  | .If c r ri p q, data, hp => by
    rw [word_cse]
    exact (h.ite _ _ _ _ _).mpr ⟨leafyCse h p data ((h.ite _ _ _ _ _).mp hp).1,
      leafyCse h q data ((h.ite _ _ _ _ _).mp hp).2⟩
  | .Loop n p e, data, hp => by
    rw [word_cse]
    exact (h.loop _ _ _).mpr (leafyCse h p empty_data ((h.loop _ _ _).mp hp))
  | .Inst i, data, hp => by
    rw [word_cse]
    exact leafyInst h data i hp
  | .Get r x, data, hp => by
    simp only [word_cse]
    repeat' first | split | exact hp | exact h.move _ _
  | .Set x e, data, hp => by
    simp only [word_cse]
    repeat' first | split | exact hp
  | .OpCurrHeap b r1 r2, data, hp => by
    simp only [word_cse]
    split
    · exact hp
    · exact leafyAux h _ _ _ _ hp
  | .LocValue r l, data, hp => by
    simp only [word_cse]
    exact leafyAux h _ _ _ _ hp
  | .Skip, _, hp | .Move _ _, _, hp | .Assign _ _, _, hp | .Store _ _, _, hp
  | .Call _ _ _ _, _, hp | .Alloc _ _, _, hp | .StoreConsts _ _ _ _ _, _, hp
  | .Raise _, _, hp | .Return _ _, _, hp | .Break _, _, hp | .Continue _, _, hp
  | .Tick, _, hp | .Install _ _ _ _ _ _, _, hp | .DataBufferWrite _ _, _, hp
  | .FFI _ _ _ _ _ _, _, hp | .ShareInst _ _ _, _, hp | .PtrEq _ _ _ _ _, _, hp => by
    simpa only [word_cse] using hp

theorem leafyStack (P : Nat → Prop) : Leafy (every_stack_var P) := by
  constructor <;> intros <;> simp [every_stack_var]

theorem leafyCall : Leafy call_arg_convention := by
  constructor <;> intros <;> simp [call_arg_convention]

theorem leafyEvery (P : asm.inst → Prop) : Leafy (every_inst P) := by
  constructor <;> intros <;> simp [every_inst]

theorem leafyFull (c : asm.asm_config) : Leafy (full_inst_ok_less c) := by
  constructor <;> intros <;> simp [full_inst_ok_less]

theorem leafyPre : Leafy pre_alloc_conventions := by
  constructor <;> intros <;>
    simp [pre_alloc_conventions, every_stack_var, call_arg_convention] <;> grind

theorem leafyRun (h : Leafy Q) {p q : prog} {data data' : knowledge}
    (hp : Q p) (he : word_cse data p = (data', q)) : Q q := by
  have := leafyCse h p data hp
  rwa [he] at this

end Aux.M13PartE
