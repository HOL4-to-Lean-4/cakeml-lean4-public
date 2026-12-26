import CakeML.Aux.M13PartN.Conv

/-! The program conventions as instances of `Conv`. -/

open Classical
noncomputable section
set_option maxHeartbeats 2000000
namespace Aux.M13PartN
open HOL asm wordLang stackLang backend_common misc word_to_stack

structure Base (k : Nat) (P : stackLang.prog → Prop) : Prop where
  seq : ∀ p q, P (.Seq p q) ↔ P p ∧ P q
  load : ∀ r n, r ≤ k+1 → P (.StackLoad r n)
  store : ∀ r n, r ≤ k+1 → P (.StackStore r n)

namespace Base
variable {kf : Nat × Nat × Nat} {P : stackLang.prog → Prop}

theorem loads (B : Base kf.1 P) (l : List (Nat × Nat)) (p : stackLang.prog)
    (hl : ∀ x ∈ l, x.1 ≤ kf.1+1) (hp : P p) : P (wStackLoad l p) := by
  induction l with
  | nil => exact hp
  | cons x xs ih =>
    exact (B.seq _ _).2 ⟨B.load _ _ (hl x (by simp)), ih (fun y hy => hl y (by simp [hy]))⟩

theorem ld1 (B : Base kf.1 P) {r n : Nat} {l} {p : stackLang.prog}
    (h : wReg1 r kf = (l, n)) (hp : P p) : P (wStackLoad l p) := by
  have := B.loads _ p (wReg1_mem r kf) hp; rw [h] at this; exact this

theorem ld12 (B : Base kf.1 P) {r s n m : Nat} {l l'} {p : stackLang.prog}
    (h : wReg1 r kf = (l, n)) (h' : wReg2 s kf = (l', m)) (hp : P p) : P (wStackLoad (l ++ l') p) := by
  apply B.loads _ _ _ hp
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · have := wReg1_mem r kf x; rw [h] at this; exact this hx
  · have := wReg2_mem s kf x; rw [h'] at this; exact this hx

theorem write1 (B : Base kf.1 P) {g : Nat → stackLang.prog} {r : Nat}
    (h1 : r / 2 < kf.1 → P (g (r/2))) (h2 : ¬ r / 2 < kf.1 → P (g kf.1)) : P (wRegWrite1 g r kf) := by
  unfold wRegWrite1; dsimp only; split
  · rename_i h; exact h1 h
  · rename_i h; exact (B.seq _ _).2 ⟨h2 h, B.store _ _ (by omega)⟩

theorem write2 (B : Base kf.1 P) {g : Nat → stackLang.prog} {r : Nat}
    (h1 : r / 2 < kf.1 → P (g (r/2))) (h2 : ¬ r / 2 < kf.1 → P (g (kf.1+1))) : P (wRegWrite2 g r kf) := by
  unfold wRegWrite2; dsimp only; split
  · rename_i h; exact h1 h
  · rename_i h; exact (B.seq _ _).2 ⟨h2 h, B.store _ _ (by omega)⟩

theorem inst (B : Base kf.1 P) (h : ∀ i, P (.Inst i)) (aw : arch_width) (i : asm.inst) :
    P (wInst aw i kf) := by
  have w1 : ∀ (g : Nat → asm.inst) r, P (wRegWrite1 (fun x => .Inst (g x)) r kf) :=
    fun g r => B.write1 (fun _ => h _) (fun _ => h _)
  unfold wInst
  split
  all_goals (try dsimp only)
  all_goals (try split)
  all_goals first
    | exact h _
    | exact w1 _ _
    | exact B.write2 (fun _ => w1 (fun _ => _) _) (fun _ => w1 (fun _ => _) _)
    | skip
  all_goals (apply B.loads)
  all_goals first
    | exact h _
    | exact w1 _ _
    | exact wReg1_mem _ kf
    | (intro x hx
       rcases List.mem_append.mp hx with hx | hx
       · exact wReg1_mem _ kf x hx
       · first
         | exact wReg2_mem _ kf x hx
         | simp at hx)

theorem share (B : Base kf.1 P) (h : ∀ op r a, P (.ShMemOp op r a)) (op : memop) (v : Nat) (a : addr) :
    P (wShareInst op v a kf) := by
  unfold wShareInst
  split
  all_goals dsimp only
  all_goals (apply B.loads)
  all_goals first
    | exact h _ _ _
    | exact B.write1 (fun _ => h _ _ _) (fun _ => h _ _ _)
    | exact wReg1_mem _ kf
    | (intro x hx
       rcases List.mem_append.mp hx with hx | hx
       · exact wReg1_mem _ kf x hx
       · exact wReg2_mem _ kf x hx)

end Base

theorem comp_noi {conf : asm_config} {perf : Bool} {p : wordLang.prog} {bs kf}
    (h : wordConvs.no_install p) : stackProps.no_install (comp conf perf p bs kf).1 := by
  have B : Base kf.1 stackProps.no_install := by constructor <;> simp [stackProps.no_install]
  refine conv_comp (W := wordConvs.no_install) _ _ _ _ _ ?_ h
  constructor
  case inst => intro i _; exact B.inst (by simp [stackProps.no_install]) _ _
  case share => intros; exact B.share (by simp [stackProps.no_install]) _ _ _
  case heap => intros; exact B.write1 (by simp [stackProps.no_install]) (by simp [stackProps.no_install])
  case wcallR =>
    intro vs l p a b d as h hw
    rcases h with _ | ⟨h⟩ <;> simp_all [wordConvs.no_install, wordConvs.not_created_subprogs]
  all_goals (try simp_all [stackProps.no_install, wordConvs.no_install, wordConvs.not_created_subprogs])

theorem comp_nos {conf : asm_config} {perf : Bool} {p : wordLang.prog} {bs kf}
    (h : wordConvs.no_share_inst p) : stackProps.no_shmemop (comp conf perf p bs kf).1 := by
  have B : Base kf.1 stackProps.no_shmemop := by constructor <;> simp [stackProps.no_shmemop]
  refine conv_comp (W := wordConvs.no_share_inst) _ _ _ _ _ ?_ h
  constructor
  case inst => intro i _; exact B.inst (by simp [stackProps.no_shmemop]) _ _
  case heap => intros; exact B.write1 (by simp [stackProps.no_shmemop]) (by simp [stackProps.no_shmemop])
  case wcallR =>
    intro vs l p a b d as h hw
    rcases h with _ | ⟨h⟩ <;> simp_all [wordConvs.no_share_inst, wordConvs.not_created_subprogs]
  all_goals (try simp_all [stackProps.no_shmemop, wordConvs.no_share_inst, wordConvs.not_created_subprogs])

theorem comp_alloc {conf : asm_config} {perf : Bool} {p : wordLang.prog} {bs kf} :
    stackProps.alloc_arg (comp conf perf p bs kf).1 := by
  have B : Base kf.1 stackProps.alloc_arg := by constructor <;> simp [stackProps.alloc_arg]
  refine conv_comp (W := fun _ => True) _ _ _ _ _ ?_ trivial
  constructor
  case inst => intro i _; exact B.inst (by simp [stackProps.alloc_arg]) _ _
  case share => intros; exact B.share (by simp [stackProps.alloc_arg]) _ _ _
  case heap => intros; exact B.write1 (by simp [stackProps.alloc_arg]) (by simp [stackProps.alloc_arg])
  all_goals (try simp_all [stackProps.alloc_arg])

theorem comp_callargs {conf : asm_config} {perf : Bool} {p : wordLang.prog} {bs kf}
    (h : wordConvs.call_arg_convention p) : stackProps.call_args (comp conf perf p bs kf).1 1 2 3 4 0 := by
  have B : Base kf.1 (fun p => stackProps.call_args p 1 2 3 4 0) := by
    constructor <;> simp [stackProps.call_args]
  refine conv_comp (P := fun p => stackProps.call_args p 1 2 3 4 0)
    (W := wordConvs.call_arg_convention) _ _ _ _ _ ?_ h
  constructor
  case inst => intro i _; exact B.inst (by simp [stackProps.call_args]) _ _
  case share => intros; exact B.share (by simp [stackProps.call_args]) _ _ _
  case heap => intros; exact B.write1 (by simp [stackProps.call_args]) (by simp [stackProps.call_args])
  case wcallR =>
    intro vs l p a b d as h hw
    rcases h with _ | ⟨v, q, a', b'⟩ <;> simp only [wordConvs.call_arg_convention] at hw <;>
      exact hw.2.2.1
  all_goals (try simp_all [stackProps.call_args, wordConvs.call_arg_convention])

theorem comp_remove {conf : asm_config} {perf : Bool} {p : wordLang.prog} {bs kf}
    (hk : kf.1+1 < conf.reg_count - conf.avoid_regs.length) :
    stackProps.stack_asm_remove conf (comp conf perf p bs kf).1 := by
  have R : ∀ r, r ≤ kf.1+1 → stackProps.reg_name r conf := by
    intro r hr; unfold stackProps.reg_name; omega
  have B : Base kf.1 (stackProps.stack_asm_remove conf) := by
    constructor <;> simp_all [stackProps.stack_asm_remove]
  refine conv_comp (W := fun _ => True) _ _ _ _ _ ?_ trivial
  constructor
  case inst => intro i _; exact B.inst (by simp [stackProps.stack_asm_remove]) _ _
  case share => intros; exact B.share (by simp [stackProps.stack_asm_remove]) _ _ _
  case heap =>
    intro b d s _
    have := R _ (wReg1_le s kf)
    refine B.write1 (fun h => ?_) (fun h => ?_)
    · exact ⟨R _ (by omega), this⟩
    · exact ⟨R _ (by omega), this⟩
  all_goals (try simp_all [stackProps.stack_asm_remove])

/-! ### Register relations -/

theorem D1 (r : Nat) (kf : Nat × Nat × Nat) :
    (r / 2 < kf.1 ∧ (wReg1 r kf).2 = r / 2) ∨ (¬ r / 2 < kf.1 ∧ (wReg1 r kf).2 = kf.1) := by
  unfold wReg1; dsimp only; split <;> simp_all

theorem E2 (r : Nat) (kf : Nat × Nat × Nat) :
    (r / 2 < kf.1 ∧ (wReg2 r kf).2 = r / 2) ∨ (¬ r / 2 < kf.1 ∧ (wReg2 r kf).2 = kf.1 + 1) := by
  unfold wReg2; dsimp only; split <;> simp_all

theorem Base.w1 {kf : Nat × Nat × Nat} {P : stackLang.prog → Prop} (B : Base kf.1 P)
    {g : Nat → stackLang.prog} {r : Nat}
    (h : ∀ x, (r / 2 < kf.1 ∧ x = r / 2) ∨ (¬ r / 2 < kf.1 ∧ x = kf.1) → P (g x)) :
    P (wRegWrite1 g r kf) :=
  B.write1 (fun e => h _ (.inl ⟨e, rfl⟩)) (fun e => h _ (.inr ⟨e, rfl⟩))

theorem Base.w2 {kf : Nat × Nat × Nat} {P : stackLang.prog → Prop} (B : Base kf.1 P)
    {g : Nat → stackLang.prog} {r : Nat}
    (h : ∀ x, (r / 2 < kf.1 ∧ x = r / 2) ∨ (¬ r / 2 < kf.1 ∧ x = kf.1 + 1) → P (g x)) :
    P (wRegWrite2 g r kf) :=
  B.write2 (fun e => h _ (.inl ⟨e, rfl⟩)) (fun e => h _ (.inr ⟨e, rfl⟩))

theorem Base.l1 {kf : Nat × Nat × Nat} {P : stackLang.prog → Prop} (B : Base kf.1 P)
    {r : Nat} {p : stackLang.prog} (h : P p) : P (wStackLoad (wReg1 r kf).1 p) :=
  B.loads _ _ (wReg1_mem _ _) h

theorem Base.l12 {kf : Nat × Nat × Nat} {P : stackLang.prog → Prop} (B : Base kf.1 P)
    {r s : Nat} {p : stackLang.prog} (h : P p) :
    P (wStackLoad ((wReg1 r kf).1 ++ (wReg2 s kf).1) p) := by
  refine B.loads _ _ ?_ h
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact wReg1_mem _ kf x hx
  · exact wReg2_mem _ kf x hx

theorem comp_bound {conf : asm_config} {perf : Bool} {p : wordLang.prog} {bs kf}
    (h : wordConvs.call_arg_convention p) (hk : 4 ≤ kf.1) (hperf : perf = false) :
    stackProps.reg_bound (comp conf perf p bs kf).1 (kf.1+2) := by
  have B : Base kf.1 (fun p => stackProps.reg_bound p (kf.1+2)) := by
    constructor <;> simp [stackProps.reg_bound] <;> intros <;> omega
  refine conv_comp (P := fun p => stackProps.reg_bound p (kf.1+2))
    (W := wordConvs.call_arg_convention) _ _ _ _ _ ?_ h
  have a1 := fun r => D1 r kf
  have a2 := fun r => E2 r kf
  constructor
  case inst =>
    intro i hi
    simp only [wordConvs.call_arg_convention] at hi
    unfold wInst
    split
    all_goals (try dsimp only)
    all_goals (try split)
    all_goals (try simp only [List.append_nil])
    all_goals (try first | refine B.l12 ?_ | refine B.l1 ?_)
    all_goals (try first | refine B.w1 (fun x hx => ?_) | refine B.w2 (fun y hy => B.w1 (fun x hx => ?_)))
    all_goals simp only [stackProps.reg_bound, stackProps.reg_bound_inst, wordConvs.inst_arg_convention] at hi ⊢
    all_goals grind
  case share =>
    intro op v e a _ _
    unfold wShareInst
    split
    all_goals (try dsimp only)
    all_goals (try first | refine B.l12 ?_ | refine B.l1 ?_)
    all_goals (try refine B.w1 (fun x hx => ?_))
    all_goals simp only [stackProps.reg_bound]
    all_goals grind
  case heap =>
    intro b d s _
    refine B.w1 (fun x hx => ?_)
    simp only [stackProps.reg_bound]
    grind
  case wcallR =>
    intro vs l p a b d as h hw
    rcases h with _ | ⟨v, q, a', b'⟩ <;> simp only [wordConvs.call_arg_convention] at hw <;>
      exact hw.2.2.1
  case install =>
    intro r1 r2 r3 r4 r5 l hi a b ha hb
    simp only [wordConvs.call_arg_convention] at hi
    simp only [stackProps.reg_bound]
    omega
  case ffi =>
    intro i r1 r2 r3 r4 l hi
    simp only [wordConvs.call_arg_convention] at hi
    simp only [stackProps.reg_bound]
    omega
  case ite =>
    intro c r ri p q h1 h2 h3 h4
    refine ⟨by omega, ?_, h3, h4⟩
    rcases ri with n | n
    · exact Nat.lt_succ_of_le (h2 n rfl)
    · trivial
  case callN =>
    intro d h
    rcases d with d | d
    · simp [stackProps.reg_bound]
    · have := h d rfl; simp [stackProps.reg_bound]; omega
  case callR =>
    intro d p a b h hp
    rcases d with d | d
    · simpa [stackProps.reg_bound] using hp
    · have := h d rfl; exact ⟨by show d < _; omega, hp, by omega, trivial⟩
  case callH =>
    intro d p a b q a' b' h hp hq
    rcases d with d | d
    · exact ⟨trivial, hp, by omega, hq⟩
    · have := h d rfl; exact ⟨by show d < _; omega, hp, by omega, hq⟩
  all_goals (try simp_all [stackProps.reg_bound, stackProps.reg_bound_inst, wordConvs.call_arg_convention])
  case const => exact fun r h => Nat.lt_succ_of_le h
  case move => exact fun a b h h' => ⟨Nat.lt_succ_of_le h, Nat.lt_succ_of_le h'⟩
  all_goals (intros; omega)

end Aux.M13PartN
