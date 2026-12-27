import CakeML.Aux.M16PartV.Patterns

noncomputable section
open Classical
namespace Aux.M16PartV
open HOL mlstring ast «namespace» semanticPrimitives ml_prog ml_translator ag32Prog x64_target
open ml_translator (Eval)
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def cases_reg_imm : List Shape :=
  [⟨16, [mlit "a"], TypeStamp (mlit "Reg_1") 61 0⟩,
   ⟨17, [mlit "a"], TypeStamp (mlit "Imm_1") 61 1⟩]

theorem checked_reg_imm : Checked cases_reg_imm := by
  simp +decide only [Checked, cases_reg_imm, ALL_DISTINCT, EVERY, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, HD, same_type, stamp.TypeStamp.injEq, pats_bindings,
    pat_bindings, List.nil_append, List.cons_append, mlit, mlstring.implode.injEq, or_false,
    false_or, not_false_eq_true, true_and, and_true, false_and, and_false]
  <;> repeat' first | rfl | apply And.intro | trivial

def tag_reg_imm : asm.reg_imm → Nat
  | .Reg _ => 16
  | .Imm _ => 17

theorem branch_reg_imm {S B : Type} {E : S → sem_env v} {y : S → B}
    (r : ∀ s, Ready (E s)) {x : S → asm.reg_imm} (h : Reads E ASM_REG_IMM_TYPE x)
    (k0 : ∀ {D : Type} (f : D → S) (a0 : D → Nat),
      (∀ s, x (f s) = .Reg (a0 s)) →
      Reads (E ∘ f) NUM a0 → Obs (E ∘ f) (y ∘ f))
    (k1 : ∀ {D : Type} (f : D → S) (a0 : D → Int),
      (∀ s, x (f s) = .Imm (a0 s)) →
      Reads (E ∘ f) INT a0 → Obs (E ∘ f) (y ∘ f)) :
    Obs E y := by
  obtain ⟨e, he⟩ := h
  have read : Reads E NUM (fun s => tag_reg_imm (x s)) := by
    refine ⟨inspect cases_reg_imm e (fun i => Lit (IntLit i)), ?_⟩
    intro s
    apply inspect_eval checked_reg_imm (r s) (he s)
    intro u hu
    dsimp only
    cases hx : x s <;> rw [hx, ASM_REG_IMM_TYPE] at hu
    · obtain ⟨u0, rfl, h0⟩ := hu
      exact ⟨⟨16, [mlit "a"], TypeStamp (mlit "Reg_1") 61 0⟩, (by simp only [cases_reg_imm, List.mem_cons]; exact Or.inl trivial), [u0], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, rfl, h0⟩ := hu
      exact ⟨⟨17, [mlit "a"], TypeStamp (mlit "Imm_1") 61 1⟩, (by simp only [cases_reg_imm, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0], rfl, rfl, Eval_Val_NUM _ _⟩
  have obs := read.bounded 18 (by intro s; cases x s <;> simp [tag_reg_imm])
  apply obs.bind
  intro i
  by_cases hi : ∃ s, tag_reg_imm (x s) = i
  · obtain ⟨s0, rfl⟩ := hi
    cases h0 : x s0 <;> simp only [tag_reg_imm]
    ·
      have hx : ∀ s : {s // tag_reg_imm (x s) = 16}, ∃ a0, x s.val = (asm.reg_imm.Reg a0) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_reg_imm] at hs <;> first | contradiction | exact ⟨_, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k0 Subtype.val a0 eq
      · refine ⟨inspect cases_reg_imm e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_reg_imm (r _) he'
        intro u hu
        rw [ASM_REG_IMM_TYPE] at hu
        obtain ⟨u0, rfl, h0⟩ := hu
        refine ⟨⟨16, [mlit "a"], TypeStamp (mlit "Reg_1") 61 0⟩, (by simp only [cases_reg_imm, List.mem_cons]; exact Or.inl trivial), [u0], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_reg_imm (x s) = 17}, ∃ a0, x s.val = (asm.reg_imm.Imm a0) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_reg_imm] at hs <;> first | contradiction | exact ⟨_, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k1 Subtype.val a0 eq
      · refine ⟨inspect cases_reg_imm e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_reg_imm (r _) he'
        intro u hu
        rw [ASM_REG_IMM_TYPE] at hu
        obtain ⟨u0, rfl, h0⟩ := hu
        refine ⟨⟨17, [mlit "a"], TypeStamp (mlit "Imm_1") 61 1⟩, (by simp only [cases_reg_imm, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
  · intro k
    exact ⟨e, fun s => False.elim (hi ⟨s.val, s.property⟩)⟩

def cases_addr : List Shape :=
  [⟨10, [mlit "a", mlit "b"], TypeStamp (mlit "Addr") 64 0⟩]

theorem checked_addr : Checked cases_addr := by
  simp +decide only [Checked, cases_addr, ALL_DISTINCT, EVERY, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, HD, same_type, stamp.TypeStamp.injEq, pats_bindings,
    pat_bindings, List.nil_append, List.cons_append, mlit, mlstring.implode.injEq, or_false,
    false_or, not_false_eq_true, true_and, and_true, false_and, and_false]
  <;> repeat' first | rfl | apply And.intro | trivial

def tag_addr : asm.addr → Nat
  | .Addr _ _ => 10

theorem branch_addr {S B : Type} {E : S → sem_env v} {y : S → B}
    (r : ∀ s, Ready (E s)) {x : S → asm.addr} (h : Reads E ASM_ADDR_TYPE x)
    (k0 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Int),
      (∀ s, x (f s) = .Addr (a0 s) (a1 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) INT a1 → Obs (E ∘ f) (y ∘ f)) :
    Obs E y := by
  obtain ⟨e, he⟩ := h
  have read : Reads E NUM (fun s => tag_addr (x s)) := by
    refine ⟨inspect cases_addr e (fun i => Lit (IntLit i)), ?_⟩
    intro s
    apply inspect_eval checked_addr (r s) (he s)
    intro u hu
    dsimp only
    cases hx : x s <;> rw [hx, ASM_ADDR_TYPE] at hu
    · obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
      exact ⟨⟨10, [mlit "a", mlit "b"], TypeStamp (mlit "Addr") 64 0⟩, (by simp only [cases_addr, List.mem_cons]; exact Or.inl trivial), [u0, u1], rfl, rfl, Eval_Val_NUM _ _⟩
  have obs := read.bounded 11 (by intro s; cases x s <;> simp [tag_addr])
  apply obs.bind
  intro i
  by_cases hi : ∃ s, tag_addr (x s) = i
  · obtain ⟨s0, rfl⟩ := hi
    cases h0 : x s0 <;> simp only [tag_addr]
    ·
      have hx : ∀ s : {s // tag_addr (x s) = 10}, ∃ a0 a1, x s.val = (asm.addr.Addr a0 a1) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_addr] at hs <;> first | contradiction | exact ⟨_, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k0 Subtype.val a0 a1 eq
      · refine ⟨inspect cases_addr e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_addr (r _) he'
        intro u hu
        rw [ASM_ADDR_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨10, [mlit "a", mlit "b"], TypeStamp (mlit "Addr") 64 0⟩, (by simp only [cases_addr, List.mem_cons]; exact Or.inl trivial), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_addr e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_addr (r _) he'
        intro u hu
        rw [ASM_ADDR_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨10, [mlit "a", mlit "b"], TypeStamp (mlit "Addr") 64 0⟩, (by simp only [cases_addr, List.mem_cons]; exact Or.inl trivial), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
  · intro k
    exact ⟨e, fun s => False.elim (hi ⟨s.val, s.property⟩)⟩

def cases_cmp : List Shape :=
  [⟨2, [], TypeStamp (mlit "Equal_1") 60 0⟩,
   ⟨3, [], TypeStamp (mlit "Lower") 60 1⟩,
   ⟨4, [], TypeStamp (mlit "Less_1") 60 2⟩,
   ⟨5, [], TypeStamp (mlit "Test") 60 3⟩,
   ⟨6, [], TypeStamp (mlit "Notequal") 60 4⟩,
   ⟨7, [], TypeStamp (mlit "Notlower") 60 5⟩,
   ⟨8, [], TypeStamp (mlit "Notless") 60 6⟩,
   ⟨9, [], TypeStamp (mlit "Nottest") 60 7⟩]

theorem checked_cmp : Checked cases_cmp := by
  simp +decide only [Checked, cases_cmp, ALL_DISTINCT, EVERY, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, HD, same_type, stamp.TypeStamp.injEq, pats_bindings,
    pat_bindings, List.nil_append, List.cons_append, mlit, mlstring.implode.injEq, or_false,
    false_or, not_false_eq_true, true_and, and_true, false_and, and_false]
  <;> repeat' first | rfl | apply And.intro | trivial

def tag_cmp : asm.cmp → Nat
  | .Equal => 2
  | .Lower => 3
  | .Less => 4
  | .Test => 5
  | .NotEqual => 6
  | .NotLower => 7
  | .NotLess => 8
  | .NotTest => 9

theorem observe_cmp {S : Type} {E : S → sem_env v}
    (r : ∀ s, Ready (E s)) {x : S → asm.cmp} (h : Reads E ASM_CMP_TYPE x) :
    Obs E x := by
  obtain ⟨e, he⟩ := h
  have read : Reads E NUM (fun s => tag_cmp (x s)) := by
    refine ⟨inspect cases_cmp e (fun i => Lit (IntLit i)), ?_⟩
    intro s
    apply inspect_eval checked_cmp (r s) (he s)
    intro u hu
    dsimp only
    cases hx : x s <;> rw [hx, ASM_CMP_TYPE] at hu
    · subst u
      exact ⟨⟨2, [], TypeStamp (mlit "Equal_1") 60 0⟩, (by simp only [cases_cmp, List.mem_cons]; exact Or.inl trivial), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨3, [], TypeStamp (mlit "Lower") 60 1⟩, (by simp only [cases_cmp, List.mem_cons]; exact Or.inr (Or.inl trivial)), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨4, [], TypeStamp (mlit "Less_1") 60 2⟩, (by simp only [cases_cmp, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨5, [], TypeStamp (mlit "Test") 60 3⟩, (by simp only [cases_cmp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨6, [], TypeStamp (mlit "Notequal") 60 4⟩, (by simp only [cases_cmp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨7, [], TypeStamp (mlit "Notlower") 60 5⟩, (by simp only [cases_cmp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨8, [], TypeStamp (mlit "Notless") 60 6⟩, (by simp only [cases_cmp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨9, [], TypeStamp (mlit "Nottest") 60 7⟩, (by simp only [cases_cmp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))), [], rfl, rfl, Eval_Val_NUM _ _⟩
  have obs := read.bounded 10 (by intro s; cases x s <;> simp [tag_cmp])
  apply obs.det
  intro s t
  cases x s <;> cases x t <;> simp [tag_cmp]

def cases_asm : List Shape :=
  [⟨57, [mlit "a"], TypeStamp (mlit "Inst") 67 0⟩,
   ⟨58, [mlit "a"], TypeStamp (mlit "Jump_1") 67 1⟩,
   ⟨59, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Jumpcmp") 67 2⟩,
   ⟨60, [mlit "a"], TypeStamp (mlit "Call") 67 3⟩,
   ⟨61, [mlit "a"], TypeStamp (mlit "Jumpreg") 67 4⟩,
   ⟨62, [mlit "a", mlit "b"], TypeStamp (mlit "Loc") 67 5⟩]

theorem checked_asm : Checked cases_asm := by
  simp +decide only [Checked, cases_asm, ALL_DISTINCT, EVERY, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, HD, same_type, stamp.TypeStamp.injEq, pats_bindings,
    pat_bindings, List.nil_append, List.cons_append, mlit, mlstring.implode.injEq, or_false,
    false_or, not_false_eq_true, true_and, and_true, false_and, and_false]
  <;> repeat' first | rfl | apply And.intro | trivial

def tag_asm : asm.asm → Nat
  | .Inst _ => 57
  | .Jump _ => 58
  | .JumpCmp _ _ _ _ => 59
  | .Call _ => 60
  | .JumpReg _ => 61
  | .Loc _ _ => 62

theorem branch_asm {S B : Type} {E : S → sem_env v} {y : S → B}
    (r : ∀ s, Ready (E s)) {x : S → asm.asm} (h : Reads E ASM_ASM_TYPE x)
    (k0 : ∀ {D : Type} (f : D → S) (a0 : D → asm.inst),
      (∀ s, x (f s) = .Inst (a0 s)) →
      Reads (E ∘ f) ASM_INST_TYPE a0 → Obs (E ∘ f) (y ∘ f))
    (k1 : ∀ {D : Type} (f : D → S) (a0 : D → Int),
      (∀ s, x (f s) = .Jump (a0 s)) →
      Reads (E ∘ f) INT a0 → Obs (E ∘ f) (y ∘ f))
    (k2 : ∀ {D : Type} (f : D → S) (a0 : D → asm.cmp) (a1 : D → Nat) (a2 : D → asm.reg_imm) (a3 : D → Int),
      (∀ s, x (f s) = .JumpCmp (a0 s) (a1 s) (a2 s) (a3 s)) →
      Reads (E ∘ f) ASM_CMP_TYPE a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) ASM_REG_IMM_TYPE a2 → Reads (E ∘ f) INT a3 → Obs (E ∘ f) (y ∘ f))
    (k3 : ∀ {D : Type} (f : D → S) (a0 : D → Int),
      (∀ s, x (f s) = .Call (a0 s)) →
      Reads (E ∘ f) INT a0 → Obs (E ∘ f) (y ∘ f))
    (k4 : ∀ {D : Type} (f : D → S) (a0 : D → Nat),
      (∀ s, x (f s) = .JumpReg (a0 s)) →
      Reads (E ∘ f) NUM a0 → Obs (E ∘ f) (y ∘ f))
    (k5 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Int),
      (∀ s, x (f s) = .Loc (a0 s) (a1 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) INT a1 → Obs (E ∘ f) (y ∘ f)) :
    Obs E y := by
  obtain ⟨e, he⟩ := h
  have read : Reads E NUM (fun s => tag_asm (x s)) := by
    refine ⟨inspect cases_asm e (fun i => Lit (IntLit i)), ?_⟩
    intro s
    apply inspect_eval checked_asm (r s) (he s)
    intro u hu
    dsimp only
    cases hx : x s <;> rw [hx, ASM_ASM_TYPE] at hu
    · obtain ⟨u0, rfl, h0⟩ := hu
      exact ⟨⟨57, [mlit "a"], TypeStamp (mlit "Inst") 67 0⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inl trivial), [u0], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, rfl, h0⟩ := hu
      exact ⟨⟨58, [mlit "a"], TypeStamp (mlit "Jump_1") 67 1⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
      exact ⟨⟨59, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Jumpcmp") 67 2⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [u0, u1, u2, u3], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, rfl, h0⟩ := hu
      exact ⟨⟨60, [mlit "a"], TypeStamp (mlit "Call") 67 3⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [u0], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, rfl, h0⟩ := hu
      exact ⟨⟨61, [mlit "a"], TypeStamp (mlit "Jumpreg") 67 4⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [u0], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
      exact ⟨⟨62, [mlit "a", mlit "b"], TypeStamp (mlit "Loc") 67 5⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))), [u0, u1], rfl, rfl, Eval_Val_NUM _ _⟩
  have obs := read.bounded 63 (by intro s; cases x s <;> simp [tag_asm])
  apply obs.bind
  intro i
  by_cases hi : ∃ s, tag_asm (x s) = i
  · obtain ⟨s0, rfl⟩ := hi
    cases h0 : x s0 <;> simp only [tag_asm]
    ·
      have hx : ∀ s : {s // tag_asm (x s) = 57}, ∃ a0, x s.val = (asm.asm.Inst a0) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_asm] at hs <;> first | contradiction | exact ⟨_, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k0 Subtype.val a0 eq
      · refine ⟨inspect cases_asm e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_asm (r _) he'
        intro u hu
        rw [ASM_ASM_TYPE] at hu
        obtain ⟨u0, rfl, h0⟩ := hu
        refine ⟨⟨57, [mlit "a"], TypeStamp (mlit "Inst") 67 0⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inl trivial), [u0], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_asm (x s) = 58}, ∃ a0, x s.val = (asm.asm.Jump a0) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_asm] at hs <;> first | contradiction | exact ⟨_, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k1 Subtype.val a0 eq
      · refine ⟨inspect cases_asm e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_asm (r _) he'
        intro u hu
        rw [ASM_ASM_TYPE] at hu
        obtain ⟨u0, rfl, h0⟩ := hu
        refine ⟨⟨58, [mlit "a"], TypeStamp (mlit "Jump_1") 67 1⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_asm (x s) = 59}, ∃ a0 a1 a2 a3, x s.val = (asm.asm.JumpCmp a0 a1 a2 a3) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_asm] at hs <;> first | contradiction | exact ⟨_, _, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a3, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k2 Subtype.val a0 a1 a2 a3 eq
      · refine ⟨inspect cases_asm e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_asm (r _) he'
        intro u hu
        rw [ASM_ASM_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨59, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Jumpcmp") 67 2⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_asm e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_asm (r _) he'
        intro u hu
        rw [ASM_ASM_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨59, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Jumpcmp") 67 2⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_asm e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_asm (r _) he'
        intro u hu
        rw [ASM_ASM_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨59, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Jumpcmp") 67 2⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_asm e (fun _ => Var (Short (mlit "d"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_asm (r _) he'
        intro u hu
        rw [ASM_ASM_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨59, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Jumpcmp") 67 2⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h3
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_asm (x s) = 60}, ∃ a0, x s.val = (asm.asm.Call a0) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_asm] at hs <;> first | contradiction | exact ⟨_, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k3 Subtype.val a0 eq
      · refine ⟨inspect cases_asm e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_asm (r _) he'
        intro u hu
        rw [ASM_ASM_TYPE] at hu
        obtain ⟨u0, rfl, h0⟩ := hu
        refine ⟨⟨60, [mlit "a"], TypeStamp (mlit "Call") 67 3⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [u0], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_asm (x s) = 61}, ∃ a0, x s.val = (asm.asm.JumpReg a0) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_asm] at hs <;> first | contradiction | exact ⟨_, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k4 Subtype.val a0 eq
      · refine ⟨inspect cases_asm e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_asm (r _) he'
        intro u hu
        rw [ASM_ASM_TYPE] at hu
        obtain ⟨u0, rfl, h0⟩ := hu
        refine ⟨⟨61, [mlit "a"], TypeStamp (mlit "Jumpreg") 67 4⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [u0], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_asm (x s) = 62}, ∃ a0 a1, x s.val = (asm.asm.Loc a0 a1) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_asm] at hs <;> first | contradiction | exact ⟨_, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k5 Subtype.val a0 a1 eq
      · refine ⟨inspect cases_asm e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_asm (r _) he'
        intro u hu
        rw [ASM_ASM_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨62, [mlit "a", mlit "b"], TypeStamp (mlit "Loc") 67 5⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_asm e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_asm (r _) he'
        intro u hu
        rw [ASM_ASM_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨62, [mlit "a", mlit "b"], TypeStamp (mlit "Loc") 67 5⟩, (by simp only [cases_asm, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
  · intro k
    exact ⟨e, fun s => False.elim (hi ⟨s.val, s.property⟩)⟩

def cases_inst : List Shape :=
  [⟨52, [], TypeStamp (mlit "Skip") 66 0⟩,
   ⟨53, [mlit "a", mlit "b"], TypeStamp (mlit "Const_1") 66 1⟩,
   ⟨54, [mlit "a"], TypeStamp (mlit "Arith") 66 2⟩,
   ⟨55, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Mem") 66 3⟩,
   ⟨56, [mlit "a"], TypeStamp (mlit "Fp") 66 4⟩]

theorem checked_inst : Checked cases_inst := by
  simp +decide only [Checked, cases_inst, ALL_DISTINCT, EVERY, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, HD, same_type, stamp.TypeStamp.injEq, pats_bindings,
    pat_bindings, List.nil_append, List.cons_append, mlit, mlstring.implode.injEq, or_false,
    false_or, not_false_eq_true, true_and, and_true, false_and, and_false]
  <;> repeat' first | rfl | apply And.intro | trivial

def tag_inst : asm.inst → Nat
  | .Skip => 52
  | .Const _ _ => 53
  | .Arith _ => 54
  | .Mem _ _ _ => 55
  | .FP _ => 56

theorem branch_inst {S B : Type} {E : S → sem_env v} {y : S → B}
    (r : ∀ s, Ready (E s)) {x : S → asm.inst} (h : Reads E ASM_INST_TYPE x)
    (k0 : ∀ {D : Type} (f : D → S),
      (∀ s, x (f s) = .Skip) →
      Obs (E ∘ f) (y ∘ f))
    (k1 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Int),
      (∀ s, x (f s) = .Const (a0 s) (a1 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) INT a1 → Obs (E ∘ f) (y ∘ f))
    (k2 : ∀ {D : Type} (f : D → S) (a0 : D → asm.arith),
      (∀ s, x (f s) = .Arith (a0 s)) →
      Reads (E ∘ f) ASM_ARITH_TYPE a0 → Obs (E ∘ f) (y ∘ f))
    (k3 : ∀ {D : Type} (f : D → S) (a0 : D → asm.memop) (a1 : D → Nat) (a2 : D → asm.addr),
      (∀ s, x (f s) = .Mem (a0 s) (a1 s) (a2 s)) →
      Reads (E ∘ f) ASM_MEMOP_TYPE a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) ASM_ADDR_TYPE a2 → Obs (E ∘ f) (y ∘ f))
    (k4 : ∀ {D : Type} (f : D → S) (a0 : D → asm.fp),
      (∀ s, x (f s) = .FP (a0 s)) →
      Reads (E ∘ f) ASM_FP_TYPE a0 → Obs (E ∘ f) (y ∘ f)) :
    Obs E y := by
  obtain ⟨e, he⟩ := h
  have read : Reads E NUM (fun s => tag_inst (x s)) := by
    refine ⟨inspect cases_inst e (fun i => Lit (IntLit i)), ?_⟩
    intro s
    apply inspect_eval checked_inst (r s) (he s)
    intro u hu
    dsimp only
    cases hx : x s <;> rw [hx, ASM_INST_TYPE] at hu
    · subst u
      exact ⟨⟨52, [], TypeStamp (mlit "Skip") 66 0⟩, (by simp only [cases_inst, List.mem_cons]; exact Or.inl trivial), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
      exact ⟨⟨53, [mlit "a", mlit "b"], TypeStamp (mlit "Const_1") 66 1⟩, (by simp only [cases_inst, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0, u1], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, rfl, h0⟩ := hu
      exact ⟨⟨54, [mlit "a"], TypeStamp (mlit "Arith") 66 2⟩, (by simp only [cases_inst, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [u0], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
      exact ⟨⟨55, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Mem") 66 3⟩, (by simp only [cases_inst, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [u0, u1, u2], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, rfl, h0⟩ := hu
      exact ⟨⟨56, [mlit "a"], TypeStamp (mlit "Fp") 66 4⟩, (by simp only [cases_inst, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [u0], rfl, rfl, Eval_Val_NUM _ _⟩
  have obs := read.bounded 57 (by intro s; cases x s <;> simp [tag_inst])
  apply obs.bind
  intro i
  by_cases hi : ∃ s, tag_inst (x s) = i
  · obtain ⟨s0, rfl⟩ := hi
    cases h0 : x s0 <;> simp only [tag_inst]
    ·
      have hx : ∀ s : {s // tag_inst (x s) = 52}, x s.val = (asm.inst.Skip) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_inst] at hs <;> first | contradiction | exact rfl
      have eq := hx
      apply k0 Subtype.val eq
    ·
      have hx : ∀ s : {s // tag_inst (x s) = 53}, ∃ a0 a1, x s.val = (asm.inst.Const a0 a1) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_inst] at hs <;> first | contradiction | exact ⟨_, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k1 Subtype.val a0 a1 eq
      · refine ⟨inspect cases_inst e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_inst (r _) he'
        intro u hu
        rw [ASM_INST_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨53, [mlit "a", mlit "b"], TypeStamp (mlit "Const_1") 66 1⟩, (by simp only [cases_inst, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_inst e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_inst (r _) he'
        intro u hu
        rw [ASM_INST_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨53, [mlit "a", mlit "b"], TypeStamp (mlit "Const_1") 66 1⟩, (by simp only [cases_inst, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_inst (x s) = 54}, ∃ a0, x s.val = (asm.inst.Arith a0) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_inst] at hs <;> first | contradiction | exact ⟨_, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k2 Subtype.val a0 eq
      · refine ⟨inspect cases_inst e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_inst (r _) he'
        intro u hu
        rw [ASM_INST_TYPE] at hu
        obtain ⟨u0, rfl, h0⟩ := hu
        refine ⟨⟨54, [mlit "a"], TypeStamp (mlit "Arith") 66 2⟩, (by simp only [cases_inst, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [u0], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_inst (x s) = 55}, ∃ a0 a1 a2, x s.val = (asm.inst.Mem a0 a1 a2) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_inst] at hs <;> first | contradiction | exact ⟨_, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k3 Subtype.val a0 a1 a2 eq
      · refine ⟨inspect cases_inst e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_inst (r _) he'
        intro u hu
        rw [ASM_INST_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨55, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Mem") 66 3⟩, (by simp only [cases_inst, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_inst e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_inst (r _) he'
        intro u hu
        rw [ASM_INST_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨55, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Mem") 66 3⟩, (by simp only [cases_inst, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_inst e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_inst (r _) he'
        intro u hu
        rw [ASM_INST_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨55, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Mem") 66 3⟩, (by simp only [cases_inst, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_inst (x s) = 56}, ∃ a0, x s.val = (asm.inst.FP a0) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_inst] at hs <;> first | contradiction | exact ⟨_, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k4 Subtype.val a0 eq
      · refine ⟨inspect cases_inst e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_inst (r _) he'
        intro u hu
        rw [ASM_INST_TYPE] at hu
        obtain ⟨u0, rfl, h0⟩ := hu
        refine ⟨⟨56, [mlit "a"], TypeStamp (mlit "Fp") 66 4⟩, (by simp only [cases_inst, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [u0], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
  · intro k
    exact ⟨e, fun s => False.elim (hi ⟨s.val, s.property⟩)⟩

def cases_memop : List Shape :=
  [⟨44, [], TypeStamp (mlit "Load") 63 0⟩,
   ⟨45, [], TypeStamp (mlit "Load8") 63 1⟩,
   ⟨46, [], TypeStamp (mlit "Load16") 63 2⟩,
   ⟨47, [], TypeStamp (mlit "Load32") 63 3⟩,
   ⟨48, [], TypeStamp (mlit "Store") 63 4⟩,
   ⟨49, [], TypeStamp (mlit "Store8") 63 5⟩,
   ⟨50, [], TypeStamp (mlit "Store16") 63 6⟩,
   ⟨51, [], TypeStamp (mlit "Store32") 63 7⟩]

theorem checked_memop : Checked cases_memop := by
  simp +decide only [Checked, cases_memop, ALL_DISTINCT, EVERY, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, HD, same_type, stamp.TypeStamp.injEq, pats_bindings,
    pat_bindings, List.nil_append, List.cons_append, mlit, mlstring.implode.injEq, or_false,
    false_or, not_false_eq_true, true_and, and_true, false_and, and_false]
  <;> repeat' first | rfl | apply And.intro | trivial

def tag_memop : asm.memop → Nat
  | .Load => 44
  | .Load8 => 45
  | .Load16 => 46
  | .Load32 => 47
  | .Store => 48
  | .Store8 => 49
  | .Store16 => 50
  | .Store32 => 51

theorem observe_memop {S : Type} {E : S → sem_env v}
    (r : ∀ s, Ready (E s)) {x : S → asm.memop} (h : Reads E ASM_MEMOP_TYPE x) :
    Obs E x := by
  obtain ⟨e, he⟩ := h
  have read : Reads E NUM (fun s => tag_memop (x s)) := by
    refine ⟨inspect cases_memop e (fun i => Lit (IntLit i)), ?_⟩
    intro s
    apply inspect_eval checked_memop (r s) (he s)
    intro u hu
    dsimp only
    cases hx : x s <;> rw [hx, ASM_MEMOP_TYPE] at hu
    · subst u
      exact ⟨⟨44, [], TypeStamp (mlit "Load") 63 0⟩, (by simp only [cases_memop, List.mem_cons]; exact Or.inl trivial), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨45, [], TypeStamp (mlit "Load8") 63 1⟩, (by simp only [cases_memop, List.mem_cons]; exact Or.inr (Or.inl trivial)), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨46, [], TypeStamp (mlit "Load16") 63 2⟩, (by simp only [cases_memop, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨47, [], TypeStamp (mlit "Load32") 63 3⟩, (by simp only [cases_memop, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨48, [], TypeStamp (mlit "Store") 63 4⟩, (by simp only [cases_memop, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨49, [], TypeStamp (mlit "Store8") 63 5⟩, (by simp only [cases_memop, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨50, [], TypeStamp (mlit "Store16") 63 6⟩, (by simp only [cases_memop, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨51, [], TypeStamp (mlit "Store32") 63 7⟩, (by simp only [cases_memop, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))), [], rfl, rfl, Eval_Val_NUM _ _⟩
  have obs := read.bounded 52 (by intro s; cases x s <;> simp [tag_memop])
  apply obs.det
  intro s t
  cases x s <;> cases x t <;> simp [tag_memop]

def cases_binop : List Shape :=
  [⟨11, [], TypeStamp (mlit "Add") 59 0⟩,
   ⟨12, [], TypeStamp (mlit "Sub") 59 1⟩,
   ⟨13, [], TypeStamp (mlit "And") 59 2⟩,
   ⟨14, [], TypeStamp (mlit "Or") 59 3⟩,
   ⟨15, [], TypeStamp (mlit "Xor") 59 4⟩]

theorem checked_binop : Checked cases_binop := by
  simp +decide only [Checked, cases_binop, ALL_DISTINCT, EVERY, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, HD, same_type, stamp.TypeStamp.injEq, pats_bindings,
    pat_bindings, List.nil_append, List.cons_append, mlit, mlstring.implode.injEq, or_false,
    false_or, not_false_eq_true, true_and, and_true, false_and, and_false]
  <;> repeat' first | rfl | apply And.intro | trivial

def tag_binop : asm.binop → Nat
  | .Add => 11
  | .Sub => 12
  | .And => 13
  | .Or => 14
  | .Xor => 15

theorem observe_binop {S : Type} {E : S → sem_env v}
    (r : ∀ s, Ready (E s)) {x : S → asm.binop} (h : Reads E ASM_BINOP_TYPE x) :
    Obs E x := by
  obtain ⟨e, he⟩ := h
  have read : Reads E NUM (fun s => tag_binop (x s)) := by
    refine ⟨inspect cases_binop e (fun i => Lit (IntLit i)), ?_⟩
    intro s
    apply inspect_eval checked_binop (r s) (he s)
    intro u hu
    dsimp only
    cases hx : x s <;> rw [hx, ASM_BINOP_TYPE] at hu
    · subst u
      exact ⟨⟨11, [], TypeStamp (mlit "Add") 59 0⟩, (by simp only [cases_binop, List.mem_cons]; exact Or.inl trivial), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨12, [], TypeStamp (mlit "Sub") 59 1⟩, (by simp only [cases_binop, List.mem_cons]; exact Or.inr (Or.inl trivial)), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨13, [], TypeStamp (mlit "And") 59 2⟩, (by simp only [cases_binop, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨14, [], TypeStamp (mlit "Or") 59 3⟩, (by simp only [cases_binop, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨15, [], TypeStamp (mlit "Xor") 59 4⟩, (by simp only [cases_binop, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [], rfl, rfl, Eval_Val_NUM _ _⟩
  have obs := read.bounded 16 (by intro s; cases x s <;> simp [tag_binop])
  apply obs.det
  intro s t
  cases x s <;> cases x t <;> simp [tag_binop]

def cases_shift : List Shape :=
  [⟨63, [], TypeStamp (mlit "Lsl") 26 0⟩,
   ⟨64, [], TypeStamp (mlit "Lsr") 26 1⟩,
   ⟨65, [], TypeStamp (mlit "Asr") 26 2⟩,
   ⟨66, [], TypeStamp (mlit "Ror") 26 3⟩]

theorem checked_shift : Checked cases_shift := by
  simp +decide only [Checked, cases_shift, ALL_DISTINCT, EVERY, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, HD, same_type, stamp.TypeStamp.injEq, pats_bindings,
    pat_bindings, List.nil_append, List.cons_append, mlit, mlstring.implode.injEq, or_false,
    false_or, not_false_eq_true, true_and, and_true, false_and, and_false]
  <;> repeat' first | rfl | apply And.intro | trivial

def tag_shift : ast.shift → Nat
  | .Lsl => 63
  | .Lsr => 64
  | .Asr => 65
  | .Ror => 66

theorem observe_shift {S : Type} {E : S → sem_env v}
    (r : ∀ s, Ready (E s)) {x : S → ast.shift} (h : Reads E AstProg.SHIFT_TYPE x) :
    Obs E x := by
  obtain ⟨e, he⟩ := h
  have read : Reads E NUM (fun s => tag_shift (x s)) := by
    refine ⟨inspect cases_shift e (fun i => Lit (IntLit i)), ?_⟩
    intro s
    apply inspect_eval checked_shift (r s) (he s)
    intro u hu
    dsimp only
    cases hx : x s <;> rw [hx, AstProg.SHIFT_TYPE] at hu
    · subst u
      exact ⟨⟨63, [], TypeStamp (mlit "Lsl") 26 0⟩, (by simp only [cases_shift, List.mem_cons]; exact Or.inl trivial), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨64, [], TypeStamp (mlit "Lsr") 26 1⟩, (by simp only [cases_shift, List.mem_cons]; exact Or.inr (Or.inl trivial)), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨65, [], TypeStamp (mlit "Asr") 26 2⟩, (by simp only [cases_shift, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [], rfl, rfl, Eval_Val_NUM _ _⟩
    · subst u
      exact ⟨⟨66, [], TypeStamp (mlit "Ror") 26 3⟩, (by simp only [cases_shift, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [], rfl, rfl, Eval_Val_NUM _ _⟩
  have obs := read.bounded 67 (by intro s; cases x s <;> simp [tag_shift])
  apply obs.det
  intro s t
  cases x s <;> cases x t <;> simp [tag_shift]

def cases_arith : List Shape :=
  [⟨18, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Binop") 62 0⟩,
   ⟨19, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Shift_1") 62 1⟩,
   ⟨20, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Div_1") 62 2⟩,
   ⟨21, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Longmul") 62 3⟩,
   ⟨22, [mlit "a", mlit "b", mlit "c", mlit "d", mlit "e"], TypeStamp (mlit "Longdiv") 62 4⟩,
   ⟨23, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Addcarry") 62 5⟩,
   ⟨24, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Addoverflow") 62 6⟩,
   ⟨25, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Suboverflow") 62 7⟩,
   ⟨26, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Imul") 62 8⟩,
   ⟨27, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Idiv") 62 9⟩]

theorem checked_arith : Checked cases_arith := by
  simp +decide only [Checked, cases_arith, ALL_DISTINCT, EVERY, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, HD, same_type, stamp.TypeStamp.injEq, pats_bindings,
    pat_bindings, List.nil_append, List.cons_append, mlit, mlstring.implode.injEq, or_false,
    false_or, not_false_eq_true, true_and, and_true, false_and, and_false]
  <;> repeat' first | rfl | apply And.intro | trivial

def tag_arith : asm.arith → Nat
  | .Binop _ _ _ _ => 18
  | .Shift _ _ _ _ => 19
  | .Div _ _ _ => 20
  | .LongMul _ _ _ _ => 21
  | .LongDiv _ _ _ _ _ => 22
  | .AddCarry _ _ _ _ => 23
  | .AddOverflow _ _ _ _ => 24
  | .SubOverflow _ _ _ _ => 25
  | .IMul _ _ _ _ => 26
  | .IDiv _ _ _ _ => 27

theorem branch_arith {S B : Type} {E : S → sem_env v} {y : S → B}
    (r : ∀ s, Ready (E s)) {x : S → asm.arith} (h : Reads E ASM_ARITH_TYPE x)
    (k0 : ∀ {D : Type} (f : D → S) (a0 : D → asm.binop) (a1 : D → Nat) (a2 : D → Nat) (a3 : D → asm.reg_imm),
      (∀ s, x (f s) = .Binop (a0 s) (a1 s) (a2 s) (a3 s)) →
      Reads (E ∘ f) ASM_BINOP_TYPE a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Reads (E ∘ f) ASM_REG_IMM_TYPE a3 → Obs (E ∘ f) (y ∘ f))
    (k1 : ∀ {D : Type} (f : D → S) (a0 : D → ast.shift) (a1 : D → Nat) (a2 : D → Nat) (a3 : D → asm.reg_imm),
      (∀ s, x (f s) = .Shift (a0 s) (a1 s) (a2 s) (a3 s)) →
      Reads (E ∘ f) AstProg.SHIFT_TYPE a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Reads (E ∘ f) ASM_REG_IMM_TYPE a3 → Obs (E ∘ f) (y ∘ f))
    (k2 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat),
      (∀ s, x (f s) = .Div (a0 s) (a1 s) (a2 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Obs (E ∘ f) (y ∘ f))
    (k3 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat) (a3 : D → Nat),
      (∀ s, x (f s) = .LongMul (a0 s) (a1 s) (a2 s) (a3 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Reads (E ∘ f) NUM a3 → Obs (E ∘ f) (y ∘ f))
    (k4 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat) (a3 : D → Nat) (a4 : D → Nat),
      (∀ s, x (f s) = .LongDiv (a0 s) (a1 s) (a2 s) (a3 s) (a4 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Reads (E ∘ f) NUM a3 → Reads (E ∘ f) NUM a4 → Obs (E ∘ f) (y ∘ f))
    (k5 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat) (a3 : D → Nat),
      (∀ s, x (f s) = .AddCarry (a0 s) (a1 s) (a2 s) (a3 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Reads (E ∘ f) NUM a3 → Obs (E ∘ f) (y ∘ f))
    (k6 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat) (a3 : D → Nat),
      (∀ s, x (f s) = .AddOverflow (a0 s) (a1 s) (a2 s) (a3 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Reads (E ∘ f) NUM a3 → Obs (E ∘ f) (y ∘ f))
    (k7 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat) (a3 : D → Nat),
      (∀ s, x (f s) = .SubOverflow (a0 s) (a1 s) (a2 s) (a3 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Reads (E ∘ f) NUM a3 → Obs (E ∘ f) (y ∘ f))
    (k8 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat) (a3 : D → Nat),
      (∀ s, x (f s) = .IMul (a0 s) (a1 s) (a2 s) (a3 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Reads (E ∘ f) NUM a3 → Obs (E ∘ f) (y ∘ f))
    (k9 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat) (a3 : D → Nat),
      (∀ s, x (f s) = .IDiv (a0 s) (a1 s) (a2 s) (a3 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Reads (E ∘ f) NUM a3 → Obs (E ∘ f) (y ∘ f)) :
    Obs E y := by
  obtain ⟨e, he⟩ := h
  have read : Reads E NUM (fun s => tag_arith (x s)) := by
    refine ⟨inspect cases_arith e (fun i => Lit (IntLit i)), ?_⟩
    intro s
    apply inspect_eval checked_arith (r s) (he s)
    intro u hu
    dsimp only
    cases hx : x s <;> rw [hx, ASM_ARITH_TYPE] at hu
    · obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
      exact ⟨⟨18, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Binop") 62 0⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inl trivial), [u0, u1, u2, u3], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
      exact ⟨⟨19, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Shift_1") 62 1⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0, u1, u2, u3], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
      exact ⟨⟨20, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Div_1") 62 2⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [u0, u1, u2], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
      exact ⟨⟨21, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Longmul") 62 3⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [u0, u1, u2, u3], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, u3, u4, rfl, h0, h1, h2, h3, h4⟩ := hu
      exact ⟨⟨22, [mlit "a", mlit "b", mlit "c", mlit "d", mlit "e"], TypeStamp (mlit "Longdiv") 62 4⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [u0, u1, u2, u3, u4], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
      exact ⟨⟨23, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Addcarry") 62 5⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))), [u0, u1, u2, u3], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
      exact ⟨⟨24, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Addoverflow") 62 6⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))), [u0, u1, u2, u3], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
      exact ⟨⟨25, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Suboverflow") 62 7⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))), [u0, u1, u2, u3], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
      exact ⟨⟨26, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Imul") 62 8⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))), [u0, u1, u2, u3], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
      exact ⟨⟨27, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Idiv") 62 9⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))), [u0, u1, u2, u3], rfl, rfl, Eval_Val_NUM _ _⟩
  have obs := read.bounded 28 (by intro s; cases x s <;> simp [tag_arith])
  apply obs.bind
  intro i
  by_cases hi : ∃ s, tag_arith (x s) = i
  · obtain ⟨s0, rfl⟩ := hi
    cases h0 : x s0 <;> simp only [tag_arith]
    ·
      have hx : ∀ s : {s // tag_arith (x s) = 18}, ∃ a0 a1 a2 a3, x s.val = (asm.arith.Binop a0 a1 a2 a3) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_arith] at hs <;> first | contradiction | exact ⟨_, _, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a3, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k0 Subtype.val a0 a1 a2 a3 eq
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨18, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Binop") 62 0⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inl trivial), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨18, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Binop") 62 0⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inl trivial), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨18, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Binop") 62 0⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inl trivial), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "d"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨18, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Binop") 62 0⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inl trivial), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h3
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_arith (x s) = 19}, ∃ a0 a1 a2 a3, x s.val = (asm.arith.Shift a0 a1 a2 a3) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_arith] at hs <;> first | contradiction | exact ⟨_, _, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a3, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k1 Subtype.val a0 a1 a2 a3 eq
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨19, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Shift_1") 62 1⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨19, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Shift_1") 62 1⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨19, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Shift_1") 62 1⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "d"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨19, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Shift_1") 62 1⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h3
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_arith (x s) = 20}, ∃ a0 a1 a2, x s.val = (asm.arith.Div a0 a1 a2) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_arith] at hs <;> first | contradiction | exact ⟨_, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k2 Subtype.val a0 a1 a2 eq
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨20, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Div_1") 62 2⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨20, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Div_1") 62 2⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨20, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Div_1") 62 2⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_arith (x s) = 21}, ∃ a0 a1 a2 a3, x s.val = (asm.arith.LongMul a0 a1 a2 a3) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_arith] at hs <;> first | contradiction | exact ⟨_, _, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a3, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k3 Subtype.val a0 a1 a2 a3 eq
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨21, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Longmul") 62 3⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨21, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Longmul") 62 3⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨21, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Longmul") 62 3⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "d"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨21, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Longmul") 62 3⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h3
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_arith (x s) = 22}, ∃ a0 a1 a2 a3 a4, x s.val = (asm.arith.LongDiv a0 a1 a2 a3 a4) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_arith] at hs <;> first | contradiction | exact ⟨_, _, _, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a3, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a4, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k4 Subtype.val a0 a1 a2 a3 a4 eq
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, u4, rfl, h0, h1, h2, h3, h4⟩ := hu
        refine ⟨⟨22, [mlit "a", mlit "b", mlit "c", mlit "d", mlit "e"], TypeStamp (mlit "Longdiv") 62 4⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [u0, u1, u2, u3, u4], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, u4, rfl, h0, h1, h2, h3, h4⟩ := hu
        refine ⟨⟨22, [mlit "a", mlit "b", mlit "c", mlit "d", mlit "e"], TypeStamp (mlit "Longdiv") 62 4⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [u0, u1, u2, u3, u4], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, u4, rfl, h0, h1, h2, h3, h4⟩ := hu
        refine ⟨⟨22, [mlit "a", mlit "b", mlit "c", mlit "d", mlit "e"], TypeStamp (mlit "Longdiv") 62 4⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [u0, u1, u2, u3, u4], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "d"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, u4, rfl, h0, h1, h2, h3, h4⟩ := hu
        refine ⟨⟨22, [mlit "a", mlit "b", mlit "c", mlit "d", mlit "e"], TypeStamp (mlit "Longdiv") 62 4⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [u0, u1, u2, u3, u4], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h3
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "e"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, u4, rfl, h0, h1, h2, h3, h4⟩ := hu
        refine ⟨⟨22, [mlit "a", mlit "b", mlit "c", mlit "d", mlit "e"], TypeStamp (mlit "Longdiv") 62 4⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [u0, u1, u2, u3, u4], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h4
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_arith (x s) = 23}, ∃ a0 a1 a2 a3, x s.val = (asm.arith.AddCarry a0 a1 a2 a3) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_arith] at hs <;> first | contradiction | exact ⟨_, _, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a3, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k5 Subtype.val a0 a1 a2 a3 eq
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨23, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Addcarry") 62 5⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨23, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Addcarry") 62 5⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨23, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Addcarry") 62 5⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "d"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨23, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Addcarry") 62 5⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h3
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_arith (x s) = 24}, ∃ a0 a1 a2 a3, x s.val = (asm.arith.AddOverflow a0 a1 a2 a3) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_arith] at hs <;> first | contradiction | exact ⟨_, _, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a3, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k6 Subtype.val a0 a1 a2 a3 eq
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨24, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Addoverflow") 62 6⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨24, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Addoverflow") 62 6⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨24, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Addoverflow") 62 6⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "d"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨24, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Addoverflow") 62 6⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h3
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_arith (x s) = 25}, ∃ a0 a1 a2 a3, x s.val = (asm.arith.SubOverflow a0 a1 a2 a3) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_arith] at hs <;> first | contradiction | exact ⟨_, _, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a3, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k7 Subtype.val a0 a1 a2 a3 eq
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨25, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Suboverflow") 62 7⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨25, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Suboverflow") 62 7⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨25, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Suboverflow") 62 7⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "d"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨25, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Suboverflow") 62 7⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h3
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_arith (x s) = 26}, ∃ a0 a1 a2 a3, x s.val = (asm.arith.IMul a0 a1 a2 a3) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_arith] at hs <;> first | contradiction | exact ⟨_, _, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a3, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k8 Subtype.val a0 a1 a2 a3 eq
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨26, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Imul") 62 8⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨26, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Imul") 62 8⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨26, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Imul") 62 8⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "d"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨26, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Imul") 62 8⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h3
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_arith (x s) = 27}, ∃ a0 a1 a2 a3, x s.val = (asm.arith.IDiv a0 a1 a2 a3) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_arith] at hs <;> first | contradiction | exact ⟨_, _, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a3, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k9 Subtype.val a0 a1 a2 a3 eq
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨27, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Idiv") 62 9⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨27, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Idiv") 62 9⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨27, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Idiv") 62 9⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_arith e (fun _ => Var (Short (mlit "d"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_arith (r _) he'
        intro u hu
        rw [ASM_ARITH_TYPE] at hu
        obtain ⟨u0, u1, u2, u3, rfl, h0, h1, h2, h3⟩ := hu
        refine ⟨⟨27, [mlit "a", mlit "b", mlit "c", mlit "d"], TypeStamp (mlit "Idiv") 62 9⟩, (by simp only [cases_arith, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))), [u0, u1, u2, u3], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h3
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
  · intro k
    exact ⟨e, fun s => False.elim (hi ⟨s.val, s.property⟩)⟩

def cases_fp : List Shape :=
  [⟨28, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpless") 65 0⟩,
   ⟨29, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fplessequal") 65 1⟩,
   ⟨30, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpequal") 65 2⟩,
   ⟨31, [mlit "a", mlit "b"], TypeStamp (mlit "Fpabs") 65 3⟩,
   ⟨32, [mlit "a", mlit "b"], TypeStamp (mlit "Fpneg") 65 4⟩,
   ⟨33, [mlit "a", mlit "b"], TypeStamp (mlit "Fpsqrt") 65 5⟩,
   ⟨34, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpadd") 65 6⟩,
   ⟨35, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpsub") 65 7⟩,
   ⟨36, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpmul") 65 8⟩,
   ⟨37, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpdiv") 65 9⟩,
   ⟨38, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpfma") 65 10⟩,
   ⟨39, [mlit "a", mlit "b"], TypeStamp (mlit "Fpmov") 65 11⟩,
   ⟨40, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpmovtoreg") 65 12⟩,
   ⟨41, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpmovfromreg") 65 13⟩,
   ⟨42, [mlit "a", mlit "b"], TypeStamp (mlit "Fptoint") 65 14⟩,
   ⟨43, [mlit "a", mlit "b"], TypeStamp (mlit "Fpfromint") 65 15⟩]

theorem checked_fp : Checked cases_fp := by
  simp +decide only [Checked, cases_fp, ALL_DISTINCT, EVERY, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, HD, same_type, stamp.TypeStamp.injEq, pats_bindings,
    pat_bindings, List.nil_append, List.cons_append, mlit, mlstring.implode.injEq, or_false,
    false_or, not_false_eq_true, true_and, and_true, false_and, and_false]
  <;> repeat' first | rfl | apply And.intro | trivial

def tag_fp : asm.fp → Nat
  | .FPLess _ _ _ => 28
  | .FPLessEqual _ _ _ => 29
  | .FPEqual _ _ _ => 30
  | .FPAbs _ _ => 31
  | .FPNeg _ _ => 32
  | .FPSqrt _ _ => 33
  | .FPAdd _ _ _ => 34
  | .FPSub _ _ _ => 35
  | .FPMul _ _ _ => 36
  | .FPDiv _ _ _ => 37
  | .FPFma _ _ _ => 38
  | .FPMov _ _ => 39
  | .FPMovToReg _ _ _ => 40
  | .FPMovFromReg _ _ _ => 41
  | .FPToInt _ _ => 42
  | .FPFromInt _ _ => 43

theorem branch_fp {S B : Type} {E : S → sem_env v} {y : S → B}
    (r : ∀ s, Ready (E s)) {x : S → asm.fp} (h : Reads E ASM_FP_TYPE x)
    (k0 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat),
      (∀ s, x (f s) = .FPLess (a0 s) (a1 s) (a2 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Obs (E ∘ f) (y ∘ f))
    (k1 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat),
      (∀ s, x (f s) = .FPLessEqual (a0 s) (a1 s) (a2 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Obs (E ∘ f) (y ∘ f))
    (k2 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat),
      (∀ s, x (f s) = .FPEqual (a0 s) (a1 s) (a2 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Obs (E ∘ f) (y ∘ f))
    (k3 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat),
      (∀ s, x (f s) = .FPAbs (a0 s) (a1 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Obs (E ∘ f) (y ∘ f))
    (k4 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat),
      (∀ s, x (f s) = .FPNeg (a0 s) (a1 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Obs (E ∘ f) (y ∘ f))
    (k5 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat),
      (∀ s, x (f s) = .FPSqrt (a0 s) (a1 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Obs (E ∘ f) (y ∘ f))
    (k6 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat),
      (∀ s, x (f s) = .FPAdd (a0 s) (a1 s) (a2 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Obs (E ∘ f) (y ∘ f))
    (k7 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat),
      (∀ s, x (f s) = .FPSub (a0 s) (a1 s) (a2 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Obs (E ∘ f) (y ∘ f))
    (k8 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat),
      (∀ s, x (f s) = .FPMul (a0 s) (a1 s) (a2 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Obs (E ∘ f) (y ∘ f))
    (k9 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat),
      (∀ s, x (f s) = .FPDiv (a0 s) (a1 s) (a2 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Obs (E ∘ f) (y ∘ f))
    (k10 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat),
      (∀ s, x (f s) = .FPFma (a0 s) (a1 s) (a2 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Obs (E ∘ f) (y ∘ f))
    (k11 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat),
      (∀ s, x (f s) = .FPMov (a0 s) (a1 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Obs (E ∘ f) (y ∘ f))
    (k12 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat),
      (∀ s, x (f s) = .FPMovToReg (a0 s) (a1 s) (a2 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Obs (E ∘ f) (y ∘ f))
    (k13 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat) (a2 : D → Nat),
      (∀ s, x (f s) = .FPMovFromReg (a0 s) (a1 s) (a2 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Reads (E ∘ f) NUM a2 → Obs (E ∘ f) (y ∘ f))
    (k14 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat),
      (∀ s, x (f s) = .FPToInt (a0 s) (a1 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Obs (E ∘ f) (y ∘ f))
    (k15 : ∀ {D : Type} (f : D → S) (a0 : D → Nat) (a1 : D → Nat),
      (∀ s, x (f s) = .FPFromInt (a0 s) (a1 s)) →
      Reads (E ∘ f) NUM a0 → Reads (E ∘ f) NUM a1 → Obs (E ∘ f) (y ∘ f)) :
    Obs E y := by
  obtain ⟨e, he⟩ := h
  have read : Reads E NUM (fun s => tag_fp (x s)) := by
    refine ⟨inspect cases_fp e (fun i => Lit (IntLit i)), ?_⟩
    intro s
    apply inspect_eval checked_fp (r s) (he s)
    intro u hu
    dsimp only
    cases hx : x s <;> rw [hx, ASM_FP_TYPE] at hu
    · obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
      exact ⟨⟨28, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpless") 65 0⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inl trivial), [u0, u1, u2], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
      exact ⟨⟨29, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fplessequal") 65 1⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0, u1, u2], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
      exact ⟨⟨30, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpequal") 65 2⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [u0, u1, u2], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
      exact ⟨⟨31, [mlit "a", mlit "b"], TypeStamp (mlit "Fpabs") 65 3⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [u0, u1], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
      exact ⟨⟨32, [mlit "a", mlit "b"], TypeStamp (mlit "Fpneg") 65 4⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [u0, u1], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
      exact ⟨⟨33, [mlit "a", mlit "b"], TypeStamp (mlit "Fpsqrt") 65 5⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))), [u0, u1], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
      exact ⟨⟨34, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpadd") 65 6⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))), [u0, u1, u2], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
      exact ⟨⟨35, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpsub") 65 7⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))), [u0, u1, u2], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
      exact ⟨⟨36, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpmul") 65 8⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))), [u0, u1, u2], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
      exact ⟨⟨37, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpdiv") 65 9⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))), [u0, u1, u2], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
      exact ⟨⟨38, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpfma") 65 10⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))), [u0, u1, u2], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
      exact ⟨⟨39, [mlit "a", mlit "b"], TypeStamp (mlit "Fpmov") 65 11⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))), [u0, u1], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
      exact ⟨⟨40, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpmovtoreg") 65 12⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))), [u0, u1, u2], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
      exact ⟨⟨41, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpmovfromreg") 65 13⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))), [u0, u1, u2], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
      exact ⟨⟨42, [mlit "a", mlit "b"], TypeStamp (mlit "Fptoint") 65 14⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))), [u0, u1], rfl, rfl, Eval_Val_NUM _ _⟩
    · obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
      exact ⟨⟨43, [mlit "a", mlit "b"], TypeStamp (mlit "Fpfromint") 65 15⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))), [u0, u1], rfl, rfl, Eval_Val_NUM _ _⟩
  have obs := read.bounded 44 (by intro s; cases x s <;> simp [tag_fp])
  apply obs.bind
  intro i
  by_cases hi : ∃ s, tag_fp (x s) = i
  · obtain ⟨s0, rfl⟩ := hi
    cases h0 : x s0 <;> simp only [tag_fp]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 28}, ∃ a0 a1 a2, x s.val = (asm.fp.FPLess a0 a1 a2) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k0 Subtype.val a0 a1 a2 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨28, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpless") 65 0⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inl trivial), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨28, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpless") 65 0⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inl trivial), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨28, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpless") 65 0⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inl trivial), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 29}, ∃ a0 a1 a2, x s.val = (asm.fp.FPLessEqual a0 a1 a2) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k1 Subtype.val a0 a1 a2 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨29, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fplessequal") 65 1⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨29, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fplessequal") 65 1⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨29, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fplessequal") 65 1⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inl trivial)), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 30}, ∃ a0 a1 a2, x s.val = (asm.fp.FPEqual a0 a1 a2) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k2 Subtype.val a0 a1 a2 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨30, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpequal") 65 2⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨30, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpequal") 65 2⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨30, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpequal") 65 2⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inl trivial))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 31}, ∃ a0 a1, x s.val = (asm.fp.FPAbs a0 a1) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k3 Subtype.val a0 a1 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨31, [mlit "a", mlit "b"], TypeStamp (mlit "Fpabs") 65 3⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨31, [mlit "a", mlit "b"], TypeStamp (mlit "Fpabs") 65 3⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 32}, ∃ a0 a1, x s.val = (asm.fp.FPNeg a0 a1) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k4 Subtype.val a0 a1 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨32, [mlit "a", mlit "b"], TypeStamp (mlit "Fpneg") 65 4⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨32, [mlit "a", mlit "b"], TypeStamp (mlit "Fpneg") 65 4⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 33}, ∃ a0 a1, x s.val = (asm.fp.FPSqrt a0 a1) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k5 Subtype.val a0 a1 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨33, [mlit "a", mlit "b"], TypeStamp (mlit "Fpsqrt") 65 5⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨33, [mlit "a", mlit "b"], TypeStamp (mlit "Fpsqrt") 65 5⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 34}, ∃ a0 a1 a2, x s.val = (asm.fp.FPAdd a0 a1 a2) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k6 Subtype.val a0 a1 a2 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨34, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpadd") 65 6⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨34, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpadd") 65 6⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨34, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpadd") 65 6⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 35}, ∃ a0 a1 a2, x s.val = (asm.fp.FPSub a0 a1 a2) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k7 Subtype.val a0 a1 a2 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨35, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpsub") 65 7⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨35, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpsub") 65 7⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨35, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpsub") 65 7⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 36}, ∃ a0 a1 a2, x s.val = (asm.fp.FPMul a0 a1 a2) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k8 Subtype.val a0 a1 a2 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨36, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpmul") 65 8⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨36, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpmul") 65 8⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨36, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpmul") 65 8⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 37}, ∃ a0 a1 a2, x s.val = (asm.fp.FPDiv a0 a1 a2) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k9 Subtype.val a0 a1 a2 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨37, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpdiv") 65 9⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨37, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpdiv") 65 9⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨37, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpdiv") 65 9⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 38}, ∃ a0 a1 a2, x s.val = (asm.fp.FPFma a0 a1 a2) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k10 Subtype.val a0 a1 a2 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨38, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpfma") 65 10⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨38, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpfma") 65 10⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨38, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpfma") 65 10⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 39}, ∃ a0 a1, x s.val = (asm.fp.FPMov a0 a1) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k11 Subtype.val a0 a1 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨39, [mlit "a", mlit "b"], TypeStamp (mlit "Fpmov") 65 11⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨39, [mlit "a", mlit "b"], TypeStamp (mlit "Fpmov") 65 11⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 40}, ∃ a0 a1 a2, x s.val = (asm.fp.FPMovToReg a0 a1 a2) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k12 Subtype.val a0 a1 a2 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨40, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpmovtoreg") 65 12⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨40, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpmovtoreg") 65 12⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨40, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpmovtoreg") 65 12⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 41}, ∃ a0 a1 a2, x s.val = (asm.fp.FPMovFromReg a0 a1 a2) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a2, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k13 Subtype.val a0 a1 a2 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨41, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpmovfromreg") 65 13⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨41, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpmovfromreg") 65 13⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "c"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, u2, rfl, h0, h1, h2⟩ := hu
        refine ⟨⟨41, [mlit "a", mlit "b", mlit "c"], TypeStamp (mlit "Fpmovfromreg") 65 13⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))), [u0, u1, u2], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h2
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 42}, ∃ a0 a1, x s.val = (asm.fp.FPToInt a0 a1) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k14 Subtype.val a0 a1 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨42, [mlit "a", mlit "b"], TypeStamp (mlit "Fptoint") 65 14⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨42, [mlit "a", mlit "b"], TypeStamp (mlit "Fptoint") 65 14⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))))), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
    ·
      have hx : ∀ s : {s // tag_fp (x s) = 43}, ∃ a0 a1, x s.val = (asm.fp.FPFromInt a0 a1) := by
        intro s
        have hs := s.property
        cases h : x s.val <;> rw [h, tag_fp] at hs <;> first | contradiction | exact ⟨_, _, rfl⟩
      obtain ⟨a0, hx⟩ := Classical.skolem.mp hx
      obtain ⟨a1, hx⟩ := Classical.skolem.mp hx
      have eq := hx
      apply k15 Subtype.val a0 a1 eq
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "a"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨43, [mlit "a", mlit "b"], TypeStamp (mlit "Fpfromint") 65 15⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h0
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
      · refine ⟨inspect cases_fp e (fun _ => Var (Short (mlit "b"))), ?_⟩
        intro s
        have he' := he s.val
        rw [eq s] at he'
        apply inspect_eval checked_fp (r _) he'
        intro u hu
        rw [ASM_FP_TYPE] at hu
        obtain ⟨u0, u1, rfl, h0, h1⟩ := hu
        refine ⟨⟨43, [mlit "a", mlit "b"], TypeStamp (mlit "Fpfromint") 65 15⟩, (by simp only [cases_fp, List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))), [u0, u1], rfl, rfl, ?_⟩
        apply Eval_Var_Short _ _ h1
        simp +decide [ZIP, write_list, Aux.M5PartA.lookupWrite, mlit]
  · intro k
    exact ⟨e, fun s => False.elim (hi ⟨s.val, s.property⟩)⟩

end Aux.M16PartV
