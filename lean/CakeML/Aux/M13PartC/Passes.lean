import CakeML.Compiler.Backend.WordInst
import CakeML.Compiler.Backend.WordAlloc
import CakeML.Compiler.Backend.WordRemove
import CakeML.Aux.M13PartC.Unreach

/-! Conventions kept by `three_to_two_reg`, `apply_colour` and `remove_must_terminate`. -/

open Classical
noncomputable section
namespace Aux.M13PartC
open HOL wordLang word_alloc word_remove word_inst wordConvs asm

/-! ## three_to_two_reg -/

/-- Lift a preservation proof to `three_to_two_reg_fuel`. -/
theorem Cong.three {Q : wordLang.prog → Prop} (C : Cong Q)
    (hi : ∀ i, Q (.Inst i) → Q (three_to_two_reg_fuel 1 (.Inst i)))
    (ho : ∀ b r1 r2, Q (.OpCurrHeap b r1 r2) → Q (.OpCurrHeap b r1 r1))
    (hc : ∀ (G : wordLang.prog → wordLang.prog), (∀ p, Q p → Q (G p)) →
      ∀ d a h, Q (.Call none d a h) →
        Q (.Call none d a (h.map fun (y1,q,y2,y3) => (y1,G q,y2,y3)))) (fuel : Nat) :
    ∀ p, Q p → Q (three_to_two_reg_fuel fuel p) := by
  induction fuel with
  | zero => intro p hp; simpa only [three_to_two_reg_fuel] using hp
  | succ fuel ih =>
    intro p hp
    cases p with
    | Inst i =>
        have := hi i hp
        cases i with
        | Arith a => cases a <;> simpa only [three_to_two_reg_fuel] using this
        | _ => simpa only [three_to_two_reg_fuel] using this
    | OpCurrHeap b r1 r2 =>
        simp only [three_to_two_reg_fuel]
        exact (C.seq _ _).2 ⟨C.move _ _, ho _ _ _ hp⟩
    | Seq p q =>
        have h := (C.seq _ _).1 hp
        simp only [three_to_two_reg_fuel]
        exact (C.seq _ _).2 ⟨ih _ h.1, ih _ h.2⟩
    | If c r ri p q => simp only [three_to_two_reg_fuel]; exact C.ite _ ih _ _ _ _ _ hp
    | MustTerminate p => simp only [three_to_two_reg_fuel]; exact C.must _ ih _ hp
    | Loop a p b => simp only [three_to_two_reg_fuel]; exact C.loop _ ih _ _ _ hp
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩
        · simp only [three_to_two_reg_fuel, Option.map_none]
          exact hc _ ih _ _ _ hp
        · simp only [three_to_two_reg_fuel, Option.map_some]
          exact C.call _ ih _ _ _ _ _ _ _ _ hp
    | _ => simpa only [three_to_two_reg_fuel] using hp

theorem Cong.three_prog {Q : wordLang.prog → Prop} (b : Prop) (p : wordLang.prog)
    (h : ∀ fuel p, Q p → Q (three_to_two_reg_fuel fuel p)) (hp : Q p) :
    Q (three_to_two_reg_prog b p) := by
  unfold three_to_two_reg_prog
  split
  · exact h _ _ hp
  · exact hp

theorem three_not_created (P : wordLang.prog → Prop) (fuel : Nat) (p : wordLang.prog) :
    not_created_subprogs P p → not_created_subprogs P (three_to_two_reg_fuel fuel p) := by
  refine (cong_not_created P).three ?_ ?_ ?_ fuel p
  · intro i _
    cases i with
    | Arith a => cases a <;> simp [three_to_two_reg_fuel, not_created_subprogs]
    | _ => simp [three_to_two_reg_fuel, not_created_subprogs]
  · simp [not_created_subprogs]
  · intro G hG d a h
    rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
      simp only [not_created_subprogs, Option.map_some, Option.map_none]
    · exact id
    · exact fun h => ⟨h.1, trivial, h.2.2.1, hG _ h.2.2.2⟩

theorem three_wf_cutsets (fuel : Nat) (p : wordLang.prog) :
    wf_cutsets p → wf_cutsets (three_to_two_reg_fuel fuel p) := by
  refine cong_wf_cutsets.three ?_ ?_ ?_ fuel p
  · intro i _
    cases i with
    | Arith a => cases a <;> simp [three_to_two_reg_fuel, wf_cutsets]
    | _ => simp [three_to_two_reg_fuel, wf_cutsets]
  · simp [wf_cutsets]
  · simp [wf_cutsets]

theorem three_stack_var (P : Nat → Prop) (fuel : Nat) (p : wordLang.prog) :
    every_stack_var P p → every_stack_var P (three_to_two_reg_fuel fuel p) := by
  refine (cong_stack_var P).three ?_ ?_ ?_ fuel p
  · intro i _
    cases i with
    | Arith a => cases a <;> simp [three_to_two_reg_fuel, every_stack_var]
    | _ => simp [three_to_two_reg_fuel, every_stack_var]
  · simp [every_stack_var]
  · simp [every_stack_var]

theorem three_call_arg (fuel : Nat) (p : wordLang.prog) :
    call_arg_convention p → call_arg_convention (three_to_two_reg_fuel fuel p) := by
  refine cong_call_arg.three ?_ ?_ ?_ fuel p
  · intro i
    cases i with
    | Arith a =>
        cases a with
        | Shift _ _ _ ri => cases ri <;>
            simp [three_to_two_reg_fuel, call_arg_convention, inst_arg_convention]
        | _ => simp [three_to_two_reg_fuel, call_arg_convention, inst_arg_convention]
    | _ => simp [three_to_two_reg_fuel, call_arg_convention, inst_arg_convention]
  · simp [call_arg_convention]
  · intro G hG d a h; simp only [call_arg_convention]; exact id

theorem three_flat_exp (fuel : Nat) (p : wordLang.prog) :
    flat_exp_conventions p → flat_exp_conventions (three_to_two_reg_fuel fuel p) := by
  refine cong_flat_exp.three ?_ ?_ ?_ fuel p
  · intro i _
    cases i with
    | Arith a => cases a <;> simp [three_to_two_reg_fuel, flat_exp_conventions]
    | _ => simp [three_to_two_reg_fuel, flat_exp_conventions]
  · simp [flat_exp_conventions]
  · intro G hG d a h
    rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
      simp only [flat_exp_conventions, Option.map_some, Option.map_none]
    · exact id
    · exact fun h => ⟨trivial, hG _ h.2⟩

theorem three_full_inst (c : asm.asm_config) (fuel : Nat) (p : wordLang.prog) :
    full_inst_ok_less c p → full_inst_ok_less c (three_to_two_reg_fuel fuel p) := by
  refine (cong_full_inst c).three ?_ ?_ ?_ fuel p
  · intro i
    cases i with
    | Arith a =>
        cases a with
        | Binop _ _ _ ri | Shift _ _ _ ri => cases ri <;>
            simp [three_to_two_reg_fuel, full_inst_ok_less, inst_ok_less]
        | _ => simp [three_to_two_reg_fuel, full_inst_ok_less, inst_ok_less]
    | _ => simp only [three_to_two_reg_fuel]; exact id
  · simp [full_inst_ok_less]
  · simp [full_inst_ok_less]

theorem three_labels (fuel : Nat) : ∀ p : wordLang.prog,
    extract_labels (three_to_two_reg_fuel fuel p) = extract_labels p := by
  induction fuel with
  | zero => intro p; simp only [three_to_two_reg_fuel]
  | succ fuel ih =>
    intro p
    cases p with
    | Inst i =>
        cases i with
        | Arith a => cases a <;> simp [three_to_two_reg_fuel, extract_labels]
        | _ => simp [three_to_two_reg_fuel, extract_labels]
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp [three_to_two_reg_fuel, extract_labels, ih]
    | _ => simp [three_to_two_reg_fuel, extract_labels, ih]

theorem three_code_labels (fuel : Nat) : ∀ p : wordLang.prog,
    get_code_labels (three_to_two_reg_fuel fuel p) = get_code_labels p := by
  have hu : HOL.UNION (HOL.EMPTY : HOL.set Nat) HOL.EMPTY = HOL.EMPTY := by
    funext x; simp [HOL.UNION, HOL.EMPTY]
  induction fuel with
  | zero => intro p; simp only [three_to_two_reg_fuel]
  | succ fuel ih =>
    intro p
    cases p with
    | Inst i =>
        cases i with
        | Arith a => cases a <;> simp [three_to_two_reg_fuel, get_code_labels, hu]
        | _ => simp [three_to_two_reg_fuel, get_code_labels]
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp [three_to_two_reg_fuel, get_code_labels, ih]
    | _ => simp [three_to_two_reg_fuel, get_code_labels, ih, hu]

theorem three_good_handlers (n fuel : Nat) : ∀ p : wordLang.prog,
    good_handlers n (three_to_two_reg_fuel fuel p) ↔ good_handlers n p := by
  induction fuel with
  | zero => intro p; simp only [three_to_two_reg_fuel]
  | succ fuel ih =>
    intro p
    cases p with
    | Inst i =>
        cases i with
        | Arith a => cases a <;> simp [three_to_two_reg_fuel, good_handlers]
        | _ => simp [three_to_two_reg_fuel, good_handlers]
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp [three_to_two_reg_fuel, good_handlers, ih]
    | _ => simp [three_to_two_reg_fuel, good_handlers, ih]

theorem three_two_reg (fuel : Nat) : ∀ p : wordLang.prog, sizeOf p ≤ fuel →
    every_inst two_reg_inst (three_to_two_reg_fuel fuel p) := by
  induction fuel with
  | zero => intro p hs; cases p <;> simp at hs
  | succ fuel ih =>
    intro p hs
    cases p with
    | Inst i =>
        cases i with
        | Arith a => cases a <;> simp [three_to_two_reg_fuel, every_inst, two_reg_inst]
        | _ => simp [three_to_two_reg_fuel, every_inst, two_reg_inst]
    | Seq p q | If _ _ _ p q =>
        simp only [three_to_two_reg_fuel, every_inst]
        exact ⟨ih p (by simp at hs; omega), ih q (by simp at hs; omega)⟩
    | MustTerminate p | Loop _ p _ =>
        simp only [three_to_two_reg_fuel, every_inst]
        exact ih p (by simp at hs; omega)
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp only [three_to_two_reg_fuel, every_inst, Option.map_some, Option.map_none]
        · exact ⟨ih p (by simp at hs; omega), trivial⟩
        · exact ⟨ih p (by simp at hs; omega), ih q (by simp at hs; omega)⟩
    | _ => simp [three_to_two_reg_fuel, every_inst, two_reg_inst]

/-! ## apply_colour -/

theorem colour_labels (f : Nat → Nat) (fuel : Nat) : ∀ p : wordLang.prog,
    extract_labels (apply_colour_fuel fuel f p) = extract_labels p := by
  induction fuel with
  | zero => intro p; simp only [apply_colour_fuel]
  | succ fuel ih =>
    intro p
    cases p with
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp [apply_colour_fuel, extract_labels, ih]
    | _ => simp [apply_colour_fuel, extract_labels, ih]

theorem colour_code_labels (f : Nat → Nat) (fuel : Nat) : ∀ p : wordLang.prog,
    get_code_labels (apply_colour_fuel fuel f p) = get_code_labels p := by
  induction fuel with
  | zero => intro p; simp only [apply_colour_fuel]
  | succ fuel ih =>
    intro p
    cases p with
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp [apply_colour_fuel, get_code_labels, ih]
    | _ => simp [apply_colour_fuel, get_code_labels, ih]

theorem colour_not_created (P : wordLang.prog → Prop) (f : Nat → Nat) (fuel : Nat) :
    ∀ p : wordLang.prog,
    not_created_subprogs P (apply_colour_fuel fuel f p) ↔ not_created_subprogs P p := by
  induction fuel with
  | zero => intro p; simp only [apply_colour_fuel]
  | succ fuel ih =>
    intro p
    cases p with
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp [apply_colour_fuel, not_created_subprogs, ih]
    | _ => simp [apply_colour_fuel, not_created_subprogs, ih]

theorem colour_flat_exp (f : Nat → Nat) (fuel : Nat) : ∀ p : wordLang.prog,
    flat_exp_conventions p → flat_exp_conventions (apply_colour_fuel fuel f p) := by
  induction fuel with
  | zero => intro p; simp only [apply_colour_fuel]; exact id
  | succ fuel ih =>
    intro p
    cases p with
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp only [apply_colour_fuel, flat_exp_conventions, Option.map_some, Option.map_none]
        · exact id
        · exact fun h => ⟨trivial, ih _ h.2⟩
        · exact fun h => ⟨ih _ h.1, trivial⟩
        · exact fun h => ⟨ih _ h.1, ih _ h.2⟩
    | Seq p q | If _ _ _ p q =>
        simp only [apply_colour_fuel, flat_exp_conventions]
        exact fun h => ⟨ih _ h.1, ih _ h.2⟩
    | MustTerminate p | Loop _ p _ =>
        simp only [apply_colour_fuel, flat_exp_conventions]; exact ih _
    | Set n e => cases e <;> simp [apply_colour_fuel, flat_exp_conventions, apply_colour_exp]
    | ShareInst op v e =>
        intro h
        unfold flat_exp_conventions at h
        split at h <;>
          simp_all [apply_colour_fuel, flat_exp_conventions, apply_colour_exp]
    | _ => simp [apply_colour_fuel, flat_exp_conventions]

theorem colour_two_reg_inst (f : Nat → Nat) (i : asm.inst) :
    two_reg_inst i → two_reg_inst (apply_colour_inst f i) := by
  cases i with
  | Arith a => cases a <;> simp [two_reg_inst, apply_colour_inst] <;> intro h <;> simp [h]
  | Mem m r a => cases a; cases m <;> simp [two_reg_inst, apply_colour_inst]
  | FP a => cases a <;> simp [two_reg_inst, apply_colour_inst]
  | _ => simp [two_reg_inst, apply_colour_inst]

theorem colour_two_reg (f : Nat → Nat) (fuel : Nat) : ∀ p : wordLang.prog,
    every_inst two_reg_inst p → every_inst two_reg_inst (apply_colour_fuel fuel f p) := by
  induction fuel with
  | zero => intro p; simp only [apply_colour_fuel]; exact id
  | succ fuel ih =>
    intro p
    cases p with
    | Inst i => simpa only [apply_colour_fuel, every_inst] using colour_two_reg_inst f i
    | OpCurrHeap b r1 r2 =>
        simp only [apply_colour_fuel, every_inst, two_reg_inst]
        intro h; rw [h]
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp only [apply_colour_fuel, every_inst, Option.map_some, Option.map_none]
        · exact id
        · exact id
        · exact fun h => ⟨ih _ h.1, trivial⟩
        · exact fun h => ⟨ih _ h.1, ih _ h.2⟩
    | Seq p q | If _ _ _ p q =>
        simp only [apply_colour_fuel, every_inst]
        exact fun h => ⟨ih _ h.1, ih _ h.2⟩
    | MustTerminate p | Loop _ p _ =>
        simp only [apply_colour_fuel, every_inst]; exact ih _
    | _ => simp [apply_colour_fuel, every_inst]

/-- The result of `word_alloc` is the input or a recoloured input. -/
theorem word_alloc_cases (bits fc : Nat) (c : asm.asm_config) (alg k : Nat)
    (prog : wordLang.prog) (co : Option (HOL.num_map Nat)) :
    word_alloc bits fc c alg k prog co = prog ∨
      ∃ f, word_alloc bits fc c alg k prog co = apply_colour f prog := by
  unfold word_alloc
  dsimp only
  split
  · next p ho =>
    right
    unfold oracle_colour_ok at ho
    split at ho
    · cases ho
    · dsimp only at ho
      split at ho
      · cases ho
      · split at ho
        · cases ho; exact ⟨_, rfl⟩
        · cases ho
  · split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl

/-! ## remove_must_terminate -/

theorem remove_labels (fuel : Nat) : ∀ p : wordLang.prog,
    extract_labels (remove_must_terminate_fuel fuel p) = extract_labels p := by
  induction fuel with
  | zero => intro p; simp only [remove_must_terminate_fuel]
  | succ fuel ih =>
    intro p
    cases p with
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp [remove_must_terminate_fuel, extract_labels, ih]
    | _ => simp [remove_must_terminate_fuel, extract_labels, ih]

theorem remove_code_labels (fuel : Nat) : ∀ p : wordLang.prog,
    get_code_labels (remove_must_terminate_fuel fuel p) = get_code_labels p := by
  induction fuel with
  | zero => intro p; simp only [remove_must_terminate_fuel]
  | succ fuel ih =>
    intro p
    cases p with
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp [remove_must_terminate_fuel, get_code_labels, ih]
    | _ => simp [remove_must_terminate_fuel, get_code_labels, ih]

theorem remove_flat_exp (fuel : Nat) : ∀ p : wordLang.prog,
    flat_exp_conventions (remove_must_terminate_fuel fuel p) ↔ flat_exp_conventions p := by
  induction fuel with
  | zero => intro p; simp only [remove_must_terminate_fuel]
  | succ fuel ih =>
    intro p
    cases p with
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp [remove_must_terminate_fuel, flat_exp_conventions, ih]
    | Seq _ _ | If _ _ _ _ _ | MustTerminate _ | Loop _ _ _ =>
        simp [remove_must_terminate_fuel, flat_exp_conventions, ih]
    | _ => simp only [remove_must_terminate_fuel]

theorem remove_full_inst (c : asm.asm_config) (fuel : Nat) : ∀ p : wordLang.prog,
    full_inst_ok_less c (remove_must_terminate_fuel fuel p) ↔ full_inst_ok_less c p := by
  induction fuel with
  | zero => intro p; simp only [remove_must_terminate_fuel]
  | succ fuel ih =>
    intro p
    cases p with
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp [remove_must_terminate_fuel, full_inst_ok_less, ih]
    | Seq _ _ | If _ _ _ _ _ | MustTerminate _ | Loop _ _ _ =>
        simp [remove_must_terminate_fuel, full_inst_ok_less, ih]
    | _ => simp only [remove_must_terminate_fuel]

theorem remove_every_inst (P : asm.inst → Prop) (fuel : Nat) : ∀ p : wordLang.prog,
    every_inst P (remove_must_terminate_fuel fuel p) ↔ every_inst P p := by
  induction fuel with
  | zero => intro p; simp only [remove_must_terminate_fuel]
  | succ fuel ih =>
    intro p
    cases p with
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp [remove_must_terminate_fuel, every_inst, ih]
    | Seq _ _ | If _ _ _ _ _ | MustTerminate _ | Loop _ _ _ =>
        simp [remove_must_terminate_fuel, every_inst, ih]
    | _ => simp only [remove_must_terminate_fuel]

theorem remove_call_arg (fuel : Nat) : ∀ p : wordLang.prog,
    call_arg_convention (remove_must_terminate_fuel fuel p) ↔ call_arg_convention p := by
  induction fuel with
  | zero => intro p; simp only [remove_must_terminate_fuel]
  | succ fuel ih =>
    intro p
    cases p with
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp only [remove_must_terminate_fuel, call_arg_convention, ih, Option.map_some,
            Option.map_none]
    | Seq _ _ | If _ _ _ _ _ | MustTerminate _ | Loop _ _ _ =>
        simp only [remove_must_terminate_fuel, call_arg_convention, ih]
    | _ => simp only [remove_must_terminate_fuel]

theorem remove_stack_var (P : Nat → Prop) (fuel : Nat) : ∀ p : wordLang.prog,
    every_stack_var P (remove_must_terminate_fuel fuel p) ↔ every_stack_var P p := by
  induction fuel with
  | zero => intro p; simp only [remove_must_terminate_fuel]
  | succ fuel ih =>
    intro p
    cases p with
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp only [remove_must_terminate_fuel, every_stack_var, ih, Option.map_some,
            Option.map_none]
    | Seq _ _ | If _ _ _ _ _ | MustTerminate _ | Loop _ _ _ =>
        simp only [remove_must_terminate_fuel, every_stack_var, ih]
    | _ => simp only [remove_must_terminate_fuel]

theorem remove_every_var (bits : Nat) (P : Nat → Prop) (fuel : Nat) : ∀ p : wordLang.prog,
    every_var bits P (remove_must_terminate_fuel fuel p) ↔ every_var bits P p := by
  induction fuel with
  | zero => intro p; simp only [remove_must_terminate_fuel]
  | succ fuel ih =>
    intro p
    cases p with
    | Call r d a h =>
        rcases r with _ | ⟨x1,x2,p,x3,x4⟩ <;> rcases h with _ | ⟨y1,q,y2,y3⟩ <;>
          simp only [remove_must_terminate_fuel, every_var, ih, Option.map_some,
            Option.map_none]
    | Seq _ _ | If _ _ _ _ _ | MustTerminate _ | Loop _ _ _ =>
        simp only [remove_must_terminate_fuel, every_var, ih]
    | _ => simp only [remove_must_terminate_fuel]

end Aux.M13PartC
