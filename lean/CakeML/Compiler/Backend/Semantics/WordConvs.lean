import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.RegAlloc.RegAlloc
import CakeML.Aux.M12PartF.Conventions
import CakeML.Aux.M12PartF.Max

open Classical
noncomputable section
set_option maxHeartbeats 1000000
namespace wordConvs
open HOL asm wordLang reg_alloc

/- HOL4: labels_rel old_labs new_labs <=> (ALL_DISTINCT old_labs ==> ALL_DISTINCT new_labs) /\ set new_labs SUBSET set old_labs -/
def labels_rel {α : Type} (old_labs new_labs : List α) : Prop :=
  (ALL_DISTINCT old_labs → ALL_DISTINCT new_labs) ∧ HOL.SUBSET (HOL.LIST_TO_SET new_labs) (HOL.LIST_TO_SET old_labs)

/- HOL4: flat_exp_conventions equations -/
def flat_exp_conventions : wordLang.prog → Prop
  | .Assign _ _ | .Store _ _ => False
  | .Set _ (.Var _) => True
  | .Set _ _ => False
  | .ShareInst _ _ (.Var _) => True
  | .ShareInst _ _ (.Op .Add [.Var _, .Const _]) => True
  | .ShareInst _ _ _ => False
  | .Seq p q | .If _ _ _ p q => flat_exp_conventions p ∧ flat_exp_conventions q
  | .Loop _ p _ | .MustTerminate p => flat_exp_conventions p
  | .Call r _ _ h => (match r with | none => True | some (_, _, p, _, _) => flat_exp_conventions p) ∧ (match h with | none => True | some (_, q, _, _) => flat_exp_conventions q)
  | _ => True

/- HOL4: inst_arg_convention equations -/
def inst_arg_convention : inst → Prop
  | .Arith (.AddCarry _ _ _ r4) | .Arith (.AddOverflow _ _ _ r4) | .Arith (.SubOverflow _ _ _ r4) => r4 = 0
  | .Arith (.Shift _ _ _ (.Reg r)) => r = 8
  | .Arith (.IMul _ _ _ ro) => ro = 0
  | .Arith (.IDiv rq rr ra _) => rq = 0 ∧ rr = 6 ∧ ra = 0
  | .Arith (.LongMul r1 r2 r3 r4) => r1 = 6 ∧ r2 = 0 ∧ r3 = 0 ∧ r4 = 4
  | .Arith (.LongDiv r1 r2 r3 r4 _) => r1 = 0 ∧ r2 = 6 ∧ r3 = 6 ∧ r4 = 0
  | _ => True

/- HOL4: call_arg_convention equations -/
def call_arg_convention : wordLang.prog → Prop
  | .Inst i => inst_arg_convention i
  | .Return _ ys => ys = GENLIST (fun x => 2 * (x + 1)) ys.length
  | .Raise y => y = 2
  | .Install ptr len cptr _ _ _ => ptr = 2 ∧ len = 4 ∧ cptr = 6
  | .FFI _ ptr len ptr2 len2 _ => ptr = 2 ∧ len = 4 ∧ ptr2 = 6 ∧ len2 = 8
  | .Alloc n _ => n = 2
  | .StoreConsts a b c d _ => a = 0 ∧ b = 2 ∧ c = 4 ∧ d = 6
  | .Call r _ args h => match r with
      | none => args = GENLIST (fun x => 2*x) args.length
      | some (vs, _, p, _, _) => args = GENLIST (fun x => 2*(x+1)) args.length ∧ vs = GENLIST (fun x => 2*(x+1)) vs.length ∧ call_arg_convention p ∧ match h with | none => True | some (v,q,_,_) => v = 2 ∧ call_arg_convention q
  | .MustTerminate p | .Loop _ p _ => call_arg_convention p
  | .Seq p q | .If _ _ _ p q => call_arg_convention p ∧ call_arg_convention q
  | _ => True

/- HOL4: pre_alloc_conventions p = every_stack_var is_stack_var p /\ call_arg_convention p -/
def pre_alloc_conventions (p : wordLang.prog) : Prop := every_stack_var is_stack_var p ∧ call_arg_convention p

/- HOL4: post_alloc_conventions bits k prog = every_var bits is_phy_var prog /\ every_stack_var (\x. x >= 2*k) prog /\ call_arg_convention prog -/
def post_alloc_conventions (bits k : Nat) (p : wordLang.prog) : Prop := every_var bits is_phy_var p ∧ every_stack_var (fun x => x ≥ 2*k) p ∧ call_arg_convention p

/- HOL4: extract_labels equations -/
def extract_labels : wordLang.prog → List (Nat × Nat)
  | .Call r _ _ h => match r with
      | none => []
      | some (_, _, p, l1, l2) => match h with
          | none => [(l1,l2)] ++ extract_labels p
          | some (_, q, a, b) => [(l1,l2), (a,b)] ++ extract_labels p ++ extract_labels q
  | .MustTerminate p | .Loop _ p _ => extract_labels p
  | .Seq p q | .If _ _ _ p q => extract_labels p ++ extract_labels q
  | _ => []

/- HOL4: get_code_labels equations -/
def get_code_labels : wordLang.prog → HOL.set Nat
  | .Call r d _ h => HOL.UNION (match d with | some x => HOL.INSERT x HOL.EMPTY | none => HOL.EMPTY)
      (HOL.UNION (match r with | some (_,_,p,_,_) => get_code_labels p | none => HOL.EMPTY)
        (match h with | some (_,p,_,_) => get_code_labels p | none => HOL.EMPTY))
  | .Seq p q | .If _ _ _ p q => HOL.UNION (get_code_labels p) (get_code_labels q)
  | .Loop _ p _ | .MustTerminate p => get_code_labels p
  | .LocValue _ l => HOL.INSERT l HOL.EMPTY
  | _ => HOL.EMPTY

/- HOL4: good_handlers equations -/
def good_handlers (n : Nat) : wordLang.prog → Prop
  | .Call r _ _ h => match r with | none => True | some (_,_,p,_,_) => good_handlers n p ∧ match h with | some (_,q,l1,_) => l1 = n ∧ good_handlers n q | none => True
  | .Seq p q | .If _ _ _ p q => good_handlers n p ∧ good_handlers n q
  | .Loop _ p _ | .MustTerminate p => good_handlers n p
  | _ => True

/- HOL4: good_code_labels p elabs = EVERY (...) p /\ BIGUNION (...) SUBSET ... -/
def good_code_labels {α β : Type} (p : List (Nat × α × wordLang.prog × β)) (elabs : HOL.set Nat) : Prop :=
  EVERY (fun t => good_handlers t.1 t.2.2.1) p ∧ HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (p.map (fun t => get_code_labels t.2.2.1))))
    (HOL.UNION (HOL.LIST_TO_SET (p.map (fun t => t.1))) elabs)

/- HOL4: not_created_subprogs and specialisations -/
def not_created_subprogs (P : wordLang.prog → Prop) : wordLang.prog → Prop
  | .MustTerminate p => P (.MustTerminate .Skip) ∧ not_created_subprogs P p
  | .Seq p q | .If _ _ _ p q => not_created_subprogs P p ∧ not_created_subprogs P q
  | .Loop _ p _ => not_created_subprogs P p
  | .Call r d _ h => P (.Call none d [] none) ∧ (match r with | none => True | some (_,_,p,_,_) => not_created_subprogs P p) ∧ (match h with | none => True | some (_,p,l1,_) => P (.Call none none [] (some (0,.Skip,l1,0))) ∧ not_created_subprogs P p)
  | .Alloc _ _ => P (.Alloc 0 (.LN,.LN))
  | .LocValue _ l => P (.LocValue 0 l)
  | .ShareInst _ _ _ => P (.ShareInst (HOL.ARB : memop) 0 (.Var 0))
  | .Install _ _ _ _ _ _ => P (.Install 0 0 0 0 0 (.LN,.LN))
  | .PtrEq _ _ _ _ _ => P (.PtrEq 0 0 0 0 0)
  | _ => True

def no_alloc (p : wordLang.prog) : Prop := not_created_subprogs (fun q => q ≠ .Alloc 0 (.LN,.LN)) p
def no_install (p : wordLang.prog) : Prop := not_created_subprogs (fun q => q ≠ .Install 0 0 0 0 0 (.LN,.LN)) p
def no_mt (p : wordLang.prog) : Prop := not_created_subprogs (fun q => q ≠ .MustTerminate .Skip) p
def no_share_inst (p : wordLang.prog) : Prop := not_created_subprogs (fun q => q ≠ .ShareInst (HOL.ARB : memop) 0 (.Var 0)) p

/- HOL4: ptr_eq_free equations -/
def ptr_eq_free (ns : HOL.set Nat) : wordLang.prog → Prop
  | .PtrEq _ _ _ _ _ | .Install _ _ _ _ _ _ => False
  | .Call r d _ h => (match d with | some n => n ∈ ns | none => False) ∧ (match r with | some (_,_,p,_,_) => ptr_eq_free ns p | none => True) ∧ (match h with | some (_,p,_,_) => ptr_eq_free ns p | none => True)
  | .Seq p q | .If _ _ _ p q => ptr_eq_free ns p ∧ ptr_eq_free ns q
  | .MustTerminate p | .Loop _ p _ => ptr_eq_free ns p
  | _ => True

abbrev word_get_code_labels := get_code_labels
abbrev word_good_handlers := good_handlers
abbrev word_good_code_labels {α β : Type} := @good_code_labels α β
/- HOL4: inst_ok_less equations -/
def inst_ok_less (c : asm_config) : inst → Prop
  | .Arith (.Binop b _ _ (.Imm w)) => c.valid_imm (.inl b) w
  | .Arith (.Shift l _ _ (.Imm i)) => (i = 0 → l = .Lsl) ∧ 0 ≤ i ∧ i < Int.ofNat (isa_bits c)
  | .Arith (.Div _ _ _) => c.ISA = .ARMv8 ∨ c.ISA = .MIPS ∨ c.ISA = .RISC_V
  | .Arith (.LongMul r1 r2 r3 r4) => (c.ISA = .ARMv7 → r1 ≠ r2) ∧ ((c.ISA = .ARMv8 ∨ c.ISA = .RISC_V ∨ c.ISA = .Ag32) → r1 ≠ r3 ∧ r1 ≠ r4)
  | .Arith (.LongDiv _ _ _ _ _) => c.ISA = .x86_64
  | .Arith (.AddCarry r1 _ r3 r4) => (c.ISA = .MIPS ∨ c.ISA = .RISC_V → r1 ≠ r3 ∧ r1 ≠ r4)
  | .Arith (.AddOverflow r1 _ r3 _) | .Arith (.SubOverflow r1 _ r3 _) => (c.ISA = .MIPS ∨ c.ISA = .RISC_V → r1 ≠ r3)
  | .Arith (.IMul rd _ _ ro) => (c.ISA = .x86_64 ∨ c.ISA = .ARMv7 ∨ c.ISA = .ARMv8 ∨ c.ISA = .MIPS ∨ c.ISA = .RISC_V) ∧ rd ≠ ro
  | .Arith (.IDiv rq rr _ rb) => (c.ISA = .x86_64 ∨ c.ISA = .ARMv8 ∨ c.ISA = .MIPS ∨ c.ISA = .RISC_V) ∧ rq ≠ rr ∧ (c.ISA = .x86_64 → rb ≠ rr)
  | .Arith _ => True
  | .Mem m _ (.Addr _ w) => if m = .Load ∨ m = .Store ∨ m = .Load16 ∨ m = .Store16 ∨ m = .Load32 ∨ m = .Store32 then asm.addr_offset_ok c w else if m = .Load16 ∨ m = .Store16 then asm.hw_offset_ok c w else asm.byte_offset_ok c w
  | .FP (.FPLess _ d1 d2) | .FP (.FPLessEqual _ d1 d2) | .FP (.FPEqual _ d1 d2) => fp_reg_ok d1 c ∧ fp_reg_ok d2 c
  | .FP (.FPAbs d1 d2) | .FP (.FPNeg d1 d2) => (c.two_reg_arith → d1 ≠ d2) ∧ fp_reg_ok d1 c ∧ fp_reg_ok d2 c
  | .FP (.FPSqrt d1 d2) => fp_reg_ok d1 c ∧ fp_reg_ok d2 c
  | .FP (.FPAdd d1 d2 d3) | .FP (.FPSub d1 d2 d3) | .FP (.FPMul d1 d2 d3) | .FP (.FPDiv d1 d2 d3) => (c.two_reg_arith → d1 = d2) ∧ fp_reg_ok d1 c ∧ fp_reg_ok d2 c ∧ fp_reg_ok d3 c
  | .FP (.FPFma d1 d2 d3) => c.ISA = .ARMv7 ∧ 2 < c.fp_reg_count ∧ fp_reg_ok d1 c ∧ fp_reg_ok d2 c ∧ fp_reg_ok d3 c
  | .FP (.FPMov d1 d2) | .FP (.FPToInt d1 d2) | .FP (.FPFromInt d1 d2) => fp_reg_ok d1 c ∧ fp_reg_ok d2 c
  | .FP (.FPMovToReg r1 r2 d) | .FP (.FPMovFromReg d r1 r2) => (isa_bits c = 32 → r1 ≠ r2) ∧ fp_reg_ok d c
  | _ => True

/- HOL4: distinct_tar_reg equations -/
def distinct_tar_reg : inst → Prop
  | .Arith (.Binop _ r1 _ ri) | .Arith (.Shift _ r1 _ ri) => ri ≠ .Reg r1
  | .Arith (.AddCarry r1 _ r3 r4) => r1 ≠ r3 ∧ r1 ≠ r4
  | .Arith (.AddOverflow r1 _ r3 _) | .Arith (.SubOverflow r1 _ r3 _) => r1 ≠ r3
  | .Arith (.IMul rd _ rb _) => rd ≠ rb
  | _ => True

/- HOL4: two_reg_inst equations -/
def two_reg_inst : inst → Prop
  | .Arith (.Binop _ r1 r2 _) | .Arith (.Shift _ r1 r2 _) | .Arith (.AddCarry r1 r2 _ _) | .Arith (.AddOverflow r1 r2 _ _) | .Arith (.SubOverflow r1 r2 _ _) => r1 = r2
  | .Arith (.IMul rd ra _ _) => rd = ra
  | _ => True

/- HOL4: every_inst P equations -/
def every_inst (P : inst → Prop) : wordLang.prog → Prop
  | .Inst i => P i
  | .Seq p q | .If _ _ _ p q => every_inst P p ∧ every_inst P q
  | .Loop _ p _ | .MustTerminate p => every_inst P p
  | .OpCurrHeap b r1 r2 => P (.Arith (.Binop b r1 r2 (.Reg r2)))
  | .Call r _ _ h => match r with | none => True | some (_, _, p, _, _) => every_inst P p ∧ match h with | none => True | some (_, q, _, _) => every_inst P q
  | _ => True

/- HOL4: full_inst_ok_less c equations -/
def full_inst_ok_less (c : asm_config) : wordLang.prog → Prop
  | .Inst i => inst_ok_less c i
  | .Seq p q | .If _ _ _ p q => full_inst_ok_less c p ∧ full_inst_ok_less c q
  | .Loop _ p _ | .MustTerminate p => full_inst_ok_less c p
  | .Call r _ _ h => match r with | none => True | some (_, _, p, _, _) => full_inst_ok_less c p ∧ match h with | none => True | some (_, q, _, _) => full_inst_ok_less c q
  | .ShareInst op _ e => match wordLang.exp_to_addr e with | some (.Addr _ w) => if op = .Load ∨ op = .Store ∨ op = .Load32 ∨ op = .Store32 then asm.addr_offset_ok c w else if op = .Load16 ∨ op = .Store16 then asm.hw_offset_ok c w else asm.byte_offset_ok c w | none => False
  | _ => True

/- HOL4: wf_names t = wf (FST t) /\ wf (SND t) -/
def wf_names {α β : Type} (t : HOL.num_map α × HOL.num_map β) : Prop := sptree.wf t.1 ∧ sptree.wf t.2

/- HOL4: wf_cutsets equations -/
def wf_cutsets : wordLang.prog → Prop
  | .Alloc _ s | .Install _ _ _ _ _ s | .FFI _ _ _ _ _ s => wf_names s
  | .Call r _ _ h => match r with | none => True | some (_, s, p, _, _) => wf_names s ∧ wf_cutsets p ∧ match h with | none => True | some (_, q, _, _) => wf_cutsets q
  | .MustTerminate p => wf_cutsets p
  | .Loop names p exit_names => sptree.wf names ∧ sptree.wf exit_names ∧ wf_cutsets p
  | .Seq p q | .If _ _ _ p q => wf_cutsets p ∧ wf_cutsets q
  | _ => True

/- HOL4: ∀bits P inst Q. (∀x. P x ⇒ Q x) ∧ every_var_inst bits P inst ⇒ every_var_inst bits Q inst -/
theorem every_var_inst_mono : ∀ bits P inst Q, (∀ x, P x → Q x) ∧ every_var_inst bits P inst → every_var_inst bits Q inst := by
  intro bits P i Q h
  cases i with
  | Arith a =>
      cases a <;> simp_all [every_var_inst, every_var_imm]
      all_goals try (split at * <;> simp_all [every_var_imm])
      all_goals grind only
  | Mem m r a => cases m <;> cases a <;> simp_all [every_var_inst] <;> grind only
  | FP f => cases f <;> by_cases hb : bits = 64 <;> simp_all [every_var_inst, hb] <;> grind only
  | _ => simp_all [every_var_inst]
  all_goals grind only
/- HOL4: ∀P exp Q. (∀x. P x ⇒ Q x) ∧ every_var_exp P exp ⇒ every_var_exp Q exp -/
theorem every_var_exp_mono : ∀ P exp Q, (∀ x, P x → Q x) ∧ every_var_exp P exp → every_var_exp Q exp := by
  intro P e Q h
  fun_induction every_var_exp P e <;> simp_all [every_var_exp]
  all_goals grind only
/- HOL4: ∀P names Q. (∀x. P x ⇒ Q x) ∧ every_name P names ⇒ every_name Q names -/
theorem every_name_mono : ∀ P names Q, (∀ x, P x → Q x) ∧ every_name P names → every_name Q names := by
  intro P names Q ⟨h,hp⟩
  simp only [every_name, Aux.M12PartF.every_iff] at *
  exact ⟨fun x hx => h x (hp.1 x hx), fun x hx => h x (hp.2 x hx)⟩
/- HOL4: ∀bits P prog Q. (∀x. P x ⇒ Q x) ∧ every_var bits P prog ⇒ every_var bits Q prog -/
theorem every_var_mono : ∀ bits P prog Q, (∀ x, P x → Q x) ∧ every_var bits P prog → every_var bits Q prog := by
  intro bits P p Q ⟨h,hp⟩
  have hi : ∀ i, every_var_inst bits P i → every_var_inst bits Q i :=
    fun i hp => every_var_inst_mono bits P i Q ⟨h,hp⟩
  have he : ∀ e, every_var_exp P e → every_var_exp Q e :=
    fun e hp => every_var_exp_mono P e Q ⟨h,hp⟩
  have hm := Aux.M12PartF.imm_mono P Q h
  revert hp
  fun_induction every_var bits P p
  case case15 r d args h ih =>
    rcases r with _ | ⟨vs, ns, p, a, b⟩ <;>
      rcases h with _ | ⟨v, q, a, b⟩ <;>
      simp_all [every_var, every_name, Aux.M12PartF.every_iff] <;> grind only
  all_goals simp_all [every_var, every_name, Aux.M12PartF.every_iff]
  all_goals grind only
/- HOL4: ∀bits P inst Q. every_var_inst bits P inst ∧ every_var_inst bits Q inst ⇔ every_var_inst bits (λx. P x ∧ Q x) inst -/
theorem every_var_inst_conj : ∀ bits P inst Q, every_var_inst bits P inst ∧ every_var_inst bits Q inst ↔ every_var_inst bits (fun x => P x ∧ Q x) inst := by
  intro bits P i Q
  cases i with
  | Arith a =>
      cases a <;> simp_all [every_var_inst, every_var_imm]
      all_goals try (split at * <;> simp_all [every_var_imm])
      all_goals grind only
  | Mem m r a => cases m <;> cases a <;> simp_all [every_var_inst] <;> grind only
  | FP f => cases f <;> by_cases hb : bits = 64 <;> simp_all [every_var_inst, hb] <;> grind only
  | _ => simp_all [every_var_inst]
  all_goals grind only
/- HOL4: ∀P exp Q. every_var_exp P exp ∧ every_var_exp Q exp ⇔ every_var_exp (λx. P x ∧ Q x) exp -/
theorem every_var_exp_conj : ∀ P exp Q, every_var_exp P exp ∧ every_var_exp Q exp ↔ every_var_exp (fun x => P x ∧ Q x) exp := by
  intro P e Q
  induction e using exp.rec (motive_2 := fun es => ((∀ e ∈ es, every_var_exp P e) ∧ (∀ e ∈ es, every_var_exp Q e)) ↔ ∀ e ∈ es, every_var_exp (fun x => P x ∧ Q x) e) <;>
    simp_all [every_var_exp]
  all_goals grind only
/- HOL4: ∀P names Q. every_name P names ∧ every_name Q names ⇔ every_name (λx. P x ∧ Q x) names -/
theorem every_name_conj : ∀ P names Q, every_name P names ∧ every_name Q names ↔ every_name (fun x => P x ∧ Q x) names := by
  intro P names Q
  simp only [every_name, Aux.M12PartF.every_iff]
  grind
/- HOL4: ∀bits P prog Q. every_var bits P prog ∧ every_var bits Q prog ⇔ every_var bits (λx. P x ∧ Q x) prog -/
theorem every_var_conj : ∀ bits P prog Q, every_var bits P prog ∧ every_var bits Q prog ↔ every_var bits (fun x => P x ∧ Q x) prog := by
  intro bits P p Q
  fun_induction every_var bits P p
  case case15 r d args h ih =>
    rcases r with _ | ⟨vs, ns, p, a, b⟩ <;>
      rcases h with _ | ⟨v, q, a, b⟩ <;>
      simp_all [every_var, every_name, Aux.M12PartF.every_iff] <;> grind only
  all_goals
    simp_all [every_var, every_name, Aux.M12PartF.every_iff,
      ← every_var_exp_conj, ← every_var_inst_conj, ← Aux.M12PartF.imm_conj]
  all_goals grind only
/- HOL4: ∀bits P prog. every_var bits P prog ⇒ every_stack_var P prog -/
theorem every_var_imp_every_stack_var : ∀ bits P prog, every_var bits P prog → every_stack_var P prog := by
  intro bits P p
  fun_induction every_var bits P p
  case case15 r d args h ih =>
    rcases r with _ | ⟨vs, ns, p, a, b⟩ <;>
      rcases h with _ | ⟨v, q, a, b⟩ <;>
      simp_all [every_var, every_stack_var] <;> grind only
  all_goals simp_all [every_var, every_stack_var]
  all_goals grind only
/- HOL4: ∀P prog Q. (∀x. P x ⇒ Q x) ∧ every_stack_var P prog ⇒ every_stack_var Q prog -/
theorem every_stack_var_mono : ∀ P prog Q, (∀ x, P x → Q x) ∧ every_stack_var P prog → every_stack_var Q prog := by
  intro P p Q ⟨h,hp⟩
  exact Aux.M12PartF.stack_mono P Q h p hp
/- HOL4: ∀P prog Q. every_stack_var P prog ∧ every_stack_var Q prog ⇔ every_stack_var (λx. P x ∧ Q x) prog -/
theorem every_stack_var_conj : ∀ P prog Q, every_stack_var P prog ∧ every_stack_var Q prog ↔ every_stack_var (fun x => P x ∧ Q x) prog := by
  intro P p Q
  fun_induction every_stack_var P p <;> simp_all [every_stack_var, every_name, Aux.M12PartF.every_iff]
  all_goals try (split at * <;> simp_all [every_stack_var, every_name, Aux.M12PartF.every_iff])
  all_goals grind only
/- HOL4: ∀xs. labels_rel xs xs -/
theorem labels_rel_refl {α : Type} : ∀ xs : List α, labels_rel xs xs := by
  intro xs
  exact ⟨id, fun _ h => h⟩
/- HOL4: labels_rel xs xs1 ∧ labels_rel ys ys1 ⇒ labels_rel (xs ++ ys) (xs1 ++ ys1) -/
theorem labels_rel_APPEND {α : Type} : ∀ (xs xs1 ys ys1 : List α), labels_rel xs xs1 ∧ labels_rel ys ys1 → labels_rel (xs ++ ys) (xs1 ++ ys1) := by
  intro xs xs1 ys ys1 ⟨hx,hy⟩
  simp only [labels_rel, Aux.M12PartF.distinct_iff, HOL.SUBSET, HOL.LIST_TO_SET] at *
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨ha,hb,hab⟩ := List.nodup_append.mp h
    apply List.nodup_append.mpr
    exact ⟨hx.1 ha, hy.1 hb, fun a ha b hb => hab a (hx.2 a ha) b (hy.2 b hb)⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_left _ (hx.2 a ha)
    · exact List.mem_append_right _ (hy.2 a ha)
/- HOL4: labels_rel [x] [x1] ∧ labels_rel ys ys1 ⇒ labels_rel (x::ys) (x1::ys1) -/
theorem labels_rel_CONS {α : Type} : ∀ (x x1 : α) (ys ys1 : List α), labels_rel [x] [x1] ∧ labels_rel ys ys1 → labels_rel (x :: ys) (x1 :: ys1) := by
  intro x x1 ys ys1 h
  simpa using labels_rel_APPEND [x] [x1] ys ys1 h
/- HOL4: PERM xs ys ⇒ labels_rel ys xs -/
theorem PERM_IMP_labels_rel {α : Type} : ∀ (xs ys : List α), HOL.PERM xs ys → labels_rel ys xs := by
  intro xs ys h
  have hp := (Aux.M12PartF.perm_iff xs ys).mp h
  simp only [labels_rel, Aux.M12PartF.distinct_iff, HOL.SUBSET, HOL.LIST_TO_SET]
  exact ⟨hp.nodup_iff.mpr, fun x hx => hp.mem_iff.mp hx⟩
/- HOL4: labels_rel xs ys ∧ labels_rel ys zs ⇒ labels_rel xs zs -/
theorem labels_rel_TRANS {α : Type} : ∀ (xs ys zs : List α), labels_rel xs ys ∧ labels_rel ys zs → labels_rel xs zs := by
  intro xs ys zs h
  exact ⟨fun hx => h.2.1 (h.1.1 hx), fun x hz => h.1.2 x (h.2.2 x hz)⟩
/- HOL4: ∀bits prog. P 0 ∧ every_var bits P prog ⇒ P (max_var bits prog) -/
theorem max_var_intro : ∀ bits prog, P 0 ∧ every_var bits P prog → P (max_var bits prog) := by
  intro bits prog h
  exact Aux.M12PartF.max_prog_property h.1 bits prog h.2
/- HOL4: ∀exp. P 0 ∧ every_var_exp P exp ⇒ P (max_var_exp exp) -/
theorem max_var_exp_IMP : ∀ exp, P 0 ∧ every_var_exp P exp → P (max_var_exp exp) := by
  intro exp h
  exact Aux.M12PartF.max_exp_property h.1 exp h.2
/- HOL4: ∀P. (not_created_subprogs P (MustTerminate p) ⇔ P (MustTerminate Skip) ∧ not_created_subprogs P p) ∧ (not_created_subprogs P (Seq p1 p2) ⇔ not_created_subprogs P p1 ∧ not_created_subprogs P p2) ∧ (not_created_subprogs P (Loop names c exit_names) ⇔ not_created_subprogs P c) ∧ (not_created_subprogs P (If v0 v1 v2 p1 p2) ⇔ not_created_subprogs P p1 ∧ not_created_subprogs P p2) ∧ (not_created_subprogs P (Call r dest args h) ⇔ P (Call NONE dest [] NONE) ∧ (case r of NONE => T | SOME (v1,v3,p,v6) => not_created_subprogs P p) ∧ case h of NONE => T | SOME (v1,p,h1,v6) => P (Call NONE NONE [] (SOME (0,Skip,h1,0))) ∧ not_created_subprogs P p) ∧ (not_created_subprogs P (Alloc v3 v4) ⇔ P (Alloc 0 (LN,LN))) ∧ (not_created_subprogs P (LocValue v5 l) ⇔ P (LocValue 0 l)) ∧ (not_created_subprogs P (ShareInst v6 v7 v8) ⇔ P (ShareInst ARB 0 (Var 0))) ∧ (not_created_subprogs P (Install v9 v10 v11 v12 v13 v14) ⇔ P (Install 0 0 0 0 0 (LN,LN))) ∧ (not_created_subprogs P (PtrEq v15 v16 v17 v18 v19) ⇔ P (PtrEq 0 0 0 0 0)) ∧ (not_created_subprogs P Skip ⇔ T) ∧ (not_created_subprogs P (Move v24 v25) ⇔ T) ∧ (not_created_subprogs P (Inst v26) ⇔ T) ∧ (not_created_subprogs P (Assign v27 v28) ⇔ T) ∧ (not_created_subprogs P (Get v29 v30) ⇔ T) ∧ (not_created_subprogs P (Set v31 v32) ⇔ T) ∧ (not_created_subprogs P (Store v33 v34) ⇔ T) ∧ (not_created_subprogs P (StoreConsts v52 v53 v54 v55 v56) ⇔ T) ∧ (not_created_subprogs P (Raise v57) ⇔ T) ∧ (not_created_subprogs P (Return v58 v59) ⇔ T) ∧ (not_created_subprogs P (Break v60) ⇔ T) ∧ (not_created_subprogs P (Continue v61) ⇔ T) ∧ (not_created_subprogs P Tick ⇔ T) ∧ (not_created_subprogs P (OpCurrHeap v62 v63 v64) ⇔ T) ∧ (not_created_subprogs P (DataBufferWrite v73 v74) ⇔ T) ∧ (not_created_subprogs P (FFI v75 v76 v77 v78 v79 v80) ⇔ T) -/
theorem not_created_subprogs_P_def : ∀ P, (not_created_subprogs P (.MustTerminate p) ↔ P (.MustTerminate .Skip) ∧ not_created_subprogs P p) ∧ (not_created_subprogs P (.Seq p1 p2) ↔ not_created_subprogs P p1 ∧ not_created_subprogs P p2) ∧ (not_created_subprogs P (.Loop names c exit_names) ↔ not_created_subprogs P c) ∧ (not_created_subprogs P (.If v0 v1 v2 p1 p2) ↔ not_created_subprogs P p1 ∧ not_created_subprogs P p2) ∧ (not_created_subprogs P (.Call r dest args h) ↔ P (.Call none dest [] none) ∧ (match r with | none => True | some (_,_,p,_,_) => not_created_subprogs P p) ∧ (match h with | none => True | some (_,p,h1,_) => P (.Call none none [] (some (0,.Skip,h1,0))) ∧ not_created_subprogs P p)) ∧ (not_created_subprogs P (.Alloc v3 v4) ↔ P (.Alloc 0 (.LN,.LN))) ∧ (not_created_subprogs P (.LocValue v5 l) ↔ P (.LocValue 0 l)) ∧ (not_created_subprogs P (.ShareInst v6 v7 v8) ↔ P (.ShareInst (HOL.ARB : memop) 0 (.Var 0))) ∧ (not_created_subprogs P (.Install v9 v10 v11 v12 v13 v14) ↔ P (.Install 0 0 0 0 0 (.LN,.LN))) ∧ (not_created_subprogs P (.PtrEq v15 v16 v17 v18 v19) ↔ P (.PtrEq 0 0 0 0 0)) ∧ (not_created_subprogs P .Skip ↔ True) ∧ (not_created_subprogs P (.Move v24 v25) ↔ True) ∧ (not_created_subprogs P (.Inst v26) ↔ True) ∧ (not_created_subprogs P (.Assign v27 v28) ↔ True) ∧ (not_created_subprogs P (.Get v29 v30) ↔ True) ∧ (not_created_subprogs P (.Set v31 v32) ↔ True) ∧ (not_created_subprogs P (.Store v33 v34) ↔ True) ∧ (not_created_subprogs P (.StoreConsts v52 v53 v54 v55 v56) ↔ True) ∧ (not_created_subprogs P (.Raise v57) ↔ True) ∧ (not_created_subprogs P (.Return v58 v59) ↔ True) ∧ (not_created_subprogs P (.Break v60) ↔ True) ∧ (not_created_subprogs P (.Continue v61) ↔ True) ∧ (not_created_subprogs P .Tick ↔ True) ∧ (not_created_subprogs P (.OpCurrHeap v62 v63 v64) ↔ True) ∧ (not_created_subprogs P (.DataBufferWrite v73 v74) ↔ True) ∧ (not_created_subprogs P (.FFI v75 v76 v77 v78 v79 v80) ↔ True) := by
  intro P
  rcases r with _ | ⟨vs, ns, p, a, b⟩ <;>
    rcases h with _ | ⟨v, q, a, b⟩ <;> simp [not_created_subprogs]
/- HOL4: (no_alloc (MustTerminate p) ⇔ (λy. Alloc 0 (LN,LN) ≠ y) (MustTerminate Skip) ∧ no_alloc p) ∧ (no_alloc (Seq p1 p2) ⇔ no_alloc p1 ∧ no_alloc p2) ∧ (no_alloc (Loop names c exit_names) ⇔ no_alloc c) ∧ (no_alloc (If v0 v1 v2 p1 p2) ⇔ no_alloc p1 ∧ no_alloc p2) ∧ (no_alloc (Call r dest args h) ⇔ (λy. Alloc 0 (LN,LN) ≠ y) (Call NONE dest [] NONE) ∧ (case r of NONE => T | SOME (v1,v3,p,v6) => no_alloc p) ∧ case h of NONE => T | SOME (v1,p,h1,v6) => (λy. Alloc 0 (LN,LN) ≠ y) (Call NONE NONE [] (SOME (0,Skip,h1,0))) ∧ no_alloc p) ∧ (no_alloc (Alloc v3 v4) ⇔ (λy. Alloc 0 (LN,LN) ≠ y) (Alloc 0 (LN,LN))) ∧ (no_alloc (LocValue v5 l) ⇔ (λy. Alloc 0 (LN,LN) ≠ y) (LocValue 0 l)) ∧ (no_alloc (ShareInst v6 v7 v8) ⇔ (λy. Alloc 0 (LN,LN) ≠ y) (ShareInst ARB 0 (Var 0))) ∧ (no_alloc (Install v9 v10 v11 v12 v13 v14) ⇔ (λy. Alloc 0 (LN,LN) ≠ y) (Install 0 0 0 0 0 (LN,LN))) ∧ (no_alloc (PtrEq v15 v16 v17 v18 v19) ⇔ (λy. Alloc 0 (LN,LN) ≠ y) (PtrEq 0 0 0 0 0)) ∧ no_alloc Skip ∧ no_alloc (Move v24 v25) ∧ no_alloc (Inst v26) ∧ no_alloc (Assign v27 v28) ∧ no_alloc (Get v29 v30) ∧ no_alloc (Set v31 v32) ∧ no_alloc (Store v33 v34) ∧ no_alloc (StoreConsts v52 v53 v54 v55 v56) ∧ no_alloc (Raise v57) ∧ no_alloc (Return v58 v59) ∧ no_alloc (Break v60) ∧ no_alloc (Continue v61) ∧ no_alloc Tick ∧ no_alloc (OpCurrHeap v62 v63 v64) ∧ no_alloc (DataBufferWrite v73 v74) ∧ no_alloc (FFI v75 v76 v77 v78 v79 v80) -/
theorem no_alloc_def : (no_alloc (MustTerminate p) ↔ (Alloc 0 (.LN,.LN) ≠ MustTerminate .Skip) ∧ no_alloc p) ∧ (no_alloc (.Seq p1 p2) ↔ no_alloc p1 ∧ no_alloc p2) ∧ (no_alloc (.Loop names c exit_names) ↔ no_alloc c) ∧ (no_alloc (.If v0 v1 v2 p1 p2) ↔ no_alloc p1 ∧ no_alloc p2) ∧ (no_alloc (Call r dest args h) ↔ (Alloc 0 (.LN,.LN) ≠ Call none dest [] none) ∧ (match r with | none => True | some (_,_,p,_,_) => no_alloc p) ∧ (match h with | none => True | some (_,p,h1,_) => (Alloc 0 (.LN,.LN) ≠ Call none none [] (some (0,.Skip,h1,0))) ∧ no_alloc p)) ∧ (no_alloc (Alloc v3 v4) ↔ (Alloc 0 (.LN,.LN) ≠ Alloc 0 (.LN,.LN))) ∧ (no_alloc (LocValue v5 l) ↔ (Alloc 0 (.LN,.LN) ≠ LocValue 0 l)) ∧ (no_alloc (ShareInst v6 v7 v8) ↔ (Alloc 0 (.LN,.LN) ≠ ShareInst (HOL.ARB : memop) 0 (.Var 0))) ∧ (no_alloc (Install v9 v10 v11 v12 v13 v14) ↔ (Alloc 0 (.LN,.LN) ≠ Install 0 0 0 0 0 (.LN,.LN))) ∧ (no_alloc (PtrEq v15 v16 v17 v18 v19) ↔ (Alloc 0 (.LN,.LN) ≠ PtrEq 0 0 0 0 0)) ∧ no_alloc .Skip ∧ no_alloc (.Move v24 v25) ∧ no_alloc (.Inst v26) ∧ no_alloc (.Assign v27 v28) ∧ no_alloc (.Get v29 v30) ∧ no_alloc (.Set v31 v32) ∧ no_alloc (.Store v33 v34) ∧ no_alloc (.StoreConsts v52 v53 v54 v55 v56) ∧ no_alloc (.Raise v57) ∧ no_alloc (.Return v58 v59) ∧ no_alloc (.Break v60) ∧ no_alloc (.Continue v61) ∧ no_alloc .Tick ∧ no_alloc (.OpCurrHeap v62 v63 v64) ∧ no_alloc (.DataBufferWrite v73 v74) ∧ no_alloc (.FFI v75 v76 v77 v78 v79 v80) := by
  rcases r with _ | ⟨vs, ns, p, a, b⟩ <;>
    rcases h with _ | ⟨v, q, a, b⟩ <;> simp [no_alloc, not_created_subprogs, ne_comm]
/- HOL4: no_install equations on every wordLang constructor -/
theorem no_install_def : (no_install (MustTerminate p) ↔ (Install 0 0 0 0 0 (.LN,.LN) ≠ MustTerminate .Skip) ∧ no_install p) ∧ (no_install (.Seq p1 p2) ↔ no_install p1 ∧ no_install p2) ∧ (no_install (.Loop names c exit_names) ↔ no_install c) ∧ (no_install (.If v0 v1 v2 p1 p2) ↔ no_install p1 ∧ no_install p2) ∧ (no_install (Call r dest args h) ↔ (Install 0 0 0 0 0 (.LN,.LN) ≠ Call none dest [] none) ∧ (match r with | none => True | some (_,_,p,_,_) => no_install p) ∧ (match h with | none => True | some (_,p,h1,_) => (Install 0 0 0 0 0 (.LN,.LN) ≠ Call none none [] (some (0,.Skip,h1,0))) ∧ no_install p)) ∧ (no_install (Alloc v3 v4) ↔ (Install 0 0 0 0 0 (.LN,.LN) ≠ Alloc 0 (.LN,.LN))) ∧ (no_install (LocValue v5 l) ↔ (Install 0 0 0 0 0 (.LN,.LN) ≠ LocValue 0 l)) ∧ (no_install (ShareInst v6 v7 v8) ↔ (Install 0 0 0 0 0 (.LN,.LN) ≠ ShareInst (HOL.ARB : memop) 0 (.Var 0))) ∧ (no_install (Install v9 v10 v11 v12 v13 v14) ↔ (Install 0 0 0 0 0 (.LN,.LN) ≠ Install 0 0 0 0 0 (.LN,.LN))) ∧ (no_install (PtrEq v15 v16 v17 v18 v19) ↔ (Install 0 0 0 0 0 (.LN,.LN) ≠ PtrEq 0 0 0 0 0)) ∧ no_install .Skip ∧ no_install (.Move v24 v25) ∧ no_install (.Inst v26) ∧ no_install (.Assign v27 v28) ∧ no_install (.Get v29 v30) ∧ no_install (.Set v31 v32) ∧ no_install (.Store v33 v34) ∧ no_install (.StoreConsts v52 v53 v54 v55 v56) ∧ no_install (.Raise v57) ∧ no_install (.Return v58 v59) ∧ no_install (.Break v60) ∧ no_install (.Continue v61) ∧ no_install .Tick ∧ no_install (.OpCurrHeap v62 v63 v64) ∧ no_install (.DataBufferWrite v73 v74) ∧ no_install (.FFI v75 v76 v77 v78 v79 v80) := by
  rcases r with _ | ⟨vs, ns, p, a, b⟩ <;>
    rcases h with _ | ⟨v, q, a, b⟩ <;> simp [no_install, not_created_subprogs, ne_comm]
/- HOL4: no_mt equations on every wordLang constructor -/
theorem no_mt_def : (no_mt (MustTerminate p) ↔ (MustTerminate .Skip ≠ MustTerminate .Skip) ∧ no_mt p) ∧ (no_mt (.Seq p1 p2) ↔ no_mt p1 ∧ no_mt p2) ∧ (no_mt (.Loop names c exit_names) ↔ no_mt c) ∧ (no_mt (.If v0 v1 v2 p1 p2) ↔ no_mt p1 ∧ no_mt p2) ∧ (no_mt (Call r dest args h) ↔ (MustTerminate .Skip ≠ Call none dest [] none) ∧ (match r with | none => True | some (_,_,p,_,_) => no_mt p) ∧ (match h with | none => True | some (_,p,h1,_) => (MustTerminate .Skip ≠ Call none none [] (some (0,.Skip,h1,0))) ∧ no_mt p)) ∧ (no_mt (Alloc v3 v4) ↔ (MustTerminate .Skip ≠ Alloc 0 (.LN,.LN))) ∧ (no_mt (LocValue v5 l) ↔ (MustTerminate .Skip ≠ LocValue 0 l)) ∧ (no_mt (ShareInst v6 v7 v8) ↔ (MustTerminate .Skip ≠ ShareInst (HOL.ARB : memop) 0 (.Var 0))) ∧ (no_mt (Install v9 v10 v11 v12 v13 v14) ↔ (MustTerminate .Skip ≠ Install 0 0 0 0 0 (.LN,.LN))) ∧ (no_mt (PtrEq v15 v16 v17 v18 v19) ↔ (MustTerminate .Skip ≠ PtrEq 0 0 0 0 0)) ∧ no_mt .Skip ∧ no_mt (.Move v24 v25) ∧ no_mt (.Inst v26) ∧ no_mt (.Assign v27 v28) ∧ no_mt (.Get v29 v30) ∧ no_mt (.Set v31 v32) ∧ no_mt (.Store v33 v34) ∧ no_mt (.StoreConsts v52 v53 v54 v55 v56) ∧ no_mt (.Raise v57) ∧ no_mt (.Return v58 v59) ∧ no_mt (.Break v60) ∧ no_mt (.Continue v61) ∧ no_mt .Tick ∧ no_mt (.OpCurrHeap v62 v63 v64) ∧ no_mt (.DataBufferWrite v73 v74) ∧ no_mt (.FFI v75 v76 v77 v78 v79 v80) := by
  rcases r with _ | ⟨vs, ns, p, a, b⟩ <;>
    rcases h with _ | ⟨v, q, a, b⟩ <;> simp [no_mt, not_created_subprogs, ne_comm]
/- HOL4: no_share_inst equations on every wordLang constructor -/
theorem no_share_inst_def : (no_share_inst (MustTerminate p) ↔ (ShareInst (HOL.ARB : memop) 0 (.Var 0) ≠ MustTerminate .Skip) ∧ no_share_inst p) ∧ (no_share_inst (.Seq p1 p2) ↔ no_share_inst p1 ∧ no_share_inst p2) ∧ (no_share_inst (.Loop names c exit_names) ↔ no_share_inst c) ∧ (no_share_inst (.If v0 v1 v2 p1 p2) ↔ no_share_inst p1 ∧ no_share_inst p2) ∧ (no_share_inst (Call r dest args h) ↔ (ShareInst (HOL.ARB : memop) 0 (.Var 0) ≠ Call none dest [] none) ∧ (match r with | none => True | some (_,_,p,_,_) => no_share_inst p) ∧ (match h with | none => True | some (_,p,h1,_) => (ShareInst (HOL.ARB : memop) 0 (.Var 0) ≠ Call none none [] (some (0,.Skip,h1,0))) ∧ no_share_inst p)) ∧ (no_share_inst (Alloc v3 v4) ↔ (ShareInst (HOL.ARB : memop) 0 (.Var 0) ≠ Alloc 0 (.LN,.LN))) ∧ (no_share_inst (LocValue v5 l) ↔ (ShareInst (HOL.ARB : memop) 0 (.Var 0) ≠ LocValue 0 l)) ∧ (no_share_inst (ShareInst v6 v7 v8) ↔ (ShareInst (HOL.ARB : memop) 0 (.Var 0) ≠ ShareInst (HOL.ARB : memop) 0 (.Var 0))) ∧ (no_share_inst (Install v9 v10 v11 v12 v13 v14) ↔ (ShareInst (HOL.ARB : memop) 0 (.Var 0) ≠ Install 0 0 0 0 0 (.LN,.LN))) ∧ (no_share_inst (PtrEq v15 v16 v17 v18 v19) ↔ (ShareInst (HOL.ARB : memop) 0 (.Var 0) ≠ PtrEq 0 0 0 0 0)) ∧ no_share_inst .Skip ∧ no_share_inst (.Move v24 v25) ∧ no_share_inst (.Inst v26) ∧ no_share_inst (.Assign v27 v28) ∧ no_share_inst (.Get v29 v30) ∧ no_share_inst (.Set v31 v32) ∧ no_share_inst (.Store v33 v34) ∧ no_share_inst (.StoreConsts v52 v53 v54 v55 v56) ∧ no_share_inst (.Raise v57) ∧ no_share_inst (.Return v58 v59) ∧ no_share_inst (.Break v60) ∧ no_share_inst (.Continue v61) ∧ no_share_inst .Tick ∧ no_share_inst (.OpCurrHeap v62 v63 v64) ∧ no_share_inst (.DataBufferWrite v73 v74) ∧ no_share_inst (.FFI v75 v76 v77 v78 v79 v80) := by
  rcases r with _ | ⟨vs, ns, p, a, b⟩ <;>
    rcases h with _ | ⟨v, q, a, b⟩ <;> simp [no_share_inst, not_created_subprogs, ne_comm]


