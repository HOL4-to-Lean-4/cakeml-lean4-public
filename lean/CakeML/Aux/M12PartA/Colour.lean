import CakeML.Compiler.Backend.WordAlloc
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Aux.M12PartA.Trees

open Classical
noncomputable section
namespace Aux.M12PartA
open HOL wordLang word_alloc wordConvs

set_option maxHeartbeats 2000000 in
theorem inst_colour_ok (f : Nat → Nat) (c : asm.asm_config) (i : asm.inst)
    (hi : inst_ok_less c i)
    (hf : HOL.EVERY (fun p => f p.1 ≠ f p.2) (get_forced_fuel 1 c (.Inst i) [])) :
    inst_ok_less c (apply_colour_inst f i) := by
  cases i
  case' Arith ar =>
    cases ar
    case' Binop op r1 r2 ri => cases ri
    case' Shift sh r1 r2 ri => cases ri
  case' Mem op r ad => cases op <;> cases ad
  case' FP fp => cases fp
  all_goals simp only [get_forced_fuel,apply_colour_inst,apply_colour_imm,inst_ok_less] at hi hf ⊢
  all_goals repeat' first | split at hf | (simp_all [HOL.EVERY,Aux.EVERY_iff]; done)
  all_goals simp_all [HOL.EVERY,Aux.EVERY_iff]

theorem addr_colour (f : Nat → Nat) (e : wordLang.exp) (r : Nat) (w : Int)
    (h : exp_to_addr e = some (.Addr r w)) :
    exp_to_addr (apply_colour_exp f e) = some (.Addr (f r) w) := by
  unfold exp_to_addr at h
  split at h
  next r' => cases h; simp only [apply_colour_exp,exp_to_addr]
  next r' w' => cases h; simp only [apply_colour_exp,List.map_cons,List.map_nil,exp_to_addr]
  next => contradiction

theorem forced_colour_append (fuel : Nat) (c : asm.asm_config) (p : wordLang.prog)
    (xs ys : List (Nat × Nat)) :
    get_forced_fuel fuel c p (xs ++ ys) = get_forced_fuel fuel c p xs ++ ys := by
  induction fuel generalizing p xs with
  | zero => rfl
  | succ fuel ih =>
      cases p with
      | Inst i =>
          cases i with
          | Arith a =>
              cases a <;> simp [get_forced_fuel,List.append_assoc]
              all_goals repeat' first | split | simp_all [List.append_assoc]
          | FP fp => cases fp <;> simp [get_forced_fuel,List.append_assoc]
          | _ => rfl
      | Call ret dest args h =>
          cases ret with
          | none => rfl
          | some q =>
              obtain ⟨vs,ns,p,a,b⟩ := q
              cases h with
              | none => exact ih p xs
              | some q => obtain ⟨v,q,a,b⟩ := q; simp only [get_forced_fuel,ih]
      | _ => simp only [get_forced_fuel,ih]

theorem forced_colour_split (fuel : Nat) (f : Nat → Nat) (c : asm.asm_config)
    (p : wordLang.prog) (acc : List (Nat × Nat)) :
    HOL.EVERY (fun p => f p.1 ≠ f p.2) (get_forced_fuel fuel c p acc) ↔
    HOL.EVERY (fun p => f p.1 ≠ f p.2) (get_forced_fuel fuel c p []) ∧
    HOL.EVERY (fun p => f p.1 ≠ f p.2) acc := by
  have he := forced_colour_append fuel c p [] acc
  simp only [List.nil_append] at he
  rw [he]
  simp only [Aux.EVERY_iff,List.mem_append,or_imp,forall_and]

theorem prog_colour_ok (fuel : Nat) (f : Nat → Nat) (c : asm.asm_config) (p : wordLang.prog)
    (hp : full_inst_ok_less c p)
    (hf : HOL.EVERY (fun p => f p.1 ≠ f p.2) (get_forced_fuel fuel c p [])) :
    full_inst_ok_less c (apply_colour_fuel fuel f p) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
      cases p with
      | Inst i =>
          apply inst_colour_ok f c i hp
          simpa only [get_forced_fuel] using hf
      | Seq p q | If cmp r ri p q =>
          simp only [get_forced_fuel] at hf
          rw [forced_colour_split] at hf
          exact ⟨ih p hp.1 hf.1,ih q hp.2 hf.2⟩
      | MustTerminate p | Loop ns p es => exact ih p hp hf
      | Call ret dest args handler =>
          cases ret with
          | none => trivial
          | some ret =>
              obtain ⟨vs,ns,p,a,b⟩ := ret
              cases handler with
              | none => exact ⟨ih p hp.1 hf,trivial⟩
              | some handler =>
                  obtain ⟨v,q,d,e⟩ := handler
                  simp only [get_forced_fuel] at hf
                  rw [forced_colour_split] at hf
                  exact ⟨ih p hp.1 hf.2,ih q hp.2 hf.1⟩
      | ShareInst op r e =>
          cases ha : exp_to_addr e with
          | none => simp [full_inst_ok_less,ha] at hp
          | some ad =>
              cases ad with
              | Addr base offset =>
                  have hb := addr_colour f e base offset ha
                  simp only [full_inst_ok_less,ha] at hp
                  simpa only [apply_colour_fuel,full_inst_ok_less,hb] using hp
      | _ => trivial

theorem stack_vars_combine (bits : Nat) (P Q : Nat → Prop) (p : wordLang.prog)
    (hv : every_var bits P p) (hs : every_stack_var Q p) :
    every_stack_var (fun x => P x ∧ Q x) p := by
  have hnames (ns : wordLang.cutsets) (hp : every_name P ns) (hq : every_name Q ns) :
      every_name (fun x => P x ∧ Q x) ns := by
    simp only [every_name,Aux.EVERY_iff] at hp hq ⊢
    exact ⟨fun x hx => ⟨hp.1 x hx,hq.1 x hx⟩,fun x hx => ⟨hp.2 x hx,hq.2 x hx⟩⟩
  cases p with
  | MustTerminate p => exact stack_vars_combine bits P Q p hv hs
  | Loop ns p es => exact stack_vars_combine bits P Q p hv.2.1 hs
  | Seq p q => exact ⟨stack_vars_combine bits P Q p hv.1 hs.1,stack_vars_combine bits P Q q hv.2 hs.2⟩
  | If cmp r ri p q =>
      exact ⟨stack_vars_combine bits P Q p hv.2.2.1 hs.1,stack_vars_combine bits P Q q hv.2.2.2 hs.2⟩
  | Alloc n ns => exact hnames ns hv.2 hs
  | Install a b c d e ns => exact hnames ns hv.2.2.2.2.2 hs
  | FFI i a b c d ns => exact hnames ns hv.2.2.2.2 hs
  | Call ret dest args handler =>
      cases ret with
      | none => trivial
      | some ret =>
          obtain ⟨vs,ns,p,a,b⟩ := ret
          cases handler with
          | none =>
              exact ⟨hnames ns hv.2.2.1 hs.1,
                stack_vars_combine bits P Q p hv.2.2.2.1 hs.2.1,trivial⟩
          | some handler =>
              obtain ⟨v,q,d,e⟩ := handler
              exact ⟨hnames ns hv.2.2.1 hs.1,
                stack_vars_combine bits P Q p hv.2.2.2.1 hs.2.1,
                stack_vars_combine bits P Q q hv.2.2.2.2.2 hs.2.2⟩
  | _ => trivial
termination_by structural p

end Aux.M12PartA
