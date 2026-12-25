import CakeML.Aux.M12PartF.Conventions

open Classical
noncomputable section
set_option maxHeartbeats 1000000
namespace Aux.M12PartF
open HOL wordLang

theorem max_property {P : Nat → Prop} {a b : Nat} (ha : P a) (hb : P b) :
    P (HOL.MAX a b) := by
  unfold HOL.MAX
  split <;> assumption

theorem max_list_property {P : Nat → Prop} (h0 : P 0) (xs : List Nat) :
    HOL.EVERY P xs → P (HOL.MAX_LIST xs) := by
  induction xs with
  | nil => simp [HOL.EVERY, HOL.MAX_LIST, h0]
  | cons x xs ih =>
      simp only [HOL.EVERY, HOL.MAX_LIST]
      exact fun h => max_property h.1 (ih h.2)

theorem max_exp_property {P : Nat → Prop} (h0 : P 0) (e : exp) :
    every_var_exp P e → P (max_var_exp e) := by
  induction e using exp.rec
    (motive_2 := fun es => (∀ e ∈ es, every_var_exp P e) → P (wordLang.Aux.max_var_exps es)) <;>
    simp_all [HOL.MAX, misc.max3, every_var_exp, max_var_exp, wordLang.Aux.max_var_exps]
  all_goals grind only

theorem max_inst_property {P : Nat → Prop} (h0 : P 0) (bits : Nat) (i : asm.inst) :
    every_var_inst bits P i → P (max_var_inst bits i) := by
  cases i with
  | Arith a =>
      cases a <;> simp_all [HOL.MAX, misc.max3, every_var_inst, max_var_inst, misc.max3, every_var_imm]
      all_goals try (split at * <;> simp_all [HOL.MAX, misc.max3, every_var_imm])
      all_goals grind only
  | Mem m r a =>
      cases m <;> cases a <;> simp_all [HOL.MAX, misc.max3, every_var_inst, max_var_inst]
      all_goals grind only
  | FP f =>
      cases f <;> by_cases hb : bits = 64 <;> simp_all [HOL.MAX, misc.max3, every_var_inst, max_var_inst, hb]
      all_goals grind only
  | _ => simp_all [HOL.MAX, misc.max3, every_var_inst, max_var_inst]

theorem max3_property {P : Nat → Prop} {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) : P (misc.max3 a b c) := by
  unfold misc.max3
  split <;> split <;> assumption

theorem max_prog_property {P : Nat → Prop} (h0 : P 0) (bits : Nat) (p : prog) :
    every_var bits P p → P (max_var bits p) := by
  have hl : ∀ xs, (∀ x ∈ xs, P x) → P (HOL.MAX_LIST xs) :=
    fun xs hp => max_list_property h0 xs ((every_iff P xs).mpr hp)
  have he := max_exp_property h0
  have hi := max_inst_property h0 bits
  have hc : ∀ ns, every_name P ns → P (cutsets_max ns) := by
    intro ns hp
    exact max_property (max_list_property h0 _ hp.1) (max_list_property h0 _ hp.2)
  fun_induction every_var bits P p
  case case1 pri ls =>
    simp only [every_var, max_var]
    intro hp
    apply hl
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (every_iff P _).mp hp.1 x hx
    · exact (every_iff P _).mp hp.2 x hx
  case case15 r d args h ih =>
    rcases r with _ | ⟨vs, ns, p, a, b⟩ <;>
      rcases h with _ | ⟨v, q, a, b⟩ <;>
      simp_all [HOL.MAX, misc.max3, every_var, max_var, every_iff] <;>
      grind only
  case case17 cmp r i p q ihp ihq =>
    cases i <;> simp_all [HOL.MAX, misc.max3, every_var, max_var, every_var_imm] <;>
      grind only
  case case21 ns p es ih =>
    simp only [every_var, max_var]
    intro hp
    exact max3_property (max_list_property h0 _ hp.1) (ih hp.2.1)
      (max_list_property h0 _ hp.2.2)
  all_goals simp_all [HOL.MAX, misc.max3, every_var, max_var, HOL.MAX_LIST, every_iff]
  all_goals grind only

end Aux.M12PartF
