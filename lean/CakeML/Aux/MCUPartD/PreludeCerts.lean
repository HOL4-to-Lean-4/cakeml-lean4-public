/-
  Auxiliary (part D): certificates of the functions of `StdPrelude`.
-/
import CakeML.Aux.MCUPartD.Tactic

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog std_prelude
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ : Type}

theorem c_std_prelude_fst_v {A : α → v → Prop} {B : β → v → Prop} : Arrow (PAIR_TYPE A B) A Prod.fst fst_v := by
  refine clA fun x u h => ?_
  mcf []
  all_goals rfl

theorem c_std_prelude_snd_v {A : α → v → Prop} {B : β → v → Prop} : Arrow (PAIR_TYPE A B) B Prod.snd snd_v := by
  refine clA fun x u h => ?_
  mcf []
  all_goals rfl

theorem c_std_prelude_curry_v {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} :
    Arrow (Arrow (PAIR_TYPE A B) C) (Arrow A (Arrow B C)) CURRY curry_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => ?_
  mcf []
  all_goals rfl

theorem c_std_prelude_uncurry_v {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} :
    Arrow (Arrow A (Arrow B C)) (Arrow (PAIR_TYPE A B) C) UNCURRY uncurry_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  all_goals rfl

theorem c_std_prelude_o_1_v {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} :
    Arrow (Arrow C B) (Arrow (Arrow A C) (Arrow A B)) Function.comp o_1_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => ?_
  mcf []
  all_goals rfl

theorem c_std_prelude_i_v {A : α → v → Prop} : Arrow A A I i_v := clA fun _ _ h => varE rfl h

theorem c_std_prelude_c_v {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} :
    Arrow (Arrow A (Arrow B C)) (Arrow B (Arrow A C)) HOL.C c_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => ?_
  mcf []
  all_goals rfl

theorem c_std_prelude_k_v {A : α → v → Prop} {B : β → v → Prop} : Arrow A (Arrow B A) K k_v :=
  clA fun _ _ h => funA fun _ _ _ => varE rfl h

theorem c_std_prelude_update_v {A : α → v → Prop} {B : β → v → Prop} (hA : EqualityType A) :
    Arrow A (Arrow B (Arrow (Arrow A B) (Arrow A B))) UPDATE update_v := by
  refine clA fun x u1 h1 => funA fun y u2 h2 => funA fun f u3 h3 => funA fun z u4 h4 => ?_
  mcf []
  · exact (if_pos (by assumption)).symm
  · exact (if_neg (by assumption)).symm

theorem exp_aux_cert (m : Nat) : ∀ n k : Nat,
    Ap (NUM m) (Ap (NUM n) (Ap (NUM k) (NUM (EXP_AUX m n k)))) exp_aux_v := by
  intro n
  unfold exp_aux_v
  induction n with
  | zero =>
    intro k
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    mcf []
    all_goals rfl
  | succ n ih =>
    intro k
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    mcf [ih _]
    all_goals rfl

theorem c_std_prelude_exp_aux_v {m n k : Nat} :
    Ap (NUM m) (Ap (NUM n) (Ap (NUM k) (NUM (EXP_AUX m n k)))) exp_aux_v := exp_aux_cert m n k

theorem exp_aux_eq (m : Nat) : ∀ n k : Nat, EXP_AUX m n k = m ^ n * k := by
  intro n
  induction n with
  | zero => intro k; simp [EXP_AUX]
  | succ n ih => intro k; rw [EXP_AUX, ih, Nat.pow_succ, Nat.mul_assoc]

theorem c_std_prelude_exp_1_v : Arrow NUM (Arrow NUM NUM) (fun m n : Nat => m ^ n) exp_1_v := by
  refine clA fun m _ h1 => funA fun n _ h2 => ?_
  refine congrE (T := NUM) (x := EXP_AUX m n 1) ?_ (by rw [exp_aux_eq]; exact Nat.mul_one _)
  mcx []

theorem c_std_prelude_min_v : Arrow NUM (Arrow NUM NUM) MIN min_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  · exact (if_pos (by assumption)).symm
  · exact (if_neg (by assumption)).symm

theorem c_std_prelude_max_v : Arrow NUM (Arrow NUM NUM) MAX max_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  · exact (if_pos (by assumption)).symm
  · exact (if_neg (by assumption)).symm

theorem even_iff : ∀ n, EVEN n ↔ n % 2 = 0
  | 0 => by simp [EVEN]
  | n + 1 => by rw [EVEN, even_iff n]; omega

theorem odd_iff : ∀ n, ODD n ↔ 0 < n % 2
  | 0 => by simp [ODD]
  | n + 1 => by rw [ODD, odd_iff n]; omega

theorem c_std_prelude_even_v : Arrow NUM BOOL EVEN even_v :=
  clA fun n _ h => congrE (T := BOOL)
    (numEq (modE (varE rfl h) (litNum 2 (by decide)) (by decide)) (litNum 0 (by decide))) (propext (even_iff n).symm)

theorem c_std_prelude_odd_v : Arrow NUM BOOL ODD odd_v :=
  clA fun n _ h => congrE (T := BOOL)
    (numLt (litNum 0 (by decide)) (modE (varE rfl h) (litNum 2 (by decide)) (by decide))) (propext (odd_iff n).symm)

theorem funpow_cert {A : α → v → Prop} (f : α → α) : ∀ (n : Nat) (x : α),
    Ap (Arrow A A f) (Ap (NUM n) (Ap (A x) (A (FUNPOW f n x)))) funpow_v := by
  intro n
  unfold funpow_v
  induction n with
  | zero =>
    intro x
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    mcf []
    all_goals rfl
  | succ n ih =>
    intro x
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    mcf [ih _]
    all_goals rfl

theorem c_std_prelude_funpow_v {A : α → v → Prop} {f : α → α} {n : Nat} {x : α} :
    Ap (Arrow A A f) (Ap (NUM n) (Ap (A x) (A (FUNPOW f n x)))) funpow_v := funpow_cert f n x

theorem c_std_prelude_abs_diff_v :
    Arrow NUM (Arrow NUM NUM) (fun n m : Nat => if n < m then m - n else n - m) abs_diff_v := by
  refine clA fun m _ h1 => funA fun n _ h2 => ?_
  mcf []
  · exact (if_pos (by assumption)).symm
  · exact (if_neg (by assumption)).symm

theorem c_std_prelude_pre_v : Arrow NUM NUM PRE pre_v :=
  clA fun n _ h => Eval_NUM_SUB_check _ _ _ n 1 (varE rfl h) (litNum 1 (by decide))

/-! loops -/

theorem while_step [Nonempty α] (p : α → Prop) (g : α → α) (x : α) :
    WHILE p g x = if p x then WHILE p g (g x) else x := (HOL.Aux.whileModel α).step p g x

theorem c_std_prelude_while_1_v [Nonempty α] {A : α → v → Prop} {p : α → Prop} {g : α → α} {x : α}
    (h : IS_SOME (OWHILE p g x)) :
    Ap (Arrow A BOOL p) (Ap (Arrow A A g) (Ap (A x) (A (WHILE p g x)))) while_1_v := by
  obtain ⟨n, hn, -⟩ := (IS_SOME_OWHILE_THM p g x).mp h
  clear h
  unfold while_1_v
  induction n generalizing x with
  | zero =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    refine ifE (p := p x) (by mcx []) (fun e => (hn e).elim) (fun e => ?_)
    rw [while_step, if_neg e]
    mcx []
  | succ n ih =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    refine ifE (p := p x) (by mcx []) (fun e => ?_) (fun e => ?_)
    · rw [while_step, if_pos e]
      mcx [ih (x := g x) hn]
    · rw [while_step, if_neg e]
      mcx []

theorem least_eq {P : Nat → Prop} {n : Nat} (h : P n) (hm : ∀ m, m < n → ¬ P m) : LEAST P = n := by
  have hex : ∃ n, P n ∧ ∀ m, m < n → ¬ P m := ⟨n, h, hm⟩
  have spec : P (LEAST P) ∧ ∀ m, m < LEAST P → ¬P m := by
    rw [LEAST, if_pos ⟨n, h⟩]
    exact Classical.epsilon_spec hex
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt fun lt => spec.2 n lt h
  · exact Nat.le_of_not_lt fun lt => hm _ lt spec.1

theorem owhile_eq {p : α → Prop} {g : α → α} {x : α} {n : Nat} (h : ¬ p (FUNPOW g n x))
    (hm : ∀ m, m < n → p (FUNPOW g m x)) : OWHILE p g x = some (FUNPOW g n x) := by
  have hex : ∃ n, (fun n => ¬ p (FUNPOW g n x)) n := ⟨n, h⟩
  unfold OWHILE OLEAST
  rw [if_pos hex, least_eq (P := fun n => ¬ p (FUNPOW g n x)) h (fun m hl e => e (hm m hl))]
  rfl

theorem c_std_prelude_owhile_v {A : α → v → Prop} {p : α → Prop} {g : α → α} {x : α} (h : IS_SOME (OWHILE p g x)) :
    Ap (Arrow A BOOL p) (Ap (Arrow A A g) (Ap (A x) (OPTION_TYPE A (OWHILE p g x)))) owhile_v := by
  obtain ⟨n, hn, hm⟩ := (IS_SOME_OWHILE_THM p g x).mp h
  rw [owhile_eq hn hm]
  clear h
  unfold owhile_v
  induction n generalizing x with
  | zero =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    refine ifE (p := p x) (by mcx []) (fun e => (hn e).elim) (fun e => ?_)
    mcx []
  | succ n ih =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    refine ifE (p := p x) (by mcx []) (fun e => ?_) (fun e => (e (hm 0 (Nat.succ_pos n))).elim)
    mcx [ih (x := g x) hn fun m hl => hm (m + 1) (Nat.succ_lt_succ hl)]

theorem c_std_prelude_least_v {P : Nat → Prop} (h : P ≠ EMPTY) :
    Ap (Arrow NUM BOOL P) (NUM (LEAST P)) least_v := by
  have h : ∃ n, P n := Classical.byContradiction fun e =>
    h (funext fun n => propext ⟨fun hn => e ⟨n, hn⟩, False.elim⟩)
  refine clE fun u1 h1 => ?_
  rw [LEAST_LEMMA]
  have hs : IS_SOME (OWHILE (fun x => ¬ P x) (fun x => x + 1) 0) := by
    have hex : ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
      obtain ⟨n, hn⟩ := h
      induction n using Nat.strongRecOn with
      | ind n ih =>
        by_cases hs : ∃ m, m < n ∧ P m
        · obtain ⟨m, hm, hp⟩ := hs
          exact ih m hm hp
        · exact ⟨n, hn, fun m hm hp => hs ⟨m, hm, hp⟩⟩
    obtain ⟨n, hn, hm⟩ := hex
    refine (IS_SOME_OWHILE_THM _ _ _).mpr ⟨n, ?_, fun m hl => ?_⟩
    · rw [FUNPOW_LEMMA]; exact fun e => e hn
    · rw [FUNPOW_LEMMA]; exact hm m (by omega)
  refine apE (apE (apE (varE rfl (c_std_prelude_while_1_v (A := NUM) hs)) (funA fun x u hu => ?_)) (funA fun x u hu => ?_))
    (litNum 0 (by decide))
  · exact notE (apE (varE rfl (arr1 h1)) (varE rfl hu))
  · exact numAdd (varE rfl hu) (litNum 1 (by decide))

theorem append_aux_cert {A : α → v → Prop} : ∀ (t : misc.app_list α) (l : List α),
    Ap (APP_LIST_TYPE A t) (Ap (LIST_TYPE A l) (LIST_TYPE A (misc.append_aux t l))) append_aux_v := by
  intro t
  unfold append_aux_v
  induction t with
  | List xs =>
    intro l
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w, rfl, hw⟩ := h1
    mcf []
    all_goals rfl
  | Append x y ihx ihy =>
    intro l
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
    exact matV rfl rfl (apE (apE (varE rfl (ihx (misc.append_aux y l))) (varE rfl g1))
      (apE (apE (varE rfl (ihy l)) (varE rfl g2)) (varE rfl h2)))
  | Nil =>
    intro l
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u1 = _ := h1
    exact matV rfl rfl (varE rfl h2)

theorem c_std_prelude_append_aux_v {A : α → v → Prop} {t : misc.app_list α} {l : List α} :
    Ap (APP_LIST_TYPE A t) (Ap (LIST_TYPE A l) (LIST_TYPE A (misc.append_aux t l))) append_aux_v :=
  append_aux_cert t l

theorem c_std_prelude_append_v {A : α → v → Prop} :
    Arrow (APP_LIST_TYPE A) (LIST_TYPE A) misc.append append_v := by
  refine clA fun t _ h => ?_
  exact apE (apE (varE rfl (append_aux_cert t [])) (varE rfl h)) (nilE rfl)

end Aux.MCUPartD
