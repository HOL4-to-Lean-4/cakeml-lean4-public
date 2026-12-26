import CakeML.Aux.M13PartN.NameComp
import CakeML.Aux.M13PartN.CodeLabels
import CakeML.Aux.M13PartN.Lists
import CakeML.Aux.M12PartF.Conventions
import CakeML.Aux.PartA.Spt

/-! Whole-program versions of the convention lemmas. -/

open Classical
noncomputable section
set_option maxHeartbeats 1000000
namespace Aux.M13PartN
open HOL asm wordLang stackLang backend_common misc word_to_stack

theorem and_l (x : Prop) : (True ∧ x) = x := by simp
theorem and_r (x : Prop) : (x ∧ True) = x := by simp

theorem meas_noi : Meas stackProps.no_install True And := by
  constructor <;> simp [stackProps.no_install]
theorem meas_nos_seq (p q) : stackProps.no_shmemop (.Seq p q) =
    (stackProps.no_shmemop p ∧ stackProps.no_shmemop q) := by simp [stackProps.no_shmemop]
theorem base_nos (k : Nat) : Base k stackProps.no_shmemop := by
  constructor <;> simp [stackProps.no_shmemop]

theorem nos_single (x : Sum Nat Nat × Sum Nat Nat) (kf : Nat × Nat × Nat) :
    stackProps.no_shmemop (wMoveSingle x kf) := by
  obtain ⟨k, f, f'⟩ := kf
  rcases x with ⟨a | a, b | b⟩ <;> simp [wMoveSingle, stackProps.no_shmemop]

theorem nos_moveAux (kf : Nat × Nat × Nat) : ∀ xs, stackProps.no_shmemop (wMoveAux xs kf)
  | [] => by simp [wMoveAux, stackProps.no_shmemop]
  | [x] => by simpa only [wMoveAux] using nos_single x kf
  | x :: y :: ys => by
      simp only [wMoveAux, stackProps.no_shmemop]
      exact ⟨nos_single x kf, nos_moveAux kf (y :: ys)⟩

theorem nos_live (bits : Nat) (l : cutsets) (bs kf) : stackProps.no_shmemop (wLive bits l bs kf).1 := by
  unfold wLive; split <;> simp [stackProps.no_shmemop]

theorem base_noi (k : Nat) : Base k stackProps.no_install := by
  constructor <;> simp [stackProps.no_install]

theorem noi_moveAux' (kf : Nat × Nat × Nat) (xs) : stackProps.no_install (wMoveAux xs kf) := by
  have := meas_noi.moveAux kf xs; rw [this]; trivial

theorem noi_live' (bits : Nat) (l : cutsets) (bs kf) : stackProps.no_install (wLive bits l bs kf).1 := by
  have := meas_noi.live bits l bs kf; rw [this]; trivial

theorem cdest_name {c : asm_config} {d a kf q0 d'} (h : call_dest d a kf = (q0,d')) :
    stackProps.stack_asm_name c q0 ∧ destOk (kf.1+1) d' := by
  have h2 := dest_ok d a kf
  have B : Base kf.1 (stackProps.stack_asm_name c) := by
    constructor <;> simp [stackProps.stack_asm_name]
  have h1 : stackProps.stack_asm_name c (call_dest d a kf).1 := by
    cases d with
    | some d => simp [call_dest, stackProps.stack_asm_name]
    | none =>
      unfold call_dest; dsimp only
      cases a.getLast? with
      | none => simp [stackProps.stack_asm_name]
      | some x => exact B.loads _ _ (wReg2_mem x kf) (by simp [stackProps.stack_asm_name])
  rw [h] at h1 h2; exact ⟨h1, h2⟩

theorem cdest_remove {c : asm_config} {d a} {kf : Nat × Nat × Nat} {q0 d'}
    (hk : kf.1+1 < c.reg_count - c.avoid_regs.length) (h : call_dest d a kf = (q0,d')) :
    stackProps.stack_asm_remove c q0 ∧ destOk (kf.1+1) d' := by
  have h2 := dest_ok d a kf
  have R : ∀ r, r ≤ kf.1+1 → stackProps.reg_name r c := by
    intro r hr; unfold stackProps.reg_name; omega
  have B : Base kf.1 (stackProps.stack_asm_remove c) := by
    constructor <;> simp_all [stackProps.stack_asm_remove]
  have h1 : stackProps.stack_asm_remove c (call_dest d a kf).1 := by
    cases d with
    | some d => simp [call_dest, stackProps.stack_asm_remove]
    | none =>
      unfold call_dest; dsimp only
      cases a.getLast? with
      | none => simp [stackProps.stack_asm_remove]
      | some x => exact B.loads _ _ (wReg2_mem x kf) (by simp [stackProps.stack_asm_remove])
  rw [h] at h1 h2; exact ⟨h1, h2⟩

theorem live_name {c : asm_config} {bits q bs} {kf : Nat × Nat × Nat}
    (hk : kf.1+1 < c.reg_count - c.avoid_regs.length) :
    stackProps.stack_asm_name c (wLive bits q bs kf).1 ∧
      stackProps.stack_asm_remove c (wLive bits q bs kf).1 := by
  unfold wLive; split
  · simp [stackProps.stack_asm_name, stackProps.stack_asm_remove]
  · simp [stackProps.stack_asm_name, stackProps.stack_asm_remove, stackProps.inst_name,
      stackProps.reg_name]; omega

theorem reg_bound_mono' (p : stackLang.prog) (k k' : Nat) (h : stackProps.reg_bound p k) (hk : k ≤ k') :
    stackProps.reg_bound p k' := by
  have hi : ∀ i, stackProps.reg_bound_inst i k → stackProps.reg_bound_inst i k' := by
    intro i hi
    fun_cases stackProps.reg_bound_inst i k <;>
      simp_all only [stackProps.reg_bound_inst, implies_true] <;> grind
  fun_induction stackProps.reg_bound p k <;>
    (try simp only [stackProps.reg_bound] at h) <;>
    (try (simp only [stackProps.reg_bound]; done)) <;>
    (try (simp only [stackProps.reg_bound]; grind)) <;> (try grind)
  rename_i ret dest h1 k ih1
  rcases ret with _ | ⟨p, r, a, b⟩ <;> rcases dest with d | d <;> rcases h1 with _ | ⟨q, c, d⟩ <;>
    simp only [stackProps.reg_bound] at * <;> grind

theorem alookup_mem {β : Type} [Nonempty β] : ∀ (l : List (Nat × β)) (k : Nat) (v : β),
    (l.map Prod.fst).Nodup → (k,v) ∈ l → ALOOKUP l k = some v
  | [], k, v, _, h => by simp at h
  | (a,b)::l, k, v, hd, h => by
      simp only [List.map_cons, List.nodup_cons] at hd
      rcases List.mem_cons.mp h with h | h
      · cases h; simp [ALOOKUP]
      · have hne : a ≠ k := by
          rintro rfl; exact hd.1 (List.mem_map.mpr ⟨_, h, rfl⟩)
        have := alookup_mem l k v hd.2 h
        simp [ALOOKUP, hne, this]

end Aux.M13PartN
