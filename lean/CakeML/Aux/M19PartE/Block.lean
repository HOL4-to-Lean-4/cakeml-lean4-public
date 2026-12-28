import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProof
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProof

open Classical HOL
open data_to_word_memoryProof
namespace Aux.M19PartE

theorem separate {α : Type} [Nonempty α] (a b l w : Nat) :
    word_and (maxout_bits a w (1 + l)) (maxout_bits b l 1) = (n2w 0 : word α) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := maxout_bits_bit (α := α) a w (1+l) i
  have h2 := maxout_bits_bit (α := α) b l 1 i
  simp only [fcp_index, if_pos hi, hi, and_true] at h1 h2
  simp only [word_and, BitVec.getLsbD_and, n2w, BitVec.getLsbD_ofNat, Nat.zero_testBit,
    Bool.and_false]
  grind

theorem addrMask {α : Type} [Nonempty α] (a b l w p s : Nat) (hs : l + (w + 1) ≤ s) :
    let u := word_or (word_or (maxout_bits a w (1 + l)) (maxout_bits b l 1)) (n2w 1 : word α)
    word_and (all_ones (l + (w + 1)) 0) (word_or (word_lsl (n2w p) s) u) = u := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := maxout_bits_bit (α := α) a w (1+l) i
  have h2 := maxout_bits_bit (α := α) b l 1 i
  have hone : Nat.testBit 1 i = decide (0 = i) := by
    simpa using (Nat.testBit_two_pow (n := 0) (m := i))
  have h3 := all_ones_bit (α := α) i (l+(w+1)) 0 hi
  simp only [fcp_index, if_pos hi, hi, and_true] at h1 h2 h3
  simp only [word_or, word_and, BitVec.getLsbD_or, BitVec.getLsbD_and, word_lsl,
    BitVec.getLsbD_shiftLeft, n2w, BitVec.getLsbD_ofNat, hone, hi, decide_true, Bool.true_and]
  grind
open dataSem closLang
open semanticPrimitives (Rval Rerr Rabort Rtype_error)
variable {γ ffi : Type}

noncomputable def prepare (s : state γ ffi) (tag : Nat) (vs : List v) :=
  do_stack (.BlockOp (.FromList tag)) vs
    (do_lim_safe { s with
      space := 0
      safe_for_space := s.safe_for_space ∧ no_thunks_in_refs s.refs ∧
        size_of_heap_args vs s + space_consumed s (.BlockOp (.FromList tag)) vs ≤ s.limits.heap_limit
      peak_heap_length := MAX s.peak_heap_length
        (size_of_heap_args vs s + space_consumed s (.BlockOp (.FromList tag)) vs) } (.BlockOp (.FromList tag)) vs)

theorem start (s : state γ ffi) (tag : Nat) (vs : List v) :
    do_app (.BlockOp (.FromList tag)) vs s =
      do_app_aux (.BlockOp (.FromList tag)) vs (prepare s tag vs) := by
  simp only [do_app, prepare, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil,
    reduceCtorEq, or_self, if_false, do_space, dataLang.op_space_reset, if_true]

set_option maxHeartbeats 800000 in
theorem fromAux (s : state γ ffi) (tag : Nat) (vs : List v) :
    do_app_aux (.BlockOp (.FromList tag)) vs s =
    match vs with
    | [len, lv] =>
      match v_to_list lv with
      | none => Rerr (Rabort Rtype_error)
      | some [] => if len = .Number 0 then Rval (.Block 0 tag [], s) else Rerr (Rabort Rtype_error)
      | some (x::xs) =>
        if len = .Number (int_of_num (LENGTH (x::xs))) then
          with_fresh_ts s 1 fun ts s' => Rval (.Block ts tag (x::xs), check_lim s' (LENGTH (x::xs)))
        else Rerr (Rabort Rtype_error)
    | _ => Rerr (Rabort Rtype_error) := by
  match vs with
  | [] | [_] | _ :: _ :: _ :: _ => rfl
  | [a,b] =>
    unfold do_app_aux
    dsimp only
    cases v_to_list b with
    | none => rfl
    | some l => cases l <;> rfl

theorem fromResult {s s' : state γ ffi} {tag : Nat} {vs : List v} {z : v}
    (h : do_app (.BlockOp (.FromList tag)) vs s = Rval (z, s')) :
    ∃ lv ys ts, vs = [v.Number (int_of_num (LENGTH ys)),lv] ∧ v_to_list lv = some ys ∧
      z = v.Block ts tag ys ∧
      s' = { prepare s tag vs with
        safe_for_space := (ys ≠ [] → LENGTH ys < 2 ^ s.limits.length_limit) ∧ (prepare s tag vs).safe_for_space
        tstamps := if ys = [] then s.tstamps else OPTION_MAP Nat.succ s.tstamps } := by
  rw [start, fromAux] at h
  split at h <;> try contradiction
  rename_i len lv
  split at h <;> try contradiction
  · split at h <;> try contradiction
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (semanticPrimitives.result.Rval.inj h)
    refine ⟨lv, [], 0, ?_, by assumption, rfl, ?_⟩
    · subst len
      rfl
    · simp only [ne_eq, not_true_eq_false, false_implies, true_and, if_true]
      rfl
  · rename_i x xs hx
    split at h <;> try contradiction
    subst len
    unfold with_fresh_ts at h
    split at h <;> rename_i ht
    all_goals
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (semanticPrimitives.result.Rval.inj h)
      refine ⟨lv, x :: xs, _, rfl, hx, rfl, ?_⟩
      change s.tstamps = _ at ht
      simp only [reduceCtorEq, ne_eq, not_false_eq_true, true_implies, if_false, ht, OPTION_MAP]
      first | rfl | rw [← ht]; rfl

theorem numNat (n : Nat) : Num (int_of_num n) = n := by
  have h : ∃ m : Nat, if 0 ≤ int_of_num n then int_of_num n = (m : Int) else int_of_num n = -(m : Int) :=
    ⟨n, by simp [int_of_num]⟩
  have he := Classical.epsilon_spec h
  rw [if_pos (by simp [int_of_num])] at he
  exact (Int.ofNat_inj.mp he).symm
end Aux.M19PartE
