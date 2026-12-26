import CakeML.Aux.M11PartE.Bounds
import CakeML.Aux.M11PartE.Subst

open Classical HOL bvi_tmc
noncomputable section

namespace Aux.M11PartE

mutual
theorem size_fuel (e : bvi.exp) (n m : Nat) (hn : sizeOf e < n) (hm : sizeOf e < m) :
    bvi.exp_size_fuel n e = bvi.exp_size_fuel m e := by
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      cases e <;> simp only [bvi.exp_size_fuel]
      all_goals try rfl
      · rename_i a b c
        simp only [bvi.exp.If.sizeOf_spec] at hn hm
        rw [size_fuel a n m (by omega) (by omega),
          size_fuel b n m (by omega) (by omega), size_fuel c n m (by omega) (by omega)]
      · rename_i es e
        simp only [bvi.exp.Let.sizeOf_spec] at hn hm
        rw [sizes_fuel es n m (by omega) (by omega), size_fuel e n m (by omega) (by omega)]
      · rename_i e
        simp only [bvi.exp.Raise.sizeOf_spec] at hn hm
        rw [size_fuel e n m (by omega) (by omega)]
      · rename_i e
        simp only [bvi.exp.Tick.sizeOf_spec] at hn hm
        rw [size_fuel e n m (by omega) (by omega)]
      · rename_i k d es h
        simp only [bvi.exp.Call.sizeOf_spec] at hn hm
        rw [sizes_fuel es n m (by omega) (by omega)]
        cases h with
        | none => rfl
        | some e =>
          simp only [Option.some.sizeOf_spec] at hn hm
          simp only [HOL.option_size]
          rw [size_fuel e n m (by omega) (by omega)]
      · rename_i op es
        simp only [bvi.exp.Op.sizeOf_spec] at hn hm
        rw [sizes_fuel es n m (by omega) (by omega)]
      · rename_i r t d es e
        simp only [bvi.exp.LetCall.sizeOf_spec] at hn hm
        rw [sizes_fuel es n m (by omega) (by omega), size_fuel e n m (by omega) (by omega)]
      · rename_i es
        simp only [bvi.exp.Return.sizeOf_spec] at hn hm
        rw [sizes_fuel es n m (by omega) (by omega)]
termination_by sizeOf e

theorem sizes_fuel (es : List bvi.exp) (n m : Nat) (hn : sizeOf es < n) (hm : sizeOf es < m) :
    bvi.exps_size_fuel n es = bvi.exps_size_fuel m es := by
  cases es with
  | nil => simp [bvi.exps_size_fuel]
  | cons e es =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        simp only [List.cons.sizeOf_spec] at hn hm
        simp only [bvi.exps_size_fuel]
        rw [size_fuel e n m (by omega) (by omega), sizes_fuel es n m (by omega) (by omega)]
termination_by sizeOf es
end

theorem sizes_list (es : List bvi.exp) (n : Nat) (hn : sizeOf es < n) :
    bvi.exps_size_fuel n es = HOL.list_size bvi.exp_size es := by
  induction es generalizing n with
  | nil => simp [bvi.exps_size_fuel, HOL.list_size]
  | cons e es ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.cons.sizeOf_spec] at hn
      simp only [bvi.exps_size_fuel, HOL.list_size]
      rw [ih n (by omega), size_fuel e n (sizeOf e + 1) (by omega) (by omega)]
      rfl

theorem size_var (i : Nat) : bvi.exp_size (.Var i) = 1 + i := by
  simp [bvi.exp_size, bvi.exp_size_fuel]

theorem size_op (op : closLang.op) (es : List bvi.exp) :
    bvi.exp_size (.Op op es) = 1 + closLang.op_size op + HOL.list_size bvi.exp_size es := by
  simp only [bvi.exp_size, bvi.exp_size_fuel]
  rw [sizes_list es (sizeOf (bvi.exp.Op op es)) (by simp [bvi.exp.Op.sizeOf_spec]; omega)]

theorem size_let (es : List bvi.exp) (e : bvi.exp) :
    bvi.exp_size (.Let es e) = 1 + HOL.list_size bvi.exp_size es + bvi.exp_size e := by
  simp only [bvi.exp_size, bvi.exp_size_fuel]
  rw [sizes_list es _ (by simp [bvi.exp.Let.sizeOf_spec]; omega),
    size_fuel e _ (sizeOf e + 1) (by simp [bvi.exp.Let.sizeOf_spec]; omega) (by omega)]

mutual
theorem subst_size (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat)
    (h : subst xs E = some (e, us)) :
    bvi.exp_size e + us.length ≤ bvi.exp_size E + (us.map (fun i => bvi.exp_size (EL i xs))).sum := by
  cases E <;> simp only [subst] at h
  all_goals try contradiction
  · rename_i i
    split at h
    · next x hx =>
      have hm := (misc.LLOOKUP_EQ_EL xs i x).mp hx
      cases h
      simp only [size_var, List.length_singleton, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      rw [← hm.2]
      omega
    · cases h
      simp only [size_var, List.length_nil, List.map_nil, List.sum_nil]
      omega
  · rename_i op es
    split at h
    · contradiction
    · next es' us' hs =>
      have hh := substs_size xs es es' us' hs
      cases h
      simp only [size_op]
      omega
termination_by sizeOf E

theorem substs_size (xs Es es : List bvi.exp) (us : List Nat)
    (h : substs xs Es = some (es, us)) :
    HOL.list_size bvi.exp_size es + us.length ≤ HOL.list_size bvi.exp_size Es +
      (us.map (fun i => bvi.exp_size (EL i xs))).sum := by
  cases Es with
  | nil => cases h; simp [HOL.list_size]
  | cons E Es =>
    simp only [substs] at h
    split at h
    · next e' u1 es' u2 he ht =>
      have hh := subst_size xs E e' u1 he
      have ht' := substs_size xs Es es' u2 ht
      cases h
      simp only [HOL.list_size, List.length_append, List.map_append, List.sum_append]
      omega
    · contradiction
termination_by sizeOf Es
end

theorem list_size_sum (xs : List bvi.exp) :
    HOL.list_size bvi.exp_size xs = xs.length + (xs.map bvi.exp_size).sum := by
  induction xs <;> simp_all [HOL.list_size] <;> omega

theorem subst_distinct_size (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat)
    (h : subst xs E = some (e, us)) (hd : HOL.ALL_DISTINCT us) :
    bvi.exp_size e ≤ bvi.exp_size E + HOL.list_size bvi.exp_size xs := by
  have hh := subst_size xs E e us h
  have hb := sum_indices us xs bvi.exp_size hd (subst_uses xs E e us h)
  simp only [fold_sum, Nat.zero_add] at hb
  rw [list_size_sum]
  omega

theorem inline_size (m : Nat) (b E : bvi.exp) (h : bvi_tmc.inline m b = some E) :
    bvi.exp_size E ≤ bvi.exp_size b := by
  cases b <;> simp only [bvi_tmc.inline] at h
  all_goals try contradiction
  all_goals try (cases h; exact Nat.le_refl _)
  rename_i xs b
  split at h
  · split at h
    · contradiction
    · next b' hb =>
      have hi := inline_size _ b b' hb
      split at h
      · next e us hs =>
        split at h
        · next hd =>
          have hh := subst_distinct_size xs b' e us hs ((Aux.ALL_DISTINCT_iff _).mpr hd)
          cases h
          rw [size_let]
          omega
        · contradiction
      · contradiction
  · contradiction
termination_by sizeOf b

end Aux.M11PartE
