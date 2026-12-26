import CakeML.Aux.M11PartB.Runtime
import CakeML.Aux.M11PartB.Length
import CakeML.Compiler.Backend.Proofs.BvlHandleProof

open Classical
noncomputable section
namespace Aux.M11PartB

mutual
def ibound (n : Nat) : bvi.exp → Prop
  | .Var k | .Force _ k => k<n
  | .If a b c => ibound n a ∧ ibound n b ∧ ibound n c
  | .Let xs e => ibounds n xs ∧ ibound (n+xs.length) e
  | .Raise e | .Tick e => ibound n e
  | .Call _ _ xs h => ibounds n xs ∧ (match h with | none => True | some e => ibound (n+1) e)
  | .Op _ xs => ibounds n xs
  | .Return _ | .LetCall _ _ _ _ _ => False
def ibounds (n : Nat) : List bvi.exp → Prop
  | [] => True
  | e::es => ibound n e ∧ ibounds n es
end

theorem ibound_call n ticks dest xs handler :
    ibound n (.Call ticks dest xs handler) =
      (ibounds n xs ∧ (match handler with | none => True | some e => ibound (n+1) e)) := by
  cases handler <;> rfl

theorem el_append {α : Type} [Nonempty α] (n : Nat) (xs ys : List α) (h : n<xs.length) :
    HOL.EL n (xs++ys) = HOL.EL n xs := by
  induction n generalizing xs with
  | zero => cases xs <;> simp_all [HOL.EL,HOL.HD]
  | succ n ih => cases xs <;> simp_all [HOL.EL,HOL.TL]

theorem fixclock_length {κ φ : Type} (s t : bviSem.state κ φ) es env vs
    (he : bviSem.fix_clock s (bviSem.evaluate (es,env,s)) = (.Rval vs,t)) :
    vs.length=es.length := by
  cases hh : bviSem.evaluate (es,env,s) with
  | mk res u =>
    cases res with
    | Rerr err => simp [bviSem.fix_clock,hh] at he
    | Rval vals =>
      have hvals : vals=vs := by simpa [bviSem.fix_clock,hh] using congrArg (fun p => p.1) he
      subst vs
      exact evaluate_result_length (es,env,s) vals (congrArg Prod.fst hh)

set_option maxHeartbeats 4000000 in
theorem evaluate_ibounds {κ φ : Type} : ∀ (p : List bvi.exp × List bvlSem.v × bviSem.state κ φ) extra,
    ibounds p.2.1.length p.1 →
    bviSem.evaluate (p.1,p.2.1++extra,p.2.2) = bviSem.evaluate p := by
  apply bviSem.evaluate.induct (motive := fun p => ∀ extra, ibounds p.2.1.length p.1 →
    bviSem.evaluate (p.1,p.2.1++extra,p.2.2) = bviSem.evaluate p)
  all_goals intros
  all_goals expose_names
  all_goals simp only [ibound_call,ibound,ibounds,and_true] at *
  all_goals try simp_all only [and_true,true_and,true_implies]
  all_goals simp only [bviSem.evaluate.eq_1,bviSem.evaluate.eq_2,
    bviSem.evaluate.eq_3,bviSem.evaluate.eq_4,bviSem.evaluate.eq_5,bviSem.evaluate.eq_6,
    bviSem.evaluate.eq_7,bviSem.evaluate.eq_8,bviSem.evaluate.eq_9,bviSem.evaluate.eq_10,
    bviSem.evaluate.eq_11,bviSem.evaluate.eq_12,el_append,List.append_assoc]
  all_goals try omega
  all_goals try rw [ih2 extra]
  all_goals try rw [ih1 extra]
  all_goals try rw [h]
  all_goals try rw [h_1]
  all_goals try rw [h_2]
  all_goals try rw [h_3]
  all_goals try rw [hc]
  all_goals try rw [ih1 extra]
  all_goals try simp_all [el_append,List.length_append]
  all_goals try omega
  case case11 =>
    apply ih1 extra
    simpa [fixclock_length s s1 xs env v1 h,Nat.add_comm] using h_1.2
  all_goals try dsimp only at h_1 h_2
  all_goals try rw [ih3 extra]
  all_goals try rw [h_1]
  all_goals try rw [h_2]
  all_goals try simp only [if_neg (show ¬env.length+extra.length ≤ n from by omega)]
  all_goals try simp only [Nat.not_lt.mpr h_3,ite_false,hc]
  all_goals try simp_all [HOL.THE]
  all_goals try omega
  all_goals try (cases handler <;> simp_all [HOL.THE])
  all_goals try rw [h_2]
  all_goals try rw [hc]
  all_goals try rw [ih1 extra]
  all_goals try simp_all

open bvl_to_bvi

theorem compile_int_bound (m : Nat) (i : Int) : ibound m (compile_int i) := by
  unfold compile_int
  split <;> trivial

theorem compile_op_bound (m : Nat) (op : closLang.op) (xs : List bvi.exp)
    (h : ibounds m xs) : ibound m (compile_op op xs) := by
  cases op
  all_goals try (rename_i i; cases i)
  all_goals simp only [compile_op]
  all_goals try exact h
  all_goals try (simp only [ibound_call,ibound,ibounds,and_true]; exact h)
  all_goals cases xs <;> simp_all [ibound_call,ibound,ibounds,compile_int_bound]
  all_goals try (split <;> simp_all [ibound_call,ibound,ibounds])
  all_goals omega

def source_sizes : List bvl.exp → Nat
  | [] => 0
  | e::es => bvl.exp_size e + source_sizes es

theorem source_sizes_fold (xs : List bvl.exp) (n : Nat) :
    (xs.map bvl.exp_size).foldl (·+·) n = n+source_sizes xs := by
  induction xs generalizing n with
  | nil => simp [source_sizes]
  | cons e es ih => simp [source_sizes,ih,Nat.add_assoc]

theorem source_sizes_eq (xs : List bvl.exp) :
    bvl.Aux.exps_size xs = source_sizes xs + xs.length := by
  induction xs <;> simp_all [bvl.Aux.exps_size,source_sizes] <;> omega

theorem exp_size_pos (e : bvl.exp) : 0 < bvl.exp_size e := by
  cases e <;> simp [bvl.exp_size] <;> omega

theorem length_le_source_sizes (xs : List bvl.exp) : xs.length ≤ source_sizes xs := by
  induction xs with
  | nil => simp [source_sizes]
  | cons e es ih =>
    have hp := exp_size_pos e
    simp only [List.length_cons,source_sizes]
    omega

theorem compileL_length (fuel n : Nat) (xs : List bvl.exp) :
    (compileL fuel n xs).1.length = min fuel xs.length := by
  induction fuel generalizing n xs with
  | zero => cases xs <;> rfl
  | succ fuel ih => cases xs <;> simp [compileL,ih]

theorem destLet_bound (m : Nat) (e : bvl.exp) (h : bvlProps.Aux.bound m e) :
    bvlProps.bVarBound m (destLet e).1 := by
  cases e <;> simp_all [destLet,bvlProps.Aux.bound,bvlProps.bVarBound]

theorem destLet_sizes (e : bvl.exp) : source_sizes (destLet e).1 < bvl.exp_size e := by
  cases e <;> simp [destLet,source_sizes,bvl.exp_size,source_sizes_eq] <;> omega

theorem compiler_bound (fuel : Nat) :
    (∀ n m e, bvl.exp_size e ≤ fuel → bvlProps.Aux.bound m e →
      ibound m (compileE fuel n e).1) ∧
    (∀ n m xs, source_sizes xs < fuel → bvlProps.bVarBound m xs →
      ibounds m (compileL fuel n xs).1) := by
  induction fuel with
  | zero =>
    constructor
    · intro n m e hs hb
      have hp := exp_size_pos e
      omega
    · intro n m xs hs
      omega
  | succ fuel ih =>
    rcases ih with ⟨ihe,ihl⟩
    have lists (n m : Nat) (xs : List bvl.exp) (hs : source_sizes xs + xs.length ≤ fuel)
        (hb : bvlProps.bVarBound m xs) : ibounds m (compileL fuel n xs).1 := by
      cases xs with
      | nil => cases fuel <;> trivial
      | cons e es =>
        exact ihl n m (e::es) (by simp only [List.length_cons] at hs; omega) hb
    constructor
    · intro n m e hs hb
      cases e with
      | Var k => exact hb
      | Force loc k => exact hb
      | Raise e =>
        exact ihe n m e (by simp [bvl.exp_size] at hs; omega) hb
      | Tick e =>
        exact ihe n m e (by simp [bvl.exp_size] at hs; omega) hb
      | If a b c =>
        exact ⟨ihe n m a (by simp [bvl.exp_size] at hs; omega) hb.1,
          ihe _ m b (by simp [bvl.exp_size] at hs; omega) hb.2.1,
          ihe _ m c (by simp [bvl.exp_size] at hs; omega) hb.2.2⟩
      | Op op xs =>
        apply compile_op_bound
        apply lists
        · simp [bvl.exp_size,source_sizes_eq] at hs
          omega
        · exact hb
      | Call ticks dest xs =>
        apply And.intro ?_ True.intro
        apply lists
        · simp [bvl.exp_size,source_sizes_eq] at hs
          omega
        · exact hb
      | Let xs e =>
        simp only [compileE]
        split
        · apply And.intro ?_ True.intro
          apply ihl
          · have hd := destLet_sizes e
            simp [bvl.exp_size] at hs
            omega
          · apply destLet_bound m e
            simpa [show xs = [] from List.isEmpty_iff.1 (by assumption)] using hb.2
        · change ibounds m (compileL fuel n xs).1 ∧
            ibound (m+(compileL fuel n xs).1.length) (compileE fuel _ e).1
          have hl : xs.length ≤ fuel := by
            simp [bvl.exp_size,source_sizes_eq] at hs
            omega
          rw [compileL_length,Nat.min_eq_right hl]
          constructor
          · apply lists n m xs ?_ hb.1
            simp [bvl.exp_size,source_sizes_eq] at hs
            omega
          · exact ihe _ _ e (by simp [bvl.exp_size] at hs; omega) hb.2
      | Handle a b =>
        change ibounds m (compileL fuel n (destLet a).1).1 ∧
          ibound (m+1) (compileE fuel _ b).1
        constructor
        · apply ihl
          · have hd := destLet_sizes a
            simp [bvl.exp_size] at hs
            omega
          · exact destLet_bound m a hb.1
        · exact ihe _ _ b (by simp [bvl.exp_size] at hs; omega) hb.2
    · intro n m xs hs hb
      cases xs with
      | nil => trivial
      | cons e es =>
        change ibound m (compileE fuel n e).1 ∧ ibounds m (compileL fuel _ es).1
        have hp := exp_size_pos e
        simp only [source_sizes] at hs
        exact ⟨ihe n m e (by omega) hb.1,ihl _ m es (by omega) hb.2⟩

theorem compile_exps_bound (n m : Nat) (xs : List bvl.exp)
    (h : bvlProps.bVarBound m xs) : ibounds m (compile_exps n xs).1 := by
  unfold compile_exps compile_exps_list
  rw [source_sizes_fold]
  exact (compiler_bound _).2 n m xs (by omega) h

end Aux.M11PartB
