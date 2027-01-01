import CakeML.Prelude.Cv
import CvNativeEval

/-! The evaluator of `CvNativeEval` is correct: its answer is equal to the HOL4 term that it was given. -/
namespace CvNative
open HOL

def V.den : V → cv
  | .num n => .Num n
  | .pair a b => .Pair a.den b.den

/-- argument number `i` -/
def arg : List cv → Nat → cv
  | [], _ => .Num 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => arg xs i

noncomputable def den1 : Op1 → cv → cv | .fst => cv_fst | .snd => cv_snd | .ispair => cv_ispair
noncomputable def den2 : Op2 → cv → cv → cv
  | .add => cv_add | .sub => cv_sub | .mul => cv_mul | .div => cv_div | .mod => cv_mod | .lt => cv_lt | .eq => cv_eq | .pair => .Pair

mutual
/-- the HOL4 term that `e` stands for, when `F c i` is function `i` of chunk `c` -/
noncomputable def E.den (F : Nat → Nat → List cv → cv) (env : List cv) : E → cv
  | .num n => .Num n
  | .var i => arg env i
  | .un o a => den1 o (a.den F env)
  | .bin o a b => den2 o (a.den F env) (b.den F env)
  | .cond c a b => cv_if (c.den F env) (a.den F env) (b.den F env)
  | .lets a b => b.den F (a.den F env :: env)
  | .app c i as => F c i (as.den F env)
noncomputable def Args.den (F : Nat → Nat → List cv → cv) (env : List cv) : Args → List cv
  | .nil => []
  | .cons a as => a.den F env :: as.den F env
end

theorem get_den (env : List V) (i : Nat) : (get env i).den = arg (env.map V.den) i := by
  induction env generalizing i with
  | nil => rfl
  | cons v vs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem c2n_den (a : V) : c2n a.den = a.n := by cases a <;> rfl

theorem den_inj {a b : V} (h : a.den = b.den) : a = b := by
  induction a generalizing b with
  | num n => cases b <;> simp_all [V.den]
  | pair x y ihx ihy => cases b with
    | num => simp [V.den] at h
    | pair u v => simp only [V.den, cv.Pair.injEq] at h; rw [ihx h.1, ihy h.2]

theorem beq_iff (a b : V) : V.beq a b = true ↔ a = b := by
  induction a generalizing b with
  | num n => cases b <;> simp [V.beq]
  | pair x y ihx ihy => cases b with
    | num => simp [V.beq]
    | pair u v =>
      have hx := ihx u; have hy := ihy v
      simp only [V.beq, V.pair.injEq]
      cases h : V.beq x u <;> simp_all

theorem op1_den (o : Op1) (a : V) : (op1 o a).den = den1 o a.den := by cases o <;> cases a <;> rfl

theorem op2_den (o : Op2) (a b : V) : (op2 o a b).den = den2 o a.den b.den := by
  cases o
  case lt =>
    cases a <;> cases b <;> try rfl
    rename_i m n
    by_cases h : m < n
    · have hb : Nat.blt m n = true := Nat.ble_eq.mpr h
      simp [op2, V.den, den2, cv_lt, h, b2v, hb]
    · have hb : Nat.blt m n = false := by
        cases h' : Nat.blt m n with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp h') h
      simp [op2, V.den, den2, cv_lt, h, b2v, hb]
  case eq =>
    simp only [op2, den2, cv_eq, b2c]
    by_cases h : a = b
    · rw [(beq_iff a b).mpr h, if_pos (by rw [h])]; rfl
    · have h2 : V.beq a b = false := by
        cases h' : V.beq a b with
        | false => rfl
        | true => exact absurd ((beq_iff a b).mp h') h
      rw [h2, if_neg (fun e => h (den_inj e))]; rfl
  all_goals simp [op2, V.den, den2, cv_add, cv_sub, cv_mul, cv_div, cv_mod, c2n_den]

theorem c2b_num (n : Nat) : c2b (.Num (n + 1)) := ⟨n, rfl⟩
theorem not_c2b_zero : ¬ c2b (.Num 0) := by rintro ⟨k, h⟩; simp at h
theorem not_c2b_pair (a b : cv) : ¬ c2b (.Pair a b) := by rintro ⟨k, h⟩; simp at h

/-- When each function's equation holds in HOL4's sense, an answer of `eval` is the value of the term. -/
theorem eval_sound (code : Array (Array E)) (F : Nat → Nat → List cv → cv) (hF : ∀ c i args, F c i args = ((code.getD c #[]).getD i (.num 0)).den F args) (k : Nat) :
    (∀ env e v, eval code k env e = some v → e.den F (env.map V.den) = v.den) ∧
    (∀ env as vs, evalArgs code k env as = some vs → as.den F (env.map V.den) = vs.map V.den) := by
  induction k with
  | zero => exact ⟨fun _ _ _ h => by simp [eval] at h, fun _ _ _ h => by simp [evalArgs] at h⟩
  | succ k ih =>
    obtain ⟨ihe, iha⟩ := ih
    constructor
    · intro env e v h
      cases e with
      | num n => simp only [eval, Option.some.injEq] at h; subst h; rfl
      | var i => simp only [eval, Option.some.injEq] at h; subst h; rw [get_den]; rfl
      | un o a =>
        simp only [eval] at h; split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
        rename_i x hx; subst h; rw [op1_den, E.den, ihe _ _ _ hx]
      | bin o a b =>
        simp only [eval] at h; split at h <;> try simp only [reduceCtorEq] at h
        split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
        rename_i x hx _ y hy; subst h; rw [op2_den, E.den, ihe _ _ _ hx, ihe _ _ _ hy]
      | cond c a b =>
        simp only [eval] at h; split at h
        · rename_i n hc; rw [E.den, ihe _ _ _ hc, V.den, cv_if, if_pos (c2b_num n), ihe _ _ _ h]
        · rename_i x hne hc
          have : ¬ c2b x.den := by
            cases x with
            | num n => cases n with
              | zero => exact not_c2b_zero
              | succ n => exact absurd rfl (hne n)
            | pair a b => exact not_c2b_pair _ _
          rw [E.den, ihe _ _ _ hc, cv_if, if_neg this, ihe _ _ _ h]
        · simp at h
      | lets a b =>
        simp only [eval] at h; split at h <;> try simp only [reduceCtorEq] at h
        rename_i x hx; rw [E.den, ihe _ _ _ hx, ← List.map_cons, ihe _ _ _ h]
      | app c i as =>
        simp only [eval] at h; split at h <;> try simp only [reduceCtorEq] at h
        rename_i xs hx; rw [E.den, iha _ _ _ hx, hF, ihe _ _ _ h]
    · intro env as vs h
      cases as with
      | nil => simp only [evalArgs, Option.some.injEq] at h; subst h; rfl
      | cons a as =>
        simp only [evalArgs] at h; split at h <;> try simp only [reduceCtorEq] at h
        split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
        rename_i x hx _ xs hxs; subst h; rw [Args.den, ihe _ _ _ hx, iha _ _ _ hxs]; rfl

end CvNative
#print axioms CvNative.eval_sound
