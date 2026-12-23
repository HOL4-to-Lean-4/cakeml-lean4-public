/-
  Auxiliary (part B of the saved certificates): further evaluation rules for translation certificates
  (bytes, integers, equality, runtime primitives).
-/
import CakeML.Aux.M7PartE.Cert

noncomputable section
open Classical
namespace Aux.MCUPartB
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate ml_prog
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {α β γ : Type} {env : sem_env v} {a b c d e : exp}

/-! equality -/

theorem eqE {A : α → v → Prop} (he : EqualityType A) {x y : α} (h : Eval env a (A x)) (g : Eval env b (A y)) :
    Eval env (App Equality [a, b]) (BOOL (x = y)) := Eval_Equality env a b A x y ⟨h, g⟩ he

theorem ifT' {T : α → v → Prop} {p : Prop} {_ : Decidable p} {x y : α} (h : Eval env a (BOOL p))
    (g : p → Eval env b (T x)) (k : ¬p → Eval env c (T y)) : Eval env (If a b c) (T (if p then x else y)) :=
  ifE h (fun h => by rw [if_pos h]; exact g h) (fun h => by rw [if_neg h]; exact k h)

theorem boolCongr {p q : Prop} (h : Eval env e (BOOL p)) (hp : p ↔ q) : Eval env e (BOOL q) :=
  congrE h (propext hp)

/-! integers -/

theorem intAdd {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Arith ast.Add IntT) [a,b]) (INT (i + j)) := Eval_INT_ADD env a b i j h g

theorem intMul {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Arith ast.Mul IntT) [a,b]) (INT (i * j)) := Eval_INT_MULT env a b i j h g

theorem intDiv {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) (hj : j ≠ 0) :
    Eval env (App (Arith (ast.Div RoundDown) IntT) [a,b]) (INT (int_div i j)) := Eval_INT_DIV env a b i j h g hj

theorem intGt {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Test (Compare Gt) IntT) [a,b]) (BOOL (i > j)) := Eval_INT_GREATER env a b i j h g

theorem intGe {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Test (Compare Geq) IntT) [a,b]) (BOOL (i ≥ j)) := Eval_INT_GREATER_EQ env a b i j h g

theorem intEq {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Test ast.Equal IntT) [a,b]) (BOOL (i = j)) := Eval_INT_EQ env a b i j h g

theorem intNeg {i : Int} (h : Eval env a (INT i)) :
    Eval env (App (Arith ast.Sub IntT) [Lit (IntLit 0), a]) (INT (-i)) := Eval_int_negate env a i h

/-! bytes -/

theorem le8 : dimindex (Fin 8) ≤ 8 := Nat.le_of_eq Aux.dimindex_8

section Byte
variable {x y : word8}

theorem and8E (h : Eval env a (WORD x)) (g : Eval env b (WORD y)) :
    Eval env (App (Arith ast.And (WordT W8)) [a,b]) (WORD (word_and x y)) := by
  have := Eval_word_and env a b x y ⟨h, g⟩
  rwa [if_pos le8] at this

theorem or8E (h : Eval env a (WORD x)) (g : Eval env b (WORD y)) :
    Eval env (App (Arith ast.Or (WordT W8)) [a,b]) (WORD (word_or x y)) := by
  have := Eval_word_or env a b x y ⟨h, g⟩
  rwa [if_pos le8] at this

theorem xor8E (h : Eval env a (WORD x)) (g : Eval env b (WORD y)) :
    Eval env (App (Arith ast.Xor (WordT W8)) [a,b]) (WORD (word_xor x y)) := by
  have := Eval_word_xor env a b x y ⟨h, g⟩
  rwa [if_pos le8] at this

theorem add8E (h : Eval env a (WORD x)) (g : Eval env b (WORD y)) :
    Eval env (App (Arith ast.Add (WordT W8)) [a,b]) (WORD (x + y)) := by
  have := Eval_word_add env a b x y ⟨h, g⟩
  rwa [if_pos le8] at this

theorem sub8E (h : Eval env a (WORD x)) (g : Eval env b (WORD y)) :
    Eval env (App (Arith ast.Sub (WordT W8)) [a,b]) (WORD (x - y)) := by
  have := Eval_word_sub env a b x y ⟨h, g⟩
  rwa [if_pos le8] at this

theorem eq8E (h : Eval env a (WORD x)) (g : Eval env b (WORD y)) :
    Eval env (App (Test ast.Equal (WordT W8)) [a,b]) (BOOL (x = y)) := by
  have := Eval_word_eq env a b x y ⟨h, g⟩
  rwa [if_pos le8] at this

theorem lo8E (h : Eval env a (WORD x)) (g : Eval env b (WORD y)) :
    Eval env (App (Test (Compare Lt) (WordT W8)) [a,b]) (BOOL (word_lo x y)) := by
  have := Eval_word_lo env a b x y ⟨h, g⟩
  rwa [if_pos le8] at this

theorem ls8E (h : Eval env a (WORD x)) (g : Eval env b (WORD y)) :
    Eval env (App (Test (Compare Leq) (WordT W8)) [a,b]) (BOOL (word_ls x y)) := by
  have := Eval_word_ls env a b x y ⟨h, g⟩
  rwa [if_pos le8] at this

theorem lsl8E (h : Eval env a (WORD x)) (g : Eval env b (WORD y)) :
    Eval env (App (Arith (Shift Lsl) (WordT W8)) [a,b]) (WORD (word_lsl_bv x y)) := by
  have := Eval_word_lsl_bv env a b x y h g
  simp only [if_pos le8, if_pos (Or.inl Aux.dimindex_8 : dimindex (Fin 8) = 8 ∨ dimindex (Fin 8) = 64)] at this
  exact this

theorem lsr8E (h : Eval env a (WORD x)) (g : Eval env b (WORD y)) :
    Eval env (App (Arith (Shift Lsr) (WordT W8)) [a,b]) (WORD (word_lsr_bv x y)) := by
  have := Eval_word_lsr_bv env a b x y h g
  simp only [if_pos le8, if_pos (Or.inl Aux.dimindex_8 : dimindex (Fin 8) = 8 ∨ dimindex (Fin 8) = 64)] at this
  exact this

theorem asr8E (h : Eval env a (WORD x)) (g : Eval env b (WORD y)) :
    Eval env (App (Arith (Shift Asr) (WordT W8)) [a,b]) (WORD (word_asr_bv x y)) := by
  have := Eval_word_asr_bv env a b x y h g
  simp only [if_pos le8, if_pos (Or.inl Aux.dimindex_8 : dimindex (Fin 8) = 8 ∨ dimindex (Fin 8) = 64)] at this
  exact this

theorem ror8E (h : Eval env a (WORD x)) (g : Eval env b (WORD y)) :
    Eval env (App (Arith (Shift Ror) (WordT W8)) [a,b]) (WORD (word_ror_bv x y)) := by
  have := Eval_word_ror_bv env a b x y h g (Or.inl Aux.dimindex_8)
  rwa [if_pos le8] at this

theorem lit8 (w : word8) : Eval env (Lit (Word8 w)) (WORD w) :=
  Aux.M5PartA.litEval ((Aux.M5PartA.word8Eq _ _).mpr rfl)

theorem w2nE {w : word8} (h : Eval env a (WORD w)) :
    Eval env (App (FromTo (WordT W8) IntT) [a]) (NUM (w2n w)) := by
  have := Eval_w2n env a w h
  rwa [if_pos Aux.dimindex_8] at this

theorem n2wE {n : Nat} (h : Eval env a (NUM n)) :
    Eval env (App (FromTo IntT (WordT W8)) [a]) (WORD (n2w n : word8)) := by
  have := Eval_n2w (α := Fin 8) env a n (Nat.le_trans le8 (by decide)) h
  rwa [if_pos Aux.dimindex_8] at this

theorem w2iE {w : word8} (h : Eval env a (WORD w)) :
    Eval env (Let (some (mlit "x")) (App (FromTo (WordT W8) IntT) [a])
      (If (App (Test (Compare Lt) IntT) [Var (Short (mlit "x")), Lit (IntLit 128)]) (Var (Short (mlit "x")))
        (App (Arith ast.Sub IntT) [Var (Short (mlit "x")), Lit (IntLit 256)]))) (INT (w2i w)) := by
  have := Eval_w2i env a w h
  rw [if_pos Aux.dimindex_8, Aux.dimindex_8] at this
  exact this

end Byte

end Aux.MCUPartB
