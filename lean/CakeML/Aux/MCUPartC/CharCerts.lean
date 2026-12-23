/-
  Auxiliary (part C of the saved certificates): certificates of the functions of `CharProg`.
-/
import CakeML.Basis.CharProg
import CakeML.Aux.MCUPartC.WordRules

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude
open _root_.Aux.M7PartE (Ap)

theorem scanEq {env : sem_env v} {a b c d : exp} {i j : Nat} {x : char} {s : mlstring}
    (h1 : Eval env a (NUM i)) (h2 : Eval env b (NUM j)) (h3 : Eval env c (CHAR x))
    (h4 : Eval env d (STRING_TYPE s)) (h : i ≤ strlen s ∧ j ≤ strlen s) :
    Eval env (App StrScanEq [a,b,c,d]) (NUM (scan_eq i j x s)) := Eval_scan_eq env a b c d i j x s h1 h2 h3 h4 h

theorem listRelMap {α β : Type} {R : α → β → Prop} (f : α → β) (h : ∀ x, R x (f x)) :
    ∀ l, LIST_REL R l (l.map f)
  | [] => trivial
  | x :: l => ⟨h x, listRelMap f h l⟩

theorem vecRep {α : Type} {A : α → v → Prop} (f : α → v) (h : ∀ x, A x (f x)) :
    ∀ w, VECTOR_TYPE A w (VECTOR_v f w)
  | .Vector l => ⟨l.map f, rfl, by simp, listRelMap f h l⟩

theorem c_CharProg_some_chars_vector_v :
    VECTOR_TYPE (OPTION_TYPE CHAR) CharProg.some_chars_vector CharProg.some_chars_vector_v := by
  refine vecRep _ ?_ _
  intro x
  cases x with
  | none => rfl
  | some x => exact ⟨_, rfl, rfl⟩

theorem c_CharProg_some_char_v : Arrow CHAR (OPTION_TYPE CHAR) CharProg.some_char CharProg.some_char_v := by
  mc_core []
  · exact (CharProg.some_char_side_thm _).mpr trivial
  · unfold CharProg.some_char; with_reducible rfl

theorem c_CharProg_isupper_v : Arrow CHAR BOOL isUpper CharProg.isupper_v := by mc []
theorem c_CharProg_isspace_v : Arrow CHAR BOOL isSpace CharProg.isspace_v := by mc []
theorem c_CharProg_islower_v : Arrow CHAR BOOL isLower CharProg.islower_v := by mc []
theorem c_CharProg_isdigit_v : Arrow CHAR BOOL isDigit CharProg.isdigit_v := by mc []
theorem c_CharProg_isalpha_v : Arrow CHAR BOOL isAlpha CharProg.isalpha_v := by mc []
theorem c_CharProg_isalphanum_v : Arrow CHAR BOOL isAlphaNum CharProg.isalphanum_v := by mc []

theorem c_CharProg_contains_v : Arrow STRING_TYPE (Arrow CHAR BOOL) mlstring.contains CharProg.contains_v := by
  mc [scanEq]
  exact propext (CharProg.contains_scanEq _ _).symm

theorem c_CharProg_char_ord_v : Arrow CHAR NUM ORD CharProg.char_ord_v := by mc []
theorem c_CharProg_char_lt_v : Arrow CHAR (Arrow CHAR BOOL) char_lt CharProg.char_lt_v := by mc []
theorem c_CharProg_char_le_v : Arrow CHAR (Arrow CHAR BOOL) char_le CharProg.char_le_v := by mc []
theorem c_CharProg_char_gt_v : Arrow CHAR (Arrow CHAR BOOL) char_gt CharProg.char_gt_v := by mc []
theorem c_CharProg_char_ge_v : Arrow CHAR (Arrow CHAR BOOL) char_ge CharProg.char_ge_v := by mc []
theorem c_CharProg_char_frombyte_v : Arrow (@WORD (Fin 8)) CHAR word8_to_char CharProg.char_frombyte_v := by mcw []
theorem c_CharProg_char_eq_v : Arrow CHAR (Arrow CHAR BOOL) Eq CharProg.char_eq_v := by mc []
theorem c_CharProg_char_chr_v (n : Nat) (h : n < 256) : Ap (NUM n) (CHAR (CHR n)) CharProg.char_chr_v := by mc []

end Aux.MCUPartC
