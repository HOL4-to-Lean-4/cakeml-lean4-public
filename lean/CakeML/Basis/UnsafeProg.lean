-- Translation of CakeML `basis/UnsafeProgScript.sml` (milestone 7).
import CakeML.Basis.BasisProg

noncomputable section
open Classical
namespace UnsafeProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open basisProg
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

/- HOL4: ∀v n. vsub v n = sub_unsafe v n -/
def vsub [Nonempty α] (v : regexp_compiler.vector α) (n : Nat) : α := mlvector.sub_unsafe v n
/- HOL4: ∀v2 v1. vsub_side v2 v1 ⇔ v1 < length v2 -/
def vsub_side (v2 : regexp_compiler.vector α) (v1 : Nat) : Prop := v1 < regexp_compiler.length v2
/- HOL4: ∀s n. unsafe_strsub s n = strsub_unsafe s n -/
def unsafe_strsub (s : mlstring) (n : Nat) : HOL.char := mlstring.strsub_unsafe s n
/- HOL4: ∀v2 v1. unsafe_strsub_side v2 v1 ⇔ v1 < strlen v2 -/
def unsafe_strsub_side (v2 : mlstring) (v1 : Nat) : Prop := v1 < strlen v2
/- HOL4: Unsafe_sub_v =
  Closure (merge_env empty_env (merge_env basisProg_env_9 init_env)) «x»
    (Fun «y» (App Asub_unsafe [Var (Short «x»); Var (Short «y»)])) -/
def Unsafe_sub_v : v :=
  Closure (merge_env empty_env (merge_env basisProg_env_9 init_env)) (mlit "x") (ast.Fun (mlit "y") (ast.App ast.Asub_unsafe [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: UnsafeProg_env = write «sub» Unsafe_sub_v empty_env -/
def UnsafeProg_env : sem_env v :=
  write (mlit "sub") Unsafe_sub_v empty_env
/- HOL4: Unsafe_update_v =
  Closure (merge_env UnsafeProg_env (merge_env basisProg_env_9 init_env)) «x»
    (Fun «y» (Fun «z» (App Aupdate_unsafe [Var (Short «x»); Var (Short «y»); Var (Short «z»)]))) -/
def Unsafe_update_v : v :=
  Closure (merge_env UnsafeProg_env (merge_env basisProg_env_9 init_env)) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "z") (ast.App ast.Aupdate_unsafe [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "z"))])))
/- HOL4: UnsafeProg_env_0 = write «update» Unsafe_update_v UnsafeProg_env -/
def UnsafeProg_env_0 : sem_env v :=
  write (mlit "update") Unsafe_update_v UnsafeProg_env
/- HOL4: Unsafe_w8sub_v =
  Closure (merge_env UnsafeProg_env_0 (merge_env basisProg_env_9 init_env)) «x»
    (Fun «y» (App Aw8sub_unsafe [Var (Short «x»); Var (Short «y»)])) -/
def Unsafe_w8sub_v : v :=
  Closure (merge_env UnsafeProg_env_0 (merge_env basisProg_env_9 init_env)) (mlit "x") (ast.Fun (mlit "y") (ast.App ast.Aw8sub_unsafe [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: UnsafeProg_env_1 = write «w8sub» Unsafe_w8sub_v UnsafeProg_env_0 -/
def UnsafeProg_env_1 : sem_env v :=
  write (mlit "w8sub") Unsafe_w8sub_v UnsafeProg_env_0
/- HOL4: Unsafe_w8update_v =
  Closure (merge_env UnsafeProg_env_1 (merge_env basisProg_env_9 init_env)) «x»
    (Fun «y» (Fun «z» (App Aw8update_unsafe [Var (Short «x»); Var (Short «y»); Var (Short «z»)]))) -/
def Unsafe_w8update_v : v :=
  Closure (merge_env UnsafeProg_env_1 (merge_env basisProg_env_9 init_env)) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "z") (ast.App ast.Aw8update_unsafe [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "z"))])))
/- HOL4: UnsafeProg_env_2 = write «w8update» Unsafe_w8update_v UnsafeProg_env_1 -/
def UnsafeProg_env_2 : sem_env v :=
  write (mlit "w8update") Unsafe_w8update_v UnsafeProg_env_1
/- HOL4: Unsafe_w8subBit_v =
  Closure (merge_env UnsafeProg_env_2 (merge_env basisProg_env_9 init_env)) «x»
    (Fun «y» (App Aw8subBit_unsafe [Var (Short «x»); Var (Short «y»)])) -/
def Unsafe_w8subBit_v : v :=
  Closure (merge_env UnsafeProg_env_2 (merge_env basisProg_env_9 init_env)) (mlit "x") (ast.Fun (mlit "y") (ast.App ast.Aw8subBit_unsafe [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: UnsafeProg_env_3 = write «w8subBit» Unsafe_w8subBit_v UnsafeProg_env_2 -/
def UnsafeProg_env_3 : sem_env v :=
  write (mlit "w8subBit") Unsafe_w8subBit_v UnsafeProg_env_2
/- HOL4: Unsafe_w8updateBit_v =
  Closure (merge_env UnsafeProg_env_3 (merge_env basisProg_env_9 init_env)) «x»
    (Fun «y» (Fun «z» (App Aw8updateBit_unsafe [Var (Short «x»); Var (Short «y»); Var (Short «z»)]))) -/
def Unsafe_w8updateBit_v : v :=
  Closure (merge_env UnsafeProg_env_3 (merge_env basisProg_env_9 init_env)) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "z") (ast.App ast.Aw8updateBit_unsafe [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "z"))])))
/- HOL4: UnsafeProg_env_4 = write «w8updateBit» Unsafe_w8updateBit_v UnsafeProg_env_3 -/
def UnsafeProg_env_4 : sem_env v :=
  write (mlit "w8updateBit") Unsafe_w8updateBit_v UnsafeProg_env_3
/- HOL4: Unsafe_w8xor_str_v =
  Closure (merge_env UnsafeProg_env_4 (merge_env basisProg_env_9 init_env)) «x»
    (Fun «y» (App XorAw8Str_unsafe [Var (Short «x»); Var (Short «y»)])) -/
def Unsafe_w8xor_str_v : v :=
  Closure (merge_env UnsafeProg_env_4 (merge_env basisProg_env_9 init_env)) (mlit "x") (ast.Fun (mlit "y") (ast.App ast.XorAw8Str_unsafe [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: UnsafeProg_env_5 = write «w8xor_str» Unsafe_w8xor_str_v UnsafeProg_env_4 -/
def UnsafeProg_env_5 : sem_env v :=
  write (mlit "w8xor_str") Unsafe_w8xor_str_v UnsafeProg_env_4
/- HOL4: vsub_v =
  Closure (merge_env UnsafeProg_env_5 (merge_env basisProg_env_9 init_env)) «v2»
    (Fun «v1» (App Vsub_unsafe [Var (Short «v2»); Var (Short «v1»)])) -/
def vsub_v : v :=
  Closure (merge_env UnsafeProg_env_5 (merge_env basisProg_env_9 init_env)) (mlit "v2") (ast.Fun (mlit "v1") (ast.App ast.Vsub_unsafe [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))
/- HOL4: UnsafeProg_env_6 = write «vsub» vsub_v UnsafeProg_env_5 -/
def UnsafeProg_env_6 : sem_env v :=
  write (mlit "vsub") vsub_v UnsafeProg_env_5
/- HOL4: unsafe_strsub_v =
  Closure (merge_env UnsafeProg_env_6 (merge_env basisProg_env_9 init_env)) «v2»
    (Fun «v1» (App Strsub_unsafe [Var (Short «v2»); Var (Short «v1»)])) -/
def unsafe_strsub_v : v :=
  Closure (merge_env UnsafeProg_env_6 (merge_env basisProg_env_9 init_env)) (mlit "v2") (ast.Fun (mlit "v1") (ast.App ast.Strsub_unsafe [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))
/- HOL4: UnsafeProg_env_7 = write «strsub» unsafe_strsub_v UnsafeProg_env_6 -/
def UnsafeProg_env_7 : sem_env v :=
  write (mlit "strsub") unsafe_strsub_v UnsafeProg_env_6
/- HOL4: Unsafe_plus_v =
  Closure (merge_env empty_env (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y» (App (UnsafeIndexArith Add) [Var (Short «x»); Var (Short «y»)])) -/
def Unsafe_plus_v : v :=
  Closure (merge_env empty_env (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.App (ast.UnsafeIndexArith ast.Add) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: UnsafeProg_env_8 = write «+» Unsafe_plus_v empty_env -/
def UnsafeProg_env_8 : sem_env v :=
  write (mlit "+") Unsafe_plus_v empty_env
/- HOL4: Unsafe_minus_v =
  Closure (merge_env UnsafeProg_env_8 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y» (App (UnsafeIndexArith Sub) [Var (Short «x»); Var (Short «y»)])) -/
def Unsafe_minus_v : v :=
  Closure (merge_env UnsafeProg_env_8 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.App (ast.UnsafeIndexArith ast.Sub) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: UnsafeProg_env_9 = write «-» Unsafe_minus_v UnsafeProg_env_8 -/
def UnsafeProg_env_9 : sem_env v :=
  write (mlit "-") Unsafe_minus_v UnsafeProg_env_8
/- HOL4: Unsafe_times_v =
  Closure (merge_env UnsafeProg_env_9 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y» (App (UnsafeIndexArith Mul) [Var (Short «x»); Var (Short «y»)])) -/
def Unsafe_times_v : v :=
  Closure (merge_env UnsafeProg_env_9 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.App (ast.UnsafeIndexArith ast.Mul) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: UnsafeProg_env_10 = write «*» Unsafe_times_v UnsafeProg_env_9 -/
def UnsafeProg_env_10 : sem_env v :=
  write (mlit "*") Unsafe_times_v UnsafeProg_env_9
/- HOL4: Unsafe_div_v =
  Closure (merge_env UnsafeProg_env_10 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y» (App (UnsafeIndexArith (Div RoundDown)) [Var (Short «x»); Var (Short «y»)])) -/
def Unsafe_div_v : v :=
  Closure (merge_env UnsafeProg_env_10 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.App (ast.UnsafeIndexArith (ast.Div ast.RoundDown)) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: UnsafeProg_env_11 = write «div» Unsafe_div_v UnsafeProg_env_10 -/
def UnsafeProg_env_11 : sem_env v :=
  write (mlit "div") Unsafe_div_v UnsafeProg_env_10
/- HOL4: Unsafe_mod_v =
  Closure (merge_env UnsafeProg_env_11 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y» (App (UnsafeIndexArith (Mod RoundDown)) [Var (Short «x»); Var (Short «y»)])) -/
def Unsafe_mod_v : v :=
  Closure (merge_env UnsafeProg_env_11 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.App (ast.UnsafeIndexArith (ast.Mod ast.RoundDown)) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: UnsafeProg_env_12 = write «mod» Unsafe_mod_v UnsafeProg_env_11 -/
def UnsafeProg_env_12 : sem_env v :=
  write (mlit "mod") Unsafe_mod_v UnsafeProg_env_11
/- HOL4: Unsafe_lt_v =
  Closure (merge_env UnsafeProg_env_12 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y» (App (UnsafeIndexTest (Compare Lt)) [Var (Short «x»); Var (Short «y»)])) -/
def Unsafe_lt_v : v :=
  Closure (merge_env UnsafeProg_env_12 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.App (ast.UnsafeIndexTest (ast.Compare ast.Lt)) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: UnsafeProg_env_13 = write «<» Unsafe_lt_v UnsafeProg_env_12 -/
def UnsafeProg_env_13 : sem_env v :=
  write (mlit "<") Unsafe_lt_v UnsafeProg_env_12
/- HOL4: Unsafe_le_v =
  Closure (merge_env UnsafeProg_env_13 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y» (App (UnsafeIndexTest (Compare Leq)) [Var (Short «x»); Var (Short «y»)])) -/
def Unsafe_le_v : v :=
  Closure (merge_env UnsafeProg_env_13 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.App (ast.UnsafeIndexTest (ast.Compare ast.Leq)) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: UnsafeProg_env_14 = write «<=» Unsafe_le_v UnsafeProg_env_13 -/
def UnsafeProg_env_14 : sem_env v :=
  write (mlit "<=") Unsafe_le_v UnsafeProg_env_13
/- HOL4: Unsafe_gt_v =
  Closure (merge_env UnsafeProg_env_14 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y» (App (UnsafeIndexTest (Compare Gt)) [Var (Short «x»); Var (Short «y»)])) -/
def Unsafe_gt_v : v :=
  Closure (merge_env UnsafeProg_env_14 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.App (ast.UnsafeIndexTest (ast.Compare ast.Gt)) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: UnsafeProg_env_15 = write «>» Unsafe_gt_v UnsafeProg_env_14 -/
def UnsafeProg_env_15 : sem_env v :=
  write (mlit ">") Unsafe_gt_v UnsafeProg_env_14
/- HOL4: Unsafe_ge_v =
  Closure (merge_env UnsafeProg_env_15 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y» (App (UnsafeIndexTest (Compare Geq)) [Var (Short «x»); Var (Short «y»)])) -/
def Unsafe_ge_v : v :=
  Closure (merge_env UnsafeProg_env_15 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.App (ast.UnsafeIndexTest (ast.Compare ast.Geq)) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: UnsafeProg_env_16 = write «>=» Unsafe_ge_v UnsafeProg_env_15 -/
def UnsafeProg_env_16 : sem_env v :=
  write (mlit ">=") Unsafe_ge_v UnsafeProg_env_15
/- HOL4: Unsafe_eq_v =
  Closure (merge_env UnsafeProg_env_16 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y» (App (UnsafeIndexTest Equal) [Var (Short «x»); Var (Short «y»)])) -/
def Unsafe_eq_v : v :=
  Closure (merge_env UnsafeProg_env_16 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.App (ast.UnsafeIndexTest ast.Equal) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: UnsafeProg_env_17 = write «=» Unsafe_eq_v UnsafeProg_env_16 -/
def UnsafeProg_env_17 : sem_env v :=
  write (mlit "=") Unsafe_eq_v UnsafeProg_env_16
/- HOL4: Unsafe_addWitness_v =
  Closure (merge_env UnsafeProg_env_17 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y» (Fun «witness» (App (UnsafeIndexArith Add) [Var (Short «x»); Var (Short «y»); Var (Short «witness»)]))) -/
def Unsafe_addWitness_v : v :=
  Closure (merge_env UnsafeProg_env_17 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "witness") (ast.App (ast.UnsafeIndexArith ast.Add) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "witness"))])))
/- HOL4: UnsafeProg_env_18 = write «addWitness» Unsafe_addWitness_v UnsafeProg_env_17 -/
def UnsafeProg_env_18 : sem_env v :=
  write (mlit "addWitness") Unsafe_addWitness_v UnsafeProg_env_17
/- HOL4: Unsafe_subWitness_v =
  Closure (merge_env UnsafeProg_env_18 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y» (Fun «witness» (App (UnsafeIndexArith Sub) [Var (Short «x»); Var (Short «y»); Var (Short «witness»)]))) -/
def Unsafe_subWitness_v : v :=
  Closure (merge_env UnsafeProg_env_18 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "witness") (ast.App (ast.UnsafeIndexArith ast.Sub) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "witness"))])))
/- HOL4: UnsafeProg_env_19 = write «subWitness» Unsafe_subWitness_v UnsafeProg_env_18 -/
def UnsafeProg_env_19 : sem_env v :=
  write (mlit "subWitness") Unsafe_subWitness_v UnsafeProg_env_18
/- HOL4: Unsafe_mulWitness_v =
  Closure (merge_env UnsafeProg_env_19 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y» (Fun «witness» (App (UnsafeIndexArith Mul) [Var (Short «x»); Var (Short «y»); Var (Short «witness»)]))) -/
def Unsafe_mulWitness_v : v :=
  Closure (merge_env UnsafeProg_env_19 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "witness") (ast.App (ast.UnsafeIndexArith ast.Mul) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "witness"))])))
/- HOL4: UnsafeProg_env_20 = write «mulWitness» Unsafe_mulWitness_v UnsafeProg_env_19 -/
def UnsafeProg_env_20 : sem_env v :=
  write (mlit "mulWitness") Unsafe_mulWitness_v UnsafeProg_env_19
/- HOL4: Unsafe_divWitness_v =
  Closure (merge_env UnsafeProg_env_20 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y»
       (Fun «witness» (App (UnsafeIndexArith (Div RoundDown)) [Var (Short «x»); Var (Short «y»); Var (Short «witness»)]))) -/
def Unsafe_divWitness_v : v :=
  Closure (merge_env UnsafeProg_env_20 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "witness") (ast.App (ast.UnsafeIndexArith (ast.Div ast.RoundDown)) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "witness"))])))
/- HOL4: UnsafeProg_env_21 = write «divWitness» Unsafe_divWitness_v UnsafeProg_env_20 -/
def UnsafeProg_env_21 : sem_env v :=
  write (mlit "divWitness") Unsafe_divWitness_v UnsafeProg_env_20
/- HOL4: Unsafe_modWitness_v =
  Closure (merge_env UnsafeProg_env_21 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y»
       (Fun «witness» (App (UnsafeIndexArith (Mod RoundDown)) [Var (Short «x»); Var (Short «y»); Var (Short «witness»)]))) -/
def Unsafe_modWitness_v : v :=
  Closure (merge_env UnsafeProg_env_21 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "witness") (ast.App (ast.UnsafeIndexArith (ast.Mod ast.RoundDown)) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "witness"))])))
/- HOL4: UnsafeProg_env_22 = write «modWitness» Unsafe_modWitness_v UnsafeProg_env_21 -/
def UnsafeProg_env_22 : sem_env v :=
  write (mlit "modWitness") Unsafe_modWitness_v UnsafeProg_env_21
/- HOL4: Unsafe_ltWitness_v =
  Closure (merge_env UnsafeProg_env_22 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y»
       (Fun «witness» (App (UnsafeIndexTest (Compare Lt)) [Var (Short «x»); Var (Short «y»); Var (Short «witness»)]))) -/
def Unsafe_ltWitness_v : v :=
  Closure (merge_env UnsafeProg_env_22 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "witness") (ast.App (ast.UnsafeIndexTest (ast.Compare ast.Lt)) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "witness"))])))
/- HOL4: UnsafeProg_env_23 = write «ltWitness» Unsafe_ltWitness_v UnsafeProg_env_22 -/
def UnsafeProg_env_23 : sem_env v :=
  write (mlit "ltWitness") Unsafe_ltWitness_v UnsafeProg_env_22
/- HOL4: Unsafe_leWitness_v =
  Closure (merge_env UnsafeProg_env_23 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y»
       (Fun «witness» (App (UnsafeIndexTest (Compare Leq)) [Var (Short «x»); Var (Short «y»); Var (Short «witness»)]))) -/
def Unsafe_leWitness_v : v :=
  Closure (merge_env UnsafeProg_env_23 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "witness") (ast.App (ast.UnsafeIndexTest (ast.Compare ast.Leq)) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "witness"))])))
/- HOL4: UnsafeProg_env_24 = write «leWitness» Unsafe_leWitness_v UnsafeProg_env_23 -/
def UnsafeProg_env_24 : sem_env v :=
  write (mlit "leWitness") Unsafe_leWitness_v UnsafeProg_env_23
/- HOL4: Unsafe_gtWitness_v =
  Closure (merge_env UnsafeProg_env_24 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y»
       (Fun «witness» (App (UnsafeIndexTest (Compare Gt)) [Var (Short «x»); Var (Short «y»); Var (Short «witness»)]))) -/
def Unsafe_gtWitness_v : v :=
  Closure (merge_env UnsafeProg_env_24 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "witness") (ast.App (ast.UnsafeIndexTest (ast.Compare ast.Gt)) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "witness"))])))
/- HOL4: UnsafeProg_env_25 = write «gtWitness» Unsafe_gtWitness_v UnsafeProg_env_24 -/
def UnsafeProg_env_25 : sem_env v :=
  write (mlit "gtWitness") Unsafe_gtWitness_v UnsafeProg_env_24
/- HOL4: Unsafe_geWitness_v =
  Closure (merge_env UnsafeProg_env_25 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y»
       (Fun «witness» (App (UnsafeIndexTest (Compare Geq)) [Var (Short «x»); Var (Short «y»); Var (Short «witness»)]))) -/
def Unsafe_geWitness_v : v :=
  Closure (merge_env UnsafeProg_env_25 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "witness") (ast.App (ast.UnsafeIndexTest (ast.Compare ast.Geq)) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "witness"))])))
/- HOL4: UnsafeProg_env_26 = write «geWitness» Unsafe_geWitness_v UnsafeProg_env_25 -/
def UnsafeProg_env_26 : sem_env v :=
  write (mlit "geWitness") Unsafe_geWitness_v UnsafeProg_env_25
/- HOL4: Unsafe_eqWitness_v =
  Closure (merge_env UnsafeProg_env_26 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) «x»
    (Fun «y» (Fun «witness» (App (UnsafeIndexTest Equal) [Var (Short «x»); Var (Short «y»); Var (Short «witness»)]))) -/
def Unsafe_eqWitness_v : v :=
  Closure (merge_env UnsafeProg_env_26 (merge_env UnsafeProg_env_7 (merge_env basisProg_env_9 init_env))) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "witness") (ast.App (ast.UnsafeIndexTest ast.Equal) [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "witness"))])))
/- HOL4: UnsafeProg_env_27 = write «eqWitness» Unsafe_eqWitness_v UnsafeProg_env_26 -/
def UnsafeProg_env_27 : sem_env v :=
  write (mlit "eqWitness") Unsafe_eqWitness_v UnsafeProg_env_26
/- HOL4: UnsafeProg_env_28 = write_mod «Arith» UnsafeProg_env_27 UnsafeProg_env_7 -/
def UnsafeProg_env_28 : sem_env v :=
  write_mod (mlit "Arith") UnsafeProg_env_27 UnsafeProg_env_7
/- HOL4: UnsafeProg_env_29 = write_mod «Unsafe» UnsafeProg_env_28 basisProg_env_9 -/
def UnsafeProg_env_29 : sem_env v :=
  write_mod (mlit "Unsafe") UnsafeProg_env_28 basisProg_env_9

private structure TemporaryCode where
  temp_vsub_code : ast.exp
  temp_unsafe_strsub_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: UnsafeProg$@temp____vsub_code____ : exp -/
def temp_vsub_code : ast.exp := temporaryCode.temp_vsub_code
/- HOL4: UnsafeProg$@temp____unsafe_strsub_code____ : exp -/
def temp_unsafe_strsub_code : ast.exp := temporaryCode.temp_unsafe_strsub_code

/- HOL4: PRECONDITION (v1 < length v2) ⇒ (Eq (VECTOR_TYPE a) v2 ⟶ Eq NUM v1 ⟶ a) vsub vsub_v -/
theorem vsub_v_thm [Nonempty α] (a : α → v → Prop) (v1 : Nat) (v2 : regexp_compiler.vector α) :
    PRECONDITION (v1 < regexp_compiler.length v2) →
    Arrow (ml_translator.Eq (VECTOR_TYPE a) v2) (Arrow (ml_translator.Eq NUM v1) a) vsub vsub_v := by
  intro h
  unfold vsub_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro u _ ⟨rfl,hu⟩
  apply Eval_Fun
  rintro v _ ⟨rfl,hv⟩
  apply Eval_sub_unsafe _ _ _ a _ _ _ _ h
  · exact Eval_Var_Short _ _ hu _ _ (by unfold write; dsimp only; cases (merge_env UnsafeProg_env_5 (merge_env basisProg_env_9 init_env)).v; simp +decide [nsLookup, nsBind, ALOOKUP,mlit])
  · exact Eval_Var_Short _ _ hv _ _ (by unfold write; dsimp only; cases (merge_env UnsafeProg_env_5 (merge_env basisProg_env_9 init_env)).v; simp +decide [nsLookup, nsBind, ALOOKUP,mlit])

/- HOL4: PRECONDITION (v1 < strlen v2) ⇒ (Eq STRING_TYPE v2 ⟶ Eq NUM v1 ⟶ CHAR) unsafe_strsub unsafe_strsub_v -/
theorem unsafe_strsub_v_thm (v1 : Nat) (v2 : mlstring) :
    PRECONDITION (v1 < strlen v2) →
    Arrow (ml_translator.Eq STRING_TYPE v2) (Arrow (ml_translator.Eq NUM v1) CHAR)
      unsafe_strsub unsafe_strsub_v := by
  intro h
  unfold unsafe_strsub_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  rintro u _ ⟨rfl,hu⟩
  apply Eval_Fun
  rintro v _ ⟨rfl,hv⟩
  apply Eval_strsub_unsafe _ _ _ _ _ _ _ h
  · exact Eval_Var_Short _ _ hu _ _ (by unfold write; dsimp only; cases (merge_env UnsafeProg_env_6 (merge_env basisProg_env_9 init_env)).v; simp +decide [nsLookup, nsBind, ALOOKUP,mlit])
  · exact Eval_Var_Short _ _ hv _ _ (by unfold write; dsimp only; cases (merge_env UnsafeProg_env_6 (merge_env basisProg_env_9 init_env)).v; simp +decide [nsLookup, nsBind, ALOOKUP,mlit])

end UnsafeProg

