/-
  Auxiliary (part C of the saved certificates): the functions `r1` to `r4`, `r7`, `r10` and `r12` of `test_run`.
-/
import CakeML.Aux.MCUPartC.TestBase

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open cfHeapsBase set_sep ml_monadBase ml_monad_translatorBase ml_monad_translator
open _root_.Aux.M7PartE
open test_run (STATE_REFS_TYPE STATE_EXN_TYPE state_refs state_exn)
set_option maxRecDepth 8192

variable {α β γ : Type}

theorem c_test_run_r1_v :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow STATE_REFS_TYPE (test_run.EXC_TYPE NUM STATE_EXN_TYPE))))
      test_run.r1 test_run.r1_v := by
  refine clA fun x u1 h1 => funA fun y u2 h2 => funA fun z u3 h3 => funA fun s u4 h4 => ?_
  refine refE (readS (by lk) (by lk) h4) fun loc => ?_
  refine runS (y := x + y + z) rfl ?_
  refine rdLet (P := Ap (NUM x) (Ap (NUM y) (Ap (NUM z) (NUM (x + y + z)))))
    (rdPure (funE fun w1 k1 => funE fun w2 k2 => funE fun w3 k3 =>
      numAdd (numAdd (varE (by lk) k1) (varE (by lk) k2)) (varE (by lk) k3))) fun f hf => ?_
  exact rdSucc (by lk) (rdPure (apE (apE (apE (varE (by lk) hf) (varE (by lk) h1)) (varE (by lk) h2))
    (varE (by lk) h3)))

theorem c_test_run_r2_v (x : List Nat) (y z : Nat) (s : state_refs) (h : PRECONDITION (test_run.r2_side x y z s)) :
    Ap (LIST_TYPE NUM x) (Ap (NUM y) (Ap (NUM z) (Ap (STATE_REFS_TYPE s)
      (test_run.EXC_TYPE NUM STATE_EXN_TYPE (test_run.r2 x y z s))))) test_run.r2_v := by
  have hs : PRECONDITION (test_run.hd_side x) := h
  refine clE fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => ?_
  refine refE (readS (by lk) (by lk) h4) fun loc => ?_
  refine runS (y := HD x + y + z) rfl ?_
  refine rdLet (P := Ap (LIST_TYPE NUM x) (Ap (NUM y) (Ap (NUM z) (NUM (HD x + y + z)))))
    (rdPure (funE fun w1 k1 => funE fun w2 k2 => funE fun w3 k3 =>
      numAdd (numAdd (apE (varE (by lk) (c_test_run_hd_v NUM x hs)) (varE (by lk) k1)) (varE (by lk) k2))
        (varE (by lk) k3))) fun f hf => ?_
  exact rdSucc (by lk) (rdPure (apE (apE (apE (varE (by lk) hf) (varE (by lk) h1)) (varE (by lk) h2))
    (varE (by lk) h3)))

theorem c_test_run_r3_v [Nonempty α] (a : α → v → Prop) (x : List α) (s : state_refs)
    (h : PRECONDITION (test_run.r3_side x s)) :
    Ap (LIST_TYPE a x) (Ap (STATE_REFS_TYPE s) (test_run.EXC_TYPE a STATE_EXN_TYPE (test_run.r3 x s)))
      test_run.r3_v := by
  have hs : PRECONDITION (test_run.hd_side x) := h
  refine clE fun u1 h1 => funE fun u2 h2 => ?_
  refine refE (readS (by lk) (by lk) h2) fun loc => ?_
  refine runS (y := HD x) rfl ?_
  refine rdLet (P := Ap (LIST_TYPE a x) (a (HD x)))
    (rdPure (funE fun w1 k1 => apE (varE (by lk) (c_test_run_hd_v a x hs)) (varE (by lk) k1))) fun f hf => ?_
  exact rdSucc (by lk) (rdPure (apE (varE (by lk) hf) (varE (by lk) h1)))

theorem c_test_run_r4_v (a : α → v → Prop) :
    Arrow a (Arrow STATE_REFS_TYPE (test_run.EXC_TYPE a STATE_EXN_TYPE)) test_run.r4 test_run.r4_v := by
  refine clA fun x u1 h1 => funA fun s u2 h2 => ?_
  refine refE (readS (by lk) (by lk) h2) fun loc => ?_
  refine runS (y := x) rfl ?_
  refine rdLet (P := Ap (a x) (a x))
    (rdPure (funE fun w1 k1 => letE (varE (by lk) k1) fun w2 k2 => varE (by lk) k2)) fun f hf => ?_
  exact rdSucc (by lk) (rdPure (apE (varE (by lk) hf) (varE (by lk) h1)))

theorem c_test_run_r7_v :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow STATE_REFS_TYPE (test_run.EXC_TYPE NUM STATE_EXN_TYPE))))
      test_run.r7 test_run.r7_v := by
  refine clA fun x u1 h1 => funA fun y u2 h2 => funA fun z u3 h3 => funA fun s u4 h4 => ?_
  refine refE (readS (by lk) (by lk) h4) fun loc => ?_
  refine runS (y := x + y + z) rfl ?_
  refine rdLet (P := Ap (NUM x) (Ap (NUM y) (Ap (NUM z) (NUM (x + y + z)))))
    (rdPure (funE fun w1 k1 => funE fun w2 k2 => funE fun w3 k3 =>
      numAdd (numAdd (varE (by lk) k1) (varE (by lk) k2)) (varE (by lk) k3))) fun f hf => ?_
  refine rdLet (P := Ap (NUM x) (Ap (NUM y) (Ap (NUM z) (NUM (x + y + z)))))
    (rdPure (funE fun w1 k1 => funE fun w2 k2 => funE fun w3 k3 =>
      apE (apE (apE (varE (by lk) hf) (varE (by lk) k1)) (varE (by lk) k2)) (varE (by lk) k3))) fun g hg => ?_
  exact rdSucc (by lk) (rdPure (apE (apE (apE (varE (by lk) hg) (varE (by lk) h1)) (varE (by lk) h2))
    (varE (by lk) h3)))

theorem c_test_run_r10_v (a : α → v → Prop) :
    Arrow a (Arrow STATE_REFS_TYPE (test_run.EXC_TYPE (LIST_TYPE CHAR) STATE_EXN_TYPE))
      test_run.r10 test_run.r10_v := by
  refine clA fun x u1 h1 => funA fun s u2 h2 => ?_
  refine refE (readS (by lk) (by lk) h2) fun loc => ?_
  refine runS (y := HOL.lit "fail") rfl ?_
  refine rdLet (P := RAp NUM loc s.the_num (a x) (LIST_TYPE CHAR (HOL.lit "fail")))
    (rdFun fun w1 k1 => rdCatch (P := LIST_TYPE CHAR (HOL.lit "fail")) (by lk)
      (congrE (T := LIST_TYPE CHAR) (consE (by lk) (charE _) (consE (by lk) (charE _) (consE (by lk) (charE _)
        (consE (by lk) (charE _) (nilE (by lk)))))) rfl)
      fun w2 k2 => rdPure (varE (by lk) k2)) fun f hf => ?_
  exact rdSucc (by lk) (rdApp (rdPure (varE (by lk) hf)) (rdPure (varE (by lk) h1)))

theorem c_test_run_r12_v (b : β → v → Prop) :
    Arrow b (Arrow STATE_REFS_TYPE (test_run.EXC_TYPE NUM STATE_EXN_TYPE)) test_run.r12 test_run.r12_v := by
  refine clA fun x u1 h1 => funA fun s u2 h2 => ?_
  refine refE (readS (by lk) (by lk) h2) fun loc => ?_
  refine runS (y := 1) rfl ?_
  refine rdLet (P := RAp NUM loc s.the_num (b x) (NUM 1))
    (rdFun fun w1 k1 => rdHandle (rdPure (litN rfl))) fun f hf => ?_
  exact rdSucc (by lk) (rdApp (rdPure (varE (by lk) hf)) (rdPure (varE (by lk) h1)))

end Aux.MCUPartC
