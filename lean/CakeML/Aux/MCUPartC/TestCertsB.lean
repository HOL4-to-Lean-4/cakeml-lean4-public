/-
  Auxiliary (part C of the saved certificates): the functions `r5`, `r6`, `r13` and `r14` of `test_run`,
  which read the reference, and the recursive ones `r8`, `r9` and `r11`.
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

/-- the body of the local function `f5` in the current environment -/
macro "f5_body" h:term : tactic => `(tactic|
  exact rdClos fun w1 k1 => rdFun fun w2 k2 => rdLet (rdGet (by lk)) fun w3 k3 =>
    rdPure (apE (apE (varE (by lk) (c_test_run_el_v _ _ _ $h)) (numAdd (varE (by lk) k2) (varE (by lk) k3)))
      (varE (by lk) k1)))

theorem c_test_run_r5_v [Nonempty α] (a : α → v → Prop) (l : List α) (n : Nat) (s : state_refs)
    (h : PRECONDITION (test_run.r5_side l n s)) :
    Ap (LIST_TYPE a l) (Ap (NUM n) (Ap (STATE_REFS_TYPE s)
      (test_run.EXC_TYPE a STATE_EXN_TYPE (test_run.r5 l n s)))) test_run.r5_v := by
  have hs : PRECONDITION (test_run.el_side (n + s.the_num) l) := h
  refine clE fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
  refine refE (readS (by lk) (by lk) h3) fun loc => ?_
  refine runS (y := EL (n + s.the_num) l) rfl ?_
  refine rdLet (P := RAp NUM loc s.the_num (LIST_TYPE a l) (RAp NUM loc s.the_num (NUM n) (a (EL (n + s.the_num) l))))
    (rdPure (funV (by f5_body hs))) fun f hf => ?_
  exact rdSucc (by lk) (rdApp (rdApp (rdPure (varE (by lk) hf)) (rdPure (varE (by lk) h1))) (rdPure (varE (by lk) h2)))

theorem c_test_run_r6_v [Nonempty α] (a : α → v → Prop) (l : List α) (n : Nat) (s : state_refs)
    (h : PRECONDITION (test_run.r6_side l n s)) :
    Ap (LIST_TYPE a l) (Ap (NUM n) (Ap (STATE_REFS_TYPE s)
      (test_run.EXC_TYPE a STATE_EXN_TYPE (test_run.r6 l n s)))) test_run.r6_v := by
  have hs : PRECONDITION (test_run.el_side (n + s.the_num) l) := h
  refine clE fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
  refine refE (readS (by lk) (by lk) h3) fun loc => ?_
  refine runS (y := EL (n + s.the_num) l) rfl ?_
  refine rdLet (P := RAp NUM loc s.the_num (LIST_TYPE a l) (RAp NUM loc s.the_num (NUM n) (a (EL (n + s.the_num) l))))
    (rdPure (funV (by f5_body hs))) fun f hf => ?_
  refine rdLet (P := RAp NUM loc s.the_num (LIST_TYPE a l) (RAp NUM loc s.the_num (NUM n) (a (EL (n + s.the_num) l))))
    (rdFun fun w1 k1 => rdFun fun w2 k2 =>
      rdApp (rdApp (rdPure (varE (by lk) hf)) (rdPure (varE (by lk) k1))) (rdPure (varE (by lk) k2))) fun g hg => ?_
  exact rdSucc (by lk) (rdApp (rdApp (rdPure (varE (by lk) hg)) (rdPure (varE (by lk) h1))) (rdPure (varE (by lk) h2)))

theorem c_test_run_r13_v [Nonempty α] [Nonempty γ] (a : α → v → Prop) (c : γ → v → Prop) (l : List γ) (i : Nat)
    (m : List α) (j : Nat) (s : state_refs) (h : PRECONDITION (test_run.r13_side l i m j s)) :
    Ap (LIST_TYPE c l) (Ap (NUM i) (Ap (LIST_TYPE a m) (Ap (NUM j) (Ap (STATE_REFS_TYPE s)
      (test_run.EXC_TYPE a STATE_EXN_TYPE (test_run.r13 l i m j s)))))) test_run.r13_v := by
  have hs : PRECONDITION (test_run.el_side (i + s.the_num) l) := h.1
  have ht : PRECONDITION (test_run.el_side (j + s.the_num) m) := h.2
  refine clE fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => funE fun u4 h4 => funE fun u5 h5 => ?_
  refine refE (readS (by lk) (by lk) h5) fun loc => ?_
  refine runS (y := EL (j + s.the_num) m) rfl ?_
  refine rdLet (P := fun f =>
      RAp NUM loc s.the_num (LIST_TYPE c l) (RAp NUM loc s.the_num (NUM i) (c (EL (i + s.the_num) l))) f ∧
      RAp NUM loc s.the_num (LIST_TYPE a m) (RAp NUM loc s.the_num (NUM j) (a (EL (j + s.the_num) m))) f)
    (rdPure (funV ⟨by f5_body hs,by f5_body ht⟩)) fun f hf => ?_
  refine rdLet (P := RAp NUM loc s.the_num (LIST_TYPE c l) (RAp NUM loc s.the_num (NUM i)
      (RAp NUM loc s.the_num (LIST_TYPE a m) (RAp NUM loc s.the_num (NUM j) (a (EL (j + s.the_num) m))))))
    (rdFun fun w1 k1 => rdFun fun w2 k2 => rdFun fun w3 k3 => rdFun fun w4 k4 =>
      rdLet (rdApp (rdApp (rdPure (varE (by lk) hf.1)) (rdPure (varE (by lk) k1))) (rdPure (varE (by lk) k2)))
        fun w5 _ => rdApp (rdApp (rdPure (varE (by lk) hf.2)) (rdPure (varE (by lk) k3)))
          (rdPure (varE (by lk) k4))) fun g hg => ?_
  exact rdSucc (by lk) (rdApp (rdApp (rdApp (rdApp (rdPure (varE (by lk) hg)) (rdPure (varE (by lk) h1)))
    (rdPure (varE (by lk) h2))) (rdPure (varE (by lk) h3))) (rdPure (varE (by lk) h4)))

theorem c_test_run_r14_v [Nonempty α] (a : α → v → Prop) (l : List α) (n : Nat)
    (h : PRECONDITION (test_run.r14_side l n)) :
    Ap (LIST_TYPE a l) (Ap (NUM n) (test_run.EXC_TYPE a STATE_EXN_TYPE (test_run.r14 l n))) test_run.r14_v := by
  have hs : PRECONDITION (test_run.el_side (n + 0) l) := h
  refine clE fun u1 h1 => funE fun u2 h2 => ?_
  refine refE (T := NUM) (x := 0) (litN rfl) fun loc => ?_
  refine runS (y := EL (n + 0) l) rfl ?_
  refine rdLet (P := RAp NUM loc 0 (LIST_TYPE a l) (RAp NUM loc 0 (NUM n) (a (EL (n + 0) l))))
    (rdPure (funV (by f5_body hs))) fun f hf => ?_
  exact rdSucc (by lk) (rdApp (rdApp (rdPure (varE (by lk) hf)) (rdPure (varE (by lk) h1))) (rdPure (varE (by lk) h2)))

/-- the number computed by `f8`, `f9` and `f11` -/
def count (n : Nat) : List α → Nat
  | [] => n
  | _::xs => 1 + count n xs

theorem run8 (l : List α) (n : Nat) (s : β) : (test_run.f8 l n : M β Nat γ) s = (M_success (count n l),s) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [test_run.f8, st_ex_bind, ih]; rfl

theorem run9 (l : List α) (n : List Nat) (s : β) :
    (test_run.f9 l n : M β Nat γ) s = (M_success (count (HD n) l),s) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [test_run.f9, st_ex_bind, ih]; rfl

theorem run11 (l : List α) (s : β) : (test_run.f11 l : M β Nat γ) s = (M_success (count 0 l),s) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [test_run.f11, st_ex_bind, ih]; rfl

theorem c_test_run_r8_v (b : β → v → Prop) :
    Arrow (LIST_TYPE b) (Arrow NUM (Arrow STATE_REFS_TYPE (test_run.EXC_TYPE NUM STATE_EXN_TYPE)))
      test_run.r8 test_run.r8_v := by
  refine clA fun l u1 h1 => funA fun n u2 h2 => funA fun s u3 h3 => ?_
  refine refE (readS (by lk) (by lk) h3) fun loc => ?_
  refine runS (y := count n l) (by rw [test_run.r8, run, run8]) ?_
  refine rdLetrec rfl (rdSucc (by lk) (rdPure (apE (apE (P := LIST_TYPE b l) (varE (by lk) ?_) (varE (by lk) h1))
    (varE (by lk) h2))))
  clear h1
  induction l with
  | nil =>
    refine recE rfl rfl ?_
    rintro _ rfl
    refine funE fun w hw => ?_
    refine matV (by lk) (by lk) ?_
    exact varE (by lk) hw
  | cons x xs ih =>
    refine recE rfl rfl ?_
    rintro _ ⟨w1,w2,rfl,k1,k2⟩
    refine funE fun w hw => ?_
    refine matV (by lk) (by lk) ?_
    refine letE (apE (apE (varE (by lk) ih) (varE (by lk) k2)) (varE (by lk) hw)) fun w3 k3 => ?_
    exact numAdd (litN rfl) (varE (by lk) k3)

theorem c_test_run_r9_v (b : β → v → Prop) (l : List β) (n : List Nat) (s : state_refs)
    (h : PRECONDITION (test_run.r9_side l n s)) :
    Ap (LIST_TYPE b l) (Ap (LIST_TYPE NUM n) (Ap (STATE_REFS_TYPE s)
      (test_run.EXC_TYPE NUM STATE_EXN_TYPE (test_run.r9 l n s)))) test_run.r9_v := by
  have hs : PRECONDITION (test_run.hd_side n) := h
  clear h
  refine clE fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
  refine refE (readS (by lk) (by lk) h3) fun loc => ?_
  refine runS (y := count (HD n) l) (by rw [test_run.r9, run, run9]) ?_
  refine rdLetrec rfl (rdSucc (by lk) (rdPure (apE (apE (P := LIST_TYPE b l) (varE (by lk) ?_) (varE (by lk) h1))
    (varE (by lk) h2))))
  clear h1
  induction l with
  | nil =>
    refine recE rfl rfl ?_
    rintro _ rfl
    refine funE fun w hw => ?_
    refine matV (by lk) (by lk) ?_
    exact apE (varE (by lk) (c_test_run_hd_v NUM n hs)) (varE (by lk) hw)
  | cons x xs ih =>
    refine recE rfl rfl ?_
    rintro _ ⟨w1,w2,rfl,k1,k2⟩
    refine funE fun w hw => ?_
    refine matV (by lk) (by lk) ?_
    refine letE (apE (apE (varE (by lk) ih) (varE (by lk) k2)) (varE (by lk) hw)) fun w3 k3 => ?_
    exact numAdd (litN rfl) (varE (by lk) k3)

theorem c_test_run_r11_v (b : β → v → Prop) (l : List β) (s : state_refs) :
    Ap (LIST_TYPE b l) (Ap (STATE_REFS_TYPE s) (test_run.EXC_TYPE NUM STATE_EXN_TYPE (test_run.r11 l s)))
      test_run.r11_v := by
  refine clE fun u1 h1 => funE fun u2 h2 => ?_
  refine refE (readS (by lk) (by lk) h2) fun loc => ?_
  refine runS (y := count 0 l) (by rw [test_run.r11, run, run11]) ?_
  refine rdLetrec rfl (rdSucc (by lk) (rdPure (apE (P := LIST_TYPE b l) (varE (by lk) ?_) (varE (by lk) h1))))
  clear h1
  induction l with
  | nil =>
    refine recE rfl rfl ?_
    rintro _ rfl
    refine matV (by lk) (by lk) ?_
    exact litN rfl
  | cons x xs ih =>
    refine recE rfl rfl ?_
    rintro _ ⟨w1,w2,rfl,k1,k2⟩
    refine matV (by lk) (by lk) ?_
    refine letE (apE (varE (by lk) ih) (varE (by lk) k2)) fun w3 k3 => ?_
    exact numAdd (litN rfl) (varE (by lk) k3)

end Aux.MCUPartC
