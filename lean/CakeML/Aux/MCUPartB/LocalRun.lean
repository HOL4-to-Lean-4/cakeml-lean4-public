/-
  Auxiliary (part B of the saved certificates): the functions `run_testN` and `crun_testN` of the example with a local state.
-/
import CakeML.Aux.MCUPartB.LocalCerts

noncomputable section
open Classical
namespace Aux.MCUPartB
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» ml_monadBase ml_prog
open ml_monad_translatorBase array_local_stateProg
open ml_monad_translator
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! certificates of the test functions, for every environment that has the names -/

local macro "tst1" : term => `(clM fun _ _ _ h => bindM (refGet at0 (look rfl)) fun _ _ hw =>
  retM (numAdd (varE rfl h) (varE rfl hw)))

local macro "tst2" : term => `(clM fun _ _ _ h =>
  letRetM (fun _ => rfl) (rSub at2 rfl (lookC rfl) (look rfl) (varE rfl h)))

local macro "tst3" : term => `(clM fun _ _ _ h =>
  letRetM (fun _ => rfl) (fSub at6 rfl (lookC rfl) (look rfl) (varE rfl h)))

local macro "tst4" : term => `(clM2 fun _ _ _ _ _ h1 h2 =>
  rUpd at2 rfl (fun _ _ => rfl) (fun _ _ => rfl) (lookC rfl) (look rfl) (varE rfl h1) (varE rfl h2))

local macro "tst5" : term => `(clM2 fun _ _ _ _ _ h1 h2 =>
  fUpd at6 rfl (fun _ _ => rfl) (fun _ _ => rfl) (lookC rfl) (look rfl) (varE rfl h1) (varE rfl h2))

local macro "tst6" : term => `(clM2 fun _ _ _ _ _ h1 h2 =>
  rAlloc (get := state_refs.rarray1) (set := fun x (s : state_refs) => {s with rarray1 := x}) at2
    (fun _ _ => rfl) (fun _ _ => rfl) (look rfl) (varE rfl h1) (varE rfl h2))

local macro "tst7" : term => `(clM fun _ _ _ h =>
  bindM (bSub at8 rfl (lookC rfl) (look rfl) (varE rfl h)) fun _ _ hw =>
    seqM (bUpd at8 rfl (fun _ _ => rfl) (fun _ _ => rfl) (lookC rfl) (look rfl) (varE rfl h)
      (add8E (varE rfl hw) (lit8 _))) fun _ => bLen at8 (look rfl))

local macro "tst8" : term => `(clM fun _ _ _ h =>
  seqM (rbAlloc at4 (fun _ _ => rfl) (fun _ _ => rfl) (look rfl) (varE rfl h) (lit8 _)) fun _ =>
    bindM (rbSub at4 rfl (lookC rfl) (look rfl) (litNum 0 (by decide))) fun _ _ hw =>
    seqM (rbUpd at4 rfl (fun _ _ => rfl) (fun _ _ => rfl) (lookC rfl) (look rfl) (litNum 0 (by decide))
      (add8E (varE rfl hw) (lit8 _))) fun _ => rbLen at4 (look rfl))

local macro "tst9" : term => `(clM fun _ _ _ h =>
  bindM (bitSub at9 rfl (lookC rfl) (look rfl) (varE rfl h)) fun _ _ hw =>
    seqM (bitUpd at9 rfl (fun _ _ => rfl) (fun _ _ => rfl) (lookC rfl) (look rfl) (varE rfl h)
      (notE (varE rfl hw))) fun _ => bitLen at9 (look rfl))

local macro "tst10" : term => `(clM fun _ _ _ h =>
  seqM (rbitAlloc at5 (fun _ _ => rfl) (fun _ _ => rfl) (look rfl) (varE rfl h)) fun _ =>
    bindM (rbitSub at5 rfl (lookC rfl) (look rfl) (litNum 0 (by decide))) fun _ _ hw =>
    seqM (rbitUpd at5 rfl (fun _ _ => rfl) (fun _ _ => rfl) (lookC rfl) (look rfl) (litNum 0 (by decide))
      (notE (varE rfl hw))) fun _ => rbitLen at5 (look rfl))

/-- `crun_testN` with one argument -/
local macro "crun1" t:term : term => `(clA fun _ _ hu => crunAlloc noFfi fun _ _ _ _ _ _ _ _ _ _ =>
  runBody rfl rfl (apM rfl $t (varE rfl hu)))

/-- `crun_testN` with two arguments -/
local macro "crun2" t:term : term => `(clA fun _ _ hu => funA fun _ _ hw => crunAlloc noFfi fun _ _ _ _ _ _ _ _ _ _ =>
  runBody rfl rfl (apM2 rfl $t (varE rfl hu) (varE rfl hw)))

/-- `run_testN` with one argument and the state -/
local macro "run1" t:term : term => `(fun hp => eqArr2 (clE fun _ hu => funE fun _ hs =>
  runAlloc noFfi hp rfl rfl rfl rfl rfl rfl rfl rfl hs fun _ _ _ _ _ _ _ _ _ _ =>
    runBody rfl rfl (apM rfl $t (varE rfl hu))))

/-- `run_testN` with two arguments and the state -/
local macro "run2" t:term : term => `(fun hp => eqArr3 (clE fun _ hu => funE fun _ hw => funE fun _ hs =>
  runAlloc noFfi hp rfl rfl rfl rfl rfl rfl rfl rfl hs fun _ _ _ _ _ _ _ _ _ _ =>
    runBody rfl rfl (apM2 rfl $t (varE rfl hu) (varE rfl hw))))

theorem lCrun1 : Arrow NUM (EXC_TYPE NUM STATE_EXN_TYPE) crun_test1 crun_test1_v := crun1 tst1
theorem lCrun2 : Arrow NUM (EXC_TYPE NUM STATE_EXN_TYPE) crun_test2 crun_test2_v := crun1 tst2
theorem lCrun3 : Arrow NUM (EXC_TYPE NUM STATE_EXN_TYPE) crun_test3 crun_test3_v := crun1 tst3
theorem lCrun4 : Arrow NUM (Arrow NUM (EXC_TYPE UNIT_TYPE STATE_EXN_TYPE)) crun_test4 crun_test4_v := crun2 tst4
theorem lCrun5 : Arrow NUM (Arrow NUM (EXC_TYPE UNIT_TYPE STATE_EXN_TYPE)) crun_test5 crun_test5_v := crun2 tst5
theorem lCrun6 : Arrow NUM (Arrow NUM (EXC_TYPE UNIT_TYPE STATE_EXN_TYPE)) crun_test6 crun_test6_v := crun2 tst6
theorem lCrun7 : Arrow NUM (EXC_TYPE NUM STATE_EXN_TYPE) crun_test7 crun_test7_v := crun1 tst7
theorem lCrun8 : Arrow NUM (EXC_TYPE NUM STATE_EXN_TYPE) crun_test8 crun_test8_v := crun1 tst8
theorem lCrun9 : Arrow NUM (EXC_TYPE NUM STATE_EXN_TYPE) crun_test9 crun_test9_v := crun1 tst9
theorem lCrun10 : Arrow NUM (EXC_TYPE NUM STATE_EXN_TYPE) crun_test10 crun_test10_v := crun1 tst10

section
variable {n x : Nat} {s : init_state}
local notation "Eq1" => Arrow (ml_translator.Eq NUM n) (Arrow (ml_translator.Eq INIT_STATE_TYPE s)
  (EXC_TYPE NUM STATE_EXN_TYPE))
local notation "Eq2" => Arrow (ml_translator.Eq NUM n) (Arrow (ml_translator.Eq NUM x)
  (Arrow (ml_translator.Eq INIT_STATE_TYPE s) (EXC_TYPE UNIT_TYPE STATE_EXN_TYPE)))

theorem lRun1 : PRECONDITION (run_test1_side n s) → Eq1 run_test1 run_test1_v := run1 tst1
theorem lRun2 : PRECONDITION (run_test2_side n s) → Eq1 run_test2 run_test2_v := run1 tst2
theorem lRun3 : PRECONDITION (run_test3_side n s) → Eq1 run_test3 run_test3_v := run1 tst3
theorem lRun4 : PRECONDITION (run_test4_side n x s) → Eq2 run_test4 run_test4_v := run2 tst4
theorem lRun5 : PRECONDITION (run_test5_side n x s) → Eq2 run_test5 run_test5_v := run2 tst5
theorem lRun6 : PRECONDITION (run_test6_side n x s) → Eq2 run_test6 run_test6_v := run2 tst6
theorem lRun7 : PRECONDITION (run_test7_side n s) → Eq1 run_test7 run_test7_v := run1 tst7
theorem lRun8 : PRECONDITION (run_test8_side n s) → Eq1 run_test8 run_test8_v := run1 tst8
theorem lRun9 : PRECONDITION (run_test9_side n s) → Eq1 run_test9 run_test9_v := run1 tst9
theorem lRun10 : PRECONDITION (run_test10_side n s) → Eq1 run_test10 run_test10_v := run1 tst10
end

end Aux.MCUPartB
end
