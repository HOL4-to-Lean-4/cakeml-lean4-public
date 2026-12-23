import CakeML.Translator.Monadic.Examples.ArrayLocalStateProg
import CakeML.Aux.MCUPartB.LocalOps
import CakeML.Aux.MCUPartB.LocalExn
import CakeML.Aux.MCUPartB.LocalRun

open Classical
noncomputable section

namespace array_local_stateProg

open HOL mlstring ast «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And
open cfHeapsBase ml_monadBase
open ml_monad_translator (EvalM MONAD ArrowP ArrowM PURE write_list)

/- HOL4: ⊢ (PAIR_TYPE a b --> b) SND snd_v -/
theorem snd_v_thm
    {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) b Prod.snd snd_v := by
  exact _root_.Aux.MCUPartB.lSnd

/- HOL4: ⊢ ∀x exp env.
  nsLookup env.v (Short «ref2») = SOME init_ref2 ⇒
  CONTAINER T ⇒
  Eval env exp (INT x) ⇒
  EvalM ro env st (App Opassign [Var (Short «ref2»); exp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (set_ref2 x))
    (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
       init_fbarray init_fbits,p) -/
theorem set_ref2_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v) :
    ∀ (x : Int) (exp : ast.exp) (env : sem_env v),
      nsLookup env.v (Short (mlit "ref2")) = some init_ref2 →
      CONTAINER True →
      Eval env exp (INT x) →
      EvalM ro env st (ast.App Opassign [ast.Var (Short (mlit "ref2")), exp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (set_ref2 x))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: ⊢ ∀x exp env.
  nsLookup env.v (Short «ref1») = SOME init_ref1 ⇒
  CONTAINER T ⇒
  Eval env exp (NUM x) ⇒
  EvalM ro env st (App Opassign [Var (Short «ref1»); exp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (set_ref1 x))
    (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
       init_fbarray init_fbits,p) -/
theorem set_ref1_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v) :
    ∀ (x : Nat) (exp : ast.exp) (env : sem_env v),
      nsLookup env.v (Short (mlit "ref1")) = some init_ref1 →
      CONTAINER True →
      Eval env exp (NUM x) →
      EvalM ro env st (ast.App Opassign [ast.Var (Short (mlit "ref1")), exp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (set_ref1 x))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [PRECONDITION (run_test9_side v2_n_ v1_state_)]
⊢ (Eq NUM v2_n_ --> Eq INIT_STATE_TYPE v1_state_ --> EXC_TYPE NUM STATE_EXN_TYPE) run_test9 run_test9_v -/
theorem run_test9_v_thm (v2_n_ : Nat) (v1_state_ : init_state) :
    PRECONDITION (run_test9_side v2_n_ v1_state_) →
    Arrow (ml_translator.Eq NUM v2_n_) (Arrow (ml_translator.Eq INIT_STATE_TYPE v1_state_) (EXC_TYPE NUM STATE_EXN_TYPE))
      run_test9 run_test9_v := by
  exact _root_.Aux.MCUPartB.lRun9

/- HOL4: [PRECONDITION (run_test8_side v2_n_ v1_state_)]
⊢ (Eq NUM v2_n_ --> Eq INIT_STATE_TYPE v1_state_ --> EXC_TYPE NUM STATE_EXN_TYPE) run_test8 run_test8_v -/
theorem run_test8_v_thm (v2_n_ : Nat) (v1_state_ : init_state) :
    PRECONDITION (run_test8_side v2_n_ v1_state_) →
    Arrow (ml_translator.Eq NUM v2_n_) (Arrow (ml_translator.Eq INIT_STATE_TYPE v1_state_) (EXC_TYPE NUM STATE_EXN_TYPE))
      run_test8 run_test8_v := by
  exact _root_.Aux.MCUPartB.lRun8

/- HOL4: [PRECONDITION (run_test7_side v2_n_ v1_state_)]
⊢ (Eq NUM v2_n_ --> Eq INIT_STATE_TYPE v1_state_ --> EXC_TYPE NUM STATE_EXN_TYPE) run_test7 run_test7_v -/
theorem run_test7_v_thm (v2_n_ : Nat) (v1_state_ : init_state) :
    PRECONDITION (run_test7_side v2_n_ v1_state_) →
    Arrow (ml_translator.Eq NUM v2_n_) (Arrow (ml_translator.Eq INIT_STATE_TYPE v1_state_) (EXC_TYPE NUM STATE_EXN_TYPE))
      run_test7 run_test7_v := by
  exact _root_.Aux.MCUPartB.lRun7

/- HOL4: [PRECONDITION (run_test6_side v3_n_ v2_x_ v1_state_)]
⊢ (Eq NUM v3_n_ --> Eq NUM v2_x_ --> Eq INIT_STATE_TYPE v1_state_ --> EXC_TYPE UNIT_TYPE STATE_EXN_TYPE) run_test6
  run_test6_v -/
theorem run_test6_v_thm (v3_n_ v2_x_ : Nat) (v1_state_ : init_state) :
    PRECONDITION (run_test6_side v3_n_ v2_x_ v1_state_) →
    Arrow (ml_translator.Eq NUM v3_n_) (Arrow (ml_translator.Eq NUM v2_x_) (Arrow (ml_translator.Eq INIT_STATE_TYPE v1_state_) (EXC_TYPE UNIT_TYPE STATE_EXN_TYPE)))
      run_test6 run_test6_v := by
  exact _root_.Aux.MCUPartB.lRun6

/- HOL4: [PRECONDITION (run_test5_side v3_n_ v2_x_ v1_state_)]
⊢ (Eq NUM v3_n_ --> Eq NUM v2_x_ --> Eq INIT_STATE_TYPE v1_state_ --> EXC_TYPE UNIT_TYPE STATE_EXN_TYPE) run_test5
  run_test5_v -/
theorem run_test5_v_thm (v3_n_ v2_x_ : Nat) (v1_state_ : init_state) :
    PRECONDITION (run_test5_side v3_n_ v2_x_ v1_state_) →
    Arrow (ml_translator.Eq NUM v3_n_) (Arrow (ml_translator.Eq NUM v2_x_) (Arrow (ml_translator.Eq INIT_STATE_TYPE v1_state_) (EXC_TYPE UNIT_TYPE STATE_EXN_TYPE)))
      run_test5 run_test5_v := by
  exact _root_.Aux.MCUPartB.lRun5

/- HOL4: [PRECONDITION (run_test4_side v3_n_ v2_x_ v1_state_)]
⊢ (Eq NUM v3_n_ --> Eq NUM v2_x_ --> Eq INIT_STATE_TYPE v1_state_ --> EXC_TYPE UNIT_TYPE STATE_EXN_TYPE) run_test4
  run_test4_v -/
theorem run_test4_v_thm (v3_n_ v2_x_ : Nat) (v1_state_ : init_state) :
    PRECONDITION (run_test4_side v3_n_ v2_x_ v1_state_) →
    Arrow (ml_translator.Eq NUM v3_n_) (Arrow (ml_translator.Eq NUM v2_x_) (Arrow (ml_translator.Eq INIT_STATE_TYPE v1_state_) (EXC_TYPE UNIT_TYPE STATE_EXN_TYPE)))
      run_test4 run_test4_v := by
  exact _root_.Aux.MCUPartB.lRun4

/- HOL4: [PRECONDITION (run_test3_side v2_x_ v1_state_)]
⊢ (Eq NUM v2_x_ --> Eq INIT_STATE_TYPE v1_state_ --> EXC_TYPE NUM STATE_EXN_TYPE) run_test3 run_test3_v -/
theorem run_test3_v_thm (v2_x_ : Nat) (v1_state_ : init_state) :
    PRECONDITION (run_test3_side v2_x_ v1_state_) →
    Arrow (ml_translator.Eq NUM v2_x_) (Arrow (ml_translator.Eq INIT_STATE_TYPE v1_state_) (EXC_TYPE NUM STATE_EXN_TYPE))
      run_test3 run_test3_v := by
  exact _root_.Aux.MCUPartB.lRun3

/- HOL4: [PRECONDITION (run_test2_side v2_x_ v1_state_)]
⊢ (Eq NUM v2_x_ --> Eq INIT_STATE_TYPE v1_state_ --> EXC_TYPE NUM STATE_EXN_TYPE) run_test2 run_test2_v -/
theorem run_test2_v_thm (v2_x_ : Nat) (v1_state_ : init_state) :
    PRECONDITION (run_test2_side v2_x_ v1_state_) →
    Arrow (ml_translator.Eq NUM v2_x_) (Arrow (ml_translator.Eq INIT_STATE_TYPE v1_state_) (EXC_TYPE NUM STATE_EXN_TYPE))
      run_test2 run_test2_v := by
  exact _root_.Aux.MCUPartB.lRun2

/- HOL4: [PRECONDITION (run_test1_side v2_x_ v1_state_)]
⊢ (Eq NUM v2_x_ --> Eq INIT_STATE_TYPE v1_state_ --> EXC_TYPE NUM STATE_EXN_TYPE) run_test1 run_test1_v -/
theorem run_test1_v_thm (v2_x_ : Nat) (v1_state_ : init_state) :
    PRECONDITION (run_test1_side v2_x_ v1_state_) →
    Arrow (ml_translator.Eq NUM v2_x_) (Arrow (ml_translator.Eq INIT_STATE_TYPE v1_state_) (EXC_TYPE NUM STATE_EXN_TYPE))
      run_test1 run_test1_v := by
  exact _root_.Aux.MCUPartB.lRun1

/- HOL4: [PRECONDITION (run_test10_side v2_n_ v1_state_)]
⊢ (Eq NUM v2_n_ --> Eq INIT_STATE_TYPE v1_state_ --> EXC_TYPE NUM STATE_EXN_TYPE) run_test10 run_test10_v -/
theorem run_test10_v_thm (v2_n_ : Nat) (v1_state_ : init_state) :
    PRECONDITION (run_test10_side v2_n_ v1_state_) →
    Arrow (ml_translator.Eq NUM v2_n_) (Arrow (ml_translator.Eq INIT_STATE_TYPE v1_state_) (EXC_TYPE NUM STATE_EXN_TYPE))
      run_test10 run_test10_v := by
  exact _root_.Aux.MCUPartB.lRun10

/- HOL4: ⊢ (STATE_REFS_TYPE --> INT) state_refs_ref2 recordtypestate_refsseldefref2_v -/
theorem recordtypestate_refsseldefref2_v_thm :
    Arrow STATE_REFS_TYPE INT state_refs.ref2 recordtypestate_refsseldefref2_v := by rec_sel_cert

/- HOL4: ⊢ ((INT --> INT) --> STATE_REFS_TYPE --> STATE_REFS_TYPE) ref2_fupd recordtypestate_refsseldefref2_fupd_v -/
theorem recordtypestate_refsseldefref2_fupd_v_thm :
    Arrow (Arrow INT INT) (Arrow STATE_REFS_TYPE STATE_REFS_TYPE) state_refs.ref2_fupd recordtypestate_refsseldefref2_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (STATE_REFS_TYPE --> NUM) state_refs_ref1 recordtypestate_refsseldefref1_v -/
theorem recordtypestate_refsseldefref1_v_thm :
    Arrow STATE_REFS_TYPE NUM state_refs.ref1 recordtypestate_refsseldefref1_v := by rec_sel_cert

/- HOL4: ⊢ ((NUM --> NUM) --> STATE_REFS_TYPE --> STATE_REFS_TYPE) ref1_fupd recordtypestate_refsseldefref1_fupd_v -/
theorem recordtypestate_refsseldefref1_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow STATE_REFS_TYPE STATE_REFS_TYPE) state_refs.ref1_fupd recordtypestate_refsseldefref1_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (STATE_REFS_TYPE --> LIST_TYPE BOOL) state_refs_rbits recordtypestate_refsseldefrbits_v -/
theorem recordtypestate_refsseldefrbits_v_thm :
    Arrow STATE_REFS_TYPE (LIST_TYPE BOOL) state_refs.rbits recordtypestate_refsseldefrbits_v := by rec_sel_cert

/- HOL4: ⊢ ((LIST_TYPE BOOL --> LIST_TYPE BOOL) --> STATE_REFS_TYPE --> STATE_REFS_TYPE) rbits_fupd
  recordtypestate_refsseldefrbits_fupd_v -/
theorem recordtypestate_refsseldefrbits_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE BOOL) (LIST_TYPE BOOL)) (Arrow STATE_REFS_TYPE STATE_REFS_TYPE)
      state_refs.rbits_fupd recordtypestate_refsseldefrbits_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (STATE_REFS_TYPE --> LIST_TYPE WORD8) state_refs_rbarray recordtypestate_refsseldefrbarray_v -/
theorem recordtypestate_refsseldefrbarray_v_thm :
    Arrow STATE_REFS_TYPE (LIST_TYPE (WORD (α := Fin 8))) state_refs.rbarray recordtypestate_refsseldefrbarray_v := by rec_sel_cert

/- HOL4: ⊢ ((LIST_TYPE WORD8 --> LIST_TYPE WORD8) --> STATE_REFS_TYPE --> STATE_REFS_TYPE) rbarray_fupd
  recordtypestate_refsseldefrbarray_fupd_v -/
theorem recordtypestate_refsseldefrbarray_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE (WORD (α := Fin 8))) (LIST_TYPE (WORD (α := Fin 8)))) (Arrow STATE_REFS_TYPE STATE_REFS_TYPE)
      state_refs.rbarray_fupd recordtypestate_refsseldefrbarray_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (STATE_REFS_TYPE --> LIST_TYPE INT) state_refs_rarray2 recordtypestate_refsseldefrarray2_v -/
theorem recordtypestate_refsseldefrarray2_v_thm :
    Arrow STATE_REFS_TYPE (LIST_TYPE INT) state_refs.rarray2 recordtypestate_refsseldefrarray2_v := by rec_sel_cert

/- HOL4: ⊢ ((LIST_TYPE INT --> LIST_TYPE INT) --> STATE_REFS_TYPE --> STATE_REFS_TYPE) rarray2_fupd
  recordtypestate_refsseldefrarray2_fupd_v -/
theorem recordtypestate_refsseldefrarray2_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE INT) (LIST_TYPE INT)) (Arrow STATE_REFS_TYPE STATE_REFS_TYPE)
      state_refs.rarray2_fupd recordtypestate_refsseldefrarray2_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (STATE_REFS_TYPE --> LIST_TYPE NUM) state_refs_rarray1 recordtypestate_refsseldefrarray1_v -/
theorem recordtypestate_refsseldefrarray1_v_thm :
    Arrow STATE_REFS_TYPE (LIST_TYPE NUM) state_refs.rarray1 recordtypestate_refsseldefrarray1_v := by rec_sel_cert

/- HOL4: ⊢ ((LIST_TYPE NUM --> LIST_TYPE NUM) --> STATE_REFS_TYPE --> STATE_REFS_TYPE) rarray1_fupd
  recordtypestate_refsseldefrarray1_fupd_v -/
theorem recordtypestate_refsseldefrarray1_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) (Arrow STATE_REFS_TYPE STATE_REFS_TYPE)
      state_refs.rarray1_fupd recordtypestate_refsseldefrarray1_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (STATE_REFS_TYPE --> LIST_TYPE BOOL) state_refs_fbits recordtypestate_refsseldeffbits_v -/
theorem recordtypestate_refsseldeffbits_v_thm :
    Arrow STATE_REFS_TYPE (LIST_TYPE BOOL) state_refs.fbits recordtypestate_refsseldeffbits_v := by rec_sel_cert

/- HOL4: ⊢ ((LIST_TYPE BOOL --> LIST_TYPE BOOL) --> STATE_REFS_TYPE --> STATE_REFS_TYPE) fbits_fupd
  recordtypestate_refsseldeffbits_fupd_v -/
theorem recordtypestate_refsseldeffbits_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE BOOL) (LIST_TYPE BOOL)) (Arrow STATE_REFS_TYPE STATE_REFS_TYPE)
      state_refs.fbits_fupd recordtypestate_refsseldeffbits_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (STATE_REFS_TYPE --> LIST_TYPE WORD8) state_refs_fbarray recordtypestate_refsseldeffbarray_v -/
theorem recordtypestate_refsseldeffbarray_v_thm :
    Arrow STATE_REFS_TYPE (LIST_TYPE (WORD (α := Fin 8))) state_refs.fbarray recordtypestate_refsseldeffbarray_v := by rec_sel_cert

/- HOL4: ⊢ ((LIST_TYPE WORD8 --> LIST_TYPE WORD8) --> STATE_REFS_TYPE --> STATE_REFS_TYPE) fbarray_fupd
  recordtypestate_refsseldeffbarray_fupd_v -/
theorem recordtypestate_refsseldeffbarray_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE (WORD (α := Fin 8))) (LIST_TYPE (WORD (α := Fin 8)))) (Arrow STATE_REFS_TYPE STATE_REFS_TYPE)
      state_refs.fbarray_fupd recordtypestate_refsseldeffbarray_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (STATE_REFS_TYPE --> LIST_TYPE INT) state_refs_farray2 recordtypestate_refsseldeffarray2_v -/
theorem recordtypestate_refsseldeffarray2_v_thm :
    Arrow STATE_REFS_TYPE (LIST_TYPE INT) state_refs.farray2 recordtypestate_refsseldeffarray2_v := by rec_sel_cert

/- HOL4: ⊢ ((LIST_TYPE INT --> LIST_TYPE INT) --> STATE_REFS_TYPE --> STATE_REFS_TYPE) farray2_fupd
  recordtypestate_refsseldeffarray2_fupd_v -/
theorem recordtypestate_refsseldeffarray2_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE INT) (LIST_TYPE INT)) (Arrow STATE_REFS_TYPE STATE_REFS_TYPE)
      state_refs.farray2_fupd recordtypestate_refsseldeffarray2_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (STATE_REFS_TYPE --> LIST_TYPE NUM) state_refs_farray1 recordtypestate_refsseldeffarray1_v -/
theorem recordtypestate_refsseldeffarray1_v_thm :
    Arrow STATE_REFS_TYPE (LIST_TYPE NUM) state_refs.farray1 recordtypestate_refsseldeffarray1_v := by rec_sel_cert

/- HOL4: ⊢ ((LIST_TYPE NUM --> LIST_TYPE NUM) --> STATE_REFS_TYPE --> STATE_REFS_TYPE) farray1_fupd
  recordtypestate_refsseldeffarray1_fupd_v -/
theorem recordtypestate_refsseldeffarray1_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) (Arrow STATE_REFS_TYPE STATE_REFS_TYPE)
      state_refs.farray1_fupd recordtypestate_refsseldeffarray1_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (INIT_STATE_TYPE --> INT) init_state_ref2 recordtypeinit_stateseldefref2_v -/
theorem recordtypeinit_stateseldefref2_v_thm :
    Arrow INIT_STATE_TYPE INT init_state.ref2 recordtypeinit_stateseldefref2_v := by rec_sel_cert

/- HOL4: ⊢ ((INT --> INT) --> INIT_STATE_TYPE --> INIT_STATE_TYPE) ref2_fupd recordtypeinit_stateseldefref2_fupd_v -/
theorem recordtypeinit_stateseldefref2_fupd_v_thm :
    Arrow (Arrow INT INT) (Arrow INIT_STATE_TYPE INIT_STATE_TYPE) init_state.ref2_fupd recordtypeinit_stateseldefref2_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (INIT_STATE_TYPE --> NUM) init_state_ref1 recordtypeinit_stateseldefref1_v -/
theorem recordtypeinit_stateseldefref1_v_thm :
    Arrow INIT_STATE_TYPE NUM init_state.ref1 recordtypeinit_stateseldefref1_v := by rec_sel_cert

/- HOL4: ⊢ ((NUM --> NUM) --> INIT_STATE_TYPE --> INIT_STATE_TYPE) ref1_fupd recordtypeinit_stateseldefref1_fupd_v -/
theorem recordtypeinit_stateseldefref1_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow INIT_STATE_TYPE INIT_STATE_TYPE) init_state.ref1_fupd recordtypeinit_stateseldefref1_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (INIT_STATE_TYPE --> LIST_TYPE BOOL) init_state_rbits recordtypeinit_stateseldefrbits_v -/
theorem recordtypeinit_stateseldefrbits_v_thm :
    Arrow INIT_STATE_TYPE (LIST_TYPE BOOL) init_state.rbits recordtypeinit_stateseldefrbits_v := by rec_sel_cert

/- HOL4: ⊢ ((LIST_TYPE BOOL --> LIST_TYPE BOOL) --> INIT_STATE_TYPE --> INIT_STATE_TYPE) rbits_fupd
  recordtypeinit_stateseldefrbits_fupd_v -/
theorem recordtypeinit_stateseldefrbits_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE BOOL) (LIST_TYPE BOOL)) (Arrow INIT_STATE_TYPE INIT_STATE_TYPE)
      init_state.rbits_fupd recordtypeinit_stateseldefrbits_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (INIT_STATE_TYPE --> LIST_TYPE WORD8) init_state_rbarray recordtypeinit_stateseldefrbarray_v -/
theorem recordtypeinit_stateseldefrbarray_v_thm :
    Arrow INIT_STATE_TYPE (LIST_TYPE (WORD (α := Fin 8))) init_state.rbarray recordtypeinit_stateseldefrbarray_v := by rec_sel_cert

/- HOL4: ⊢ ((LIST_TYPE WORD8 --> LIST_TYPE WORD8) --> INIT_STATE_TYPE --> INIT_STATE_TYPE) rbarray_fupd
  recordtypeinit_stateseldefrbarray_fupd_v -/
theorem recordtypeinit_stateseldefrbarray_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE (WORD (α := Fin 8))) (LIST_TYPE (WORD (α := Fin 8)))) (Arrow INIT_STATE_TYPE INIT_STATE_TYPE)
      init_state.rbarray_fupd recordtypeinit_stateseldefrbarray_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (INIT_STATE_TYPE --> LIST_TYPE INT) init_state_rarray2 recordtypeinit_stateseldefrarray2_v -/
theorem recordtypeinit_stateseldefrarray2_v_thm :
    Arrow INIT_STATE_TYPE (LIST_TYPE INT) init_state.rarray2 recordtypeinit_stateseldefrarray2_v := by rec_sel_cert

/- HOL4: ⊢ ((LIST_TYPE INT --> LIST_TYPE INT) --> INIT_STATE_TYPE --> INIT_STATE_TYPE) rarray2_fupd
  recordtypeinit_stateseldefrarray2_fupd_v -/
theorem recordtypeinit_stateseldefrarray2_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE INT) (LIST_TYPE INT)) (Arrow INIT_STATE_TYPE INIT_STATE_TYPE)
      init_state.rarray2_fupd recordtypeinit_stateseldefrarray2_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (INIT_STATE_TYPE --> LIST_TYPE NUM) init_state_rarray1 recordtypeinit_stateseldefrarray1_v -/
theorem recordtypeinit_stateseldefrarray1_v_thm :
    Arrow INIT_STATE_TYPE (LIST_TYPE NUM) init_state.rarray1 recordtypeinit_stateseldefrarray1_v := by rec_sel_cert

/- HOL4: ⊢ ((LIST_TYPE NUM --> LIST_TYPE NUM) --> INIT_STATE_TYPE --> INIT_STATE_TYPE) rarray1_fupd
  recordtypeinit_stateseldefrarray1_fupd_v -/
theorem recordtypeinit_stateseldefrarray1_fupd_v_thm :
    Arrow (Arrow (LIST_TYPE NUM) (LIST_TYPE NUM)) (Arrow INIT_STATE_TYPE INIT_STATE_TYPE)
      init_state.rarray1_fupd recordtypeinit_stateseldefrarray1_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (INIT_STATE_TYPE --> NUM) init_state_fbits recordtypeinit_stateseldeffbits_v -/
theorem recordtypeinit_stateseldeffbits_v_thm :
    Arrow INIT_STATE_TYPE NUM init_state.fbits recordtypeinit_stateseldeffbits_v := by rec_sel_cert

/- HOL4: ⊢ ((NUM --> NUM) --> INIT_STATE_TYPE --> INIT_STATE_TYPE) fbits_fupd recordtypeinit_stateseldeffbits_fupd_v -/
theorem recordtypeinit_stateseldeffbits_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow INIT_STATE_TYPE INIT_STATE_TYPE) init_state.fbits_fupd recordtypeinit_stateseldeffbits_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (INIT_STATE_TYPE --> PAIR_TYPE NUM WORD8) init_state_fbarray recordtypeinit_stateseldeffbarray_v -/
theorem recordtypeinit_stateseldeffbarray_v_thm :
    Arrow INIT_STATE_TYPE (PAIR_TYPE NUM (WORD (α := Fin 8))) init_state.fbarray recordtypeinit_stateseldeffbarray_v := by rec_sel_cert

/- HOL4: ⊢ ((PAIR_TYPE NUM WORD8 --> PAIR_TYPE NUM WORD8) --> INIT_STATE_TYPE --> INIT_STATE_TYPE) fbarray_fupd
  recordtypeinit_stateseldeffbarray_fupd_v -/
theorem recordtypeinit_stateseldeffbarray_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE NUM (WORD (α := Fin 8))) (PAIR_TYPE NUM (WORD (α := Fin 8)))) (Arrow INIT_STATE_TYPE INIT_STATE_TYPE)
      init_state.fbarray_fupd recordtypeinit_stateseldeffbarray_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (INIT_STATE_TYPE --> PAIR_TYPE NUM INT) init_state_farray2 recordtypeinit_stateseldeffarray2_v -/
theorem recordtypeinit_stateseldeffarray2_v_thm :
    Arrow INIT_STATE_TYPE (PAIR_TYPE NUM INT) init_state.farray2 recordtypeinit_stateseldeffarray2_v := by rec_sel_cert

/- HOL4: ⊢ ((PAIR_TYPE NUM INT --> PAIR_TYPE NUM INT) --> INIT_STATE_TYPE --> INIT_STATE_TYPE) farray2_fupd
  recordtypeinit_stateseldeffarray2_fupd_v -/
theorem recordtypeinit_stateseldeffarray2_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE NUM INT) (PAIR_TYPE NUM INT)) (Arrow INIT_STATE_TYPE INIT_STATE_TYPE)
      init_state.farray2_fupd recordtypeinit_stateseldeffarray2_fupd_v := by rec_upd_cert

/- HOL4: ⊢ (INIT_STATE_TYPE --> PAIR_TYPE NUM NUM) init_state_farray1 recordtypeinit_stateseldeffarray1_v -/
theorem recordtypeinit_stateseldeffarray1_v_thm :
    Arrow INIT_STATE_TYPE (PAIR_TYPE NUM NUM) init_state.farray1 recordtypeinit_stateseldeffarray1_v := by rec_sel_cert

/- HOL4: ⊢ ((PAIR_TYPE NUM NUM --> PAIR_TYPE NUM NUM) --> INIT_STATE_TYPE --> INIT_STATE_TYPE) farray1_fupd
  recordtypeinit_stateseldeffarray1_fupd_v -/
theorem recordtypeinit_stateseldeffarray1_fupd_v_thm :
    Arrow (Arrow (PAIR_TYPE NUM NUM) (PAIR_TYPE NUM NUM)) (Arrow INIT_STATE_TYPE INIT_STATE_TYPE)
      init_state.farray1_fupd recordtypeinit_stateseldeffarray1_fupd_v := by rec_upd_cert

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rbits») = SOME init_rbits,
 Eval env nexp (NUM n),
 Eval env xexp (BOOL x)]
⊢ EvalM ro env st (App Aw8updateBit [App Opderef [Var (Short «rbits»)]; nexp; xexp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rbits n x))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem rbits_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Prop) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rbits")) = some init_rbits →
    Eval env nexp (NUM n) →
    Eval env xexp (BOOL x) →
    EvalM ro env st (ast.App Aw8updateBit [ast.App Opderef [ast.Var (Short (mlit "rbits"))], nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rbits n x))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rbits») = SOME init_rbits]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Aw8subBit [App Opderef [Var (Short «rbits»)]; nexp]) (MONAD BOOL STATE_EXN_TYPE (rbits_sub n))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem rbits_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rbits")) = some init_rbits →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Aw8subBit [ast.App Opderef [ast.Var (Short (mlit "rbits"))], nexp])
      (MONAD BOOL STATE_EXN_TYPE (rbits_sub n))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: ⊢ ∀env.
  nsLookup env.v (Short «rbits») = SOME init_rbits ⇒
  EvalM ro env st (App (Arith Mul IntT) [Lit (IntLit 8); App Aw8length [App Opderef [Var (Short «rbits»)]]])
    (MONAD NUM STATE_EXN_TYPE rbits_length)
    (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
       init_fbarray init_fbits,p) -/
theorem rbits_length_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v) :
    ∀ env : sem_env v,
      nsLookup env.v (Short (mlit "rbits")) = some init_rbits →
      EvalM ro env st (ast.App (Arith ast.Mul IntT) [ast.Lit (IntLit 8), ast.App Aw8length [ast.App Opderef [ast.Var (Short (mlit "rbits"))]]])
      (MONAD NUM STATE_EXN_TYPE rbits_length)
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [nsLookup env.v (Short «rbits») = SOME init_rbits]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Opassign [Var (Short «rbits»); App Aw8alloc [nexp; Lit (Word8 0w)]])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rbits n))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem rbits_alloc_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    nsLookup env.v (Short (mlit "rbits")) = some init_rbits →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Opassign [ast.Var (Short (mlit "rbits")), ast.App Aw8alloc [nexp, ast.Lit (ast.Word8 0)]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rbits n))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rbarray») = SOME init_rbarray,
 Eval env nexp (NUM n),
 Eval env xexp (WORD8 x)]
⊢ EvalM ro env st (App Aw8update [App Opderef [Var (Short «rbarray»)]; nexp; xexp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rbarray n x))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem rbarray_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : word8) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rbarray")) = some init_rbarray →
    Eval env nexp (NUM n) →
    Eval env xexp ((WORD (α := Fin 8)) x) →
    EvalM ro env st (ast.App Aw8update [ast.App Opderef [ast.Var (Short (mlit "rbarray"))], nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rbarray n x))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rbarray») = SOME init_rbarray]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Aw8sub [App Opderef [Var (Short «rbarray»)]; nexp]) (MONAD WORD8 STATE_EXN_TYPE (rbarray_sub n))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem rbarray_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rbarray")) = some init_rbarray →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Aw8sub [ast.App Opderef [ast.Var (Short (mlit "rbarray"))], nexp])
      (MONAD (WORD (α := Fin 8)) STATE_EXN_TYPE (rbarray_sub n))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: ⊢ ∀env.
  nsLookup env.v (Short «rbarray») = SOME init_rbarray ⇒
  EvalM ro env st (App Aw8length [App Opderef [Var (Short «rbarray»)]]) (MONAD NUM STATE_EXN_TYPE rbarray_length)
    (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
       init_fbarray init_fbits,p) -/
theorem rbarray_length_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v) :
    ∀ env : sem_env v,
      nsLookup env.v (Short (mlit "rbarray")) = some init_rbarray →
      EvalM ro env st (ast.App Aw8length [ast.App Opderef [ast.Var (Short (mlit "rbarray"))]])
      (MONAD NUM STATE_EXN_TYPE rbarray_length)
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [nsLookup env.v (Short «rbarray») = SOME init_rbarray]
⊢ Eval env nexp (NUM n) ⇒
Eval env xexp (WORD8 x) ⇒
EvalM ro env st (App Opassign [Var (Short «rbarray»); App Aw8alloc [nexp; xexp]])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rbarray n x))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem rbarray_alloc_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : word8) :
    nsLookup env.v (Short (mlit "rbarray")) = some init_rbarray →
    Eval env nexp (NUM n) →
    Eval env xexp ((WORD (α := Fin 8)) x) →
    EvalM ro env st (ast.App Opassign [ast.Var (Short (mlit "rbarray")), ast.App Aw8alloc [nexp, xexp]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rbarray n x))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rarray2») = SOME init_rarray2,
 Eval env nexp (NUM n),
 Eval env xexp (INT x)]
⊢ EvalM ro env st (App Aupdate [App Opderef [Var (Short «rarray2»)]; nexp; xexp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rarray2 n x))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem rarray2_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Int) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rarray2")) = some init_rarray2 →
    Eval env nexp (NUM n) →
    Eval env xexp (INT x) →
    EvalM ro env st (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "rarray2"))], nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rarray2 n x))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rarray2») = SOME init_rarray2]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Asub [App Opderef [Var (Short «rarray2»)]; nexp]) (MONAD INT STATE_EXN_TYPE (rarray2_sub n))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem rarray2_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rarray2")) = some init_rarray2 →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "rarray2"))], nexp])
      (MONAD INT STATE_EXN_TYPE (rarray2_sub n))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: ⊢ ∀x env.
  nsLookup env.v (Short «rarray2») = SOME init_rarray2 ⇒
  EvalM ro env st (App Alength [App Opderef [Var (Short «rarray2»)]]) (MONAD NUM STATE_EXN_TYPE rarray2_length)
    (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
       init_fbarray init_fbits,p) -/
theorem rarray2_length_thm
    {δ φ : Type} [Nonempty δ] [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v) :
    ∀ (_x : δ) (env : sem_env v),
      nsLookup env.v (Short (mlit "rarray2")) = some init_rarray2 →
      EvalM ro env st (ast.App Alength [ast.App Opderef [ast.Var (Short (mlit "rarray2"))]])
      (MONAD NUM STATE_EXN_TYPE rarray2_length)
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [nsLookup env.v (Short «rarray2») = SOME init_rarray2]
⊢ Eval env nexp (NUM n) ⇒
Eval env xexp (INT x) ⇒
EvalM ro env st (App Opassign [Var (Short «rarray2»); App Aalloc [nexp; xexp]])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rarray2 n x))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem rarray2_alloc_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Int) :
    nsLookup env.v (Short (mlit "rarray2")) = some init_rarray2 →
    Eval env nexp (NUM n) →
    Eval env xexp (INT x) →
    EvalM ro env st (ast.App Opassign [ast.Var (Short (mlit "rarray2")), ast.App Aalloc [nexp, xexp]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rarray2 n x))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rarray1») = SOME init_rarray1,
 Eval env nexp (NUM n),
 Eval env xexp (NUM x)]
⊢ EvalM ro env st (App Aupdate [App Opderef [Var (Short «rarray1»)]; nexp; xexp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rarray1 n x))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem rarray1_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rarray1")) = some init_rarray1 →
    Eval env nexp (NUM n) →
    Eval env xexp (NUM x) →
    EvalM ro env st (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "rarray1"))], nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_rarray1 n x))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «rarray1») = SOME init_rarray1]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Asub [App Opderef [Var (Short «rarray1»)]; nexp]) (MONAD NUM STATE_EXN_TYPE (rarray1_sub n))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem rarray1_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "rarray1")) = some init_rarray1 →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "rarray1"))], nexp])
      (MONAD NUM STATE_EXN_TYPE (rarray1_sub n))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: ⊢ ∀x env.
  nsLookup env.v (Short «rarray1») = SOME init_rarray1 ⇒
  EvalM ro env st (App Alength [App Opderef [Var (Short «rarray1»)]]) (MONAD NUM STATE_EXN_TYPE rarray1_length)
    (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
       init_fbarray init_fbits,p) -/
theorem rarray1_length_thm
    {δ φ : Type} [Nonempty δ] [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v) :
    ∀ (_x : δ) (env : sem_env v),
      nsLookup env.v (Short (mlit "rarray1")) = some init_rarray1 →
      EvalM ro env st (ast.App Alength [ast.App Opderef [ast.Var (Short (mlit "rarray1"))]])
      (MONAD NUM STATE_EXN_TYPE rarray1_length)
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [nsLookup env.v (Short «rarray1») = SOME init_rarray1]
⊢ Eval env nexp (NUM n) ⇒
Eval env xexp (NUM x) ⇒
EvalM ro env st (App Opassign [Var (Short «rarray1»); App Aalloc [nexp; xexp]])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rarray1 n x))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem rarray1_alloc_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Nat) :
    nsLookup env.v (Short (mlit "rarray1")) = some init_rarray1 →
    Eval env nexp (NUM n) →
    Eval env xexp (NUM x) →
    EvalM ro env st (ast.App Opassign [ast.Var (Short (mlit "rarray1")), ast.App Aalloc [nexp, xexp]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_rarray1 n x))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: ⊢ nsLookup env.v (Short «ref2») = SOME init_ref2 ⇒
EvalM ro env st (App Opderef [Var (Short «ref2»)]) (MONAD INT STATE_EXN_TYPE get_ref2)
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem get_ref2_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) :
    nsLookup env.v (Short (mlit "ref2")) = some init_ref2 →
    EvalM ro env st (ast.App Opderef [ast.Var (Short (mlit "ref2"))])
      (MONAD INT STATE_EXN_TYPE get_ref2)
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: ⊢ nsLookup env.v (Short «ref1») = SOME init_ref1 ⇒
EvalM ro env st (App Opderef [Var (Short «ref1»)]) (MONAD NUM STATE_EXN_TYPE get_ref1)
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem get_ref1_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) :
    nsLookup env.v (Short (mlit "ref1")) = some init_ref1 →
    EvalM ro env st (ast.App Opderef [ast.Var (Short (mlit "ref1"))])
      (MONAD NUM STATE_EXN_TYPE get_ref1)
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: ⊢ (PAIR_TYPE a b --> a) FST fst_v -/
theorem fst_v_thm
    {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) a Prod.fst fst_v := by
  exact _root_.Aux.MCUPartB.lFst

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «fbits») = SOME init_fbits,
 Eval env nexp (NUM n),
 Eval env xexp (BOOL x)]
⊢ EvalM ro env st (App Aw8updateBit [Var (Short «fbits»); nexp; xexp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (update_fbits n x))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem fbits_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Prop) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "fbits")) = some init_fbits →
    Eval env nexp (NUM n) →
    Eval env xexp (BOOL x) →
    EvalM ro env st (ast.App Aw8updateBit [ast.Var (Short (mlit "fbits")), nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_fbits n x))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «fbits») = SOME init_fbits]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Aw8subBit [Var (Short «fbits»); nexp]) (MONAD BOOL STATE_EXN_TYPE (fbits_sub n))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem fbits_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "fbits")) = some init_fbits →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Aw8subBit [ast.Var (Short (mlit "fbits")), nexp])
      (MONAD BOOL STATE_EXN_TYPE (fbits_sub n))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: ⊢ ∀env.
  nsLookup env.v (Short «fbits») = SOME init_fbits ⇒
  EvalM ro env st (App (Arith Mul IntT) [Lit (IntLit 8); App Aw8length [Var (Short «fbits»)]])
    (MONAD NUM STATE_EXN_TYPE fbits_length)
    (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
       init_fbarray init_fbits,p) -/
theorem fbits_length_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v) :
    ∀ env : sem_env v,
      nsLookup env.v (Short (mlit "fbits")) = some init_fbits →
      EvalM ro env st (ast.App (Arith ast.Mul IntT) [ast.Lit (IntLit 8), ast.App Aw8length [ast.Var (Short (mlit "fbits"))]])
      (MONAD NUM STATE_EXN_TYPE fbits_length)
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «fbarray») = SOME init_fbarray,
 Eval env nexp (NUM n),
 Eval env xexp (WORD8 x)]
⊢ EvalM ro env st (App Aw8update [Var (Short «fbarray»); nexp; xexp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (update_fbarray n x))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem fbarray_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : word8) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "fbarray")) = some init_fbarray →
    Eval env nexp (NUM n) →
    Eval env xexp ((WORD (α := Fin 8)) x) →
    EvalM ro env st (ast.App Aw8update [ast.Var (Short (mlit "fbarray")), nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_fbarray n x))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «fbarray») = SOME init_fbarray]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Aw8sub [Var (Short «fbarray»); nexp]) (MONAD WORD8 STATE_EXN_TYPE (fbarray_sub n))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem fbarray_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "fbarray")) = some init_fbarray →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Aw8sub [ast.Var (Short (mlit "fbarray")), nexp])
      (MONAD (WORD (α := Fin 8)) STATE_EXN_TYPE (fbarray_sub n))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: ⊢ ∀env.
  nsLookup env.v (Short «fbarray») = SOME init_fbarray ⇒
  EvalM ro env st (App Aw8length [Var (Short «fbarray»)]) (MONAD NUM STATE_EXN_TYPE fbarray_length)
    (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
       init_fbarray init_fbits,p) -/
theorem fbarray_length_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v) :
    ∀ env : sem_env v,
      nsLookup env.v (Short (mlit "fbarray")) = some init_fbarray →
      EvalM ro env st (ast.App Aw8length [ast.Var (Short (mlit "fbarray"))])
      (MONAD NUM STATE_EXN_TYPE fbarray_length)
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «farray2») = SOME init_farray2,
 Eval env nexp (NUM n),
 Eval env xexp (INT x)]
⊢ EvalM ro env st (App Aupdate [Var (Short «farray2»); nexp; xexp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (update_farray2 n x))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem farray2_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Int) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "farray2")) = some init_farray2 →
    Eval env nexp (NUM n) →
    Eval env xexp (INT x) →
    EvalM ro env st (ast.App Aupdate [ast.Var (Short (mlit "farray2")), nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_farray2 n x))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «farray2») = SOME init_farray2]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Asub [Var (Short «farray2»); nexp]) (MONAD INT STATE_EXN_TYPE (farray2_sub n))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem farray2_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "farray2")) = some init_farray2 →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Asub [ast.Var (Short (mlit "farray2")), nexp])
      (MONAD INT STATE_EXN_TYPE (farray2_sub n))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: ⊢ ∀x env.
  nsLookup env.v (Short «farray2») = SOME init_farray2 ⇒
  EvalM ro env st (App Alength [Var (Short «farray2»)]) (MONAD NUM STATE_EXN_TYPE farray2_length)
    (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
       init_fbarray init_fbits,p) -/
theorem farray2_length_thm
    {δ φ : Type} [Nonempty δ] [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v) :
    ∀ (_x : δ) (env : sem_env v),
      nsLookup env.v (Short (mlit "farray2")) = some init_farray2 →
      EvalM ro env st (ast.App Alength [ast.Var (Short (mlit "farray2"))])
      (MONAD NUM STATE_EXN_TYPE farray2_length)
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits
        init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «farray1») = SOME init_farray1,
 Eval env nexp (NUM n),
 Eval env xexp (NUM x)]
⊢ EvalM ro env st (App Aupdate [Var (Short «farray1»); nexp; xexp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (update_farray1 n x))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem farray1_update_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) (xexp : ast.exp) (x : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "farray1")) = some
        init_farray1 →
    Eval env nexp (NUM n) →
    Eval env xexp (NUM x) →
    EvalM ro env st (ast.App Aupdate [ast.Var (Short (mlit "farray1")), nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_farray1 n x))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
 nsLookup env.v (Short «farray1») = SOME init_farray1]
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Asub [Var (Short «farray1»); nexp]) (MONAD NUM STATE_EXN_TYPE (farray1_sub n))
  (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
     init_fbarray init_fbits,p) -/
theorem farray1_sub_thm
    {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v)
    (env : sem_env v) (nexp : ast.exp) (n : Nat) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "farray1")) = some
        init_farray1 →
    Eval env nexp (NUM n) →
    EvalM ro env st (ast.App Asub [ast.Var (Short (mlit "farray1")), nexp])
      (MONAD NUM STATE_EXN_TYPE (farray1_sub n))
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: ⊢ ∀x env.
  nsLookup env.v (Short «farray1») = SOME init_farray1 ⇒
  EvalM ro env st (App Alength [Var (Short «farray1»)]) (MONAD NUM STATE_EXN_TYPE farray1_length)
    (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
       init_fbarray init_fbits,p) -/
theorem farray1_length_thm
    {δ φ : Type} [Nonempty δ] [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits : v)
    (init_farray1 init_farray2 init_fbarray init_fbits : v) :
    ∀ (_x : δ) (env : sem_env v),
      nsLookup env.v (Short (mlit "farray1")) = some
        init_farray1 →
      EvalM ro env st (ast.App Alength [ast.Var (Short (mlit "farray1"))])
      (MONAD NUM STATE_EXN_TYPE farray1_length)
      (STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2 init_fbarray init_fbits, p) := by
  intros
  state_op_cert

/- HOL4: ⊢ ∀a H.
  lookup_cons $var$(%%array_local_stateProg%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%array_local_stateProg%%state_exn%%Subscript%%)) []))
    (MONAD a STATE_EXN_TYPE raise_Subscript) H -/
theorem EvalM_raise_Subscript
    {α δ : Type} [Nonempty α] [Nonempty δ]
    (Subscript_name : «namespace».id modN conN) (ro : Prop) (env : sem_env v) (st : state_refs) :
    ∀ (a : α → v → Prop)
        (H : (state_refs → hprop) × ffi_proj δ),
      lookup_cons Subscript_name env = some (0, ExnStamp 3) →
      EvalM ro env st (ast.Raise (ast.Con (some Subscript_name) []))
        (MONAD a STATE_EXN_TYPE raise_Subscript) H := by
  intro a H hc
  exact _root_.Aux.MCUPartB.lRaiseSubscript hc

/- HOL4: ⊢ ∀e1 _expr1 a H.
  lookup_cons $var$(%%array_local_stateProg%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  Eval env _expr1 (LIST_TYPE CHAR e1) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%array_local_stateProg%%state_exn%%Fail%%)) [_expr1]))
    (MONAD a STATE_EXN_TYPE (failwith e1)) H -/
theorem EvalM_raise_Fail
    {α δ : Type} [Nonempty α] [Nonempty δ]
    (Fail_name : «namespace».id modN conN) (ro : Prop) (env : sem_env v) (st : state_refs) :
    ∀ (e1 : string) (_expr1 : ast.exp) (a : α → v → Prop)
        (H : (state_refs → hprop) × ffi_proj δ),
      lookup_cons Fail_name env = some (1, ExnStamp 4) →
      Eval env _expr1 (LIST_TYPE CHAR e1) →
      EvalM ro env st (ast.Raise (ast.Con (some Fail_name) [_expr1]))
        (MONAD a STATE_EXN_TYPE (failwith e1)) H := by
  intro e1 _expr1 a H hc hx
  exact _root_.Aux.MCUPartB.lRaiseFail hc hx

/- HOL4: ⊢ ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  bind_names = [] ⇒
  lookup_cons $var$(%%array_local_stateProg%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st'. a2 st' ⇒ EvalM ro (write_list [] [] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 state)) H) ⇒
  (∀st'. a1 ∧ (CONTAINER (x1 st = (M_failure Subscript,st')) ⇒ a2 st')) ⇒
  EvalM ro env st (Handle exp1 [(Pcon (SOME $var$(%%array_local_stateProg%%state_exn%%Subscript%%)) [],exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Subscript x1 x2)) H -/
theorem EvalM_handle_Subscript
    {α δ : Type} [Nonempty α] [Nonempty δ]
    (Subscript_name : «namespace».id modN conN) (ro : Prop) (env : sem_env v) (st : state_refs)
    (exp1 exp2 : ast.exp) (x1 : M state_refs α state_exn)
    (x2 : M state_refs α state_exn) (a1 : Prop)
    (a2 : state_refs → Prop) :
    ∀ (bind_names : List mlstring) (a : α → v → Prop)
        (H : (state_refs → hprop) × ffi_proj δ),
      ALL_DISTINCT bind_names →
      bind_names = [] →
      lookup_cons Subscript_name env = some (0, ExnStamp 3) →
      (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
      (∀ st', a2 st' → EvalM ro (write_list [] [] env) st' exp2 (MONAD a STATE_EXN_TYPE (fun state => x2 state)) H) →
      (∀ st', a1 ∧ (CONTAINER (x1 st = (M_failure Subscript, st')) → a2 st')) →
      EvalM ro env st (ast.Handle exp1 [(ast.Pcon (some Subscript_name) [], exp2)])
        (MONAD a STATE_EXN_TYPE (handle_Subscript x1 x2)) H := by
  intro _ a H _ _ hc h1 h2 h3
  exact _root_.Aux.MCUPartB.lHandleSubscript hc h1 h2 h3

/- HOL4: ⊢ ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  LENGTH bind_names = 1 ⇒
  lookup_cons $var$(%%array_local_stateProg%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st' e1 v1.
     LIST_TYPE CHAR e1 v1 ⇒
     a2 st' e1 ⇒
     EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 e1 state)) H) ⇒
  (∀st' e1. a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1),st')) ⇒ a2 st' e1)) ⇒
  EvalM ro env st
    (Handle exp1 [(Pcon (SOME $var$(%%array_local_stateProg%%state_exn%%Fail%%)) (MAP (λx. Pvar x) bind_names),exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H -/
theorem EvalM_handle_Fail
    {α δ : Type} [Nonempty α] [Nonempty δ]
    (Fail_name : «namespace».id modN conN) (ro : Prop) (env : sem_env v) (st : state_refs)
    (exp1 exp2 : ast.exp) (x1 : M state_refs α state_exn)
    (x2 : string → M state_refs α state_exn) (a1 : Prop)
    (a2 : state_refs → string → Prop) :
    ∀ (bind_names : List mlstring) (a : α → v → Prop)
        (H : (state_refs → hprop) × ffi_proj δ),
      ALL_DISTINCT bind_names →
      LENGTH bind_names = 1 →
      lookup_cons Fail_name env = some (1, ExnStamp 4) →
      (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
      (∀ st' e1 v1,
         LIST_TYPE CHAR e1 v1 →
         a2 st' e1 →
         EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (fun state => x2 e1 state)) H) →
      (∀ st' e1, a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1), st')) → a2 st' e1)) →
      EvalM ro env st
        (ast.Handle exp1 [(ast.Pcon (some Fail_name) (MAP (fun x => ast.Pvar x) bind_names), exp2)])
        (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H := by
  intro names a H hd hl hc h1 h2 h3
  exact _root_.Aux.MCUPartB.lHandleFail hd hl hc h1 h2 h3

/- HOL4: ⊢ (NUM --> EXC_TYPE NUM STATE_EXN_TYPE) crun_test9 crun_test9_v -/
theorem crun_test9_v_thm :
    Arrow NUM (EXC_TYPE NUM STATE_EXN_TYPE) crun_test9 crun_test9_v := by
  exact _root_.Aux.MCUPartB.lCrun9

/- HOL4: ⊢ (NUM --> EXC_TYPE NUM STATE_EXN_TYPE) crun_test8 crun_test8_v -/
theorem crun_test8_v_thm :
    Arrow NUM (EXC_TYPE NUM STATE_EXN_TYPE) crun_test8 crun_test8_v := by
  exact _root_.Aux.MCUPartB.lCrun8

/- HOL4: ⊢ (NUM --> EXC_TYPE NUM STATE_EXN_TYPE) crun_test7 crun_test7_v -/
theorem crun_test7_v_thm :
    Arrow NUM (EXC_TYPE NUM STATE_EXN_TYPE) crun_test7 crun_test7_v := by
  exact _root_.Aux.MCUPartB.lCrun7

/- HOL4: ⊢ (NUM --> NUM --> EXC_TYPE UNIT_TYPE STATE_EXN_TYPE) crun_test6 crun_test6_v -/
theorem crun_test6_v_thm :
    Arrow NUM (Arrow NUM (EXC_TYPE UNIT_TYPE STATE_EXN_TYPE)) crun_test6 crun_test6_v := by
  exact _root_.Aux.MCUPartB.lCrun6

/- HOL4: ⊢ (NUM --> NUM --> EXC_TYPE UNIT_TYPE STATE_EXN_TYPE) crun_test5 crun_test5_v -/
theorem crun_test5_v_thm :
    Arrow NUM (Arrow NUM (EXC_TYPE UNIT_TYPE STATE_EXN_TYPE)) crun_test5 crun_test5_v := by
  exact _root_.Aux.MCUPartB.lCrun5

/- HOL4: ⊢ (NUM --> NUM --> EXC_TYPE UNIT_TYPE STATE_EXN_TYPE) crun_test4 crun_test4_v -/
theorem crun_test4_v_thm :
    Arrow NUM (Arrow NUM (EXC_TYPE UNIT_TYPE STATE_EXN_TYPE)) crun_test4 crun_test4_v := by
  exact _root_.Aux.MCUPartB.lCrun4

/- HOL4: ⊢ (NUM --> EXC_TYPE NUM STATE_EXN_TYPE) crun_test3 crun_test3_v -/
theorem crun_test3_v_thm :
    Arrow NUM (EXC_TYPE NUM STATE_EXN_TYPE) crun_test3 crun_test3_v := by
  exact _root_.Aux.MCUPartB.lCrun3

/- HOL4: ⊢ (NUM --> EXC_TYPE NUM STATE_EXN_TYPE) crun_test2 crun_test2_v -/
theorem crun_test2_v_thm :
    Arrow NUM (EXC_TYPE NUM STATE_EXN_TYPE) crun_test2 crun_test2_v := by
  exact _root_.Aux.MCUPartB.lCrun2

/- HOL4: ⊢ (NUM --> EXC_TYPE NUM STATE_EXN_TYPE) crun_test1 crun_test1_v -/
theorem crun_test1_v_thm :
    Arrow NUM (EXC_TYPE NUM STATE_EXN_TYPE) crun_test1 crun_test1_v := by
  exact _root_.Aux.MCUPartB.lCrun1

/- HOL4: ⊢ (NUM --> EXC_TYPE NUM STATE_EXN_TYPE) crun_test10 crun_test10_v -/
theorem crun_test10_v_thm :
    Arrow NUM (EXC_TYPE NUM STATE_EXN_TYPE) crun_test10 crun_test10_v := by
  exact _root_.Aux.MCUPartB.lCrun10

end array_local_stateProg
