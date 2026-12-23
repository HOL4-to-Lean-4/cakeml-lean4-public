import CakeML.Translator.Monadic.Examples.RunProg
import CakeML.Aux.MCUPartC.Saved
import CakeML.Aux.MCUPartC.RunCerts

noncomputable section
open Classical

namespace runProg
open HOL semanticPrimitives
open ml_translator hiding Eq And
open mlstring ast «namespace» ml_prog cfHeapsBase ml_monadBase ml_monad_translator

variable {α β φ : Type}

/- HOL4: (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM STATE_REFERENCES_TYPE)) --> EXC_TYPE NUM UNIT_TYPE) test3' test3'_v -/
theorem test3'_v_thm :
    Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM STATE_REFERENCES_TYPE))) (EXC_TYPE NUM UNIT_TYPE)
      test3' test3'_v := by mc_saved

/- HOL4: (PAIR_TYPE a b --> b) SND snd_v -/
theorem snd_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) b Prod.snd snd_v := by mc_saved

/- HOL4: ∀x exp env.
  nsLookup env.v (Short «the_num») = SOME init_the_num ⇒
  CONTAINER T ⇒
  Eval env exp (NUM x) ⇒
  EvalM ro env st (App Opassign [Var (Short «the_num»); exp]) (MONAD UNIT_TYPE UNIT_TYPE (set_the_num x))
    (STATE_REFERENCES init_the_num,p) -/
theorem set_the_num_thm (init_the_num : v) (ro : Prop) (st : state_references) (p : ffi_proj φ) :
    ∀ (x : Nat) (exp : ast.exp) (env : sem_env v),
      nsLookup env.v (Short (mlit "the_num")) = some init_the_num →
      CONTAINER True →
      Eval env exp (NUM x) →
      EvalM ro env st (App Opassign [Var (Short (mlit "the_num")), exp])
        (MONAD UNIT_TYPE UNIT_TYPE (set_the_num x)) (STATE_REFERENCES init_the_num, p) := by
  intro x exp env h _ he
  exact _root_.Aux.MCUPartC.setRef ro st p state_references.the_num (fun x s => {s with the_num := x})
    (fun _ _ => rfl) h he

/- HOL4: (NUM --> LIST_TYPE b --> STATE_REFERENCES_TYPE --> EXC_TYPE NUM UNIT_TYPE) run_test7 run_test7_v -/
theorem run_test7_v_thm (b : β → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE b) (Arrow STATE_REFERENCES_TYPE (EXC_TYPE NUM UNIT_TYPE)))
      run_test7 run_test7_v := by mc_saved

/- HOL4: (LIST_TYPE NUM --> STATE_REFERENCES_TYPE --> EXC_TYPE NUM UNIT_TYPE) run_test6 run_test6_v -/
theorem run_test6_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow STATE_REFERENCES_TYPE (EXC_TYPE NUM UNIT_TYPE)) run_test6 run_test6_v := by mc_saved

/- HOL4: (LIST_TYPE NUM --> STATE_REFERENCES_TYPE --> EXC_TYPE NUM UNIT_TYPE) run_test4 run_test4_v -/
theorem run_test4_v_thm :
    Arrow (LIST_TYPE NUM) (Arrow STATE_REFERENCES_TYPE (EXC_TYPE NUM UNIT_TYPE)) run_test4 run_test4_v := by mc_saved

/- HOL4: (NUM --> NUM --> NUM --> STATE_REFERENCES_TYPE --> EXC_TYPE NUM UNIT_TYPE) run_test3 run_test3_v -/
theorem run_test3_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow STATE_REFERENCES_TYPE (EXC_TYPE NUM UNIT_TYPE))))
      run_test3 run_test3_v := by mc_saved

/- HOL4: (DATA_TYPE --> STATE_REFERENCES_TYPE --> EXC_TYPE NUM UNIT_TYPE) run_data_length run_data_length_v -/
theorem run_data_length_v_thm :
    Arrow DATA_TYPE (Arrow STATE_REFERENCES_TYPE (EXC_TYPE NUM UNIT_TYPE))
      run_data_length run_data_length_v := by mc_saved

/- HOL4: (STATE_REFERENCES_TYPE --> NUM) state_references_the_num recordtypestate_referencesseldefthe_num_v -/
theorem recordtypestate_referencesseldefthe_num_v_thm :
    Arrow STATE_REFERENCES_TYPE NUM state_references.the_num recordtypestate_referencesseldefthe_num_v := by mc_saved

/- HOL4: ((NUM --> NUM) --> STATE_REFERENCES_TYPE --> STATE_REFERENCES_TYPE) the_num_fupd
  recordtypestate_referencesseldefthe_num_fupd_v -/
theorem recordtypestate_referencesseldefthe_num_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow STATE_REFERENCES_TYPE STATE_REFERENCES_TYPE)
      state_references.the_num_fupd recordtypestate_referencesseldefthe_num_fupd_v := by mc_saved

/- HOL4: (LIST_TYPE a --> NUM) LENGTH length_v -/
theorem length_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE a) NUM LENGTH length_v := by mc_saved

/- HOL4: nsLookup env.v (Short «the_num») = SOME init_the_num ⇒
EvalM ro env st (App Opderef [Var (Short «the_num»)]) (MONAD NUM UNIT_TYPE get_the_num)
  (STATE_REFERENCES init_the_num,p) -/
theorem get_the_num_thm (init_the_num : v) (ro : Prop) (env : sem_env v)
    (st : state_references) (p : ffi_proj φ) :
    nsLookup env.v (Short (mlit "the_num")) = some init_the_num →
    EvalM ro env st (App Opderef [Var (Short (mlit "the_num"))])
      (MONAD NUM UNIT_TYPE get_the_num) (STATE_REFERENCES init_the_num, p) := by
  exact _root_.Aux.MCUPartC.getRef ro st p state_references.the_num

/- HOL4: (PAIR_TYPE a b --> a) FST fst_v -/
theorem fst_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) a Prod.fst fst_v := by mc_saved

end runProg
