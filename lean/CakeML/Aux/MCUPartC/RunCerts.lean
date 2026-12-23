/-
  Auxiliary (part C of the saved certificates): the functions of `runProg`.
-/
import CakeML.Aux.MCUPartC.MonRules
import CakeML.Translator.Monadic.Examples.RunProg

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open cfHeapsBase set_sep ml_monadBase ml_monad_translatorBase ml_monad_translator
open _root_.Aux.M7PartE
open runProg (STATE_REFERENCES_TYPE DATA_TYPE DATA_v DATA_v_aux_1 state_references data)
set_option maxRecDepth 8192

variable {α β γ : Type}

theorem runE {T : α → v → Prop} {loc : v} {x : α} {env : sem_env v} {e : exp} {A : β → v → Prop}
    {B : γ → v → Prop} {i : Nat} {r : exc β γ} {y : β} (hr : r = M_success y)
    (h : Rd T loc x env e (fun w => ∃ u, w = Conv (some (TypeStamp (mlit "M_success") i 0)) [u] ∧ A y u)) :
    Rd T loc x env e (EXC_TYPE_aux i A B r) := by
  subst hr
  exact h

theorem c_runProg_fst_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) a Prod.fst runProg.fst_v := by mc []

theorem c_runProg_snd_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) b Prod.snd runProg.snd_v := by mc []

theorem c_runProg_length_v (a : α → v → Prop) : Arrow (LIST_TYPE a) NUM List.length runProg.length_v := by
  refine recA1 List.length rfl rfl ?_
  intro l ih u hu
  mc [ih]

theorem c_runProg_recordtypestate_referencesseldefthe_num_v :
    Arrow STATE_REFERENCES_TYPE NUM state_references.the_num runProg.recordtypestate_referencesseldefthe_num_v := by
  refine clA ?_
  rintro s _ ⟨w,rfl,hw⟩
  refine matV (by lk) (by lk) ?_
  exact varE (by lk) hw

theorem c_runProg_recordtypestate_referencesseldefthe_num_fupd_v :
    Arrow (Arrow NUM NUM) (Arrow STATE_REFERENCES_TYPE STATE_REFERENCES_TYPE)
      state_references.the_num_fupd runProg.recordtypestate_referencesseldefthe_num_fupd_v := by
  refine clA fun f u hf => funA ?_
  rintro s _ ⟨w,rfl,hw⟩
  refine matV (by lk) (by lk) ?_
  exact con1 (by lk) (apE (varE (by lk) (arr1 hf)) (varE (by lk) hw)) fun y hy => ⟨y,rfl,hy⟩

theorem readState {s : state_references} {env : sem_env v} {n m : mlstring} {u : v}
    (h : getName env.v (Short n) = some runProg.recordtypestate_referencesseldefthe_num_v)
    (h' : getName env.v (Short m) = some u) (hu : STATE_REFERENCES_TYPE s u) :
    Eval env (App Opapp [Var (Short n),Var (Short m)]) (NUM s.the_num) :=
  apE (varE h (arr1 c_runProg_recordtypestate_referencesseldefthe_num_v)) (varE h' hu)

theorem c_runProg_run_test3_v :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow STATE_REFERENCES_TYPE (runProg.EXC_TYPE NUM UNIT_TYPE))))
      runProg.run_test3 runProg.run_test3_v := by
  refine clA fun n u1 h1 => funA fun m u2 h2 => funA fun z u3 h3 => funA fun s u4 h4 => ?_
  refine refE (readState (by lk) (by lk) h4) fun loc => ?_
  refine runE (y := m + s.the_num) rfl ?_
  refine rdLet (P := RAp NUM loc s.the_num (NUM m) (NUM (m + s.the_num)))
    (rdFun fun u hu => rdLet (rdGet (by lk)) fun w hw =>
      rdPure (numAdd (varE (by lk) hu) (varE (by lk) hw))) fun f1 hf1 => ?_
  refine rdLet (P := Ap (NUM n) (Ap (NUM z) (NUM (n + z))))
    (rdPure (funE fun u hu => funE fun w hw => numAdd (varE (by lk) hu) (varE (by lk) hw))) fun f2 hf2 => ?_
  refine rdLet (P := RAp NUM loc s.the_num (NUM n) (RAp NUM loc s.the_num (NUM m)
      (RAp NUM loc s.the_num (NUM z) (NUM (m + s.the_num)))))
    (rdFun fun w1 k1 => rdFun fun w2 k2 => rdFun fun w3 k3 =>
      rdLet (rdPure (apE (apE (varE (by lk) hf2) (varE (by lk) k1)) (varE (by lk) k3))) fun w4 _ =>
        rdLet (rdApp (rdPure (varE (by lk) hf1)) (rdPure (varE (by lk) k2))) fun w5 k5 =>
          rdPure (varE (by lk) k5)) fun f3 hf3 => ?_
  exact rdSucc (by lk) (rdApp (rdApp (rdApp (rdPure (varE (by lk) hf3)) (rdPure (varE (by lk) h1)))
    (rdPure (varE (by lk) h2))) (rdPure (varE (by lk) h3)))

theorem «c_runProg_test3'_v» :
    Arrow (PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM STATE_REFERENCES_TYPE))) (runProg.EXC_TYPE NUM UNIT_TYPE)
      runProg.test3' runProg.test3'_v := by
  refine clA ?_
  rintro ⟨n,m,z,s⟩ _ ⟨u1,_,rfl,h1,u2,_,rfl,h2,u3,u4,rfl,h3,h4⟩
  refine matV (by lk) (by lk) (matV (by lk) (by lk) (matV (by lk) (by lk) ?_))
  exact apE (apE (apE (apE (varE (by lk) (arr4 c_runProg_run_test3_v)) (varE (by lk) h1)) (varE (by lk) h2))
    (varE (by lk) h3)) (varE (by lk) h4)

def sum4 : List Nat → Nat
  | [] => 0
  | x::xs => x + sum4 xs

theorem run4 (l : List Nat) (s : α) : (runProg.test4 l : M α Nat β) s = (M_success (sum4 l),s) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [runProg.test4, st_ex_bind, ih]; rfl

theorem c_runProg_run_test4_v :
    Arrow (LIST_TYPE NUM) (Arrow STATE_REFERENCES_TYPE (runProg.EXC_TYPE NUM UNIT_TYPE))
      runProg.run_test4 runProg.run_test4_v := by
  refine clA fun l u1 h1 => funA fun s u2 h2 => ?_
  refine refE (readState (by lk) (by lk) h2) fun loc => ?_
  refine runE (y := sum4 l) (by rw [runProg.run_test4, run, run4]) ?_
  refine rdLetrec rfl (rdSucc (by lk) (rdPure (apE (varE (by lk)
    (arr1 (A := LIST_TYPE NUM) (B := NUM) (f := sum4) (x := l) ?_)) (varE (by lk) h1))))
  refine recA1 List.length rfl rfl ?_
  intro l ih u hu
  mc [ih]

def sum6 (n : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => x + sum6 n xs + (x + n)

theorem run6 (l : List Nat) (s : state_references) :
    (runProg.test6 l : M _ Nat α) s = (M_success (sum6 s.the_num l),s) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [runProg.test6, st_ex_bind, ih]; rfl

theorem c_runProg_run_test6_v :
    Arrow (LIST_TYPE NUM) (Arrow STATE_REFERENCES_TYPE (runProg.EXC_TYPE NUM UNIT_TYPE))
      runProg.run_test6 runProg.run_test6_v := by
  refine clA fun l u1 h1 => funA fun s u2 h2 => ?_
  refine refE (readState (by lk) (by lk) h2) fun loc => ?_
  refine runE (y := sum6 s.the_num l) (by rw [runProg.run_test6, run, run6]) ?_
  refine rdLet (P := fun f => ∀ m, RAp NUM loc s.the_num (NUM m) (NUM (m + s.the_num)) f)
    (rdPure (funV fun m => rdClos fun u hu => rdLet (rdGet (by lk)) fun w hw =>
      rdPure (numAdd (varE (by lk) hu) (varE (by lk) hw)))) fun f1 hf1 => ?_
  refine rdLetrec rfl (rdSucc (by lk) (rdApp (P := LIST_TYPE NUM l) (rdPure (varE (by lk) ?_))
    (rdPure (varE (by lk) h1))))
  clear h1
  induction l with
  | nil =>
    refine rdRec rfl rfl ?_
    rintro _ rfl
    refine rdMat (by lk) (by lk) ?_
    exact rdPure (litN rfl)
  | cons x xs ih =>
    refine rdRec rfl rfl ?_
    rintro _ ⟨w1,w2,rfl,k1,k2⟩
    refine rdMat (by lk) (by lk) ?_
    refine rdLet (rdApp (rdPure (varE (by lk) ih)) (rdPure (varE (by lk) k2))) fun w3 k3 => ?_
    refine rdLet (rdApp (rdPure (varE (by lk) (hf1 x))) (rdPure (varE (by lk) k1))) fun w4 k4 => ?_
    exact rdPure (numAdd (numAdd (varE (by lk) k1) (varE (by lk) k3)) (varE (by lk) k4))

theorem c_runProg_run_test7_v (b : β → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE b) (Arrow STATE_REFERENCES_TYPE (runProg.EXC_TYPE NUM UNIT_TYPE)))
      runProg.run_test7 runProg.run_test7_v := by
  refine clA fun x u1 h1 => funA fun l u2 h2 => funA fun s u3 h3 => ?_
  refine refE (readState (by lk) (by lk) h3) fun loc => ?_
  refine runE (y := x + s.the_num + l.length) rfl ?_
  refine rdLet (P := RAp NUM loc s.the_num (NUM x) (NUM (x + s.the_num)))
    (rdFun fun u hu => rdLet (rdGet (by lk)) fun w hw =>
      rdPure (numAdd (varE (by lk) hu) (varE (by lk) hw))) fun f1 hf1 => ?_
  refine rdLet (P := RAp NUM loc s.the_num (NUM x) (RAp NUM loc s.the_num (LIST_TYPE b l)
      (NUM (x + s.the_num + l.length))))
    (rdFun fun w1 k1 => rdFun fun w2 k2 =>
      rdLet (rdApp (rdPure (varE (by lk) hf1)) (rdPure (varE (by lk) k1))) fun w3 k3 =>
        rdPure (numAdd (varE (by lk) k3)
          (apE (varE (by lk) (arr1 (c_runProg_length_v b))) (varE (by lk) k2)))) fun f2 hf2 => ?_
  exact rdSucc (by lk) (rdApp (rdApp (rdPure (varE (by lk) hf2)) (rdPure (varE (by lk) h1)))
    (rdPure (varE (by lk) h2)))

mutual
def dataSum1 : data → Nat
  | .C1 x => x
  | .C2 xs => dataSum2 xs
def dataSum2 : List data → Nat
  | [] => 0
  | x::xs => dataSum1 x + dataSum2 xs
end

mutual
theorem runData1 (s : α) : ∀ d, (runProg.data_length1 d : M α Nat β) s = (M_success (dataSum1 d),s)
  | .C1 x => by rw [runProg.data_length1, dataSum1]; rfl
  | .C2 xs => by rw [runProg.data_length1, dataSum1]; exact runData2 s xs
theorem runData2 (s : α) : ∀ d, (runProg.data_length2 d : M α Nat β) s = (M_success (dataSum2 d),s)
  | [] => by rw [runProg.data_length2, dataSum2]; rfl
  | x::xs => by
    rw [runProg.data_length2, dataSum2, st_ex_bind, runData1 s x]
    dsimp only
    rw [st_ex_bind, runData2 s xs]
    rfl
end

def dataFuns : List (mlstring × mlstring × exp) :=
  [((mlit "data_length1"),(mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "C1"))) (MAP ast.Pvar [(mlit "v1")]),ast.Var (Short (mlit "v1"))), (ast.Pcon (some (Short (mlit "C2"))) (MAP ast.Pvar [(mlit "v2")]),ast.App Opapp [ast.Var (Short (mlit "data_length2")), ast.Var (Short (mlit "v2"))])]), ((mlit "data_length2"),(mlit "v5"), ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v4"), (mlit "v3")]), ast.Let (some (mlit "v2")) (ast.App Opapp [ast.Var (Short (mlit "data_length1")), ast.Var (Short (mlit "v4"))]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "data_length2")), ast.Var (Short (mlit "v3"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))])]

def dataEnv (u1 u2 loc : v) : sem_env v :=
  write (mlit "the_num") loc (write (mlit "v1_state_") u2 (write (mlit "v2_d_") u1
    (merge_env runProg.runProg_env_9 init_env)))

mutual
theorem data1 (u1 u2 loc : v) : ∀ d, Ap (DATA_TYPE d) (NUM (dataSum1 d))
    (Recclosure (dataEnv u1 u2 loc) dataFuns (mlit "data_length1"))
  | .C1 x => by
    refine recE rfl rfl fun u hu => ?_
    rw [DATA_TYPE, DATA_v] at hu
    subst hu
    rw [dataSum1]
    refine matV (by lk) (by lk) ?_
    exact varE (by lk) (show NUM x (NUM_v x) from rfl)
  | .C2 xs => by
    have h := data2 u1 u2 loc xs
    refine recE rfl rfl fun u hu => ?_
    rw [DATA_TYPE, DATA_v] at hu
    subst hu
    rw [dataSum1]
    refine matV (by lk) (by lk) ?_
    exact apE (varE (by lk) h) (varE (by lk) rfl)
theorem data2 (u1 u2 loc : v) : ∀ ds, Ap (fun w => w = DATA_v_aux_1 ds) (NUM (dataSum2 ds))
    (Recclosure (dataEnv u1 u2 loc) dataFuns (mlit "data_length2"))
  | [] => by
    refine recE rfl rfl fun u hu => ?_
    rw [DATA_v_aux_1] at hu
    subst hu
    rw [dataSum2]
    refine matV (by lk) (by lk) ?_
    exact litN rfl
  | d::ds => by
    have h1 := data1 u1 u2 loc d
    have h2 := data2 u1 u2 loc ds
    refine recE rfl rfl fun u hu => ?_
    rw [DATA_v_aux_1] at hu
    subst hu
    rw [dataSum2]
    refine matV (by lk) (by lk) ?_
    refine letE (apE (varE (by lk) h1) (varE (by lk) rfl)) fun w1 k1 => ?_
    refine letE (apE (varE (by lk) h2) (varE (by lk) rfl)) fun w2 k2 => ?_
    exact numAdd (varE (by lk) k1) (varE (by lk) k2)
end

theorem c_runProg_run_data_length_v :
    Arrow DATA_TYPE (Arrow STATE_REFERENCES_TYPE (runProg.EXC_TYPE NUM UNIT_TYPE))
      runProg.run_data_length runProg.run_data_length_v := by
  refine clA fun d u1 h1 => funA fun s u2 h2 => ?_
  refine refE (readState (by lk) (by lk) h2) fun loc => ?_
  refine runE (y := dataSum1 d) (by rw [runProg.run_data_length, run, runData1]) ?_
  exact rdLetrec rfl (rdSucc (by lk) (rdPure (apE (varE (by lk) (data1 u1 u2 loc d)) (varE (by lk) h1))))

end Aux.MCUPartC
