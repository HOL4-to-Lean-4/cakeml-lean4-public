/-
  Auxiliary (part C of the saved certificates): the basic functions of `test_run`, and raising and
  handling its exception.
-/
import CakeML.Aux.MCUPartC.MonRules
import CakeML.Translator.Monadic.Examples.TestRun

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open cfHeapsBase set_sep ml_monadBase ml_monad_translatorBase ml_monad_translator
open _root_.Aux.M7PartE
open test_run (STATE_REFS_TYPE STATE_EXN_TYPE state_refs state_exn)
set_option maxRecDepth 8192

variable {α β γ δ : Type}

/-- the result of a `run` that succeeds -/
theorem runS {T : α → v → Prop} {loc : v} {x : α} {env : sem_env v} {e : exp} {A : β → v → Prop}
    {B : γ → v → Prop} {i : Nat} {r : exc β γ} {y : β} (hr : r = M_success y)
    (h : Rd T loc x env e (fun w => ∃ u, w = Conv (some (TypeStamp (mlit "M_success") i 0)) [u] ∧ A y u)) :
    Rd T loc x env e (EXC_TYPE_aux i A B r) := by
  subst hr
  exact h

theorem c_test_run_fst_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) a Prod.fst test_run.fst_v := by mc []

theorem c_test_run_snd_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) b Prod.snd test_run.snd_v := by mc []

theorem c_test_run_recordtypestate_refsseldefthe_num_v :
    Arrow STATE_REFS_TYPE NUM state_refs.the_num test_run.recordtypestate_refsseldefthe_num_v := by
  refine clA ?_
  rintro s _ ⟨w,rfl,hw⟩
  refine matV (by lk) (by lk) ?_
  exact varE (by lk) hw

theorem c_test_run_recordtypestate_refsseldefthe_num_fupd_v :
    Arrow (Arrow NUM NUM) (Arrow STATE_REFS_TYPE STATE_REFS_TYPE)
      state_refs.the_num_fupd test_run.recordtypestate_refsseldefthe_num_fupd_v := by
  refine clA fun f u hf => funA ?_
  rintro s _ ⟨w,rfl,hw⟩
  refine matV (by lk) (by lk) ?_
  exact con1 (by lk) (apE (varE (by lk) (arr1 hf)) (varE (by lk) hw)) fun y hy => ⟨y,rfl,hy⟩

theorem readS {s : state_refs} {env : sem_env v} {n m : mlstring} {u : v}
    (h : getName env.v (Short n) = some test_run.recordtypestate_refsseldefthe_num_v)
    (h' : getName env.v (Short m) = some u) (hu : STATE_REFS_TYPE s u) :
    Eval env (App Opapp [Var (Short n),Var (Short m)]) (NUM s.the_num) :=
  apE (varE h (arr1 c_test_run_recordtypestate_refsseldefthe_num_v)) (varE h' hu)

theorem c_test_run_hd_v [Nonempty α] (a : α → v → Prop) (xs : List α) (h : PRECONDITION (test_run.hd_side xs)) :
    Ap (LIST_TYPE a xs) (a (HD xs)) test_run.hd_v := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons x xs =>
    refine clE ?_
    rintro _ ⟨w1,w2,rfl,h1,h2⟩
    refine matV (by lk) (by lk) ?_
    exact varE (by lk) h1

theorem c_test_run_tl_v (a : α → v → Prop) (xs : List α) (h : PRECONDITION (test_run.tl_side xs)) :
    Ap (LIST_TYPE a xs) (LIST_TYPE a (TL xs)) test_run.tl_v := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons x xs =>
    refine clE ?_
    rintro _ ⟨w1,w2,rfl,h1,h2⟩
    refine matV (by lk) (by lk) ?_
    exact varE (by lk) h2

theorem c_test_run_el_v [Nonempty α] (a : α → v → Prop) (n : Nat) (xs : List α)
    (h : PRECONDITION (test_run.el_side n xs)) :
    Ap (NUM n) (Ap (LIST_TYPE a xs) (a (EL n xs))) test_run.el_v := by
  change n < xs.length at h
  induction n generalizing xs with
  | zero =>
    have hs : PRECONDITION (test_run.hd_side xs) := List.ne_nil_of_length_pos h
    exact recE rfl rfl fun u hu => funE fun w hw => ifE (numEq (varE (by lk) hu) (litN rfl))
      (fun _ => apE (varE (by lk) (c_test_run_hd_v a xs hs)) (varE (by lk) hw)) (fun h => (h rfl).elim)
  | succ n ih =>
    have hs : PRECONDITION (test_run.tl_side xs) := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
    have ih := ih (TL xs) (by cases xs <;> simp_all [TL])
    exact recE rfl rfl fun u hu => funE fun w hw => ifE (numEq (varE (by lk) hu) (litN rfl))
      (fun h => (Nat.succ_ne_zero n h).elim)
      (fun _ => apE (apE (varE (by lk) ih) (congrE (T := NUM) (x := n + 1 - 1) (numSub (by omega) (varE (by lk) hu) (litN rfl))
          (Nat.add_sub_cancel n 1)))
        (apE (varE (by lk) (c_test_run_tl_v a xs hs)) (varE (by lk) hw)))

theorem raiseFail (Fail_name : «namespace».id mlstring mlstring) (ro : Prop)
    (env : sem_env v) (st : state_refs) (s : HOL.string) (e : exp) (a : α → v → Prop)
    (H : (state_refs → hprop) × ffi_proj δ) (hc : lookup_cons Fail_name env = some (1,ExnStamp 4))
    (he : Eval env e (LIST_TYPE CHAR s)) :
    EvalM ro env st (Raise (Con (some Fail_name) [e])) (MONAD a STATE_EXN_TYPE (test_run.raise_Fail s)) H := by
  refine EvalM_raise ro env st Fail_name 4 STATE_EXN_TYPE [LIST_TYPE CHAR s] 1 (.Fail s) [e]
    (test_run.raise_Fail s) a H ?_ rfl rfl rfl hc ?_
  · intro vs hl hv
    rcases vs with _ | ⟨w,_ | _⟩
    · cases hl
    · simp [LIST_CONJ,MAP,ZIP] at hv
      exact ⟨w,rfl,hv _ Iff.rfl⟩
    · cases hl
  · simp [LIST_CONJ,MAP,ZIP]
    exact fun p hp => hp.mpr he

theorem handleFail (Fail_name : «namespace».id mlstring mlstring) (ro : Prop)
    (env : sem_env v) (st : state_refs) (exp1 exp2 : exp)
    (x1 : M state_refs α state_exn) (x2 : HOL.string → M state_refs α state_exn)
    (a1 : Prop) (a2 : state_refs → HOL.string → Prop)
    (bind_names : List mlstring) (a : α → v → Prop) (H : (state_refs → hprop) × ffi_proj δ)
    (hd : ALL_DISTINCT bind_names) (hl : LENGTH bind_names = 1)
    (hc : lookup_cons Fail_name env = some (1,ExnStamp 4))
    (h1 : a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H)
    (h2 : ∀ st' e1 v1, LIST_TYPE CHAR e1 v1 → a2 st' e1 →
      EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (fun state => x2 e1 state)) H)
    (h3 : ∀ st' e1, a1 ∧ (CONTAINER (x1 st = (M_failure (.Fail e1),st')) → a2 st' e1)) :
    EvalM ro env st (Handle exp1 [(Pcon (some Fail_name) (MAP (fun x => Pvar x) bind_names),exp2)])
      (MONAD a STATE_EXN_TYPE (test_run.handle_Fail x1 x2)) H := by
  refine EvalM_handle ro env st a1 exp1 exp2 Fail_name 4 (fun _ => True)
    (fun E vs => ∃ w, vs = [w] ∧ STATE_EXN_TYPE E (Conv (some (ExnStamp 4)) [w])) STATE_EXN_TYPE
    (fun x g => test_run.handle_Fail x (fun s => g (.Fail s))) x1 (fun E => match E with | .Fail s => x2 s) 1
    (fun t E => match E with | .Fail s => a2 t s) bind_names a H
    ?_ ?_ ?_ ?_ hd hl hc ⟨h1,?_⟩ ?_
  · rintro s ⟨E⟩ s1 _ h
    simp [test_run.handle_Fail,h]
  · intro s h
    rcases hx : x1 s with ⟨_ | E,t⟩
    · simp [test_run.handle_Fail,hx]
    · exact (h E t trivial hx).elim
  · rintro ⟨E⟩ ev ⟨w,rfl,hw⟩ _
    exact ⟨[w],rfl,⟨w,rfl,w,rfl,hw⟩,rfl⟩
  · intro E ev _ h
    exact (h trivial).elim
  · rintro t ⟨E⟩ _ ⟨w,rfl,u,hu,hw⟩ ht
    cases hu
    exact h2 t E w hw ht
  · rintro t ⟨E⟩
    exact ⟨(h3 t E).1,fun h => (h3 t E).2 h.1⟩

end Aux.MCUPartC
