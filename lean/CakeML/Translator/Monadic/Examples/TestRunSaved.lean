import CakeML.Translator.Monadic.Examples.TestRun
import CakeML.Aux.MCUPartC.Saved
import CakeML.Aux.MCUPartC.TestCertsA
import CakeML.Aux.MCUPartC.TestCertsB

noncomputable section
open Classical

namespace test_run
open HOL semanticPrimitives
open ml_translator hiding Eq And
open mlstring ast «namespace» ml_prog cfHeapsBase ml_monadBase ml_monad_translator

variable {α β γ δ φ : Type}

/- HOL4: PRECONDITION (tl_side v) ⊢ (Eq (LIST_TYPE a) v --> LIST_TYPE a) TL tl_v -/
theorem tl_v_thm (a : α → v → Prop) (v : List α) (h : PRECONDITION (tl_side v)) :
    Arrow (ml_translator.Eq (LIST_TYPE a) v) (LIST_TYPE a) TL tl_v := by mc_saved

/- HOL4: (PAIR_TYPE a b --> b) SND snd_v -/
theorem snd_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) b Prod.snd snd_v := by mc_saved

/- HOL4: ∀x exp env.
  nsLookup env.v (Short «the_num») = SOME init_the_num ⇒
  CONTAINER T ⇒
  Eval env exp (NUM x) ⇒
  EvalM ro env st (App Opassign [Var (Short «the_num»); exp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (set_the_num x))
    (STATE_REFS init_the_num,p) -/
theorem set_the_num_thm (init_the_num : v) (ro : Prop) (st : state_refs) (p : ffi_proj φ) :
    ∀ (x : Nat) (exp : ast.exp) (env : sem_env v),
      nsLookup env.v (Short (mlit "the_num")) = some init_the_num →
      CONTAINER True →
      Eval env exp (NUM x) →
      EvalM ro env st (App Opassign [Var (Short (mlit "the_num")), exp])
        (MONAD UNIT_TYPE STATE_EXN_TYPE (set_the_num x)) (STATE_REFS init_the_num, p) := by
  intro x exp env h _ he
  exact _root_.Aux.MCUPartC.setRef ro st p state_refs.the_num (fun x s => {s with the_num := x})
    (fun _ _ => rfl) h he

/- HOL4: (STATE_REFS_TYPE --> NUM) state_refs_the_num recordtypestate_refsseldefthe_num_v -/
theorem recordtypestate_refsseldefthe_num_v_thm :
    Arrow STATE_REFS_TYPE NUM state_refs.the_num recordtypestate_refsseldefthe_num_v := by mc_saved

/- HOL4: ((NUM --> NUM) --> STATE_REFS_TYPE --> STATE_REFS_TYPE) the_num_fupd recordtypestate_refsseldefthe_num_fupd_v -/
theorem recordtypestate_refsseldefthe_num_fupd_v_thm :
    Arrow (Arrow NUM NUM) (Arrow STATE_REFS_TYPE STATE_REFS_TYPE)
      state_refs.the_num_fupd recordtypestate_refsseldefthe_num_fupd_v := by mc_saved

/- HOL4: PRECONDITION (r9_side v3_xs_ v2_n_ v1_st_) ⊢ (Eq (LIST_TYPE b) v3_xs_ --> Eq (LIST_TYPE NUM) v2_n_ --> Eq STATE_REFS_TYPE v1_st_ --> EXC_TYPE NUM STATE_EXN_TYPE) r9
  r9_v -/
theorem r9_v_thm (b : β → v → Prop) (v3_xs_ : List β) (v2_n_ : List Nat) (v1_st_ : state_refs)
    (h : PRECONDITION (r9_side v3_xs_ v2_n_ v1_st_)) :
    Arrow (ml_translator.Eq (LIST_TYPE b) v3_xs_) (Arrow (ml_translator.Eq (LIST_TYPE NUM) v2_n_)
      (Arrow (ml_translator.Eq STATE_REFS_TYPE v1_st_) (EXC_TYPE NUM STATE_EXN_TYPE)))
      r9 r9_v := by mc_saved

/- HOL4: (LIST_TYPE b --> NUM --> STATE_REFS_TYPE --> EXC_TYPE NUM STATE_EXN_TYPE) r8 r8_v -/
theorem r8_v_thm (b : β → v → Prop) :
    Arrow (LIST_TYPE b) (Arrow NUM (Arrow STATE_REFS_TYPE (EXC_TYPE NUM STATE_EXN_TYPE))) r8 r8_v := by mc_saved

/- HOL4: (NUM --> NUM --> NUM --> STATE_REFS_TYPE --> EXC_TYPE NUM STATE_EXN_TYPE) r7 r7_v -/
theorem r7_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow STATE_REFS_TYPE (EXC_TYPE NUM STATE_EXN_TYPE)))) r7 r7_v := by mc_saved

/- HOL4: PRECONDITION (r6_side v3_l_ v2_n1_ v1_st_) ⊢ (Eq (LIST_TYPE a) v3_l_ --> Eq NUM v2_n1_ --> Eq STATE_REFS_TYPE v1_st_ --> EXC_TYPE a STATE_EXN_TYPE) r6 r6_v -/
theorem r6_v_thm [Nonempty α] (a : α → v → Prop) (v3_l_ : List α) (v2_n1_ : Nat)
    (v1_st_ : state_refs) (h : PRECONDITION (r6_side v3_l_ v2_n1_ v1_st_)) :
    Arrow (ml_translator.Eq (LIST_TYPE a) v3_l_) (Arrow (ml_translator.Eq NUM v2_n1_)
      (Arrow (ml_translator.Eq STATE_REFS_TYPE v1_st_) (EXC_TYPE a STATE_EXN_TYPE)))
      r6 r6_v := by mc_saved

/- HOL4: PRECONDITION (r5_side v3_l_ v2_n1_ v1_st_) ⊢ (Eq (LIST_TYPE a) v3_l_ --> Eq NUM v2_n1_ --> Eq STATE_REFS_TYPE v1_st_ --> EXC_TYPE a STATE_EXN_TYPE) r5 r5_v -/
theorem r5_v_thm [Nonempty α] (a : α → v → Prop) (v3_l_ : List α) (v2_n1_ : Nat)
    (v1_st_ : state_refs) (h : PRECONDITION (r5_side v3_l_ v2_n1_ v1_st_)) :
    Arrow (ml_translator.Eq (LIST_TYPE a) v3_l_) (Arrow (ml_translator.Eq NUM v2_n1_)
      (Arrow (ml_translator.Eq STATE_REFS_TYPE v1_st_) (EXC_TYPE a STATE_EXN_TYPE)))
      r5 r5_v := by mc_saved

/- HOL4: (a --> STATE_REFS_TYPE --> EXC_TYPE a STATE_EXN_TYPE) r4 r4_v -/
theorem r4_v_thm (a : α → v → Prop) :
    Arrow a (Arrow STATE_REFS_TYPE (EXC_TYPE a STATE_EXN_TYPE)) r4 r4_v := by mc_saved

/- HOL4: PRECONDITION (r3_side v2_x_ v1_st_) ⊢ (Eq (LIST_TYPE a) v2_x_ --> Eq STATE_REFS_TYPE v1_st_ --> EXC_TYPE a STATE_EXN_TYPE) r3 r3_v -/
theorem r3_v_thm [Nonempty α] (a : α → v → Prop) (v2_x_ : List α) (v1_st_ : state_refs)
    (h : PRECONDITION (r3_side v2_x_ v1_st_)) :
    Arrow (ml_translator.Eq (LIST_TYPE a) v2_x_)
      (Arrow (ml_translator.Eq STATE_REFS_TYPE v1_st_) (EXC_TYPE a STATE_EXN_TYPE))
      r3 r3_v := by mc_saved

/- HOL4: PRECONDITION (r2_side v4_x_ v3_y_ v2_z_ v1_st_) ⊢ (Eq (LIST_TYPE NUM) v4_x_ --> Eq NUM v3_y_ --> Eq NUM v2_z_ --> Eq STATE_REFS_TYPE v1_st_ -->
 EXC_TYPE NUM STATE_EXN_TYPE) r2 r2_v -/
theorem r2_v_thm (v4_x_ : List Nat) (v3_y_ : Nat) (v2_z_ : Nat) (v1_st_ : state_refs)
    (h : PRECONDITION (r2_side v4_x_ v3_y_ v2_z_ v1_st_)) :
    Arrow (ml_translator.Eq (LIST_TYPE NUM) v4_x_) (Arrow (ml_translator.Eq NUM v3_y_)
      (Arrow (ml_translator.Eq NUM v2_z_)
      (Arrow (ml_translator.Eq STATE_REFS_TYPE v1_st_) (EXC_TYPE NUM STATE_EXN_TYPE))))
      r2 r2_v := by mc_saved

/- HOL4: (NUM --> NUM --> NUM --> STATE_REFS_TYPE --> EXC_TYPE NUM STATE_EXN_TYPE) r1 r1_v -/
theorem r1_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow STATE_REFS_TYPE (EXC_TYPE NUM STATE_EXN_TYPE)))) r1 r1_v := by mc_saved

/- HOL4: PRECONDITION (r14_side v2_l_ v1_n1_) ⊢ (Eq (LIST_TYPE a) v2_l_ --> Eq NUM v1_n1_ --> EXC_TYPE a STATE_EXN_TYPE) r14 r14_v -/
theorem r14_v_thm [Nonempty α] (a : α → v → Prop) (v2_l_ : List α) (v1_n1_ : Nat)
    (h : PRECONDITION (r14_side v2_l_ v1_n1_)) :
    Arrow (ml_translator.Eq (LIST_TYPE a) v2_l_) (Arrow (ml_translator.Eq NUM v1_n1_) (EXC_TYPE a STATE_EXN_TYPE))
      r14 r14_v := by mc_saved

/- HOL4: PRECONDITION (r13_side v5_w_ v4_x_ v3_y_ v2_z_ v1_st_) ⊢ (Eq (LIST_TYPE c) v5_w_ --> Eq NUM v4_x_ --> Eq (LIST_TYPE a) v3_y_ --> Eq NUM v2_z_ --> Eq STATE_REFS_TYPE v1_st_ -->
 EXC_TYPE a STATE_EXN_TYPE) r13 r13_v -/
theorem r13_v_thm [Nonempty α] [Nonempty γ] (a : α → v → Prop) (c : γ → v → Prop) (v5_w_ : List γ)
    (v4_x_ : Nat) (v3_y_ : List α) (v2_z_ : Nat) (v1_st_ : state_refs)
    (h : PRECONDITION (r13_side v5_w_ v4_x_ v3_y_ v2_z_ v1_st_)) :
    Arrow (ml_translator.Eq (LIST_TYPE c) v5_w_) (Arrow (ml_translator.Eq NUM v4_x_)
      (Arrow (ml_translator.Eq (LIST_TYPE a) v3_y_) (Arrow (ml_translator.Eq NUM v2_z_)
      (Arrow (ml_translator.Eq STATE_REFS_TYPE v1_st_) (EXC_TYPE a STATE_EXN_TYPE)))))
      r13 r13_v := by mc_saved

/- HOL4: (b --> STATE_REFS_TYPE --> EXC_TYPE NUM STATE_EXN_TYPE) r12 r12_v -/
theorem r12_v_thm (b : β → v → Prop) :
    Arrow b (Arrow STATE_REFS_TYPE (EXC_TYPE NUM STATE_EXN_TYPE)) r12 r12_v := by mc_saved

/- HOL4: PRECONDITION (r11_side v2_x_ v1_st_) ⊢ (Eq (LIST_TYPE b) v2_x_ --> Eq STATE_REFS_TYPE v1_st_ --> EXC_TYPE NUM STATE_EXN_TYPE) r11 r11_v -/
theorem r11_v_thm (b : β → v → Prop) (v2_x_ : List β) (v1_st_ : state_refs)
    (h : PRECONDITION (r11_side v2_x_ v1_st_)) :
    Arrow (ml_translator.Eq (LIST_TYPE b) v2_x_)
      (Arrow (ml_translator.Eq STATE_REFS_TYPE v1_st_) (EXC_TYPE NUM STATE_EXN_TYPE))
      r11 r11_v := by mc_saved

/- HOL4: (a --> STATE_REFS_TYPE --> EXC_TYPE (LIST_TYPE CHAR) STATE_EXN_TYPE) r10 r10_v -/
theorem r10_v_thm (a : α → v → Prop) :
    Arrow a (Arrow STATE_REFS_TYPE (EXC_TYPE (LIST_TYPE CHAR) STATE_EXN_TYPE)) r10 r10_v := by mc_saved

/- HOL4: PRECONDITION (hd_side v) ⊢ (Eq (LIST_TYPE a) v --> a) HD hd_v -/
theorem hd_v_thm [Nonempty α] (a : α → v → Prop) (v : List α) (h : PRECONDITION (hd_side v)) :
    Arrow (ml_translator.Eq (LIST_TYPE a) v) a HD hd_v := by mc_saved

/- HOL4: nsLookup env.v (Short «the_num») = SOME init_the_num ⇒
EvalM ro env st (App Opderef [Var (Short «the_num»)]) (MONAD NUM STATE_EXN_TYPE get_the_num) (STATE_REFS init_the_num,p) -/
theorem get_the_num_thm (init_the_num : v) (ro : Prop) (env : sem_env v)
    (st : state_refs) (p : ffi_proj φ) :
    nsLookup env.v (Short (mlit "the_num")) = some init_the_num →
    EvalM ro env st (App Opderef [Var (Short (mlit "the_num"))])
      (MONAD NUM STATE_EXN_TYPE get_the_num) (STATE_REFS init_the_num, p) := by
  exact _root_.Aux.MCUPartC.getRef ro st p state_refs.the_num

/- HOL4: (PAIR_TYPE a b --> a) FST fst_v -/
theorem fst_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) a Prod.fst fst_v := by mc_saved

/- HOL4: ∀e1 _expr1 a H.
  lookup_cons $var$(%%test_run%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  Eval env _expr1 (LIST_TYPE CHAR e1) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%test_run%%state_exn%%Fail%%)) [_expr1]))
    (MONAD a STATE_EXN_TYPE (failwith e1)) H -/
theorem EvalM_raise_Fail (Fail_name : «namespace».id modN conN) (ro : Prop)
    (env : sem_env v) (st : state_refs) :
    ∀ (e1 : HOL.string) (_expr1 : ast.exp) (a : α → v → Prop) (H : (state_refs → hprop) × ffi_proj δ),
      lookup_cons Fail_name env = some (1, ExnStamp 4) →
      Eval env _expr1 (LIST_TYPE CHAR e1) →
      EvalM ro env st (Raise (Con (some Fail_name) [_expr1]))
        (MONAD a STATE_EXN_TYPE (raise_Fail e1)) H := by
  exact _root_.Aux.MCUPartC.raiseFail Fail_name ro env st

/- HOL4: ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  LENGTH bind_names = 1 ⇒
  lookup_cons $var$(%%test_run%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st' e1 v1.
     LIST_TYPE CHAR e1 v1 ⇒
     a2 st' e1 ⇒
     EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 e1 state)) H) ⇒
  (∀st' e1. a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1),st')) ⇒ a2 st' e1)) ⇒
  EvalM ro env st (Handle exp1 [(Pcon (SOME $var$(%%test_run%%state_exn%%Fail%%)) (MAP (λx. Pvar x) bind_names),exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H -/
theorem EvalM_handle_Fail (Fail_name : «namespace».id modN conN) (ro : Prop)
    (env : sem_env v) (st : state_refs) (exp1 exp2 : ast.exp)
    (x1 : M state_refs α state_exn) (x2 : HOL.string → M state_refs α state_exn)
    (a1 : Prop) (a2 : state_refs → HOL.string → Prop) :
    ∀ (bind_names : List mlstring) (a : α → v → Prop) (H : (state_refs → hprop) × ffi_proj δ),
      ALL_DISTINCT bind_names →
      LENGTH bind_names = 1 →
      lookup_cons Fail_name env = some (1, ExnStamp 4) →
      (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
      (∀ st' e1 v1,
        LIST_TYPE CHAR e1 v1 →
        a2 st' e1 →
        EvalM ro (write_list bind_names [v1] env) st' exp2
          (MONAD a STATE_EXN_TYPE (fun state => x2 e1 state)) H) →
      (∀ st' e1, a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1), st')) → a2 st' e1)) →
      EvalM ro env st (Handle exp1 [(Pcon (some Fail_name) (MAP (fun x => Pvar x) bind_names), exp2)])
        (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H := by
  exact _root_.Aux.MCUPartC.handleFail Fail_name ro env st exp1 exp2 x1 x2 a1 a2

/- HOL4: PRECONDITION (el_side v2 v1) ⊢ (Eq NUM v2 --> Eq (LIST_TYPE a) v1 --> a) EL el_v -/
theorem el_v_thm [Nonempty α] (a : α → v → Prop) (v2 : Nat) (v1 : List α)
    (h : PRECONDITION (el_side v2 v1)) :
    Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq (LIST_TYPE a) v1) a) EL el_v := by mc_saved

end test_run
