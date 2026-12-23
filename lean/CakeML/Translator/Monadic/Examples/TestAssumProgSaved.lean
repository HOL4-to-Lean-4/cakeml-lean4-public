import CakeML.Translator.Monadic.Examples.TestAssumProg
import CakeML.Aux.MCUPartA.ExAssum

namespace test_assumProg
open HOL mlstring semanticPrimitives
open ml_translator hiding Eq And
open ast «namespace» ml_prog cfHeapsBase set_sep ml_monadBase ml_monad_translatorBase
open ml_monad_translator (EvalM MONAD PURE EqSt ArrowP ArrowM)

/- HOL4: ⊢ (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE b) --> LIST_TYPE (PAIR_TYPE a b)) ZIP zip_v -/
theorem zip_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE b)) (LIST_TYPE (PAIR_TYPE a b)) ZIP zip_v :=
  fun q => Aux.MCUPartA.ta_zip a b q.1 q.2

/- HOL4: ⊢ ∀x exp env.
  nsLookup env.v (Short «the_string») = SOME the_string ⇒
  CONTAINER (STATE_PINV st ⇒ STATE_PINV (st with the_string := x)) ⇒
  Eval env exp (LIST_TYPE CHAR x) ⇒
  EvalM ro env st (App Opassign [Var (Short «the_string»); exp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (set_the_string x))
    (STATE_REFS,p) -/
theorem set_the_string_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ) :
    ∀ (x : HOL.string) (exp : ast.exp) (env : sem_env v),
    nsLookup env.v (Short (mlit "the_string")) = some the_string →
    CONTAINER (STATE_PINV st →
    STATE_PINV {st with the_string := x}) →
    Eval env exp (LIST_TYPE CHAR x) →
    EvalM ro env st (App Opassign [Var (Short (mlit "the_string")), exp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (set_the_string x)) (STATE_REFS, p) :=
  fun _ _ _ h hp hx => Aux.MCUPartA.ta_setS h hp hx

/- HOL4: ⊢ ∀x exp env.
  nsLookup env.v (Short «the_num») = SOME the_num ⇒
  CONTAINER (STATE_PINV st ⇒ STATE_PINV (st with the_num := x)) ⇒
  Eval env exp (NUM x) ⇒
  EvalM ro env st (App Opassign [Var (Short «the_num»); exp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (set_the_num x))
    (STATE_REFS,p) -/
theorem set_the_num_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ) :
    ∀ (x : Nat) (exp : ast.exp) (env : sem_env v),
    nsLookup env.v (Short (mlit "the_num")) = some the_num →
    CONTAINER (STATE_PINV st →
    STATE_PINV {st with the_num := x}) →
    Eval env exp (NUM x) →
    EvalM ro env st (App Opassign [Var (Short (mlit "the_num")), exp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (set_the_num x)) (STATE_REFS, p) :=
  fun _ _ _ h hp hx => Aux.MCUPartA.ta_setN h hp hx

/- HOL4: ⊢ LIST_TYPE CHAR ref_init_the_string ref_init_the_string_v -/
theorem ref_init_the_string_v_thm :
    LIST_TYPE CHAR ref_init_the_string ref_init_the_string_v := rfl

/- HOL4: ⊢ NUM ref_init_the_num ref_init_the_num_v -/
theorem ref_init_the_num_v_thm :
    NUM ref_init_the_num ref_init_the_num_v := rfl

/- HOL4: PRECONDITION (pf_side v1)
⊢ (Eq NUM v1 --> NUM) pf pf_v -/
theorem pf_v_thm (v1 : Nat) :
    PRECONDITION (pf_side v1) →
    Arrow (ml_translator.Eq NUM v1) NUM pf pf_v := fun h => Aux.MCUPartA.eqArr1 (Aux.MCUPartA.ta_pf h)

/- HOL4: PRECONDITION (mf_side st1 v2)
⊢ ArrowP F (STATE_REFS,p) (EqSt (PURE (Eq UNIT_TYPE v2)) st1) (MONAD NUM STATE_EXN_TYPE) mf mf_v -/
theorem mf_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) (st1 : state_refs) (v2 : Unit) :
    PRECONDITION (mf_side st1 v2) →
    ArrowP False (STATE_REFS, p) (EqSt (PURE (ml_translator.Eq UNIT_TYPE v2)) st1)
      (MONAD NUM STATE_EXN_TYPE)
      mf mf_v := fun h => Aux.MCUPartA.ta_mf p h

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE (LIST_TYPE a))
  (ArrowM F (STATE_REFS,p) (PURE (LIST_TYPE b)) (MONAD (LIST_TYPE (PAIR_TYPE a b)) STATE_EXN_TYPE)) mf7 mf7_v -/
theorem mf7_v_thm {α β φ : Type} [Nonempty α] [Nonempty β] [Nonempty φ] (a : α → v → Prop)
    (b : β → v → Prop) (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE (LIST_TYPE a))
      (ArrowM False (STATE_REFS, p) (PURE (LIST_TYPE b))
      (MONAD (LIST_TYPE (PAIR_TYPE a b)) STATE_EXN_TYPE))
      mf7 mf7_v := Aux.MCUPartA.ta_mf7 a b p

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE (LIST_TYPE c)) (MONAD NUM STATE_EXN_TYPE) mf6 mf6_v -/
theorem mf6_v_thm {γ φ : Type} [Nonempty γ] [Nonempty φ] (c : γ → v → Prop) (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE (LIST_TYPE c))
      (MONAD NUM STATE_EXN_TYPE)
      mf6 mf6_v := Aux.MCUPartA.ta_mf6 c p

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) mf5 mf5_v -/
theorem mf5_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE NUM)
      (MONAD NUM STATE_EXN_TYPE)
      mf5 mf5_v := Aux.MCUPartA.ta_mf5 p

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE UNIT_TYPE) (MONAD NUM STATE_EXN_TYPE) mf4 mf4_v -/
theorem mf4_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE UNIT_TYPE)
      (MONAD NUM STATE_EXN_TYPE)
      mf4 mf4_v := Aux.MCUPartA.ta_mf4 p

/- HOL4: PRECONDITION (mf3_side st1 v1)
⊢ ArrowP F (STATE_REFS,p) (EqSt (PURE (Eq NUM v1)) st1) (MONAD UNIT_TYPE STATE_EXN_TYPE) mf3 mf3_v -/
theorem mf3_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) (st1 : state_refs) (v1 : Nat) :
    PRECONDITION (mf3_side st1 v1) →
    ArrowP False (STATE_REFS, p) (EqSt (PURE (ml_translator.Eq NUM v1)) st1)
      (MONAD UNIT_TYPE STATE_EXN_TYPE)
      mf3 mf3_v := fun h => Aux.MCUPartA.ta_mf3 p h

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE UNIT_TYPE) (MONAD UNIT_TYPE STATE_EXN_TYPE) mf2 mf2_v -/
theorem mf2_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE UNIT_TYPE)
      (MONAD UNIT_TYPE STATE_EXN_TYPE)
      mf2 mf2_v := Aux.MCUPartA.ta_mf2 p

/- HOL4: ⊢ (LIST_TYPE a --> NUM) LENGTH length_v -/
theorem length_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE a) NUM LENGTH length_v := fun xs => Aux.MCUPartA.ta_length a xs

/- HOL4: ⊢ nsLookup env.v (Short «the_string») = SOME the_string ⇒
EvalM ro env st (App Opderef [Var (Short «the_string»)]) (MONAD (LIST_TYPE CHAR) STATE_EXN_TYPE get_the_string)
  (STATE_REFS,p) -/
theorem get_the_string_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (env : sem_env v) :
    nsLookup env.v (Short (mlit "the_string")) = some the_string →
    EvalM ro env st (App Opderef [Var (Short (mlit "the_string"))])
      (MONAD (LIST_TYPE CHAR) STATE_EXN_TYPE get_the_string) (STATE_REFS, p) := Aux.MCUPartA.ta_getS

/- HOL4: ⊢ nsLookup env.v (Short «the_num») = SOME the_num ⇒
EvalM ro env st (App Opderef [Var (Short «the_num»)]) (MONAD NUM STATE_EXN_TYPE get_the_num) (STATE_REFS,p) -/
theorem get_the_num_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (env : sem_env v) :
    nsLookup env.v (Short (mlit "the_num")) = some the_num →
    EvalM ro env st (App Opderef [Var (Short (mlit "the_num"))])
      (MONAD NUM STATE_EXN_TYPE get_the_num) (STATE_REFS, p) := Aux.MCUPartA.ta_getN

/- HOL4: ⊢ (NUM --> BOOL) EVEN even_v -/
theorem even_v_thm :
    Arrow NUM BOOL EVEN even_v := fun n => Aux.MCUPartA.ta_even n

/- HOL4: ⊢ ∀a H.
  lookup_cons $var$(%%test_assumProg%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%test_assumProg%%state_exn%%Subscript%%)) []))
    (MONAD a STATE_EXN_TYPE raise_Subscript) H -/
theorem EvalM_raise_Subscript {α δ : Type} [Nonempty α] [Nonempty δ]
    (ctor : «namespace».id modN conN) (env : sem_env v) (ro : Prop) (st : state_refs) :
    ∀ (a : α → v → Prop) (H : (state_refs → hprop) × ffi_proj δ),
    lookup_cons ctor env = some (0, ExnStamp 3) →
    EvalM ro env st (Raise (Con (some ctor) []))
      (MONAD a STATE_EXN_TYPE raise_Subscript) H := fun a _ hc => Aux.MCUPartA.ta_raiseS a hc

/- HOL4: ⊢ ∀e1 _expr1 a H.
  lookup_cons $var$(%%test_assumProg%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  Eval env _expr1 (LIST_TYPE CHAR e1) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%test_assumProg%%state_exn%%Fail%%)) [_expr1]))
    (MONAD a STATE_EXN_TYPE (failwith e1)) H -/
theorem EvalM_raise_Fail {α δ : Type} [Nonempty α] [Nonempty δ] (ctor : «namespace».id modN conN)
    (env : sem_env v) (ro : Prop) (st : state_refs) :
    ∀ (e1 : HOL.string) (_expr1 : ast.exp) (a : α → v → Prop) (H : (state_refs → hprop) × ffi_proj δ),
    lookup_cons ctor env = some (1, ExnStamp 4) →
    Eval env _expr1 (LIST_TYPE CHAR e1) →
    EvalM ro env st (Raise (Con (some ctor) [_expr1]))
      (MONAD a STATE_EXN_TYPE (failwith e1)) H :=
  fun e1 e a _ hc he => Aux.MCUPartA.ta_raiseF e1 e a hc he

/- HOL4: ⊢ ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  bind_names = [] ⇒
  lookup_cons $var$(%%test_assumProg%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st'. a2 st' ⇒ EvalM ro (write_list [] [] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 state)) H) ⇒
  (∀st'. a1 ∧ (CONTAINER (x1 st = (M_failure Subscript,st')) ⇒ a2 st')) ⇒
  EvalM ro env st (Handle exp1 [(Pcon (SOME $var$(%%test_assumProg%%state_exn%%Subscript%%)) [],exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Subscript x1 x2)) H -/
theorem EvalM_handle_Subscript {α δ : Type} [Nonempty α] [Nonempty δ]
    (ctor : «namespace».id modN conN) (env : sem_env v) (ro : Prop) (st : state_refs)
    (exp1 exp2 : ast.exp) (x1 : M state_refs α state_exn) (x2 : M state_refs α state_exn)
    (a1 : Prop) (a2 : state_refs → Prop) :
    ∀ (bind_names : List mlstring) (a : α → v → Prop) (H : (state_refs → hprop) × ffi_proj δ),
    ALL_DISTINCT bind_names →
    bind_names = [] →
    lookup_cons ctor env = some (0, ExnStamp 3) →
    (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
    (∀ st', a2 st' → EvalM ro (ml_monad_translator.write_list [] [] env) st' exp2
         (MONAD a STATE_EXN_TYPE (fun state => x2 state)) H) →
    (∀ st', a1 ∧ (CONTAINER (x1 st = (M_failure Subscript, st')) → a2 st')) →
    EvalM ro env st (Handle exp1 [(Pcon (some ctor) [], exp2)])
      (MONAD a STATE_EXN_TYPE (handle_Subscript x1 x2)) H :=
  fun _ _ _ _ _ hc h1 h2 h3 => Aux.MCUPartA.ta_handleS hc h1 h2 h3

/- HOL4: ⊢ ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  LENGTH bind_names = 1 ⇒
  lookup_cons $var$(%%test_assumProg%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st' e1 v1.
     LIST_TYPE CHAR e1 v1 ⇒
     a2 st' e1 ⇒
     EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 e1 state)) H) ⇒
  (∀st' e1. a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1),st')) ⇒ a2 st' e1)) ⇒
  EvalM ro env st
    (Handle exp1 [(Pcon (SOME $var$(%%test_assumProg%%state_exn%%Fail%%)) (MAP (λx. Pvar x) bind_names),exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H -/
theorem EvalM_handle_Fail {α δ : Type} [Nonempty α] [Nonempty δ] (ctor : «namespace».id modN conN)
    (env : sem_env v) (ro : Prop) (st : state_refs) (exp1 exp2 : ast.exp)
    (x1 : M state_refs α state_exn) (x2 : HOL.string → M state_refs α state_exn) (a1 : Prop)
    (a2 : state_refs → HOL.string → Prop) :
    ∀ (bind_names : List mlstring) (a : α → v → Prop) (H : (state_refs → hprop) × ffi_proj δ),
    ALL_DISTINCT bind_names →
    LENGTH bind_names = 1 →
    lookup_cons ctor env = some (1, ExnStamp 4) →
    (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
    (∀ st' e1 v1,
       LIST_TYPE CHAR e1 v1 →
       a2 st' e1 →
       EvalM ro (ml_monad_translator.write_list bind_names [v1] env) st' exp2
         (MONAD a STATE_EXN_TYPE (fun state => x2 e1 state)) H) →
    (∀ st' e1, a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1), st')) → a2 st' e1)) →
    EvalM ro env st
      (Handle exp1 [(Pcon (some ctor) (MAP (fun x => Pvar x) bind_names), exp2)])
      (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H :=
  fun _ _ _ hd hl hc h1 h2 h3 => Aux.MCUPartA.ta_handleF hd hl hc h1 h2 h3

end test_assumProg
