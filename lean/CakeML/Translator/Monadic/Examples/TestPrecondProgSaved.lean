import CakeML.Translator.Monadic.Examples.TestPrecondProg
import CakeML.Aux.MCUPartA.ExPrecond

namespace test_precondProg
open HOL mlstring semanticPrimitives
open ml_translator hiding Eq And
open ast «namespace» ml_prog cfHeapsBase set_sep ml_monadBase ml_monad_translatorBase
open ml_monad_translator (EvalM MONAD PURE EqSt ArrowP ArrowM)

/- HOL4: PRECONDITION (tree_suml_side a2 a3)
⊢ ArrowP F (STATE_REFS,p) (EqSt (PURE (Eq (LIST_TYPE TREE_TYPE) a3)) a2) (MONAD NUM STATE_EXN_TYPE) tree_suml tree_suml_v -/
theorem tree_suml_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) (a2 : state_refs) (a3 : List tree) :
    PRECONDITION (tree_suml_side a2 a3) →
    ArrowP False (STATE_REFS, p) (EqSt (PURE (ml_translator.Eq (LIST_TYPE TREE_TYPE) a3)) a2)
      (MONAD NUM STATE_EXN_TYPE)
      tree_suml tree_suml_v := fun h =>
  Aux.MCUPartA.arrEqSt (Aux.MCUPartA.tp_sumList p a2 a3 (fun t _ => Aux.MCUPartA.tp_sum p a2 t) h a2)

/- HOL4: PRECONDITION (tree_suml_1_side a2 a3)
⊢ ArrowP F (STATE_REFS,p) (EqSt (PURE (Eq (LIST_TYPE TREE_TYPE) a3)) a2) (MONAD NUM STATE_EXN_TYPE) tree_suml
  tree_suml_1_v -/
theorem tree_suml_1_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) (a2 : state_refs)
    (a3 : List tree) :
    PRECONDITION (tree_suml_1_side a2 a3) →
    ArrowP False (STATE_REFS, p) (EqSt (PURE (ml_translator.Eq (LIST_TYPE TREE_TYPE) a3)) a2)
      (MONAD NUM STATE_EXN_TYPE)
      tree_suml tree_suml_1_v := fun h =>
  Aux.MCUPartA.arrEqSt (Aux.MCUPartA.tp_sumList1 p a2 a3 (fun t _ => Aux.MCUPartA.tp_sum1 p a2 t) h a2)

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE (LIST_TYPE TREE_TYPE)) (MONAD NUM STATE_EXN_TYPE) tree_suml2 tree_suml2_v -/
theorem tree_suml2_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE (LIST_TYPE TREE_TYPE))
      (MONAD NUM STATE_EXN_TYPE)
      tree_suml2 tree_suml2_v :=
  Aux.MCUPartA.arrP fun ts st => Aux.MCUPartA.tp_sumList2 p ts (fun t _ => Aux.MCUPartA.tp_sum2 p t) st

/- HOL4: PRECONDITION (tree_sum_side a0 a1)
⊢ ArrowP F (STATE_REFS,p) (EqSt (PURE (Eq TREE_TYPE a1)) a0) (MONAD NUM STATE_EXN_TYPE) tree_sum tree_sum_v -/
theorem tree_sum_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) (a0 : state_refs) (a1 : tree) :
    PRECONDITION (tree_sum_side a0 a1) →
    ArrowP False (STATE_REFS, p) (EqSt (PURE (ml_translator.Eq TREE_TYPE a1)) a0)
      (MONAD NUM STATE_EXN_TYPE)
      tree_sum tree_sum_v := fun h => Aux.MCUPartA.arrEqSt (Aux.MCUPartA.tp_sum p a0 a1 h a0)

/- HOL4: PRECONDITION (tree_sum_1_side a0 a1)
⊢ ArrowP F (STATE_REFS,p) (EqSt (PURE (Eq TREE_TYPE a1)) a0) (MONAD NUM STATE_EXN_TYPE) tree_sum tree_sum_1_v -/
theorem tree_sum_1_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) (a0 : state_refs) (a1 : tree) :
    PRECONDITION (tree_sum_1_side a0 a1) →
    ArrowP False (STATE_REFS, p) (EqSt (PURE (ml_translator.Eq TREE_TYPE a1)) a0)
      (MONAD NUM STATE_EXN_TYPE)
      tree_sum tree_sum_1_v := fun h => Aux.MCUPartA.arrEqSt (Aux.MCUPartA.tp_sum1 p a0 a1 h a0)

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE TREE_TYPE) (MONAD NUM STATE_EXN_TYPE) tree_sum2 tree_sum2_v -/
theorem tree_sum2_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE TREE_TYPE)
      (MONAD NUM STATE_EXN_TYPE)
      tree_sum2 tree_sum2_v := Aux.MCUPartA.arrP fun t st => Aux.MCUPartA.tp_sum2 p t st

/- HOL4: PRECONDITION (tl_side v)
⊢ (Eq (LIST_TYPE a) v --> LIST_TYPE a) TL tl_v -/
theorem tl_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) (v : List α) :
    PRECONDITION (tl_side v) →
    Arrow (ml_translator.Eq (LIST_TYPE a) v) (LIST_TYPE a) TL tl_v :=
  fun h => Aux.MCUPartA.eqArr1 (Aux.MCUPartA.tp_tl a h)

/- HOL4: lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
  nsLookup env.v (Short «the_num_array») = SOME rarray_init_the_num_array_ref,
  Eval env nexp (NUM n),
  Eval env xexp (NUM x)
⊢ EvalM ro env st (App Aupdate [App Opderef [Var (Short «the_num_array»)]; nexp; xexp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (update_the_num_array n x)) (STATE_REFS,p) -/
theorem the_num_array_update_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs)
    (p : ffi_proj φ) (env : sem_env v) (n : Nat) (nexp : ast.exp) (x : Nat) (xexp : ast.exp) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "the_num_array")) = some rarray_init_the_num_array_ref →
    Eval env nexp (NUM n) →
    Eval env xexp (NUM x) →
    EvalM ro env st (App Aupdate [App Opderef [Var (Short (mlit "the_num_array"))], nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_the_num_array n x)) (STATE_REFS, p) := Aux.MCUPartA.tp_nUpdate

/- HOL4: lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
  nsLookup env.v (Short «the_num_array») = SOME rarray_init_the_num_array_ref
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Asub [App Opderef [Var (Short «the_num_array»)]; nexp])
  (MONAD NUM STATE_EXN_TYPE (the_num_array_sub n)) (STATE_REFS,p) -/
theorem the_num_array_sub_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs)
    (p : ffi_proj φ) (env : sem_env v) (n : Nat) (nexp : ast.exp) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "the_num_array")) = some rarray_init_the_num_array_ref →
    Eval env nexp (NUM n) →
    EvalM ro env st (App Asub [App Opderef [Var (Short (mlit "the_num_array"))], nexp])
      (MONAD NUM STATE_EXN_TYPE (the_num_array_sub n)) (STATE_REFS, p) := Aux.MCUPartA.tp_nSub

/- HOL4: ⊢ ∀x env.
  nsLookup env.v (Short «the_num_array») = SOME rarray_init_the_num_array_ref ⇒
  EvalM ro env st (App Alength [App Opderef [Var (Short «the_num_array»)]])
    (MONAD NUM STATE_EXN_TYPE the_num_array_length) (STATE_REFS,p) -/
theorem the_num_array_length_thm {δ φ : Type} [Nonempty δ] [Nonempty φ] (ro : Prop)
    (st : state_refs) (p : ffi_proj φ) :
    ∀ (_x : δ) (env : sem_env v),
    nsLookup env.v (Short (mlit "the_num_array")) = some rarray_init_the_num_array_ref →
    EvalM ro env st (App Alength [App Opderef [Var (Short (mlit "the_num_array"))]])
      (MONAD NUM STATE_EXN_TYPE the_num_array_length) (STATE_REFS, p) := fun _ _ hv => Aux.MCUPartA.tp_nLen hv

/- HOL4: nsLookup env.v (Short «the_num_array») = SOME rarray_init_the_num_array_ref
⊢ Eval env nexp (NUM n) ⇒
Eval env xexp (NUM x) ⇒
EvalM ro env st (App Opassign [Var (Short «the_num_array»); App Aalloc [nexp; xexp]])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_the_num_array n x)) (STATE_REFS,p) -/
theorem the_num_array_alloc_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs)
    (p : ffi_proj φ) (env : sem_env v) (n : Nat) (nexp : ast.exp) (x : Nat) (xexp : ast.exp) :
    nsLookup env.v (Short (mlit "the_num_array")) = some rarray_init_the_num_array_ref →
    Eval env nexp (NUM n) →
    Eval env xexp (NUM x) →
    EvalM ro env st (App Opassign [Var (Short (mlit "the_num_array")), App Aalloc [nexp, xexp]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_the_num_array n x)) (STATE_REFS, p) := Aux.MCUPartA.tp_nAlloc

/- HOL4: lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
  nsLookup env.v (Short «the_int_array») = SOME rarray_init_the_int_array_ref,
  Eval env nexp (NUM n),
  Eval env xexp (INT x)
⊢ EvalM ro env st (App Aupdate [App Opderef [Var (Short «the_int_array»)]; nexp; xexp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (update_the_int_array n x)) (STATE_REFS,p) -/
theorem the_int_array_update_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs)
    (p : ffi_proj φ) (env : sem_env v) (n : Nat) (nexp : ast.exp) (x : Int) (xexp : ast.exp) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "the_int_array")) = some rarray_init_the_int_array_ref →
    Eval env nexp (NUM n) →
    Eval env xexp (INT x) →
    EvalM ro env st (App Aupdate [App Opderef [Var (Short (mlit "the_int_array"))], nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_the_int_array n x)) (STATE_REFS, p) := Aux.MCUPartA.tp_iUpdate

/- HOL4: lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
  nsLookup env.v (Short «the_int_array») = SOME rarray_init_the_int_array_ref
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Asub [App Opderef [Var (Short «the_int_array»)]; nexp])
  (MONAD INT STATE_EXN_TYPE (the_int_array_sub n)) (STATE_REFS,p) -/
theorem the_int_array_sub_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs)
    (p : ffi_proj φ) (env : sem_env v) (n : Nat) (nexp : ast.exp) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "the_int_array")) = some rarray_init_the_int_array_ref →
    Eval env nexp (NUM n) →
    EvalM ro env st (App Asub [App Opderef [Var (Short (mlit "the_int_array"))], nexp])
      (MONAD INT STATE_EXN_TYPE (the_int_array_sub n)) (STATE_REFS, p) := Aux.MCUPartA.tp_iSub

/- HOL4: ⊢ ∀x env.
  nsLookup env.v (Short «the_int_array») = SOME rarray_init_the_int_array_ref ⇒
  EvalM ro env st (App Alength [App Opderef [Var (Short «the_int_array»)]])
    (MONAD NUM STATE_EXN_TYPE the_int_array_length) (STATE_REFS,p) -/
theorem the_int_array_length_thm {δ φ : Type} [Nonempty δ] [Nonempty φ] (ro : Prop)
    (st : state_refs) (p : ffi_proj φ) :
    ∀ (_x : δ) (env : sem_env v),
    nsLookup env.v (Short (mlit "the_int_array")) = some rarray_init_the_int_array_ref →
    EvalM ro env st (App Alength [App Opderef [Var (Short (mlit "the_int_array"))]])
      (MONAD NUM STATE_EXN_TYPE the_int_array_length) (STATE_REFS, p) := fun _ _ hv => Aux.MCUPartA.tp_iLen hv

/- HOL4: nsLookup env.v (Short «the_int_array») = SOME rarray_init_the_int_array_ref
⊢ Eval env nexp (NUM n) ⇒
Eval env xexp (INT x) ⇒
EvalM ro env st (App Opassign [Var (Short «the_int_array»); App Aalloc [nexp; xexp]])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_the_int_array n x)) (STATE_REFS,p) -/
theorem the_int_array_alloc_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs)
    (p : ffi_proj φ) (env : sem_env v) (n : Nat) (nexp : ast.exp) (x : Int) (xexp : ast.exp) :
    nsLookup env.v (Short (mlit "the_int_array")) = some rarray_init_the_int_array_ref →
    Eval env nexp (NUM n) →
    Eval env xexp (INT x) →
    EvalM ro env st (App Opassign [Var (Short (mlit "the_int_array")), App Aalloc [nexp, xexp]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_the_int_array n x)) (STATE_REFS, p) := Aux.MCUPartA.tp_iAlloc

/- HOL4: ⊢ ∀x exp env.
  nsLookup env.v (Short «the_num») = SOME the_num ⇒
  CONTAINER T ⇒
  Eval env exp (NUM x) ⇒
  EvalM ro env st (App Opassign [Var (Short «the_num»); exp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (set_the_num x))
    (STATE_REFS,p) -/
theorem set_the_num_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ) :
    ∀ (x : Nat) (exp : ast.exp) (env : sem_env v),
    nsLookup env.v (Short (mlit "the_num")) = some the_num →
    CONTAINER True →
    Eval env exp (NUM x) →
    EvalM ro env st (App Opassign [Var (Short (mlit "the_num")), exp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (set_the_num x)) (STATE_REFS, p) :=
  fun _ _ _ h _ hx => Aux.MCUPartA.tp_set h hx

/- HOL4: ⊢ NUM ref_init_the_num ref_init_the_num_v -/
theorem ref_init_the_num_v_thm :
    NUM ref_init_the_num ref_init_the_num_v := rfl

/- HOL4: PRECONDITION (hd_side v)
⊢ (Eq (LIST_TYPE a) v --> a) HD hd_v -/
theorem hd_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) (v : List α) :
    PRECONDITION (hd_side v) →
    Arrow (ml_translator.Eq (LIST_TYPE a) v) a HD hd_v :=
  fun h => Aux.MCUPartA.eqArr1 (Aux.MCUPartA.tp_hd a h)

/- HOL4: ⊢ nsLookup env.v (Short «the_num») = SOME the_num ⇒
EvalM ro env st (App Opderef [Var (Short «the_num»)]) (MONAD NUM STATE_EXN_TYPE get_the_num) (STATE_REFS,p) -/
theorem get_the_num_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_refs) (p : ffi_proj φ)
    (env : sem_env v) :
    nsLookup env.v (Short (mlit "the_num")) = some the_num →
    EvalM ro env st (App Opderef [Var (Short (mlit "the_num"))])
      (MONAD NUM STATE_EXN_TYPE get_the_num) (STATE_REFS, p) := Aux.MCUPartA.tp_get

/- HOL4: PRECONDITION (f9_side a0 a1 a2)
⊢ ArrowP F (STATE_REFS,p) (PURE (Eq (LIST_TYPE c) a1))
  (ArrowM F (STATE_REFS,p) (EqSt (PURE (Eq (LIST_TYPE NUM) a2)) a0) (MONAD NUM STATE_EXN_TYPE)) f9 f9_v -/
theorem f9_v_thm {γ φ : Type} [Nonempty γ] [Nonempty φ] (c : γ → v → Prop) (p : ffi_proj φ)
    (a0 : state_refs) (a1 : List γ) (a2 : List Nat) :
    PRECONDITION (f9_side a0 a1 a2) →
    ArrowP False (STATE_REFS, p) (PURE (ml_translator.Eq (LIST_TYPE c) a1))
      (ArrowM False (STATE_REFS, p) (EqSt (PURE (ml_translator.Eq (LIST_TYPE NUM) a2)) a0)
      (MONAD NUM STATE_EXN_TYPE))
      f9 f9_v := fun h => Aux.MCUPartA.arrE2 (Aux.MCUPartA.tp_f9 p c h a1 a0)

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE (LIST_TYPE c)) (ArrowM F (STATE_REFS,p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE)) f8 f8_v -/
theorem f8_v_thm {γ φ : Type} [Nonempty γ] [Nonempty φ] (c : γ → v → Prop) (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE (LIST_TYPE c))
      (ArrowM False (STATE_REFS, p) (PURE NUM)
      (MONAD NUM STATE_EXN_TYPE))
      f8 f8_v := Aux.MCUPartA.arrP2 fun xs st n => Aux.MCUPartA.tp_f8 p c n xs st

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE NUM)
  (ArrowM F (STATE_REFS,p) (PURE NUM) (ArrowM F (STATE_REFS,p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE))) f7 f7_v -/
theorem f7_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE NUM)
      (ArrowM False (STATE_REFS, p) (PURE NUM)
      (ArrowM False (STATE_REFS, p) (PURE NUM)
      (MONAD NUM STATE_EXN_TYPE)))
      f7 f7_v := Aux.MCUPartA.arrP3 fun x st y z => Aux.MCUPartA.tp_f7 p x y z st

/- HOL4: PRECONDITION (f6_side st1 v1 v2)
⊢ ArrowP F (STATE_REFS,p) (PURE (Eq (LIST_TYPE a) v1))
  (ArrowM F (STATE_REFS,p) (EqSt (PURE (Eq NUM v2)) st1) (MONAD a STATE_EXN_TYPE)) f6 f6_v -/
theorem f6_v_thm {α φ : Type} [Nonempty α] [Nonempty φ] (a : α → v → Prop) (p : ffi_proj φ)
    (st1 : state_refs) (v1 : List α) (v2 : Nat) :
    PRECONDITION (f6_side st1 v1 v2) →
    ArrowP False (STATE_REFS, p) (PURE (ml_translator.Eq (LIST_TYPE a) v1))
      (ArrowM False (STATE_REFS, p) (EqSt (PURE (ml_translator.Eq NUM v2)) st1)
      (MONAD a STATE_EXN_TYPE))
      f6 f6_v := fun h => Aux.MCUPartA.arrE2 (Aux.MCUPartA.tp_f6 p a h)

/- HOL4: PRECONDITION (f5_side st1 v2 v3)
⊢ ArrowP F (STATE_REFS,p) (PURE (Eq (LIST_TYPE a) v2))
  (ArrowM F (STATE_REFS,p) (EqSt (PURE (Eq NUM v3)) st1) (MONAD a STATE_EXN_TYPE)) f5 f5_v -/
theorem f5_v_thm {α φ : Type} [Nonempty α] [Nonempty φ] (a : α → v → Prop) (p : ffi_proj φ)
    (st1 : state_refs) (v2 : List α) (v3 : Nat) :
    PRECONDITION (f5_side st1 v2 v3) →
    ArrowP False (STATE_REFS, p) (PURE (ml_translator.Eq (LIST_TYPE a) v2))
      (ArrowM False (STATE_REFS, p) (EqSt (PURE (ml_translator.Eq NUM v3)) st1)
      (MONAD a STATE_EXN_TYPE))
      f5 f5_v := fun h => Aux.MCUPartA.arrE2 (Aux.MCUPartA.tp_f5 p a h)

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE b) (MONAD b STATE_EXN_TYPE) f4 f4_v -/
theorem f4_v_thm {β φ : Type} [Nonempty β] [Nonempty φ] (b : β → v → Prop) (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE b)
      (MONAD b STATE_EXN_TYPE)
      f4 f4_v := Aux.MCUPartA.tp_f4 p b

/- HOL4: PRECONDITION (f3_side st1 v1)
⊢ ArrowP F (STATE_REFS,p) (EqSt (PURE (Eq (LIST_TYPE b) v1)) st1) (MONAD b STATE_EXN_TYPE) f3 f3_v -/
theorem f3_v_thm {β φ : Type} [Nonempty β] [Nonempty φ] (b : β → v → Prop) (p : ffi_proj φ)
    (st1 : state_refs) (v1 : List β) :
    PRECONDITION (f3_side st1 v1) →
    ArrowP False (STATE_REFS, p) (EqSt (PURE (ml_translator.Eq (LIST_TYPE b) v1)) st1)
      (MONAD b STATE_EXN_TYPE)
      f3 f3_v := fun h => Aux.MCUPartA.arrEqSt (Aux.MCUPartA.tp_f3 p b h st1)

/- HOL4: PRECONDITION (f2_side st1 v1 v2 v3)
⊢ ArrowP F (STATE_REFS,p) (PURE (Eq (LIST_TYPE NUM) v1))
  (ArrowM F (STATE_REFS,p) (PURE (Eq NUM v2))
     (ArrowM F (STATE_REFS,p) (EqSt (PURE (Eq NUM v3)) st1) (MONAD NUM STATE_EXN_TYPE))) f2 f2_v -/
theorem f2_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) (st1 : state_refs) (v1 : List Nat)
    (v2 v3 : Nat) :
    PRECONDITION (f2_side st1 v1 v2 v3) →
    ArrowP False (STATE_REFS, p) (PURE (ml_translator.Eq (LIST_TYPE NUM) v1))
      (ArrowM False (STATE_REFS, p) (PURE (ml_translator.Eq NUM v2))
      (ArrowM False (STATE_REFS, p) (EqSt (PURE (ml_translator.Eq NUM v3)) st1)
      (MONAD NUM STATE_EXN_TYPE)))
      f2 f2_v := fun h => Aux.MCUPartA.arrE3 (Aux.MCUPartA.tp_f2 p h v2 v3 st1)

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE NUM)
  (ArrowM F (STATE_REFS,p) (PURE NUM) (ArrowM F (STATE_REFS,p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE))) f1 f1_v -/
theorem f1_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE NUM)
      (ArrowM False (STATE_REFS, p) (PURE NUM)
      (ArrowM False (STATE_REFS, p) (PURE NUM)
      (MONAD NUM STATE_EXN_TYPE)))
      f1 f1_v := Aux.MCUPartA.arrP3 fun x st y z => Aux.MCUPartA.tp_f1 p x y z st

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE c) (MONAD NUM STATE_EXN_TYPE) f12 f12_v -/
theorem f12_v_thm {γ φ : Type} [Nonempty γ] [Nonempty φ] (c : γ → v → Prop) (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE c)
      (MONAD NUM STATE_EXN_TYPE)
      f12 f12_v := Aux.MCUPartA.tp_f12 p c

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE (LIST_TYPE c)) (MONAD NUM STATE_EXN_TYPE) f11 f11_v -/
theorem f11_v_thm {γ φ : Type} [Nonempty γ] [Nonempty φ] (c : γ → v → Prop) (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE (LIST_TYPE c))
      (MONAD NUM STATE_EXN_TYPE)
      f11 f11_v := Aux.MCUPartA.arrP fun xs st => Aux.MCUPartA.tp_f11 p c xs st

/- HOL4: ⊢ ArrowP F (STATE_REFS,p) (PURE a) (MONAD (LIST_TYPE CHAR) STATE_EXN_TYPE) f10 f10_v -/
theorem f10_v_thm {α φ : Type} [Nonempty α] [Nonempty φ] (a : α → v → Prop) (p : ffi_proj φ) :
    ArrowP False (STATE_REFS, p) (PURE a)
      (MONAD (LIST_TYPE CHAR) STATE_EXN_TYPE)
      f10 f10_v := Aux.MCUPartA.tp_f10 p a

/- HOL4: ⊢ ∀a H.
  lookup_cons $var$(%%test_precondProg%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%test_precondProg%%state_exn%%Subscript%%)) []))
    (MONAD a STATE_EXN_TYPE raise_Subscript) H -/
theorem EvalM_raise_Subscript {α δ : Type} [Nonempty α] [Nonempty δ]
    (ctor : «namespace».id modN conN) (env : sem_env v) (ro : Prop) (st : state_refs) :
    ∀ (a : α → v → Prop) (H : (state_refs → hprop) × ffi_proj δ),
    lookup_cons ctor env = some (0, ExnStamp 3) →
    EvalM ro env st (Raise (Con (some ctor) []))
      (MONAD a STATE_EXN_TYPE raise_Subscript) H := fun a _ hc => Aux.MCUPartA.tp_raiseS a hc

/- HOL4: ⊢ ∀e1 _expr1 a H.
  lookup_cons $var$(%%test_precondProg%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  Eval env _expr1 (LIST_TYPE CHAR e1) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%test_precondProg%%state_exn%%Fail%%)) [_expr1]))
    (MONAD a STATE_EXN_TYPE (failwith e1)) H -/
theorem EvalM_raise_Fail {α δ : Type} [Nonempty α] [Nonempty δ] (ctor : «namespace».id modN conN)
    (env : sem_env v) (ro : Prop) (st : state_refs) :
    ∀ (e1 : HOL.string) (_expr1 : ast.exp) (a : α → v → Prop) (H : (state_refs → hprop) × ffi_proj δ),
    lookup_cons ctor env = some (1, ExnStamp 4) →
    Eval env _expr1 (LIST_TYPE CHAR e1) →
    EvalM ro env st (Raise (Con (some ctor) [_expr1]))
      (MONAD a STATE_EXN_TYPE (failwith e1)) H :=
  fun e1 e a _ hc he => Aux.MCUPartA.tp_raiseF e1 e a hc he

/- HOL4: ⊢ ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  bind_names = [] ⇒
  lookup_cons $var$(%%test_precondProg%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st'. a2 st' ⇒ EvalM ro (write_list [] [] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 state)) H) ⇒
  (∀st'. a1 ∧ (CONTAINER (x1 st = (M_failure Subscript,st')) ⇒ a2 st')) ⇒
  EvalM ro env st (Handle exp1 [(Pcon (SOME $var$(%%test_precondProg%%state_exn%%Subscript%%)) [],exp2)])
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
  fun _ _ _ _ _ hc h1 h2 h3 => Aux.MCUPartA.tp_handleS hc h1 h2 h3

/- HOL4: ⊢ ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  LENGTH bind_names = 1 ⇒
  lookup_cons $var$(%%test_precondProg%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st' e1 v1.
     LIST_TYPE CHAR e1 v1 ⇒
     a2 st' e1 ⇒
     EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 e1 state)) H) ⇒
  (∀st' e1. a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1),st')) ⇒ a2 st' e1)) ⇒
  EvalM ro env st
    (Handle exp1 [(Pcon (SOME $var$(%%test_precondProg%%state_exn%%Fail%%)) (MAP (λx. Pvar x) bind_names),exp2)])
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
  fun _ _ _ hd hl hc h1 h2 h3 => Aux.MCUPartA.tp_handleF hd hl hc h1 h2 h3

/- HOL4: PRECONDITION (el_side v2 v1)
⊢ (Eq NUM v2 --> Eq (LIST_TYPE a) v1 --> a) EL el_v -/
theorem el_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) (v2 : Nat) (v1 : List α) :
    PRECONDITION (el_side v2 v1) →
    Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq (LIST_TYPE a) v1) a) EL el_v :=
  fun h => Aux.MCUPartA.eqStep (Aux.MCUPartA.tp_el a v2 v1 h) fun _ h => Aux.MCUPartA.eqArr1 h

end test_precondProg
