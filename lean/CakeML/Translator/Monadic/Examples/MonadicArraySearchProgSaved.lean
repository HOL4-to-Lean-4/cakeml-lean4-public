import CakeML.Translator.Monadic.Examples.MonadicArraySearchProg
import CakeML.Aux.MCUPartA.ExSearch

namespace monadic_array_searchProg
open HOL mlstring semanticPrimitives
open ml_translator hiding Eq And
open ast «namespace» ml_prog cfHeapsBase set_sep ml_monadBase ml_monad_translatorBase
open ml_monad_translator (EvalM MONAD PURE EqSt ArrowP ArrowM)

/- HOL4: ⊢ ArrowP F (STATE_ARRAY,p) (PURE NUM) (MONAD (OPTION_TYPE NUM) STATE_EXN_TYPE) linear_search linear_search_v -/
theorem linear_search_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_ARRAY, p) (PURE NUM)
      (MONAD (OPTION_TYPE NUM) STATE_EXN_TYPE)
      linear_search linear_search_v := Aux.MCUPartA.se_linearP p

/- HOL4: ⊢ ArrowP F (STATE_ARRAY,p) (PURE NUM) (ArrowM F (STATE_ARRAY,p) (PURE NUM) (MONAD (OPTION_TYPE NUM) STATE_EXN_TYPE))
  linear_search_aux linear_search_aux_v -/
theorem linear_search_aux_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_ARRAY, p) (PURE NUM)
      (ArrowM False (STATE_ARRAY, p) (PURE NUM)
      (MONAD (OPTION_TYPE NUM) STATE_EXN_TYPE))
      linear_search_aux linear_search_aux_v :=
  Aux.MCUPartA.arrP2 fun x st i => Aux.MCUPartA.se_linear p x _ st i rfl

/- HOL4: ⊢ ∀a H.
  lookup_cons $var$(%%monadic_array_searchProg%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%monadic_array_searchProg%%state_exn%%Subscript%%)) []))
    (MONAD a STATE_EXN_TYPE raise_Subscript) H -/
theorem EvalM_raise_Subscript {α δ : Type} [Nonempty α] [Nonempty δ]
    (ctor : «namespace».id modN conN) (env : sem_env v) (ro : Prop) (st : state_array) :
    ∀ (a : α → v → Prop) (H : (state_array → hprop) × ffi_proj δ),
    lookup_cons ctor env = some (0, ExnStamp 3) →
    EvalM ro env st (Raise (Con (some ctor) []))
      (MONAD a STATE_EXN_TYPE raise_Subscript) H := fun a _ hc => Aux.MCUPartA.se_raise a hc

/- HOL4: ⊢ ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  bind_names = [] ⇒
  lookup_cons $var$(%%monadic_array_searchProg%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st'. a2 st' ⇒ EvalM ro (write_list [] [] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 state)) H) ⇒
  (∀st'. a1 ∧ (CONTAINER (x1 st = (M_failure Subscript,st')) ⇒ a2 st')) ⇒
  EvalM ro env st (Handle exp1 [(Pcon (SOME $var$(%%monadic_array_searchProg%%state_exn%%Subscript%%)) [],exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Subscript x1 x2)) H -/
theorem EvalM_handle_Subscript {α δ : Type} [Nonempty α] [Nonempty δ]
    (ctor : «namespace».id modN conN) (env : sem_env v) (ro : Prop) (st : state_array)
    (exp1 exp2 : ast.exp) (x1 : M state_array α state_exn) (x2 : M state_array α state_exn)
    (a1 : Prop) (a2 : state_array → Prop) :
    ∀ (bind_names : List mlstring) (a : α → v → Prop) (H : (state_array → hprop) × ffi_proj δ),
    ALL_DISTINCT bind_names →
    bind_names = [] →
    lookup_cons ctor env = some (0, ExnStamp 3) →
    (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
    (∀ st', a2 st' → EvalM ro (ml_monad_translator.write_list [] [] env) st' exp2
         (MONAD a STATE_EXN_TYPE (fun state => x2 state)) H) →
    (∀ st', a1 ∧ (CONTAINER (x1 st = (M_failure Subscript, st')) → a2 st')) →
    EvalM ro env st (Handle exp1 [(Pcon (some ctor) [], exp2)])
      (MONAD a STATE_EXN_TYPE (handle_Subscript x1 x2)) H :=
  fun _ _ _ _ _ hc h1 h2 h3 => Aux.MCUPartA.se_handle hc h1 h2 h3

/- HOL4: ⊢ ArrowP F (STATE_ARRAY,p) (PURE NUM) (MONAD (OPTION_TYPE NUM) STATE_EXN_TYPE) binary_search binary_search_v -/
theorem binary_search_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_ARRAY, p) (PURE NUM)
      (MONAD (OPTION_TYPE NUM) STATE_EXN_TYPE)
      binary_search binary_search_v := Aux.MCUPartA.se_binaryP p

/- HOL4: ⊢ ArrowP F (STATE_ARRAY,p) (PURE NUM)
  (ArrowM F (STATE_ARRAY,p) (PURE NUM) (ArrowM F (STATE_ARRAY,p) (PURE NUM) (MONAD (OPTION_TYPE NUM) STATE_EXN_TYPE)))
  binary_search_aux binary_search_aux_v -/
theorem binary_search_aux_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (STATE_ARRAY, p) (PURE NUM)
      (ArrowM False (STATE_ARRAY, p) (PURE NUM)
      (ArrowM False (STATE_ARRAY, p) (PURE NUM)
      (MONAD (OPTION_TYPE NUM) STATE_EXN_TYPE)))
      binary_search_aux binary_search_aux_v :=
  Aux.MCUPartA.arrP3 fun x st i j => Aux.MCUPartA.se_binary p x _ st i j rfl

/- HOL4: lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
  nsLookup env.v (Short «arr») = SOME rarray_init_arr_ref,
  Eval env nexp (NUM n),
  Eval env xexp (NUM x)
⊢ EvalM ro env st (App Aupdate [App Opderef [Var (Short «arr»)]; nexp; xexp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (update_arr n x)) ((λrefs. RARRAY_REL NUM rarray_init_arr_ref refs.arr * emp),p) -/
theorem arr_update_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_array) (p : ffi_proj φ)
    (env : sem_env v) (n : Nat) (nexp : ast.exp) (x : Nat) (xexp : ast.exp) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "arr")) = some rarray_init_arr_ref →
    Eval env nexp (NUM n) →
    Eval env xexp (NUM x) →
    EvalM ro env st (App Aupdate [App Opderef [Var (Short (mlit "arr"))], nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_arr n x))
      ((fun refs => STAR (RARRAY_REL NUM rarray_init_arr_ref refs.arr) emp), p) := Aux.MCUPartA.se_update

/- HOL4: lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
  nsLookup env.v (Short «arr») = SOME rarray_init_arr_ref
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Asub [App Opderef [Var (Short «arr»)]; nexp]) (MONAD NUM STATE_EXN_TYPE (arr_sub n))
  ((λrefs. RARRAY_REL NUM rarray_init_arr_ref refs.arr * emp),p) -/
theorem arr_sub_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_array) (p : ffi_proj φ)
    (env : sem_env v) (n : Nat) (nexp : ast.exp) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "arr")) = some rarray_init_arr_ref →
    Eval env nexp (NUM n) →
    EvalM ro env st (App Asub [App Opderef [Var (Short (mlit "arr"))], nexp])
      (MONAD NUM STATE_EXN_TYPE (arr_sub n))
      ((fun refs => STAR (RARRAY_REL NUM rarray_init_arr_ref refs.arr) emp), p) := Aux.MCUPartA.se_sub

/- HOL4: ⊢ ∀x env.
  nsLookup env.v (Short «arr») = SOME rarray_init_arr_ref ⇒
  EvalM ro env st (App Alength [App Opderef [Var (Short «arr»)]]) (MONAD NUM STATE_EXN_TYPE arr_length)
    ((λrefs. RARRAY_REL NUM rarray_init_arr_ref refs.arr * emp),p) -/
theorem arr_length_thm {δ φ : Type} [Nonempty δ] [Nonempty φ] (ro : Prop) (st : state_array)
    (p : ffi_proj φ) :
    ∀ (_x : δ) (env : sem_env v),
    nsLookup env.v (Short (mlit "arr")) = some rarray_init_arr_ref →
    EvalM ro env st (App Alength [App Opderef [Var (Short (mlit "arr"))]])
      (MONAD NUM STATE_EXN_TYPE arr_length)
      ((fun refs => STAR (RARRAY_REL NUM rarray_init_arr_ref refs.arr) emp), p) := fun _ _ hv => Aux.MCUPartA.se_len hv

/- HOL4: nsLookup env.v (Short «arr») = SOME rarray_init_arr_ref
⊢ Eval env nexp (NUM n) ⇒
Eval env xexp (NUM x) ⇒
EvalM ro env st (App Opassign [Var (Short «arr»); App Aalloc [nexp; xexp]])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_arr n x)) ((λrefs. RARRAY_REL NUM rarray_init_arr_ref refs.arr * emp),p) -/
theorem arr_alloc_thm {φ : Type} [Nonempty φ] (ro : Prop) (st : state_array) (p : ffi_proj φ)
    (env : sem_env v) (n : Nat) (nexp : ast.exp) (x : Nat) (xexp : ast.exp) :
    nsLookup env.v (Short (mlit "arr")) = some rarray_init_arr_ref →
    Eval env nexp (NUM n) →
    Eval env xexp (NUM x) →
    EvalM ro env st (App Opassign [Var (Short (mlit "arr")), App Aalloc [nexp, xexp]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_arr n x))
      ((fun refs => STAR (RARRAY_REL NUM rarray_init_arr_ref refs.arr) emp), p) := Aux.MCUPartA.se_alloc

end monadic_array_searchProg
