import CakeML.Translator.Monadic.Examples.PolyArraySortProg
import CakeML.Aux.MCUPartA.ExSort

namespace poly_array_sortProg
open HOL mlstring semanticPrimitives
open ml_translator hiding Eq And
open ast «namespace» ml_prog cfHeapsBase set_sep ml_monadBase ml_monad_translatorBase
open ml_monad_translator (EvalM MONAD PURE EqSt ArrowP ArrowM)

/- HOL4: ⊢ (PAIR_TYPE a b --> b) SND snd_v -/
theorem snd_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) b Prod.snd snd_v := Aux.MCUPartA.so_snd a b

/- HOL4: ⊢ (LIST_TYPE a --> (a --> a --> BOOL) --> EXC_TYPE (LIST_TYPE a) STATE_EXN_TYPE) run_quicksort run_quicksort_v -/
theorem run_quicksort_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (Arrow a (Arrow a BOOL)) (EXC_TYPE (LIST_TYPE a) STATE_EXN_TYPE))
      run_quicksort run_quicksort_v := Aux.MCUPartA.so_run a

/- HOL4: ⊢ (STATE_REFS_TYPE a --> LIST_TYPE a) state_refs_arr recordtypestate_refsseldefarr_v -/
theorem recordtypestate_refsseldefarr_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (STATE_REFS_TYPE a) (LIST_TYPE a) state_refs.arr recordtypestate_refsseldefarr_v := Aux.MCUPartA.so_refs a

/- HOL4: ⊢ ((LIST_TYPE a --> LIST_TYPE b) --> STATE_REFS_TYPE a --> STATE_REFS_TYPE b) arr_fupd
  recordtypestate_refsseldefarr_fupd_v -/
theorem recordtypestate_refsseldefarr_fupd_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow (LIST_TYPE a) (LIST_TYPE b)) (Arrow (STATE_REFS_TYPE a) (STATE_REFS_TYPE b))
      state_refs.arr_fupd recordtypestate_refsseldefarr_fupd_v := Aux.MCUPartA.so_refsF a b

/- HOL4: ⊢ (INIT_STATE_TYPE a --> LIST_TYPE a) init_state_arr recordtypeinit_stateseldefarr_v -/
theorem recordtypeinit_stateseldefarr_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (INIT_STATE_TYPE a) (LIST_TYPE a) init_state.arr recordtypeinit_stateseldefarr_v := Aux.MCUPartA.so_init a

/- HOL4: ⊢ ((LIST_TYPE a --> LIST_TYPE b) --> INIT_STATE_TYPE a --> INIT_STATE_TYPE b) arr_fupd
  recordtypeinit_stateseldefarr_fupd_v -/
theorem recordtypeinit_stateseldefarr_fupd_v_thm {α β : Type} [Nonempty α] [Nonempty β]
    (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow (LIST_TYPE a) (LIST_TYPE b)) (Arrow (INIT_STATE_TYPE a) (INIT_STATE_TYPE b))
      init_state.arr_fupd recordtypeinit_stateseldefarr_fupd_v := Aux.MCUPartA.so_initF a b

/- HOL4: ⊢ (LIST_TYPE a --> NUM) LENGTH length_v -/
theorem length_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (LIST_TYPE a) NUM LENGTH length_v := fun xs => Aux.MCUPartA.so_length a xs

/- HOL4: ⊢ (PAIR_TYPE a b --> a) FST fst_v -/
theorem fst_v_thm {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) a Prod.fst fst_v := Aux.MCUPartA.so_fst a b

/- HOL4: ⊢ ∀a H.
  lookup_cons $var$(%%poly_array_sortProg%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%poly_array_sortProg%%state_exn%%Subscript%%)) []))
    (MONAD a STATE_EXN_TYPE raise_Subscript) H -/
theorem EvalM_raise_Subscript {α δ σ : Type} [Nonempty α] [Nonempty δ] [Nonempty σ]
    (ctor : «namespace».id modN conN) (env : sem_env v) (ro : Prop) (st : σ) :
    ∀ (a : α → v → Prop) (H : (σ → hprop) × ffi_proj δ),
    lookup_cons ctor env = some (0, ExnStamp 3) →
    EvalM ro env st (Raise (Con (some ctor) []))
      (MONAD a STATE_EXN_TYPE raise_Subscript) H := fun a _ hc => Aux.MCUPartA.so_raiseS a hc

/- HOL4: ⊢ ∀e1 _expr1 a H.
  lookup_cons $var$(%%poly_array_sortProg%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  Eval env _expr1 (LIST_TYPE CHAR e1) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%poly_array_sortProg%%state_exn%%Fail%%)) [_expr1]))
    (MONAD a STATE_EXN_TYPE (raise_Fail e1)) H -/
theorem EvalM_raise_Fail {α δ σ : Type} [Nonempty α] [Nonempty δ] [Nonempty σ]
    (ctor : «namespace».id modN conN) (env : sem_env v) (ro : Prop) (st : σ) :
    ∀ (e1 : HOL.string) (_expr1 : ast.exp) (a : α → v → Prop) (H : (σ → hprop) × ffi_proj δ),
    lookup_cons ctor env = some (1, ExnStamp 4) →
    Eval env _expr1 (LIST_TYPE CHAR e1) →
    EvalM ro env st (Raise (Con (some ctor) [_expr1]))
      (MONAD a STATE_EXN_TYPE (raise_Fail e1)) H := fun e1 e a _ hc he => Aux.MCUPartA.so_raiseF e1 e a hc he

/- HOL4: ⊢ ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  bind_names = [] ⇒
  lookup_cons $var$(%%poly_array_sortProg%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st'. a2 st' ⇒ EvalM ro (write_list [] [] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 state)) H) ⇒
  (∀st'. a1 ∧ (CONTAINER (x1 st = (M_failure Subscript,st')) ⇒ a2 st')) ⇒
  EvalM ro env st (Handle exp1 [(Pcon (SOME $var$(%%poly_array_sortProg%%state_exn%%Subscript%%)) [],exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Subscript x1 x2)) H -/
theorem EvalM_handle_Subscript {α δ σ : Type} [Nonempty α] [Nonempty δ] [Nonempty σ]
    (ctor : «namespace».id modN conN) (env : sem_env v) (ro : Prop) (st : σ) (exp1 exp2 : ast.exp)
    (x1 : M σ α state_exn) (x2 : M σ α state_exn) (a1 : Prop) (a2 : σ → Prop) :
    ∀ (bind_names : List mlstring) (a : α → v → Prop) (H : (σ → hprop) × ffi_proj δ),
    ALL_DISTINCT bind_names →
    bind_names = [] →
    lookup_cons ctor env = some (0, ExnStamp 3) →
    (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
    (∀ st', a2 st' → EvalM ro (ml_monad_translator.write_list [] [] env) st' exp2
         (MONAD a STATE_EXN_TYPE (fun state => x2 state)) H) →
    (∀ st', a1 ∧ (CONTAINER (x1 st = (M_failure Subscript, st')) → a2 st')) →
    EvalM ro env st (Handle exp1 [(Pcon (some ctor) [], exp2)])
      (MONAD a STATE_EXN_TYPE (handle_Subscript x1 x2)) H :=
  fun _ _ _ _ _ hc h1 h2 h3 => Aux.MCUPartA.so_handleS hc h1 h2 h3

/- HOL4: ⊢ ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  LENGTH bind_names = 1 ⇒
  lookup_cons $var$(%%poly_array_sortProg%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st' e1 v1.
     LIST_TYPE CHAR e1 v1 ⇒
     a2 st' e1 ⇒
     EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 e1 state)) H) ⇒
  (∀st' e1. a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1),st')) ⇒ a2 st' e1)) ⇒
  EvalM ro env st
    (Handle exp1 [(Pcon (SOME $var$(%%poly_array_sortProg%%state_exn%%Fail%%)) (MAP (λx. Pvar x) bind_names),exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H -/
theorem EvalM_handle_Fail {α δ σ : Type} [Nonempty α] [Nonempty δ] [Nonempty σ]
    (ctor : «namespace».id modN conN) (env : sem_env v) (ro : Prop) (st : σ) (exp1 exp2 : ast.exp)
    (x1 : M σ α state_exn) (x2 : HOL.string → M σ α state_exn) (a1 : Prop)
    (a2 : σ → HOL.string → Prop) :
    ∀ (bind_names : List mlstring) (a : α → v → Prop) (H : (σ → hprop) × ffi_proj δ),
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
  fun _ _ _ hd hl hc h1 h2 h3 => Aux.MCUPartA.so_handleF hd hl hc h1 h2 h3

/- HOL4: lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
  nsLookup env.v (Short «arr») = SOME init_arr,
  Eval env nexp (NUM n),
  Eval env xexp (a x)
⊢ EvalM ro env st (App Aupdate [App Opderef [Var (Short «arr»)]; nexp; xexp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (update_arr n x)) ((λrefs. RARRAY_REL a init_arr refs.arr * emp),p) -/
theorem arr_update_thm {α φ : Type} [Nonempty α] [Nonempty φ] (ro : Prop) (st : state_refs α)
    (p : ffi_proj φ) (a : α → v → Prop) (init_arr : v) (env : sem_env v) (n : Nat) (nexp : ast.exp)
    (x : α) (xexp : ast.exp) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "arr")) = some init_arr →
    Eval env nexp (NUM n) →
    Eval env xexp (a x) →
    EvalM ro env st (App Aupdate [App Opderef [Var (Short (mlit "arr"))], nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_arr n x))
      ((fun refs => STAR (RARRAY_REL a init_arr refs.arr) emp), p) := Aux.MCUPartA.so_update

/- HOL4: lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3),
  nsLookup env.v (Short «arr») = SOME init_arr
⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Asub [App Opderef [Var (Short «arr»)]; nexp]) (MONAD a STATE_EXN_TYPE (arr_sub n))
  ((λrefs. RARRAY_REL a init_arr refs.arr * emp),p) -/
theorem arr_sub_thm {α φ : Type} [Nonempty α] [Nonempty φ] (ro : Prop) (st : state_refs α)
    (p : ffi_proj φ) (a : α → v → Prop) (init_arr : v) (env : sem_env v) (n : Nat) (nexp : ast.exp) :
    lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3) →
    nsLookup env.v (Short (mlit "arr")) = some init_arr →
    Eval env nexp (NUM n) →
    EvalM ro env st (App Asub [App Opderef [Var (Short (mlit "arr"))], nexp])
      (MONAD a STATE_EXN_TYPE (arr_sub n))
      ((fun refs => STAR (RARRAY_REL a init_arr refs.arr) emp), p) := Aux.MCUPartA.so_sub

/- HOL4: ⊢ ∀x env.
  nsLookup env.v (Short «arr») = SOME init_arr ⇒
  EvalM ro env st (App Alength [App Opderef [Var (Short «arr»)]]) (MONAD NUM STATE_EXN_TYPE arr_length)
    ((λrefs. RARRAY_REL a init_arr refs.arr * emp),p) -/
theorem arr_length_thm {α δ φ : Type} [Nonempty α] [Nonempty δ] [Nonempty φ] (ro : Prop)
    (st : state_refs α) (p : ffi_proj φ) (a : α → v → Prop) (init_arr : v) :
    ∀ (_x : δ) (env : sem_env v),
    nsLookup env.v (Short (mlit "arr")) = some init_arr →
    EvalM ro env st (App Alength [App Opderef [Var (Short (mlit "arr"))]])
      (MONAD NUM STATE_EXN_TYPE arr_length)
      ((fun refs => STAR (RARRAY_REL a init_arr refs.arr) emp), p) := fun _ _ hv => Aux.MCUPartA.so_len hv

/- HOL4: nsLookup env.v (Short «arr») = SOME init_arr
⊢ Eval env nexp (NUM n) ⇒
Eval env xexp (a x) ⇒
EvalM ro env st (App Opassign [Var (Short «arr»); App Aalloc [nexp; xexp]])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_arr n x)) ((λrefs. RARRAY_REL a init_arr refs.arr * emp),p) -/
theorem arr_alloc_thm {α φ : Type} [Nonempty α] [Nonempty φ] (ro : Prop) (st : state_refs α)
    (p : ffi_proj φ) (a : α → v → Prop) (init_arr : v) (env : sem_env v) (n : Nat) (nexp : ast.exp)
    (x : α) (xexp : ast.exp) :
    nsLookup env.v (Short (mlit "arr")) = some init_arr →
    Eval env nexp (NUM n) →
    Eval env xexp (a x) →
    EvalM ro env st (App Opassign [Var (Short (mlit "arr")), App Aalloc [nexp, xexp]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_arr n x))
      ((fun refs => STAR (RARRAY_REL a init_arr refs.arr) emp), p) := Aux.MCUPartA.so_alloc

end poly_array_sortProg
