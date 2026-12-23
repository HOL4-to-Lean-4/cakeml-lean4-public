/-
  Auxiliary (certificates of the translated programs, part A): searching a resizeable array.
-/
import CakeML.Aux.MCUPartA.Monad
import CakeML.Translator.Monadic.Examples.MonadicArraySearchProg

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» ml_monadBase
open ml_monad_translatorBase ml_prog monadic_array_searchProg
open ml_monad_translator (EvalM MONAD PURE EqSt ArrowP ArrowM EvalM_R_Marray_update_subscript
  EvalM_R_Marray_sub_subscript EvalM_R_Marray_length EvalM_R_Marray_alloc)
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type} {ro : Prop} {p : ffi_proj φ} {env : sem_env v} {st : state_array}
  {H : (state_array → hprop) × ffi_proj φ}

/-- the heap predicate of the statements, with a trailing `emp` -/
abbrev seH (s : state_array) : hprop := STAR (RARRAY_REL NUM rarray_init_arr_ref s.arr) emp

theorem se_raise {ctor : «namespace».id modN conN} (a : α → v → Prop)
    (hc : lookup_cons ctor env = some (0, ExnStamp 3)) :
    EvalM ro env st (Raise (Con (some ctor) [])) (MONAD a STATE_EXN_TYPE raise_Subscript) H :=
  raise0M (x := .Subscript) rfl rfl hc

theorem se_handle {ctor : «namespace».id modN conN} {exp1 exp2 : exp} {a : α → v → Prop}
    {x1 x2 : M state_array α state_exn} {a1 : Prop} {a2 : state_array → Prop}
    (hc : lookup_cons ctor env = some (0, ExnStamp 3))
    (h1 : a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H)
    (h2 : ∀ t, a2 t → EvalM ro env t exp2 (MONAD a STATE_EXN_TYPE x2) H)
    (h3 : ∀ t, a1 ∧ (x1 st = (M_failure Subscript, t) → a2 t)) :
    EvalM ro env st (Handle exp1 [(Pcon (some ctor) [], exp2)]) (MONAD a STATE_EXN_TYPE (handle_Subscript x1 x2)) H := by
  refine handle0M (e0 := state_exn.Subscript) (x2 := x2) ?_ ?_ (fun _ h => h) ?_ hc h1 h2 h3
  · intro s t h; simp [handle_Subscript, h]
  · intro s h
    unfold handle_Subscript
    split
    · rename_i t e; exact absurd e (h t)
    · rfl
  · intro x w _ hn; cases x; exact absurd rfl hn

theorem se_update {n x : Nat} {e1 e2 : exp} (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3))
    (hv : nsLookup env.v (Short (mlit "arr")) = some rarray_init_arr_ref)
    (h1 : Eval env e1 (NUM n)) (h2 : Eval env e2 (NUM x)) :
    EvalM ro env st (App Aupdate [App Opderef [Var (Short (mlit "arr"))], e1, e2])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_arr n x)) (seH, p) :=
  EvalM_R_Marray_update_subscript ro st p (mlit "arr") rarray_init_arr_ref NUM STATE_EXN_TYPE (fun _ => emp)
    state_array.arr (fun x s => {s with arr := x}) Subscript env n x e2 e1 hv hc rfl (fun _ _ => rfl) (fun _ _ => rfl) h1 h2

theorem se_sub {n : Nat} {e : exp} (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3))
    (hv : nsLookup env.v (Short (mlit "arr")) = some rarray_init_arr_ref) (h : Eval env e (NUM n)) :
    EvalM ro env st (App Asub [App Opderef [Var (Short (mlit "arr"))], e])
      (MONAD NUM STATE_EXN_TYPE (arr_sub n)) (seH, p) :=
  EvalM_R_Marray_sub_subscript ro st p (mlit "arr") rarray_init_arr_ref NUM STATE_EXN_TYPE (fun _ => emp)
    state_array.arr Subscript env n e rfl hv hc h

theorem se_len (hv : nsLookup env.v (Short (mlit "arr")) = some rarray_init_arr_ref) :
    EvalM ro env st (App Alength [App Opderef [Var (Short (mlit "arr"))]])
      (MONAD NUM STATE_EXN_TYPE arr_length) (seH, p) :=
  EvalM_R_Marray_length ro st p (mlit "arr") rarray_init_arr_ref NUM STATE_EXN_TYPE (fun _ => emp)
    state_array.arr () env hv

theorem se_alloc {n x : Nat} {e1 e2 : exp} (hv : nsLookup env.v (Short (mlit "arr")) = some rarray_init_arr_ref)
    (h1 : Eval env e1 (NUM n)) (h2 : Eval env e2 (NUM x)) :
    EvalM ro env st (App Opassign [Var (Short (mlit "arr")), App Aalloc [e1, e2]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_arr n x)) (seH, p) :=
  EvalM_R_Marray_alloc ro st p (mlit "arr") rarray_init_arr_ref NUM STATE_EXN_TYPE (fun _ => emp)
    state_array.arr (fun x s => {s with arr := x}) n x env e1 e2 hv (fun _ _ => rfl) (fun _ _ => rfl) h1 h2

theorem se_subA {n : Nat} {e : exp} (hc : getName env.c (Short (mlit "Subscript")) = some (0, ExnStamp 3))
    (hv : getName env.v (Short (mlit "arr")) = some rarray_init_arr_ref) (h : Eval env e (NUM n)) :
    EvalM ro env st (App Asub [App Opderef [Var (Short (mlit "arr"))], e])
      (MONAD NUM STATE_EXN_TYPE (arr_sub n)) (STATE_ARRAY, p) :=
  swapH (G := seH) (fun _ => starEmp _) (se_sub (consL hc) (valL hv) h)

theorem se_lenA (hv : getName env.v (Short (mlit "arr")) = some rarray_init_arr_ref) :
    EvalM ro env st (App Alength [App Opderef [Var (Short (mlit "arr"))]])
      (MONAD NUM STATE_EXN_TYPE arr_length) (STATE_ARRAY, p) :=
  swapH (G := seH) (fun _ => starEmp _) (se_len (valL hv))

theorem se_none {A : α → v → Prop}
    (h : getName env.c (Short (mlit "None")) = some (0, TypeStamp (mlit "None") 2 0)) :
    Eval env (ast.Con (some (Short (mlit "None"))) []) (monadic_array_searchProg.OPTION_TYPE A none) := con0 h rfl
theorem se_some {A : α → v → Prop} {x : α} {a : exp}
    (h : getName env.c (Short (mlit "Some")) = some (1, TypeStamp (mlit "Some") 2 1)) (ha : Eval env a (A x)) :
    Eval env (ast.Con (some (Short (mlit "Some"))) [a]) (monadic_array_searchProg.OPTION_TYPE A (some x)) :=
  con1 h ha fun u hu => ⟨u, rfl, hu⟩

theorem se_eq (x i : Nat) : linear_search_aux x i = st_ex_bind arr_length fun n =>
    if i ≥ n then st_ex_return none else st_ex_bind (arr_sub i) fun y =>
      if y = x then st_ex_return (some i) else linear_search_aux x (i+1) := by
  funext s
  rw [linear_search_aux]
  by_cases h : i ≥ s.arr.length
  · simp only [st_ex_bind, arr_length, Marray_length, st_ex_return, if_pos h]
  · have e := Msub_eq s.arr i Subscript (Nat.lt_of_not_le h)
    simp only [st_ex_bind, arr_length, Marray_length, arr_sub, Marray_sub, if_neg h, e]
    split <;> rfl

theorem se_linear (p : ffi_proj φ) (x : Nat) : ∀ d (st : state_array) i, st.arr.length - i = d →
    Ap (NUM x) (MAp ro (STATE_ARRAY, p) st (NUM i)
      (MONAD (monadic_array_searchProg.OPTION_TYPE NUM) STATE_EXN_TYPE (linear_search_aux x i))) linear_search_aux_v := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro st i hd
    refine recE rfl rfl fun _ h1 => funMA fun _ h2 => ?_
    rw [se_eq]
    refine bindW (se_lenA rfl) fun n _ t ht hn => ?_
    obtain ⟨rfl, rfl⟩ := okI rfl ht
    refine iteM (numGe (varE rfl h2) (varE rfl hn)) (fun _ => retM (se_none rfl)) fun hlt => ?_
    refine bindW (se_subA rfl rfl (varE rfl h2)) fun y _ t ht hy => ?_
    have e : ∀ s s' : state_array, arr_sub i s = (M_success y, s') → s = s' := fun _ _ h => congrArg Prod.snd h
    obtain rfl := e _ _ ht
    refine iteM (numEq (varE rfl hy) (varE rfl h1)) (fun _ => retM (se_some rfl (varE rfl h2))) fun _ => ?_
    refine apMA (apE (varE (w := linear_search_aux_v) rfl (ih _ ?_ _ (i+1) rfl))
      (varE rfl h1)) (numAdd (varE rfl h2) (litNum 1 (by decide)))
    omega

theorem se_binary (p : ffi_proj φ) (x : Nat) : ∀ d (st : state_array) i j, j - i = d →
    Ap (NUM x) (Ap (NUM i) (MAp ro (STATE_ARRAY, p) st (NUM j)
      (MONAD (monadic_array_searchProg.OPTION_TYPE NUM) STATE_EXN_TYPE (binary_search_aux x i j)))) binary_search_aux_v := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro st i j hd
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funMA fun _ h3 => ?_
    rw [binary_search_aux]
    refine bindW (se_lenA rfl) fun n _ t ht hn => ?_
    refine iteM (orE (numGe (varE rfl h2) (varE rfl h3)) (numGt (varE rfl h3) (varE rfl hn)))
      (fun _ => retM (se_none rfl)) fun hlt => ?_
    refine letM (P := NUM ((j+i)/2)) (divE (numAdd (varE rfl h3) (varE rfl h2)) (litNum 2 (by decide)) (by decide))
      fun _ hm => ?_
    refine bindW (se_subA rfl rfl (varE rfl hm)) fun y _ t ht hy => ?_
    refine iteM (numEq (varE rfl h1) (varE rfl hy)) (fun _ => retM (se_some rfl (varE rfl hm))) fun _ => ?_
    refine iteM (numLt (varE rfl h1) (varE rfl hy)) (fun _ => ?_) fun _ => ?_
    · exact apMA (apE (apE (varE (w := binary_search_aux_v) rfl (ih ((j+i)/2 - i) (by omega) t i ((j+i)/2) rfl))
        (varE rfl h1)) (varE rfl h2)) (varE rfl hm)
    · exact apMA (apE (apE (varE (w := binary_search_aux_v) rfl (ih (j - ((j+i)/2+1)) (by omega) t ((j+i)/2+1) j rfl))
        (varE rfl h1)) (numAdd (varE rfl hm) (litNum 1 (by decide)))) (varE rfl h3)

theorem se_linearP (p : ffi_proj φ) :
    ArrowP ro (STATE_ARRAY, p) (PURE NUM) (MONAD (monadic_array_searchProg.OPTION_TYPE NUM) STATE_EXN_TYPE)
      linear_search linear_search_v :=
  arrP fun x st => clMA fun _ h1 =>
    apMA (apE (varE (w := linear_search_aux_v) rfl (se_linear p x _ st 0 rfl)) (varE rfl h1)) (litNum 0 (by decide))

theorem se_binaryP (p : ffi_proj φ) :
    ArrowP ro (STATE_ARRAY, p) (PURE NUM) (MONAD (monadic_array_searchProg.OPTION_TYPE NUM) STATE_EXN_TYPE)
      binary_search binary_search_v :=
  arrP fun x _ => clMA fun _ h1 => bindW (se_lenA rfl) fun n _ t _ hn =>
    apMA (apE (apE (varE (w := binary_search_aux_v) rfl (se_binary p x _ t 0 n rfl)) (varE rfl h1))
      (litNum 0 (by decide))) (varE rfl hn)

end Aux.MCUPartA
