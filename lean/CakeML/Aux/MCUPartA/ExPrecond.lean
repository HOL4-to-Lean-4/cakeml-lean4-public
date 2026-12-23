/-
  Auxiliary (certificates of the translated programs, part A): the monadic example with preconditions.
-/
import CakeML.Aux.MCUPartA.Monad
import CakeML.Translator.Monadic.Examples.TestPrecondProg

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» ml_monadBase
open ml_monad_translatorBase ml_prog test_precondProg
open ml_monad_translator (EvalM MONAD PURE EqSt ArrowP ArrowM EvalM_read_heap EvalM_write_heap EvalM_otherwise
  EvalM_R_Marray_update_subscript EvalM_R_Marray_sub_subscript EvalM_R_Marray_length EvalM_R_Marray_alloc)
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type} {ro : Prop} {p : ffi_proj φ} {env : sem_env v} {st : state_refs}
  {H : (state_refs → hprop) × ffi_proj φ}

theorem tp_raiseF {ctor : «namespace».id modN conN} (e1 : HOL.string) (e : exp) (a : α → v → Prop)
    (hc : lookup_cons ctor env = some (1, ExnStamp 4)) (he : Eval env e (LIST_TYPE CHAR e1)) :
    EvalM ro env st (Raise (Con (some ctor) [e])) (MONAD a STATE_EXN_TYPE (failwith e1)) H :=
  raise1M (x := state_exn.Fail e1) (k := 4) (P := LIST_TYPE CHAR e1) (E := STATE_EXN_TYPE)
    (fun w hw => ⟨w, rfl, hw⟩) rfl hc he

theorem tp_raiseS {ctor : «namespace».id modN conN} (a : α → v → Prop)
    (hc : lookup_cons ctor env = some (0, ExnStamp 3)) :
    EvalM ro env st (Raise (Con (some ctor) [])) (MONAD a STATE_EXN_TYPE raise_Subscript) H :=
  raise0M (x := state_exn.Subscript) (k := 3) (E := STATE_EXN_TYPE) rfl rfl hc

theorem tp_handleS {ctor : «namespace».id modN conN} {exp1 exp2 : exp} {a : α → v → Prop}
    {x1 x2 : M state_refs α state_exn} {a1 : Prop} {a2 : state_refs → Prop}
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
  · intro x w hw hn
    cases x with
    | Subscript => exact absurd rfl hn
    | Fail s => obtain ⟨u, rfl, _⟩ := hw; exact ⟨_, _, rfl, by decide⟩

theorem tp_handleF {ctor : «namespace».id modN conN} {names : List mlstring} {exp1 exp2 : exp} {a : α → v → Prop}
    {x1 : M state_refs α state_exn} {x2 : HOL.string → M state_refs α state_exn} {a1 : Prop}
    {a2 : state_refs → HOL.string → Prop} (hd : ALL_DISTINCT names) (hl : LENGTH names = 1)
    (hc : lookup_cons ctor env = some (1, ExnStamp 4))
    (h1 : a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H)
    (h2 : ∀ t e1 w, LIST_TYPE CHAR e1 w → a2 t e1 →
      EvalM ro (ml_monad_translator.write_list names [w] env) t exp2 (MONAD a STATE_EXN_TYPE (x2 e1)) H)
    (h3 : ∀ t e1, a1 ∧ (x1 st = (M_failure (Fail e1), t) → a2 t e1)) :
    EvalM ro env st (Handle exp1 [(Pcon (some ctor) (MAP (fun x => Pvar x) names), exp2)])
      (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H := by
  refine handle1M (mk := state_exn.Fail) (B := LIST_TYPE CHAR) (x2 := x2)
    (fun e => match e with | .Fail s => x2 s | .Subscript => x1) (fun _ => rfl) ?_ ?_ (fun _ _ h => h) ?_ hd hl hc h1 h2 h3
  · intro s b t h; simp [handle_Fail, h]
  · intro s h
    unfold handle_Fail
    split
    · rename_i b t e; exact absurd e (h b t)
    · rfl
  · intro x w hw hn
    cases x with
    | Fail s => exact absurd rfl (hn s)
    | Subscript => obtain rfl : w = _ := hw; exact ⟨_, _, rfl, by decide⟩

/-! the reference and the arrays -/

abbrev tpR (s : state_refs) : hprop := REF_REL NUM the_num s.the_num
abbrev tpN (s : state_refs) : hprop := RARRAY_REL NUM rarray_init_the_num_array_ref s.the_num_array
abbrev tpI (s : state_refs) : hprop := RARRAY_REL INT rarray_init_the_int_array_ref s.the_int_array

theorem tp_num (s : state_refs) : STAR (tpN s) (STAR (tpR s) (tpI s)) = test_precondProg.STATE_REFS s :=
  Aux.M6PartA.rotate _ _ _
theorem tp_int (s : state_refs) : STAR (tpI s) (STAR (tpR s) (tpN s)) = test_precondProg.STATE_REFS s := by
  rw [Aux.M6PartA.comm, Aux.M6PartA.assoc]; rfl

theorem tp_get (h : nsLookup env.v (Short (mlit "the_num")) = some the_num) :
    EvalM ro env st (App Opderef [Var (Short (mlit "the_num"))])
      (MONAD NUM STATE_EXN_TYPE get_the_num) (test_precondProg.STATE_REFS, p) :=
  EvalM_read_heap ro env st p (mlit "the_num") the_num NUM STATE_EXN_TYPE (fun s => STAR (tpN s) (tpI s))
    (fun s => s.the_num) h

theorem tp_set {x : Nat} {e : exp} (h : nsLookup env.v (Short (mlit "the_num")) = some the_num)
    (hx : Eval env e (NUM x)) :
    EvalM ro env st (App Opassign [Var (Short (mlit "the_num")), e])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (set_the_num x)) (test_precondProg.STATE_REFS, p) :=
  swapH (G := fun s => STAR (STAR (tpR s) (STAR (tpN s) (tpI s))) (set_sep.cond True))
    (fun _ => by
      dsimp only
      rw [show (set_sep.cond True : hprop) = emp from funext fun _ => propext (and_iff_left trivial), starEmp]; rfl)
    (EvalM_write_heap ro st p (mlit "the_num") the_num NUM (fun _ => True) STATE_EXN_TYPE
      (fun s => STAR (tpN s) (tpI s)) (fun s => s.the_num) (fun x s => {s with the_num := x}) x e env
      (fun _ _ => rfl) (fun _ _ => rfl) h (fun h => h) hx)

section Arrays
variable {n : Nat} {e1 e2 : exp}

theorem tp_nUpdate {x : Nat} (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3))
    (hv : nsLookup env.v (Short (mlit "the_num_array")) = some rarray_init_the_num_array_ref)
    (h1 : Eval env e1 (NUM n)) (h2 : Eval env e2 (NUM x)) :
    EvalM ro env st (App Aupdate [App Opderef [Var (Short (mlit "the_num_array"))], e1, e2])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_the_num_array n x)) (test_precondProg.STATE_REFS, p) :=
  swapH tp_num (EvalM_R_Marray_update_subscript ro st p (mlit "the_num_array") rarray_init_the_num_array_ref NUM
    STATE_EXN_TYPE (fun s => STAR (tpR s) (tpI s)) state_refs.the_num_array (fun x s => {s with the_num_array := x})
    Subscript env n x e2 e1 hv hc rfl (fun _ _ => rfl) (fun _ _ => rfl) h1 h2)

theorem tp_nSub (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3))
    (hv : nsLookup env.v (Short (mlit "the_num_array")) = some rarray_init_the_num_array_ref)
    (h1 : Eval env e1 (NUM n)) :
    EvalM ro env st (App Asub [App Opderef [Var (Short (mlit "the_num_array"))], e1])
      (MONAD NUM STATE_EXN_TYPE (the_num_array_sub n)) (test_precondProg.STATE_REFS, p) :=
  swapH tp_num (EvalM_R_Marray_sub_subscript ro st p (mlit "the_num_array") rarray_init_the_num_array_ref NUM
    STATE_EXN_TYPE (fun s => STAR (tpR s) (tpI s)) state_refs.the_num_array Subscript env n e1 rfl hv hc h1)

theorem tp_nLen (hv : nsLookup env.v (Short (mlit "the_num_array")) = some rarray_init_the_num_array_ref) :
    EvalM ro env st (App Alength [App Opderef [Var (Short (mlit "the_num_array"))]])
      (MONAD NUM STATE_EXN_TYPE the_num_array_length) (test_precondProg.STATE_REFS, p) :=
  swapH tp_num (EvalM_R_Marray_length ro st p (mlit "the_num_array") rarray_init_the_num_array_ref NUM
    STATE_EXN_TYPE (fun s => STAR (tpR s) (tpI s)) state_refs.the_num_array () env hv)

theorem tp_nAlloc {x : Nat} (hv : nsLookup env.v (Short (mlit "the_num_array")) = some rarray_init_the_num_array_ref)
    (h1 : Eval env e1 (NUM n)) (h2 : Eval env e2 (NUM x)) :
    EvalM ro env st (App Opassign [Var (Short (mlit "the_num_array")), App Aalloc [e1, e2]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_the_num_array n x)) (test_precondProg.STATE_REFS, p) :=
  swapH tp_num (EvalM_R_Marray_alloc ro st p (mlit "the_num_array") rarray_init_the_num_array_ref NUM
    STATE_EXN_TYPE (fun s => STAR (tpR s) (tpI s)) state_refs.the_num_array (fun x s => {s with the_num_array := x})
    n x env e1 e2 hv (fun _ _ => rfl) (fun _ _ => rfl) h1 h2)

theorem tp_iUpdate {x : Int} (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3))
    (hv : nsLookup env.v (Short (mlit "the_int_array")) = some rarray_init_the_int_array_ref)
    (h1 : Eval env e1 (NUM n)) (h2 : Eval env e2 (INT x)) :
    EvalM ro env st (App Aupdate [App Opderef [Var (Short (mlit "the_int_array"))], e1, e2])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_the_int_array n x)) (test_precondProg.STATE_REFS, p) :=
  swapH tp_int (EvalM_R_Marray_update_subscript ro st p (mlit "the_int_array") rarray_init_the_int_array_ref INT
    STATE_EXN_TYPE (fun s => STAR (tpR s) (tpN s)) state_refs.the_int_array (fun x s => {s with the_int_array := x})
    Subscript env n x e2 e1 hv hc rfl (fun _ _ => rfl) (fun _ _ => rfl) h1 h2)

theorem tp_iSub (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3))
    (hv : nsLookup env.v (Short (mlit "the_int_array")) = some rarray_init_the_int_array_ref)
    (h1 : Eval env e1 (NUM n)) :
    EvalM ro env st (App Asub [App Opderef [Var (Short (mlit "the_int_array"))], e1])
      (MONAD INT STATE_EXN_TYPE (the_int_array_sub n)) (test_precondProg.STATE_REFS, p) :=
  swapH tp_int (EvalM_R_Marray_sub_subscript ro st p (mlit "the_int_array") rarray_init_the_int_array_ref INT
    STATE_EXN_TYPE (fun s => STAR (tpR s) (tpN s)) state_refs.the_int_array Subscript env n e1 rfl hv hc h1)

theorem tp_iLen (hv : nsLookup env.v (Short (mlit "the_int_array")) = some rarray_init_the_int_array_ref) :
    EvalM ro env st (App Alength [App Opderef [Var (Short (mlit "the_int_array"))]])
      (MONAD NUM STATE_EXN_TYPE the_int_array_length) (test_precondProg.STATE_REFS, p) :=
  swapH tp_int (EvalM_R_Marray_length ro st p (mlit "the_int_array") rarray_init_the_int_array_ref INT
    STATE_EXN_TYPE (fun s => STAR (tpR s) (tpN s)) state_refs.the_int_array () env hv)

theorem tp_iAlloc {x : Int} (hv : nsLookup env.v (Short (mlit "the_int_array")) = some rarray_init_the_int_array_ref)
    (h1 : Eval env e1 (NUM n)) (h2 : Eval env e2 (INT x)) :
    EvalM ro env st (App Opassign [Var (Short (mlit "the_int_array")), App Aalloc [e1, e2]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_the_int_array n x)) (test_precondProg.STATE_REFS, p) :=
  swapH tp_int (EvalM_R_Marray_alloc ro st p (mlit "the_int_array") rarray_init_the_int_array_ref INT
    STATE_EXN_TYPE (fun s => STAR (tpR s) (tpN s)) state_refs.the_int_array (fun x s => {s with the_int_array := x})
    n x env e1 e2 hv (fun _ _ => rfl) (fun _ _ => rfl) h1 h2)
end Arrays

/-! pure functions -/

theorem tp_hd [Nonempty α] (a : α → v → Prop) {l : List α} (h : l ≠ []) :
    Ap (LIST_TYPE a l) (a (HD l)) test_precondProg.hd_v := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs =>
    refine clE fun u hu => ?_
    obtain ⟨y, z, rfl, hy, _⟩ := hu
    exact matV rfl rfl (varE rfl hy)

theorem tp_tl (a : α → v → Prop) {l : List α} (h : l ≠ []) :
    Ap (LIST_TYPE a l) (LIST_TYPE a (TL l)) tl_v := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs =>
    refine clE fun u hu => ?_
    obtain ⟨y, z, rfl, _, hz⟩ := hu
    exact matV rfl rfl (varE rfl hz)

theorem tp_el [Nonempty α] (a : α → v → Prop) (i : Nat) : ∀ l : List α, i < l.length →
    Ap (NUM i) (Ap (LIST_TYPE a l) (a (EL i l))) el_v := by
  induction i with
  | zero =>
    intro l h
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => ?_
    refine ifE (p := 0 = 0) (numEq (varE rfl h1) (litNum 0 (by decide))) (fun _ => ?_) (fun h => absurd rfl h)
    exact apE (varE (w := test_precondProg.hd_v) rfl (tp_hd a (by rintro rfl; simp at h))) (varE rfl h2)
  | succ i ih =>
    intro l h
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => ?_
    refine ifE (p := i+1 = 0) (numEq (varE rfl h1) (litNum 0 (by decide))) (fun h => absurd h (by omega)) (fun _ => ?_)
    refine apE (apE (varE (w := el_v) rfl (ih (TL l) ?_))
      (congrE (numSub (m := i+1) (n := 1) (by omega) (varE rfl h1) (litNum 1 (by decide))) (by omega)))
      (apE (varE (w := tl_v) rfl (tp_tl a (by rintro rfl; simp at h))) (varE rfl h2))
    cases l with
    | nil => simp at h
    | cons => simpa [TL] using h

/-! monadic functions -/

section Monadic
variable (p : ffi_proj φ)

theorem tp_f1 (x y z : Nat) (st : state_refs) : Ap (NUM x) (Ap (NUM y) (MAp ro (test_precondProg.STATE_REFS, p) st (NUM z)
    (MONAD NUM STATE_EXN_TYPE (f1 x y z)))) f1_v :=
  clE fun _ h1 => funE fun _ h2 => funMA fun _ h3 =>
    retM (numAdd (numAdd (varE rfl h1) (varE rfl h2)) (varE rfl h3))

theorem tp_f2 {x : List Nat} (h : x ≠ []) (y z : Nat) (st : state_refs) :
    Ap (LIST_TYPE NUM x) (Ap (NUM y) (MAp ro (test_precondProg.STATE_REFS, p) st (NUM z)
      (MONAD NUM STATE_EXN_TYPE (f2 x y z)))) f2_v :=
  clE fun _ h1 => funE fun _ h2 => funMA fun _ h3 =>
    retM (numAdd (numAdd (apE (varE (w := test_precondProg.hd_v) rfl (tp_hd NUM h)) (varE rfl h1)) (varE rfl h2)) (varE rfl h3))

theorem tp_f3 [Nonempty β] (b : β → v → Prop) {l : List β} (h : l ≠ []) (st : state_refs) :
    MAp ro (test_precondProg.STATE_REFS, p) st (LIST_TYPE b l) (MONAD b STATE_EXN_TYPE (f3 l)) f3_v :=
  clMA fun _ h1 => retM (apE (varE (w := test_precondProg.hd_v) rfl (tp_hd b h)) (varE rfl h1))

theorem tp_f4 (b : β → v → Prop) :
    ArrowP ro (test_precondProg.STATE_REFS, p) (PURE b) (MONAD b STATE_EXN_TYPE) f4 f4_v :=
  arrP fun _ _ => clMA fun _ hw => bindW (retM (varE rfl hw)) fun _ _ _ _ hz => retM (varE rfl hz)

theorem tp_f5 [Nonempty α] (a : α → v → Prop) {l : List α} {n : Nat} {st : state_refs} (h : n + st.the_num < l.length) :
    Ap (LIST_TYPE a l) (MAp ro (test_precondProg.STATE_REFS, p) st (NUM n) (MONAD a STATE_EXN_TYPE (f5 l n))) f5_v := by
  refine clE fun _ h1 => funMA fun _ h2 => bindW (tp_get (valL rfl)) fun z _ t ht hz => ?_
  obtain ⟨rfl, rfl⟩ := okI rfl ht
  exact retM (apE (apE (varE (w := el_v) rfl (tp_el a _ l h)) (numAdd (varE rfl h2) (varE rfl hz))) (varE rfl h1))

theorem tp_f6 [Nonempty α] (a : α → v → Prop) {l : List α} {n : Nat} {st : state_refs} (h : n + st.the_num < l.length) :
    Ap (LIST_TYPE a l) (MAp ro (test_precondProg.STATE_REFS, p) st (NUM n) (MONAD a STATE_EXN_TYPE (f6 l n))) f6_v :=
  clE fun _ h1 => funMA fun _ h2 => apMA (apE (varE (w := f5_v) rfl (tp_f5 p a h)) (varE rfl h1)) (varE rfl h2)

theorem tp_f7 (x y z : Nat) (st : state_refs) : Ap (NUM x) (Ap (NUM y) (MAp ro (test_precondProg.STATE_REFS, p) st (NUM z)
    (MONAD NUM STATE_EXN_TYPE (f7 x y z)))) f7_v :=
  clE fun _ h1 => funE fun _ h2 => funMA fun _ h3 =>
    apMA (apE (apE (varE (w := f1_v) rfl (tp_f1 p x y z st)) (varE rfl h1)) (varE rfl h2)) (varE rfl h3)

theorem tp_f8 (c : γ → v → Prop) (n : Nat) (xs : List γ) : ∀ st : state_refs,
    Ap (LIST_TYPE c xs) (MAp ro (test_precondProg.STATE_REFS, p) st (NUM n) (MONAD NUM STATE_EXN_TYPE (f8 xs n))) f8_v := by
  induction xs with
  | nil =>
    intro st
    refine recE rfl rfl fun u h1 => funMA fun _ h2 => ?_
    obtain rfl : u = _ := h1
    exact matMV rfl rfl (retM (varE rfl h2))
  | cons x xs ih =>
    intro st
    refine recE rfl rfl fun u h1 => funMA fun _ h2 => ?_
    obtain ⟨y, z, rfl, _, hz⟩ := h1
    exact matMV rfl rfl (bindW (apMA (apE (varE (w := f8_v) rfl (ih st)) (varE rfl hz)) (varE rfl h2)) fun _ _ _ _ hn =>
      retM (numAdd (litNum 1 (by decide)) (varE rfl hn)))

theorem tp_f9 (c : γ → v → Prop) {n : List Nat} (h : n ≠ []) (xs : List γ) : ∀ st : state_refs,
    Ap (LIST_TYPE c xs) (MAp ro (test_precondProg.STATE_REFS, p) st (LIST_TYPE NUM n)
      (MONAD NUM STATE_EXN_TYPE (f9 xs n))) f9_v := by
  induction xs with
  | nil =>
    intro st
    refine recE rfl rfl fun u h1 => funMA fun _ h2 => ?_
    obtain rfl : u = _ := h1
    exact matMV rfl rfl (retM (apE (varE (w := test_precondProg.hd_v) rfl (tp_hd NUM h)) (varE rfl h2)))
  | cons x xs ih =>
    intro st
    refine recE rfl rfl fun u h1 => funMA fun _ h2 => ?_
    obtain ⟨y, z, rfl, _, hz⟩ := h1
    exact matMV rfl rfl (bindW (apMA (apE (varE (w := f9_v) rfl (ih st)) (varE rfl hz)) (varE rfl h2)) fun _ _ _ _ hn =>
      retM (numAdd (litNum 1 (by decide)) (varE rfl hn)))

theorem tp_f10 (a : α → v → Prop) :
    ArrowP ro (test_precondProg.STATE_REFS, p) (PURE a) (MONAD (LIST_TYPE CHAR) STATE_EXN_TYPE) f10 f10_v := by
  refine arrP fun _ st => clMA fun _ _ => ?_
  refine tp_handleF (names := [mlit "v2"]) (a1 := True) (a2 := fun _ _ => True) (by simp [ALL_DISTINCT]) rfl (consL rfl)
    (fun _ => ?_) (fun _ _ _ hw _ => retM (varE rfl hw)) (fun _ _ => ⟨trivial, fun _ => trivial⟩)
  refine bindW (B := LIST_TYPE CHAR) (tp_raiseF _ _ _ (consL rfl)
    (congrE (x := [HOL.CHR 102, HOL.CHR 97, HOL.CHR 105, HOL.CHR 108]) ?_ (by decide))) fun _ _ _ _ hz => retM (varE rfl hz)
  exact consE rfl (charE _) (consE rfl (charE _) (consE rfl (charE _) (consE rfl (charE _) (nilE rfl))))

theorem tp_f11 (c : γ → v → Prop) (xs : List γ) : ∀ st : state_refs,
    MAp ro (test_precondProg.STATE_REFS, p) st (LIST_TYPE c xs) (MONAD NUM STATE_EXN_TYPE (f11 xs)) f11_v := by
  induction xs with
  | nil =>
    intro st
    refine recMA rfl rfl fun u h => ?_
    obtain rfl : u = _ := h
    exact matMV rfl rfl (retM (litNum 0 (by decide)))
  | cons x xs ih =>
    intro st
    refine recMA rfl rfl fun u h => ?_
    obtain ⟨y, z, rfl, _, hz⟩ := h
    exact matMV rfl rfl (bindW (apMA (varE (w := f11_v) rfl (ih _)) (varE rfl hz)) fun _ _ _ _ hn =>
      retM (numAdd (litNum 1 (by decide)) (varE rfl hn)))

theorem tp_f12 (c : γ → v → Prop) :
    ArrowP ro (test_precondProg.STATE_REFS, p) (PURE c) (MONAD NUM STATE_EXN_TYPE) f12 f12_v :=
  arrP fun _ st => clMA fun _ _ => congrM (EvalM_otherwise ro _ st NUM (st_ex_return 1) (st_ex_return 0) True (fun _ => True)
    _ _ _ STATE_EXN_TYPE _ ⟨fun _ => retM (litNum 1 (by decide)), fun _ _ _ => retM (litNum 0 (by decide))⟩
    ⟨trivial, fun _ _ => trivial⟩) rfl

/-! trees -/

theorem tp_nums (l : List Nat) : LIST_TYPE NUM l (LIST_v NUM_v l) := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact ⟨_, _, rfl, rfl, ih⟩

theorem tp_trees (l : List tree) : LIST_TYPE TREE_TYPE l (TREE_v_aux_1 l) := by
  induction l with
  | nil => simp [TREE_v_aux_1, LIST_TYPE]
  | cons x xs ih => exact ⟨TREE_v x, TREE_v_aux_1 xs, by rw [TREE_v_aux_1], rfl, ih⟩

section Sum
variable (s0 : state_refs)

theorem tp_sumList (ts : List tree)
    (ht : ∀ t ∈ ts, tree_sum_side s0 t → ∀ st, MAp ro (test_precondProg.STATE_REFS, p) st (TREE_TYPE t)
      (MONAD NUM STATE_EXN_TYPE (tree_sum t)) tree_sum_v) (h : tree_suml_side s0 ts) :
    ∀ st, MAp ro (test_precondProg.STATE_REFS, p) st (LIST_TYPE TREE_TYPE ts)
      (MONAD NUM STATE_EXN_TYPE (tree_suml ts)) tree_suml_v := by
  induction ts with
  | nil =>
    intro st
    refine recMA rfl rfl fun u h => ?_
    obtain rfl : u = _ := h
    rw [tree_suml]
    exact matMV rfl rfl (retM (litNum 0 (by decide)))
  | cons t ts ih =>
    intro st
    rw [tree_suml_side] at h
    refine recMA rfl rfl fun u hu => ?_
    obtain ⟨y, z, rfl, hy, hz⟩ := hu
    rw [tree_suml]
    refine matMV rfl rfl (bindW (apMA (varE (w := tree_sum_v) rfl (ht t (by simp) h.1 _)) (varE rfl hy)) fun _ _ t' _ h1 => ?_)
    exact bindW (apMA (varE (w := tree_suml_v) rfl (ih (fun t m => ht t (by simp [m])) h.2 t')) (varE rfl hz)) fun _ _ _ _ h2 =>
      retM (numAdd (varE rfl h1) (varE rfl h2))

theorem tp_sum : ∀ t, tree_sum_side s0 t → ∀ st, MAp ro (test_precondProg.STATE_REFS, p) st (TREE_TYPE t)
      (MONAD NUM STATE_EXN_TYPE (tree_sum t)) tree_sum_v
  | .T1 l, h, st => by
    rw [tree_sum_side] at h
    refine recMA rfl rfl fun u hu => ?_
    obtain rfl : u = _ := hu
    rw [tree_sum, TREE_v]
    exact matMV rfl rfl (retM (apE (varE (w := test_precondProg.hd_v) rfl (tp_hd NUM h)) (varE rfl (tp_nums l))))
  | .T2 ts, h, st => by
    rw [tree_sum_side] at h
    refine recMA rfl rfl fun u hu => ?_
    obtain rfl : u = _ := hu
    rw [tree_sum, TREE_v]
    exact matMV rfl rfl (apMA (varE (w := tree_suml_v) rfl (tp_sumList p s0 ts (fun t _ => tp_sum t) h st))
      (varE rfl (tp_trees ts)))
termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp_wf; omega

theorem tp_sumList1 (ts : List tree)
    (ht : ∀ t ∈ ts, tree_sum_side s0 t → ∀ st, MAp ro (test_precondProg.STATE_REFS, p) st (TREE_TYPE t)
      (MONAD NUM STATE_EXN_TYPE (tree_sum t)) tree_sum_1_v) (h : tree_suml_side s0 ts) :
    ∀ st, MAp ro (test_precondProg.STATE_REFS, p) st (LIST_TYPE TREE_TYPE ts)
      (MONAD NUM STATE_EXN_TYPE (tree_suml ts)) tree_suml_1_v := by
  induction ts with
  | nil =>
    intro st
    refine recMA rfl rfl fun u h => ?_
    obtain rfl : u = _ := h
    rw [tree_suml]
    exact matMV rfl rfl (retM (litNum 0 (by decide)))
  | cons t ts ih =>
    intro st
    rw [tree_suml_side] at h
    refine recMA rfl rfl fun u hu => ?_
    obtain ⟨y, z, rfl, hy, hz⟩ := hu
    rw [tree_suml]
    refine matMV rfl rfl (bindW (apMA (varE (w := tree_sum_1_v) rfl (ht t (by simp) h.1 _)) (varE rfl hy)) fun _ _ t' _ h1 => ?_)
    exact bindW (apMA (varE (w := tree_suml_1_v) rfl (ih (fun t m => ht t (by simp [m])) h.2 t')) (varE rfl hz)) fun _ _ _ _ h2 =>
      retM (numAdd (varE rfl h1) (varE rfl h2))

theorem tp_sum1 : ∀ t, tree_sum_side s0 t → ∀ st, MAp ro (test_precondProg.STATE_REFS, p) st (TREE_TYPE t)
      (MONAD NUM STATE_EXN_TYPE (tree_sum t)) tree_sum_1_v
  | .T1 l, h, st => by
    rw [tree_sum_side] at h
    refine recMA rfl rfl fun u hu => ?_
    obtain rfl : u = _ := hu
    rw [tree_sum, TREE_v]
    exact matMV rfl rfl (retM (apE (varE (w := test_precondProg.hd_v) rfl (tp_hd NUM h)) (varE rfl (tp_nums l))))
  | .T2 ts, h, st => by
    rw [tree_sum_side] at h
    refine recMA rfl rfl fun u hu => ?_
    obtain rfl : u = _ := hu
    rw [tree_sum, TREE_v]
    exact matMV rfl rfl (apMA (varE (w := tree_suml_1_v) rfl (tp_sumList1 p s0 ts (fun t _ => tp_sum1 t) h st))
      (varE rfl (tp_trees ts)))
termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp_wf; omega
end Sum

theorem tp_sumList2 (ts : List tree)
    (ht : ∀ t ∈ ts, ∀ st, MAp ro (test_precondProg.STATE_REFS, p) st (TREE_TYPE t)
      (MONAD NUM STATE_EXN_TYPE (tree_sum2 t)) tree_sum2_v) :
    ∀ st, MAp ro (test_precondProg.STATE_REFS, p) st (LIST_TYPE TREE_TYPE ts)
      (MONAD NUM STATE_EXN_TYPE (tree_suml2 ts)) tree_suml2_v := by
  induction ts with
  | nil =>
    intro st
    refine recMA rfl rfl fun u h => ?_
    obtain rfl : u = _ := h
    rw [tree_suml2]
    exact matMV rfl rfl (retM (litNum 0 (by decide)))
  | cons t ts ih =>
    intro st
    refine recMA rfl rfl fun u hu => ?_
    obtain ⟨y, z, rfl, hy, hz⟩ := hu
    rw [tree_suml2]
    refine matMV rfl rfl (bindW (apMA (varE (w := tree_sum2_v) rfl (ht t (by simp) _)) (varE rfl hy)) fun _ _ t' _ h1 => ?_)
    exact bindW (apMA (varE (w := tree_suml2_v) rfl (ih (fun t m => ht t (by simp [m])) t')) (varE rfl hz)) fun _ _ _ _ h2 =>
      retM (numAdd (varE rfl h1) (varE rfl h2))

theorem tp_sum2 : ∀ t st, MAp ro (test_precondProg.STATE_REFS, p) st (TREE_TYPE t)
      (MONAD NUM STATE_EXN_TYPE (tree_sum2 t)) tree_sum2_v
  | .T1 l, st => by
    refine recMA rfl rfl fun u hu => ?_
    obtain rfl : u = _ := hu
    rw [tree_sum2, TREE_v]
    exact matMV rfl rfl (retM (litNum 1 (by decide)))
  | .T2 ts, st => by
    refine recMA rfl rfl fun u hu => ?_
    obtain rfl : u = _ := hu
    rw [tree_sum2, TREE_v]
    exact matMV rfl rfl (apMA (varE (w := tree_suml2_v) rfl (tp_sumList2 p ts (fun t _ => tp_sum2 t) st))
      (varE rfl (tp_trees ts)))
termination_by t => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp_wf; omega
end Monadic

end Aux.MCUPartA
