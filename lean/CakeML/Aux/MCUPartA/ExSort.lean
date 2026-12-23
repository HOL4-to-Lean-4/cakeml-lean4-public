/-
  Auxiliary (certificates of the translated programs, part A): quicksort on a local resizeable array.
-/
import CakeML.Aux.MCUPartA.Monad
import CakeML.Translator.Monadic.Examples.PolyArraySortProg

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» ml_monadBase
open ml_monad_translatorBase ml_prog poly_array_sortProg
open ml_monad_translator (EvalM MONAD PURE EqSt ArrowP ArrowM EvalSt EvalSt_to_Eval EvalSt_AllocEmpty EvalM_to_EvalSt
  EvalM_R_Marray_update_subscript EvalM_R_Marray_sub_subscript EvalM_R_Marray_length EvalM_R_Marray_alloc)
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type} {ro : Prop} {env : sem_env v}

section Exn
variable {σ : Type} {st : σ} {H : (σ → hprop) × ffi_proj φ}

theorem so_raiseF {ctor : «namespace».id modN conN} (e1 : HOL.string) (e : exp) (a : α → v → Prop)
    (hc : lookup_cons ctor env = some (1, ExnStamp 4)) (he : Eval env e (LIST_TYPE CHAR e1)) :
    EvalM ro env st (Raise (Con (some ctor) [e])) (MONAD a STATE_EXN_TYPE (raise_Fail e1)) H :=
  raise1M (x := state_exn.Fail e1) (k := 4) (P := LIST_TYPE CHAR e1) (E := STATE_EXN_TYPE)
    (fun w hw => ⟨w, rfl, hw⟩) rfl hc he

theorem so_raiseS {ctor : «namespace».id modN conN} (a : α → v → Prop)
    (hc : lookup_cons ctor env = some (0, ExnStamp 3)) :
    EvalM ro env st (Raise (Con (some ctor) [])) (MONAD a STATE_EXN_TYPE raise_Subscript) H :=
  raise0M (x := state_exn.Subscript) (k := 3) (E := STATE_EXN_TYPE) rfl rfl hc

theorem so_handleS {ctor : «namespace».id modN conN} {exp1 exp2 : exp} {a : α → v → Prop}
    {x1 x2 : M σ α state_exn} {a1 : Prop} {a2 : σ → Prop}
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

theorem so_handleF {ctor : «namespace».id modN conN} {names : List mlstring} {exp1 exp2 : exp} {a : α → v → Prop}
    {x1 : M σ α state_exn} {x2 : HOL.string → M σ α state_exn} {a1 : Prop}
    {a2 : σ → HOL.string → Prop} (hd : ALL_DISTINCT names) (hl : LENGTH names = 1)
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
end Exn

/-! the array -/

abbrev soH (A : α → v → Prop) (loc : v) (s : state_refs α) : hprop := STAR (RARRAY_REL A loc s.arr) emp

section Array
variable {st : state_refs α} {p : ffi_proj φ} {A : α → v → Prop} {loc : v} {n : Nat} {x : α} {e1 e2 : exp}

theorem so_update (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3))
    (hv : nsLookup env.v (Short (mlit "arr")) = some loc) (h1 : Eval env e1 (NUM n)) (h2 : Eval env e2 (A x)) :
    EvalM ro env st (App Aupdate [App Opderef [Var (Short (mlit "arr"))], e1, e2])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_arr n x)) (soH A loc, p) :=
  EvalM_R_Marray_update_subscript ro st p (mlit "arr") loc A STATE_EXN_TYPE (fun _ => emp)
    state_refs.arr (fun x s => {s with arr := x}) Subscript env n x e2 e1 hv hc rfl (fun _ _ => rfl) (fun _ _ => rfl) h1 h2

theorem so_sub (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3))
    (hv : nsLookup env.v (Short (mlit "arr")) = some loc) (h : Eval env e1 (NUM n)) :
    EvalM ro env st (App Asub [App Opderef [Var (Short (mlit "arr"))], e1])
      (MONAD A STATE_EXN_TYPE (arr_sub n)) (soH A loc, p) :=
  EvalM_R_Marray_sub_subscript ro st p (mlit "arr") loc A STATE_EXN_TYPE (fun _ => emp)
    state_refs.arr Subscript env n e1 rfl hv hc h

theorem so_len (hv : nsLookup env.v (Short (mlit "arr")) = some loc) :
    EvalM ro env st (App Alength [App Opderef [Var (Short (mlit "arr"))]])
      (MONAD NUM STATE_EXN_TYPE arr_length) (soH A loc, p) :=
  EvalM_R_Marray_length ro st p (mlit "arr") loc A STATE_EXN_TYPE (fun _ => emp) state_refs.arr () env hv

theorem so_alloc (hv : nsLookup env.v (Short (mlit "arr")) = some loc)
    (h1 : Eval env e1 (NUM n)) (h2 : Eval env e2 (A x)) :
    EvalM ro env st (App Opassign [Var (Short (mlit "arr")), App Aalloc [e1, e2]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_arr n x)) (soH A loc, p) :=
  EvalM_R_Marray_alloc ro st p (mlit "arr") loc A STATE_EXN_TYPE (fun _ => emp)
    state_refs.arr (fun x s => {s with arr := x}) n x env e1 e2 hv (fun _ _ => rfl) (fun _ _ => rfl) h1 h2
end Array

/-! pure functions -/

theorem so_length (a : α → v → Prop) (xs : List α) : Ap (LIST_TYPE a xs) (NUM xs.length) poly_array_sortProg.length_v := by
  induction xs with
  | nil =>
    refine recE rfl rfl fun u1 h1 => ?_
    obtain rfl : u1 = _ := h1
    exact matV rfl rfl (litNum 0 (by decide))
  | cons x xs ih =>
    refine recE rfl rfl fun u1 h1 => ?_
    obtain ⟨y, z, rfl, _, hz⟩ := h1
    exact matV rfl rfl (numAdd (apE (varE (w := poly_array_sortProg.length_v) rfl ih) (varE rfl hz)) (litNum 1 (by decide)))

theorem so_fst (a : α → v → Prop) (b : β → v → Prop) : Arrow (PAIR_TYPE a b) a Prod.fst poly_array_sortProg.fst_v := by
  refine clA fun x u h => ?_
  obtain ⟨y, z, rfl, hy, _⟩ := h
  exact matV rfl rfl (varE rfl hy)

theorem so_snd (a : α → v → Prop) (b : β → v → Prop) : Arrow (PAIR_TYPE a b) b Prod.snd poly_array_sortProg.snd_v := by
  refine clA fun x u h => ?_
  obtain ⟨y, z, rfl, _, hz⟩ := h
  exact matV rfl rfl (varE rfl hz)

theorem so_refs (a : α → v → Prop) :
    Arrow (STATE_REFS_TYPE a) (LIST_TYPE a) state_refs.arr recordtypestate_refsseldefarr_v := by
  refine clA fun x u h => ?_
  obtain ⟨y, rfl, hy⟩ := h
  exact matV rfl rfl (varE rfl hy)

theorem so_init (a : α → v → Prop) :
    Arrow (INIT_STATE_TYPE a) (LIST_TYPE a) init_state.arr recordtypeinit_stateseldefarr_v := by
  refine clA fun x u h => ?_
  obtain ⟨y, rfl, hy⟩ := h
  exact matV rfl rfl (varE rfl hy)

theorem so_refsF (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow (LIST_TYPE a) (LIST_TYPE b)) (Arrow (STATE_REFS_TYPE a) (STATE_REFS_TYPE b))
      state_refs.arr_fupd recordtypestate_refsseldefarr_fupd_v := by
  refine clA fun f w hf => funA fun x u h => ?_
  obtain ⟨y, rfl, hy⟩ := h
  exact matV rfl rfl (con1 rfl (apE (varE rfl (arr1 hf)) (varE rfl hy)) fun u hu => ⟨u, rfl, hu⟩)

theorem so_initF (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow (LIST_TYPE a) (LIST_TYPE b)) (Arrow (INIT_STATE_TYPE a) (INIT_STATE_TYPE b))
      init_state.arr_fupd recordtypeinit_stateseldefarr_fupd_v := by
  refine clA fun f w hf => funA fun x u h => ?_
  obtain ⟨y, rfl, hy⟩ := h
  exact matV rfl rfl (con1 rfl (apE (varE rfl (arr1 hf)) (varE rfl hy)) fun u hu => ⟨u, rfl, hu⟩)

/-! specifications of the local functions -/

section Spec
variable (A : α → v → Prop) (K : (state_refs α → hprop) × ffi_proj Unit)

def LowerS (w : v) : Prop := ∀ (c : α → α → Prop) (x : α) (l : Nat) (st : state_refs α),
  Ap (Arrow A (Arrow A BOOL) c) (Ap (A x) (MAp True K st (NUM l) (MONAD NUM STATE_EXN_TYPE (scan_lower c x l)))) w
def UpperS (w : v) : Prop := ∀ (c : α → α → Prop) (x : α) (l : Nat) (st : state_refs α),
  Ap (Arrow A (Arrow A BOOL) c) (Ap (A x) (MAp True K st (NUM l) (MONAD NUM STATE_EXN_TYPE (scan_upper c x l)))) w
def PartS (w : v) : Prop := ∀ (c : α → α → Prop) (x : α) (l u : Nat) (st : state_refs α),
  Ap (Arrow A (Arrow A BOOL) c) (Ap (A x) (Ap (NUM l)
    (MAp True K st (NUM u) (MONAD NUM STATE_EXN_TYPE (partition_helper c x l u))))) w
def QuickS (w : v) : Prop := ∀ (c : α → α → Prop) (l u : Nat) (st : state_refs α),
  Ap (Arrow A (Arrow A BOOL) c) (Ap (NUM l)
    (MAp True K st (NUM u) (MONAD UNIT_TYPE STATE_EXN_TYPE (quicksort_aux c l u)))) w
def GetAuxS (w : v) : Prop := ∀ (n i : Nat) (st : state_refs α),
  Ap (NUM n) (MAp True K st (NUM i) (MONAD (LIST_TYPE A) STATE_EXN_TYPE (array_get_aux n i))) w
def GetS (w : v) : Prop := ∀ st : state_refs α,
  MAp True K st (UNIT_TYPE ()) (MONAD (LIST_TYPE A) STATE_EXN_TYPE (array_get ())) w
def SetAuxS (w : v) : Prop := ∀ (xs : List α) (i : Nat) (st : state_refs α),
  Ap (NUM i) (MAp True K st (LIST_TYPE A xs) (MONAD UNIT_TYPE STATE_EXN_TYPE (array_set_aux i xs))) w
def SetS (w : v) : Prop := ∀ (xs : List α) (st : state_refs α),
  MAp True K st (LIST_TYPE A xs) (MONAD UNIT_TYPE STATE_EXN_TYPE (array_set xs)) w
def SortS (w : v) : Prop := ∀ (c : α → α → Prop) (xs : List α) (st : state_refs α),
  Ap (Arrow A (Arrow A BOOL) c) (MAp True K st (LIST_TYPE A xs) (MONAD (LIST_TYPE A) STATE_EXN_TYPE (quicksort c xs))) w
end Spec

theorem so_lowerEq [Nonempty α] (c : α → α → Prop) (x : α) (l : Nat) : scan_lower c x l =
    st_ex_bind (arr_sub l) fun y => if c y x then scan_lower c x (l+1) else st_ex_return l := by
  funext s
  rw [scan_lower]
  by_cases h : l < s.arr.length
  · have e := (Msub_Success s.arr l Subscript _).mpr ⟨h, rfl⟩
    rw [dif_pos h, Aux.M6PartC.getEl]
    simp only [st_ex_bind, arr_sub, Marray_sub, e]
    split <;> rfl
  · have e := Msub_exn_eq s.arr l Subscript (Nat.le_of_not_lt h)
    rw [dif_neg h]
    simp only [st_ex_bind, arr_sub, Marray_sub, e]

theorem so_run [Nonempty α] (A : α → v → Prop) : Arrow (LIST_TYPE A)
    (Arrow (Arrow A (Arrow A BOOL)) (EXC_TYPE (LIST_TYPE A) STATE_EXN_TYPE)) run_quicksort run_quicksort_v := by
  refine clA fun xs _ hxs => funA fun c _ hc => ?_
  refine EvalSt_to_Eval _ (⟨[]⟩ : state_refs α) _ _ (fun _ => FEMPTY, []) ?_
  refine EvalSt_AllocEmpty (fun _ => FEMPTY, []) _ state_refs.arr (mlit "arr") A () _ (fun _ => emp) _ ⟨[]⟩ rfl fun loc => ?_
  -- scan_lower
  refine letrecSt (T := LowerS A (soH A loc, (fun _ => FEMPTY, []))) ?_ fun w0 h0 => ?_
  · intro c x l st
    generalize hd : st.arr.length - l = d
    induction d using Nat.strongRecOn generalizing l st with
    | ind d ih =>
      refine recE rfl rfl fun _ h1 => funE fun _ h2 => funMA fun _ h3 => ?_
      rw [so_lowerEq]
      refine bindW (so_sub (consL rfl) (valL rfl) (varE rfl h3)) fun y _ t ht hy => ?_
      have hl := ((Msub_Success _ _ _ _).mp (congrArg Prod.fst ht)).1
      have e : st = t := congrArg Prod.snd ht
      subst e
      refine iteM (apE (apE (varE rfl (arr2 h1)) (varE rfl hy)) (varE rfl h2)) (fun _ => ?_) (fun _ => retM (varE rfl h3))
      exact apMA (apE (apE (varE rfl (ih (st.arr.length - (l+1)) (by omega) (l+1) st rfl)) (varE rfl h1)) (varE rfl h2))
        (numAdd (varE rfl h3) (litNum 1 (by decide)))
  -- scan_upper
  refine letrecSt (T := UpperS A (soH A loc, (fun _ => FEMPTY, []))) ?_ fun w1 h1 => ?_
  · intro c x l
    induction l with
    | zero =>
      intro st
      refine recE rfl rfl fun _ g1 => funE fun _ g2 => funMA fun _ g3 => ?_
      exact ifM (p := 0 = 0) (numEq (varE rfl g3) (litNum 0 (by decide))) (fun _ => retM (varE rfl g3)) (fun h => absurd rfl h)
    | succ l ih =>
      intro st
      refine recE rfl rfl fun _ g1 => funE fun _ g2 => funMA fun _ g3 => ?_
      refine ifM (p := l+1 = 0) (numEq (varE rfl g3) (litNum 0 (by decide))) (fun h => absurd h (by omega)) (fun _ => ?_)
      rw [scan_upper]
      refine bindW (so_sub (consL rfl) (valL rfl)
        (congrE (numSub (m := l+1) (n := 1) (by omega) (varE rfl g3) (litNum 1 (by decide))) (Nat.add_sub_cancel l 1)))
        fun y _ t ht hy => ?_
      refine iteM (apE (apE (varE rfl (arr2 g1)) (varE rfl g2)) (varE rfl hy)) (fun _ => ?_) (fun _ => ?_)
      · exact apMA (apE (apE (varE rfl (ih t)) (varE rfl g1)) (varE rfl g2))
          (congrE (numSub (m := l+1) (n := 1) (by omega) (varE rfl g3) (litNum 1 (by decide))) (Nat.add_sub_cancel l 1))
      · exact retM (congrE (numSub (m := l+1) (n := 1) (by omega) (varE rfl g3) (litNum 1 (by decide))) (Nat.add_sub_cancel l 1))
  -- partition_helper
  refine letrecSt (T := PartS A (soH A loc, (fun _ => FEMPTY, []))) ?_ fun w2 h2 => ?_
  · intro c x l u
    induction u using Nat.strongRecOn generalizing l with
    | ind u ih =>
      intro st
      refine recE rfl rfl fun _ g1 => funE fun _ g2 => funE fun _ g3 => funMA fun _ g4 => ?_
      rw [partition_helper]
      refine iteM (numLe (varE rfl g4) (varE rfl g3)) (fun _ => retM (varE rfl g4)) (fun _ => ?_)
      refine bindW (apMA (apE (apE (varE rfl (h0 c x l st)) (varE rfl g1)) (varE rfl g2)) (varE rfl g3)) fun i _ t ht hi => ?_
      refine bindW (apMA (apE (apE (varE rfl (h1 c x u t)) (varE rfl g1)) (varE rfl g2)) (varE rfl g4)) fun j _ t' ht' hj => ?_
      have hu := (scan_upper_index _ _ _ _ _ _ ht').1
      refine ifM (numLt (varE rfl hi) (varE rfl hj)) (fun hij => ?_) (fun hij => ?_)
      · have hju : j < u := by omega
        rw [if_pos ⟨hij, hju⟩]
        refine bindW (so_sub (consL rfl) (valL rfl) (varE rfl hi)) fun a _ t1 _ ha => ?_
        refine bindW (so_sub (consL rfl) (valL rfl) (varE rfl hj)) fun b _ t2 _ hb => ?_
        refine seqW (so_update (consL rfl) (valL rfl) (varE rfl hi) (varE rfl hb)) fun _ _ t3 _ _ => ?_
        refine seqW (so_update (consL rfl) (valL rfl) (varE rfl hj) (varE rfl ha)) fun _ _ t4 _ _ => ?_
        exact apMA (apE (apE (apE (varE rfl (ih j hju i t4)) (varE rfl g1)) (varE rfl g2)) (varE rfl hi)) (varE rfl hj)
      · rw [if_neg (fun h => hij h.1)]
        exact retM (varE rfl hj)
  -- quicksort_aux
  refine letrecSt (T := QuickS A (soH A loc, (fun _ => FEMPTY, []))) ?_ fun w3 h3 => ?_
  · intro c l u
    generalize hd : u - l = d
    induction d using Nat.strongRecOn generalizing l u with
    | ind d ih =>
      intro st
      refine recE rfl rfl fun _ g1 => funE fun _ g2 => funMA fun _ g3 => ?_
      rw [quicksort_aux]
      refine iteM (numGe (varE rfl g2) (varE rfl g3)) (fun _ => retM unitE) (fun hlt => ?_)
      refine bindW (so_sub (consL rfl) (valL rfl) (varE rfl g2)) fun x _ t _ hx => ?_
      refine bindW (apMA (apE (apE (apE (varE rfl (h2 c x l (u+1) t)) (varE rfl g1)) (varE rfl hx)) (varE rfl g2))
        (numAdd (varE rfl g3) (litNum 1 (by decide)))) fun i _ t _ hi => ?_
      refine iteM (andE (numGe (varE rfl hi) (varE rfl g2)) (numLt (varE rfl hi) (varE rfl g3))) (fun h => ?_) (fun _ => retM unitE)
      refine seqW (apMA (apE (apE (varE rfl (ih (i-l) (by omega) l i rfl t)) (varE rfl g1)) (varE rfl g2)) (varE rfl hi))
        fun _ _ t _ _ => ?_
      exact apMA (apE (apE (varE rfl (ih (u-(i+1)) (by omega) (i+1) u rfl t)) (varE rfl g1))
        (numAdd (varE rfl hi) (litNum 1 (by decide)))) (varE rfl g3)
  -- array_get_aux
  refine letrecSt (T := GetAuxS A (soH A loc, (fun _ => FEMPTY, []))) ?_ fun w4 h4 => ?_
  · intro n i
    generalize hd : n - i = d
    induction d using Nat.strongRecOn generalizing i with
    | ind d ih =>
      intro st
      refine recE rfl rfl fun _ g1 => funMA fun _ g2 => ?_
      rw [array_get_aux]
      refine iteM (numGe (varE rfl g2) (varE rfl g1)) (fun _ => retM (nilE rfl)) (fun hlt => ?_)
      refine bindW (apMA (apE (varE rfl (ih (n-(i+1)) (by omega) (i+1) rfl st)) (varE rfl g1))
        (numAdd (varE rfl g2) (litNum 1 (by decide)))) fun ys _ t _ hy => ?_
      refine bindW (so_sub (consL rfl) (valL rfl) (varE rfl g2)) fun x _ t _ hx => ?_
      exact retM (consE rfl (varE rfl hx) (varE rfl hy))
  -- array_get
  refine letfunSt (T := GetS A (soH A loc, (fun _ => FEMPTY, []))) ?_ fun w5 h5 => ?_
  · intro st
    refine clMA fun _ _ => bindW (so_len (valL rfl)) fun n _ t _ hn => ?_
    exact apMA (apE (varE rfl (h4 n 0 t)) (varE rfl hn)) (litNum 0 (by decide))
  -- array_set_aux
  refine letrecSt (T := SetAuxS A (soH A loc, (fun _ => FEMPTY, []))) ?_ fun w6 h6 => ?_
  · intro ys
    induction ys with
    | nil =>
      intro i st
      refine recE rfl rfl fun _ g1 => funMA fun u g2 => ?_
      obtain rfl : u = _ := g2
      exact matMV rfl rfl (retM unitE)
    | cons y ys ih =>
      intro i st
      refine recE rfl rfl fun _ g1 => funMA fun u g2 => ?_
      obtain ⟨z1, z2, rfl, k1, k2⟩ := g2
      refine matMV rfl rfl (seqW (so_update (consL rfl) (valL rfl) (varE rfl g1) (varE rfl k1)) fun _ _ t _ _ => ?_)
      exact apMA (apE (varE rfl (ih (i+1) t)) (numAdd (varE rfl g1) (litNum 1 (by decide)))) (varE rfl k2)
  -- array_set
  refine letfunSt (T := SetS A (soH A loc, (fun _ => FEMPTY, []))) ?_ fun w7 h7 => ?_
  · intro ys st
    exact clMA fun _ g => apMA (apE (varE rfl (h6 ys 0 st)) (litNum 0 (by decide))) (varE rfl g)
  -- quicksort
  refine letfunSt (T := SortS A (soH A loc, (fun _ => FEMPTY, []))) ?_ fun w8 h8 => ?_
  · intro c ys st
    refine clE fun _ g1 => funMA fun u g2 => ?_
    cases ys with
    | nil =>
      obtain rfl : u = _ := g2
      exact matMV rfl rfl (retM (nilE rfl))
    | cons y ys =>
      obtain ⟨z1, z2, rfl, k1, k2⟩ := g2
      refine matMV rfl rfl ?_
      refine seqW (so_alloc (n := ys.length+1) (valL rfl) (apE (varE (w := poly_array_sortProg.length_v) rfl
        (so_length A (y::ys))) (consE rfl (varE rfl k1) (varE rfl k2))) (varE rfl k1)) fun _ _ t _ _ => ?_
      refine seqW (apMA (varE rfl (h7 (y::ys) t)) (consE rfl (varE rfl k1) (varE rfl k2))) fun _ _ t _ _ => ?_
      refine seqW (apMA (apE (apE (varE rfl (h3 c 0 ys.length t)) (varE rfl g1)) (litNum 0 (by decide)))
        (apE (varE (w := poly_array_sortProg.length_v) rfl (so_length A ys)) (varE rfl k2))) fun _ _ t _ _ => ?_
      exact apMA (varE rfl (h5 t)) unitE
  exact EvalM_to_EvalSt 5 (LIST_TYPE A) STATE_EXN_TYPE (quicksort c xs) _ _ ⟨[]⟩ _
    (apMA (apE (varE rfl (h8 c xs _)) (varE rfl hc)) (varE rfl hxs)) (consL rfl) (consL rfl)

end Aux.MCUPartA
