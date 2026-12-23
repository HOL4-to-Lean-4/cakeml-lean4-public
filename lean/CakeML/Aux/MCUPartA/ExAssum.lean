/-
  Auxiliary (certificates of the translated programs, part A): the monadic example with a state invariant.
-/
import CakeML.Aux.MCUPartA.Monad
import CakeML.Translator.Monadic.Examples.TestAssumProg

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» ml_monadBase
open ml_monad_translatorBase ml_prog test_assumProg
open ml_monad_translator (EvalM MONAD PURE EqSt ArrowP ArrowM EvalM_read_heap EvalM_write_heap)
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type} {ro : Prop} {p : ffi_proj φ} {env : sem_env v} {st : state_refs}
  {H : (state_refs → hprop) × ffi_proj φ}

theorem ta_raiseF {ctor : «namespace».id modN conN} (e1 : HOL.string) (e : exp) (a : α → v → Prop)
    (hc : lookup_cons ctor env = some (1, ExnStamp 4)) (he : Eval env e (LIST_TYPE CHAR e1)) :
    EvalM ro env st (Raise (Con (some ctor) [e])) (MONAD a STATE_EXN_TYPE (failwith e1)) H :=
  raise1M (x := state_exn.Fail e1) (k := 4) (P := LIST_TYPE CHAR e1) (E := STATE_EXN_TYPE)
    (fun w hw => ⟨w, rfl, hw⟩) rfl hc he

theorem ta_raiseS {ctor : «namespace».id modN conN} (a : α → v → Prop)
    (hc : lookup_cons ctor env = some (0, ExnStamp 3)) :
    EvalM ro env st (Raise (Con (some ctor) [])) (MONAD a STATE_EXN_TYPE raise_Subscript) H :=
  raise0M (x := state_exn.Subscript) (k := 3) (E := STATE_EXN_TYPE) rfl rfl hc

theorem ta_handleS {ctor : «namespace».id modN conN} {exp1 exp2 : exp} {a : α → v → Prop}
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

theorem ta_handleF {ctor : «namespace».id modN conN} {names : List mlstring} {exp1 exp2 : exp} {a : α → v → Prop}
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

/-! references -/

theorem ta_getN (h : nsLookup env.v (Short (mlit "the_num")) = some the_num) :
    EvalM ro env st (App Opderef [Var (Short (mlit "the_num"))])
      (MONAD NUM STATE_EXN_TYPE get_the_num) (test_assumProg.STATE_REFS, p) :=
  EvalM_read_heap ro env st p (mlit "the_num") the_num NUM STATE_EXN_TYPE
    (fun s => STAR (REF_REL (LIST_TYPE CHAR) the_string s.the_string) (set_sep.cond (STATE_PINV s)))
    (fun s => s.the_num) h

theorem ta_getS (h : nsLookup env.v (Short (mlit "the_string")) = some the_string) :
    EvalM ro env st (App Opderef [Var (Short (mlit "the_string"))])
      (MONAD (LIST_TYPE CHAR) STATE_EXN_TYPE get_the_string) (test_assumProg.STATE_REFS, p) :=
  swapH (G := fun s : state_refs =>STAR (REF_REL (LIST_TYPE CHAR) the_string s.the_string)
      (STAR (REF_REL NUM the_num s.the_num) (set_sep.cond (STATE_PINV s)))) (fun _ => Aux.M6PartA.rotate _ _ _)
    (EvalM_read_heap ro env st p (mlit "the_string") the_string (LIST_TYPE CHAR) STATE_EXN_TYPE
      (fun s => STAR (REF_REL NUM the_num s.the_num) (set_sep.cond (STATE_PINV s))) (fun s => s.the_string) h)

theorem ta_setN {x : Nat} {e : exp} (h : nsLookup env.v (Short (mlit "the_num")) = some the_num)
    (hp : STATE_PINV st → STATE_PINV {st with the_num := x}) (hx : Eval env e (NUM x)) :
    EvalM ro env st (App Opassign [Var (Short (mlit "the_num")), e])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (set_the_num x)) (test_assumProg.STATE_REFS, p) :=
  swapH (G := fun s : state_refs =>STAR (STAR (REF_REL NUM the_num s.the_num)
      (REF_REL (LIST_TYPE CHAR) the_string s.the_string)) (set_sep.cond (STATE_PINV s)))
    (fun _ => Aux.M6PartA.assoc _ _ _)
    (EvalM_write_heap ro st p (mlit "the_num") the_num NUM STATE_PINV STATE_EXN_TYPE
      (fun s => REF_REL (LIST_TYPE CHAR) the_string s.the_string)
      (fun s => s.the_num) (fun x s => {s with the_num := x}) x e env (fun _ _ => rfl) (fun _ _ => rfl) h hp hx)

theorem ta_setS {x : HOL.string} {e : exp} (h : nsLookup env.v (Short (mlit "the_string")) = some the_string)
    (hp : STATE_PINV st → STATE_PINV {st with the_string := x}) (hx : Eval env e (LIST_TYPE CHAR x)) :
    EvalM ro env st (App Opassign [Var (Short (mlit "the_string")), e])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (set_the_string x)) (test_assumProg.STATE_REFS, p) :=
  swapH (G := fun s : state_refs =>STAR (STAR (REF_REL (LIST_TYPE CHAR) the_string s.the_string)
      (REF_REL NUM the_num s.the_num)) (set_sep.cond (STATE_PINV s)))
    (fun _ => by dsimp only; rw [Aux.M6PartA.comm (REF_REL (LIST_TYPE CHAR) _ _), Aux.M6PartA.assoc]; rfl)
    (EvalM_write_heap ro st p (mlit "the_string") the_string (LIST_TYPE CHAR) STATE_PINV STATE_EXN_TYPE
      (fun s => REF_REL NUM the_num s.the_num)
      (fun s => s.the_string) (fun x s => {s with the_string := x}) x e env (fun _ _ => rfl) (fun _ _ => rfl) h hp hx)

/-! pure functions -/

theorem ta_length (a : α → v → Prop) (xs : List α) : Ap (LIST_TYPE a xs) (NUM xs.length) test_assumProg.length_v := by
  induction xs with
  | nil =>
    refine recE rfl rfl fun u1 h1 => ?_
    obtain rfl : u1 = _ := h1
    exact matV rfl rfl (litNum 0 (by decide))
  | cons x xs ih =>
    refine recE rfl rfl fun u1 h1 => ?_
    obtain ⟨y, z, rfl, _, hz⟩ := h1
    exact matV rfl rfl (numAdd (apE (varE (w := test_assumProg.length_v) rfl ih) (varE rfl hz)) (litNum 1 (by decide)))

theorem ta_zip (a : α → v → Prop) (b : β → v → Prop) (xs : List α) : ∀ ys : List β,
    Ap (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE b) (xs, ys)) (LIST_TYPE (PAIR_TYPE a b) (ZIP (xs, ys))) zip_v := by
  induction xs with
  | nil =>
    intro ys
    refine recE rfl rfl fun u1 h1 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
    obtain rfl : w1 = _ := g1
    exact matV rfl rfl (matV rfl rfl (congrE (nilE rfl) (by simp [ZIP])))
  | cons x xs ih =>
    intro ys
    refine recE rfl rfl fun u1 h1 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h1
    obtain ⟨y, z, rfl, hy, hz⟩ := g1
    cases ys with
    | nil =>
      obtain rfl : w2 = _ := g2
      exact matV rfl rfl (matV rfl rfl (matV rfl rfl (congrE (nilE rfl) (by simp [ZIP]))))
    | cons y' ys =>
      obtain ⟨y2, z2, rfl, hy2, hz2⟩ := g2
      rw [ZIP]
      exact matV rfl rfl (matV rfl rfl (matV rfl rfl (consE rfl (pairE (varE rfl hy) (varE rfl hy2))
        (apE (varE (w := zip_v) rfl (ih ys)) (pairE (varE rfl hz) (varE rfl hz2))))))

theorem ta_even (n : Nat) : Ap (NUM n) (BOOL (EVEN n)) even_v := by
  induction n with
  | zero =>
    refine recE rfl rfl fun u1 h1 => ?_
    exact ifE (numEq (varE rfl h1) (litNum 0 (by decide))) (fun _ => trueE) (fun h => absurd rfl h)
  | succ n ih =>
    refine recE rfl rfl fun u1 h1 => ?_
    refine ifE (p := n + 1 = 0) (numEq (varE rfl h1) (litNum 0 (by decide))) (fun h => absurd h (by omega)) (fun _ => ?_)
    exact notE (apE (varE (w := even_v) rfl ih)
      (congrE (numSub (m := n+1) (n := 1) (by omega) (varE rfl h1) (litNum 1 (by decide))) (by omega)))

theorem ta_evenMod (n : Nat) : EVEN n ↔ n % 2 = 0 := by
  induction n with
  | zero => simp [EVEN]
  | succ n ih => rw [EVEN, ih]; omega

theorem ta_pf {n : Nat} (h : n % 2 = 0) : Ap (NUM n) (NUM (pf n)) pf_v :=
  clE fun _ h1 => ifE (apE (varE (w := even_v) rfl (ta_even n)) (varE rfl h1))
    (fun _ => congrE (varE rfl h1) (if_pos h).symm) (fun g => absurd ((ta_evenMod n).mpr h) g)

/-! monadic functions -/

theorem ta_mf (p : ffi_proj φ) {st : state_refs} {u : Unit} (h : pf_side st.the_num) :
    ArrowP ro (test_assumProg.STATE_REFS, p) (EqSt (PURE (ml_translator.Eq UNIT_TYPE u)) st)
      (MONAD NUM STATE_EXN_TYPE) mf mf_v := by
  refine arrEqSt (clMA fun _ _ => bindW (ta_getN (valL rfl)) fun z _ t ht hz => ?_)
  obtain ⟨rfl, rfl⟩ := okI rfl ht
  exact retM (apE (varE (w := pf_v) rfl (ta_pf h)) (varE rfl hz))

theorem ta_mf2 (p : ffi_proj φ) :
    ArrowP ro (test_assumProg.STATE_REFS, p) (PURE UNIT_TYPE) (MONAD UNIT_TYPE STATE_EXN_TYPE) mf2 mf2_v := by
  refine arrP fun _ st => clMA fun _ _ => bindW (ta_getN (valL rfl)) fun z _ t ht hz => ?_
  obtain ⟨rfl, rfl⟩ := okI rfl ht
  exact seqW (ta_setN (valL rfl) (fun h => h) (varE rfl hz)) fun _ _ _ _ _ => retM unitE

theorem ta_mf3 (p : ffi_proj φ) {st : state_refs} {n : Nat} (h : mf3_side st n) :
    ArrowP ro (test_assumProg.STATE_REFS, p) (EqSt (PURE (ml_translator.Eq NUM n)) st)
      (MONAD UNIT_TYPE STATE_EXN_TYPE) mf3 mf3_v :=
  arrEqSt (clMA fun _ hw => ta_setN (valL rfl) (fun g => ⟨h g, g.2⟩) (varE rfl hw))

theorem ta_mf4 (p : ffi_proj φ) :
    ArrowP ro (test_assumProg.STATE_REFS, p) (PURE UNIT_TYPE) (MONAD NUM STATE_EXN_TYPE) mf4 mf4_v :=
  arrP fun _ _ => clMA fun _ _ => ta_getN (valL rfl)

theorem ta_mf5 (p : ffi_proj φ) :
    ArrowP ro (test_assumProg.STATE_REFS, p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE) mf5 mf5_v :=
  arrP fun _ _ => clMA fun _ hw => bindW (ta_getN (valL rfl)) fun _ _ _ _ hz =>
    retM (numAdd (varE rfl hw) (varE rfl hz))

theorem ta_mf6 (c : γ → v → Prop) (p : ffi_proj φ) :
    ArrowP ro (test_assumProg.STATE_REFS, p) (PURE (LIST_TYPE c)) (MONAD NUM STATE_EXN_TYPE) mf6 mf6_v := by
  refine arrP fun xs _ => clMA fun u h => ?_
  cases xs with
  | nil =>
    obtain rfl : u = _ := h
    exact matMV rfl rfl (retM (congrE (litNum 0 (by decide)) (by simp)))
  | cons x xs =>
    obtain ⟨y, z, rfl, _, _⟩ := h
    exact matMV rfl rfl (retM (congrE (litNum 1 (by decide)) (by simp)))

theorem ta_zipEq (xs : List α) : ∀ ys : List β, ZIP (xs, ys) = xs.zip ys := by
  induction xs with
  | nil => intro ys; simp [ZIP]
  | cons x xs ih => intro ys; cases ys <;> simp [ZIP, ih]

theorem ta_mf7 (a : α → v → Prop) (b : β → v → Prop) [Nonempty β] (p : ffi_proj φ) :
    ArrowP ro (test_assumProg.STATE_REFS, p) (PURE (LIST_TYPE a))
      (ArrowM ro (test_assumProg.STATE_REFS, p) (PURE (LIST_TYPE b))
      (MONAD (LIST_TYPE (PAIR_TYPE a b)) STATE_EXN_TYPE)) mf7 mf7_v := by
  refine arrP2 fun xs st ys => clE fun _ h1 => funMA fun _ h2 => ?_
  refine bindW (B := UNIT_TYPE) (iteM (numEq (apE (varE (w := test_assumProg.length_v) rfl (ta_length a xs)) (varE rfl h1))
    (apE (varE (w := test_assumProg.length_v) rfl (ta_length b ys)) (varE rfl h2)))
    (fun _ => retM unitE) (fun _ => ta_raiseF [] _ _ (consL rfl) (nilE rfl))) fun _ _ _ _ _ => ?_
  exact retM (congrE (apE (varE (w := zip_v) rfl (ta_zip a b xs ys)) (pairE (varE rfl h1) (varE rfl h2))) (ta_zipEq xs ys))

end Aux.MCUPartA
