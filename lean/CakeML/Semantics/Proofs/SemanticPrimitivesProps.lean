/-
  Translation of CakeML `semantics/proofs/semanticPrimitivesPropsScript.sml` (milestone 1). Everything of HOL4 theory `semanticPrimitivesProps` is in namespace
  `semanticPrimitivesProps`. Ancestors: ast namespace ffi semanticPrimitives namespaceProps.
  `do_word_op`, `do_word_to_int` and `do_word_from_int` are inside a comment in the source and
  are not translated.
-/
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Aux.PartB.PrimitiveCases
import CakeML.Aux.PartB.PrimitiveEffects
import CakeML.Aux.PartB.PrimitiveTransport
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace semanticPrimitivesProps
open HOL mlstring ast «namespace» ffi semanticPrimitives namespaceProps

theorem _root_.Aux.PartB_EVERY_iff {α : Type} (P : α → Prop) : ∀ (l : List α), EVERY P l ↔ ∀ x ∈ l, P x
  | [] => by simp [EVERY]
  | a :: l => by simp [EVERY, Aux.PartB_EVERY_iff P l]

theorem _root_.Aux.LIST_REL_append {α β : Type} (R : α → β → Prop) :
    ∀ (a : List α) (b : List β) (c : List α) (d : List β),
      LIST_REL R a b → LIST_REL R c d → LIST_REL R (a ++ c) (b ++ d)
  | [], [], _, _, _, h => h
  | x :: a, y :: b, c, d, ⟨h1, h2⟩, h => ⟨h1, Aux.LIST_REL_append R a b c d h2 h⟩
  | [], _ :: _, _, _, h1, _ => h1.elim
  | _ :: _, [], _, _, h1, _ => h1.elim

theorem _root_.Aux.PartB_LIST_REL_length {α β : Type} (P : α → β → Prop) :
    ∀ l1 l2, LIST_REL P l1 l2 → l1.length = l2.length
  | [], [], _ => rfl
  | a :: l1, b :: l2, ⟨_, h2⟩ => by simp [Aux.PartB_LIST_REL_length P l1 l2 h2]
  | [], _ :: _, h1 => h1.elim
  | _ :: _, [], h1 => h1.elim

theorem _root_.Aux.LIST_REL_take {α β : Type} (R : α → β → Prop) :
    ∀ (n : Nat) (l1 : List α) (l2 : List β), LIST_REL R l1 l2 → LIST_REL R (l1.take n) (l2.take n)
  | 0, _, _, _ => by simp [LIST_REL]
  | _ + 1, [], [], _ => by simp [LIST_REL]
  | n + 1, a :: l1, b :: l2, ⟨h1, h2⟩ => ⟨h1, Aux.LIST_REL_take R n l1 l2 h2⟩
  | _ + 1, [], _ :: _, h => h.elim
  | _ + 1, _ :: _, [], h => h.elim

theorem _root_.Aux.LIST_REL_drop {α β : Type} (R : α → β → Prop) :
    ∀ (n : Nat) (l1 : List α) (l2 : List β), LIST_REL R l1 l2 → LIST_REL R (l1.drop n) (l2.drop n)
  | 0, _, _, h => by simpa using h
  | _ + 1, [], [], _ => by simp [LIST_REL]
  | n + 1, a :: l1, b :: l2, ⟨_, h2⟩ => by simpa using Aux.LIST_REL_drop R n l1 l2 h2
  | _ + 1, [], _ :: _, h => h.elim
  | _ + 1, _ :: _, [], h => h.elim

theorem _root_.Aux.PartB_EL_eq {α : Type} [Nonempty α] : ∀ (n : Nat) (l : List α) (h : n < l.length),
    EL n l = l[n]
  | 0, a :: l, _ => rfl
  | n + 1, a :: l, h => by
    show EL n l = _
    rw [Aux.PartB_EL_eq n l (by simp at h; omega)]
    rfl
  | _, [], h => by simp at h

theorem _root_.Aux.PartB_LIST_REL_iff {α β : Type} (R : α → β → Prop) :
    ∀ (l1 : List α) (l2 : List β), LIST_REL R l1 l2 ↔
      l1.length = l2.length ∧ ∀ (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length), R l1[i] l2[i]
  | [], [] => by simp [LIST_REL]
  | a :: l1, b :: l2 => by
    simp only [LIST_REL, Aux.PartB_LIST_REL_iff R l1 l2, List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨h0, hl, h⟩
      refine ⟨hl, fun i h1 h2 => ?_⟩
      cases i with
      | zero => exact h0
      | succ i => exact h i (by simp at h1; omega) (by simp at h2; omega)
    · rintro ⟨hl, h⟩
      refine ⟨h 0 (by simp) (by simp), hl, fun i h1 h2 => ?_⟩
      exact h (i + 1) (by simp; omega) (by simp; omega)
  | [], _ :: _ => by simp [LIST_REL]
  | _ :: _, [] => by simp [LIST_REL]

/- HOL4: Theorem LIST_REL_copy_array:
  LIST_REL R src1 src2 ∧
  OPTREL (λd1 d2. SND d1 = SND d2 ∧ LIST_REL R (FST d1) (FST d2)) dst1 dst2 ⇒
  OPTREL (LIST_REL R)
    (copy_array (src1,off) len dst1) (copy_array (src2,off) len dst2) -/
theorem LIST_REL_copy_array {α β : Type} (R : α → β → Prop) (src1 : List α) (src2 : List β)
    (dst1 : Option (List α × Int)) (dst2 : Option (List β × Int)) (off len : Int) :
    LIST_REL R src1 src2 ∧
    OPTREL (fun d1 d2 => d1.2 = d2.2 ∧ LIST_REL R d1.1 d2.1) dst1 dst2 →
    OPTREL (LIST_REL R) (copy_array (src1, off) len dst1) (copy_array (src2, off) len dst2) := by
  intro ⟨h1, h2⟩
  have hl := Aux.PartB_LIST_REL_length _ _ _ h1
  simp only [copy_array, LENGTH, hl]
  by_cases c : off < 0 ∨ len < 0 ∨ src2.length < Num (ABS (I (off + len)))
  · rw [if_pos c, if_pos c]; trivial
  · rw [if_neg c, if_neg c]
    have hc := Aux.LIST_REL_take R (Num (ABS (I len))) _ _
      (Aux.LIST_REL_drop R (Num (ABS (I off))) _ _ h1)
    cases dst1 with
    | none =>
      cases dst2 with
      | none => exact hc
      | some _ => exact h2.elim
    | some d1 =>
      cases dst2 with
      | none => exact h2.elim
      | some d2 =>
        obtain ⟨a, o1⟩ := d1
        obtain ⟨b, o2⟩ := d2
        obtain ⟨ho, hab⟩ := h2
        simp only at ho hab
        subst ho
        have hl2 := Aux.PartB_LIST_REL_length _ _ _ hab
        simp only [hl2]
        by_cases c2 : o1 < 0 ∨ b.length < Num (ABS (I (o1 + len)))
        · rw [if_pos c2, if_pos c2]; trivial
        · rw [if_neg c2, if_neg c2]
          exact Aux.LIST_REL_append _ _ _ _ _
            (Aux.LIST_REL_append _ _ _ _ _ (Aux.LIST_REL_take R _ _ _ hab) hc)
            (Aux.LIST_REL_drop R _ _ _ hab)

/- HOL4: Theorem LIST_REL_copy_array_SOME:
  LIST_REL R src1 src2 ∧ LIST_REL R dst1 dst2 ∧
  copy_array (src2,off) len (SOME (dst2,dstoff)) = SOME copied2 ⇒
  ∃copied1. copy_array (src1,off) len (SOME (dst1,dstoff)) = SOME copied1 ∧
            LIST_REL R copied1 copied2 -/
theorem LIST_REL_copy_array_SOME {α β : Type} (R : α → β → Prop) (src1 : List α) (src2 : List β)
    (dst1 : List α) (dst2 : List β) (off len dstoff : Int) (copied2 : List β) :
    LIST_REL R src1 src2 ∧ LIST_REL R dst1 dst2 ∧
    copy_array (src2, off) len (some (dst2, dstoff)) = some copied2 →
    ∃ copied1, copy_array (src1, off) len (some (dst1, dstoff)) = some copied1 ∧
      LIST_REL R copied1 copied2 := by
  intro ⟨h1, h2, h3⟩
  have h := LIST_REL_copy_array R src1 src2 (some (dst1, dstoff)) (some (dst2, dstoff)) off len
    ⟨h1, ⟨rfl, h2⟩⟩
  rw [h3] at h
  cases hc : copy_array (src1, off) len (some (dst1, dstoff)) with
  | none => rw [hc] at h; exact h.elim
  | some c => rw [hc] at h; exact ⟨c, rfl, h⟩

/- HOL4: Theorem LIST_REL_copy_array_SOME_forward:
  LIST_REL R src1 src2 ∧ LIST_REL R dst1 dst2 ∧
  copy_array (src1,off) len (SOME (dst1,dstoff)) = SOME copied1 ⇒
  ∃copied2. copy_array (src2,off) len (SOME (dst2,dstoff)) = SOME copied2 ∧
            LIST_REL R copied1 copied2 -/
theorem LIST_REL_copy_array_SOME_forward {α β : Type} (R : α → β → Prop) (src1 : List α)
    (src2 : List β) (dst1 : List α) (dst2 : List β) (off len dstoff : Int) (copied1 : List α) :
    LIST_REL R src1 src2 ∧ LIST_REL R dst1 dst2 ∧
    copy_array (src1, off) len (some (dst1, dstoff)) = some copied1 →
    ∃ copied2, copy_array (src2, off) len (some (dst2, dstoff)) = some copied2 ∧
      LIST_REL R copied1 copied2 := by
  intro ⟨h1, h2, h3⟩
  have h := LIST_REL_copy_array R src1 src2 (some (dst1, dstoff)) (some (dst2, dstoff)) off len
    ⟨h1, ⟨rfl, h2⟩⟩
  rw [h3] at h
  cases hc : copy_array (src2, off) len (some (dst2, dstoff)) with
  | none => rw [hc] at h; exact h.elim
  | some c => rw [hc] at h; exact ⟨c, rfl, h⟩

/- HOL4: Theorem EVERY_copy_array:
  EVERY P src ∧ OPTION_ALL (EVERY P o FST) dst ∧
  copy_array (src,off) len dst = SOME copied ⇒ EVERY P copied -/
theorem EVERY_copy_array {α : Type} (P : α → Prop) (src : List α) (dst : Option (List α × Int))
    (off len : Int) (copied : List α) :
    EVERY P src ∧ OPTION_ALL (EVERY P ∘ Prod.fst) dst ∧
    copy_array (src, off) len dst = some copied → EVERY P copied := by
  intro ⟨h1, h2, h3⟩
  have to_rel : ∀ l : List α, EVERY P l → LIST_REL (fun a b => a = b ∧ P a) l l := by
    intro l hl
    induction l with
    | nil => trivial
    | cons a l ih => exact ⟨⟨rfl, hl.1⟩, ih hl.2⟩
  have of_rel : ∀ l1 l2 : List α, LIST_REL (fun a b => a = b ∧ P a) l1 l2 → EVERY P l1 := by
    intro l1
    induction l1 with
    | nil => intro _ _; trivial
    | cons a l ih =>
      intro l2 h
      cases l2 with
      | nil => exact h.elim
      | cons b l2 => exact ⟨h.1.2, ih l2 h.2⟩
  have h := LIST_REL_copy_array (fun a b => a = b ∧ P a) src src dst dst off len
    ⟨to_rel src h1, by
      cases dst with
      | none => trivial
      | some d => exact ⟨rfl, to_rel d.1 h2⟩⟩
  rw [h3] at h
  exact of_rel copied copied h

/- HOL4: Theorem with_same_v[simp]:
   (env:'v sem_env) with v := env.v = env -/
theorem with_same_v {α : Type} (env : sem_env α) : { env with v := env.v } = env := by
  rfl

/- HOL4: Theorem unchanged_env[simp]:
  !(env : 'a sem_env).
  <| v := env.v; c := env.c |> = env -/
theorem unchanged_env {α : Type} : ∀ (env : sem_env α), ({ v := env.v, c := env.c } : sem_env α) = env := by
  intro env; rfl

/- HOL4: Theorem with_same_clock:
   (st:'ffi semanticPrimitives$state) with clock := st.clock = st -/
theorem with_same_clock {φ : Type} (st : state φ) : { st with clock := st.clock } = st := by
  rfl

/- HOL4: Theorem Boolv_11[simp]:
  Boolv b1 = Boolv b2 ⇔ (b1 = b2) -/
theorem Boolv_11 (b1 b2 : Prop) : Boolv b1 = Boolv b2 ↔ (b1 ↔ b2) := by
  by_cases h1 : b1 <;> by_cases h2 : b2 <;> simp [Boolv, h1, h2]

/- HOL4: Theorem extend_dec_env_assoc[simp]:
   !env1 env2 env3.
    extend_dec_env env1 (extend_dec_env env2 env3)
    =
    extend_dec_env (extend_dec_env env1 env2) env3 -/
theorem extend_dec_env_assoc :
    ∀ env1 env2 env3,
      extend_dec_env env1 (extend_dec_env env2 env3) = extend_dec_env (extend_dec_env env1 env2) env3 := by
  intro env1 env2 env3
  have hA : ∀ {α β γ : Type} (e1 e2 e3 : «namespace» α β γ),
      nsAppend e1 (nsAppend e2 e3) = nsAppend (nsAppend e1 e2) e3 := by
    intro α β γ e1 e2 e3
    rcases e1 with ⟨a1, b1⟩; rcases e2 with ⟨a2, b2⟩; rcases e3 with ⟨a3, b3⟩
    simp [nsAppend]
  simp only [extend_dec_env, hA]

/- HOL4: Definition shift_lookup_def[simp]:
  (shift_lookup Lsl = word_lsl) ∧
  (shift_lookup Lsr = word_lsr) ∧
  (shift_lookup Asr = word_asr) ∧
  (shift_lookup Ror = word_ror) -/
def shift_lookup {α : Type} : shift → word α → Nat → word α
  | Lsl => word_lsl
  | Lsr => word_lsr
  | Asr => word_asr
  | Ror => word_ror

/- HOL4: Definition do_shift_def[simp]:
  (do_shift sh n W8 (Word8 w) = SOME (Word8 (shift_lookup sh w n))) ∧
  (do_shift sh n W64 (Word64 w) = SOME (Word64 (shift_lookup sh w n))) ∧
  (do_shift _ _ _ _ = NONE) -/
def do_shift : shift → Nat → word_size → lit → Option lit
  | sh, n, W8, Word8 w => some (Word8 (shift_lookup sh w n))
  | sh, n, W64, Word64 w => some (Word64 (shift_lookup sh w n))
  | _, _, _, _ => none

/- HOL4: Theorem lit_same_type_refl[simp]:
   ∀l. lit_same_type l l -/
theorem lit_same_type_refl : ∀ (l : lit), lit_same_type l l := by
  intro l; cases l <;> simp [lit_same_type]

/- HOL4: Theorem lit_same_type_sym:
   ∀l1 l2. lit_same_type l1 l2 ⇒ lit_same_type l2 l1 -/
theorem lit_same_type_sym : ∀ (l1 l2 : lit), lit_same_type l1 l2 → lit_same_type l2 l1 := by
  intro l1 l2; cases l1 <;> cases l2 <;> simp [lit_same_type]

def _root_.Aux.mapApp (env2 : List (varN × v)) : match_result (List (varN × v)) → match_result (List (varN × v))
  | Match e => Match (e ++ env2)
  | No_match => No_match
  | Match_type_error => Match_type_error

mutual
theorem _root_.Aux.pmatch_app (c : env_ctor) (s : List (store_v v)) (env2 : List (varN × v)) :
    ∀ (p : pat) (x : v) (env : List (varN × v)),
      pmatch c s p x (env ++ env2) = Aux.mapApp env2 (pmatch c s p x env)
  | .Pany, x, env => by simp [pmatch, Aux.mapApp]
  | .Pvar n, x, env => by simp [pmatch, Aux.mapApp]
  | .Plit l, x, env => by
    cases x <;> simp only [pmatch] <;> (repeat' split) <;> simp_all [Aux.mapApp]
  | .Pcon none ps, x, env => by
    cases x with
    | Conv o vs =>
      cases o <;> simp only [pmatch] <;>
        (repeat' split) <;> simp_all [Aux.mapApp, Aux.pmatch_list_app c s env2 ps]
    | _ => simp [pmatch, Aux.mapApp]
  | .Pcon (some n) ps, x, env => by
    cases x with
    | Conv o vs =>
      cases o <;> simp only [pmatch] <;>
        (repeat' split) <;> simp_all [Aux.mapApp, Aux.pmatch_list_app c s env2 ps]
    | _ => simp [pmatch, Aux.mapApp]
  | .Pref p, x, env => by
    cases x <;> simp only [pmatch] <;> (repeat' split) <;> simp_all [Aux.mapApp, Aux.pmatch_app c s env2 p]
  | .Pas p i, x, env => by
    simp only [pmatch]
    exact Aux.pmatch_app c s env2 p x ((i, x) :: env)
  | .Ptannot p t, x, env => by
    simp only [pmatch]
    exact Aux.pmatch_app c s env2 p x env
theorem _root_.Aux.pmatch_list_app (c : env_ctor) (s : List (store_v v)) (env2 : List (varN × v)) :
    ∀ (ps : List pat) (xs : List v) (env : List (varN × v)),
      pmatch_list c s ps xs (env ++ env2) = Aux.mapApp env2 (pmatch_list c s ps xs env)
  | [], [], env => by simp [pmatch_list, Aux.mapApp]
  | [], _ :: _, env => by simp [pmatch_list, Aux.mapApp]
  | _ :: _, [], env => by simp [pmatch_list, Aux.mapApp]
  | p :: ps, x :: xs, env => by
    simp only [pmatch_list, Aux.pmatch_app c s env2 p x env]
    cases h : pmatch c s p x env with
    | No_match =>
      simp only [Aux.mapApp, Aux.pmatch_list_app c s env2 ps xs env]
      cases pmatch_list c s ps xs env <;> rfl
    | Match_type_error => rfl
    | Match e => exact Aux.pmatch_list_app c s env2 ps xs e
end

/- HOL4: Theorem pmatch_append:
 (!(cenv : env_ctor) (st : v store) p v env env' env''.
    (pmatch cenv st p v env = Match env') ⇒
    (pmatch cenv st p v (env++env'') = Match (env'++env''))) ∧
 (!(cenv : env_ctor) (st : v store) ps v env env' env''.
    (pmatch_list cenv st ps v env = Match env') ⇒
    (pmatch_list cenv st ps v (env++env'') = Match (env'++env''))) -/
theorem pmatch_append :
    (∀ (cenv : env_ctor) (st : store v) (p : pat) (x : v) (env env' env'' : List (varN × v)),
      pmatch cenv st p x env = Match env' →
      pmatch cenv st p x (env ++ env'') = Match (env' ++ env'')) ∧
    (∀ (cenv : env_ctor) (st : store v) (ps : List pat) (x : List v) (env env' env'' : List (varN × v)),
      pmatch_list cenv st ps x env = Match env' →
      pmatch_list cenv st ps x (env ++ env'') = Match (env' ++ env'')) := by
  constructor
  · intro cenv st p x env env' env'' h
    rw [Aux.pmatch_app, h]; rfl
  · intro cenv st ps x env env' env'' h
    rw [Aux.pmatch_list_app, h]; rfl

mutual
theorem _root_.Aux.pmatch_ext (c : env_ctor) (s : List (store_v v)) :
    ∀ (p : pat) (x : v) (env env' : List (varN × v)), pmatch c s p x env = Match env' →
      ∃ e : List (varN × v), env' = e ++ env ∧ MAP Prod.fst e = pat_bindings p
  | .Pany, x, env, env', h => by
    simp only [pmatch, match_result.Match.injEq] at h; subst h
    exact ⟨[], by simp, by simp [pat_bindings]⟩
  | .Pvar n, x, env, env', h => by
    simp only [pmatch, match_result.Match.injEq] at h; subst h
    exact ⟨[(n, x)], by simp, by simp [pat_bindings]⟩
  | .Plit l, x, env, env', h => by
    cases x <;> simp only [pmatch, reduceCtorEq] at h
    split at h
    · simp only [match_result.Match.injEq] at h; subst h
      exact ⟨[], by simp, by simp [pat_bindings]⟩
    · split at h <;> simp at h
  | .Pcon none ps, x, env, env', h => by
    cases x with
    | Conv o vs =>
      cases o with
      | none =>
        simp only [pmatch] at h
        split at h
        · simpa [pat_bindings] using Aux.pmatch_list_ext c s ps vs env env' h
        · simp at h
      | some _ => simp [pmatch] at h
    | _ => simp [pmatch] at h
  | .Pcon (some n) ps, x, env, env', h => by
    cases x with
    | Conv o vs =>
      cases o with
      | some st =>
        simp only [pmatch] at h
        split at h
        · simp at h
        · split at h
          · split at h
            · split at h
              · simpa [pat_bindings] using Aux.pmatch_list_ext c s ps vs env env' h
              · simp at h
            · simp at h
          · simp at h
      | none => simp [pmatch] at h
    | _ => simp [pmatch] at h
  | .Pref p, x, env, env', h => by
    cases x with
    | Loc b lnum =>
      simp only [pmatch] at h
      split at h
      · simp at h
      · simpa [pat_bindings] using Aux.pmatch_ext c s p _ env env' h
      · simp at h
    | _ => simp [pmatch] at h
  | .Pas p i, x, env, env', h => by
    simp only [pmatch] at h
    obtain ⟨e, he, hm⟩ := Aux.pmatch_ext c s p x ((i, x) :: env) env' h
    exact ⟨e ++ [(i, x)], by simp [he], by simp [pat_bindings, ← hm]⟩
  | .Ptannot p t, x, env, env', h => by
    simp only [pmatch] at h
    simpa [pat_bindings] using Aux.pmatch_ext c s p x env env' h
theorem _root_.Aux.pmatch_list_ext (c : env_ctor) (s : List (store_v v)) :
    ∀ (ps : List pat) (xs : List v) (env env' : List (varN × v)), pmatch_list c s ps xs env = Match env' →
      ∃ e : List (varN × v), env' = e ++ env ∧ MAP Prod.fst e = pats_bindings ps
  | [], [], env, env', h => by
    simp only [pmatch_list, match_result.Match.injEq] at h; subst h
    exact ⟨[], by simp, by simp [pats_bindings]⟩
  | [], _ :: _, env, env', h => by simp [pmatch_list] at h
  | _ :: _, [], env, env', h => by simp [pmatch_list] at h
  | p :: ps, x :: xs, env, env', h => by
    simp only [pmatch_list] at h
    cases h1 : pmatch c s p x env with
    | No_match =>
      rw [h1] at h; simp only at h
      split at h <;> simp at h
    | Match_type_error => rw [h1] at h; simp at h
    | Match e1 =>
      rw [h1] at h; simp only at h
      obtain ⟨a, ha, hma⟩ := Aux.pmatch_ext c s p x env e1 h1
      obtain ⟨b, hb, hmb⟩ := Aux.pmatch_list_ext c s ps xs e1 env' h
      exact ⟨b ++ a, by simp [hb, ha], by simp [pats_bindings, ← hma, ← hmb]⟩
end

theorem _root_.Aux.ALOOKUP_append_some {α β : Type} (k : α) (r : β) :
    ∀ (l1 l2 : List (α × β)), ALOOKUP l1 k = some r → ALOOKUP (l1 ++ l2) k = some r
  | [], _, h => by simp [ALOOKUP] at h
  | (a, b) :: l1, l2, h => by
    simp only [ALOOKUP, List.cons_append] at h ⊢
    split
    · rename_i h'; simp only [h', if_true] at h; exact h
    · rename_i h'; simp only [h', if_false] at h; exact Aux.ALOOKUP_append_some k r l1 l2 h

theorem _root_.Aux.nsLookup_nsAppend_some {α β γ : Type} :
    ∀ (e1 e2 : «namespace» α β γ) (i : «namespace».id α β) (r : γ),
      nsLookup e1 i = some r → nsLookup (nsAppend e1 e2) i = some r
  | .Bind v1 m1, .Bind v2 m2, .Short n, r, h => by
    simp only [nsAppend, nsLookup] at h ⊢
    exact Aux.ALOOKUP_append_some _ _ _ _ h
  | .Bind v1 m1, .Bind v2 m2, .Long mn i, r, h => by
    simp only [nsAppend, nsLookup] at h ⊢
    cases h1 : ALOOKUP m1 mn with
    | none => rw [h1] at h; simp at h
    | some env =>
      rw [h1] at h
      rw [Aux.ALOOKUP_append_some _ _ _ _ h1]
      exact h

mutual
theorem _root_.Aux.pmatch_nsApp (ns ns' : env_ctor) (s : List (store_v v)) :
    ∀ (p : pat) (x : v) (env : List (varN × v)) (r : match_result (List (varN × v))),
      r ≠ Match_type_error → pmatch ns s p x env = r → pmatch (nsAppend ns ns') s p x env = r
  | .Pany, x, env, r, hr, h => by simp only [pmatch] at h ⊢; exact h
  | .Pvar n, x, env, r, hr, h => by simp only [pmatch] at h ⊢; exact h
  | .Plit l, x, env, r, hr, h => by cases x <;> simp only [pmatch] at h ⊢ <;> exact h
  | .Pcon none ps, x, env, r, hr, h => by
    cases x with
    | Conv o vs =>
      cases o with
      | none =>
        simp only [pmatch] at h ⊢
        split at h
        · rw [if_pos ‹_›]; exact Aux.pmatch_list_nsApp ns ns' s ps vs env r hr h
        · rw [if_neg ‹_›]; exact h
      | some _ => simp only [pmatch] at h ⊢; exact h
    | _ => simp only [pmatch] at h ⊢; exact h
  | .Pcon (some n) ps, x, env, r, hr, h => by
    cases x with
    | Conv o vs =>
      cases o with
      | some st =>
        simp only [pmatch] at h ⊢
        cases hl : nsLookup ns n with
        | none => rw [hl] at h; exact absurd h.symm hr
        | some p =>
          obtain ⟨l, st'⟩ := p
          rw [hl] at h
          rw [Aux.nsLookup_nsAppend_some ns ns' n _ hl]
          simp only at h ⊢
          by_cases c1 : same_type st' st ∧ LENGTH ps = l
          · rw [if_pos c1] at h ⊢
            by_cases c2 : same_ctor st' st
            · rw [if_pos c2] at h ⊢
              by_cases c3 : LENGTH vs = l
              · rw [if_pos c3] at h ⊢
                exact Aux.pmatch_list_nsApp ns ns' s ps vs env r hr h
              · rw [if_neg c3] at h ⊢; exact h
            · rw [if_neg c2] at h ⊢; exact h
          · rw [if_neg c1] at h ⊢; exact h
      | none => simp only [pmatch] at h ⊢; exact h
    | _ => simp only [pmatch] at h ⊢; exact h
  | .Pref p, x, env, r, hr, h => by
    cases x with
    | Loc b lnum =>
      simp only [pmatch] at h ⊢
      cases hs : store_lookup lnum s with
      | none => rw [hs] at h; exact h
      | some sv =>
        rw [hs] at h
        cases sv with
        | Refv y => exact Aux.pmatch_nsApp ns ns' s p y env r hr h
        | _ => exact h
    | _ => simp only [pmatch] at h ⊢; exact h
  | .Pas p i, x, env, r, hr, h => by
    simp only [pmatch] at h ⊢
    exact Aux.pmatch_nsApp ns ns' s p x ((i, x) :: env) r hr h
  | .Ptannot p t, x, env, r, hr, h => by
    simp only [pmatch] at h ⊢
    exact Aux.pmatch_nsApp ns ns' s p x env r hr h
theorem _root_.Aux.pmatch_list_nsApp (ns ns' : env_ctor) (s : List (store_v v)) :
    ∀ (ps : List pat) (xs : List v) (env : List (varN × v)) (r : match_result (List (varN × v))),
      r ≠ Match_type_error → pmatch_list ns s ps xs env = r → pmatch_list (nsAppend ns ns') s ps xs env = r
  | [], [], env, r, hr, h => by simp only [pmatch_list] at h ⊢; exact h
  | [], _ :: _, env, r, hr, h => by simp only [pmatch_list] at h ⊢; exact h
  | _ :: _, [], env, r, hr, h => by simp only [pmatch_list] at h ⊢; exact h
  | p :: ps, x :: xs, env, r, hr, h => by
    simp only [pmatch_list] at h ⊢
    cases h1 : pmatch ns s p x env with
    | No_match =>
      rw [Aux.pmatch_nsApp ns ns' s p x env No_match (by simp) h1]
      rw [h1] at h; simp only at h ⊢
      cases h2 : pmatch_list ns s ps xs env with
      | No_match =>
        rw [Aux.pmatch_list_nsApp ns ns' s ps xs env No_match (by simp) h2]
        rw [h2] at h; exact h
      | Match_type_error => rw [h2] at h; exact absurd h.symm hr
      | Match m =>
        rw [Aux.pmatch_list_nsApp ns ns' s ps xs env (Match m) (by simp) h2]
        rw [h2] at h; exact h
    | Match_type_error => rw [h1] at h; exact absurd h.symm hr
    | Match e =>
      rw [Aux.pmatch_nsApp ns ns' s p x env (Match e) (by simp) h1]
      rw [h1] at h; simp only at h ⊢
      exact Aux.pmatch_list_nsApp ns ns' s ps xs e r hr h
end

/- HOL4: Theorem pmatch_extend:
 (!cenv s p v env env' env''.
  pmatch cenv s p v env = Match env'
  ⇒
  ?env''. env' = env'' ++ env ∧ MAP FST env'' = pat_bindings p) ∧
 (!cenv s ps vs env env' env''.
  pmatch_list cenv s ps vs env = Match env'
  ⇒
  ?env''. env' = env'' ++ env ∧ MAP FST env'' = pats_bindings ps)
  Lean: the outer `env''` is unused in HOL4 and has a free type ('a, resp. 'b); it is kept as a
  binder of an implicit type variable. -/
theorem pmatch_extend {α β : Type} :
    (∀ cenv s p (x : v) env env' (env'' : α),
      pmatch cenv s p x env = Match env' →
      ∃ env'' : List (varN × v), env' = env'' ++ env ∧ MAP Prod.fst env'' = pat_bindings p) ∧
    (∀ cenv s ps (xs : List v) env env' (env'' : β),
      pmatch_list cenv s ps xs env = Match env' →
      ∃ env'' : List (varN × v), env' = env'' ++ env ∧ MAP Prod.fst env'' = pats_bindings ps) := by
  exact ⟨fun cenv s p x env env' _ h => Aux.pmatch_ext cenv s p x env env' h,
    fun cenv s ps xs env env' _ h => Aux.pmatch_list_ext cenv s ps xs env env' h⟩

/- HOL4: Theorem pmatch_nsAppend:
  (∀ns st pat v env m ns'.
    (pmatch ns st pat v env = No_match
   ⇒ pmatch (nsAppend ns ns') st pat v env = No_match) ∧
    (pmatch ns st pat v env = Match m
   ⇒ pmatch (nsAppend ns ns') st pat v env = Match m)) ∧
  (∀ns st pats vs env m ns'.
    (pmatch_list ns st pats vs env = No_match
   ⇒ pmatch_list (nsAppend ns ns') st pats vs env = No_match) ∧
    (pmatch_list ns st pats vs env = Match m
   ⇒ pmatch_list (nsAppend ns ns') st pats vs env = Match m)) -/
theorem pmatch_nsAppend :
    (∀ ns st (pt : pat) (x : v) env m ns',
      (pmatch ns st pt x env = No_match → pmatch (nsAppend ns ns') st pt x env = No_match) ∧
      (pmatch ns st pt x env = Match m → pmatch (nsAppend ns ns') st pt x env = Match m)) ∧
    (∀ ns st (pats : List pat) (xs : List v) env m ns',
      (pmatch_list ns st pats xs env = No_match → pmatch_list (nsAppend ns ns') st pats xs env = No_match) ∧
      (pmatch_list ns st pats xs env = Match m → pmatch_list (nsAppend ns ns') st pats xs env = Match m)) := by
  refine ⟨fun ns st pt x env m ns' => ⟨?_, ?_⟩, fun ns st pats xs env m ns' => ⟨?_, ?_⟩⟩
  · exact Aux.pmatch_nsApp ns ns' st pt x env _ (by simp)
  · exact Aux.pmatch_nsApp ns ns' st pt x env _ (by simp)
  · exact Aux.pmatch_list_nsApp ns ns' st pats xs env _ (by simp)
  · exact Aux.pmatch_list_nsApp ns ns' st pats xs env _ (by simp)

/- HOL4: Theorem pmatch_nsAppend_No_match = (derived from pmatch_nsAppend); stored statement:
  ⊢ ∀ns st pat v env m ns'. pmatch ns st pat v env = No_match ⇒ pmatch (nsAppend ns ns') st pat v env = No_match -/
theorem pmatch_nsAppend_No_match :
    ∀ ns st (pt : pat) (x : v) env (m : List (varN × v)) ns',
      pmatch ns st pt x env = No_match → pmatch (nsAppend ns ns') st pt x env = No_match := by
  intro ns st pt x env m ns'
  exact Aux.pmatch_nsApp ns ns' st pt x env _ (by simp)

/- HOL4: Theorem pmatch_nsAppend_Match = (derived from pmatch_nsAppend); stored statement:
  ⊢ ∀ns st pat v env m ns'. pmatch ns st pat v env = Match m ⇒ pmatch (nsAppend ns ns') st pat v env = Match m -/
theorem pmatch_nsAppend_Match :
    ∀ ns st (pt : pat) (x : v) env m ns',
      pmatch ns st pt x env = Match m → pmatch (nsAppend ns ns') st pt x env = Match m := by
  intro ns st pt x env m ns'
  exact Aux.pmatch_nsApp ns ns' st pt x env _ (by simp)

/- HOL4: Theorem pmatch_acc:
  (!envc store p v env env' env2.
    (pmatch envc store p v env = Match env' ⇔
     pmatch envc store p v (env++env2) = Match (env'++env2)) ∧
    (pmatch envc store p v env = No_match ⇔
     pmatch envc store p v (env++env2) = No_match) ∧
    (pmatch envc store p v env = Match_type_error ⇔
     pmatch envc store p v (env++env2) = Match_type_error)) ∧
  (!envc store ps vs env env' env2.
    (pmatch_list envc store ps vs env = Match env' ⇔
     pmatch_list envc store ps vs (env++env2) = Match (env'++env2)) ∧
    (pmatch_list envc store ps vs env = No_match ⇔
     pmatch_list envc store ps vs (env++env2) = No_match) ∧
    (pmatch_list envc store ps vs env = Match_type_error ⇔
     pmatch_list envc store ps vs (env++env2) = Match_type_error)) -/
theorem pmatch_acc :
    (∀ envc store p (x : v) env env' env2,
      (pmatch envc store p x env = Match env' ↔ pmatch envc store p x (env ++ env2) = Match (env' ++ env2)) ∧
      (pmatch envc store p x env = No_match ↔ pmatch envc store p x (env ++ env2) = No_match) ∧
      (pmatch envc store p x env = Match_type_error ↔
        pmatch envc store p x (env ++ env2) = Match_type_error)) ∧
    (∀ envc store ps (xs : List v) env env' env2,
      (pmatch_list envc store ps xs env = Match env' ↔
        pmatch_list envc store ps xs (env ++ env2) = Match (env' ++ env2)) ∧
      (pmatch_list envc store ps xs env = No_match ↔ pmatch_list envc store ps xs (env ++ env2) = No_match) ∧
      (pmatch_list envc store ps xs env = Match_type_error ↔
        pmatch_list envc store ps xs (env ++ env2) = Match_type_error)) := by
  constructor
  · intro envc store p x env env' env2
    rw [Aux.pmatch_app]
    cases pmatch envc store p x env <;> simp [Aux.mapApp]
  · intro envc store ps xs env env' env2
    rw [Aux.pmatch_list_app]
    cases pmatch_list envc store ps xs env <;> simp [Aux.mapApp]

/- HOL4: Theorem pair_case_eq[local]:
  pair_CASE x f = v ⇔ ?x1 x2. x = (x1,x2) ∧ f x1 x2 = v
  Lean: `pair_CASE x f` is `match x with | (x1, x2) => f x1 x2`. -/
theorem pair_case_eq {α β γ : Type} (x : α × β) (f : α → β → γ) (y : γ) :
    (match x with | (x1, x2) => f x1 x2) = y ↔ ∃ x1 x2, x = (x1, x2) ∧ f x1 x2 = y := by
  rcases x with ⟨a, b⟩
  constructor
  · intro h; exact ⟨a, b, rfl, h⟩
  · rintro ⟨x1, x2, h, h2⟩; cases h; exact h2

/- HOL4: Theorem pair_lam_lem[local]:
  !f v z. (let (x,y) = z in f x y) = v ⇔ ∃x1 x2. z = (x1,x2) ∧ (f x1 x2 = v) -/
theorem pair_lam_lem {α β γ : Type} :
    ∀ (f : α → β → γ) (y0 : γ) (z : α × β),
      (let (x, y) := z; f x y) = y0 ↔ ∃ x1 x2, z = (x1, x2) ∧ f x1 x2 = y0 := by
  intro f y0 z; rcases z with ⟨a, b⟩
  constructor
  · intro h; exact ⟨a, b, rfl, h⟩
  · rintro ⟨x1, x2, h, h2⟩; cases h; exact h2

/- HOL4: Theorem do_app_cases = (derived; stored statement in
  hol4/export/semanticPrimitivesProps.txt, `semanticPrimitivesProps.do_app_cases`):
  ⊢ do_app (s,t) op vs = SOME (st',v) ⇔ (one disjunct per operator, in the order of the export).
  Lean: the result `v` is `r`, `op` is `o`; the HOL4 primed/superscripted existential
  variable names are renamed (x1, i4, lnum5, ...); `ws❲n❳` is `EL n ws`, `ws❲n ↦ x❳` is
  `LUPDATE x n ws`, `w ' i` is `fcp_index w i`, `(i :+ b) w` is `FCP_UPDATE i b w`,
  `&n` is `(n : Int)`, `T`/`F` are `True`/`False`, `«end»` quotes the keyword. -/
theorem do_app_cases {α : Type} (s : List (store_v v)) (t : ffi_state α) (o : op) (vs : List v)
    (st' : List (store_v v) × ffi_state α) (r : result v v) :
    do_app (s, t) o vs = some (st', r) ↔
    (∃ a ty x, o = Arith a ty ∧ EVERY (check_type ty) vs ∧ do_arith a ty vs = some x ∧
      (match x with
       | Sum.inl exn => (some ((s, t), Rerr (Rraise exn)) : Option ((List (store_v v) × ffi_state α) × result v v))
       | Sum.inr res => some ((s, t), Rval res)) = some (st', r)) ∨
    (∃ a2 x, o = UnsafeIndexArith a2 ∧ do_unsafe_index_arith s a2 vs = some x ∧
      (match x with
       | Sum.inl exn => (some ((s, t), Rerr (Rraise exn)) : Option ((List (store_v v) × ffi_state α) × result v v))
       | Sum.inr res => some ((s, t), Rval res)) = some (st', r)) ∨
    (∃ tst res, o = UnsafeIndexTest tst ∧ do_unsafe_index_test s tst vs = some res ∧ (s, t) = st' ∧
      Rval (Boolv res) = r) ∨
    (∃ ty1 ty2 x10 l, o = FromTo ty1 ty2 ∧ vs = x10 :: l ∧
      (¬check_type ty1 x10 ∨
        ∃ x, l = [] ∧ do_conversion x10 ty1 ty2 = some x ∧
          (match x with
           | Sum.inl exn => (some ((s, t), Rerr (Rraise exn)) : Option ((List (store_v v) × ffi_state α) × result v v))
           | Sum.inr res => some ((s, t), Rval res)) = some (st', r)) ∧
      check_type ty1 x10) ∨
    (∃ v1 v2 b, o = Equality ∧ vs = [v1, v2] ∧ do_eq v1 v2 = Eq_val b ∧ (s, t) = st' ∧ Rval (Boolv b) = r) ∨
    (∃ v1' v2' n, o = PolyCompare ∧ vs = [v1', v2'] ∧ do_compare v1' v2' = Cmp_val n ∧ (s, t) = st' ∧
      Rval (Litv (IntLit n)) = r) ∨
    (∃ tst' test_ty v1'' v2'' b, o = Test tst' test_ty ∧ vs = [v1'', v2''] ∧
      do_test tst' test_ty v1'' v2'' = Eq_val b ∧ (s, t) = st' ∧ Rval (Boolv b) = r) ∨
    (∃ b lnum x s', o = Opassign ∧ vs = [Loc b lnum, x] ∧ store_assign lnum (Refv x) s = some s' ∧
      (s', t) = st' ∧ r = Rval (Conv none [])) ∨
    (∃ x s' n, o = Opref ∧ vs = [x] ∧ store_alloc (Refv x) s = (s', n) ∧ (s', t) = st' ∧
      Rval (Loc True n) = r) ∨
    (∃ b' n x, o = Opderef ∧ vs = [Loc b' n] ∧ store_lookup n s = some (Refv x) ∧ (s, t) = st' ∧ Rval x = r) ∨
    (∃ v190 w n', o = Aw8alloc ∧ vs = Litv (IntLit n') :: Litv (Word8 w) :: v190 ∧
      (¬(n' < 0) ∨ v190 = [] ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
      (n' < 0 ∨
        ∃ s' lnum, v190 = [] ∧ store_alloc (W8array (REPLICATE (Num (ABS n')) w)) s = (s', lnum) ∧
          (s', t) = st' ∧ Rval (Loc True lnum) = r)) ∨
    (∃ v302 lnum' v310 i, o = Aw8sub ∧ vs = Loc v302 lnum' :: Litv (IntLit i) :: v310 ∧
      (¬(i < 0) ∨ ∃ ws, v310 = [] ∧ store_lookup lnum' s = some (W8array ws) ∧ (s, t) = st' ∧
        r = Rerr (Rraise sub_exn_v)) ∧
      (i < 0 ∨
        ∃ ws, v310 = [] ∧ store_lookup lnum' s = some (W8array ws) ∧
          (¬(Num (ABS i) ≥ LENGTH ws) ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
          (Num (ABS i) ≥ LENGTH ws ∨ (s, t) = st' ∧ Rval (Litv (Word8 (EL (Num (ABS i)) ws))) = r))) ∨
    (∃ v382 n'' ws, o = Aw8length ∧ vs = [Loc v382 n''] ∧ store_lookup n'' s = some (W8array ws) ∧
      (s, t) = st' ∧ Rval (Litv (IntLit (LENGTH ws : Int))) = r) ∨
    (∃ v430 lnum3 w' «end» start ws,
      o = Aw8ScanEq ∧ vs = [Litv (IntLit start), Litv (IntLit «end»), Litv (Word8 w'), Loc v430 lnum3] ∧
      store_lookup lnum3 s = some (W8array ws) ∧
      ((¬(0 ≤ start) ∨ ¬(start ≤ (LENGTH ws : Int)) ∨ ¬(0 ≤ «end») ∨ ¬(«end» ≤ (LENGTH ws : Int))) ∨
        (¬(Num «end» ≤ Num start) ∨ (s, t) = st' ∧ Rval (Litv (IntLit ((Num «end» : Nat) : Int))) = r) ∧
        (Num «end» ≤ Num start ∨
          (s, t) = st' ∧
          Rval (Litv (IntLit ((Num start +
            LENGTH (SPLITP (fun x => x = w') (DROP (Num start) (TAKE (Num «end») ws))).1 : Nat) : Int))) = r)) ∧
      (0 ≤ start ∧ start ≤ (LENGTH ws : Int) ∧ 0 ≤ «end» ∧ «end» ≤ (LENGTH ws : Int) ∨
        (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v))) ∨
    (∃ v598 lnum4 w'' end' start' ws,
      o = Aw8ScanNeq ∧ vs = [Litv (IntLit start'), Litv (IntLit end'), Litv (Word8 w''), Loc v598 lnum4] ∧
      store_lookup lnum4 s = some (W8array ws) ∧
      ((¬(0 ≤ start') ∨ ¬(start' ≤ (LENGTH ws : Int)) ∨ ¬(0 ≤ end') ∨ ¬(end' ≤ (LENGTH ws : Int))) ∨
        (¬(Num end' ≤ Num start') ∨ (s, t) = st' ∧ Rval (Litv (IntLit ((Num end' : Nat) : Int))) = r) ∧
        (Num end' ≤ Num start' ∨
          (s, t) = st' ∧
          Rval (Litv (IntLit ((Num start' +
            LENGTH (SPLITP (fun x => x ≠ w'') (DROP (Num start') (TAKE (Num end') ws))).1 : Nat) : Int))) = r)) ∧
      (0 ≤ start' ∧ start' ≤ (LENGTH ws : Int) ∧ 0 ≤ end' ∧ end' ≤ (LENGTH ws : Int) ∨
        (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v))) ∨
    (∃ v754 lnum5 v766 w3 i2,
      o = Aw8update ∧ vs = Loc v754 lnum5 :: Litv (IntLit i2) :: Litv (Word8 w3) :: v766 ∧
      (¬(i2 < 0) ∨
        ∃ ws, v766 = [] ∧ store_lookup lnum5 s = some (W8array ws) ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
      (i2 < 0 ∨
        ∃ ws, v766 = [] ∧ store_lookup lnum5 s = some (W8array ws) ∧
          (¬(Num (ABS i2) ≥ LENGTH ws) ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
          (Num (ABS i2) ≥ LENGTH ws ∨
            ∃ s', store_assign lnum5 (W8array (LUPDATE w3 (Num (ABS i2)) ws)) s = some s' ∧ (s', t) = st' ∧
              r = Rval (Conv none [])))) ∨
    (∃ v878 lnum7 i4 ws,
      o = Aw8subBit ∧ vs = [Loc v878 lnum7, Litv (IntLit i4)] ∧ store_lookup lnum7 s = some (W8array ws) ∧
      ((¬(0 ≤ i4) ∨ ¬(i4 < ((8 * LENGTH ws : Nat) : Int))) ∨
        (s, t) = st' ∧ Rval (Boolv (fcp_index (EL (Num i4 / 8) ws) (Num i4 % 8))) = r) ∧
      (0 ≤ i4 ∧ i4 < ((8 * LENGTH ws : Nat) : Int) ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v))) ∨
    (∃ v958 lnum8 v965 x2 l,
      o = Aw8updateBit ∧ vs = Loc v958 lnum8 :: v965 :: x2 :: l ∧ (x2 = Boolv True ∨ x2 = Boolv False) ∧
      (x2 ≠ Boolv True ∧ x2 ≠ Boolv False ∨
        ∃ i5 ws, v965 = Litv (IntLit i5) ∧ l = [] ∧ store_lookup lnum8 s = some (W8array ws) ∧
          ((¬(0 ≤ i5) ∨ ¬(i5 < ((8 * LENGTH ws : Nat) : Int))) ∨
            ∃ s',
              store_assign lnum8
                (W8array (LUPDATE (FCP_UPDATE (Num i5 % 8) (x2 = Boolv True) (EL (Num i5 / 8) ws)) (Num i5 / 8) ws))
                s = some s' ∧ (s', t) = st' ∧ r = Rval (Conv none [])) ∧
          (0 ≤ i5 ∧ i5 < ((8 * LENGTH ws : Nat) : Int) ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)))) ∨
    (∃ len off str,
      o = CopyStrStr ∧ vs = [Litv (StrLit str), Litv (IntLit off), Litv (IntLit len)] ∧ (s, t) = st' ∧
      (copy_array (explode str, off) len none = none ∧ r = Rerr (Rraise sub_exn_v) ∨
        ∃ cs, copy_array (explode str, off) len none = some cs ∧ Rval (Litv (StrLit (implode cs))) = r)) ∨
    (∃ v1190 dst dstoff len' off' str' ws,
      o = CopyStrAw8 ∧
      vs = [Litv (StrLit str'), Litv (IntLit off'), Litv (IntLit len'), Loc v1190 dst, Litv (IntLit dstoff)] ∧
      store_lookup dst s = some (W8array ws) ∧
      (copy_array (explode str', off') len' (some (ws_to_chars ws, dstoff)) = none ∧ (s, t) = st' ∧
        r = Rerr (Rraise sub_exn_v) ∨
        ∃ cs s',
          copy_array (explode str', off') len' (some (ws_to_chars ws, dstoff)) = some cs ∧
          store_assign dst (W8array (chars_to_ws cs)) s = some s' ∧ (s', t) = st' ∧ r = Rval (Conv none []))) ∨
    (∃ v1390 src len'' off'' ws,
      o = CopyAw8Str ∧ vs = [Loc v1390 src, Litv (IntLit off''), Litv (IntLit len'')] ∧
      store_lookup src s = some (W8array ws) ∧ (s, t) = st' ∧
      (copy_array (ws, off'') len'' none = none ∧ r = Rerr (Rraise sub_exn_v) ∨
        ∃ ws', copy_array (ws, off'') len'' none = some ws' ∧ Rval (Litv (StrLit (implode (ws_to_chars ws')))) = r)) ∨
    (∃ v1514 src' v1554 dst' dstoff' len3 off3 ws ds,
      o = CopyAw8Aw8 ∧
      vs = [Loc v1514 src', Litv (IntLit off3), Litv (IntLit len3), Loc v1554 dst', Litv (IntLit dstoff')] ∧
      store_lookup src' s = some (W8array ws) ∧ store_lookup dst' s = some (W8array ds) ∧
      (copy_array (ws, off3) len3 (some (ds, dstoff')) = none ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v) ∨
        ∃ ws' s',
          copy_array (ws, off3) len3 (some (ds, dstoff')) = some ws' ∧ store_assign dst' (W8array ws') s = some s' ∧
          (s', t) = st' ∧ r = Rval (Conv none []))) ∨
    (∃ len4 off4 vs',
      o = CopyVecVec ∧ vs = [Vectorv vs', Litv (IntLit off4), Litv (IntLit len4)] ∧ (s, t) = st' ∧
      (copy_array (vs', off4) len4 none = none ∧ r = Rerr (Rraise sub_exn_v) ∨
        ∃ cs, copy_array (vs', off4) len4 none = some cs ∧ Rval (Vectorv cs) = r)) ∨
    (∃ v1850 dst'' dstoff'' len5 off5 vs' ws,
      o = CopyVecArr ∧
      vs = [Vectorv vs', Litv (IntLit off5), Litv (IntLit len5), Loc v1850 dst'', Litv (IntLit dstoff'')] ∧
      store_lookup dst'' s = some (Varray ws) ∧
      (copy_array (vs', off5) len5 (some (ws, dstoff'')) = none ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v) ∨
        ∃ cs s',
          copy_array (vs', off5) len5 (some (ws, dstoff'')) = some cs ∧ store_assign dst'' (Varray cs) s = some s' ∧
          (s', t) = st' ∧ r = Rval (Conv none []))) ∨
    (∃ v2038 src'' len6 off6 ws,
      o = CopyArrVec ∧ vs = [Loc v2038 src'', Litv (IntLit off6), Litv (IntLit len6)] ∧
      store_lookup src'' s = some (Varray ws) ∧ (s, t) = st' ∧
      (copy_array (ws, off6) len6 none = none ∧ r = Rerr (Rraise sub_exn_v) ∨
        ∃ ws', copy_array (ws, off6) len6 none = some ws' ∧ Rval (Vectorv ws') = r)) ∨
    (∃ v2162 src3 v2202 dst3 dstoff3 len7 off7 ws ds,
      o = CopyArrArr ∧
      vs = [Loc v2162 src3, Litv (IntLit off7), Litv (IntLit len7), Loc v2202 dst3, Litv (IntLit dstoff3)] ∧
      store_lookup src3 s = some (Varray ws) ∧ store_lookup dst3 s = some (Varray ds) ∧
      (copy_array (ws, off7) len7 (some (ds, dstoff3)) = none ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v) ∨
        ∃ ws' s',
          copy_array (ws, off7) len7 (some (ds, dstoff3)) = some ws' ∧ store_assign dst3 (Varray ws') s = some s' ∧
          (s', t) = st' ∧ r = Rval (Conv none []))) ∨
    (∃ v2362 dst4 str_arg bs new_bs s',
      o = XorAw8Str_unsafe ∧ vs = [Loc v2362 dst4, Litv (StrLit str_arg)] ∧
      store_lookup dst4 s = some (W8array bs) ∧ xor_bytes (MAP (n2w ∘ ORD) (explode str_arg)) bs = some new_bs ∧
      store_assign dst4 (W8array new_bs) s = some s' ∧ (s', t) = st' ∧ r = Rval (Conv none [])) ∨
    (∃ x4 ls, o = Implode ∧ vs = [x4] ∧ v_to_char_list x4 = some ls ∧ (s, t) = st' ∧
      Rval (Litv (StrLit (implode ls))) = r) ∨
    (∃ str, o = Explode ∧ vs = [Litv (StrLit str)] ∧ (s, t) = st' ∧
      Rval (list_to_v (MAP (fun c => Litv (.Char c)) (explode str))) = r) ∨
    (∃ v2433 v2438 i8,
      o = Strsub ∧ vs = v2433 :: Litv (IntLit i8) :: v2438 ∧
      (¬(i8 < 0) ∨
        ∃ str'', v2433 = Litv (StrLit str'') ∧ v2438 = [] ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
      (i8 < 0 ∨
        ∃ str'', v2433 = Litv (StrLit str'') ∧ v2438 = [] ∧
          (¬(Num (ABS i8) ≥ strlen str'') ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
          (Num (ABS i8) ≥ strlen str'' ∨
            (s, t) = st' ∧ Rval (Litv (.Char (EL (Num (ABS i8)) (explode str'')))) = r))) ∨
    (∃ str6, o = Strlen ∧ vs = [Litv (StrLit str6)] ∧ (s, t) = st' ∧
      Rval (Litv (IntLit (strlen str6 : Int))) = r) ∨
    (∃ v2586 str4 c end2 start2,
      o = StrScanEq ∧
      vs = Litv (IntLit start2) :: Litv (IntLit end2) :: Litv (.Char c) :: Litv (StrLit str4) :: v2586 ∧
      ((¬(0 ≤ start2) ∨ ¬(start2 ≤ (strlen str4 : Int)) ∨ ¬(0 ≤ end2) ∨ ¬(end2 ≤ (strlen str4 : Int))) ∨
        v2586 = [] ∧ (s, t) = st' ∧
        Rval (Litv (IntLit ((scan_eq (Num start2) (Num end2) c str4 : Nat) : Int))) = r) ∧
      (0 ≤ start2 ∧ start2 ≤ (strlen str4 : Int) ∧ 0 ≤ end2 ∧ end2 ≤ (strlen str4 : Int) ∨
        v2586 = [] ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v))) ∨
    (∃ v2766 str5 c' end3 start3,
      o = StrScanNeq ∧
      vs = Litv (IntLit start3) :: Litv (IntLit end3) :: Litv (.Char c') :: Litv (StrLit str5) :: v2766 ∧
      ((¬(0 ≤ start3) ∨ ¬(start3 ≤ (strlen str5 : Int)) ∨ ¬(0 ≤ end3) ∨ ¬(end3 ≤ (strlen str5 : Int))) ∨
        v2766 = [] ∧ (s, t) = st' ∧
        Rval (Litv (IntLit ((scan_neq (Num start3) (Num end3) c' str5 : Nat) : Int))) = r) ∧
      (0 ≤ start3 ∧ start3 ≤ (strlen str5 : Int) ∧ 0 ≤ end3 ∧ end3 ≤ (strlen str5 : Int) ∨
        v2766 = [] ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v))) ∨
    (∃ x5 vs' str, o = Strcat ∧ vs = [x5] ∧ v_to_list x5 = some vs' ∧ vs_to_string vs' = some str ∧
      (s, t) = st' ∧ Rval (Litv (StrLit str)) = r) ∨
    (∃ x6 vs', o = VfromList ∧ vs = [x6] ∧ v_to_list x6 = some vs' ∧ (s, t) = st' ∧ Rval (Vectorv vs') = r) ∨
    (∃ v2949 v2954 i11,
      o = Vsub ∧ vs = v2949 :: Litv (IntLit i11) :: v2954 ∧
      (¬(i11 < 0) ∨ ∃ vs3, v2949 = Vectorv vs3 ∧ v2954 = [] ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
      (i11 < 0 ∨
        ∃ vs3, v2949 = Vectorv vs3 ∧ v2954 = [] ∧
          (¬(Num (ABS i11) ≥ LENGTH vs3) ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
          (Num (ABS i11) ≥ LENGTH vs3 ∨ (s, t) = st' ∧ Rval (EL (Num (ABS i11)) vs3) = r))) ∨
    (∃ vs4, o = Vlength ∧ vs = [Vectorv vs4] ∧ (s, t) = st' ∧ Rval (Litv (IntLit (LENGTH vs4 : Int))) = r) ∨
    (∃ x7 v3070 n3,
      o = Aalloc ∧ vs = Litv (IntLit n3) :: x7 :: v3070 ∧
      (¬(n3 < 0) ∨ v3070 = [] ∧ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
      (n3 < 0 ∨
        ∃ s' lnum, v3070 = [] ∧ store_alloc (Varray (REPLICATE (Num (ABS n3)) x7)) s = (s', lnum) ∧
          (s', t) = st' ∧ Rval (Loc True lnum) = r)) ∨
    (∃ s' lnum, o = AallocEmpty ∧ vs = [Conv none []] ∧ store_alloc (Varray []) s = (s', lnum) ∧
      (s', t) = st' ∧ Rval (Loc True lnum) = r) ∨
    (∃ s' lnum, o = AallocFixed ∧ store_alloc (Varray vs) s = (s', lnum) ∧ (s', t) = st' ∧
      Rval (Loc True lnum) = r) ∨
    (∃ v3184 lnum11 v3192 i12,
      o = Asub ∧ vs = Loc v3184 lnum11 :: Litv (IntLit i12) :: v3192 ∧
      (¬(i12 < 0) ∨
        ∃ vs0, v3192 = [] ∧ store_lookup lnum11 s = some (Varray vs0) ∧ (s, t) = st' ∧
          r = Rerr (Rraise sub_exn_v)) ∧
      (i12 < 0 ∨
        ∃ vs0, v3192 = [] ∧ store_lookup lnum11 s = some (Varray vs0) ∧
          (¬(Num (ABS i12) ≥ LENGTH vs0) ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
          (Num (ABS i12) ≥ LENGTH vs0 ∨ (s, t) = st' ∧ Rval (EL (Num (ABS i12)) vs0) = r))) ∨
    (∃ v3264 n4 ws, o = Alength ∧ vs = [Loc v3264 n4] ∧ store_lookup n4 s = some (Varray ws) ∧
      (s, t) = st' ∧ Rval (Litv (IntLit (LENGTH ws : Int))) = r) ∨
    (∃ v3300 lnum13 x8 v3312 i14,
      o = Aupdate ∧ vs = Loc v3300 lnum13 :: Litv (IntLit i14) :: x8 :: v3312 ∧
      (¬(i14 < 0) ∨
        ∃ vs0, v3312 = [] ∧ store_lookup lnum13 s = some (Varray vs0) ∧ (s, t) = st' ∧
          r = Rerr (Rraise sub_exn_v)) ∧
      (i14 < 0 ∨
        ∃ vs0, v3312 = [] ∧ store_lookup lnum13 s = some (Varray vs0) ∧
          (¬(Num (ABS i14) ≥ LENGTH vs0) ∨ (s, t) = st' ∧ r = Rerr (Rraise sub_exn_v)) ∧
          (Num (ABS i14) ≥ LENGTH vs0 ∨
            ∃ s', store_assign lnum13 (Varray (LUPDATE x8 (Num (ABS i14)) vs0)) s = some s' ∧ (s', t) = st' ∧
              r = Rval (Conv none [])))) ∨
    (∃ v3364 i9 str3,
      o = Strsub_unsafe ∧ vs = Litv (StrLit str3) :: Litv (IntLit i9) :: v3364 ∧
      ((¬(0 ≤ i9) ∨ ¬(Num i9 < strlen str3)) ∨
        v3364 = [] ∧ (s, t) = st' ∧ Rval (Litv (.Char (EL (Num i9) (explode str3)))) = r) ∧ 0 ≤ i9 ∧
      Num i9 < strlen str3) ∨
    (∃ v3456 i10 vs'',
      o = Vsub_unsafe ∧ vs = Vectorv vs'' :: Litv (IntLit i10) :: v3456 ∧
      ((¬(0 ≤ i10) ∨ ¬(Num i10 < LENGTH vs'')) ∨ v3456 = [] ∧ (s, t) = st' ∧ Rval (EL (Num i10) vs'') = r) ∧
      0 ≤ i10 ∧ Num i10 < LENGTH vs'') ∨
    (∃ v3556 lnum12 v3564 i13,
      o = Asub_unsafe ∧ vs = Loc v3556 lnum12 :: Litv (IntLit i13) :: v3564 ∧ ¬(i13 < 0) ∧
      (i13 < 0 ∨
        ∃ vs0, v3564 = [] ∧ store_lookup lnum12 s = some (Varray vs0) ∧ ¬(Num (ABS i13) ≥ LENGTH vs0) ∧
          (Num (ABS i13) ≥ LENGTH vs0 ∨ (s, t) = st' ∧ Rval (EL (Num (ABS i13)) vs0) = r))) ∨
    (∃ v3636 lnum14 x9 v3648 i15,
      o = Aupdate_unsafe ∧ vs = Loc v3636 lnum14 :: Litv (IntLit i15) :: x9 :: v3648 ∧ ¬(i15 < 0) ∧
      (i15 < 0 ∨
        ∃ vs0, v3648 = [] ∧ store_lookup lnum14 s = some (Varray vs0) ∧ ¬(Num (ABS i15) ≥ LENGTH vs0) ∧
          (Num (ABS i15) ≥ LENGTH vs0 ∨
            ∃ s', store_assign lnum14 (Varray (LUPDATE x9 (Num (ABS i15)) vs0)) s = some s' ∧ (s', t) = st' ∧
              r = Rval (Conv none [])))) ∨
    (∃ v3720 lnum2 v3728 i1,
      o = Aw8sub_unsafe ∧ vs = Loc v3720 lnum2 :: Litv (IntLit i1) :: v3728 ∧ ¬(i1 < 0) ∧
      (i1 < 0 ∨
        ∃ ws, v3728 = [] ∧ store_lookup lnum2 s = some (W8array ws) ∧ ¬(Num (ABS i1) ≥ LENGTH ws) ∧
          (Num (ABS i1) ≥ LENGTH ws ∨ (s, t) = st' ∧ Rval (Litv (Word8 (EL (Num (ABS i1)) ws))) = r))) ∨
    (∃ v3800 lnum6 v3812 w4 i3,
      o = Aw8update_unsafe ∧ vs = Loc v3800 lnum6 :: Litv (IntLit i3) :: Litv (Word8 w4) :: v3812 ∧ ¬(i3 < 0) ∧
      (i3 < 0 ∨
        ∃ ws, v3812 = [] ∧ store_lookup lnum6 s = some (W8array ws) ∧ ¬(Num (ABS i3) ≥ LENGTH ws) ∧
          (Num (ABS i3) ≥ LENGTH ws ∨
            ∃ s', store_assign lnum6 (W8array (LUPDATE w4 (Num (ABS i3)) ws)) s = some s' ∧ (s', t) = st' ∧
              r = Rval (Conv none [])))) ∨
    (∃ v3924 lnum9 i6 ws,
      o = Aw8subBit_unsafe ∧ vs = [Loc v3924 lnum9, Litv (IntLit i6)] ∧ store_lookup lnum9 s = some (W8array ws) ∧
      0 ≤ i6 ∧ i6 < ((8 * LENGTH ws : Nat) : Int) ∧ (s, t) = st' ∧
      Rval (Boolv (fcp_index (EL (Num i6 / 8) ws) (Num i6 % 8))) = r) ∨
    (∃ v4004 lnum10 x3 i7 ws s',
      o = Aw8updateBit_unsafe ∧ vs = [Loc v4004 lnum10, Litv (IntLit i7), x3] ∧
      store_lookup lnum10 s = some (W8array ws) ∧ 0 ≤ i7 ∧ i7 < ((8 * LENGTH ws : Nat) : Int) ∧
      (x3 = Boolv True ∨ x3 = Boolv False) ∧
      store_assign lnum10
        (W8array (LUPDATE (FCP_UPDATE (Num i7 % 8) (x3 = Boolv True) (EL (Num i7 / 8) ws)) (Num i7 / 8) ws)) s =
        some s' ∧ (s', t) = st' ∧ r = Rval (Conv none [])) ∨
    (∃ th_op, o = ThunkOp th_op ∧ semanticPrimitives.thunk_op (s, t) th_op vs = some (st', r)) ∨
    (∃ x1 x2 xs ys, o = ListAppend ∧ vs = [x1, x2] ∧ v_to_list x1 = some xs ∧ v_to_list x2 = some ys ∧
      (s, t) = st' ∧ Rval (list_to_v (xs ++ ys)) = r) ∨
    (∃ j i16, o = ConfigGC ∧ vs = [Litv (IntLit i16), Litv (IntLit j)] ∧ (s, t) = st' ∧ r = Rval (Conv none [])) ∨
    (∃ n5 v4196 lnum15 conf ws,
      o = FFI n5 ∧ vs = [Litv (StrLit conf), Loc v4196 lnum15] ∧ store_lookup lnum15 s = some (W8array ws) ∧
      (match call_FFI t (ExtCall n5) (MAP (n2w ∘ ORD) (explode conf)) ws with
       | FFI_return t' ws' =>
         (match store_assign lnum15 (W8array ws') s with
          | none => (none : Option ((List (store_v v) × ffi_state α) × result v v))
          | some s' => some ((s', t'), Rval (Conv none [])))
       | FFI_final oc => some ((s, t), Rerr (Rabort (Rffi_error oc)))) = some (st', r)) ∨
    ∃ v4247, o = Env_id ∧ vs = [v4247] ∧
      ((∃ gen' id', v4247 = Conv none [gen', id'] ∧ (s, t) = st' ∧ Rval (Conv none [gen', id']) = r) ∨
        ∃ env gen i, v4247 = Env env (gen, i) ∧ (s, t) = st' ∧
          Rval (Conv none [nat_to_v gen, nat_to_v i]) = r) := by
  set_option maxHeartbeats 10000000 in
  set_option maxRecDepth 8192 in
    cases o <;> simp only [reduceCtorEq, false_and, exists_false, or_false, false_or]
    case Arith => exact Aux.caseArith s t vs st' r
    case UnsafeIndexArith => exact Aux.caseUnsafeIndexArith s t vs st' r
    case UnsafeIndexTest => exact Aux.caseUnsafeIndexTest s t vs st' r
    case FromTo => exact Aux.caseFromTo s t vs st' r
    case Equality => simpa only [reduceCtorEq] using Aux.caseEquality s t vs st' r
    case PolyCompare => simpa only [reduceCtorEq] using Aux.casePolyCompare s t vs st' r
    case Test => exact Aux.caseTest s t vs st' r
    case Opassign => simpa only [reduceCtorEq] using Aux.caseOpassign s t vs st' r
    case Opref => simpa only [reduceCtorEq] using Aux.caseOpref s t vs st' r
    case Opderef => simpa only [reduceCtorEq] using Aux.caseOpderef s t vs st' r
    case Aw8alloc => simpa only [reduceCtorEq] using Aux.caseAw8alloc s t vs st' r
    case Aw8sub => simpa only [reduceCtorEq] using Aux.caseAw8sub s t vs st' r
    case Aw8length => simpa only [reduceCtorEq] using Aux.caseAw8length s t vs st' r
    case Aw8ScanEq => simpa only [reduceCtorEq] using Aux.caseAw8ScanEq s t vs st' r
    case Aw8ScanNeq => simpa only [reduceCtorEq] using Aux.caseAw8ScanNeq s t vs st' r
    case Aw8update => simpa only [reduceCtorEq] using Aux.caseAw8update s t vs st' r
    case Aw8subBit => simpa only [reduceCtorEq] using Aux.caseAw8subBit s t vs st' r
    case Aw8updateBit => simpa only [reduceCtorEq] using Aux.caseAw8updateBit s t vs st' r
    case CopyStrStr => simpa only [reduceCtorEq] using Aux.caseCopyStrStr s t vs st' r
    case CopyStrAw8 => simpa only [reduceCtorEq] using Aux.caseCopyStrAw8 s t vs st' r
    case CopyAw8Str => simpa only [reduceCtorEq] using Aux.caseCopyAw8Str s t vs st' r
    case CopyAw8Aw8 => simpa only [reduceCtorEq] using Aux.caseCopyAw8Aw8 s t vs st' r
    case CopyVecVec => simpa only [reduceCtorEq] using Aux.caseCopyVecVec s t vs st' r
    case CopyVecArr => simpa only [reduceCtorEq] using Aux.caseCopyVecArr s t vs st' r
    case CopyArrVec => simpa only [reduceCtorEq] using Aux.caseCopyArrVec s t vs st' r
    case CopyArrArr => simpa only [reduceCtorEq] using Aux.caseCopyArrArr s t vs st' r
    case XorAw8Str_unsafe => simpa only [reduceCtorEq] using Aux.caseXorAw8Str_unsafe s t vs st' r
    case Implode => simpa only [reduceCtorEq] using Aux.caseImplode s t vs st' r
    case Explode => simpa only [reduceCtorEq] using Aux.caseExplode s t vs st' r
    case Strsub => simpa only [reduceCtorEq] using Aux.caseStrsub s t vs st' r
    case Strlen => simpa only [reduceCtorEq] using Aux.caseStrlen s t vs st' r
    case StrScanEq => simpa only [reduceCtorEq] using Aux.caseStrScanEq s t vs st' r
    case StrScanNeq => simpa only [reduceCtorEq] using Aux.caseStrScanNeq s t vs st' r
    case Strcat => simpa only [reduceCtorEq] using Aux.caseStrcat s t vs st' r
    case VfromList => simpa only [reduceCtorEq] using Aux.caseVfromList s t vs st' r
    case Vsub => simpa only [reduceCtorEq] using Aux.caseVsub s t vs st' r
    case Vlength => simpa only [reduceCtorEq] using Aux.caseVlength s t vs st' r
    case Aalloc => simpa only [reduceCtorEq] using Aux.caseAalloc s t vs st' r
    case AallocEmpty => simpa only [reduceCtorEq] using Aux.caseAallocEmpty s t vs st' r
    case AallocFixed => simpa only [reduceCtorEq] using Aux.caseAallocFixed s t vs st' r
    case Asub => simpa only [reduceCtorEq] using Aux.caseAsub s t vs st' r
    case Alength => simpa only [reduceCtorEq] using Aux.caseAlength s t vs st' r
    case Aupdate => simpa only [reduceCtorEq] using Aux.caseAupdate s t vs st' r
    case Strsub_unsafe => simpa only [reduceCtorEq] using Aux.caseStrsub_unsafe s t vs st' r
    case Vsub_unsafe => simpa only [reduceCtorEq] using Aux.caseVsub_unsafe s t vs st' r
    case Asub_unsafe => simpa only [reduceCtorEq] using Aux.caseAsub_unsafe s t vs st' r
    case Aupdate_unsafe => simpa only [reduceCtorEq] using Aux.caseAupdate_unsafe s t vs st' r
    case Aw8sub_unsafe => simpa only [reduceCtorEq] using Aux.caseAw8sub_unsafe s t vs st' r
    case Aw8update_unsafe => simpa only [reduceCtorEq] using Aux.caseAw8update_unsafe s t vs st' r
    case Aw8subBit_unsafe => simpa only [reduceCtorEq] using Aux.caseAw8subBit_unsafe s t vs st' r
    case Aw8updateBit_unsafe => simpa only [reduceCtorEq] using Aux.caseAw8updateBit_unsafe s t vs st' r
    case ThunkOp => exact Aux.caseThunkOp s t vs st' r
    case ListAppend => simpa only [reduceCtorEq] using Aux.caseListAppend s t vs st' r
    case ConfigGC => simpa only [reduceCtorEq] using Aux.caseConfigGC s t vs st' r
    case FFI => exact Aux.caseFFI s t vs st' r
    case Env_id => simpa only [reduceCtorEq] using Aux.caseEnv_id s t vs st' r
    all_goals change (none : Option _) = some (st', r) ↔ False <;> simp

/- HOL4: Theorem do_opapp_cases:
   ∀env' vs v.
    (do_opapp vs = SOME (env',v))
    =
  ((∃v2 env'' n e.
    (vs = [Closure env'' n e; v2]) ∧
    (env' = env'' with <| v := nsBind n v2 env''.v |>) ∧ (v = e)) ∨
  (?v2 env'' funs n' n'' e.
    (vs = [Recclosure env'' funs n'; v2]) ∧
    (find_recfun n' funs = SOME (n'',e)) ∧
    (ALL_DISTINCT (MAP (\ (f,x,e). f) funs)) ∧
    (env' = env'' with <| v :=  nsBind n'' v2 (build_rec_env funs env'' env''.v) |> ∧ (v = e))))
  Lean: the bound `v` (an expression) is `ex`. -/
theorem do_opapp_cases :
    ∀ (env' : sem_env v) (vs : List v) (ex : exp),
      do_opapp vs = some (env', ex) ↔
      ((∃ v2 env'' n e, vs = [Closure env'' n e, v2] ∧ env' = { env'' with v := nsBind n v2 env''.v } ∧ ex = e) ∨
       ∃ v2 env'' funs n' n'' e,
         vs = [Recclosure env'' funs n', v2] ∧ find_recfun n' funs = some (n'', e) ∧
         ALL_DISTINCT (MAP (fun (f, _x, _e) => f) funs) ∧
         env' = { env'' with v := nsBind n'' v2 (build_rec_env funs env'' env''.v) } ∧ ex = e) := by
  intro env' vs ex
  constructor
  · intro h
    unfold do_opapp at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨_, _, _, _, rfl, rfl, rfl⟩
    · split at h
      · split at h
        · simp at h
        · rename_i hf
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inr ⟨_, _, _, _, _, _, rfl, hf, ‹_›, rfl, rfl⟩
      · simp at h
    · simp at h
  · rintro (⟨v2, env'', n, e, rfl, rfl, rfl⟩ | ⟨v2, env'', funs, n', n'', e, rfl, hf, hd, rfl, rfl⟩)
    · simp [do_opapp]
    · simp [do_opapp, hf, hd]

/- HOL4: Theorem do_app_NONE_ffi:
   do_app (refs,ffi) op args = NONE ⇒
   do_app (refs,ffi') op args = NONE -/
theorem do_app_NONE_ffi {α β : Type} (refs : List (store_v v)) (ffi0 : ffi_state α) (ffi' : ffi_state β)
    (o : op) (args : List v) :
    do_app (refs, ffi0) o args = none → do_app (refs, ffi') o args = none := by
  intro h
  by_cases ho : ∃ n, o = FFI n
  · obtain ⟨n,rfl⟩ := ho
    rcases Aux.foreignCases refs n args with he | ⟨_, _, _, _, _, _, he⟩
    · exact he β ffi'
    · rw [he α ffi0] at h; contradiction
  · rcases Aux.nonForeign (st := refs) args (fun n h => ho ⟨n,h⟩) with he | ⟨_,_,he⟩ | ⟨_,_,he⟩
    · exact he β ffi'
    all_goals dsimp only at he; rw [he α ffi0] at h; contradiction

/- HOL4: Theorem do_app_SOME_ffi_same:
   do_app (refs,ffi) op args = SOME ((refs',ffi),r)
   ∧ (∀outcome. r ≠ Rerr(Rabort(Rffi_error outcome))) ⇒
   do_app (refs,ffi') op args = SOME ((refs',ffi'),r)
  Lean: `ffi` is `ffi0`, the bound `outcome` is `oc` (`outcome` is a type of theory ffi). -/
theorem do_app_SOME_ffi_same {α β : Type} (refs refs' : List (store_v v)) (ffi0 : ffi_state α)
    (ffi' : ffi_state β) (o : op) (args : List v) (r : result v v) :
    do_app (refs, ffi0) o args = some ((refs', ffi0), r) ∧ (∀ oc, r ≠ Rerr (Rabort (Rffi_error oc))) →
    do_app (refs, ffi') o args = some ((refs', ffi'), r) := by
  intro ⟨h, herr⟩
  by_cases ho : ∃ n, o = FFI n
  · obtain ⟨n,rfl⟩ := ho
    rcases Aux.foreignCases refs n args with he | ⟨conf,l,ws,b,_,_,he⟩
    · rw [he α ffi0] at h; contradiction
    · rw [he α ffi0] at h
      rw [he β ffi']
      rcases Aux.foreignOutcomes refs ffi0 n conf l ws with hh | ⟨oc,hh⟩ | ⟨s,bs,_,_,_,hh⟩
      · rw [hh α ffi0] at h
        cases h
        rw [hh β ffi']
      · rw [hh] at h
        cases h
        exact (herr oc rfl).elim
      · rw [hh] at h
        have eq := congrArg (fun v => v.1.2.io_events.length) (Option.some.inj h)
        simp at eq
  · rcases Aux.nonForeign (st := refs) args (fun n h => ho ⟨n,h⟩) with he | ⟨_,_,he⟩ | ⟨_,_,he⟩ <;>
      dsimp only at he <;> rw [he α ffi0] at h <;> cases h <;> exact he β ffi'

/- HOL4: Theorem do_app_ffi_unchanged:
  ∀st ffi op vs st' ffi' res.
    (∀s. op ≠ FFI s) ∧
    do_app (st, ffi) op vs = SOME ((st', ffi'), res)
  ⇒ ffi = ffi' -/
theorem do_app_ffi_unchanged {α : Type} :
    ∀ (st : List (store_v v)) (ffi0 : ffi_state α) (o : op) (vs : List v) (st' : List (store_v v))
      (ffi' : ffi_state α) (res : result v v),
      (∀ s, o ≠ FFI s) ∧ do_app (st, ffi0) o vs = some ((st', ffi'), res) → ffi0 = ffi' := by
  intro st f o vs st' f' r ⟨hn,h⟩
  rcases Aux.nonForeign (st := st) vs hn with he | ⟨_,_,he⟩ | ⟨_,_,he⟩ <;>
    dsimp only at he <;> rw [he α f] at h <;> cases h <;> rfl

/- HOL4: Theorem do_app_ffi_changed:
  do_app (st, ffi) op vs = SOME ((st', ffi'), res) ∧
  ffi ≠ ffi' ⇒
  ∃s conf lnum ws ffi_st ws' b.
    op = FFI s ∧
    vs = [Litv (StrLit conf); Loc b lnum] ∧
    store_lookup lnum st = SOME (W8array ws) ∧
    s ≠ «» ∧
    ffi.oracle
       (ExtCall s)
       ffi.ffi_state
       (MAP (λc. n2w $ ORD c) (explode conf))
       ws =
    Oracle_return ffi_st ws' ∧
    LENGTH ws = LENGTH ws' ∧
    st' = LUPDATE (W8array ws') lnum st ∧
    ffi'.oracle = ffi.oracle ∧
    ffi'.ffi_state = ffi_st ∧
    ffi'.io_events =
      ffi.io_events ++
        [IO_event (ExtCall s) (MAP (λc. n2w $ ORD c) (explode conf))
                  (ZIP (ws,ws'))] -/
theorem do_app_ffi_changed {α : Type} (st st' : List (store_v v)) (ffi0 ffi' : ffi_state α) (o : op)
    (vs : List v) (res : result v v) :
    do_app (st, ffi0) o vs = some ((st', ffi'), res) ∧ ffi0 ≠ ffi' →
    ∃ s conf lnum ws ffi_st ws' b,
      o = FFI s ∧ vs = [Litv (StrLit conf), Loc b lnum] ∧ store_lookup lnum st = some (W8array ws) ∧
      s ≠ mlit "" ∧
      ffi0.oracle (ExtCall s) ffi0.ffi_state (MAP (fun c => n2w (ORD c)) (explode conf)) ws =
        Oracle_return ffi_st ws' ∧
      LENGTH ws = LENGTH ws' ∧ st' = LUPDATE (W8array ws') lnum st ∧ ffi'.oracle = ffi0.oracle ∧
      ffi'.ffi_state = ffi_st ∧
      ffi'.io_events =
        ffi0.io_events ++ [IO_event (ExtCall s) (MAP (fun c => n2w (ORD c)) (explode conf)) (ZIP (ws, ws'))] := by
  intro ⟨h, hne⟩
  have ho : ∃ n, o = FFI n := by
    apply Classical.byContradiction
    intro no
    exact hne (do_app_ffi_unchanged st ffi0 o vs st' ffi' res ⟨fun n eq => no ⟨n,eq⟩, h⟩)
  obtain ⟨n,rfl⟩ := ho
  rcases Aux.foreignCases st n vs with he | ⟨conf,l,ws,b,hvs,hl,he⟩
  · rw [he α ffi0] at h; contradiction
  · rw [he α ffi0] at h
    rcases Aux.foreignOutcomes st ffi0 n conf l ws with hh | ⟨oc,hh⟩ | ⟨s,bs,hn,hor,hlen,hh⟩
    · rw [hh α ffi0] at h; cases h; exact (hne rfl).elim
    · rw [hh] at h; cases h; exact (hne rfl).elim
    · rw [hh] at h
      cases h
      exact ⟨n,conf,l,ws,s,bs,b,rfl,hvs,hl,hn,hor,hlen,rfl,rfl,rfl,rfl⟩

/- HOL4: Theorem do_app_not_timeout:
  do_app s op vs = SOME (s', Rerr (Rabort a))
  ⇒
  a ≠ Rtimeout_error -/
theorem do_app_not_timeout {α : Type} (s s' : List (store_v v) × ffi_state α) (o : op) (vs : List v)
    (a : abort) :
    do_app s o vs = some (s', Rerr (Rabort a)) → a ≠ Rtimeout_error := by
  obtain ⟨st,f⟩ := s
  intro h
  obtain ⟨oc,rfl⟩ := (Aux.appAbort st f o vs s' a h).2
  simp

/- HOL4: Theorem do_app_type_error:
  do_app s op es = SOME (x,Rerr (Rabort a)) ⇒ x = s -/
theorem do_app_type_error {α : Type} (s x : List (store_v v) × ffi_state α) (o : op) (es : List v)
    (a : abort) :
    do_app s o es = some (x, Rerr (Rabort a)) → x = s := by
  obtain ⟨st,f⟩ := s
  exact fun h => (Aux.appAbort st f o es x a h).1

/- HOL4: Theorem build_rec_env_help_lem[local]:
  ∀funs env funs'.
    FOLDR (λ(f,x,e) env'. nsBind f (Recclosure env funs' f) env') env' funs =
    nsAppend (alist_to_ns (MAP (λ(f,n,e). (f, Recclosure env funs' f)) funs)) env'
  Lean: not in the export (local); the types of `x`, `e` in `funs` and the module-name type of
  `env'` are unconstrained in HOL4 and are implicit type variables here. -/
theorem build_rec_env_help_lem {α β γ : Type} (env' : «namespace» γ varN v) :
    ∀ (funs : List (varN × α × β)) (env : sem_env v) (funs' : List (varN × varN × exp)),
      FOLDR (fun (f, _x, _e) env' => nsBind f (Recclosure env funs' f) env') env' funs =
        nsAppend (alist_to_ns (MAP (fun (f, _n, _e) => (f, Recclosure env funs' f)) funs)) env' := by
  intro funs env funs'
  induction funs with
  | nil => cases env'; simp [alist_to_ns, nsAppend]
  | cons a funs ih =>
    obtain ⟨f, x, e⟩ := a
    simp only [FOLDR, List.foldr_cons] at ih ⊢
    rw [ih]
    cases env'
    simp [alist_to_ns, nsAppend, nsBind]

/- HOL4: Theorem build_rec_env_merge:
 ∀funs funs' env env'.
  build_rec_env funs env env' =
  nsAppend (alist_to_ns (MAP (λ(f,n,e). (f, Recclosure env funs f)) funs)) env'
  Lean: `funs'` is unused in HOL4 (type 'a) and kept as a binder of an implicit type. -/
theorem build_rec_env_merge {α : Type} :
    ∀ (funs : List (varN × varN × exp)) (funs' : α) (env : sem_env v) (env' : «namespace» modN varN v),
      build_rec_env funs env env' =
        nsAppend (alist_to_ns (MAP (fun (f, _n, _e) => (f, Recclosure env funs f)) funs)) env' := by
  intro funs _ env env'
  exact build_rec_env_help_lem env' funs env funs

/- HOL4: Theorem do_con_check_nsAll2:
  nsAll2 (λid x y. FST x = FST y) env1 env2 ⇒
  do_con_check env1 cn arity = do_con_check env2 cn arity -/
theorem do_con_check_nsAll2 (env1 env2 : env_ctor) (cn : Option (id modN conN)) (arity : Nat) :
    nsAll2 (fun _i (x : Nat × stamp) (y : Nat × stamp) => x.1 = y.1) env1 env2 →
    (do_con_check env1 cn arity ↔ do_con_check env2 cn arity) := by
  intro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
  cases cn with
  | none => simp [do_con_check]
  | some n =>
    simp only [do_con_check]
    cases e1 : nsLookup env1 n with
    | none =>
      cases e2 : nsLookup env2 n with
      | none => simp
      | some p =>
        obtain ⟨x, hx, _⟩ := h2 n p e2
        rw [e1] at hx; cases hx
    | some p =>
      obtain ⟨x, hx, hpx⟩ := h1 n p e1
      rw [hx]
      obtain ⟨a, b⟩ := p
      obtain ⟨c, d⟩ := x
      simp only at hpx ⊢
      rw [hpx]

def _root_.Aux.longId {m n : Type} (path : List m) (i : «namespace».id m n) :=
  path.foldr Long i

theorem _root_.Aux.nsLookup_longId_some {m n α : Type} {e o : «namespace» m n α} {p : List m}
    (i : «namespace».id m n) (ho : nsLookupMod e p = some o) :
    nsLookup e (Aux.longId p i) = nsLookup o i := by
  induction p generalizing e with
  | nil => simp [nsLookupMod] at ho; subst e; rfl
  | cons a p ih =>
    cases e with
    | Bind vs ms =>
      simp only [nsLookupMod] at ho
      simp only [Aux.longId, List.foldr_cons, nsLookup]
      split at ho <;> simp_all [Aux.longId]

theorem _root_.Aux.nsLookupMod_append_some {m n α : Type} {e o : «namespace» m n α} {p : List m}
    (q : List m) (ho : nsLookupMod e p = some o) :
    nsLookupMod e (p ++ q) = nsLookupMod o q := by
  induction p generalizing e with
  | nil => simp [nsLookupMod] at ho; subst e; rfl
  | cons a p ih =>
    cases e with
    | Bind vs ms =>
      simp only [nsLookupMod] at ho
      simp only [List.cons_append, nsLookupMod]
      split at ho <;> simp_all

theorem _root_.Aux.nsOpen_some {m n α : Type} {e o : «namespace» m n α} {p : List m}
    (ho : nsOpen p e = some o) : nsLookupMod e p = some o := by
  unfold nsOpen at ho
  split at ho <;> simp_all

theorem _root_.Aux.nsSub_open {m n α β : Type} {R : «namespace».id m n → α → β → Prop}
    (hi : ∀ i j x y, R i x y → R j x y) {e u : «namespace» m n α} {f w : «namespace» m n β}
    {p : List m} (h : nsSub R e f) (hu : nsLookupMod e p = some u)
    (hw : nsLookupMod f p = some w) : nsSub R u w := by
  constructor
  · intro i x hx
    rw [← Aux.nsLookup_longId_some i hu] at hx
    obtain ⟨y, hy, hr⟩ := h.1 _ _ hx
    exact ⟨y, (Aux.nsLookup_longId_some i hw).symm.trans hy, hi _ _ _ _ hr⟩
  · intro q hq
    rw [← Aux.nsLookupMod_append_some q hw] at hq
    exact (Aux.nsLookupMod_append_some q hu).symm.trans (h.2 _ hq)

theorem _root_.Aux.nsAll2_open {m n α β : Type} {R : «namespace».id m n → α → β → Prop}
    (hi : ∀ i j x y, R i x y → R j x y) {e : «namespace» m n α} {f w : «namespace» m n β}
    {p : List m} (h : nsAll2 R e f) (hw : nsLookupMod f p = some w) :
    ∃ u, nsLookupMod e p = some u ∧ nsAll2 R u w := by
  cases hu : nsLookupMod e p with
  | none => rw [h.2.2 _ hu] at hw; contradiction
  | some u => exact ⟨u, rfl, Aux.nsSub_open hi h.1 hu hw,
      Aux.nsSub_open (fun i j x y => hi i j y x) h.2 hw hu⟩

/- HOL4: Theorem check_exp_constructors_nsAll2:
  ∀env1 e env2.
    nsAll2 (λid x y. FST x = FST y) env1 env2 ⇒
    check_exp_constructors env1 e = check_exp_constructors env2 e -/
theorem check_exp_constructors_nsAll2 :
    ∀ (env1 : env_ctor) (e : exp) (env2 : env_ctor),
      nsAll2 (fun _i (x : Nat × stamp) (y : Nat × stamp) => x.1 = y.1) env1 env2 →
      (check_exp_constructors env1 e ↔ check_exp_constructors env2 e) := by
  intro env1 e env2 h
  have sub (x : exp) (hx : sizeOf x < sizeOf e) :=
    check_exp_constructors_nsAll2 env1 x env2 h
  cases e with
  | Open path body =>
    simp only [check_exp_constructors]
    cases h₂ : nsOpen path env2 with
    | none =>
      cases h₁ : nsOpen path env1 with
      | none => rfl
      | some u =>
        obtain ⟨w, hw, _⟩ := nsAll2_after_nsOpen _ _ _ _ _ ⟨h, h₁⟩
        rw [h₂] at hw; contradiction
    | some w =>
      obtain ⟨u, hu, hr⟩ := nsAll2_before_nsOpen _ _ _ _ _ ⟨h, h₂⟩
      rw [hu]
      exact check_exp_constructors_nsAll2 _ body _ (nsAll2_nsAppend _ _ _ _ _ ⟨hr, h⟩)
  | _ =>
    simp only [check_exp_constructors, Aux.PartB_EVERY_iff]
    repeat' first
      | rfl
      | apply and_congr
      | exact do_con_check_nsAll2 _ _ _ _ h
      | (apply forall_congr'; intro x)
      | (apply imp_congr_right; intro hx)
      | apply sub
    all_goals hol_decr
termination_by env1 e env2 => sizeOf e
decreasing_by all_goals first | assumption | decreasing_tactic

/- HOL4: Theorem do_con_check_build_conv:
 !tenvC cn vs l.
  do_con_check tenvC cn l ⇒ ?v. build_conv tenvC cn vs = SOME v -/
theorem do_con_check_build_conv :
    ∀ (tenvC : env_ctor) (cn : Option (id modN conN)) (vs : List v) (l : Nat),
      do_con_check tenvC cn l → ∃ x, build_conv tenvC cn vs = some x := by
  intro tenvC cn vs l h
  cases cn with
  | none => exact ⟨_, rfl⟩
  | some n =>
    simp only [do_con_check] at h
    simp only [build_conv]
    cases e : nsLookup tenvC n with
    | none => rw [e] at h; exact h.elim
    | some p => obtain ⟨a, b⟩ := p; exact ⟨_, rfl⟩

/- HOL4: Definition map_error_result_def[simp]:
  (map_error_result f (Rraise e) = Rraise (f e)) ∧
  (map_error_result f (Rabort a) = Rabort a) -/
def map_error_result {α β : Type} (f : α → β) : error_result α → error_result β
  | Rraise e => Rraise (f e)
  | Rabort a => Rabort a

/- HOL4: Theorem map_error_result_Rtype_error[simp]:
   map_error_result f e = (Rabort a) ⇔ e = Rabort a -/
theorem map_error_result_Rtype_error {α β : Type} (f : α → β) (e : error_result α) (a : abort) :
    map_error_result f e = Rabort a ↔ e = Rabort a := by
  cases e <;> simp [map_error_result]

/- HOL4: Theorem map_error_result_I[simp]:
   map_error_result I e = e -/
theorem map_error_result_I {α : Type} (e : error_result α) : map_error_result I e = e := by
  cases e <;> rfl

/- HOL4: Definition map_result_def[simp]:
  (map_result f1 f2 (Rval v) = Rval (f1 v)) ∧
  (map_result f1 f2 (Rerr e) = Rerr (map_error_result f2 e)) -/
def map_result {α β γ δ : Type} (f1 : α → β) (f2 : γ → δ) : result α γ → result β δ
  | Rval x => Rval (f1 x)
  | Rerr e => Rerr (map_error_result f2 e)

/- HOL4: Theorem map_result_Rval[simp]:
   map_result f1 f2 e = Rval x ⇔ ∃y. e = Rval y ∧ x = f1 y -/
theorem map_result_Rval {α β γ δ : Type} (f1 : α → β) (f2 : γ → δ) (e : result α γ) (x : β) :
    map_result f1 f2 e = Rval x ↔ ∃ y, e = Rval y ∧ x = f1 y := by
  cases e <;> simp [map_result, eq_comm]

/- HOL4: Theorem map_result_Rerr[simp]:
   map_result f1 f2 e = Rerr e' ⇔ ∃a. e = Rerr a ∧ map_error_result f2 a = e' -/
theorem map_result_Rerr {α β γ δ : Type} (f1 : α → β) (f2 : γ → δ) (e : result α γ)
    (e' : error_result δ) :
    map_result f1 f2 e = Rerr e' ↔ ∃ a, e = Rerr a ∧ map_error_result f2 a = e' := by
  cases e <;> simp [map_result]

/- HOL4: Definition exc_rel_def[simp]:
  (exc_rel R (Rraise v1) (Rraise v2) = R v1 v2) ∧
  (exc_rel _ (Rabort a1) (Rabort a2) ⇔ a1 = a2) ∧
  (exc_rel _ _ _ = F) -/
def exc_rel {α β : Type} (R : α → β → Prop) : error_result α → error_result β → Prop
  | Rraise v1, Rraise v2 => R v1 v2
  | Rabort a1, Rabort a2 => a1 = a2
  | _, _ => False

/- HOL4: Theorem exc_rel_raise1[simp]:
   exc_rel R (Rraise v) e = ∃v'. (e = Rraise v') ∧ R v v' -/
theorem exc_rel_raise1 {α β : Type} (R : α → β → Prop) (x : α) (e : error_result β) :
    exc_rel R (Rraise x) e ↔ ∃ x', e = Rraise x' ∧ R x x' := by
  cases e <;> simp [exc_rel]

/- HOL4: Theorem exc_rel_raise2[simp]:
   exc_rel R e (Rraise v) = ∃v'. (e = Rraise v') ∧ R v' v -/
theorem exc_rel_raise2 {α β : Type} (R : α → β → Prop) (e : error_result α) (x : β) :
    exc_rel R e (Rraise x) ↔ ∃ x', e = Rraise x' ∧ R x' x := by
  cases e <;> simp [exc_rel]

/- HOL4: Theorem exc_rel_type_error1[simp]:
   (exc_rel R (Rabort a) e = (e = Rabort a)) -/
theorem exc_rel_type_error1 {α β : Type} (R : α → β → Prop) (a : abort) (e : error_result β) :
    exc_rel R (Rabort a) e ↔ e = Rabort a := by
  cases e <;> simp [exc_rel, eq_comm]

/- HOL4: Theorem exc_rel_type_error2[simp]:
   (exc_rel R e (Rabort a) = (e = Rabort a)) -/
theorem exc_rel_type_error2 {α β : Type} (R : α → β → Prop) (e : error_result α) (a : abort) :
    exc_rel R e (Rabort a) ↔ e = Rabort a := by
  cases e <;> simp [exc_rel]

/- HOL4: Theorem exc_rel_refl[simp]:
   (∀x. R x x) ⇒ ∀x. exc_rel R x x -/
theorem exc_rel_refl {α : Type} (R : α → α → Prop) :
    (∀ x, R x x) → ∀ x, exc_rel R x x := by
  intro h x; cases x <;> simp [exc_rel, h]

/- HOL4: Theorem exc_rel_trans:
 (∀x y z. R x y ∧ R y z ⇒ R x z) ⇒ (∀x y z. exc_rel R x y ∧ exc_rel R y z ⇒ exc_rel R x z) -/
theorem exc_rel_trans {α : Type} (R : α → α → Prop) :
    (∀ x y z, R x y ∧ R y z → R x z) → ∀ x y z, exc_rel R x y ∧ exc_rel R y z → exc_rel R x z := by
  intro h x y z ⟨h1, h2⟩
  cases x <;> cases y <;> cases z <;> simp only [exc_rel] at h1 h2 ⊢
  · exact h _ _ _ ⟨h1, h2⟩
  · exact h1.trans h2

/- HOL4: Definition result_rel_def[simp]:
(result_rel R1 _ (Rval v1) (Rval v2) = R1 v1 v2) ∧
(result_rel _ R2 (Rerr e1) (Rerr e2) = exc_rel R2 e1 e2) ∧
(result_rel _ _ _ _ = F) -/
def result_rel {α β γ δ : Type} (R1 : α → β → Prop) (R2 : γ → δ → Prop) :
    result α γ → result β δ → Prop
  | Rval v1, Rval v2 => R1 v1 v2
  | Rerr e1, Rerr e2 => exc_rel R2 e1 e2
  | _, _ => False

/- HOL4: Theorem result_rel_Rval[simp]:
 result_rel R1 R2 (Rval v) r = ∃v'. (r = Rval v') ∧ R1 v v' -/
theorem result_rel_Rval {α β γ δ : Type} (R1 : α → β → Prop) (R2 : γ → δ → Prop) (x : α)
    (r : result β δ) :
    result_rel R1 R2 (Rval x) r ↔ ∃ x', r = Rval x' ∧ R1 x x' := by
  cases r <;> simp [result_rel]

/- HOL4: Theorem result_rel_Rerr1[simp]:
 result_rel R1 R2 (Rerr e) r = ∃e'. (r = Rerr e') ∧ exc_rel R2 e e' -/
theorem result_rel_Rerr1 {α β γ δ : Type} (R1 : α → β → Prop) (R2 : γ → δ → Prop) (e : error_result γ)
    (r : result β δ) :
    result_rel R1 R2 (Rerr e) r ↔ ∃ e', r = Rerr e' ∧ exc_rel R2 e e' := by
  cases r <;> simp [result_rel]

/- HOL4: Theorem result_rel_Rerr2[simp]:
 result_rel R1 R2 r (Rerr e) = ∃e'. (r = Rerr e') ∧ exc_rel R2 e' e -/
theorem result_rel_Rerr2 {α β γ δ : Type} (R1 : α → β → Prop) (R2 : γ → δ → Prop) (r : result α γ)
    (e : error_result δ) :
    result_rel R1 R2 r (Rerr e) ↔ ∃ e', r = Rerr e' ∧ exc_rel R2 e' e := by
  cases r <;> simp [result_rel]

/- HOL4: Theorem result_rel_refl[simp]:
 (∀x. R1 x x) ∧ (∀x. R2 x x) ⇒ ∀x. result_rel R1 R2 x x -/
theorem result_rel_refl {α β : Type} (R1 : α → α → Prop) (R2 : β → β → Prop) :
    (∀ x, R1 x x) ∧ (∀ x, R2 x x) → ∀ x, result_rel R1 R2 x x := by
  intro ⟨h1, h2⟩ x
  cases x
  · exact h1 _
  · exact exc_rel_refl R2 h2 _

/- HOL4: Theorem result_rel_trans:
 (∀x y z. R1 x y ∧ R1 y z ⇒ R1 x z) ∧ (∀x y z. R2 x y ∧ R2 y z ⇒ R2 x z) ⇒ (∀x y z. result_rel R1 R2 x y ∧ result_rel R1 R2 y z ⇒ result_rel R1 R2 x z) -/
theorem result_rel_trans {α β : Type} (R1 : α → α → Prop) (R2 : β → β → Prop) :
    (∀ x y z, R1 x y ∧ R1 y z → R1 x z) ∧ (∀ x y z, R2 x y ∧ R2 y z → R2 x z) →
    ∀ x y z, result_rel R1 R2 x y ∧ result_rel R1 R2 y z → result_rel R1 R2 x z := by
  intro ⟨t1, t2⟩ x y z ⟨h1, h2⟩
  cases x <;> cases y <;> cases z <;> simp only [result_rel] at h1 h2 ⊢
  · exact t1 _ _ _ ⟨h1, h2⟩
  · exact exc_rel_trans R2 t2 _ _ _ ⟨h1, h2⟩

/- HOL4: Definition every_error_result_def[simp]:
  (every_error_result P (Rraise e) = P e) ∧
  (every_error_result P (Rabort a) = T) -/
def every_error_result {α : Type} (P : α → Prop) : error_result α → Prop
  | Rraise e => P e
  | Rabort a => True

/- HOL4: Definition every_result_def[simp]:
  (every_result P1 P2 (Rval v) = (P1 v)) ∧
  (every_result P1 P2 (Rerr e) = (every_error_result P2 e)) -/
def every_result {α β : Type} (P1 : α → Prop) (P2 : β → Prop) : result α β → Prop
  | Rval x => P1 x
  | Rerr e => every_error_result P2 e

/- HOL4: Definition map_sv_def[simp]:
  map_sv f (Refv v) = Refv (f v) ∧
  map_sv _ (W8array w) = (W8array w) ∧
  map_sv f (Varray vs) = (Varray (MAP f vs)) ∧
  map_sv f (Thunk m v) = (Thunk m (f v)) -/
def map_sv {α β : Type} (f : α → β) : store_v α → store_v β
  | Refv x => Refv (f x)
  | W8array w => W8array w
  | Varray vs => Varray (MAP f vs)
  | .Thunk m x => .Thunk m (f x)

/- HOL4: Definition dest_Refv_def[simp]:
  dest_Refv (Refv v) = v
  (unspecified on the other constructors: an opaque value that depends on the argument, so no
  equation between two non-`Refv` inputs can be proved; it needs `Nonempty α`) -/
opaque dest_Refv_unspec {α : Type} [Nonempty α] : store_v α → α

def dest_Refv {α : Type} [Nonempty α] : store_v α → α
  | Refv x => x
  | s => dest_Refv_unspec s

/- HOL4: Definition is_Refv_def[simp]:
  is_Refv (Refv _) = T ∧
  is_Refv _ = F -/
def is_Refv {α : Type} : store_v α → Prop
  | Refv _ => True
  | _ => False

/- HOL4: Definition sv_every_def[simp]:
  sv_every P (Refv v) = P v ∧
  sv_every P (Varray vs) = EVERY P vs ∧
  sv_every P (Thunk m v) = P v ∧
  sv_every P _ = T -/
def sv_every {α : Type} (P : α → Prop) : store_v α → Prop
  | Refv x => P x
  | Varray vs => EVERY P vs
  | .Thunk m x => P x
  | _ => True

/- HOL4: Definition sv_rel_def[simp]:
  sv_rel R (Refv v1) (Refv v2) = R v1 v2 ∧
  sv_rel R (W8array w1) (W8array w2) = (w1 = w2) ∧
  sv_rel R (Varray vs1) (Varray vs2) = LIST_REL R vs1 vs2 ∧
  sv_rel R (Thunk m1 v1) (Thunk m2 v2) = (m1 = m2 ∧ R v1 v2) ∧
  sv_rel R _ _ = F -/
def sv_rel {α β : Type} (R : α → β → Prop) : store_v α → store_v β → Prop
  | Refv v1, Refv v2 => R v1 v2
  | W8array w1, W8array w2 => w1 = w2
  | Varray vs1, Varray vs2 => LIST_REL R vs1 vs2
  | .Thunk m1 v1, .Thunk m2 v2 => m1 = m2 ∧ R v1 v2
  | _, _ => False

/- HOL4: Theorem sv_rel_refl[simp]:
   ∀R x. (∀x. R x x) ⇒ sv_rel R x x -/
theorem _root_.Aux.LIST_REL_refl {α : Type} (R : α → α → Prop) (h : ∀ x, R x x) :
    ∀ l, LIST_REL R l l
  | [] => trivial
  | a :: l => ⟨h a, Aux.LIST_REL_refl R h l⟩

theorem _root_.Aux.LIST_REL_trans {α β γ : Type} (R1 : α → β → Prop) (R2 : β → γ → Prop)
    (R3 : α → γ → Prop) (h : ∀ x y z, R1 x y → R2 y z → R3 x z) :
    ∀ l1 l2 l3, LIST_REL R1 l1 l2 → LIST_REL R2 l2 l3 → LIST_REL R3 l1 l3
  | [], [], [], _, _ => trivial
  | a :: l1, b :: l2, c :: l3, ⟨h1, h1'⟩, ⟨h2, h2'⟩ =>
    ⟨h _ _ _ h1 h2, Aux.LIST_REL_trans R1 R2 R3 h l1 l2 l3 h1' h2'⟩
  | [], _ :: _, _, h1, _ => h1.elim
  | _ :: _, [], _, h1, _ => h1.elim
  | [], [], _ :: _, _, h2 => h2.elim
  | _ :: _, _ :: _, [], _, h2 => h2.elim

theorem _root_.Aux.LIST_REL_mono {α β : Type} (P Q : α → β → Prop) (h : ∀ x y, P x y → Q x y) :
    ∀ l1 l2, LIST_REL P l1 l2 → LIST_REL Q l1 l2
  | [], [], _ => trivial
  | a :: l1, b :: l2, ⟨h1, h2⟩ => ⟨h _ _ h1, Aux.LIST_REL_mono P Q h l1 l2 h2⟩
  | [], _ :: _, h1 => h1.elim
  | _ :: _, [], h1 => h1.elim

theorem _root_.Aux.LIST_REL_O {α β γ : Type} (R1 : β → γ → Prop) (R2 : α → β → Prop) :
    ∀ l1 l3, LIST_REL (O R1 R2) l1 l3 ↔ ∃ l2, LIST_REL R2 l1 l2 ∧ LIST_REL R1 l2 l3
  | [], [] => ⟨fun _ => ⟨[], trivial, trivial⟩, fun _ => trivial⟩
  | a :: l1, c :: l3 => by
    constructor
    · rintro ⟨⟨b, hab, hbc⟩, h⟩
      obtain ⟨l2, h1, h2⟩ := (Aux.LIST_REL_O R1 R2 l1 l3).1 h
      exact ⟨b :: l2, ⟨hab, h1⟩, ⟨hbc, h2⟩⟩
    · rintro ⟨l2, h1, h2⟩
      cases l2 with
      | nil => exact h1.elim
      | cons b l2 =>
        exact ⟨⟨b, h1.1, h2.1⟩, (Aux.LIST_REL_O R1 R2 l1 l3).2 ⟨l2, h1.2, h2.2⟩⟩
  | [], _ :: _ => by
    constructor
    · intro h; exact h.elim
    · rintro ⟨l2, h1, h2⟩; cases l2 <;> simp [LIST_REL] at h1 h2
  | _ :: _, [] => by
    constructor
    · intro h; exact h.elim
    · rintro ⟨l2, h1, h2⟩; cases l2 <;> simp [LIST_REL] at h1 h2

theorem sv_rel_refl {α : Type} : ∀ (R : α → α → Prop) (x : store_v α), (∀ x, R x x) → sv_rel R x x := by
  intro R x h
  cases x <;> simp [sv_rel, h, Aux.LIST_REL_refl R h]

/- HOL4: Theorem sv_rel_trans:
   ∀R. (∀x y z. R x y ∧ R y z ⇒ R x z) ⇒ ∀x y z. sv_rel R x y ∧ sv_rel R y z ⇒ sv_rel R x z -/
theorem sv_rel_trans {α : Type} :
    ∀ (R : α → α → Prop), (∀ x y z, R x y ∧ R y z → R x z) →
      ∀ x y z, sv_rel R x y ∧ sv_rel R y z → sv_rel R x z := by
  intro R h x y z ⟨h1, h2⟩
  cases x <;> cases y <;> cases z <;> simp only [sv_rel] at h1 h2 ⊢
  · exact h _ _ _ ⟨h1, h2⟩
  · exact h1.trans h2
  · exact Aux.LIST_REL_trans R R R (fun a b c p q => h a b c ⟨p, q⟩) _ _ _ h1 h2
  · exact ⟨h1.1.trans h2.1, h _ _ _ ⟨h1.2, h2.2⟩⟩

/- HOL4: Theorem sv_rel_cases:
   ∀x y.
    sv_rel R x y ⇔
    (∃v1 v2. x = Refv v1 ∧ y = Refv v2 ∧ R v1 v2) ∨
    (∃w. x = W8array w ∧ y = W8array w) ∨
    (∃m v1 v2. x = Thunk m v1 ∧ y = Thunk m v2 ∧ R v1 v2) ∨
    (?vs1 vs2. x = Varray vs1 ∧ y = Varray vs2 ∧ LIST_REL R vs1 vs2) -/
theorem sv_rel_cases {α β : Type} (R : α → β → Prop) :
    ∀ x y, sv_rel R x y ↔
      (∃ v1 v2, x = Refv v1 ∧ y = Refv v2 ∧ R v1 v2) ∨
      (∃ w, x = W8array w ∧ y = W8array w) ∨
      (∃ m v1 v2, x = .Thunk m v1 ∧ y = .Thunk m v2 ∧ R v1 v2) ∨
      ∃ vs1 vs2, x = Varray vs1 ∧ y = Varray vs2 ∧ LIST_REL R vs1 vs2 := by
  intro x y
  cases x <;> cases y <;> simp [sv_rel]
  · exact eq_comm
  · constructor
    · rintro ⟨rfl, h⟩; exact ⟨_, _, ⟨rfl, rfl⟩, _, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨m, v1, ⟨rfl, rfl⟩, x, ⟨rfl, rfl⟩, h⟩; exact ⟨rfl, h⟩

/- HOL4: Theorem sv_rel_O:
   ∀R1 R2. sv_rel (R1 O R2) = sv_rel R1 O sv_rel R2 -/
theorem sv_rel_O {α β γ : Type} :
    ∀ (R1 : β → γ → Prop) (R2 : α → β → Prop), sv_rel (O R1 R2) = O (sv_rel R1) (sv_rel R2) := by
  intro R1 R2
  funext x z
  apply propext
  cases x <;> cases z <;> simp only [sv_rel, O]
  · constructor
    · rintro ⟨y, h1, h2⟩; exact ⟨Refv y, h1, h2⟩
    · rintro ⟨y, h1, h2⟩; cases y <;> simp only [sv_rel] at h1 h2
      exact ⟨_, h1, h2⟩
  all_goals first
    | (constructor
       · intro h; exact h.elim
       · rintro ⟨y, h1, h2⟩; cases y <;> simp only [sv_rel] at h1 h2)
    | skip
  · constructor
    · rintro rfl; exact ⟨W8array _, rfl, rfl⟩
    · rintro ⟨y, h1, h2⟩; cases y <;> simp only [sv_rel] at h1 h2
      exact h1.trans h2
  · rw [Aux.LIST_REL_O]
    constructor
    · rintro ⟨l2, h1, h2⟩; exact ⟨Varray l2, h1, h2⟩
    · rintro ⟨y, h1, h2⟩; cases y <;> simp only [sv_rel] at h1 h2
      exact ⟨_, h1, h2⟩
  · constructor
    · rintro ⟨rfl, y, h1, h2⟩; exact ⟨.Thunk _ y, ⟨rfl, h1⟩, ⟨rfl, h2⟩⟩
    · rintro ⟨y, h1, h2⟩; cases y <;> simp only [sv_rel] at h1 h2
      exact ⟨h1.1.trans h2.1, _, h1.2, h2.2⟩

/- HOL4: Theorem sv_rel_mono:
   (∀x y. P x y ⇒ Q x y) ⇒ sv_rel P x y ⇒ sv_rel Q x y -/
theorem sv_rel_mono {α β : Type} (P Q : α → β → Prop) (x : store_v α) (y : store_v β) :
    (∀ x y, P x y → Q x y) → sv_rel P x y → sv_rel Q x y := by
  intro h h1
  cases x <;> cases y <;> simp only [sv_rel] at h1 ⊢
  · exact h _ _ h1
  · exact h1
  · exact Aux.LIST_REL_mono P Q h _ _ h1
  · exact ⟨h1.1, h _ _ h1.2⟩

/- HOL4: Definition store_v_vs_def[simp]:
  store_v_vs (Refv v) = [v] ∧
  store_v_vs (Varray vs) = vs ∧
  store_v_vs (W8array _) = [] ∧
  store_v_vs (Thunk _ v) = [v] -/
def store_v_vs {α : Type} : store_v α → List α
  | Refv x => [x]
  | Varray vs => vs
  | W8array _ => []
  | .Thunk _ x => [x]

/- HOL4: Definition store_vs_def:
  store_vs s = FLAT (MAP store_v_vs s) -/
def store_vs {α : Type} (s : List (store_v α)) : List α := FLAT (MAP store_v_vs s)

/- HOL4: Theorem EVERY_sv_every_MAP_map_sv:
   ∀P f ls. EVERY P (MAP f (store_vs ls)) ⇒ EVERY (sv_every P) (MAP (map_sv f) ls) -/
theorem EVERY_sv_every_MAP_map_sv {α β : Type} :
    ∀ (P : β → Prop) (f : α → β) (ls : List (store_v α)),
      EVERY P (MAP f (store_vs ls)) → EVERY (sv_every P) (MAP (map_sv f) ls) := by
  intro P f ls
  induction ls with
  | nil => intro _; trivial
  | cons a ls ih =>
    intro h
    have hs : store_vs (a :: ls) = store_v_vs a ++ store_vs ls := rfl
    rw [hs] at h
    simp only [MAP, List.map_append, Aux.PartB_EVERY_iff, List.mem_append] at h
    refine ⟨?_, ih ((Aux.PartB_EVERY_iff _ _).2 fun x hx => h x (Or.inr hx))⟩
    cases a <;> simp [map_sv, sv_every, store_v_vs, Aux.PartB_EVERY_iff] at h ⊢
    · exact h.1
    · exact fun a ha => h _ (Or.inl ⟨a, ha, rfl⟩)
    · exact h.1

/- HOL4: Theorem LIST_REL_store_vs_intro:
   ∀P l1 l2. LIST_REL (sv_rel P) l1 l2 ⇒ LIST_REL P (store_vs l1) (store_vs l2) -/
theorem LIST_REL_store_vs_intro {α β : Type} :
    ∀ (P : α → β → Prop) (l1 : List (store_v α)) (l2 : List (store_v β)),
      LIST_REL (sv_rel P) l1 l2 → LIST_REL P (store_vs l1) (store_vs l2) := by
  intro P l1
  induction l1 with
  | nil => intro l2 h; cases l2 <;> simp_all [LIST_REL, store_vs, FLAT]
  | cons a l1 ih =>
    intro l2 h
    cases l2 with
    | nil => exact h.elim
    | cons b l2 =>
      obtain ⟨h1, h2⟩ := h
      show LIST_REL P (store_v_vs a ++ store_vs l1) (store_v_vs b ++ store_vs l2)
      apply Aux.LIST_REL_append _ _ _ _ _ _ (ih l2 h2)
      cases a <;> cases b <;> simp only [sv_rel] at h1 <;> simp [store_v_vs, LIST_REL, h1]
      all_goals first | exact h1 | (subst h1; trivial)

/- HOL4: Theorem EVERY_sv_every_EVERY_store_vs:
   ∀P ls. EVERY (sv_every P ) ls ⇔ EVERY P (store_vs ls) -/
theorem EVERY_sv_every_EVERY_store_vs {α : Type} :
    ∀ (P : α → Prop) (ls : List (store_v α)), EVERY (sv_every P) ls ↔ EVERY P (store_vs ls) := by
  intro P ls
  induction ls with
  | nil => simp [EVERY, store_vs, FLAT]
  | cons a ls ih =>
    have hs : store_vs (a :: ls) = store_v_vs a ++ store_vs ls := rfl
    rw [hs]
    simp only [EVERY, ih]
    simp only [Aux.PartB_EVERY_iff, List.mem_append]
    cases a <;> simp [sv_every, store_v_vs, Aux.PartB_EVERY_iff] <;> grind

/- HOL4: Theorem EVERY_store_vs_intro:
   ∀P ls. EVERY (sv_every P) ls ⇒ EVERY P (store_vs ls) -/
theorem EVERY_store_vs_intro {α : Type} :
    ∀ (P : α → Prop) (ls : List (store_v α)), EVERY (sv_every P) ls → EVERY P (store_vs ls) := by
  intro P ls h; exact (EVERY_sv_every_EVERY_store_vs P ls).1 h

/- HOL4: Theorem map_sv_compose:
   map_sv f (map_sv g x) = map_sv (f ∘ g) x -/
theorem map_sv_compose {α β γ : Type} (f : β → γ) (g : α → β) (x : store_v α) :
    map_sv f (map_sv g x) = map_sv (f ∘ g) x := by
  cases x <;> simp [map_sv]

/- HOL4: Definition map_match_def[simp]:
  (map_match f (Match env) = Match (f env)) ∧
  (map_match f x = x) -/
def map_match {α : Type} (f : α → α) : match_result α → match_result α
  | Match env => Match (f env)
  | x => x

/- HOL4: Theorem find_recfun_ALOOKUP:
 ∀funs n. find_recfun n funs = ALOOKUP funs n -/
theorem find_recfun_ALOOKUP {α β : Type} :
    ∀ (funs : List (mlstring × α × β)) (n : mlstring), find_recfun n funs = ALOOKUP funs n := by
  intro funs n
  induction funs with
  | nil => rfl
  | cons a funs ih =>
    obtain ⟨f, x, e⟩ := a
    simp only [find_recfun, ALOOKUP, ih]

/- HOL4: Theorem find_recfun_el:
   !f funs x e n.
    ALL_DISTINCT (MAP (\ (f,x,e). f) funs) ∧
    n < LENGTH funs ∧
    EL n funs = (f,x,e)
    ⇒
    find_recfun f funs = SOME (x,e)
  Lean: `EL` needs `Nonempty` on the element type, hence `[Nonempty α] [Nonempty β]`. -/
theorem find_recfun_el {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (f : mlstring) (funs : List (mlstring × α × β)) (x : α) (e : β) (n : Nat),
      ALL_DISTINCT (MAP (fun (f, _x, _e) => f) funs) ∧ n < LENGTH funs ∧ EL n funs = (f, x, e) →
      find_recfun f funs = some (x, e) := by
  intro f funs x e n ⟨hd, hn, he⟩
  rw [Aux.PartB_EL_eq n funs hn] at he
  induction funs generalizing n with
  | nil => simp at hn
  | cons a funs ih =>
    obtain ⟨g, y, d⟩ := a
    simp only [MAP, List.map_cons, ALL_DISTINCT] at hd
    cases n with
    | zero =>
      simp at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp [find_recfun]
    | succ n =>
      simp only [List.getElem_cons_succ] at he
      have hn' : n < funs.length := by simp at hn; omega
      have hmem : (f, x, e) ∈ funs := he ▸ List.getElem_mem hn'
      have hgf : g ≠ f := by
        rintro rfl
        apply hd.1
        exact List.mem_map.2 ⟨_, hmem, rfl⟩
      simp only [find_recfun, if_neg hgf]
      exact ih n hd.2 hn' he

/- HOL4: Definition ctors_of_tdef_def[simp]:
  ctors_of_tdef (_,_,condefs) = MAP FST condefs -/
def ctors_of_tdef {α β γ δ : Type} : α × β × List (γ × δ) → List γ
  | (_, _, condefs) => MAP Prod.fst condefs

/- HOL4: Definition ctors_of_dec_def[simp]:
  ctors_of_dec (Dtype locs tds) = FLAT (MAP ctors_of_tdef tds) ∧
  ctors_of_dec (Dexn locs s _) = [s] ∧
  ctors_of_dec _ = [] -/
def ctors_of_dec : dec → List conN
  | Dtype locs tds => FLAT (MAP ctors_of_tdef tds)
  | Dexn locs s _ => [s]
  | _ => []

/- HOL4: Definition FV_def[simp]:
  (FV (Raise e) = FV e) ∧
  (FV (Handle e pes) = FV e ∪ FV_pes pes) ∧
  (FV (Lit _) = {}) ∧
  (FV (Con _ ls) = FV_list ls) ∧
  (FV (Var id) = {id}) ∧
  (FV (Fun x e) = FV e DIFF {Short x}) ∧
  (FV (App _ es) = FV_list es) ∧
  (FV (Log _ e1 e2) = FV e1 ∪ FV e2) ∧
  (FV (If e1 e2 e3) = FV e1 ∪ FV e2 ∪ FV e3) ∧
  (FV (Mat e pes) = FV e ∪ FV_pes pes) ∧
  (FV (Let xo e b) = FV e ∪ (FV b DIFF (case xo of NONE => {} | SOME x => {Short x}))) ∧
  (FV (Letrec defs b) = FV_defs defs ∪ FV b DIFF set (MAP (Short o FST) defs)) ∧
  (FV (Tannot e t) = FV e) ∧
  (FV (Lannot e l) = FV e) ∧
  (FV (Assert e sa) = FV e) ∧
  (FV_list [] = {}) ∧
  (FV_list (e::es) = FV e ∪ FV_list es) ∧
  (FV_pes [] = {}) ∧
  (FV_pes ((p,e)::pes) =
     (FV e DIFF (IMAGE Short (set (pat_bindings p)))) ∪ FV_pes pes) ∧
  (FV_defs [] = {}) ∧
  (FV_defs ((_,x,e)::defs) =
     (FV e DIFF {Short x}) ∪ FV_defs defs)
  Lean: ∪ and DIFF are left associative with the same precedence in HOL4, so
  `A ∪ B DIFF C` is `(A ∪ B) DIFF C`. There is no clause for `Open`, so `FV (Open p e)` is
  unspecified: an opaque value that depends on both arguments. -/
opaque FV_Open_unspec : List modN → exp → set («namespace».id modN varN)

mutual
def FV : exp → set («namespace».id modN varN)
  | Raise e => FV e
  | Handle e pes => UNION (FV e) (FV_pes pes)
  | Lit _ => EMPTY
  | Con _ ls => FV_list ls
  | Ident i => INSERT i EMPTY
  | Fun x e => DIFF (FV e) (INSERT (Short x) EMPTY)
  | App _ es => FV_list es
  | Log _ e1 e2 => UNION (FV e1) (FV e2)
  | If e1 e2 e3 => UNION (UNION (FV e1) (FV e2)) (FV e3)
  | Mat e pes => UNION (FV e) (FV_pes pes)
  | Let xo e b =>
    UNION (FV e) (DIFF (FV b) (match xo with | none => EMPTY | some x => INSERT (Short x) EMPTY))
  | Letrec defs b =>
    DIFF (UNION (FV_defs defs) (FV b)) (LIST_TO_SET (MAP (Short ∘ Prod.fst) defs))
  | Tannot e t => FV e
  | Lannot e l => FV e
  | Open p e => FV_Open_unspec p e
  | Assert e sa => FV e

def FV_list : List exp → set («namespace».id modN varN)
  | [] => EMPTY
  | e :: es => UNION (FV e) (FV_list es)

def FV_pes : List (pat × exp) → set («namespace».id modN varN)
  | [] => EMPTY
  | (p, e) :: pes => UNION (DIFF (FV e) (IMAGE Short (LIST_TO_SET (pat_bindings p)))) (FV_pes pes)

def FV_defs : List (varN × varN × exp) → set («namespace».id modN varN)
  | [] => EMPTY
  | (_, x, e) :: defs => UNION (DIFF (FV e) (INSERT (Short x) EMPTY)) (FV_defs defs)
end

/- HOL4: Overload SFV = ``λe. {x | Short x ∈ FV e}`` -/
abbrev SFV (e : exp) : set varN := fun x => Short x ∈ FV e

/- HOL4: Theorem FV_pes_MAP:
   FV_pes pes = BIGUNION (IMAGE (λ(p,e). FV e DIFF (IMAGE Short (set (pat_bindings p)))) (set pes)) -/
theorem FV_pes_MAP (pes : List (pat × exp)) :
    FV_pes pes =
      BIGUNION (IMAGE (fun (p, e) => DIFF (FV e) (IMAGE Short (LIST_TO_SET (pat_bindings p)))) (LIST_TO_SET pes)) := by
  induction pes with
  | nil =>
    funext x; apply propext
    simp [FV_pes, BIGUNION, IMAGE, LIST_TO_SET, EMPTY]
  | cons a pes ih =>
    obtain ⟨p, e⟩ := a
    simp only [FV_pes, ih]
    funext x; apply propext
    simp only [UNION, BIGUNION, IMAGE, LIST_TO_SET, List.mem_cons]
    constructor
    · rintro (h | ⟨s, ⟨y, rfl, hy⟩, hs⟩)
      · exact ⟨_, ⟨(p, e), rfl, Or.inl rfl⟩, h⟩
      · exact ⟨_, ⟨y, rfl, Or.inr hy⟩, hs⟩
    · rintro ⟨s, ⟨y, rfl, hy | hy⟩, hs⟩
      · subst hy; exact Or.inl hs
      · exact Or.inr ⟨_, ⟨y, rfl, hy⟩, hs⟩

/- HOL4: Theorem FV_defs_MAP:
   ∀ls. FV_defs ls = BIGUNION (IMAGE (λ(f,x,e). FV e DIFF {Short x}) (set ls)) -/
theorem FV_defs_MAP :
    ∀ (ls : List (varN × varN × exp)),
      FV_defs ls = BIGUNION (IMAGE (fun (_f, x, e) => DIFF (FV e) (INSERT (Short x) EMPTY)) (LIST_TO_SET ls)) := by
  intro ls
  induction ls with
  | nil =>
    funext x; apply propext
    simp [FV_defs, BIGUNION, IMAGE, LIST_TO_SET, EMPTY]
  | cons a ls ih =>
    obtain ⟨f, y0, e⟩ := a
    simp only [FV_defs, ih]
    funext x; apply propext
    simp only [UNION, BIGUNION, IMAGE, LIST_TO_SET, List.mem_cons]
    constructor
    · rintro (h | ⟨s, ⟨y, rfl, hy⟩, hs⟩)
      · exact ⟨_, ⟨(f, y0, e), rfl, Or.inl rfl⟩, h⟩
      · exact ⟨_, ⟨y, rfl, Or.inr hy⟩, hs⟩
    · rintro ⟨s, ⟨y, rfl, hy | hy⟩, hs⟩
      · subst hy; exact Or.inl hs
      · exact Or.inr ⟨_, ⟨y, rfl, hy⟩, hs⟩

/- HOL4: Definition FV_dec_def[simp]:
  (FV_dec (Dlet locs p e) = FV (Mat e [(p,Lit ARB)])) ∧
  (FV_dec (Dletrec locs defs) = FV (Letrec defs (Lit ARB)))∧
  (FV_dec (Dtype _ _) = {}) ∧
  (FV_dec (Dtabbrev _ _ _ _) = {}) ∧
  (FV_dec (Dexn _ _ _) = {})
  (unspecified on Dmod, Dlocal, Denv and Dopen: an opaque value that depends on the declaration) -/
opaque FV_dec_unspec : dec → set («namespace».id modN varN)

def FV_dec : dec → set («namespace».id modN varN)
  | Dlet locs p e => FV (Mat e [(p, Lit ARB)])
  | Dletrec locs defs => FV (Letrec defs (Lit ARB))
  | Dtype _ _ => EMPTY
  | Dtabbrev _ _ _ _ => EMPTY
  | Dexn _ _ _ => EMPTY
  | d => FV_dec_unspec d

/- HOL4: Theorem nat_to_v_11[simp]:
  !i j. nat_to_v i = nat_to_v j <=> i = j -/
theorem nat_to_v_11 : ∀ (i j : Nat), nat_to_v i = nat_to_v j ↔ i = j := by
  intro i j; simp only [nat_to_v, v.Litv.injEq, lit.IntLit.injEq]; omega

/- HOL4: Theorem prim_type_cases:
  ∀ty.
    ty = BoolT ∨
    ty = IntT ∨
    ty = CharT ∨
    ty = StrT ∨
    ty = WordT W8 ∨
    ty = WordT W64 ∨
    ty = Float64T -/
theorem prim_type_cases :
    ∀ (ty : prim_type),
      ty = BoolT ∨ ty = IntT ∨ ty = CharT ∨ ty = StrT ∨ ty = WordT W8 ∨ ty = WordT W64 ∨ ty = Float64T := by
  intro ty
  cases ty <;> simp
  rename_i w; cases w <;> simp

/- HOL4: Theorem do_conversion_check_type:
  do_conversion v ty1 ty2 = SOME (INR res) ⇒
  check_type ty2 res -/
theorem do_conversion_check_type (x : v) (ty1 ty2 : prim_type) (res : v) :
    do_conversion x ty1 ty2 = some (Sum.inr res) → check_type ty2 res := by
  intro h
  rcases prim_type_cases ty1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases prim_type_cases ty2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [do_conversion, reduceCtorEq, Option.some.injEq, Sum.inr.injEq] at h <;>
  (try split at h) <;> (try simp only [reduceCtorEq, Option.some.injEq, Sum.inr.injEq] at h) <;>
  (try subst h) <;> simp [check_type]

theorem _root_.Aux.check_type_Boolv (b : Prop) : check_type BoolT (Boolv b) := by
  by_cases hb : b <;> simp [check_type, hb]

/- HOL4: Theorem do_arith_check_type:
  do_arith a ty vs = SOME (INR res) ⇒
  check_type ty res -/
theorem do_arith_check_type (a : arith) (ty : prim_type) (vs : List v) (res : v) :
    do_arith a ty vs = some (Sum.inr res) → check_type ty res := by
  intro h
  rcases prim_type_cases ty with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [do_arith] at h <;>
  (try split at h) <;> (try simp only [reduceCtorEq, Option.some.injEq, Sum.inr.injEq] at h) <;>
  (try split at h) <;> (try simp only [reduceCtorEq, Option.some.injEq, Sum.inr.injEq] at h) <;>
  (try subst h) <;> first | exact Aux.check_type_Boolv _ | simp [check_type]

/- HOL4: Definition is_clos_def:
  (is_clos (Closure _ _ _) ⇔ T) ∧
  (is_clos (Recclosure _ _ _) ⇔ T) ∧
  (is_clos _ ⇔ F) -/
def is_clos : v → Prop
  | Closure _ _ _ => True
  | Recclosure _ _ _ => True
  | _ => False

/- HOL4: Theorem is_clos_iff:
  is_clos x ⇔
  (∃a b c. x = Closure a b c) ∨
  (∃a b c. x = Recclosure a b c) -/
theorem is_clos_iff (x : v) :
    is_clos x ↔ (∃ a b c, x = Closure a b c) ∨ ∃ a b c, x = Recclosure a b c := by
  cases x <;> simp [is_clos]

/- HOL4: Definition simple_val_rel_def:
  simple_val_rel vr ⇔
  ∀x y. vr x y ⇔
  case y of
    Conv stmp ys =>
    ∃xs. x = Conv stmp xs ∧ LIST_REL vr xs ys
  | Vectorv ys =>
    ∃xs. x = Vectorv xs ∧ LIST_REL vr xs ys
  | Closure _ _ _ => is_clos x
  | Recclosure _ _ _ => is_clos x
  | Env envy id => ∃envx. x = Env envx id
  | gv => x = y -/
def simple_val_rel (vr : v → v → Prop) : Prop :=
  ∀ x y, vr x y ↔
    match y with
    | Conv stmp ys => ∃ xs, x = Conv stmp xs ∧ LIST_REL vr xs ys
    | Vectorv ys => ∃ xs, x = Vectorv xs ∧ LIST_REL vr xs ys
    | Closure _ _ _ => is_clos x
    | Recclosure _ _ _ => is_clos x
    | Env envy i => ∃ envx, x = Env envx i
    | gv => x = y

/- HOL4: Theorem simple_val_rel_vr:
  simple_val_rel vr ∧
  vr x y ⇒
  case y of
    Conv stmp ys =>
    ∃xs. x = Conv stmp xs ∧ LIST_REL vr xs ys
  | Vectorv ys =>
    ∃xs. x = Vectorv xs ∧ LIST_REL vr xs ys
  | Closure _ _ _ => is_clos x
  | Recclosure _ _ _ => is_clos x
  | Env envy id => ∃envx. x = Env envx id
  | gv => x = y -/
theorem simple_val_rel_vr (vr : v → v → Prop) (x y : v) :
    simple_val_rel vr ∧ vr x y →
    match y with
    | Conv stmp ys => ∃ xs, x = Conv stmp xs ∧ LIST_REL vr xs ys
    | Vectorv ys => ∃ xs, x = Vectorv xs ∧ LIST_REL vr xs ys
    | Closure _ _ _ => is_clos x
    | Recclosure _ _ _ => is_clos x
    | Env envy i => ∃ envx, x = Env envx i
    | gv => x = y := by
  intro ⟨h, hxy⟩
  have := (h x y).1 hxy
  cases y <;> exact this

theorem _root_.Aux.svr_conv_nil {vr : v → v → Prop} (h : simple_val_rel vr) {x : v} {st : Option stamp}
    (hxy : vr x (Conv st [])) : x = Conv st [] := by
  obtain ⟨xs, rfl, hr⟩ := (h x _).1 hxy
  cases xs with
  | nil => rfl
  | cons _ _ => exact hr.elim

theorem _root_.Aux.svr_conv_nil_left {vr : v → v → Prop} (h : simple_val_rel vr) {y : v} {st : Option stamp}
    (hxy : vr (Conv st []) y) : y = Conv st [] := by
  have := (h _ y).1 hxy
  cases y with
  | Conv st' ys =>
    obtain ⟨xs, hx, hr⟩ := this
    simp only [v.Conv.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    cases ys with
    | nil => rfl
    | cons _ _ => exact hr.elim
  | Closure _ _ _ => simp [is_clos] at this
  | Recclosure _ _ _ => simp [is_clos] at this
  | _ => simp_all

theorem _root_.Aux.svr_lit_left {vr : v → v → Prop} (h : simple_val_rel vr) {y : v} {l : lit}
    (hxy : vr (Litv l) y) : y = Litv l := by
  have := (h _ y).1 hxy
  cases y with
  | Closure _ _ _ => simp [is_clos] at this
  | Recclosure _ _ _ => simp [is_clos] at this
  | _ => simp_all

theorem _root_.Aux.svr_Boolv {vr : v → v → Prop} (h : simple_val_rel vr) {x : v} {b : Prop}
    (hxy : vr x (Boolv b)) : x = Boolv b := by
  unfold Boolv at hxy ⊢
  split <;> rename_i hb <;> simp only [hb, if_true, if_false] at hxy <;> exact Aux.svr_conv_nil h hxy

theorem _root_.Aux.svr_Boolv_left {vr : v → v → Prop} (h : simple_val_rel vr) {y : v} {b : Prop}
    (hxy : vr (Boolv b) y) : y = Boolv b := by
  unfold Boolv at hxy ⊢
  split <;> rename_i hb <;> simp only [hb, if_true, if_false] at hxy <;> exact Aux.svr_conv_nil_left h hxy

theorem _root_.Aux.svr_check_type {vr : v → v → Prop} (h : simple_val_rel vr) {x y : v} {ty : prim_type}
    (hxy : vr x y) (hc : check_type ty y) : x = y := by
  rcases prim_type_cases ty with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [check_type] at hc
  · rcases hc with rfl | rfl <;> exact Aux.svr_Boolv h hxy
  all_goals (obtain ⟨_, rfl⟩ := hc; exact (h x _).1 hxy)

theorem _root_.Aux.svr_dest_Litv {vr : v → v → Prop} (h : simple_val_rel vr) {x y : v}
    (hxy : vr x y) : dest_Litv x = dest_Litv y := by
  have := (h x y).1 hxy
  cases y with
  | Conv _ _ => obtain ⟨_, rfl, _⟩ := this; rfl
  | Vectorv _ => obtain ⟨_, rfl, _⟩ := this; rfl
  | Closure _ _ _ => cases x <;> simp [is_clos] at this <;> rfl
  | Recclosure _ _ _ => cases x <;> simp [is_clos] at this <;> rfl
  | Env _ _ => obtain ⟨_, rfl⟩ := this; rfl
  | Litv _ => rw [this]
  | Loc _ _ => rw [this]

theorem _root_.Aux.vs_to_string_cons (a : v) (l : List v) :
    vs_to_string (a :: l) =
      match dest_Litv a with
      | some (StrLit s) => (match vs_to_string l with | none => none | some s2 => some (strcat s s2))
      | _ => none := by
  cases a <;> (try (rename_i lt; cases lt)) <;> rfl

theorem _root_.Aux.v_to_char_list_pair (st : stamp) (a b : v) :
    v_to_char_list (Conv (some st) [a, b]) =
      match dest_Litv a with
      | some (.Char c) => v_to_char_list (Conv (some st) [Litv (.Char c), b])
      | _ => none := by
  cases a <;> (try (rename_i lt; cases lt)) <;> simp [v_to_char_list, dest_Litv]

theorem _root_.Aux.vr_v_to_char_list {vr : v → v → Prop} (h : simple_val_rel vr) :
    ∀ (y x : v), vr x y → v_to_char_list x = v_to_char_list y
  | Conv (some st) [], x, hxy => by rw [Aux.svr_conv_nil h hxy]
  | Conv (some st) [a, b], x, hxy => by
    obtain ⟨xs, rfl, hr⟩ := (h x _).1 hxy
    rcases xs with _ | ⟨a', _ | ⟨b', _ | ⟨c', xs⟩⟩⟩ <;>
      simp only [LIST_REL, and_false, false_and] at hr
    have ih := Aux.vr_v_to_char_list h b b' hr.2.1
    rw [Aux.v_to_char_list_pair, Aux.v_to_char_list_pair, Aux.svr_dest_Litv h hr.1]
    generalize dest_Litv a = d
    rcases d with _ | ⟨l⟩
    · rfl
    · cases l <;> try rfl
      simp only [v_to_char_list, ih]
  | Conv (some st) [a], x, hxy => by
    obtain ⟨xs, rfl, hr⟩ := (h x _).1 hxy
    rcases xs with _ | ⟨a', _ | ⟨b', xs⟩⟩ <;> simp only [LIST_REL, and_false, false_and] at hr
    simp [v_to_char_list]
  | Conv (some st) (a :: b :: c :: rest), x, hxy => by
    obtain ⟨xs, rfl, hr⟩ := (h x _).1 hxy
    rcases xs with _ | ⟨a', _ | ⟨b', _ | ⟨c', xs⟩⟩⟩ <;> simp only [LIST_REL, and_false, false_and] at hr
    simp [v_to_char_list]
  | Conv none ys, x, hxy => by
    obtain ⟨xs, rfl, hr⟩ := (h x _).1 hxy
    simp [v_to_char_list]
  | Litv l, x, hxy => by rw [(h x _).1 hxy]
  | Loc b n, x, hxy => by rw [(h x _).1 hxy]
  | Vectorv ys, x, hxy => by
    obtain ⟨xs, rfl, _⟩ := (h x _).1 hxy
    simp [v_to_char_list]
  | Closure e n b, x, hxy => by
    have := (h x _).1 hxy
    cases x <;> simp [is_clos] at this <;> simp [v_to_char_list]
  | Recclosure e f n, x, hxy => by
    have := (h x _).1 hxy
    cases x <;> simp [is_clos] at this <;> simp [v_to_char_list]
  | Env e i, x, hxy => by
    obtain ⟨_, rfl⟩ := (h x _).1 hxy
    simp [v_to_char_list]
termination_by y => sizeOf y
decreasing_by all_goals (simp; omega)

theorem _root_.Aux.vr_v_to_list {vr : v → v → Prop} (h : simple_val_rel vr) :
    ∀ (y x : v), vr x y → OPTREL (LIST_REL vr) (v_to_list x) (v_to_list y)
  | Conv (some st) [], x, hxy => by
    rw [Aux.svr_conv_nil h hxy]
    simp only [v_to_list]
    split <;> simp [OPTREL, LIST_REL]
  | Conv (some st) [a, b], x, hxy => by
    obtain ⟨xs, rfl, hr⟩ := (h x _).1 hxy
    rcases xs with _ | ⟨a', _ | ⟨b', _ | ⟨c', xs⟩⟩⟩ <;> simp only [LIST_REL, and_false, false_and] at hr
    have ih := Aux.vr_v_to_list h b b' hr.2.1
    simp only [v_to_list]
    split
    · revert ih
      generalize v_to_list b' = p
      generalize v_to_list b = q
      cases p <;> cases q <;> simp [OPTREL, LIST_REL, hr.1]
    · simp [OPTREL]
  | Conv (some st) [a], x, hxy => by
    obtain ⟨xs, rfl, hr⟩ := (h x _).1 hxy
    rcases xs with _ | ⟨a', _ | ⟨b', xs⟩⟩ <;> simp only [LIST_REL, and_false, false_and] at hr
    simp [v_to_list, OPTREL]
  | Conv (some st) (a :: b :: c :: rest), x, hxy => by
    obtain ⟨xs, rfl, hr⟩ := (h x _).1 hxy
    rcases xs with _ | ⟨a', _ | ⟨b', _ | ⟨c', xs⟩⟩⟩ <;> simp only [LIST_REL, and_false, false_and] at hr
    simp [v_to_list, OPTREL]
  | Conv none ys, x, hxy => by
    obtain ⟨xs, rfl, hr⟩ := (h x _).1 hxy
    simp [v_to_list, OPTREL]
  | Litv l, x, hxy => by rw [(h x _).1 hxy]; simp [v_to_list, OPTREL]
  | Loc b n, x, hxy => by rw [(h x _).1 hxy]; simp [v_to_list, OPTREL]
  | Vectorv ys, x, hxy => by
    obtain ⟨xs, rfl, _⟩ := (h x _).1 hxy
    simp [v_to_list, OPTREL]
  | Closure e n b, x, hxy => by
    have := (h x _).1 hxy
    cases x <;> simp [is_clos] at this <;> simp [v_to_list, OPTREL]
  | Recclosure e f n, x, hxy => by
    have := (h x _).1 hxy
    cases x <;> simp [is_clos] at this <;> simp [v_to_list, OPTREL]
  | Env e i, x, hxy => by
    obtain ⟨_, rfl⟩ := (h x _).1 hxy
    simp [v_to_list, OPTREL]
termination_by y => sizeOf y
decreasing_by all_goals (simp; omega)

theorem _root_.Aux.svr_check_type_left {vr : v → v → Prop} (h : simple_val_rel vr) {x y : v} {ty : prim_type}
    (hxy : vr x y) (hc : check_type ty x) : y = x := by
  rcases prim_type_cases ty with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [check_type] at hc
  · rcases hc with rfl | rfl <;> exact Aux.svr_Boolv_left h hxy
  all_goals (obtain ⟨_, rfl⟩ := hc; exact Aux.svr_lit_left h hxy)

/- HOL4: Theorem ctor_same_type_refl:
  ctor_same_type x x -/
theorem ctor_same_type_refl (x : Option stamp) : ctor_same_type x x := by
  cases x with
  | none => simp [ctor_same_type]
  | some st => cases st <;> simp [ctor_same_type, same_type]

def _root_.Aux.Form (R : v → v → Prop) : Prop :=
  ∀ x y, R x y →
    (∃ l, x = Litv l ∧ y = Litv l) ∨ (∃ b n, x = Loc b n ∧ y = Loc b n) ∨
    (∃ st xs ys, x = Conv st xs ∧ y = Conv st ys ∧ LIST_REL R xs ys) ∨
    (∃ xs ys, x = Vectorv xs ∧ y = Vectorv ys ∧ LIST_REL R xs ys) ∨
    (is_clos x ∧ is_clos y) ∨ (∃ e e' i, x = Env e i ∧ y = Env e' i)

theorem _root_.Aux.form_svr {vr : v → v → Prop} (h : simple_val_rel vr) : Aux.Form vr := by
  intro x y hxy
  have := (h x y).1 hxy
  cases y with
  | Litv l => exact Or.inl ⟨l, this, rfl⟩
  | Loc b n => exact Or.inr (Or.inl ⟨b, n, this, rfl⟩)
  | Conv st ys =>
    obtain ⟨xs, rfl, hr⟩ := this
    exact Or.inr (Or.inr (Or.inl ⟨st, xs, ys, rfl, rfl, hr⟩))
  | Vectorv ys =>
    obtain ⟨xs, rfl, hr⟩ := this
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨xs, ys, rfl, rfl, hr⟩)))
  | Closure _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨this, trivial⟩))))
  | Recclosure _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨this, trivial⟩))))
  | Env e i =>
    obtain ⟨e', rfl⟩ := this
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e', e, i, rfl, rfl⟩))))

theorem _root_.Aux.form_eq : Aux.Form (fun (a b : v) => a = b) := by
  intro x y hxy
  subst hxy
  cases x with
  | Litv l => exact Or.inl ⟨l, rfl, rfl⟩
  | Loc b n => exact Or.inr (Or.inl ⟨b, n, rfl, rfl⟩)
  | Conv st ys =>
    exact Or.inr (Or.inr (Or.inl ⟨st, ys, ys, rfl, rfl, Aux.LIST_REL_refl _ (fun _ => rfl) ys⟩))
  | Vectorv ys =>
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ys, ys, rfl, rfl, Aux.LIST_REL_refl _ (fun _ => rfl) ys⟩)))
  | Closure _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, trivial⟩))))
  | Recclosure _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, trivial⟩))))
  | Env e i => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, e, i, rfl, rfl⟩))))

theorem _root_.Aux.form_flip {R : v → v → Prop} (f : Aux.Form R) : Aux.Form (fun a b => R b a) := by
  have flipL : ∀ (xs ys : List v), LIST_REL R xs ys → LIST_REL (fun a b => R b a) ys xs := by
    intro xs
    induction xs with
    | nil => intro ys h; cases ys with
      | nil => trivial
      | cons _ _ => exact h.elim
    | cons a xs ih =>
      intro ys h
      cases ys with
      | nil => exact h.elim
      | cons b ys => exact ⟨h.1, ih ys h.2⟩
  intro x y hxy
  rcases f y x hxy with ⟨l, rfl, rfl⟩ | ⟨b, n, rfl, rfl⟩ | ⟨st, xs, ys, rfl, rfl, hr⟩ |
    ⟨xs, ys, rfl, rfl, hr⟩ | ⟨h1, h2⟩ | ⟨e, e', i, rfl, rfl⟩
  · exact Or.inl ⟨l, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨b, n, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨st, ys, xs, rfl, rfl, flipL _ _ hr⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ys, xs, rfl, rfl, flipL _ _ hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e', e, i, rfl, rfl⟩))))

theorem _root_.Aux.LIST_REL_flip {α β : Type} {R : α → β → Prop} :
    ∀ (xs : List α) (ys : List β), LIST_REL R xs ys → LIST_REL (fun a b => R b a) ys xs := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys with
    | nil => trivial
    | cons _ _ => exact h.elim
  | cons a xs ih =>
    intro ys h
    cases ys with
    | nil => exact h.elim
    | cons b ys => exact ⟨h.1, ih ys h.2⟩

theorem _root_.Aux.NULL_eq {α β : Type} (l1 : List α) (l2 : List β) (h : l1.length = l2.length) :
    NULL l1 = NULL l2 := by
  cases l1 <;> cases l2 <;> simp_all [NULL]

theorem _root_.Aux.form_do_eq_aux {R1 R2 : v → v → Prop} (f1 : Aux.Form R1) (f2 : Aux.Form R2) :
    ∀ (N : Nat),
      (∀ (a a' b b' : v), sizeOf a < N → R1 a a' → R2 b b' → do_eq a' b' = do_eq a b) ∧
      (∀ (as as' bs bs' : List v), sizeOf as < N → LIST_REL R1 as as' → LIST_REL R2 bs bs' →
        do_eq_list as' bs' = do_eq_list as bs) := by
  intro N
  induction N with
  | zero => exact ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    constructor
    · intro a a' b b' hs h1 h2
      rcases f1 a a' h1 with ⟨l, rfl, rfl⟩ | ⟨bb, n, rfl, rfl⟩ | ⟨st, xs, ys, rfl, rfl, hr⟩ |
        ⟨xs, ys, rfl, rfl, hr⟩ | ⟨hc1, hc2⟩ | ⟨e, e', ⟨g, d⟩, rfl, rfl⟩ <;>
      rcases f2 b b' h2 with ⟨l2, rfl, rfl⟩ | ⟨bb2, n2, rfl, rfl⟩ | ⟨st2, xs2, ys2, rfl, rfl, hr2⟩ |
        ⟨xs2, ys2, rfl, rfl, hr2⟩ | ⟨hd1, hd2⟩ | ⟨e2, e2', ⟨g2, d2⟩, rfl, rfl⟩
      all_goals (try (cases a <;> simp only [is_clos] at hc1 <;> cases a' <;> simp only [is_clos] at hc2))
      all_goals (try (cases b <;> simp only [is_clos] at hd1 <;> cases b' <;> simp only [is_clos] at hd2))
      all_goals first
        | (simp only [do_eq]; done)
        | skip
      · have hl1 := Aux.PartB_LIST_REL_length _ _ _ hr
        have hl2 := Aux.PartB_LIST_REL_length _ _ _ hr2
        have hi := ih.2 xs ys xs2 ys2 (by simp at hs; omega) hr hr2
        simp only [do_eq, LENGTH, ← hl1, ← hl2, hi]
      · have hl1 := Aux.PartB_LIST_REL_length _ _ _ hr
        have hl2 := Aux.PartB_LIST_REL_length _ _ _ hr2
        have hi := ih.2 xs ys xs2 ys2 (by simp at hs; omega) hr hr2
        simp only [do_eq, LENGTH, ← hl1, ← hl2, hi]
    · intro as as' bs bs' hs h1 h2
      rcases as with _ | ⟨a, as⟩ <;> rcases as' with _ | ⟨a', as'⟩ <;> simp only [LIST_REL] at h1 <;>
      rcases bs with _ | ⟨b, bs⟩ <;> rcases bs' with _ | ⟨b', bs'⟩ <;> simp only [LIST_REL] at h2 <;>
      (try rfl)
      simp only [do_eq_list]
      rw [ih.1 a a' b b' (by simp at hs; omega) h1.1 h2.1, ih.2 as as' bs bs' (by simp at hs; omega) h1.2 h2.2]

theorem _root_.Aux.form_do_eq {R1 R2 : v → v → Prop} (f1 : Aux.Form R1) (f2 : Aux.Form R2)
    (a a' b b' : v) (h1 : R1 a a') (h2 : R2 b b') : do_eq a' b' = do_eq a b :=
  (Aux.form_do_eq_aux f1 f2 (sizeOf a + 1)).1 a a' b b' (Nat.lt_succ_self _) h1 h2

theorem _root_.Aux.form_do_eq_list {R1 R2 : v → v → Prop} (f1 : Aux.Form R1) (f2 : Aux.Form R2)
    (as as' bs bs' : List v) (h1 : LIST_REL R1 as as') (h2 : LIST_REL R2 bs bs') :
    do_eq_list as' bs' = do_eq_list as bs :=
  (Aux.form_do_eq_aux f1 f2 (sizeOf as + 1)).2 as as' bs bs' (Nat.lt_succ_self _) h1 h2

theorem _root_.Aux.form_do_compare_aux {R1 R2 : v → v → Prop} (f1 : Aux.Form R1) (f2 : Aux.Form R2) :
    ∀ (N : Nat),
      (∀ (a a' b b' : v), sizeOf a < N → R1 a a' → R2 b b' → do_compare a' b' = do_compare a b) ∧
      (∀ (as as' bs bs' : List v), sizeOf as < N → LIST_REL R1 as as' → LIST_REL R2 bs bs' →
        do_compare_list as' bs' = do_compare_list as bs) := by
  intro N
  induction N with
  | zero => exact ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    constructor
    · intro a a' b b' hs h1 h2
      rcases f1 a a' h1 with ⟨l, rfl, rfl⟩ | ⟨bb, n, rfl, rfl⟩ | ⟨st, xs, ys, rfl, rfl, hr⟩ |
        ⟨xs, ys, rfl, rfl, hr⟩ | ⟨hc1, hc2⟩ | ⟨e, e', ⟨g, d⟩, rfl, rfl⟩ <;>
      rcases f2 b b' h2 with ⟨l2, rfl, rfl⟩ | ⟨bb2, n2, rfl, rfl⟩ | ⟨st2, xs2, ys2, rfl, rfl, hr2⟩ |
        ⟨xs2, ys2, rfl, rfl, hr2⟩ | ⟨hd1, hd2⟩ | ⟨e2, e2', ⟨g2, d2⟩, rfl, rfl⟩
      all_goals (try (cases a <;> simp only [is_clos] at hc1 <;> cases a' <;> simp only [is_clos] at hc2))
      all_goals (try (cases b <;> simp only [is_clos] at hd1 <;> cases b' <;> simp only [is_clos] at hd2))
      all_goals first
        | (simp only [do_compare]; done)
        | skip
      · have hl1 := Aux.PartB_LIST_REL_length _ _ _ hr
        have hl2 := Aux.PartB_LIST_REL_length _ _ _ hr2
        have hi := ih.2 xs ys xs2 ys2 (by simp at hs; omega) hr hr2
        simp only [do_compare, LENGTH, ← hl1, ← hl2, Aux.NULL_eq ys xs hl1.symm,
          Aux.NULL_eq ys2 xs2 hl2.symm, hi]
      · have hl1 := Aux.PartB_LIST_REL_length _ _ _ hr
        have hl2 := Aux.PartB_LIST_REL_length _ _ _ hr2
        have hi := ih.2 xs ys xs2 ys2 (by simp at hs; omega) hr hr2
        simp only [do_compare, LENGTH, ← hl1, ← hl2, hi]
    · intro as as' bs bs' hs h1 h2
      rcases as with _ | ⟨a, as⟩ <;> rcases as' with _ | ⟨a', as'⟩ <;> simp only [LIST_REL] at h1 <;>
      rcases bs with _ | ⟨b, bs⟩ <;> rcases bs' with _ | ⟨b', bs'⟩ <;> simp only [LIST_REL] at h2 <;>
      (try rfl)
      simp only [do_compare_list]
      rw [ih.1 a a' b b' (by simp at hs; omega) h1.1 h2.1, ih.2 as as' bs bs' (by simp at hs; omega) h1.2 h2.2]

theorem _root_.Aux.form_do_compare {R1 R2 : v → v → Prop} (f1 : Aux.Form R1) (f2 : Aux.Form R2)
    (a a' b b' : v) (h1 : R1 a a') (h2 : R2 b b') : do_compare a' b' = do_compare a b :=
  (Aux.form_do_compare_aux f1 f2 (sizeOf a + 1)).1 a a' b b' (Nat.lt_succ_self _) h1 h2

theorem _root_.Aux.form_do_compare_list {R1 R2 : v → v → Prop} (f1 : Aux.Form R1) (f2 : Aux.Form R2)
    (as as' bs bs' : List v) (h1 : LIST_REL R1 as as') (h2 : LIST_REL R2 bs bs') :
    do_compare_list as' bs' = do_compare_list as bs :=
  (Aux.form_do_compare_aux f1 f2 (sizeOf as + 1)).2 as as' bs bs' (Nat.lt_succ_self _) h1 h2

theorem _root_.Aux.eqval_inj {p : Prop} (h : Eq_val p = Eq_val True) : p := by
  injection h with h; exact of_eq_true h

theorem _root_.Aux.eqval_true {p : Prop} (h : p) : Eq_val p = Eq_val True := by
  rw [eq_true h]

theorem _root_.Aux.do_eq_list_cons_true (x y : v) (xs ys : List v) :
    do_eq_list (x :: xs) (y :: ys) = Eq_val True ↔
      do_eq x y = Eq_val True ∧ do_eq_list xs ys = Eq_val True := by
  simp only [do_eq_list]
  cases hxy : do_eq x y with
  | Eq_type_error =>
    simp only [hxy]
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | Eq_val r =>
    simp only [hxy]
    by_cases hr : r
    · rw [if_neg (not_not.mpr hr), eq_true hr]; simp
    · rw [if_pos hr]
      constructor
      · intro h; exact (Aux.eqval_inj h).elim
      · intro h; exact (hr (Aux.eqval_inj h.1)).elim

theorem _root_.Aux.do_eq_sym_aux : ∀ N : Nat,
    (∀ x y, sizeOf x < N → do_eq x y = Eq_val True → do_eq y x = Eq_val True) ∧
    (∀ xs ys, sizeOf xs < N → do_eq_list xs ys = Eq_val True → do_eq_list ys xs = Eq_val True) := by
  intro N
  induction N with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    constructor
    · intro x y hs h
      cases x <;> cases y <;> simp only [do_eq] at h ⊢ <;> try (cases h; done)
      case Litv.Litv l1 l2 =>
        split at h
        · rename_i hc; have := Aux.eqval_inj h; subst this; rw [if_pos hc]; exact h
        · cases h
      case Loc.Loc b1 n1 b2 n2 =>
        split at h
        · rename_i hc; have := Aux.eqval_inj h; subst this; rw [if_pos ⟨hc.2, hc.1⟩]; exact h
        · cases h
      case Conv.Conv c1 l1 c2 l2 =>
        split at h
        · rename_i hc; rw [if_pos ⟨hc.1.symm, hc.2.symm⟩]
          exact ih.2 _ _ (by simp at hs; omega) h
        · split at h
          · exact (Aux.eqval_inj h).elim
          · cases h
      case Vectorv.Vectorv l1 l2 =>
        split at h
        · rename_i hc; rw [if_pos hc.symm]
          exact ih.2 _ _ (by simp at hs; omega) h
        · exact (Aux.eqval_inj h).elim
      case Env.Env =>
        have := Aux.eqval_inj h
        exact Aux.eqval_true ⟨this.1.symm, this.2.symm⟩
    · intro xs ys hs h
      rcases xs with _ | ⟨x, xs⟩ <;> rcases ys with _ | ⟨y, ys⟩ <;> simp only [do_eq_list] at h ⊢
      · exact (Aux.eqval_inj h).elim
      · exact (Aux.eqval_inj h).elim
      · cases hxy : do_eq x y with
        | Eq_type_error => simp only [hxy] at h; cases h
        | Eq_val r =>
          simp only [hxy] at h
          by_cases hr : r
          · rw [if_neg (not_not.mpr hr)] at h
            have e1 : do_eq x y = Eq_val True := by rw [hxy, eq_true hr]
            rw [ih.1 x y (by simp at hs; omega) e1]
            simp only [not_true_eq_false, if_false]
            exact ih.2 xs ys (by simp at hs; omega) h
          · rw [if_pos hr] at h; exact (Aux.eqval_inj h).elim

theorem _root_.Aux.do_eq_trans_aux : ∀ N : Nat,
    (∀ x y z, sizeOf x < N → do_eq x y = Eq_val True → do_eq y z = Eq_val True →
      do_eq x z = Eq_val True) ∧
    (∀ xs ys zs, sizeOf xs < N → do_eq_list xs ys = Eq_val True → do_eq_list ys zs = Eq_val True →
      do_eq_list xs zs = Eq_val True) := by
  intro N
  induction N with
  | zero => exact ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    constructor
    · intro x y z hs h1 h2
      cases x <;> cases y <;> simp only [do_eq] at h1 <;> try (cases h1; done)
      all_goals (cases z <;> simp only [do_eq] at h2 ⊢ <;> try (cases h2; done))
      case Litv.Litv.Litv =>
        split at h1
        · rename_i hc; have := Aux.eqval_inj h1; subst this
          split at h2
          · have := Aux.eqval_inj h2; subst this; rw [if_pos hc]; exact h2
          · cases h2
        · cases h1
      case Loc.Loc.Loc =>
        split at h1
        · rename_i hc; have := Aux.eqval_inj h1; subst this
          split at h2
          · rename_i hc2; have := Aux.eqval_inj h2; subst this; rw [if_pos ⟨hc.1, hc2.2⟩]; exact h2
          · cases h2
        · cases h1
      case Conv.Conv.Conv =>
        split at h1
        · rename_i hc
          split at h2
          · rename_i hc2; rw [if_pos ⟨hc.1.trans hc2.1, hc.2.trans hc2.2⟩]
            exact ih.2 _ _ _ (by simp at hs; omega) h1 h2
          · split at h2
            · exact (Aux.eqval_inj h2).elim
            · cases h2
        · split at h1
          · exact (Aux.eqval_inj h1).elim
          · cases h1
      case Vectorv.Vectorv.Vectorv =>
        split at h1
        · rename_i hc
          split at h2
          · rename_i hc2; rw [if_pos (hc.trans hc2)]
            exact ih.2 _ _ _ (by simp at hs; omega) h1 h2
          · exact (Aux.eqval_inj h2).elim
        · exact (Aux.eqval_inj h1).elim
      case Env.Env.Env =>
        have e1 := Aux.eqval_inj h1
        have e2 := Aux.eqval_inj h2
        exact Aux.eqval_true ⟨e1.1.trans e2.1, e1.2.trans e2.2⟩
    · intro xs ys zs hs h1 h2
      rcases xs with _ | ⟨x, xs⟩ <;> rcases ys with _ | ⟨y, ys⟩ <;>
        rcases zs with _ | ⟨z, zs⟩
      case cons.cons.cons =>
        rw [Aux.do_eq_list_cons_true] at h1 h2 ⊢
        exact ⟨ih.1 x y z (by simp at hs; omega) h1.1 h2.1,
          ih.2 xs ys zs (by simp at hs; omega) h1.2 h2.2⟩
      all_goals simp only [do_eq_list] at h1 h2 ⊢
      all_goals first | exact (Aux.eqval_inj h1).elim | exact (Aux.eqval_inj h2).elim

/- HOL4: Theorem do_eq_sym:
  (∀x y.
  do_eq x y = Eq_val T ⇒
  do_eq y x = Eq_val T) ∧
  (∀xs ys.
  do_eq_list xs ys = Eq_val T ⇒
  do_eq_list ys xs = Eq_val T) -/
theorem do_eq_sym :
    (∀ x y, do_eq x y = Eq_val True → do_eq y x = Eq_val True) ∧
    (∀ xs ys, do_eq_list xs ys = Eq_val True → do_eq_list ys xs = Eq_val True) :=
  ⟨fun x y h => (Aux.do_eq_sym_aux (sizeOf x + 1)).1 x y (Nat.lt_succ_self _) h,
   fun xs ys h => (Aux.do_eq_sym_aux (sizeOf xs + 1)).2 xs ys (Nat.lt_succ_self _) h⟩

/- HOL4: Theorem do_eq_trans:
  (∀x y z.
  do_eq x y = Eq_val T ∧
  do_eq y z = Eq_val T ⇒
  do_eq x z = Eq_val T) ∧
  (∀xs ys zs.
  do_eq_list xs ys = Eq_val T ∧
  do_eq_list ys zs = Eq_val T ⇒
  do_eq_list xs zs = Eq_val T) -/
theorem do_eq_trans :
    (∀ x y z, do_eq x y = Eq_val True ∧ do_eq y z = Eq_val True → do_eq x z = Eq_val True) ∧
    (∀ xs ys zs, do_eq_list xs ys = Eq_val True ∧ do_eq_list ys zs = Eq_val True →
      do_eq_list xs zs = Eq_val True) :=
  ⟨fun x y z h => (Aux.do_eq_trans_aux (sizeOf x + 1)).1 x y z (Nat.lt_succ_self _) h.1 h.2,
   fun xs ys zs h => (Aux.do_eq_trans_aux (sizeOf xs + 1)).2 xs ys zs (Nat.lt_succ_self _) h.1 h.2⟩

/- HOL4: Theorem simple_val_rel_do_eq:
  simple_val_rel vr ⇒
  (∀x y.
    vr x y ⇒
    do_eq x y = do_eq y y) ∧
  (∀xs ys.
    LIST_REL vr xs ys ⇒
    do_eq_list xs ys = do_eq_list ys ys) -/
theorem simple_val_rel_do_eq (vr : v → v → Prop) :
    simple_val_rel vr →
    (∀ x y, vr x y → do_eq x y = do_eq y y) ∧
    (∀ xs ys, LIST_REL vr xs ys → do_eq_list xs ys = do_eq_list ys ys) := by
  intro h
  exact ⟨fun x y hxy => Aux.form_do_eq (Aux.form_flip (Aux.form_svr h)) Aux.form_eq y x y y hxy rfl,
    fun xs ys hr => Aux.form_do_eq_list (Aux.form_flip (Aux.form_svr h)) Aux.form_eq ys xs ys ys
      (Aux.LIST_REL_flip _ _ hr) (Aux.LIST_REL_refl _ (fun _ => rfl) ys)⟩

/- HOL4: Theorem simple_val_rel_do_eq_2:
  simple_val_rel vr ⇒
  (∀x y a b.
    vr x y ∧
    vr a b ⇒
    do_eq y b = do_eq x a) ∧
  (∀xs ys as bs.
    LIST_REL vr xs ys ∧
    LIST_REL vr as bs ⇒
    do_eq_list ys bs = do_eq_list xs as) -/
theorem simple_val_rel_do_eq_2 (vr : v → v → Prop) :
    simple_val_rel vr →
    (∀ x y a b, vr x y ∧ vr a b → do_eq y b = do_eq x a) ∧
    (∀ xs ys as' bs, LIST_REL vr xs ys ∧ LIST_REL vr as' bs → do_eq_list ys bs = do_eq_list xs as') := by
  intro h
  exact ⟨fun x y a b hh => Aux.form_do_eq (Aux.form_svr h) (Aux.form_svr h) x y a b hh.1 hh.2,
    fun xs ys as' bs hh => Aux.form_do_eq_list (Aux.form_svr h) (Aux.form_svr h) xs ys as' bs hh.1 hh.2⟩

/- HOL4: Theorem vr_v_to_char_list:
  simple_val_rel vr ⇒
  ∀y x.
  vr x y ⇒
  v_to_char_list x = v_to_char_list y -/
theorem vr_v_to_char_list (vr : v → v → Prop) :
    simple_val_rel vr → ∀ y x, vr x y → v_to_char_list x = v_to_char_list y := by
  intro h; exact Aux.vr_v_to_char_list h

/- HOL4: Theorem LIST_REL_vr_vs_to_string:
  simple_val_rel vr ⇒
  ∀ys xs.
  LIST_REL vr xs ys ⇒
  vs_to_string xs = vs_to_string ys -/
theorem LIST_REL_vr_vs_to_string (vr : v → v → Prop) :
    simple_val_rel vr → ∀ ys xs, LIST_REL vr xs ys → vs_to_string xs = vs_to_string ys := by
  intro h ys
  induction ys with
  | nil => intro xs hr; cases xs with
    | nil => rfl
    | cons _ _ => exact hr.elim
  | cons b ys ih =>
    intro xs hr
    cases xs with
    | nil => exact hr.elim
    | cons a xs =>
      rw [Aux.vs_to_string_cons, Aux.vs_to_string_cons, Aux.svr_dest_Litv h hr.1, ih xs hr.2]

/- HOL4: Theorem vr_v_to_list:
  simple_val_rel vr ⇒
  ∀y x.
  vr x y ⇒
  OPTREL (LIST_REL vr) (v_to_list x) (v_to_list y) -/
theorem vr_v_to_list (vr : v → v → Prop) :
    simple_val_rel vr → ∀ y x, vr x y → OPTREL (LIST_REL vr) (v_to_list x) (v_to_list y) := by
  intro h; exact Aux.vr_v_to_list h

/- HOL4: Theorem LIST_REL_OPTREL_store_lookup:
  LIST_REL R s t ⇒
  OPTREL R
  (store_lookup n s)
  (store_lookup n t) -/
theorem LIST_REL_OPTREL_store_lookup {α β : Type} (R : store_v α → store_v β → Prop)
    (s : List (store_v α)) (t : List (store_v β)) (n : Nat) :
    LIST_REL R s t → OPTREL R (store_lookup n s) (store_lookup n t) := by
  intro hs
  have hl := Aux.PartB_LIST_REL_length _ _ _ hs
  by_cases hn : n < s.length
  · have hn' : n < t.length := hl ▸ hn
    simp only [store_lookup, LENGTH, hn, hn', if_true, OPTREL]
    rw [Aux.PartB_EL_eq n s hn, Aux.PartB_EL_eq n t hn']
    exact ((Aux.PartB_LIST_REL_iff _ _ _).1 hs).2 n hn hn'
  · have hn' : ¬ n < t.length := hl ▸ hn
    simp only [store_lookup, LENGTH, hn, hn', if_false, OPTREL]

/- HOL4: Theorem LIST_REL_store_lookup:
  LIST_REL R s t ⇒
  (store_lookup n t = NONE ⇒ store_lookup n s = NONE) ∧
  (store_lookup n t = SOME y ⇒
  ∃x. store_lookup n s = SOME x ∧ R x y) -/
theorem LIST_REL_store_lookup {α β : Type} (R : store_v α → store_v β → Prop)
    (s : List (store_v α)) (t : List (store_v β)) (n : Nat) (y : store_v β) :
    LIST_REL R s t →
    (store_lookup n t = none → store_lookup n s = none) ∧
    (store_lookup n t = some y → ∃ x, store_lookup n s = some x ∧ R x y) := by
  intro hs
  have h := LIST_REL_OPTREL_store_lookup R s t n hs
  constructor
  · intro ht; rw [ht] at h
    cases hx : store_lookup n s <;> simp_all [OPTREL]
  · intro ht; rw [ht] at h
    cases hx : store_lookup n s <;> simp_all [OPTREL]

/- HOL4: Theorem sv_rel_store_v_same_type:
  (sv_rel R) x y ∧
  (sv_rel R) w z ⇒
  (store_v_same_type x w ⇔ store_v_same_type y z) -/
theorem sv_rel_store_v_same_type {α β : Type} (R : α → β → Prop) (x w : store_v α) (y z : store_v β) :
    sv_rel R x y ∧ sv_rel R w z → (store_v_same_type x w ↔ store_v_same_type y z) := by
  intro ⟨h1, h2⟩
  cases x <;> cases y <;> simp only [sv_rel] at h1 <;> cases w <;> cases z <;>
    simp only [sv_rel] at h2 <;> (try obtain ⟨rfl, -⟩ := h1) <;> (try obtain ⟨rfl, -⟩ := h2) <;>
    simp [store_v_same_type]
  all_goals (rename_i m _ _ _ _ _; cases m <;> simp [store_v_same_type])

theorem _root_.Aux.LIST_REL_LUPDATE {α β : Type} (R : α → β → Prop) (a : α) (b : β) (hab : R a b) :
    ∀ (n : Nat) (l1 : List α) (l2 : List β), LIST_REL R l1 l2 →
      LIST_REL R (LUPDATE a n l1) (LUPDATE b n l2)
  | 0, [], [], _ => trivial
  | _ + 1, [], [], _ => trivial
  | 0, x :: l1, y :: l2, ⟨_, h⟩ => ⟨hab, h⟩
  | n + 1, x :: l1, y :: l2, ⟨h0, h⟩ => ⟨h0, Aux.LIST_REL_LUPDATE R a b hab n l1 l2 h⟩
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

theorem _root_.Aux.store_assign_rel {α β : Type} (R : α → β → Prop) (s : List (store_v α))
    (t : List (store_v β)) (x : store_v α) (y : store_v β) (n : Nat)
    (hs : LIST_REL (sv_rel R) s t) (hxy : sv_rel R x y) :
    (store_assign n x s = none ↔ store_assign n y t = none) ∧
    (∀ s1, store_assign n x s = some s1 → ∃ t1, store_assign n y t = some t1 ∧ LIST_REL (sv_rel R) s1 t1) ∧
    (∀ t1, store_assign n y t = some t1 → ∃ s1, store_assign n x s = some s1 ∧ LIST_REL (sv_rel R) s1 t1) := by
  have hl := Aux.PartB_LIST_REL_length _ _ _ hs
  by_cases hn : n < s.length
  · have hn' : n < t.length := hl ▸ hn
    have hel : sv_rel R (EL n s) (EL n t) := by
      rw [Aux.PartB_EL_eq n s hn, Aux.PartB_EL_eq n t hn']
      exact ((Aux.PartB_LIST_REL_iff _ _ _).1 hs).2 n hn hn'
    have hst := sv_rel_store_v_same_type R _ _ _ _ ⟨hel, hxy⟩
    have hLU := Aux.LIST_REL_LUPDATE (sv_rel R) x y hxy n s t hs
    by_cases h : store_v_same_type (EL n s) x
    · have h' := hst.1 h
      simp only [store_assign, LENGTH, hn, hn', h, h', and_self, if_true, reduceCtorEq, iff_self,
        Option.some.injEq, true_and]
      refine ⟨fun s1 hs1 => ?_, fun t1 ht1 => ?_⟩
      · subst hs1; exact ⟨_, rfl, hLU⟩
      · subst ht1; exact ⟨_, rfl, hLU⟩
    · have h' : ¬ store_v_same_type (EL n t) y := fun h2 => h (hst.2 h2)
      simp [store_assign, h, h']
  · have hn' : ¬ n < t.length := hl ▸ hn
    simp [store_assign, hn, hn']

/- HOL4: Theorem LIST_REL_store_assign_NONE:
  LIST_REL (sv_rel R) s t ∧
  sv_rel R z w ∧
  store_assign n w t = NONE ⇒
  store_assign n z s = NONE -/
theorem LIST_REL_store_assign_NONE {α β : Type} (R : α → β → Prop) (s : List (store_v α))
    (t : List (store_v β)) (z : store_v α) (w : store_v β) (n : Nat) :
    LIST_REL (sv_rel R) s t ∧ sv_rel R z w ∧ store_assign n w t = none → store_assign n z s = none := by
  intro ⟨h1, h2, h3⟩
  exact (Aux.store_assign_rel R s t z w n h1 h2).1.2 h3

/- HOL4: Theorem LIST_REL_store_assign_SOME:
  LIST_REL (sv_rel R) s t ∧
  sv_rel R z w ∧
  store_assign n w t = SOME y ⇒
  ∃x. store_assign n z s = SOME x ∧ LIST_REL (sv_rel R) x y -/
theorem LIST_REL_store_assign_SOME {α β : Type} (R : α → β → Prop) (s : List (store_v α))
    (t : List (store_v β)) (z : store_v α) (w : store_v β) (n : Nat) (y : List (store_v β)) :
    LIST_REL (sv_rel R) s t ∧ sv_rel R z w ∧ store_assign n w t = some y →
    ∃ x, store_assign n z s = some x ∧ LIST_REL (sv_rel R) x y := by
  intro ⟨h1, h2, h3⟩
  exact (Aux.store_assign_rel R s t z w n h1 h2).2.2 y h3

/- HOL4: Theorem store_assign_sv_rel:
  LIST_REL (sv_rel R) sa sb ∧ sv_rel R z w ⇒
  (store_assign n z sa = NONE ⇔ store_assign n w sb = NONE) ∧
  (∀sb2. store_assign n w sb = SOME sb2 ⇒
     ∃sa2. store_assign n z sa = SOME sa2 ∧ LIST_REL (sv_rel R) sa2 sb2) -/
theorem store_assign_sv_rel {α β : Type} (R : α → β → Prop) (sa : List (store_v α))
    (sb : List (store_v β)) (z : store_v α) (w : store_v β) (n : Nat) :
    LIST_REL (sv_rel R) sa sb ∧ sv_rel R z w →
    (store_assign n z sa = none ↔ store_assign n w sb = none) ∧
    ∀ sb2, store_assign n w sb = some sb2 →
      ∃ sa2, store_assign n z sa = some sa2 ∧ LIST_REL (sv_rel R) sa2 sb2 := by
  intro ⟨h1, h2⟩
  have := Aux.store_assign_rel R sa sb z w n h1 h2
  exact ⟨this.1, this.2.2⟩

/- HOL4: Theorem store_assign_NONE_Refv:
  LIST_REL (sv_rel R) sa sb ∧ R x y ∧ store_assign n (Refv y) sb = NONE ⇒
  store_assign n (Refv x) sa = NONE -/
theorem store_assign_NONE_Refv {α β : Type} (R : α → β → Prop) (sa : List (store_v α))
    (sb : List (store_v β)) (x : α) (y : β) (n : Nat) :
    LIST_REL (sv_rel R) sa sb ∧ R x y ∧ store_assign n (Refv y) sb = none →
    store_assign n (Refv x) sa = none := by
  intro ⟨h1, h2, h3⟩
  exact (Aux.store_assign_rel R sa sb (Refv x) (Refv y) n h1 h2).1.2 h3

/- HOL4: Theorem store_assign_NONE_W8:
  LIST_REL (sv_rel R) sa sb ∧ store_assign n (W8array w) sb = NONE ⇒
  store_assign n (W8array w) sa = NONE -/
theorem store_assign_NONE_W8 {α β : Type} (R : α → β → Prop) (sa : List (store_v α))
    (sb : List (store_v β)) (w : List word8) (n : Nat) :
    LIST_REL (sv_rel R) sa sb ∧ store_assign n (W8array w) sb = none →
    store_assign n (W8array w) sa = none := by
  intro ⟨h1, h3⟩
  exact (Aux.store_assign_rel R sa sb (W8array w) (W8array w) n h1 (by simp [sv_rel])).1.2 h3

/- HOL4: Theorem store_assign_NONE_Varray:
  LIST_REL (sv_rel R) sa sb ∧ LIST_REL R xs ys ∧
  store_assign n (Varray ys) sb = NONE ⇒
  store_assign n (Varray xs) sa = NONE -/
theorem store_assign_NONE_Varray {α β : Type} (R : α → β → Prop) (sa : List (store_v α))
    (sb : List (store_v β)) (xs : List α) (ys : List β) (n : Nat) :
    LIST_REL (sv_rel R) sa sb ∧ LIST_REL R xs ys ∧ store_assign n (Varray ys) sb = none →
    store_assign n (Varray xs) sa = none := by
  intro ⟨h1, h2, h3⟩
  exact (Aux.store_assign_rel R sa sb (Varray xs) (Varray ys) n h1 h2).1.2 h3

/- HOL4: Theorem store_assign_Thunk_NONE:
  LIST_REL (sv_rel R) sa sb ∧ R v w ⇒
  (store_assign n (Thunk m v) sa = NONE ⇔ store_assign n (Thunk m w) sb = NONE) -/
theorem store_assign_Thunk_NONE {α β : Type} (R : α → β → Prop) (sa : List (store_v α))
    (sb : List (store_v β)) (x : α) (w : β) (n : Nat) (m : thunk_mode) :
    LIST_REL (sv_rel R) sa sb ∧ R x w →
    (store_assign n (.Thunk m x) sa = none ↔ store_assign n (.Thunk m w) sb = none) := by
  intro ⟨h1, h2⟩
  exact (Aux.store_assign_rel R sa sb (.Thunk m x) (.Thunk m w) n h1 ⟨rfl, h2⟩).1

/- HOL4: Theorem store_assign_Thunk_SOME:
  LIST_REL (sv_rel R) sa sb ∧ R v w ∧ store_assign n (Thunk m w) sb = SOME sb2 ⇒
  ∃sa2. store_assign n (Thunk m v) sa = SOME sa2 ∧ LIST_REL (sv_rel R) sa2 sb2 -/
theorem store_assign_Thunk_SOME {α β : Type} (R : α → β → Prop) (sa : List (store_v α))
    (sb : List (store_v β)) (x : α) (w : β) (n : Nat) (m : thunk_mode) (sb2 : List (store_v β)) :
    LIST_REL (sv_rel R) sa sb ∧ R x w ∧ store_assign n (.Thunk m w) sb = some sb2 →
    ∃ sa2, store_assign n (.Thunk m x) sa = some sa2 ∧ LIST_REL (sv_rel R) sa2 sb2 := by
  intro ⟨h1, h2, h3⟩
  exact (Aux.store_assign_rel R sa sb (.Thunk m x) (.Thunk m w) n h1 ⟨rfl, h2⟩).2.2 sb2 h3

/- HOL4: Theorem simple_val_rel_cases:
  simple_val_rel vr ⇒
  (∀x l. vr x (Litv l) ⇔ x = Litv l) ∧
  (∀x b n. vr x (Loc b n) ⇔ x = Loc b n) ∧
  (∀x stmp ys. vr x (Conv stmp ys) ⇔ ∃xs. x = Conv stmp xs ∧ LIST_REL vr xs ys) ∧
  (∀x ys. vr x (Vectorv ys) ⇔ ∃xs. x = Vectorv xs ∧ LIST_REL vr xs ys) ∧
  (∀x e n b. vr x (Closure e n b) ⇔ is_clos x) ∧
  (∀x e f n. vr x (Recclosure e f n) ⇔ is_clos x) ∧
  (∀x e id. vr x (Env e id) ⇔ ∃envx. x = Env envx id) -/
theorem simple_val_rel_cases (vr : v → v → Prop) :
    simple_val_rel vr →
    (∀ x l, vr x (Litv l) ↔ x = Litv l) ∧
    (∀ x b n, vr x (Loc b n) ↔ x = Loc b n) ∧
    (∀ x stmp ys, vr x (Conv stmp ys) ↔ ∃ xs, x = Conv stmp xs ∧ LIST_REL vr xs ys) ∧
    (∀ x ys, vr x (Vectorv ys) ↔ ∃ xs, x = Vectorv xs ∧ LIST_REL vr xs ys) ∧
    (∀ x e n b, vr x (Closure e n b) ↔ is_clos x) ∧
    (∀ x e f n, vr x (Recclosure e f n) ↔ is_clos x) ∧
    ∀ x e i, vr x (Env e i) ↔ ∃ envx, x = Env envx i := by
  intro h
  exact ⟨fun x l => h x _, fun x b n => h x _, fun x stmp ys => h x _, fun x ys => h x _,
    fun x e n b => h x _, fun x e f n => h x _, fun x e i => h x _⟩

/- HOL4: Theorem simple_val_rel_check_type:
  simple_val_rel vr ∧ vr x y ∧ check_type ty y ⇒ x = y -/
theorem simple_val_rel_check_type (vr : v → v → Prop) (x y : v) (ty : prim_type) :
    simple_val_rel vr ∧ vr x y ∧ check_type ty y → x = y := by
  intro ⟨h, hxy, hc⟩
  exact Aux.svr_check_type h hxy hc

/- HOL4: Theorem simple_val_rel_check_type_iff:
  simple_val_rel vr ∧ vr x y ⇒ (check_type ty x ⇔ check_type ty y) -/
theorem simple_val_rel_check_type_iff (vr : v → v → Prop) (x y : v) (ty : prim_type) :
    simple_val_rel vr ∧ vr x y → (check_type ty x ↔ check_type ty y) := by
  intro ⟨h, hxy⟩
  constructor
  · intro hc; rw [Aux.svr_check_type_left h hxy hc]; exact hc
  · intro hc; rw [Aux.svr_check_type h hxy hc]; exact hc

/- HOL4: Theorem simple_val_rel_Boolv:
  simple_val_rel vr ∧ vr x y ⇒ (x = Boolv b ⇔ y = Boolv b) -/
theorem simple_val_rel_Boolv (vr : v → v → Prop) (x y : v) (b : Prop) :
    simple_val_rel vr ∧ vr x y → (x = Boolv b ↔ y = Boolv b) := by
  intro ⟨h, hxy⟩
  constructor
  · rintro rfl; exact Aux.svr_Boolv_left h hxy
  · rintro rfl; exact Aux.svr_Boolv h hxy

/- HOL4: Theorem simple_val_rel_check_type_split:
  simple_val_rel vr ∧ vr x y ⇒ x = y ∨ (¬check_type ty x ∧ ¬check_type ty y) -/
theorem simple_val_rel_check_type_split (vr : v → v → Prop) (x y : v) (ty : prim_type) :
    simple_val_rel vr ∧ vr x y → x = y ∨ (¬check_type ty x ∧ ¬check_type ty y) := by
  intro ⟨h, hxy⟩
  by_cases hy : check_type ty y
  · exact Or.inl (Aux.svr_check_type h hxy hy)
  · by_cases hx : check_type ty x
    · exact Or.inl (Aux.svr_check_type_left h hxy hx).symm
    · exact Or.inr ⟨hx, hy⟩

/- HOL4: Theorem LIST_REL_check_type:
  simple_val_rel vr ⇒
  ∀xs ys. LIST_REL vr xs ys ∧ EVERY (check_type ty) ys ⇒ xs = ys -/
theorem LIST_REL_check_type (vr : v → v → Prop) (ty : prim_type) :
    simple_val_rel vr → ∀ xs ys, LIST_REL vr xs ys ∧ EVERY (check_type ty) ys → xs = ys := by
  intro h xs
  induction xs with
  | nil => intro ys ⟨hr, _⟩; cases ys with
    | nil => rfl
    | cons _ _ => exact hr.elim
  | cons a xs ih =>
    intro ys ⟨hr, he⟩
    cases ys with
    | nil => exact hr.elim
    | cons b ys =>
      rw [Aux.svr_check_type h hr.1 he.1, ih ys ⟨hr.2, he.2⟩]

/- HOL4: Theorem LIST_REL_EVERY_check_type:
  simple_val_rel vr ⇒
  ∀xs ys. LIST_REL vr xs ys ⇒
    (EVERY (check_type ty) xs ⇔ EVERY (check_type ty) ys) -/
theorem LIST_REL_EVERY_check_type (vr : v → v → Prop) (ty : prim_type) :
    simple_val_rel vr →
    ∀ xs ys, LIST_REL vr xs ys → (EVERY (check_type ty) xs ↔ EVERY (check_type ty) ys) := by
  intro h xs
  induction xs with
  | nil => intro ys hr; cases ys with
    | nil => exact Iff.rfl
    | cons _ _ => exact hr.elim
  | cons a xs ih =>
    intro ys hr
    cases ys with
    | nil => exact hr.elim
    | cons b ys =>
      simp only [EVERY]
      rw [simple_val_rel_check_type_iff vr a b ty ⟨h, hr.1⟩, ih ys hr.2]

/- HOL4: Theorem simple_val_rel_dest_Litv:
  simple_val_rel vr ∧ vr x y ⇒ dest_Litv x = dest_Litv y -/
theorem simple_val_rel_dest_Litv (vr : v → v → Prop) (x y : v) :
    simple_val_rel vr ∧ vr x y → dest_Litv x = dest_Litv y := by
  intro ⟨h, hxy⟩
  have := (h x y).1 hxy
  cases y with
  | Conv _ _ => obtain ⟨_, rfl, _⟩ := this; rfl
  | Vectorv _ => obtain ⟨_, rfl, _⟩ := this; rfl
  | Closure _ _ _ => cases x <;> simp [is_clos] at this <;> rfl
  | Recclosure _ _ _ => cases x <;> simp [is_clos] at this <;> rfl
  | Env _ _ => obtain ⟨_, rfl⟩ := this; rfl
  | Litv _ => rw [this]
  | Loc _ _ => rw [this]

/- HOL4: Theorem simple_val_rel_do_test:
  simple_val_rel vr ∧ vr x y ∧ vr a b ⇒
  do_test tst ty y b = do_test tst ty x a -/
theorem simple_val_rel_do_test (vr : v → v → Prop) (x y a b : v) (tst : test) (ty : prim_type) :
    simple_val_rel vr ∧ vr x y ∧ vr a b → do_test tst ty y b = do_test tst ty x a := by
  intro ⟨h, hxy, hab⟩
  cases tst with
  | Equal =>
    simp only [do_test]
    by_cases c : check_type ty y ∧ check_type ty b
    · rw [Aux.svr_check_type h hxy c.1, Aux.svr_check_type h hab c.2]
    · have c' : ¬ (check_type ty x ∧ check_type ty a) := by
        rw [simple_val_rel_check_type_iff vr x y ty ⟨h, hxy⟩,
          simple_val_rel_check_type_iff vr a b ty ⟨h, hab⟩]; exact c
      rw [if_neg c, if_neg c']
  | Compare cmp =>
    simp only [do_test]
    rw [simple_val_rel_dest_Litv vr x y ⟨h, hxy⟩, simple_val_rel_dest_Litv vr a b ⟨h, hab⟩]
  | AltCompare cmp =>
    simp only [do_test]
    rw [simple_val_rel_dest_Litv vr x y ⟨h, hxy⟩, simple_val_rel_dest_Litv vr a b ⟨h, hab⟩]

/- HOL4: Theorem vr_v_to_list_NONE:
  simple_val_rel vr ∧ vr x y ∧ v_to_list y = NONE ⇒ v_to_list x = NONE -/
theorem vr_v_to_list_NONE (vr : v → v → Prop) (x y : v) :
    simple_val_rel vr ∧ vr x y ∧ v_to_list y = none → v_to_list x = none := by
  intro ⟨h, hxy, hn⟩
  have := Aux.vr_v_to_list h y x hxy
  rw [hn] at this
  cases hx : v_to_list x <;> simp_all [OPTREL]

/- HOL4: Theorem vr_v_to_list_SOME:
  simple_val_rel vr ∧ vr x y ∧ v_to_list y = SOME l ⇒
  ∃xl. v_to_list x = SOME xl ∧ LIST_REL vr xl l -/
theorem vr_v_to_list_SOME (vr : v → v → Prop) (x y : v) (l : List v) :
    simple_val_rel vr ∧ vr x y ∧ v_to_list y = some l → ∃ xl, v_to_list x = some xl ∧ LIST_REL vr xl l := by
  intro ⟨h, hxy, hn⟩
  have := Aux.vr_v_to_list h y x hxy
  rw [hn] at this
  cases hx : v_to_list x <;> simp_all [OPTREL]

theorem _root_.Aux.svr_loc_left {vr : v → v → Prop} (h : simple_val_rel vr) {y : v} {b : Prop} {n : Nat}
    (hxy : vr (Loc b n) y) : y = Loc b n := by
  have := (h _ y).1 hxy
  cases y with
  | Closure _ _ _ => simp [is_clos] at this
  | Recclosure _ _ _ => simp [is_clos] at this
  | _ => simp_all

theorem _root_.Aux.svr_dest_thunk {vr : v → v → Prop} (h : simple_val_rel vr) {s t : List (store_v v)}
    (hs : LIST_REL (sv_rel vr) s t) {x w : v} (hxw : vr x w) :
    (dest_thunk [x] s = NotThunk ↔ dest_thunk [w] t = NotThunk) := by
  have := (h x w).1 hxw
  cases w with
  | Loc b n =>
    subst this
    simp only [dest_thunk]
    have ho := LIST_REL_OPTREL_store_lookup _ s t n hs
    generalize store_lookup n s = p at ho ⊢
    generalize store_lookup n t = q at ho ⊢
    cases p <;> cases q <;> simp only [OPTREL] at ho
    · exact Iff.rfl
    · rename_i a c
      cases a <;> cases c <;> simp only [sv_rel] at ho <;> (try simp)
      all_goals (obtain ⟨rfl, -⟩ := ho; rename_i m _ _; cases m <;> simp <;> by_cases hb : b <;> simp [hb])
  | Conv _ _ => obtain ⟨_, rfl, _⟩ := this; simp [dest_thunk]
  | Vectorv _ => obtain ⟨_, rfl, _⟩ := this; simp [dest_thunk]
  | Closure _ _ _ => cases x <;> simp [is_clos] at this <;> simp [dest_thunk]
  | Recclosure _ _ _ => cases x <;> simp [is_clos] at this <;> simp [dest_thunk]
  | Env _ _ => obtain ⟨_, rfl⟩ := this; simp [dest_thunk]
  | Litv _ => subst this; simp [dest_thunk]

/- HOL4: Theorem simple_val_rel_bad_thunk_update:
  simple_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ vr v w ⇒
  (bad_thunk_update m v s ⇔ bad_thunk_update m w t) -/
theorem simple_val_rel_bad_thunk_update (vr : v → v → Prop) (s t : List (store_v v)) (x w : v)
    (m : thunk_mode) :
    simple_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ vr x w → (bad_thunk_update m x s ↔ bad_thunk_update m w t) := by
  intro ⟨h, hs, hxw⟩
  simp only [bad_thunk_update, ne_eq, Aux.svr_dest_thunk h hs hxw]

theorem _root_.Aux.svr_thunk_op {φ ε ε' : Type} (vr : v → v → Prop) (sa sb : List (store_v v))
    (xs ys : List v) (ffi0 : ffi_state φ) (th_op : ast.thunk_op) :
    simple_val_rel vr ∧ LIST_REL (sv_rel vr) sa sb ∧ LIST_REL vr xs ys →
    (semanticPrimitives.thunk_op (sb, ffi0) th_op ys = (none : Option (_ × result v ε)) →
      semanticPrimitives.thunk_op (sa, ffi0) th_op xs = (none : Option (_ × result v ε'))) ∧
    ∀ (R : ε' → ε → Prop) sb2 ffi2 (rb : result v ε),
      semanticPrimitives.thunk_op (sb, ffi0) th_op ys = some ((sb2, ffi2), rb) →
      ∃ (sa2 : List (store_v v)) (ra : result v ε'), semanticPrimitives.thunk_op (sa, ffi0) th_op xs = some ((sa2, ffi2), ra) ∧
        LIST_REL (sv_rel vr) sa2 sb2 ∧ result_rel vr R ra rb := by
  intro ⟨h, hs, hr⟩
  cases th_op with
  | AllocThunk m =>
    rcases ys with _ | ⟨y, _ | ⟨y2, ys⟩⟩ <;> rcases xs with _ | ⟨x, _ | ⟨x2, xs⟩⟩ <;>
      simp only [LIST_REL, and_false, false_and] at hr
    · simp [semanticPrimitives.thunk_op]
    · have hb := simple_val_rel_bad_thunk_update vr sa sb x y m ⟨h, hs, hr.1⟩
      by_cases c : bad_thunk_update m y sb
      · simp [semanticPrimitives.thunk_op, c, hb.2 c]
      · have c' : ¬ bad_thunk_update m x sa := fun hc => c (hb.1 hc)
        simp only [semanticPrimitives.thunk_op, if_neg c, if_neg c', store_alloc]
        refine ⟨by simp, ?_⟩
        intro R sb2 ffi2 rb hh
        simp only [Option.some.injEq, Prod.mk.injEq] at hh
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
        refine ⟨_, _, rfl, Aux.LIST_REL_append _ _ _ _ _ hs ⟨⟨rfl, hr.1⟩, trivial⟩, ?_⟩
        simp only [result_rel, LENGTH, Aux.PartB_LIST_REL_length _ _ _ hs]
        exact (h (Loc False _) (Loc False _)).2 rfl
    · simp [semanticPrimitives.thunk_op]
  | UpdateThunk m =>
    rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, ys⟩⟩⟩ <;>
      rcases xs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, xs⟩⟩⟩ <;>
      simp only [LIST_REL, and_false, false_and] at hr
    · simp [semanticPrimitives.thunk_op]
    · simp [semanticPrimitives.thunk_op]
    · obtain ⟨h1, h2, -⟩ := hr
      by_cases c : ∃ b n, y1 = Loc b n
      · obtain ⟨b, n, rfl⟩ := c
        rw [(h x1 _).1 h1]
        by_cases hb0 : b
        · simp [semanticPrimitives.thunk_op, hb0]
        · have hb := simple_val_rel_bad_thunk_update vr sa sb x2 y2 m ⟨h, hs, h2⟩
          by_cases c2 : bad_thunk_update m y2 sb
          · simp [semanticPrimitives.thunk_op, hb0, c2, hb.2 c2]
          · have c2' : ¬ bad_thunk_update m x2 sa := fun hc => c2 (hb.1 hc)
            simp only [semanticPrimitives.thunk_op, if_neg hb0, if_neg c2, if_neg c2']
            have ha := Aux.store_assign_rel vr sa sb (.Thunk m x2) (.Thunk m y2) n hs ⟨rfl, h2⟩
            constructor
            · intro hn
              cases hq : store_assign n (.Thunk m y2) sb with
              | none => rw [ha.1.2 hq]
              | some q => rw [hq] at hn; simp at hn
            · intro R sb2 ffi2 rb hh
              cases hq : store_assign n (.Thunk m y2) sb with
              | none => rw [hq] at hh; simp at hh
              | some q =>
                rw [hq] at hh
                simp only [Option.some.injEq, Prod.mk.injEq] at hh
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
                obtain ⟨s1, hs1, hrel⟩ := ha.2.2 q hq
                rw [hs1]
                exact ⟨_, _, rfl, hrel, (h (Conv none []) (Conv none [])).2 ⟨[], rfl, trivial⟩⟩
      · have c' : ¬ ∃ b n, x1 = Loc b n := by
          rintro ⟨b, n, rfl⟩; exact c ⟨b, n, Aux.svr_loc_left h h1⟩
        have e1 : (semanticPrimitives.thunk_op (sa, ffi0) (UpdateThunk m) [x1, x2] :
            Option (_ × result v ε')) = none := by
          cases x1 with
          | Loc b n => exact absurd ⟨b, n, rfl⟩ c'
          | _ => simp [semanticPrimitives.thunk_op]
        have e2 : (semanticPrimitives.thunk_op (sb, ffi0) (UpdateThunk m) [y1, y2] :
            Option (_ × result v ε)) = none := by
          cases y1 with
          | Loc b n => exact absurd ⟨b, n, rfl⟩ c
          | _ => simp [semanticPrimitives.thunk_op]
        simp [e1, e2]
    · simp [semanticPrimitives.thunk_op]
  | ForceThunk => simp [semanticPrimitives.thunk_op]

/- HOL4: Theorem simple_val_rel_thunk_op:
  simple_val_rel vr ∧ LIST_REL (sv_rel vr) sa sb ∧ LIST_REL vr xs ys ⇒
  (thunk_op (sb,ffi) th_op ys =
     (NONE:((v store_v list # 'ffi ffi_state) # (v,v) result) option) ⇒
   thunk_op (sa,ffi) th_op xs = NONE) ∧
  (∀sb2 ffi2 rb. thunk_op (sb,ffi) th_op ys = SOME ((sb2,ffi2),rb) ⇒
     ∃sa2 ra. thunk_op (sa,ffi) th_op xs = SOME ((sa2,ffi2),ra) ∧
              LIST_REL (sv_rel vr) sa2 sb2 ∧ result_rel vr vr ra rb)
  Lean: HOL4's second `NONE` is at an arbitrary result error type 'a (here `ε`); the first is
  at `(v,v) result`. -/
theorem simple_val_rel_thunk_op {φ ε : Type} (vr : v → v → Prop) (sa sb : List (store_v v)) (xs ys : List v)
    (ffi0 : ffi_state φ) (th_op : ast.thunk_op) :
    simple_val_rel vr ∧ LIST_REL (sv_rel vr) sa sb ∧ LIST_REL vr xs ys →
    (semanticPrimitives.thunk_op (sb, ffi0) th_op ys = (none : Option (_ × result v v)) →
      semanticPrimitives.thunk_op (sa, ffi0) th_op xs = (none : Option (_ × result v ε))) ∧
    ∀ sb2 ffi2 rb, semanticPrimitives.thunk_op (sb, ffi0) th_op ys = some ((sb2, ffi2), rb) →
      ∃ sa2 ra, semanticPrimitives.thunk_op (sa, ffi0) th_op xs = some ((sa2, ffi2), ra) ∧
        LIST_REL (sv_rel vr) sa2 sb2 ∧ result_rel vr vr ra rb := by
  intro H
  exact ⟨(Aux.svr_thunk_op (ε := v) (ε' := ε) vr sa sb xs ys ffi0 th_op H).1,
    (Aux.svr_thunk_op (ε := v) (ε' := v) vr sa sb xs ys ffi0 th_op H).2 vr⟩

/- HOL4: Theorem simple_val_rel_thunk_op_NONE = (derived from simple_val_rel_thunk_op);
  stored statement:
  ⊢ simple_val_rel vr ∧ LIST_REL (sv_rel vr) sa sb ∧ LIST_REL vr xs ys ⇒
    thunk_op (sb,ffi) th_op ys = NONE ⇒
    thunk_op (sa,ffi) th_op xs = NONE
  Lean: the second `NONE` is at the arbitrary error type 'a (here `ε`), the first at `(v,v) result`
  (see simple_val_rel_thunk_op). -/
theorem simple_val_rel_thunk_op_NONE {φ ε : Type} (vr : v → v → Prop) (sa sb : List (store_v v))
    (xs ys : List v) (ffi0 : ffi_state φ) (th_op : ast.thunk_op) :
    simple_val_rel vr ∧ LIST_REL (sv_rel vr) sa sb ∧ LIST_REL vr xs ys →
    semanticPrimitives.thunk_op (sb, ffi0) th_op ys = (none : Option (_ × result v v)) →
    semanticPrimitives.thunk_op (sa, ffi0) th_op xs = (none : Option (_ × result v ε)) := by
  intro H
  exact (Aux.svr_thunk_op (ε := v) (ε' := ε) vr sa sb xs ys ffi0 th_op H).1

/- HOL4: Theorem simple_val_rel_thunk_op_SOME = (derived from simple_val_rel_thunk_op);
  stored statement:
  ⊢ simple_val_rel vr ∧ LIST_REL (sv_rel vr) sa sb ∧ LIST_REL vr xs ys ⇒
    ∀sb2 ffi2 rb.
      thunk_op (sb,ffi) th_op ys = SOME ((sb2,ffi2),rb) ⇒
      ∃sa2 ra. thunk_op (sa,ffi) th_op xs = SOME ((sa2,ffi2),ra) ∧ LIST_REL (sv_rel vr) sa2 sb2 ∧ result_rel vr vr ra rb -/
theorem simple_val_rel_thunk_op_SOME {φ : Type} (vr : v → v → Prop) (sa sb : List (store_v v))
    (xs ys : List v) (ffi0 : ffi_state φ) (th_op : ast.thunk_op) :
    simple_val_rel vr ∧ LIST_REL (sv_rel vr) sa sb ∧ LIST_REL vr xs ys →
    ∀ sb2 ffi2 rb, semanticPrimitives.thunk_op (sb, ffi0) th_op ys = some ((sb2, ffi2), rb) →
      ∃ sa2 ra, semanticPrimitives.thunk_op (sa, ffi0) th_op xs = some ((sa2, ffi2), ra) ∧
        LIST_REL (sv_rel vr) sa2 sb2 ∧ result_rel vr vr ra rb := by
  intro H
  exact (Aux.svr_thunk_op (ε := v) (ε' := v) vr sa sb xs ys ffi0 th_op H).2 vr

/- HOL4: Theorem simple_val_rel_index_witness_length:
  simple_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ vr v w ⇒
  index_witness_length s v = index_witness_length t w -/
theorem simple_val_rel_index_witness_length (vr : v → v → Prop) (s t : List (store_v v)) (x w : v) :
    simple_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ vr x w →
    index_witness_length s x = index_witness_length t w := by
  intro ⟨h, hs, hxw⟩
  have := (h x w).1 hxw
  cases w with
  | Vectorv ys =>
    obtain ⟨xs, rfl, hr⟩ := this
    simp [index_witness_length, Aux.PartB_LIST_REL_length _ _ _ hr]
  | Litv l => subst this; cases l <;> rfl
  | Loc b n =>
    subst this
    simp only [index_witness_length]
    have ho := LIST_REL_OPTREL_store_lookup _ s t n hs
    generalize store_lookup n s = p at ho ⊢
    generalize store_lookup n t = q at ho ⊢
    cases p <;> cases q <;> simp only [OPTREL] at ho
    · rfl
    · rename_i a c
      cases a <;> cases c <;> simp only [sv_rel] at ho <;> (try rfl)
      · subst ho; rfl
      · simp [Aux.PartB_LIST_REL_length _ _ _ ho]
  | Conv _ _ => obtain ⟨_, rfl, _⟩ := this; rfl
  | Closure _ _ _ => cases x <;> simp [is_clos] at this <;> rfl
  | Recclosure _ _ _ => cases x <;> simp [is_clos] at this <;> rfl
  | Env _ _ => obtain ⟨_, rfl⟩ := this; rfl

/- HOL4: Theorem simple_val_rel_unsafe_index_bound:
  simple_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ LIST_REL vr xs ys ⇒
  unsafe_index_bound s xs = unsafe_index_bound t ys -/
theorem simple_val_rel_unsafe_index_bound (vr : v → v → Prop) (s t : List (store_v v)) (xs ys : List v) :
    simple_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ LIST_REL vr xs ys →
    unsafe_index_bound s xs = unsafe_index_bound t ys := by
  intro ⟨h, hs, hr⟩
  rcases ys with _ | ⟨y, _ | ⟨y2, ys⟩⟩ <;> rcases xs with _ | ⟨x, _ | ⟨x2, xs⟩⟩ <;>
    simp only [LIST_REL, and_false, false_and] at hr
  · rfl
  · simp only [unsafe_index_bound]
    rw [simple_val_rel_index_witness_length vr s t x y ⟨h, hs, hr.1⟩]
  · rfl

theorem _root_.Aux.unsafe_index_none {α : Type} (a : arith) (tst : test) (s : List (store_v α))
    (x1 x2 : v) (w : List v)
    (hn : (¬ ∃ i, x1 = Litv (IntLit i)) ∨ (¬ ∃ j, x2 = Litv (IntLit j))) :
    do_unsafe_index_arith s a (x1 :: x2 :: w) = none ∧ do_unsafe_index_test s tst (x1 :: x2 :: w) = none := by
  constructor
  · simp only [do_unsafe_index_arith]
    split
    · rename_i i1 i2 ws heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      simp at hn
    · rfl
  · simp only [do_unsafe_index_test]
    split
    · rename_i i1 i2 ws heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      simp at hn
    · rfl

/- HOL4: Theorem simple_val_rel_unsafe_index_ops:
  simple_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ LIST_REL vr xs ys ⇒
  do_unsafe_index_arith s arith xs = do_unsafe_index_arith t arith ys ∧
  do_unsafe_index_test s test xs = do_unsafe_index_test t test ys
  Lean: the variables `arith`, `test` are `a`, `tst` (type names). -/
theorem simple_val_rel_unsafe_index_ops (vr : v → v → Prop) (s t : List (store_v v)) (xs ys : List v)
    (a : arith) (tst : test) :
    simple_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ LIST_REL vr xs ys →
    do_unsafe_index_arith s a xs = do_unsafe_index_arith t a ys ∧
    do_unsafe_index_test s tst xs = do_unsafe_index_test t tst ys := by
  intro ⟨h, hs, hr⟩
  rcases ys with _ | ⟨y1, _ | ⟨y2, ws⟩⟩ <;> rcases xs with _ | ⟨x1, _ | ⟨x2, wx⟩⟩ <;>
    simp only [LIST_REL, and_false, false_and] at hr
  · exact ⟨rfl, rfl⟩
  · constructor
    · simp only [do_unsafe_index_arith]
    · simp only [do_unsafe_index_test]
  · obtain ⟨h1, h2, hw⟩ := hr
    have hb := simple_val_rel_unsafe_index_bound vr s t wx ws ⟨h, hs, hw⟩
    by_cases c : (∃ i, y1 = Litv (IntLit i)) ∧ (∃ j, y2 = Litv (IntLit j))
    · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := c
      rw [(h x1 _).1 h1, (h x2 _).1 h2]
      constructor <;> simp only [do_unsafe_index_arith, do_unsafe_index_test, hb]
    · have c' : (¬ ∃ i, x1 = Litv (IntLit i)) ∨ (¬ ∃ j, x2 = Litv (IntLit j)) := by
        by_cases d1 : ∃ i, x1 = Litv (IntLit i)
        · right
          rintro ⟨j, rfl⟩
          obtain ⟨i, rfl⟩ := d1
          exact c ⟨⟨i, Aux.svr_lit_left h h1⟩, ⟨j, Aux.svr_lit_left h h2⟩⟩
        · exact Or.inl d1
      have c'' : (¬ ∃ i, y1 = Litv (IntLit i)) ∨ (¬ ∃ j, y2 = Litv (IntLit j)) := by
        by_cases d1 : ∃ i, y1 = Litv (IntLit i)
        · exact Or.inr fun d2 => c ⟨d1, d2⟩
        · exact Or.inl d1
      obtain ⟨e1, e2⟩ := Aux.unsafe_index_none a tst s x1 x2 wx c'
      obtain ⟨e3, e4⟩ := Aux.unsafe_index_none a tst t y1 y2 ws c''
      rw [e1, e2, e3, e4]; exact ⟨rfl, rfl⟩

/- HOL4: Theorem simple_val_rel_do_compare:
  simple_val_rel vr ⇒
  (∀v w v' w'. vr v' v ∧ vr w' w ⇒ do_compare v w = do_compare v' w') ∧
  (∀vs ws vs' ws'. LIST_REL vr vs' vs ∧ LIST_REL vr ws' ws ⇒
    do_compare_list vs ws = do_compare_list vs' ws') -/
theorem simple_val_rel_do_compare (vr : v → v → Prop) :
    simple_val_rel vr →
    (∀ x w x' w', vr x' x ∧ vr w' w → do_compare x w = do_compare x' w') ∧
    (∀ vs ws vs' ws', LIST_REL vr vs' vs ∧ LIST_REL vr ws' ws →
      do_compare_list vs ws = do_compare_list vs' ws') := by
  intro h
  exact ⟨fun x w x' w' hh => Aux.form_do_compare (Aux.form_svr h) (Aux.form_svr h) x' x w' w hh.1 hh.2,
    fun vs ws vs' ws' hh =>
      Aux.form_do_compare_list (Aux.form_svr h) (Aux.form_svr h) vs' vs ws' ws hh.1 hh.2⟩

theorem _root_.Aux.flipLists {α β : Type} {R : α → β → Prop} {xs ys} :
    LIST_REL (fun b a => R a b) ys xs ↔ LIST_REL R xs ys :=
  ⟨Aux.LIST_REL_flip _ _, Aux.LIST_REL_flip _ _⟩

theorem _root_.Aux.flipSimple {R : v → v → Prop} (h : simple_val_rel R) :
    simple_val_rel (fun b a => R a b) := by
  intro x y
  change R y x ↔ _
  rw [h]
  cases y <;> cases x <;> simp [is_clos, Aux.flipLists, eq_comm]
  grind

theorem _root_.Aux.flipStoreCells {R : v → v → Prop} (a b : store_v v) :
    sv_rel (fun y x => R x y) b a ↔ sv_rel R a b := by
  cases a <;> cases b <;> simp [sv_rel, Aux.flipLists, eq_comm]

theorem _root_.Aux.flipStores {R : v → v → Prop} {s t : List (store_v v)} :
    LIST_REL (sv_rel R) s t → LIST_REL (sv_rel (fun y x => R x y)) t s := by
  intro h
  exact Aux.LIST_REL_mono _ _ (fun b a hba => (Aux.flipStoreCells a b).2 hba) _ _ (Aux.LIST_REL_flip _ _ h)

theorem _root_.Aux.flipResults {R : v → v → Prop} (a b : result v v) :
    result_rel (fun y x => R x y) (fun y x => R x y) b a ↔ result_rel R R a b := by
  cases a <;> cases b <;> simp only [result_rel] <;> try rfl
  rename_i e e'
  cases e <;> cases e' <;> simp [exc_rel, eq_comm]

mutual
theorem _root_.Aux.simpleRefl {R : v → v → Prop} (h : simple_val_rel R) (x : v) : R x x := by
  apply (h _ _).2
  cases x with
  | Conv _ xs => exact ⟨xs, rfl, Aux.simpleReflList h xs⟩
  | Vectorv xs => exact ⟨xs, rfl, Aux.simpleReflList h xs⟩
  | Env e _ => exact ⟨e, rfl⟩
  | _ => first | rfl | trivial
termination_by sizeOf x
theorem _root_.Aux.simpleReflList {R : v → v → Prop} (h : simple_val_rel R) (xs : List v) : LIST_REL R xs xs := by
  cases xs with
  | nil => trivial
  | cons x xs => exact ⟨Aux.simpleRefl h x, Aux.simpleReflList h xs⟩
termination_by sizeOf xs
end

theorem _root_.Aux.primitiveStoreTransport {R : v → v → Prop}
    (p : Aux.PrimitiveValues R (LIST_REL (sv_rel R))) :
    Aux.PrimitiveTransport R (LIST_REL (sv_rel R)) (result_rel R R) where
  toPrimitiveValues := p
  ret := fun hx => hx
  raise := fun hx => hx
  abort _ := rfl
  lengths := Aux.PartB_LIST_REL_length _ _ _
  getBytes {s t n ws} hs hl := by
    have h := LIST_REL_OPTREL_store_lookup _ _ _ n hs
    rw [hl] at h
    cases e : store_lookup n t with
    | none => simp_all [OPTREL]
    | some b => cases b <;> simp_all [OPTREL, sv_rel]
  getArray {s t n xs} hs hl := by
    have h := LIST_REL_OPTREL_store_lookup _ _ _ n hs
    rw [hl] at h
    cases e : store_lookup n t with
    | none => simp_all [OPTREL]
    | some b => cases b <;> simp_all [OPTREL, sv_rel]
  getRef {s t n x} hs hl := by
    have h := LIST_REL_OPTREL_store_lookup _ _ _ n hs
    rw [hl] at h
    cases e : store_lookup n t with
    | none => simp_all [OPTREL]
    | some b => cases b <;> simp_all [OPTREL, sv_rel]
  setBytes {s t n ws s'} hs := (Aux.store_assign_rel R s t (W8array ws) (W8array ws) n hs rfl).2.1 s'
  setArray {s t n xs ys s'} hs hxy := (Aux.store_assign_rel R s t (Varray xs) (Varray ys) n hs hxy).2.1 s'
  setRef {s t n x y s'} hs hxy := (Aux.store_assign_rel R s t (Refv x) (Refv y) n hs hxy).2.1 s'
  allocBytes ws hs := Aux.LIST_REL_append _ _ _ _ _ hs ⟨rfl, trivial⟩
  allocArray hs hr := Aux.LIST_REL_append _ _ _ _ _ hs ⟨hr, trivial⟩
  allocRef hs hr := Aux.LIST_REL_append _ _ _ _ _ hs ⟨hr, trivial⟩
  copy {xs ys} off len {d d'} h hd := LIST_REL_copy_array R xs ys d d' off len ⟨h, hd⟩
  index {xs ys} n h hn := by
    have hn' : n < ys.length := (Aux.PartB_LIST_REL_length R xs ys h) ▸ hn
    rw [Aux.PartB_EL_eq n xs hn, Aux.PartB_EL_eq n ys hn']
    exact ((Aux.PartB_LIST_REL_iff _ _ _).1 h).2 n hn hn'
  update n h hr := Aux.LIST_REL_LUPDATE _ _ _ hr n _ _ h

theorem _root_.Aux.simpleValues {R : v → v → Prop} (h : simple_val_rel R) :
    Aux.PrimitiveValues R (LIST_REL (sv_rel R)) where
  lit {l y} := by simpa only [simple_val_rel] using (Aux.flipSimple h y (Litv l))
  loc {b n y} := Aux.flipSimple h y (Loc b n)
  con {st xs y} := by simpa only [Aux.flipLists] using (Aux.flipSimple h y (Conv st xs))
  vec {xs y} := by simpa only [Aux.flipLists] using (Aux.flipSimple h y (Vectorv xs))
  env {e i y} := (Aux.flipSimple h y (Env e i)).1
  boolArg b hxy := simple_val_rel_Boolv _ _ _ b ⟨h, hxy⟩
  eqv := Aux.form_do_eq (Aux.form_svr h) (Aux.form_svr h) _ _ _ _
  compare := Aux.form_do_compare (Aux.form_svr h) (Aux.form_svr h) _ _ _ _
  test tst ty hxy hzw := simple_val_rel_do_test _ _ _ _ _ tst ty ⟨h, hxy, hzw⟩
  readList {x y xs} hxy hx := by
    have hr := Aux.vr_v_to_list h y x hxy
    rw [hx] at hr
    cases he : v_to_list y <;> simp_all [OPTREL]
  readChars hxy := (Aux.vr_v_to_char_list h _ _ hxy).symm
  readString hs := (LIST_REL_vr_vs_to_string _ h _ _ hs).symm
  checked hxy hc := Aux.svr_check_type_left h hxy hc
  arithResult {a ty xs z} _ := by cases z <;> exact Aux.simpleRefl h _
  conversionResult {x ty ty' z} _ := by cases z <;> exact Aux.simpleRefl h _
  indexedResult {s a xs z} _ := by cases z <;> exact Aux.simpleRefl h _
  indexArith a hs hr := ((simple_val_rel_unsafe_index_ops _ _ _ _ _ a .Equal ⟨h, hs, hr⟩).1).symm
  indexTest tst hs hr := ((simple_val_rel_unsafe_index_ops _ _ _ _ _ .Add tst ⟨h, hs, hr⟩).2).symm

theorem _root_.Aux.simpleRun {φ : Type} {R : v → v → Prop} (h : simple_val_rel R) (o : op) :
    Aux.TransportsApp φ R (LIST_REL (sv_rel R)) (result_rel R R) o := by
  intro _ _ _ _ _ _ _ _ hs hr he
  apply Aux.transportPrimitives (Aux.primitiveStoreTransport (Aux.simpleValues h)) _ o hs hr he
  intro th s t xs ys s' f f' r hs hr hh
  have ht := simple_val_rel_thunk_op_SOME (fun b a => R a b) t s ys xs f th
    ⟨Aux.flipSimple h, Aux.flipStores hs, Aux.LIST_REL_flip _ _ hr⟩ s' f' r hh
  obtain ⟨t', q, he, hst, hq⟩ := ht
  exact ⟨t', q, he, Aux.flipStores hst, (Aux.flipResults _ _).1 hq⟩


/- HOL4: Theorem simple_val_rel_do_app_rev_NONE:
  simple_val_rel vr ∧
  LIST_REL (sv_rel vr) s t ∧
  LIST_REL vr xs ys ∧
  do_app (t,ffi) op ys = NONE ⇒
  do_app (s,ffi) op xs = NONE -/
theorem simple_val_rel_do_app_rev_NONE {α : Type} (vr : v → v → Prop) (s t : List (store_v v))
    (xs ys : List v) (ffi0 : ffi_state α) (o : op) :
    simple_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ LIST_REL vr xs ys ∧ do_app (t, ffi0) o ys = none →
    do_app (s, ffi0) o xs = none := by
  rintro ⟨h, hs, hr, hn⟩
  cases he : do_app (s, ffi0) o xs with
  | none => rfl
  | some out =>
    obtain ⟨⟨s', f'⟩, r⟩ := out
    obtain ⟨_, _, ht, _, _⟩ := Aux.simpleRun h o hs hr he
    rw [hn] at ht
    contradiction

/- HOL4: Theorem simple_val_rel_rewrites:
  simple_val_rel vr ⇒
  (∀x y.
    vr (Litv x) (Litv y) ⇔ x = y) ∧
  (∀b1 x b2 y.
    vr (Loc b1 x) (Loc b2 y) ⇔ b1 = b2 ∧ x = y) ∧
  (∀a b x y.
    vr (Conv a b) (Conv x y) ⇔ a = x ∧ LIST_REL vr b y) ∧
  (∀x y.
    vr (Boolv x) (Boolv y) ⇔ x = y) ∧
  (∀x y.
    vr (Vectorv x) (Vectorv y) ⇔ LIST_REL vr x y) -/
theorem simple_val_rel_rewrites (vr : v → v → Prop) :
    simple_val_rel vr →
    (∀ x y, vr (Litv x) (Litv y) ↔ x = y) ∧
    (∀ b1 x b2 y, vr (Loc b1 x) (Loc b2 y) ↔ (b1 ↔ b2) ∧ x = y) ∧
    (∀ a b x y, vr (Conv a b) (Conv x y) ↔ a = x ∧ LIST_REL vr b y) ∧
    (∀ x y, vr (Boolv x) (Boolv y) ↔ (x ↔ y)) ∧
    ∀ x y, vr (Vectorv x) (Vectorv y) ↔ LIST_REL vr x y := by
  intro h
  refine ⟨fun x y => ?_, fun b1 x b2 y => ?_, fun a b x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [h]; simp
  · rw [h]; simp only [v.Loc.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨Iff.rfl, rfl⟩
    · rintro ⟨hb, rfl⟩; exact ⟨propext hb, rfl⟩
  · rw [h]; simp only [v.Conv.injEq]
    constructor
    · rintro ⟨xs, ⟨rfl, rfl⟩, hr⟩; exact ⟨rfl, hr⟩
    · rintro ⟨rfl, hr⟩; exact ⟨_, ⟨rfl, rfl⟩, hr⟩
  · constructor
    · intro hxy; exact (Boolv_11 _ _).1 (Aux.svr_Boolv_left h hxy).symm
    · intro hxy
      have e : x = y := propext hxy
      subst e
      unfold Boolv
      split <;> exact (h _ _).2 ⟨[], rfl, trivial⟩
  · rw [h]; simp

/- HOL4: Theorem simple_val_rel_list_to_v:
  simple_val_rel vr ⇒
  ∀x y.
  vr (list_to_v x) (list_to_v y) ⇔ LIST_REL vr x y -/
theorem simple_val_rel_list_to_v (vr : v → v → Prop) :
    simple_val_rel vr → ∀ x y, vr (list_to_v x) (list_to_v y) ↔ LIST_REL vr x y := by
  intro h x
  have hc := (simple_val_rel_rewrites vr h).2.2.1
  induction x with
  | nil =>
    intro y
    cases y with
    | nil => simp only [list_to_v, hc]; simp [LIST_REL]
    | cons b y => simp only [list_to_v, hc]; simp [LIST_REL]
  | cons a x ih =>
    intro y
    cases y with
    | nil => simp only [list_to_v, hc]; simp [LIST_REL]
    | cons b y =>
      simp only [list_to_v, hc, LIST_REL, ih y]
      simp

/- HOL4: Theorem result_rel_Rval2:
 result_rel R1 R2 r (Rval v) = ∃v'. (r = Rval v') ∧ R1 v' v -/
theorem result_rel_Rval2 {α β γ δ : Type} (R1 : α → β → Prop) (R2 : γ → δ → Prop) (r : result α γ)
    (x : β) :
    result_rel R1 R2 r (Rval x) ↔ ∃ x', r = Rval x' ∧ R1 x' x := by
  cases r <;> simp [result_rel]

/- HOL4: Theorem store_assign_SOME_Refv:
  LIST_REL (sv_rel R) sa sb ∧ R x y ∧ store_assign n (Refv y) sb = SOME sb2 ⇒
  ∃sa2. store_assign n (Refv x) sa = SOME sa2 ∧ LIST_REL (sv_rel R) sa2 sb2 -/
theorem store_assign_SOME_Refv {α β : Type} (R : α → β → Prop) (sa : List (store_v α))
    (sb : List (store_v β)) (x : α) (y : β) (n : Nat) (sb2 : List (store_v β)) :
    LIST_REL (sv_rel R) sa sb ∧ R x y ∧ store_assign n (Refv y) sb = some sb2 →
    ∃ sa2, store_assign n (Refv x) sa = some sa2 ∧ LIST_REL (sv_rel R) sa2 sb2 := by
  intro ⟨h1, h2, h3⟩
  exact (Aux.store_assign_rel R sa sb (Refv x) (Refv y) n h1 h2).2.2 sb2 h3

/- HOL4: Theorem store_assign_SOME_W8:
  LIST_REL (sv_rel R) sa sb ∧ store_assign n (W8array w) sb = SOME sb2 ⇒
  ∃sa2. store_assign n (W8array w) sa = SOME sa2 ∧ LIST_REL (sv_rel R) sa2 sb2 -/
theorem store_assign_SOME_W8 {α β : Type} (R : α → β → Prop) (sa : List (store_v α))
    (sb : List (store_v β)) (w : List word8) (n : Nat) (sb2 : List (store_v β)) :
    LIST_REL (sv_rel R) sa sb ∧ store_assign n (W8array w) sb = some sb2 →
    ∃ sa2, store_assign n (W8array w) sa = some sa2 ∧ LIST_REL (sv_rel R) sa2 sb2 := by
  intro ⟨h1, h3⟩
  exact (Aux.store_assign_rel R sa sb (W8array w) (W8array w) n h1 (by simp [sv_rel])).2.2 sb2 h3

/- HOL4: Theorem store_assign_SOME_Varray:
  LIST_REL (sv_rel R) sa sb ∧ LIST_REL R xs ys ∧
  store_assign n (Varray ys) sb = SOME sb2 ⇒
  ∃sa2. store_assign n (Varray xs) sa = SOME sa2 ∧ LIST_REL (sv_rel R) sa2 sb2 -/
theorem store_assign_SOME_Varray {α β : Type} (R : α → β → Prop) (sa : List (store_v α))
    (sb : List (store_v β)) (xs : List α) (ys : List β) (n : Nat) (sb2 : List (store_v β)) :
    LIST_REL (sv_rel R) sa sb ∧ LIST_REL R xs ys ∧ store_assign n (Varray ys) sb = some sb2 →
    ∃ sa2, store_assign n (Varray xs) sa = some sa2 ∧ LIST_REL (sv_rel R) sa2 sb2 := by
  intro ⟨h1, h2, h3⟩
  exact (Aux.store_assign_rel R sa sb (Varray xs) (Varray ys) n h1 h2).2.2 sb2 h3

/- HOL4: Theorem store_assign_SOME_Varray_LUPDATE:
  LIST_REL (sv_rel R) sa sb ∧ LIST_REL R xs ys ∧ R x y ∧
  store_assign n (Varray (LUPDATE y k ys)) sb = SOME sb2 ⇒
  ∃sa2. store_assign n (Varray (LUPDATE x k xs)) sa = SOME sa2 ∧
        LIST_REL (sv_rel R) sa2 sb2 -/
theorem store_assign_SOME_Varray_LUPDATE {α β : Type} (R : α → β → Prop) (sa : List (store_v α))
    (sb : List (store_v β)) (xs : List α) (ys : List β) (x : α) (y : β) (n k : Nat)
    (sb2 : List (store_v β)) :
    LIST_REL (sv_rel R) sa sb ∧ LIST_REL R xs ys ∧ R x y ∧
      store_assign n (Varray (LUPDATE y k ys)) sb = some sb2 →
    ∃ sa2, store_assign n (Varray (LUPDATE x k xs)) sa = some sa2 ∧ LIST_REL (sv_rel R) sa2 sb2 := by
  intro ⟨h1, h2, h4, h3⟩
  exact (Aux.store_assign_rel R sa sb (Varray (LUPDATE x k xs)) (Varray (LUPDATE y k ys)) n h1
    (Aux.LIST_REL_LUPDATE R x y h4 k xs ys h2)).2.2 sb2 h3

/- HOL4: Theorem simple_val_rel_check_type_refl:
  simple_val_rel vr ∧ check_type ty v ⇒ vr v v -/
theorem simple_val_rel_check_type_refl (vr : v → v → Prop) (ty : prim_type) (x : v) :
    simple_val_rel vr ∧ check_type ty x → vr x x := by
  intro ⟨h, hc⟩
  rcases prim_type_cases ty with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [check_type] at hc
  · rcases hc with rfl | rfl <;> (unfold Boolv; split <;> exact (h _ _).2 ⟨[], rfl, trivial⟩)
  all_goals (obtain ⟨_, rfl⟩ := hc; exact (h _ _).2 rfl)

/- HOL4: Theorem do_arith_INL:
  do_arith a ty vs = SOME (INL exn) ⇒ exn = div_exn_v ∨ exn = chr_exn_v -/
theorem do_arith_INL (a : arith) (ty : prim_type) (vs : List v) (exn : v) :
    do_arith a ty vs = some (Sum.inl exn) → exn = div_exn_v ∨ exn = chr_exn_v := by
  intro h
  rcases prim_type_cases ty with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [do_arith] at h <;>
  (try split at h) <;> (try simp only [reduceCtorEq, Option.some.injEq, Sum.inl.injEq] at h) <;>
  (try split at h) <;> (try simp only [reduceCtorEq, Option.some.injEq, Sum.inl.injEq] at h) <;>
  (try subst h) <;> simp

/- HOL4: Theorem do_conversion_INL:
  do_conversion v ty1 ty2 = SOME (INL exn) ⇒ exn = div_exn_v ∨ exn = chr_exn_v -/
theorem do_conversion_INL (x : v) (ty1 ty2 : prim_type) (exn : v) :
    do_conversion x ty1 ty2 = some (Sum.inl exn) → exn = div_exn_v ∨ exn = chr_exn_v := by
  intro h
  rcases prim_type_cases ty1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases prim_type_cases ty2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [do_conversion, reduceCtorEq, Option.some.injEq, Sum.inl.injEq] at h <;>
  (try split at h) <;> (try simp only [reduceCtorEq, Option.some.injEq, Sum.inl.injEq] at h) <;>
  (try subst h) <;> simp

/- HOL4: Theorem simple_val_rel_do_app_rev_SOME:
  simple_val_rel vr ∧
  LIST_REL (sv_rel vr) s t ∧
  LIST_REL vr xs ys ∧
  do_app (t,ffi) op ys = SOME((t',ffi'),tres) ⇒
  ∃s' sres.
    do_app (s,ffi) op xs = SOME((s',ffi'),sres) ∧
    LIST_REL (sv_rel vr) s' t' ∧
    result_rel vr vr sres tres -/
theorem simple_val_rel_do_app_rev_SOME {α : Type} (vr : v → v → Prop) (s t t' : List (store_v v))
    (xs ys : List v) (ffi0 ffi' : ffi_state α) (o : op) (tres : result v v) :
    simple_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ LIST_REL vr xs ys ∧
      do_app (t, ffi0) o ys = some ((t', ffi'), tres) →
    ∃ s' sres, do_app (s, ffi0) o xs = some ((s', ffi'), sres) ∧ LIST_REL (sv_rel vr) s' t' ∧
      result_rel vr vr sres tres := by
  rintro ⟨h, hs, hr, he⟩
  obtain ⟨s', q, hq, hst, hres⟩ := Aux.simpleRun (Aux.flipSimple h) o
    (Aux.flipStores hs) (Aux.LIST_REL_flip _ _ hr) he
  exact ⟨s', q, hq, Aux.flipStores hst, (Aux.flipResults _ _).1 hres⟩

/- HOL4: Definition shape_val_rel_def:
  shape_val_rel vr ⇔
    (∀l y. vr (Litv l) y ⇔ y = Litv l) ∧
    (∀b n y. vr (Loc b n) y ⇔ y = Loc b n) ∧
    (∀stmp xs y. vr (Conv stmp xs) y ⇔ ∃ys. y = Conv stmp ys ∧ LIST_REL vr xs ys) ∧
    (∀xs y. vr (Vectorv xs) y ⇔ ∃ys. y = Vectorv ys ∧ LIST_REL vr xs ys) ∧
    (∀env n e y. vr (Closure env n e) y ⇒ is_clos y) ∧
    (∀env fs n y. vr (Recclosure env fs n) y ⇒ is_clos y) ∧
    (∀env id y. vr (Env env id) y ⇒ ∃env'. y = Env env' id) -/
def shape_val_rel (vr : v → v → Prop) : Prop :=
  (∀ l y, vr (Litv l) y ↔ y = Litv l) ∧
  (∀ b n y, vr (Loc b n) y ↔ y = Loc b n) ∧
  (∀ stmp xs y, vr (Conv stmp xs) y ↔ ∃ ys, y = Conv stmp ys ∧ LIST_REL vr xs ys) ∧
  (∀ xs y, vr (Vectorv xs) y ↔ ∃ ys, y = Vectorv ys ∧ LIST_REL vr xs ys) ∧
  (∀ env n e y, vr (Closure env n e) y → is_clos y) ∧
  (∀ env fs n y, vr (Recclosure env fs n) y → is_clos y) ∧
  (∀ env i y, vr (Env env i) y → ∃ env', y = Env env' i)

theorem _root_.Aux.form_shape {vr : v → v → Prop} (h : shape_val_rel vr) : Aux.Form vr := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  intro x y hxy
  cases x with
  | Litv l => exact Or.inl ⟨l, rfl, (h1 l y).1 hxy⟩
  | Loc b n => exact Or.inr (Or.inl ⟨b, n, rfl, (h2 b n y).1 hxy⟩)
  | Conv st xs =>
    obtain ⟨ys, rfl, hr⟩ := (h3 st xs y).1 hxy
    exact Or.inr (Or.inr (Or.inl ⟨st, xs, ys, rfl, rfl, hr⟩))
  | Vectorv xs =>
    obtain ⟨ys, rfl, hr⟩ := (h4 xs y).1 hxy
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨xs, ys, rfl, rfl, hr⟩)))
  | Closure e n b => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, h5 e n b y hxy⟩))))
  | Recclosure e fs n => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, h6 e fs n y hxy⟩))))
  | Env e i =>
    obtain ⟨e', rfl⟩ := h7 e i y hxy
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, e', i, rfl, rfl⟩))))

theorem _root_.Aux.form_lit_left {R : v → v → Prop} (f : Aux.Form R) {y : v} {l : lit}
    (hxy : R (Litv l) y) : y = Litv l := by
  rcases f _ y hxy with ⟨l', h1, rfl⟩ | ⟨b, n, h1, rfl⟩ | ⟨st, xs, ys, h1, rfl, _⟩ |
    ⟨xs, ys, h1, rfl, _⟩ | ⟨h1, h2⟩ | ⟨e, e', i, h1, rfl⟩
  all_goals first | (cases h1 <;> rfl) | (simp [is_clos] at h1)

theorem _root_.Aux.form_loc_left {R : v → v → Prop} (f : Aux.Form R) {y : v} {b : Prop} {n : Nat}
    (hxy : R (Loc b n) y) : y = Loc b n := by
  rcases f _ y hxy with ⟨l', h1, rfl⟩ | ⟨b', n', h1, rfl⟩ | ⟨st, xs, ys, h1, rfl, _⟩ |
    ⟨xs, ys, h1, rfl, _⟩ | ⟨h1, h2⟩ | ⟨e, e', i, h1, rfl⟩
  all_goals first | (cases h1 <;> rfl) | (simp [is_clos] at h1)

theorem _root_.Aux.form_conv_nil_left {R : v → v → Prop} (f : Aux.Form R) {y : v} {st : Option stamp}
    (hxy : R (Conv st []) y) : y = Conv st [] := by
  rcases f _ y hxy with ⟨l', h1, rfl⟩ | ⟨b', n', h1, rfl⟩ | ⟨st', xs, ys, h1, rfl, hr⟩ |
    ⟨xs, ys, h1, rfl, _⟩ | ⟨h1, h2⟩ | ⟨e, e', i, h1, rfl⟩
  · cases h1
  · cases h1
  · cases h1
    cases ys with
    | nil => rfl
    | cons _ _ => exact hr.elim
  · cases h1
  · simp [is_clos] at h1
  · cases h1

theorem _root_.Aux.form_Boolv_left {R : v → v → Prop} (f : Aux.Form R) {y : v} {b : Prop}
    (hxy : R (Boolv b) y) : y = Boolv b := by
  unfold Boolv at hxy ⊢
  split <;> rename_i hb <;> simp only [hb, if_true, if_false] at hxy <;> exact Aux.form_conv_nil_left f hxy

theorem _root_.Aux.form_check_type_left {R : v → v → Prop} (f : Aux.Form R) {x y : v} {ty : prim_type}
    (hxy : R x y) (hc : check_type ty x) : y = x := by
  rcases prim_type_cases ty with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [check_type] at hc
  · rcases hc with rfl | rfl <;> exact Aux.form_Boolv_left f hxy
  all_goals (obtain ⟨_, rfl⟩ := hc; exact Aux.form_lit_left f hxy)

theorem _root_.Aux.form_check_type_right {R : v → v → Prop} (f : Aux.Form R) {x y : v} {ty : prim_type}
    (hxy : R x y) (hc : check_type ty y) : x = y :=
  Aux.form_check_type_left (Aux.form_flip f) (x := y) (y := x) hxy hc

theorem _root_.Aux.form_check_type_iff {R : v → v → Prop} (f : Aux.Form R) {x y : v} {ty : prim_type}
    (hxy : R x y) : check_type ty x ↔ check_type ty y := by
  constructor
  · intro hc; rw [Aux.form_check_type_left f hxy hc]; exact hc
  · intro hc; rw [Aux.form_check_type_right f hxy hc]; exact hc

theorem _root_.Aux.form_dest_Litv {R : v → v → Prop} (f : Aux.Form R) {x y : v}
    (hxy : R x y) : dest_Litv x = dest_Litv y := by
  rcases f x y hxy with ⟨l, rfl, rfl⟩ | ⟨b, n, rfl, rfl⟩ | ⟨st, xs, ys, rfl, rfl, hr⟩ |
    ⟨xs, ys, rfl, rfl, hr⟩ | ⟨h1, h2⟩ | ⟨e, e', i, rfl, rfl⟩
  all_goals try rfl
  cases x <;> simp [is_clos] at h1 <;> cases y <;> simp [is_clos] at h2 <;> rfl

theorem _root_.Aux.form_v_to_char_list_aux {R : v → v → Prop} (f : Aux.Form R) :
    ∀ (N : Nat) (x y : v), sizeOf x < N → R x y → v_to_char_list x = v_to_char_list y := by
  intro N
  induction N with
  | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro x y hs hxy
    rcases f x y hxy with ⟨l, rfl, rfl⟩ | ⟨b, n, rfl, rfl⟩ | ⟨st, xs, ys, rfl, rfl, hr⟩ |
      ⟨xs, ys, rfl, rfl, hr⟩ | ⟨h1, h2⟩ | ⟨e, e', i, rfl, rfl⟩
    · rfl
    · rfl
    · rcases st with _ | st
      · simp [v_to_char_list]
      · rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩ <;>
          rcases ys with _ | ⟨a', _ | ⟨b', _ | ⟨c', ys⟩⟩⟩ <;>
          simp only [LIST_REL, and_false, false_and] at hr
        · rfl
        · simp [v_to_char_list]
        · have ih' := ih b b' (by simp at hs; omega) hr.2.1
          rw [Aux.v_to_char_list_pair, Aux.v_to_char_list_pair, Aux.form_dest_Litv f hr.1]
          generalize dest_Litv a' = d
          rcases d with _ | ⟨l⟩
          · rfl
          · cases l <;> try rfl
            simp only [v_to_char_list, ih']
        · simp [v_to_char_list]
    · simp [v_to_char_list]
    · cases x <;> simp [is_clos] at h1 <;> cases y <;> simp [is_clos] at h2 <;> simp [v_to_char_list]
    · simp [v_to_char_list]

theorem _root_.Aux.form_v_to_char_list {R : v → v → Prop} (f : Aux.Form R) {x y : v} (hxy : R x y) :
    v_to_char_list x = v_to_char_list y :=
  Aux.form_v_to_char_list_aux f (sizeOf x + 1) x y (Nat.lt_succ_self _) hxy

theorem _root_.Aux.form_v_to_list_aux {R : v → v → Prop} (f : Aux.Form R) :
    ∀ (N : Nat) (x y : v), sizeOf x < N → R x y → OPTREL (LIST_REL R) (v_to_list x) (v_to_list y) := by
  intro N
  induction N with
  | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro x y hs hxy
    rcases f x y hxy with ⟨l, rfl, rfl⟩ | ⟨b, n, rfl, rfl⟩ | ⟨st, xs, ys, rfl, rfl, hr⟩ |
      ⟨xs, ys, rfl, rfl, hr⟩ | ⟨h1, h2⟩ | ⟨e, e', i, rfl, rfl⟩
    · simp [v_to_list, OPTREL]
    · simp [v_to_list, OPTREL]
    · rcases st with _ | st
      · simp [v_to_list, OPTREL]
      · rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩ <;>
          rcases ys with _ | ⟨a', _ | ⟨b', _ | ⟨c', ys⟩⟩⟩ <;>
          simp only [LIST_REL, and_false, false_and] at hr
        · simp only [v_to_list]
          split <;> simp [OPTREL, LIST_REL]
        · simp [v_to_list, OPTREL]
        · have ih' := ih b b' (by simp at hs; omega) hr.2.1
          simp only [v_to_list]
          split
          · revert ih'
            generalize v_to_list b' = p
            generalize v_to_list b = q
            cases p <;> cases q <;> simp [OPTREL, LIST_REL, hr.1]
          · simp [OPTREL]
        · simp [v_to_list, OPTREL]
    · simp [v_to_list, OPTREL]
    · cases x <;> simp [is_clos] at h1 <;> cases y <;> simp [is_clos] at h2 <;> simp [v_to_list, OPTREL]
    · simp [v_to_list, OPTREL]

theorem _root_.Aux.form_v_to_list {R : v → v → Prop} (f : Aux.Form R) {x y : v} (hxy : R x y) :
    OPTREL (LIST_REL R) (v_to_list x) (v_to_list y) :=
  Aux.form_v_to_list_aux f (sizeOf x + 1) x y (Nat.lt_succ_self _) hxy

theorem _root_.Aux.form_vs_to_string {R : v → v → Prop} (f : Aux.Form R) :
    ∀ (xs ys : List v), LIST_REL R xs ys → vs_to_string xs = vs_to_string ys := by
  intro xs
  induction xs with
  | nil => intro ys hr; cases ys with
    | nil => rfl
    | cons _ _ => exact hr.elim
  | cons a xs ih =>
    intro ys hr
    cases ys with
    | nil => exact hr.elim
    | cons b ys =>
      rw [Aux.vs_to_string_cons, Aux.vs_to_string_cons, Aux.form_dest_Litv f hr.1, ih ys hr.2]

theorem _root_.Aux.form_do_test {R : v → v → Prop} (f : Aux.Form R) {x y a b : v} (tst : test)
    (ty : prim_type) (hxy : R x y) (hab : R a b) : do_test tst ty y b = do_test tst ty x a := by
  cases tst with
  | Equal =>
    simp only [do_test]
    by_cases c : check_type ty y ∧ check_type ty b
    · rw [Aux.form_check_type_right f hxy c.1, Aux.form_check_type_right f hab c.2]
    · have c' : ¬ (check_type ty x ∧ check_type ty a) := by
        rw [Aux.form_check_type_iff f hxy, Aux.form_check_type_iff f hab]; exact c
      rw [if_neg c, if_neg c']
  | Compare cmp =>
    simp only [do_test]
    rw [Aux.form_dest_Litv f hxy, Aux.form_dest_Litv f hab]
  | AltCompare cmp =>
    simp only [do_test]
    rw [Aux.form_dest_Litv f hxy, Aux.form_dest_Litv f hab]

theorem _root_.Aux.form_dest_thunk {R : v → v → Prop} (f : Aux.Form R) {s t : List (store_v v)}
    (hs : LIST_REL (sv_rel R) s t) {x w : v} (hxw : R x w) :
    (dest_thunk [x] s = NotThunk ↔ dest_thunk [w] t = NotThunk) := by
  rcases f x w hxw with ⟨l, rfl, rfl⟩ | ⟨b, n, rfl, rfl⟩ | ⟨st, xs, ys, rfl, rfl, hr⟩ |
    ⟨xs, ys, rfl, rfl, hr⟩ | ⟨h1, h2⟩ | ⟨e, e', i, rfl, rfl⟩
  · simp [dest_thunk]
  · simp only [dest_thunk]
    have ho := LIST_REL_OPTREL_store_lookup _ s t n hs
    generalize store_lookup n s = p at ho ⊢
    generalize store_lookup n t = q at ho ⊢
    cases p <;> cases q <;> simp only [OPTREL] at ho
    · exact Iff.rfl
    · rename_i a c
      cases a <;> cases c <;> simp only [sv_rel] at ho <;> (try simp)
      all_goals (obtain ⟨rfl, -⟩ := ho; rename_i m _ _; cases m <;> simp <;> by_cases hb : b <;> simp [hb])
  · simp [dest_thunk]
  · simp [dest_thunk]
  · cases x <;> simp [is_clos] at h1 <;> cases w <;> simp [is_clos] at h2 <;> simp [dest_thunk]
  · simp [dest_thunk]

theorem _root_.Aux.form_bad_thunk_update {R : v → v → Prop} (f : Aux.Form R) {s t : List (store_v v)}
    (hs : LIST_REL (sv_rel R) s t) {x w : v} (hxw : R x w) (m : thunk_mode) :
    (bad_thunk_update m x s ↔ bad_thunk_update m w t) := by
  simp only [bad_thunk_update, ne_eq, Aux.form_dest_thunk f hs hxw]

theorem _root_.Aux.form_thunk_op {φ ε : Type} {R : v → v → Prop} (f : Aux.Form R)
    (hloc : ∀ n, R (Loc False n) (Loc False n)) (hunit : R (Conv none []) (Conv none []))
    (R' : ε → ε → Prop) (sa sb : List (store_v v)) (xs ys : List v) (ffi0 : ffi_state φ)
    (th_op : ast.thunk_op) (hs : LIST_REL (sv_rel R) sa sb) (hr : LIST_REL R xs ys)
    (sa2 : List (store_v v)) (ffi2 : ffi_state φ) (ra : result v ε)
    (hh : semanticPrimitives.thunk_op (sa, ffi0) th_op xs = some ((sa2, ffi2), ra)) :
    ∃ (sb2 : List (store_v v)) (rb : result v ε),
      semanticPrimitives.thunk_op (sb, ffi0) th_op ys = some ((sb2, ffi2), rb) ∧
      LIST_REL (sv_rel R) sa2 sb2 ∧ result_rel R R' ra rb := by
  cases th_op with
  | AllocThunk m =>
    rcases xs with _ | ⟨x, _ | ⟨x2, xs⟩⟩ <;> rcases ys with _ | ⟨y, _ | ⟨y2, ys⟩⟩ <;>
      simp only [LIST_REL, and_false, false_and] at hr
    · simp [semanticPrimitives.thunk_op] at hh
    · have hb := Aux.form_bad_thunk_update f hs hr.1 m
      by_cases c : bad_thunk_update m x sa
      · simp [semanticPrimitives.thunk_op, c] at hh
      · have c' : ¬ bad_thunk_update m y sb := fun hc => c (hb.2 hc)
        simp only [semanticPrimitives.thunk_op, if_neg c, if_neg c', store_alloc] at hh ⊢
        simp only [Option.some.injEq, Prod.mk.injEq] at hh
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
        refine ⟨_, _, rfl, Aux.LIST_REL_append _ _ _ _ _ hs ⟨⟨rfl, hr.1⟩, trivial⟩, ?_⟩
        simp only [result_rel, LENGTH, Aux.PartB_LIST_REL_length _ _ _ hs]
        exact hloc _
    · simp [semanticPrimitives.thunk_op] at hh
  | UpdateThunk m =>
    rcases xs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, xs⟩⟩⟩ <;>
      rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, ys⟩⟩⟩ <;>
      simp only [LIST_REL, and_false, false_and] at hr
    · simp [semanticPrimitives.thunk_op] at hh
    · simp [semanticPrimitives.thunk_op] at hh
    · obtain ⟨h1, h2, -⟩ := hr
      cases x1 with
      | Loc b n =>
        rw [Aux.form_loc_left f h1]
        by_cases hb0 : b
        · simp [semanticPrimitives.thunk_op, hb0] at hh
        · have hb := Aux.form_bad_thunk_update f hs h2 m
          by_cases c2 : bad_thunk_update m x2 sa
          · simp [semanticPrimitives.thunk_op, hb0, c2] at hh
          · have c2' : ¬ bad_thunk_update m y2 sb := fun hc => c2 (hb.2 hc)
            simp only [semanticPrimitives.thunk_op, if_neg hb0, if_neg c2, if_neg c2'] at hh ⊢
            have ha := Aux.store_assign_rel R sa sb (.Thunk m x2) (.Thunk m y2) n hs ⟨rfl, h2⟩
            cases hq : store_assign n (.Thunk m x2) sa with
            | none => rw [hq] at hh; simp at hh
            | some q =>
              rw [hq] at hh
              simp only [Option.some.injEq, Prod.mk.injEq] at hh
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
              obtain ⟨s1, hs1, hrel⟩ := ha.2.1 q hq
              rw [hs1]
              exact ⟨_, _, rfl, hrel, hunit⟩
      | _ => simp [semanticPrimitives.thunk_op] at hh
    · simp [semanticPrimitives.thunk_op] at hh
  | ForceThunk => simp [semanticPrimitives.thunk_op] at hh

theorem _root_.Aux.form_index_witness_length {R : v → v → Prop} (f : Aux.Form R) {s t : List (store_v v)}
    (hs : LIST_REL (sv_rel R) s t) {x w : v} (hxw : R x w) :
    index_witness_length s x = index_witness_length t w := by
  rcases f x w hxw with ⟨l, rfl, rfl⟩ | ⟨b, n, rfl, rfl⟩ | ⟨st, xs, ys, rfl, rfl, hr⟩ |
    ⟨xs, ys, rfl, rfl, hr⟩ | ⟨h1, h2⟩ | ⟨e, e', i, rfl, rfl⟩
  · cases l <;> rfl
  · simp only [index_witness_length]
    have ho := LIST_REL_OPTREL_store_lookup _ s t n hs
    generalize store_lookup n s = p at ho ⊢
    generalize store_lookup n t = q at ho ⊢
    cases p <;> cases q <;> simp only [OPTREL] at ho
    · rfl
    · rename_i a c
      cases a <;> cases c <;> simp only [sv_rel] at ho <;> (try rfl)
      · subst ho; rfl
      · simp [Aux.PartB_LIST_REL_length _ _ _ ho]
  · rfl
  · simp [index_witness_length, Aux.PartB_LIST_REL_length _ _ _ hr]
  · cases x <;> simp [is_clos] at h1 <;> cases w <;> simp [is_clos] at h2 <;> rfl
  · rfl

theorem _root_.Aux.form_unsafe_index_bound {R : v → v → Prop} (f : Aux.Form R) {s t : List (store_v v)}
    (hs : LIST_REL (sv_rel R) s t) {xs ys : List v} (hr : LIST_REL R xs ys) :
    unsafe_index_bound s xs = unsafe_index_bound t ys := by
  rcases ys with _ | ⟨y, _ | ⟨y2, ys⟩⟩ <;> rcases xs with _ | ⟨x, _ | ⟨x2, xs⟩⟩ <;>
    simp only [LIST_REL, and_false, false_and] at hr
  · rfl
  · simp only [unsafe_index_bound]
    rw [Aux.form_index_witness_length f hs hr.1]
  · rfl

theorem _root_.Aux.form_unsafe_index_ops {R : v → v → Prop} (f : Aux.Form R) {s t : List (store_v v)}
    (hs : LIST_REL (sv_rel R) s t) {xs ys : List v} (hr : LIST_REL R xs ys) (a : arith) (tst : test) :
    do_unsafe_index_arith s a xs = do_unsafe_index_arith t a ys ∧
    do_unsafe_index_test s tst xs = do_unsafe_index_test t tst ys := by
  rcases ys with _ | ⟨y1, _ | ⟨y2, ws⟩⟩ <;> rcases xs with _ | ⟨x1, _ | ⟨x2, wx⟩⟩ <;>
    simp only [LIST_REL, and_false, false_and] at hr
  · exact ⟨rfl, rfl⟩
  · constructor
    · simp only [do_unsafe_index_arith]
    · simp only [do_unsafe_index_test]
  · obtain ⟨h1, h2, hw⟩ := hr
    have hb := Aux.form_unsafe_index_bound f hs hw
    by_cases c : (∃ i, y1 = Litv (IntLit i)) ∧ (∃ j, y2 = Litv (IntLit j))
    · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := c
      rw [Aux.form_lit_left (Aux.form_flip f) (y := x1) h1, Aux.form_lit_left (Aux.form_flip f) (y := x2) h2]
      constructor <;> simp only [do_unsafe_index_arith, do_unsafe_index_test, hb]
    · have c' : (¬ ∃ i, x1 = Litv (IntLit i)) ∨ (¬ ∃ j, x2 = Litv (IntLit j)) := by
        by_cases d1 : ∃ i, x1 = Litv (IntLit i)
        · right
          rintro ⟨j, rfl⟩
          obtain ⟨i, rfl⟩ := d1
          exact c ⟨⟨i, Aux.form_lit_left f h1⟩, ⟨j, Aux.form_lit_left f h2⟩⟩
        · exact Or.inl d1
      have c'' : (¬ ∃ i, y1 = Litv (IntLit i)) ∨ (¬ ∃ j, y2 = Litv (IntLit j)) := by
        by_cases d1 : ∃ i, y1 = Litv (IntLit i)
        · exact Or.inr fun d2 => c ⟨d1, d2⟩
        · exact Or.inl d1
      obtain ⟨e1, e2⟩ := Aux.unsafe_index_none a tst s x1 x2 wx c'
      obtain ⟨e3, e4⟩ := Aux.unsafe_index_none a tst t y1 y2 ws c''
      rw [e1, e2, e3, e4]; exact ⟨rfl, rfl⟩

/- HOL4: Theorem LIST_REL_sv_rel_store_lookup:
  LIST_REL (sv_rel R) s t ∧ store_lookup n s = SOME x ⇒
  ∃y. store_lookup n t = SOME y ∧ sv_rel R x y -/
theorem LIST_REL_sv_rel_store_lookup {α β : Type} (R : α → β → Prop) (s : List (store_v α))
    (t : List (store_v β)) (n : Nat) (x : store_v α) :
    LIST_REL (sv_rel R) s t ∧ store_lookup n s = some x → ∃ y, store_lookup n t = some y ∧ sv_rel R x y := by
  intro ⟨h1, h2⟩
  have h := LIST_REL_OPTREL_store_lookup (sv_rel R) s t n h1
  rw [h2] at h
  cases hy : store_lookup n t <;> simp_all [OPTREL]

/- HOL4: Theorem LIST_REL_sv_rel_store_assign:
  LIST_REL (sv_rel R) s t ∧ sv_rel R x y ∧ store_assign n x s = SOME s1 ⇒
  ∃t1. store_assign n y t = SOME t1 ∧ LIST_REL (sv_rel R) s1 t1 -/
theorem LIST_REL_sv_rel_store_assign {α β : Type} (R : α → β → Prop) (s : List (store_v α))
    (t : List (store_v β)) (x : store_v α) (y : store_v β) (n : Nat) (s1 : List (store_v α)) :
    LIST_REL (sv_rel R) s t ∧ sv_rel R x y ∧ store_assign n x s = some s1 →
    ∃ t1, store_assign n y t = some t1 ∧ LIST_REL (sv_rel R) s1 t1 := by
  intro ⟨h1, h2, h3⟩
  exact (Aux.store_assign_rel R s t x y n h1 h2).2.1 s1 h3

/- HOL4: Theorem shape_val_rel_cases:
  shape_val_rel vr ∧ vr x y ⇒
  case x of
  | Closure _ _ _ => is_clos y
  | Recclosure _ _ _ => is_clos y
  | Env _ id => ∃env. y = Env env id
  | Conv stmp xs => ∃ys. y = Conv stmp ys ∧ LIST_REL vr xs ys
  | Vectorv xs => ∃ys. y = Vectorv ys ∧ LIST_REL vr xs ys
  | _ => y = x -/
theorem shape_val_rel_cases (vr : v → v → Prop) (x y : v) :
    shape_val_rel vr ∧ vr x y →
    match x with
    | Closure _ _ _ => is_clos y
    | Recclosure _ _ _ => is_clos y
    | Env _ i => ∃ env, y = Env env i
    | Conv stmp xs => ∃ ys, y = Conv stmp ys ∧ LIST_REL vr xs ys
    | Vectorv xs => ∃ ys, y = Vectorv ys ∧ LIST_REL vr xs ys
    | _ => y = x := by
  intro ⟨h, hxy⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases x with
  | Litv l => exact (h1 l y).1 hxy
  | Loc b n => exact (h2 b n y).1 hxy
  | Conv st xs => exact (h3 st xs y).1 hxy
  | Vectorv xs => exact (h4 xs y).1 hxy
  | Closure e n b => exact h5 e n b y hxy
  | Recclosure e fs n => exact h6 e fs n y hxy
  | Env e i => exact h7 e i y hxy

/- HOL4: Theorem shape_val_rel_check_type:
  shape_val_rel vr ∧ vr v v' ∧ check_type ty v ⇒ v' = v -/
theorem shape_val_rel_check_type (vr : v → v → Prop) (x x' : v) (ty : prim_type) :
    shape_val_rel vr ∧ vr x x' ∧ check_type ty x → x' = x := by
  intro ⟨h, hxy, hc⟩
  exact Aux.form_check_type_left (Aux.form_shape h) hxy hc

/- HOL4: Theorem shape_val_rel_check_type_refl:
  shape_val_rel vr ∧ check_type ty v ⇒ vr v v -/
theorem shape_val_rel_check_type_refl (vr : v → v → Prop) (ty : prim_type) (x : v) :
    shape_val_rel vr ∧ check_type ty x → vr x x := by
  intro ⟨h, hc⟩
  rcases prim_type_cases ty with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [check_type] at hc
  · rcases hc with rfl | rfl <;> (unfold Boolv; split <;> exact (h.2.2.1 _ _ _).2 ⟨[], rfl, trivial⟩)
  all_goals (obtain ⟨_, rfl⟩ := hc; exact (h.1 _ _).2 rfl)

/- HOL4: Theorem shape_val_rel_EVERY_check_type:
  shape_val_rel vr ⇒
  ∀vs vs'. LIST_REL vr vs vs' ∧ EVERY (check_type ty) vs ⇒ vs' = vs -/
theorem shape_val_rel_EVERY_check_type (vr : v → v → Prop) (ty : prim_type) :
    shape_val_rel vr → ∀ vs vs', LIST_REL vr vs vs' ∧ EVERY (check_type ty) vs → vs' = vs := by
  intro h vs
  induction vs with
  | nil => intro ys ⟨hr, _⟩; cases ys with
    | nil => rfl
    | cons _ _ => exact hr.elim
  | cons a xs ih =>
    intro ys ⟨hr, he⟩
    cases ys with
    | nil => exact hr.elim
    | cons b ys =>
      rw [Aux.form_check_type_left (Aux.form_shape h) hr.1 he.1, ih ys ⟨hr.2, he.2⟩]

/- HOL4: Theorem shape_val_rel_do_eq:
  shape_val_rel vr ⇒
  (∀v w v' w'. vr v v' ∧ vr w w' ⇒ do_eq v' w' = do_eq v w) ∧
  (∀vs ws vs' ws'. LIST_REL vr vs vs' ∧ LIST_REL vr ws ws' ⇒
     do_eq_list vs' ws' = do_eq_list vs ws) -/
theorem shape_val_rel_do_eq (vr : v → v → Prop) :
    shape_val_rel vr →
    (∀ x w x' w', vr x x' ∧ vr w w' → do_eq x' w' = do_eq x w) ∧
    (∀ vs ws vs' ws', LIST_REL vr vs vs' ∧ LIST_REL vr ws ws' → do_eq_list vs' ws' = do_eq_list vs ws) := by
  intro h
  have f := Aux.form_shape h
  exact ⟨fun x w x' w' hh => Aux.form_do_eq f f x x' w w' hh.1 hh.2,
    fun vs ws vs' ws' hh => Aux.form_do_eq_list f f vs vs' ws ws' hh.1 hh.2⟩

/- HOL4: Theorem shape_val_rel_do_eq_eq:
  shape_val_rel vr ∧ vr v v' ∧ vr w w' ⇒ do_eq v' w' = do_eq v w -/
theorem shape_val_rel_do_eq_eq (vr : v → v → Prop) (x x' w w' : v) :
    shape_val_rel vr ∧ vr x x' ∧ vr w w' → do_eq x' w' = do_eq x w := by
  intro ⟨h, h1, h2⟩
  exact Aux.form_do_eq (Aux.form_shape h) (Aux.form_shape h) x x' w w' h1 h2

/- HOL4: Theorem shape_val_rel_do_compare:
  shape_val_rel vr ⇒
  (∀v w v' w'. vr v v' ∧ vr w w' ⇒ do_compare v' w' = do_compare v w) ∧
  (∀vs ws vs' ws'. LIST_REL vr vs vs' ∧ LIST_REL vr ws ws' ⇒
    do_compare_list vs' ws' = do_compare_list vs ws) -/
theorem shape_val_rel_do_compare (vr : v → v → Prop) :
    shape_val_rel vr →
    (∀ x w x' w', vr x x' ∧ vr w w' → do_compare x' w' = do_compare x w) ∧
    (∀ vs ws vs' ws', LIST_REL vr vs vs' ∧ LIST_REL vr ws ws' →
      do_compare_list vs' ws' = do_compare_list vs ws) := by
  intro h
  have f := Aux.form_shape h
  exact ⟨fun x w x' w' hh => Aux.form_do_compare f f x x' w w' hh.1 hh.2,
    fun vs ws vs' ws' hh => Aux.form_do_compare_list f f vs vs' ws ws' hh.1 hh.2⟩

/- HOL4: Theorem shape_val_rel_do_test:
  shape_val_rel vr ∧ vr v v' ∧ vr w w' ∧ do_test t ty v w = Eq_val b ⇒
  do_test t ty v' w' = Eq_val b -/
theorem shape_val_rel_do_test (vr : v → v → Prop) (x x' w w' : v) (t : test) (ty : prim_type) (b : Prop) :
    shape_val_rel vr ∧ vr x x' ∧ vr w w' ∧ do_test t ty x w = Eq_val b → do_test t ty x' w' = Eq_val b := by
  intro ⟨h, h1, h2, hb⟩
  rw [Aux.form_do_test (Aux.form_shape h) t ty h1 h2]; exact hb

/- HOL4: Theorem shape_val_rel_v_to_list:
  shape_val_rel vr ⇒
  ∀v vs v'. v_to_list v = SOME vs ∧ vr v v' ⇒
    ∃vs'. v_to_list v' = SOME vs' ∧ LIST_REL vr vs vs' -/
theorem shape_val_rel_v_to_list (vr : v → v → Prop) :
    shape_val_rel vr →
    ∀ x vs x', v_to_list x = some vs ∧ vr x x' → ∃ vs', v_to_list x' = some vs' ∧ LIST_REL vr vs vs' := by
  intro h x vs x' ⟨hv, hxy⟩
  have := Aux.form_v_to_list (Aux.form_shape h) hxy
  rw [hv] at this
  cases hx : v_to_list x' <;> simp_all [OPTREL]

/- HOL4: Theorem shape_val_rel_v_to_char_list:
  shape_val_rel vr ⇒
  ∀v cs v'. v_to_char_list v = SOME cs ∧ vr v v' ⇒ v_to_char_list v' = SOME cs -/
theorem shape_val_rel_v_to_char_list (vr : v → v → Prop) :
    shape_val_rel vr → ∀ x cs x', v_to_char_list x = some cs ∧ vr x x' → v_to_char_list x' = some cs := by
  intro h x cs x' ⟨hv, hxy⟩
  rw [← Aux.form_v_to_char_list (Aux.form_shape h) hxy]; exact hv

/- HOL4: Theorem shape_val_rel_vs_to_string:
  shape_val_rel vr ⇒
  ∀vs str vs'. vs_to_string vs = SOME str ∧ LIST_REL vr vs vs' ⇒
    vs_to_string vs' = SOME str -/
theorem shape_val_rel_vs_to_string (vr : v → v → Prop) :
    shape_val_rel vr → ∀ vs str vs', vs_to_string vs = some str ∧ LIST_REL vr vs vs' → vs_to_string vs' = some str := by
  intro h vs str vs' ⟨hv, hr⟩
  rw [← Aux.form_vs_to_string (Aux.form_shape h) vs vs' hr]; exact hv

/- HOL4: Theorem shape_val_rel_list_to_v:
  shape_val_rel vr ⇒
  ∀xs ys. LIST_REL vr xs ys ⇒ vr (list_to_v xs) (list_to_v ys) -/
theorem shape_val_rel_list_to_v (vr : v → v → Prop) :
    shape_val_rel vr → ∀ xs ys, LIST_REL vr xs ys → vr (list_to_v xs) (list_to_v ys) := by
  intro h xs
  induction xs with
  | nil => intro ys hr; cases ys with
    | nil => exact (h.2.2.1 _ _ _).2 ⟨[], rfl, trivial⟩
    | cons _ _ => exact hr.elim
  | cons a xs ih =>
    intro ys hr
    cases ys with
    | nil => exact hr.elim
    | cons b ys =>
      exact (h.2.2.1 _ _ _).2 ⟨[b, list_to_v ys], rfl, ⟨hr.1, ih ys hr.2, trivial⟩⟩

/- HOL4: Theorem shape_val_rel_bad_thunk_update:
  shape_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ vr v v' ⇒
  (bad_thunk_update m v' t ⇔ bad_thunk_update m v s) -/
theorem shape_val_rel_bad_thunk_update (vr : v → v → Prop) (s t : List (store_v v)) (x x' : v)
    (m : thunk_mode) :
    shape_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ vr x x' → (bad_thunk_update m x' t ↔ bad_thunk_update m x s) := by
  intro ⟨h, hs, hxy⟩
  exact (Aux.form_bad_thunk_update (Aux.form_shape h) hs hxy m).symm

/- HOL4: Theorem shape_val_rel_thunk_op:
  shape_val_rel vr ∧ LIST_REL (sv_rel vr) refs refs' ∧ LIST_REL vr vs vs' ∧
  thunk_op (refs,ffi) th_op vs = SOME ((refs1,ffi1),r) ⇒
  ∃refs1' r'.
    thunk_op (refs',ffi) th_op vs' = SOME ((refs1',ffi1),r') ∧
    LIST_REL (sv_rel vr) refs1 refs1' ∧ result_rel vr vr r r' -/
theorem shape_val_rel_thunk_op {α : Type} (vr : v → v → Prop) (refs refs' refs1 : List (store_v v))
    (vs vs' : List v) (ffi0 ffi1 : ffi_state α) (th_op : ast.thunk_op) (r : result v v) :
    shape_val_rel vr ∧ LIST_REL (sv_rel vr) refs refs' ∧ LIST_REL vr vs vs' ∧
      semanticPrimitives.thunk_op (refs, ffi0) th_op vs = some ((refs1, ffi1), r) →
    ∃ refs1' r', semanticPrimitives.thunk_op (refs', ffi0) th_op vs' = some ((refs1', ffi1), r') ∧
      LIST_REL (sv_rel vr) refs1 refs1' ∧ result_rel vr vr r r' := by
  intro ⟨h, hs, hr, hh⟩
  exact Aux.form_thunk_op (Aux.form_shape h) (fun n => (h.2.1 _ _ _).2 rfl)
    ((h.2.2.1 _ _ _).2 ⟨[], rfl, trivial⟩) vr refs refs' vs vs' ffi0 th_op hs hr refs1 ffi1 r hh

/- HOL4: Theorem shape_val_rel_index_witness_length:
  shape_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ vr v w ⇒
  index_witness_length s v = index_witness_length t w -/
theorem shape_val_rel_index_witness_length (vr : v → v → Prop) (s t : List (store_v v)) (x w : v) :
    shape_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ vr x w →
    index_witness_length s x = index_witness_length t w := by
  intro ⟨h, hs, hxw⟩
  exact Aux.form_index_witness_length (Aux.form_shape h) hs hxw

/- HOL4: Theorem shape_val_rel_unsafe_index_bound:
  shape_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ LIST_REL vr xs ys ⇒
  unsafe_index_bound s xs = unsafe_index_bound t ys -/
theorem shape_val_rel_unsafe_index_bound (vr : v → v → Prop) (s t : List (store_v v)) (xs ys : List v) :
    shape_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ LIST_REL vr xs ys →
    unsafe_index_bound s xs = unsafe_index_bound t ys := by
  intro ⟨h, hs, hr⟩
  exact Aux.form_unsafe_index_bound (Aux.form_shape h) hs hr

/- HOL4: Theorem shape_val_rel_unsafe_index_ops:
  shape_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ LIST_REL vr xs ys ⇒
  do_unsafe_index_arith s arith xs = do_unsafe_index_arith t arith ys ∧
  do_unsafe_index_test s test xs = do_unsafe_index_test t test ys
  Lean: the variables `arith`, `test` are `a`, `tst` (type names). -/
theorem shape_val_rel_unsafe_index_ops (vr : v → v → Prop) (s t : List (store_v v)) (xs ys : List v)
    (a : arith) (tst : test) :
    shape_val_rel vr ∧ LIST_REL (sv_rel vr) s t ∧ LIST_REL vr xs ys →
    do_unsafe_index_arith s a xs = do_unsafe_index_arith t a ys ∧
    do_unsafe_index_test s tst xs = do_unsafe_index_test t tst ys := by
  intro ⟨h, hs, hr⟩
  exact Aux.form_unsafe_index_ops (Aux.form_shape h) hs hr a tst

theorem _root_.Aux.shapeArithmeticResult {R : v → v → Prop} (h : shape_val_rel R)
    {a ty xs z} (he : do_arith a ty xs = some z) :
    match z with | Sum.inl x | Sum.inr x => R x x := by
  cases z with
  | inl x =>
    rcases do_arith_INL _ _ _ _ he with rfl | rfl <;> exact (h.2.2.1 _ _ _).2 ⟨[], rfl, trivial⟩
  | inr x => exact shape_val_rel_check_type_refl _ _ _ ⟨h, do_arith_check_type _ _ _ _ he⟩

theorem _root_.Aux.shapeValues {R : v → v → Prop} (h : shape_val_rel R) :
    Aux.PrimitiveValues R (LIST_REL (sv_rel R)) where
  lit := h.1 _ _
  loc := h.2.1 _ _ _
  con := h.2.2.1 _ _ _
  vec := h.2.2.2.1 _ _
  env := h.2.2.2.2.2.2 _ _ _
  boolArg {x y} b hxy := by
    constructor
    · rintro rfl; exact Aux.form_Boolv_left (Aux.form_shape h) hxy
    · rintro rfl; exact Aux.form_Boolv_left (Aux.form_flip (Aux.form_shape h)) (y := x) hxy
  eqv := Aux.form_do_eq (Aux.form_shape h) (Aux.form_shape h) _ _ _ _
  compare := Aux.form_do_compare (Aux.form_shape h) (Aux.form_shape h) _ _ _ _
  test tst ty hx hz := Aux.form_do_test (Aux.form_shape h) tst ty hx hz
  readList {x y xs} hxy hx := by
    have hr := Aux.form_v_to_list (Aux.form_shape h) hxy
    rw [hx] at hr
    cases he : v_to_list y <;> simp_all [OPTREL]
  readChars hxy := (Aux.form_v_to_char_list (Aux.form_shape h) hxy).symm
  readString hr := (Aux.form_vs_to_string (Aux.form_shape h) _ _ hr).symm
  checked hxy hc := Aux.form_check_type_left (Aux.form_shape h) hxy hc
  arithResult {a ty xs z} he := by cases z <;> exact Aux.shapeArithmeticResult h he
  conversionResult {x ty ty' z} he := by
    cases z with
    | inl y =>
      rcases do_conversion_INL _ _ _ _ he with rfl | rfl <;> exact (h.2.2.1 _ _ _).2 ⟨[], rfl, trivial⟩
    | inr y => exact shape_val_rel_check_type_refl _ _ _ ⟨h, do_conversion_check_type _ _ _ _ he⟩
  indexArith a hs hr := ((Aux.form_unsafe_index_ops (Aux.form_shape h) hs hr a .Equal).1).symm
  indexTest tst hs hr := ((Aux.form_unsafe_index_ops (Aux.form_shape h) hs hr .Add tst).2).symm
  indexedResult {s a xs z} he := by
    unfold do_unsafe_index_arith at he
    repeat' split at he
    all_goals try contradiction
    all_goals cases he
    · exact (h.1 _ _).2 rfl
    · apply Aux.shapeArithmeticResult h (z := Sum.inl _)
      assumption

/- HOL4: Theorem shape_val_rel_do_app:
  shape_val_rel vr ∧
  LIST_REL (sv_rel vr) refs refs' ∧ LIST_REL vr vs vs' ∧
  do_app (refs,ffi) op vs = SOME ((refs1,ffi1),r) ⇒
  ∃refs1' r'.
    do_app (refs',ffi) op vs' = SOME ((refs1',ffi1),r') ∧
    LIST_REL (sv_rel vr) refs1 refs1' ∧ result_rel vr vr r r' -/
theorem shape_val_rel_do_app {α : Type} (vr : v → v → Prop) (refs refs' refs1 : List (store_v v))
    (vs vs' : List v) (ffi0 ffi1 : ffi_state α) (o : op) (r : result v v) :
    shape_val_rel vr ∧ LIST_REL (sv_rel vr) refs refs' ∧ LIST_REL vr vs vs' ∧
      do_app (refs, ffi0) o vs = some ((refs1, ffi1), r) →
    ∃ refs1' r', do_app (refs', ffi0) o vs' = some ((refs1', ffi1), r') ∧
      LIST_REL (sv_rel vr) refs1 refs1' ∧ result_rel vr vr r r' := by
  rintro ⟨h, hs, hr, he⟩
  apply Aux.transportPrimitives (Aux.primitiveStoreTransport (Aux.shapeValues h)) _ o hs hr he
  intro th s t xs ys s' f f' q hs' hr' hh
  exact shape_val_rel_thunk_op vr s t s' xs ys f f' th q ⟨h, hs', hr', hh⟩

/- HOL4: Theorem find_recfun_mem:
  ∀funs name arg body.
    ALL_DISTINCT (MAP FST funs) ⇒
    (find_recfun name funs = SOME (arg,body) ⇔ MEM (name,arg,body) funs) -/
theorem find_recfun_mem {α β : Type} :
    ∀ (funs : List (mlstring × α × β)) (name : mlstring) (arg : α) (body : β),
      ALL_DISTINCT (MAP Prod.fst funs) →
      (find_recfun name funs = some (arg, body) ↔ MEM (name, arg, body) funs) := by
  intro funs name arg body
  induction funs with
  | nil => intro _; simp [find_recfun]
  | cons a funs ih =>
    intro hd
    obtain ⟨f, x, e⟩ := a
    simp only [MAP, List.map_cons, ALL_DISTINCT] at hd
    simp only [find_recfun, MEM, List.mem_cons]
    by_cases hf : f = name
    · subst hf
      rw [if_pos rfl]
      have hnot : ¬ (f, arg, body) ∈ funs := fun hm => hd.1 (List.mem_map.2 ⟨_, hm, rfl⟩)
      simp only [Option.some.injEq, Prod.mk.injEq, true_and, hnot, or_false]
      exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
    · rw [if_neg hf, ih hd.2]
      simp only [MEM, Prod.mk.injEq]
      constructor
      · exact Or.inr
      · rintro (⟨rfl, -⟩ | h)
        · exact absurd rfl hf
        · exact h

/- HOL4: Theorem find_recfun_defined:
  ∀funs name. IS_SOME (find_recfun name funs) ⇔ MEM name (MAP FST funs) -/
theorem find_recfun_defined {α β : Type} :
    ∀ (funs : List (mlstring × α × β)) (name : mlstring),
      IS_SOME (find_recfun name funs) ↔ MEM name (MAP Prod.fst funs) := by
  intro funs name
  induction funs with
  | nil => simp [find_recfun, IS_SOME]
  | cons a funs ih =>
    obtain ⟨f, x, e⟩ := a
    simp only [find_recfun, MEM, MAP, List.map_cons, List.mem_cons]
    by_cases hf : f = name
    · subst hf; simp [IS_SOME]
    · rw [if_neg hf, ih]
      simp only [MEM, MAP]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · exact absurd h.symm hf
        · exact h

/- HOL4: Theorem recursive_bindings_lookup[local]:
  ∀bindings group env base id.
    nsLookup
      (FOLDR (λ(f,x,e) vs. nsBind f (Recclosure env group f) vs)
        base bindings) id =
    case id of
    | Short x => if MEM x (MAP FST bindings) then
                   SOME (Recclosure env group x)
                 else nsLookup base id
    | Long m x => nsLookup base id
  Lean: not in the export (local); the types of `x`, `e` in `bindings` and the module-name
  type of `base` are unconstrained in HOL4 and are implicit type variables here; `id` is `i`. -/
theorem recursive_bindings_lookup {α β γ : Type} :
    ∀ (bindings : List (varN × α × β)) (group : List (varN × varN × exp)) (env : sem_env v)
      (base : «namespace» γ varN v) (i : «namespace».id γ varN),
      nsLookup (FOLDR (fun (f, _x, _e) vs => nsBind f (Recclosure env group f) vs) base bindings) i =
        match i with
        | Short x => if MEM x (MAP Prod.fst bindings) then some (Recclosure env group x) else nsLookup base i
        | Long _m _x => nsLookup base i := by
  intro bindings group env base i
  have hb : ∀ (k : varN) (y : v) (e : «namespace» γ varN v) (i : «namespace».id γ varN),
      nsLookup (nsBind k y e) i =
        match i with
        | Short n => if k = n then some y else nsLookup e i
        | Long _ _ => nsLookup e i := by
    intro k y e i
    cases e
    cases i <;> simp [nsBind, nsLookup, ALOOKUP]
  induction bindings with
  | nil => cases i <;> simp
  | cons a bindings ih =>
    obtain ⟨f, x, e⟩ := a
    simp only [FOLDR, List.foldr_cons] at ih ⊢
    rw [hb, ih]
    cases i with
    | Short n =>
      simp only [MEM, MAP, List.map_cons, List.mem_cons]
      by_cases hf : f = n
      · subst hf; simp
      · simp [hf, Ne.symm hf]
    | Long m n => rfl

/- HOL4: Theorem nsLookup_build_rec_env:
  nsLookup (build_rec_env funs env base) id =
    case id of
    | Short x => if MEM x (MAP FST funs) then
                   SOME (Recclosure env funs x)
                 else nsLookup base id
    | Long m x => nsLookup base id
  Lean: `id` is `i`. -/
theorem nsLookup_build_rec_env (funs : List (varN × varN × exp)) (env : sem_env v)
    (base : «namespace» modN varN v) (i : «namespace».id modN varN) :
    nsLookup (build_rec_env funs env base) i =
      match i with
      | Short x => if MEM x (MAP Prod.fst funs) then some (Recclosure env funs x) else nsLookup base i
      | Long _m _x' => nsLookup base i := by
  have := recursive_bindings_lookup funs funs env base i
  unfold build_rec_env
  rw [this]
  cases i <;> rfl

/- HOL4: Theorem extend_dec_env_build_rec_env:
  extend_dec_env
    <|v := build_rec_env funs env nsEmpty; c := nsEmpty|> env =
  env with v := build_rec_env funs env env.v -/
theorem extend_dec_env_build_rec_env (funs : List (varN × varN × exp)) (env : sem_env v) :
    extend_dec_env { v := build_rec_env funs env nsEmpty, c := nsEmpty } env =
      { env with v := build_rec_env funs env env.v } := by
  rw [build_rec_env_merge funs () env nsEmpty, build_rec_env_merge funs () env env.v]
  obtain ⟨ev, ec⟩ := env
  cases ev; cases ec
  simp [extend_dec_env, nsAppend, nsEmpty, alist_to_ns]

/- HOL4: Theorem extend_dec_env_sing:
  extend_dec_env <|v := alist_to_ns [(x,v)]; c := nsEmpty|> env =
    env with v := nsBind x v env.v
  Lean: the value `v` is `y`. -/
theorem extend_dec_env_sing (x : varN) (y : v) (env : sem_env v) :
    extend_dec_env { v := alist_to_ns [(x, y)], c := nsEmpty } env = { env with v := nsBind x y env.v } := by
  obtain ⟨ev, ec⟩ := env
  cases ev; cases ec
  simp [extend_dec_env, nsAppend, nsEmpty, alist_to_ns, nsBind]

/- HOL4: Theorem build_rec_env_nsBindList:
  build_rec_env funs env base =
  nsBindList (MAP (λ(f,x,e). (f,Recclosure env funs f)) funs) base -/
theorem build_rec_env_nsBindList (funs : List (varN × varN × exp)) (env : sem_env v)
    (base : «namespace» modN varN v) :
    build_rec_env funs env base = nsBindList (MAP (fun (f, _x, _e) => (f, Recclosure env funs f)) funs) base := by
  have key : ∀ l : List (varN × varN × exp),
      FOLDR (fun (f, _x, _e) env' => nsBind f (Recclosure env funs f) env') base l =
        nsBindList (MAP (fun (f, _x, _e) => (f, Recclosure env funs f)) l) base := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨f, x, e⟩ := a
      simp only [FOLDR, MAP, nsBindList, List.foldr_cons, List.map_cons] at ih ⊢
      rw [ih]
  exact key funs

/- HOL4: Theorem build_rec_env_nsBindList_names:
  build_rec_env funs env base =
  nsBindList (MAP (λname. (name,Recclosure env funs name)) (MAP FST funs)) base -/
theorem build_rec_env_nsBindList_names (funs : List (varN × varN × exp)) (env : sem_env v)
    (base : «namespace» modN varN v) :
    build_rec_env funs env base =
      nsBindList (MAP (fun name => (name, Recclosure env funs name)) (MAP Prod.fst funs)) base := by
  have key : ∀ l : List (varN × varN × exp),
      FOLDR (fun (f, _x, _e) env' => nsBind f (Recclosure env funs f) env') base l =
        nsBindList (MAP (fun name => (name, Recclosure env funs name)) (MAP Prod.fst l)) base := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨f, x, e⟩ := a
      simp only [FOLDR, MAP, nsBindList, List.foldr_cons, List.map_cons] at ih ⊢
      rw [ih]
  exact key funs

/- HOL4: Theorem store_assign_OPTREL_sv_rel:
  LIST_REL (sv_rel R) refs refs' ∧
  sv_rel R v v' ⇒
  OPTREL (LIST_REL (sv_rel R))
    (store_assign loc v refs) (store_assign loc v' refs') -/
theorem store_assign_OPTREL_sv_rel {α β : Type} (R : α → β → Prop) (refs : List (store_v α))
    (refs' : List (store_v β)) (x : store_v α) (x' : store_v β) (loc : Nat) :
    LIST_REL (sv_rel R) refs refs' ∧ sv_rel R x x' →
    OPTREL (LIST_REL (sv_rel R)) (store_assign loc x refs) (store_assign loc x' refs') := by
  intro ⟨h1, h2⟩
  have ha := Aux.store_assign_rel R refs refs' x x' loc h1 h2
  cases hq : store_assign loc x refs with
  | none => rw [ha.1.1 hq]; trivial
  | some q =>
    obtain ⟨t1, ht1, hr⟩ := ha.2.1 q hq
    rw [ht1]; exact hr

/- HOL4: Theorem default_index_bounds:
  index_in_bounds NONE (-(2 ** 30)) ∧
  index_in_bounds NONE (2 ** 30 - 1) ∧
  ¬index_in_bounds NONE (2 ** 30) ∧
  ¬index_in_bounds NONE (-(2 ** 30) - 1) -/
theorem default_index_bounds :
    index_in_bounds none (-(2 ^ 30 : Int)) ∧ index_in_bounds none ((2 ^ 30 : Int) - 1) ∧
    ¬index_in_bounds none (2 ^ 30 : Int) ∧ ¬index_in_bounds none (-(2 ^ 30 : Int) - 1) := by
  simp only [index_in_bounds]
  decide

/- HOL4: Theorem witnessed_index_arith:
  do_unsafe_index_arith [] Add
    [Litv (IntLit 256); Litv (IntLit 256);
     Vectorv [Litv (IntLit 0); Litv (IntLit 0)]] =
    SOME (INR (Litv (IntLit 512))) ∧
  do_unsafe_index_arith [] Add
    [Litv (IntLit 256); Litv (IntLit 257);
     Vectorv [Litv (IntLit 0); Litv (IntLit 0)]] = NONE ∧
  do_unsafe_index_arith [] Add
    [Litv (IntLit (2 ** 30 - 1)); Litv (IntLit 1)] = NONE
  Lean: HOL4's store arguments `[]` have the independent free types 'a 'b 'c (here `α β γ`). -/
theorem witnessed_index_arith {α β γ : Type} :
    do_unsafe_index_arith ([] : List (store_v α)) .Add
        [Litv (IntLit 256), Litv (IntLit 256), Vectorv [Litv (IntLit 0), Litv (IntLit 0)]] =
      some (Sum.inr (Litv (IntLit 512))) ∧
    do_unsafe_index_arith ([] : List (store_v β)) .Add
        [Litv (IntLit 256), Litv (IntLit 257), Vectorv [Litv (IntLit 0), Litv (IntLit 0)]] =
      none ∧
    do_unsafe_index_arith ([] : List (store_v γ)) .Add [Litv (IntLit (2 ^ 30 - 1)), Litv (IntLit 1)] = none := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [do_unsafe_index_arith, unsafe_index_bound, index_witness_length, OPTION_MAP, index_in_bounds,
      do_arith, MAP, the_Litv_IntLit]

/- HOL4: Theorem index_witness_shapes:
  index_witness_length [Varray [Litv (IntLit 0)]] (Loc T 0) = SOME 256 ∧
  index_witness_length [W8array [0w:word8; 0w]] (Loc T 0) = SOME 64
  Lean: the store of the second conjunct has the free type 'a in HOL4 (here `α`); the first store
  is at `v` through `Varray [Litv ...]`. -/
theorem index_witness_shapes {α : Type} :
    index_witness_length [Varray [Litv (IntLit 0)]] (Loc True 0) = some 256 ∧
    index_witness_length ([W8array [(0 : word8), 0]] : List (store_v α)) (Loc True 0) = some 64 := by
  constructor <;> simp [index_witness_length, store_lookup, EL, HD]

/- HOL4: Theorem witnessed_index_comparison:
  do_unsafe_index_test [] (Compare Lt)
    [Litv (IntLit 1); Litv (IntLit 2)] = SOME T ∧
  do_unsafe_index_test [] Equal
    [Litv (IntLit 1); Litv (IntLit 2);
     Vectorv [Litv (IntLit 0)]] = SOME F
  Lean: HOL4's store arguments `[]` have the independent free types 'a 'b (here `α β`). -/
theorem witnessed_index_comparison {α β : Type} :
    do_unsafe_index_test ([] : List (store_v α)) (Compare Lt) [Litv (IntLit 1), Litv (IntLit 2)] = some True ∧
    do_unsafe_index_test ([] : List (store_v β)) .Equal
        [Litv (IntLit 1), Litv (IntLit 2), Vectorv [Litv (IntLit 0)]] = some False := by
  constructor <;>
    simp [do_unsafe_index_test, unsafe_index_bound, index_witness_length, OPTION_MAP, index_in_bounds,
      do_test, dest_Litv, semanticPrimitives.int_cmp, check_type, do_eq, lit_same_type]

/- HOL4: Theorem string_index_witnesses:
  index_witness_length [] (Litv (StrLit (strlit "ab"))) = SOME 64 ∧
  do_unsafe_index_arith [] Add
    [Litv (IntLit 32); Litv (IntLit 32); Litv (StrLit (strlit "ab"))] =
    SOME (INR (Litv (IntLit 64))) ∧
  do_unsafe_index_arith [] Add
    [Litv (IntLit 32); Litv (IntLit 33); Litv (StrLit (strlit "ab"))] = NONE ∧
  do_unsafe_index_test [] (Compare Lt)
    [Litv (IntLit (-64)); Litv (IntLit 64); Litv (StrLit (strlit "ab"))] = SOME T ∧
  do_unsafe_index_test [] Equal
    [Litv (IntLit 0); Litv (IntLit 0); Litv (StrLit (strlit ""))] = SOME T
  Lean: HOL4's store arguments `[]` have the independent free types 'a .. 'e (here `α .. ε`). -/
theorem string_index_witnesses {α β γ δ ε : Type} :
    index_witness_length ([] : List (store_v α)) (Litv (StrLit (mlit "ab"))) = some 64 ∧
    do_unsafe_index_arith ([] : List (store_v β)) .Add
        [Litv (IntLit 32), Litv (IntLit 32), Litv (StrLit (mlit "ab"))] =
      some (Sum.inr (Litv (IntLit 64))) ∧
    do_unsafe_index_arith ([] : List (store_v γ)) .Add
        [Litv (IntLit 32), Litv (IntLit 33), Litv (StrLit (mlit "ab"))] = none ∧
    do_unsafe_index_test ([] : List (store_v δ)) (Compare Lt)
        [Litv (IntLit (-64)), Litv (IntLit 64), Litv (StrLit (mlit "ab"))] = some True ∧
    do_unsafe_index_test ([] : List (store_v ε)) .Equal
        [Litv (IntLit 0), Litv (IntLit 0), Litv (StrLit (mlit ""))] = some True := by
  have h2 : strlen (mlit "ab") = 2 := rfl
  have h0 : strlen (mlit "") = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [do_unsafe_index_test, do_unsafe_index_arith, unsafe_index_bound, index_witness_length, OPTION_MAP,
      index_in_bounds, do_test, dest_Litv, semanticPrimitives.int_cmp, check_type, do_eq, lit_same_type,
      do_arith, MAP, the_Litv_IntLit, h2, h0]

/- HOL4: Theorem pmatch_Pcon_con_arity:
  pmatch envC st (Pcon (SOME cn) ps) v ws ≠ Match_type_error ⇒
  con_arity envC cn = LENGTH ps -/
theorem pmatch_Pcon_con_arity (envC : env_ctor) (st : List (store_v v)) (cn : «namespace».id modN conN)
    (ps : List pat) (x : v) (ws : List (varN × v)) :
    pmatch envC st (Pcon (some cn) ps) x ws ≠ Match_type_error → con_arity envC cn = LENGTH ps := by
  intro hne
  cases x with
  | Conv o vs =>
    cases o with
    | none => simp [pmatch] at hne
    | some st' =>
      simp only [pmatch] at hne
      simp only [con_arity]
      cases hl : nsLookup envC cn with
      | none => rw [hl] at hne; simp at hne
      | some p =>
        obtain ⟨l, s⟩ := p
        rw [hl] at hne
        simp only at hne ⊢
        by_cases c : same_type s st' ∧ LENGTH ps = l
        · exact c.2.symm
        · rw [if_neg c] at hne; exact absurd rfl hne
  | _ => simp [pmatch] at hne

end semanticPrimitivesProps

end
