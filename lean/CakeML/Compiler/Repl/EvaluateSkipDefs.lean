import CakeML.Prelude.M25Library
import CakeML.Semantics.Evaluate
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Semantics.Ffi.Ffi
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace evaluate_skip
open HOL
open ast (exp thunk_mode)
open ffi (ffi_state)
open mlstring (mlstring)
open semanticPrimitives (BadRef Closure Conv Env ExnStamp IsThunk Litv Loc Match Match_type_error No_match NotThunk Rabort Recclosure Refv Rerr Rraise Rval TypeStamp Varray Vectorv W8array abort bool_type_num dest_thunk_ret error_result list_type_num match_result result sem_env source_eval_state stamp state store_v v)

/- HOL4: (∀ft fe n m1 m2 pos. FLOOKUP ft m1 = SOME m2 ⇒ stamp_rel ft fe (TypeStamp n m1 pos) (TypeStamp n m2 pos)) ∧
  ∀ft fe m1 m2. FLOOKUP fe m1 = SOME m2 ⇒ stamp_rel ft fe (ExnStamp m1) (ExnStamp m2) -/
inductive stamp_rel : fmap Nat Nat → fmap Nat Nat → stamp → stamp → Prop where
  | rule1 : ∀ (ft fe : fmap Nat Nat) (n : mlstring) (m1 m2 pos : Nat),
        FLOOKUP ft m1 = some m2 → stamp_rel ft fe (TypeStamp n m1 pos) (TypeStamp n m2 pos)
  | rule2 : ∀ (ft fe : fmap Nat Nat) (m1 m2 : Nat), FLOOKUP fe m1 = some m2 → stamp_rel ft fe (ExnStamp m1) (ExnStamp m2)

/- HOL4: ∀ft fe envc1 envc2. ctor_rel ft fe envc1 envc2 ⇔ nsAll2 (λid. $= ### stamp_rel ft fe) envc1 envc2 -/
def ctor_rel (ft : fmap Nat Nat) (fe : fmap Nat Nat) (envc1 : «namespace».namespace mlstring mlstring (Nat × stamp)) (envc2 : «namespace».namespace mlstring mlstring (Nat × stamp)) : Prop :=
  «namespace».nsAll2 (fun id => closProps.RPROD Eq (stamp_rel ft fe)) envc1 envc2

/- HOL4: (∀fr ft fe l. v_rel fr ft fe (Litv l) (Litv l)) ∧
  (∀fr ft fe t1 t2 xs ys.
     LIST_REL (v_rel fr ft fe) xs ys ∧ OPTREL (stamp_rel ft fe) t1 t2 ⇒ v_rel fr ft fe (Conv t1 xs) (Conv t2 ys)) ∧
  (∀fr ft fe xs ys. LIST_REL (v_rel fr ft fe) xs ys ⇒ v_rel fr ft fe (Vectorv xs) (Vectorv ys)) ∧
  (∀fr ft fe l1 l2 b. FLOOKUP fr l1 = SOME l2 ⇒ v_rel fr ft fe (Loc b l1) (Loc b l2)) ∧
  (∀fr ft fe env1 env2 n e. env_rel fr ft fe env1 env2 ⇒ v_rel fr ft fe (Closure env1 n e) (Closure env2 n e)) ∧
  (∀fr ft fe env1 env2 fns n.
     env_rel fr ft fe env1 env2 ⇒ v_rel fr ft fe (Recclosure env1 fns n) (Recclosure env2 fns n)) ∧
  (∀fr ft fe env1 env2 ns. env_rel fr ft fe env1 env2 ⇒ v_rel fr ft fe (Env env1 ns) (Env env2 ns)) ∧
  ∀fr ft fe env1 env2.
    ctor_rel ft fe env1.c env2.c ∧ nsAll2 (λid. v_rel fr ft fe) env1.v env2.v ⇒ env_rel fr ft fe env1 env2 -/
/-- `nsAll2` without its nested `∃`. Lean accepts the relation `env_rel` only in this form, and the kernel's comparison with HOL4's rules uses this equivalence. -/
theorem Aux.nsAll2_iff {m n α β : Type} (R : «namespace».id m n → α → β → Prop) (e1 : «namespace».«namespace» m n α) (e2 : «namespace».«namespace» m n β) :
    «namespace».nsAll2 R e1 e2 ↔
      (∀ id x y, «namespace».nsLookup e1 id = some x → «namespace».nsLookup e2 id = some y → R id x y) ∧
      (∀ id, «namespace».nsLookup e1 id = none ↔ «namespace».nsLookup e2 id = none) ∧
      (∀ path, «namespace».nsLookupMod e1 path = none ↔ «namespace».nsLookupMod e2 path = none) := by
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨?_, ?_, fun p => ⟨h4 p, h2 p⟩⟩
    · intro id x y hx hy
      obtain ⟨z, hz, hr⟩ := h1 id x hx
      rw [hy] at hz; cases hz; exact hr
    · intro id
      constructor
      · intro h
        cases hy : «namespace».nsLookup e2 id with
        | none => rfl
        | some y => obtain ⟨x, hx, _⟩ := h3 id y hy; rw [h] at hx; cases hx
      · intro h
        cases hx : «namespace».nsLookup e1 id with
        | none => rfl
        | some x => obtain ⟨y, hy, _⟩ := h1 id x hx; rw [h] at hy; cases hy
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, fun p => (h3 p).2⟩, ⟨?_, fun p => (h3 p).1⟩⟩
    · intro id x hx
      cases hy : «namespace».nsLookup e2 id with
      | none => rw [(h2 id).2 hy] at hx; cases hx
      | some y => exact ⟨y, rfl, h1 id x y hx hy⟩
    · intro id y hy
      cases hx : «namespace».nsLookup e1 id with
      | none => rw [(h2 id).1 hx] at hy; cases hy
      | some x => exact ⟨x, rfl, h1 id x y hx hy⟩

mutual
inductive v_rel : fmap Nat Nat → fmap Nat Nat → fmap Nat Nat → v → v → Prop where
  | rule1 : ∀ (fr ft fe : fmap Nat Nat) (l : ast.lit), v_rel fr ft fe (Litv l) (Litv l)
  | rule2 : ∀ (fr ft fe : fmap Nat Nat) (t1 t2 : Option stamp) (xs ys : List v),
        List.length xs = List.length ys →
          (∀ (x y : v), (x, y) ∈ List.zip xs ys → v_rel fr ft fe x y) →
            OPTREL (stamp_rel ft fe) t1 t2 → v_rel fr ft fe (Conv t1 xs) (Conv t2 ys)
  | rule3 : ∀ (fr ft fe : fmap Nat Nat) (xs ys : List v),
        List.length xs = List.length ys →
          (∀ (x y : v), (x, y) ∈ List.zip xs ys → v_rel fr ft fe x y) → v_rel fr ft fe (Vectorv xs) (Vectorv ys)
  | rule4 : ∀ (fr ft fe : fmap Nat Nat) (l1 l2 : Nat) (b : Prop), FLOOKUP fr l1 = some l2 → v_rel fr ft fe (Loc b l1) (Loc b l2)
  | rule5 : ∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v) (n : mlstring) (e : exp),
        env_rel fr ft fe env1 env2 → v_rel fr ft fe (Closure env1 n e) (Closure env2 n e)
  | rule6 : ∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v) (fns : List (mlstring × mlstring × exp)) (n : mlstring),
        env_rel fr ft fe env1 env2 → v_rel fr ft fe (Recclosure env1 fns n) (Recclosure env2 fns n)
  | rule7 : ∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v) (ns : Nat × Nat),
        env_rel fr ft fe env1 env2 → v_rel fr ft fe (Env env1 ns) (Env env2 ns)
inductive env_rel : fmap Nat Nat → fmap Nat Nat → fmap Nat Nat → sem_env v → sem_env v → Prop where
  | rule8 : ∀ (fr ft fe : fmap Nat Nat) (env1 env2 : sem_env v),
        ctor_rel ft fe (sem_env.c env1) (sem_env.c env2) →
          (∀ (id : «namespace».id mlstring mlstring) (x y : v), «namespace».nsLookup (sem_env.v env1) id = some x →
            «namespace».nsLookup (sem_env.v env2) id = some y → v_rel fr ft fe x y) →
          (∀ id : «namespace».id mlstring mlstring,
            «namespace».nsLookup (sem_env.v env1) id = none ↔ «namespace».nsLookup (sem_env.v env2) id = none) →
          (∀ path : List mlstring,
            «namespace».nsLookupMod (sem_env.v env1) path = none ↔ «namespace».nsLookupMod (sem_env.v env2) path = none) →
          env_rel fr ft fe env1 env2
end

/- HOL4: (ref_rel f (Refv v) (Refv w) ⇔ f v w) ∧ (ref_rel f (Varray vs) (Varray ws) ⇔ LIST_REL f vs ws) ∧
  (ref_rel f (W8array a) (W8array b) ⇔ a = b) ∧ (ref_rel f (Thunk m1 v1) (Thunk m2 v2) ⇔ m1 = m2 ∧ f v1 v2) ∧
  (ref_rel f (Refv v8) (W8array v19) ⇔ F) ∧ (ref_rel f (Refv v8) (Varray v20) ⇔ F) ∧
  (ref_rel f (Refv v8) (Thunk v21 v22) ⇔ F) ∧ (ref_rel f (W8array v9) (Refv v28) ⇔ F) ∧
  (ref_rel f (W8array v9) (Varray v30) ⇔ F) ∧ (ref_rel f (W8array v9) (Thunk v31 v32) ⇔ F) ∧
  (ref_rel f (Varray v10) (Refv v38) ⇔ F) ∧ (ref_rel f (Varray v10) (W8array v39) ⇔ F) ∧
  (ref_rel f (Varray v10) (Thunk v41 v42) ⇔ F) ∧ (ref_rel f (Thunk v11 v12) (Refv v48) ⇔ F) ∧
  (ref_rel f (Thunk v11 v12) (W8array v49) ⇔ F) ∧ (ref_rel f (Thunk v11 v12) (Varray v50) ⇔ F) -/
def ref_rel {α β : Type} : (α → β → Prop) → store_v α → store_v β → Prop
  | f, Refv v, Refv w => f v w
  | f, Varray vs, Varray ws => LIST_REL f vs ws
  | f, W8array a, W8array b => a = b
  | f, semanticPrimitives.Thunk m1 v1, semanticPrimitives.Thunk m2 v2 => m1 = m2 ∧ f v1 v2
  | f, Refv v8, W8array v19 => False
  | f, Refv v8, Varray v20 => False
  | f, Refv v8, semanticPrimitives.Thunk v21 v22 => False
  | f, W8array v9, Refv v28 => False
  | f, W8array v9, Varray v30 => False
  | f, W8array v9, semanticPrimitives.Thunk v31 v32 => False
  | f, Varray v10, Refv v38 => False
  | f, Varray v10, W8array v39 => False
  | f, Varray v10, semanticPrimitives.Thunk v41 v42 => False
  | f, semanticPrimitives.Thunk v11 v12, Refv v48 => False
  | f, semanticPrimitives.Thunk v11 v12, W8array v49 => False
  | f, semanticPrimitives.Thunk v11 v12, Varray v50 => False

/- HOL4: ∀l fr ft fe s t.
    state_rel l fr ft fe s t ⇔
    INJ (FAPPLY fr) (FDOM fr) (count (LENGTH t.refs)) ∧ INJ (FAPPLY ft) (FDOM ft) (count t.next_type_stamp) ∧
    INJ (FAPPLY fe) (FDOM fe) (count t.next_exn_stamp) ∧
    (∀n1 n2. n1 ∈ FDOM fe ∧ n2 ∈ FDOM fe ⇒ (fe⟨n1⟩ < fe⟨n2⟩ ⇔ n1 < n2)) ∧ FDOM fr = count (LENGTH s.refs) ∧
    FDOM ft = count s.next_type_stamp ∧ FDOM fe = count s.next_exn_stamp ∧ t.clock = s.clock ∧ s.eval_state = NONE ∧
    t.eval_state = NONE ∧ t.ffi = s.ffi ∧ t.ptr_eq_oracle = s.ptr_eq_oracle ∧
    (∀n. n < l ⇒ FLOOKUP fr n = SOME n ∧ n < LENGTH s.refs) ∧ FLOOKUP ft bool_type_num = SOME bool_type_num ∧
    FLOOKUP ft list_type_num = SOME list_type_num ∧ FLOOKUP fe 0 = SOME 0 ∧ FLOOKUP fe 1 = SOME 1 ∧
    FLOOKUP fe 2 = SOME 2 ∧ FLOOKUP fe 3 = SOME 3 ∧
    ∀n. if n < LENGTH s.refs then
          ∃m. FLOOKUP fr n = SOME m ∧ m < LENGTH t.refs ∧ ref_rel (v_rel fr ft fe) s.refs❲n❳ t.refs❲m❳
        else FLOOKUP fr n = NONE -/
def state_rel {ffi : Type} (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (s : state ffi) (t : state ffi) : Prop :=
  INJ (FAPPLY fr) (FDOM fr) (count (LENGTH (state.refs t))) ∧
    INJ (FAPPLY ft) (FDOM ft) (count (state.next_type_stamp t)) ∧
      INJ (FAPPLY fe) (FDOM fe) (count (state.next_exn_stamp t)) ∧
        (∀ (n1 n2 : Nat), IN n1 (FDOM fe) ∧ IN n2 (FDOM fe) → (FAPPLY fe n1 < FAPPLY fe n2) = (n1 < n2)) ∧
          FDOM fr = count (LENGTH (state.refs s)) ∧
            FDOM ft = count (state.next_type_stamp s) ∧
              FDOM fe = count (state.next_exn_stamp s) ∧
                state.clock t = state.clock s ∧
                  state.eval_state s = none ∧
                    state.eval_state t = none ∧
                      state.ffi t = state.ffi s ∧
                        state.ptr_eq_oracle t = state.ptr_eq_oracle s ∧
                          (∀ (n : Nat), n < l → FLOOKUP fr n = some n ∧ n < LENGTH (state.refs s)) ∧
                            FLOOKUP ft bool_type_num = some bool_type_num ∧
                              FLOOKUP ft list_type_num = some list_type_num ∧
                                FLOOKUP fe 0 = some 0 ∧
                                  FLOOKUP fe 1 = some 1 ∧
                                    FLOOKUP fe 2 = some 2 ∧
                                      FLOOKUP fe 3 = some 3 ∧
                                        ∀ (n : Nat),
                                          if n < LENGTH (state.refs s) then
                                            ∃ m,
                                              FLOOKUP fr n = some m ∧
                                                m < LENGTH (state.refs t) ∧
                                                  ref_rel (v_rel fr ft fe) (EL n (state.refs s)) (EL m (state.refs t))
                                          else FLOOKUP fr n = none

/- HOL4: (res_rel f g (Rval e'') (Rval e1'') ⇔ f e'' e1'') ∧ (res_rel f g (Rerr (Rraise e')) (Rerr (Rraise e1')) ⇔ g e' e1') ∧
  (res_rel f g (Rerr (Rabort e)) (Rerr (Rabort e1)) ⇔ e = e1) ∧ (res_rel f g (Rerr v11) (Rval v6) ⇔ F) ∧
  (res_rel f g (Rval v14) (Rerr v7) ⇔ F) ∧ (res_rel f g (Rerr (Rabort v23)) (Rerr (Rraise v18)) ⇔ F) ∧
  (res_rel f g (Rerr (Rraise v26)) (Rerr (Rabort v19)) ⇔ F) -/
def res_rel {α β γ δ : Type} : (α → β → Prop) → (γ → δ → Prop) → result α γ → result β δ → Prop
  | f, g, Rval e'', Rval e1'' => f e'' e1''
  | f, g, Rerr (Rraise e'), Rerr (Rraise e1') => g e' e1'
  | f, g, Rerr (Rabort e), Rerr (Rabort e1) => e = e1
  | f, g, Rerr v11, Rval v6 => False
  | f, g, Rval v14, Rerr v7 => False
  | f, g, Rerr (Rabort v23), Rerr (Rraise v18) => False
  | f, g, Rerr (Rraise v26), Rerr (Rabort v19) => False

/- HOL4: (match_res_rel R (Match env1) (Match env2) ⇔ R env1 env2) ∧ (match_res_rel R No_match No_match ⇔ T) ∧
  (match_res_rel R Match_type_error Match_type_error ⇔ T) ∧ (match_res_rel R No_match Match_type_error ⇔ F) ∧
  (match_res_rel R No_match (Match v7) ⇔ F) ∧ (match_res_rel R Match_type_error No_match ⇔ F) ∧
  (match_res_rel R Match_type_error (Match v9) ⇔ F) ∧ (match_res_rel R (Match v5) No_match ⇔ F) ∧
  (match_res_rel R (Match v5) Match_type_error ⇔ F) -/
def match_res_rel {α β : Type} : (α → β → Prop) → match_result α → match_result β → Prop
  | R, Match env1, Match env2 => R env1 env2
  | R, No_match, No_match => True
  | R, Match_type_error, Match_type_error => True
  | R, No_match, Match_type_error => False
  | R, No_match, Match v7 => False
  | R, Match_type_error, No_match => False
  | R, Match_type_error, Match v9 => False
  | R, Match v5, No_match => False
  | R, Match v5, Match_type_error => False

/- HOL4: (thunk_rel f BadRef BadRef ⇔ T) ∧ (thunk_rel f NotThunk NotThunk ⇔ T) ∧
  (thunk_rel f (IsThunk m1 v1) (IsThunk m2 v2) ⇔ m1 = m2 ∧ f v1 v2) ∧ (thunk_rel v0 BadRef NotThunk ⇔ F) ∧
  (thunk_rel v0 BadRef (IsThunk v12 v13) ⇔ F) ∧ (thunk_rel v0 NotThunk BadRef ⇔ F) ∧
  (thunk_rel v0 NotThunk (IsThunk v16 v17) ⇔ F) ∧ (thunk_rel v0 (IsThunk v8 v9) BadRef ⇔ F) ∧
  (thunk_rel v0 (IsThunk v8 v9) NotThunk ⇔ F) -/
def thunk_rel : (v → v → Prop) → dest_thunk_ret → dest_thunk_ret → Prop
  | f, BadRef, BadRef => True
  | f, NotThunk, NotThunk => True
  | f, IsThunk m1 v1, IsThunk m2 v2 => m1 = m2 ∧ f v1 v2
  | v0, BadRef, NotThunk => False
  | v0, BadRef, IsThunk v12 v13 => False
  | v0, NotThunk, BadRef => False
  | v0, NotThunk, IsThunk v16 v17 => False
  | v0, IsThunk v8 v9, BadRef => False
  | v0, IsThunk v8 v9, NotThunk => False

end evaluate_skip
