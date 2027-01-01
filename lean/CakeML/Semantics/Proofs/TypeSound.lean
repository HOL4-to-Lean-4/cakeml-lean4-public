/-
  Translation of CakeML `semantics/proofs/typeSoundScript.sml` (milestone 1).
  Everything of HOL4 theory `typeSound` is in namespace `typeSound`.
  Ancestors: ast typeSystem semanticPrimitives fpSem evaluate namespaceProps
  semanticPrimitivesProps evaluateProps weakening typeSysProps typeSoundInvariants semantics
  primSemEnv[qualified].
-/
import CakeML.Semantics.Ast
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.FpSem
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Proofs.Weakening
import CakeML.Semantics.Proofs.TypeSysProps
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Semantics.Semantics
import CakeML.Semantics.Proofs.PrimSemEnv
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace typeSound
open HOL

section
open mlstring ast «namespace» ffi semanticPrimitives evaluate namespaceProps semanticPrimitivesProps
  weakening typeSystem typeSysProps typeSoundInvariants

/- HOL4: Theorem list_rel_flat:
  !R l1 l2. LIST_REL (LIST_REL R) l1 l2 ⇒ LIST_REL R (FLAT l1) (FLAT l2) -/
theorem list_rel_flat {α β : Type} :
    ∀ (R : α → β → Prop) (l1 : List (List α)) (l2 : List (List β)),
      LIST_REL (LIST_REL R) l1 l2 → LIST_REL R (FLAT l1) (FLAT l2) := by
  intro R l1
  induction l1 with
  | nil => intro l2 h; cases l2 with
    | nil => trivial
    | cons _ _ => exact h.elim
  | cons a l1 ih =>
    intro l2 h
    cases l2 with
    | nil => exact h.elim
    | cons b l2 =>
      simp only [FLAT]
      exact Aux.LIST_REL_append R a b (FLAT l1) (FLAT l2) h.1 (ih l2 h.2)

/- HOL4: Theorem fst_triple[local]:
  (\ (x,y,z). x) = FST -/
theorem fst_triple {α β γ : Type} :
    (fun ((x, y, z) : α × β × γ) => x) = Prod.fst := by
  funext ⟨x, y, z⟩; rfl

/- HOL4: Theorem disjoint_image:
  !s1 s2 f. DISJOINT (IMAGE f s1) (IMAGE f s2) ⇒ DISJOINT s1 s2 -/
theorem disjoint_image {α β : Type} :
    ∀ (s1 s2 : set α) (f : α → β), DISJOINT (IMAGE f s1) (IMAGE f s2) → DISJOINT s1 s2 := by
  intro s1 s2 f h
  funext x
  apply propext
  constructor
  · intro hx
    have e := congrFun h (f x)
    have hh : INTER (IMAGE f s1) (IMAGE f s2) (f x) := ⟨⟨x, rfl, hx.1⟩, ⟨x, rfl, hx.2⟩⟩
    rw [e] at hh
    exact hh
  · intro hx; exact hx.elim

/- HOL4: Theorem sing_list[local]:
  !l. LENGTH l = 1 ⇔ ?x. l = [x] -/
theorem sing_list {α : Type} : ∀ (l : List α), (LENGTH l = 1 ↔ ∃ x, l = [x]) := by
  intro l
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp

/- HOL4: Theorem EVERY_LIST_REL[local]:
  EVERY (\x. f x y) l = LIST_REL (\x y. f x y) l (REPLICATE (LENGTH l) y)
  (Lean name EVERY_LIST_REL_local: the theory also has a later non-local theorem EVERY_LIST_REL) -/
theorem EVERY_LIST_REL_local {α β : Type} (f : α → β → Prop) (y : β) (l : List α) :
    EVERY (fun x => f x y) l ↔ LIST_REL (fun x y => f x y) l (REPLICATE (LENGTH l) y) := by
  induction l with
  | nil => simp [EVERY, LIST_REL, REPLICATE]
  | cons a l ih => simp only [EVERY, LENGTH, List.length_cons, REPLICATE, LIST_REL] at ih ⊢; rw [ih]

/- HOL4: Theorem v_unchanged[simp]:
  !tenv x. tenv with v := tenv.v = tenv -/
theorem v_unchanged {α : Type} : ∀ (tenv : type_env) (x : α), { tenv with v := tenv.v } = tenv := by
  intro tenv x; rfl

/- HOL4: Theorem check_dup_ctors_thm:
  check_dup_ctors (tvs,tn,condefs) = ALL_DISTINCT (MAP FST condefs) -/
theorem check_dup_ctors_thm (tvs : List tvarN) (tn : mlstring) (condefs : List (mlstring × List ast_t)) :
    check_dup_ctors (tvs, tn, condefs) ↔ ALL_DISTINCT (MAP Prod.fst condefs) := by
  simp only [check_dup_ctors]
  apply Eq.to_iff
  congr 1
  induction condefs with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨n, ts⟩ := a
    simp only [FOLDR, List.foldr_cons, MAP, List.map_cons] at ih ⊢
    rw [if_pos trivial, ih]

theorem _root_.Aux.conv_some_absurd {cm : ctMap} {st : stamp} {tvs' : List tvarN} {ts : List t}
    {ti : type_ident} (hok : ctMap_ok cm) (hl : FLOOKUP cm st = some (tvs', ts, ti))
    (hm : MEM ti prim_type_nums) (hne : ti ≠ Texn_num) : False := by
  cases st with
  | TypeStamp cn n pos => exact hok.2.2.1 cn n pos _ _ _ hl hm
  | ExnStamp ex => exact hne (hok.2.1 ex _ _ _ hl).2

theorem _root_.Aux.type_funs_Tfn :
    ∀ (bindings : List (varN × t)) (funs : List (varN × varN × exp)) (tenv : type_env)
      (tenvE : tenv_val_exp) (n : varN) (ty : t),
      type_funs tenv tenvE funs bindings → ALOOKUP bindings n = some ty → ∃ t1 t2, ty = Tfn t1 t2 := by
  intro bindings
  induction bindings with
  | nil => intro funs tenv tenvE n ty h hl; simp [ALOOKUP] at hl
  | cons b bs ih =>
    intro funs tenv tenvE n ty h hl
    cases h
    simp only [ALOOKUP] at hl
    split at hl
    · cases hl; exact ⟨_, _, rfl⟩
    · exact ih _ _ _ n ty ‹type_funs _ _ _ _› hl

theorem _root_.Aux.type_s_lookup {cm : ctMap} {envS : List (store_v v)} {tenvS : tenv_store} {n : Nat}
    {st : store_t} (hs : type_s cm envS tenvS) (hl : FLOOKUP tenvS n = some st) :
    ∃ sv, store_lookup n envS = some sv ∧ type_sv cm tenvS sv st := by
  obtain ⟨sv, hx⟩ := (hs n).1.1 ⟨st, hl⟩
  exact ⟨sv, hx, (hs n).2 st sv ⟨hl, hx⟩⟩

/- HOL4: Theorem prim_canonical_values_thm:
  (type_v tvs ctMap tenvS v Tint ∧ ctMap_ok ctMap ⇒ (∃n. v = Litv (IntLit n))) ∧
  (type_v tvs ctMap tenvS v Tchar ∧ ctMap_ok ctMap ⇒ (∃c. v = Litv (Char c))) ∧
  (type_v tvs ctMap tenvS v Tstring ∧ ctMap_ok ctMap ⇒ (∃s. v = Litv (StrLit s))) ∧
  (type_v tvs ctMap tenvS v Tword8 ∧ ctMap_ok ctMap ⇒ (∃n. v = Litv (Word8 n))) ∧
  (type_v tvs ctMap tenvS v Tword64 ∧ ctMap_ok ctMap ⇒ (∃n. v = Litv (Word64 n))) /\
  (type_v tvs ctMap tenvS v Tdouble /\ ctMap_ok ctMap ==> ∃n. v = Litv (Float64 n)) ∧
  (type_v tvs ctMap tenvS v (Ttup ts) ∧ ctMap_ok ctMap ⇒
   (∃vs. v = Conv NONE vs ∧ LENGTH ts = LENGTH vs)) ∧
  (type_v tvs ctMap tenvS v (Tfn t1 t2) ∧ ctMap_ok ctMap ⇒
   (∃env n e. v = Closure env n e) ∨
   (∃env funs n. v = Recclosure env funs n)) ∧
  (type_v tvs ctMap tenvS v (Tref t1) ∧ ctMap_ok ctMap ∧ type_s ctMap envS tenvS ⇒
   (∃n v2. v = Loc T n ∧ store_lookup n envS = SOME (Refv v2) ∧
           type_v 0 ctMap tenvS v2 t1)) ∧
  (type_v tvs ctMap tenvS v Tword8array ∧ ctMap_ok ctMap ∧ type_s ctMap envS tenvS ⇒
   (∃n ws. v = Loc T n ∧ store_lookup n envS = SOME (W8array ws) ∧
           FLOOKUP tenvS n = SOME W8array_t)) ∧
  (type_v tvs ctMap tenvS v (Tarray t) ∧ ctMap_ok ctMap ∧ type_s ctMap envS tenvS ⇒
   (∃n vs. v = Loc T n ∧ store_lookup n envS = SOME (Varray vs) ∧
           EVERY (\v. type_v 0 ctMap tenvS v t) vs ∧
           FLOOKUP tenvS n = SOME (Varray_t t))) ∧
  (type_v tvs ctMap tenvS v (Tvector t) ∧ ctMap_ok ctMap ⇒
   (?vs. v = Vectorv vs ∧ EVERY (\v. type_v tvs ctMap tenvS v t) vs)) -/
theorem prim_canonical_values_thm (tvs : Nat) (cm : ctMap) (tenvS : tenv_store) (x : v)
    (ts : List t) (t1 t2 : t) (envS : List (store_v v)) (ty : t) :
    (type_v tvs cm tenvS x Tint ∧ ctMap_ok cm → ∃ n, x = Litv (IntLit n)) ∧
    (type_v tvs cm tenvS x Tchar ∧ ctMap_ok cm → ∃ c, x = Litv (.Char c)) ∧
    (type_v tvs cm tenvS x Tstring ∧ ctMap_ok cm → ∃ s, x = Litv (StrLit s)) ∧
    (type_v tvs cm tenvS x Tword8 ∧ ctMap_ok cm → ∃ n, x = Litv (Word8 n)) ∧
    (type_v tvs cm tenvS x Tword64 ∧ ctMap_ok cm → ∃ n, x = Litv (Word64 n)) ∧
    (type_v tvs cm tenvS x Tdouble ∧ ctMap_ok cm → ∃ n, x = Litv (.Float64 n)) ∧
    (type_v tvs cm tenvS x (Ttup ts) ∧ ctMap_ok cm →
      ∃ vs, x = Conv none vs ∧ LENGTH ts = LENGTH vs) ∧
    (type_v tvs cm tenvS x (Tfn t1 t2) ∧ ctMap_ok cm →
      (∃ env n e, x = Closure env n e) ∨ (∃ env funs n, x = Recclosure env funs n)) ∧
    (type_v tvs cm tenvS x (Tref t1) ∧ ctMap_ok cm ∧ type_s cm envS tenvS →
      ∃ n v2, x = Loc True n ∧ store_lookup n envS = some (Refv v2) ∧ type_v 0 cm tenvS v2 t1) ∧
    (type_v tvs cm tenvS x Tword8array ∧ ctMap_ok cm ∧ type_s cm envS tenvS →
      ∃ n ws, x = Loc True n ∧ store_lookup n envS = some (W8array ws) ∧
        FLOOKUP tenvS n = some W8array_t) ∧
    (type_v tvs cm tenvS x (Tarray ty) ∧ ctMap_ok cm ∧ type_s cm envS tenvS →
      ∃ n vs, x = Loc True n ∧ store_lookup n envS = some (Varray vs) ∧
        EVERY (fun y => type_v 0 cm tenvS y ty) vs ∧ FLOOKUP tenvS n = some (Varray_t ty)) ∧
    (type_v tvs cm tenvS x (Tvector ty) ∧ ctMap_ok cm →
      ∃ vs, x = Vectorv vs ∧ EVERY (fun y => type_v tvs cm tenvS y ty) vs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h, hok⟩
    generalize hT : Tint = T at h
    cases h
    case lit_int => exact ⟨_, rfl⟩
    case conv_some =>
      simp only [Tint, t.Tapp.injEq] at hT
      obtain ⟨-, rfl⟩ := hT
      exact (Aux.conv_some_absurd hok ‹FLOOKUP cm _ = some _› (by decide) (by decide)).elim
    case recclosure =>
      obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
      simp [Tint, Tfn, Tint_num, Tfn_num] at hT
    all_goals simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num] at hT
  · rintro ⟨h, hok⟩
    generalize hT : Tchar = T at h
    cases h
    case lit_char => exact ⟨_, rfl⟩
    case conv_some =>
      simp only [Tchar, t.Tapp.injEq] at hT
      obtain ⟨-, rfl⟩ := hT
      exact (Aux.conv_some_absurd hok ‹FLOOKUP cm _ = some _› (by decide) (by decide)).elim
    case recclosure =>
      obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
      simp [Tchar, Tfn, Tchar_num, Tfn_num] at hT
    all_goals simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num] at hT
  · rintro ⟨h, hok⟩
    generalize hT : Tstring = T at h
    cases h
    case lit_str => exact ⟨_, rfl⟩
    case conv_some =>
      simp only [Tstring, t.Tapp.injEq] at hT
      obtain ⟨-, rfl⟩ := hT
      exact (Aux.conv_some_absurd hok ‹FLOOKUP cm _ = some _› (by decide) (by decide)).elim
    case recclosure =>
      obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
      simp [Tstring, Tfn, Tstring_num, Tfn_num] at hT
    all_goals simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num] at hT
  · rintro ⟨h, hok⟩
    generalize hT : Tword8 = T at h
    cases h
    case lit_word8 => exact ⟨_, rfl⟩
    case conv_some =>
      simp only [Tword8, t.Tapp.injEq] at hT
      obtain ⟨-, rfl⟩ := hT
      exact (Aux.conv_some_absurd hok ‹FLOOKUP cm _ = some _› (by decide) (by decide)).elim
    case recclosure =>
      obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
      simp [Tword8, Tfn, Tword8_num, Tfn_num] at hT
    all_goals simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num] at hT
  · rintro ⟨h, hok⟩
    generalize hT : Tword64 = T at h
    cases h
    case lit_word64 => exact ⟨_, rfl⟩
    case conv_some =>
      simp only [Tword64, t.Tapp.injEq] at hT
      obtain ⟨-, rfl⟩ := hT
      exact (Aux.conv_some_absurd hok ‹FLOOKUP cm _ = some _› (by decide) (by decide)).elim
    case recclosure =>
      obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
      simp [Tword64, Tfn, Tword64_num, Tfn_num] at hT
    all_goals simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num] at hT
  · rintro ⟨h, hok⟩
    generalize hT : Tdouble = T at h
    cases h
    case lit_float64 => exact ⟨_, rfl⟩
    case conv_some =>
      simp only [Tdouble, t.Tapp.injEq] at hT
      obtain ⟨-, rfl⟩ := hT
      exact (Aux.conv_some_absurd hok ‹FLOOKUP cm _ = some _› (by decide) (by decide)).elim
    case recclosure =>
      obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
      simp [Tdouble, Tfn, Tdouble_num, Tfn_num] at hT
    all_goals simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num] at hT
  · rintro ⟨h, hok⟩
    generalize hT : Ttup ts = T at h
    cases h
    case conv_none =>
      simp only [Ttup, t.Tapp.injEq, and_true] at hT
      subst hT
      exact ⟨_, rfl, (‹LENGTH _ = LENGTH _›).symm⟩
    case conv_some =>
      simp only [Ttup, t.Tapp.injEq] at hT
      obtain ⟨-, rfl⟩ := hT
      exact (Aux.conv_some_absurd hok ‹FLOOKUP cm _ = some _› (by decide) (by decide)).elim
    case recclosure =>
      obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
      simp [Ttup, Tfn, Ttup_num, Tfn_num] at hT
    all_goals simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num] at hT
  · rintro ⟨h, hok⟩
    generalize hT : Tfn t1 t2 = T at h
    cases h
    case closure => exact Or.inl ⟨_, _, _, rfl⟩
    case recclosure => exact Or.inr ⟨_, _, _, rfl⟩
    case conv_some =>
      simp only [Tfn, t.Tapp.injEq] at hT
      obtain ⟨-, rfl⟩ := hT
      exact (Aux.conv_some_absurd hok ‹FLOOKUP cm _ = some _› (by decide) (by decide)).elim
    all_goals simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num] at hT
  · rintro ⟨h, hok, hs⟩
    generalize hT : Tref t1 = T at h
    cases h
    case loc_ref n ty' hc hl =>
      simp only [Tref, t.Tapp.injEq, List.cons.injEq, and_true] at hT
      subst hT
      obtain ⟨sv, hx, htv⟩ := Aux.type_s_lookup hs hl
      cases sv <;> simp only [type_sv] at htv
      exact ⟨n, _, rfl, hx, htv⟩
    case conv_some =>
      simp only [Tref, t.Tapp.injEq] at hT
      obtain ⟨-, rfl⟩ := hT
      exact (Aux.conv_some_absurd hok ‹FLOOKUP cm _ = some _› (by decide) (by decide)).elim
    case recclosure =>
      obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
      simp [Tref, Tfn, Tref_num, Tfn_num] at hT
    all_goals simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num] at hT
  · rintro ⟨h, hok, hs⟩
    generalize hT : Tword8array = T at h
    cases h
    case loc_w8array n hl =>
      obtain ⟨sv, hx, htv⟩ := Aux.type_s_lookup hs hl
      cases sv <;> simp only [type_sv] at htv
      exact ⟨n, _, rfl, hx, hl⟩
    case conv_some =>
      simp only [Tword8array, t.Tapp.injEq] at hT
      obtain ⟨-, rfl⟩ := hT
      exact (Aux.conv_some_absurd hok ‹FLOOKUP cm _ = some _› (by decide) (by decide)).elim
    case recclosure =>
      obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
      simp [Tword8array, Tfn, Tword8array_num, Tfn_num] at hT
    all_goals simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num] at hT
  · rintro ⟨h, hok, hs⟩
    generalize hT : Tarray ty = T at h
    cases h
    case loc_varray n ty' hc hl =>
      simp only [Tarray, t.Tapp.injEq, List.cons.injEq, and_true] at hT
      subst hT
      obtain ⟨sv, hx, htv⟩ := Aux.type_s_lookup hs hl
      cases sv <;> simp only [type_sv] at htv
      exact ⟨n, _, rfl, hx, htv, hl⟩
    case conv_some =>
      simp only [Tarray, t.Tapp.injEq] at hT
      obtain ⟨-, rfl⟩ := hT
      exact (Aux.conv_some_absurd hok ‹FLOOKUP cm _ = some _› (by decide) (by decide)).elim
    case recclosure =>
      obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
      simp [Tarray, Tfn, Tarray_num, Tfn_num] at hT
    all_goals simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num] at hT
  · rintro ⟨h, hok⟩
    generalize hT : Tvector ty = T at h
    cases h
    case vectorv vs ty' hc hm =>
      simp only [Tvector, t.Tapp.injEq, List.cons.injEq, and_true] at hT
      subst hT
      exact ⟨vs, rfl, (Aux.PartB_EVERY_iff _ _).2 hm⟩
    case conv_some =>
      simp only [Tvector, t.Tapp.injEq] at hT
      obtain ⟨-, rfl⟩ := hT
      exact (Aux.conv_some_absurd hok ‹FLOOKUP cm _ = some _› (by decide) (by decide)).elim
    case recclosure =>
      obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
      simp [Tvector, Tfn, Tvector_num, Tfn_num] at hT
    all_goals simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num] at hT

theorem _root_.Aux.inv_conv {tvs : Nat} {cm : ctMap} {tenvS : tenv_store} {x : v} {ts : List t}
    {ti : type_ident} {st0 : stamp} {a : List tvarN} {b : List t} (hok : ctMap_ok cm)
    (hl0 : FLOOKUP cm st0 = some (a, b, ti)) (h : type_v tvs cm tenvS x (Tapp ts ti)) :
    ∃ st vs tvs' ts0, x = Conv (some st) vs ∧ FLOOKUP cm st = some (tvs', ts0, ti) ∧
      LENGTH vs = LENGTH (MAP (type_subst (FUPDATE_LIST FEMPTY (REVERSE (ZIP (tvs', ts))))) ts0) ∧
      (∀ i, i < LENGTH vs → type_v tvs cm tenvS (EL i vs)
        (EL i (MAP (type_subst (FUPDATE_LIST FEMPTY (REVERSE (ZIP (tvs', ts))))) ts0))) := by
  generalize hT : Tapp ts ti = T at h
  cases h
  case conv_some =>
    simp only [t.Tapp.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    clear hl0
    exact ⟨_, _, _, _, rfl, ‹FLOOKUP cm _ = some _›, ‹LENGTH _ = LENGTH (MAP _ _)›, ‹∀ i, i < _ → _›⟩
  case recclosure =>
    obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
    simp only [Tfn, t.Tapp.injEq] at hT
    obtain ⟨-, rfl⟩ := hT
    exact (Aux.conv_some_absurd hok hl0 (by decide) (by decide)).elim
  all_goals
    simp only [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, t.Tapp.injEq] at hT
    obtain ⟨-, rfl⟩ := hT
    exact (Aux.conv_some_absurd hok hl0 (by decide) (by decide)).elim

theorem _root_.Aux.bool_stamp {cm : ctMap} {st : stamp} {tvs' : List tvarN} {ts : List t}
    (hok : ctMap_ok cm) (hb : ctMap_has_bools cm) (hl : FLOOKUP cm st = some (tvs', ts, Tbool_num)) :
    (st = TypeStamp (mlit "True") bool_type_num 1 ∨ st = TypeStamp (mlit "False") bool_type_num 0) ∧
      ts = [] := by
  have hst := hok.2.2.2 _ _ _ _ _ _ _ ⟨hl, hb.1⟩
  cases st with
  | ExnStamp _ => simp [same_type] at hst
  | TypeStamp cn n pos =>
    simp only [same_type] at hst
    subst hst
    by_cases h1 : (cn, pos) = (mlit "True", 1)
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rw [hb.1] at hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      exact ⟨Or.inl rfl, hl.2.1.symm⟩
    · by_cases h2 : (cn, pos) = (mlit "False", 0)
      · simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        rw [hb.2.1] at hl
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        exact ⟨Or.inr rfl, hl.2.1.symm⟩
      · rw [hb.2.2 cn pos ⟨h1, h2⟩] at hl; cases hl

theorem _root_.Aux.Boolv_cases (tvs : Nat) (cm : ctMap) (tenvS : tenv_store) (x : v)
    (h : type_v tvs cm tenvS x (Tapp [] Tbool_num)) (hok : ctMap_ok cm) (hb : ctMap_has_bools cm) :
    x = Boolv True ∨ x = Boolv False := by
  generalize hT : Tapp [] Tbool_num = T at h
  cases h
  case conv_some =>
    simp only [t.Tapp.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    obtain ⟨hst, rfl⟩ := Aux.bool_stamp hok hb ‹FLOOKUP cm _ = some _›
    have hlen := ‹LENGTH _ = LENGTH (MAP _ [])›
    simp at hlen
    subst hlen
    rcases hst with rfl | rfl
    · left; simp [Boolv]
    · right; simp [Boolv]
  case recclosure =>
    obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
    simp [Tfn, Tbool_num, Tfn_num] at hT
  all_goals simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num, Tbool_num] at hT

theorem _root_.Aux.list_stamp {cm : ctMap} {st : stamp} {tvs' : List tvarN} {ts : List t}
    (hok : ctMap_ok cm) (hb : ctMap_has_lists cm) (hl : FLOOKUP cm st = some (tvs', ts, Tlist_num)) :
    (st = TypeStamp (mlit "[]") list_type_num 0 ∧ tvs' = [mlit "'a"] ∧ ts = []) ∨
    (st = TypeStamp (mlit "::") list_type_num 1 ∧ tvs' = [mlit "'a"] ∧
      ts = [Tvar (mlit "'a"), Tlist (Tvar (mlit "'a"))]) := by
  have hst := hok.2.2.2 _ _ _ _ _ _ _ ⟨hl, hb.1⟩
  cases st with
  | ExnStamp _ => simp [same_type] at hst
  | TypeStamp cn n pos =>
    simp only [same_type] at hst
    subst hst
    by_cases h1 : (cn, pos) = (mlit "::", 1)
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rw [hb.2.1] at hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      exact Or.inr ⟨rfl, hl.1.symm, hl.2.1.symm⟩
    · by_cases h2 : (cn, pos) = (mlit "[]", 0)
      · simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        rw [hb.1] at hl
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        exact Or.inl ⟨rfl, hl.1.symm, hl.2.1.symm⟩
      · rw [hb.2.2 cn pos ⟨h1, h2⟩] at hl; cases hl

theorem _root_.Aux.has_lists_aux {tvs : Nat} {cm : ctMap} {tenvS : tenv_store} {x : v} {T : t}
    (h : type_v tvs cm tenvS x T) : ctMap_ok cm → ctMap_has_lists cm →
    ∀ t3, T = Tlist t3 →
      ∃ vs, v_to_list x = some vs ∧
        EVERY (fun y => type_v tvs cm tenvS y t3) vs ∧
        (t3 = Tchar → ∃ vs, v_to_char_list x = some vs) ∧
        (t3 = Tstring → ∃ str, vs_to_string vs = some str) := by
  induction h
  case conv_some tvs cm tenvS vs tvs' st ts' ts ti h1 h2 h3 h4 h5 ih =>
    intro hok hls t3 hT
    simp only [Tlist, t.Tapp.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    rcases Aux.list_stamp hok hls h5 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp at h3
      subst h3
      refine ⟨[], ?_, ?_, ?_, ?_⟩
      · simp [v_to_list]
      · simp [EVERY]
      · intro _; simp [v_to_char_list]
      · intro _; simp [vs_to_string]
    · rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vs⟩⟩⟩
      · simp at h3
      · simp at h3
      · have e1 : type_v tvs cm tenvS v1 t3 := by
          have := h4 0 (by simp)
          simpa [EL, HD, TL, typeSystem.type_subst, FUPDATE_LIST, FUPDATE, FLOOKUP, FEMPTY, ZIP]
            using this
        obtain ⟨vs2, hv2, hev, hc, hs⟩ := ih 1 (by simp) hok hls t3
          (by simp [EL, HD, TL, typeSystem.type_subst, FUPDATE_LIST, FUPDATE, FLOOKUP, FEMPTY, ZIP,
            Tlist])
        simp only [EL, HD, TL] at hv2 hc
        refine ⟨v1 :: vs2, by simp [v_to_list, hv2], by simp only [EVERY]; exact ⟨e1, hev⟩, ?_, ?_⟩
        · intro hc3
          subst hc3
          obtain ⟨c, rfl⟩ := (prim_canonical_values_thm tvs cm tenvS v1 [] Tint Tint [] Tint).2.1 ⟨e1, hok⟩
          obtain ⟨cs, hcs⟩ := hc rfl
          simp [v_to_char_list, hcs]
        · intro hs3
          subst hs3
          obtain ⟨s, rfl⟩ := (prim_canonical_values_thm tvs cm tenvS v1 [] Tint Tint [] Tint).2.2.1 ⟨e1, hok⟩
          obtain ⟨str, hstr⟩ := hs rfl
          simp [vs_to_string, hstr]
      · simp at h3
  case recclosure =>
    intro _ _ t3 hT
    obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
    simp [Tfn, Tlist, Tlist_num, Tfn_num] at hT
  all_goals
    intro _ _ t3 hT
    simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num, Tlist, Tlist_num] at hT

/- HOL4: Theorem has_lists_v_to_list[local]:
  !ctMap tvs tenvS t3.
    ctMap_ok ctMap ∧
    ctMap_has_lists ctMap ∧
    type_v tvs ctMap tenvS v (Tlist t3)
    ⇒
    ?vs. v_to_list v = SOME vs ∧
         EVERY (\v. type_v tvs ctMap tenvS v t3) vs ∧
         (t3 = Tchar ⇒ ?vs. v_to_char_list v = SOME vs) ∧
         (t3 = Tstring ⇒ ∃str. vs_to_string vs = SOME str) -/
theorem has_lists_v_to_list (x : v) :
    ∀ (cm : ctMap) (tvs : Nat) (tenvS : tenv_store) (t3 : t),
      ctMap_ok cm ∧ ctMap_has_lists cm ∧ type_v tvs cm tenvS x (Tlist t3) →
      ∃ vs, v_to_list x = some vs ∧
        EVERY (fun y => type_v tvs cm tenvS y t3) vs ∧
        (t3 = Tchar → ∃ vs, v_to_char_list x = some vs) ∧
        (t3 = Tstring → ∃ str, vs_to_string vs = some str) := by
  intro cm tvs tenvS t3 ⟨hok, hls, h⟩
  exact Aux.has_lists_aux h hok hls t3 rfl

/- HOL4: Theorem ctor_canonical_values_thm:
  (type_v tvs ctMap tenvS v Tbool ∧ ctMap_ok ctMap ∧ ctMap_has_bools ctMap ⇒
   (∃b. v = Boolv b)) /\
  (type_v tvs ctMap tenvS v (Tlist t) ∧ ctMap_ok ctMap ∧ ctMap_has_lists ctMap ⇒
   ?vs.
     v_to_list v = SOME vs ∧
     EVERY (\v. type_v tvs ctMap tenvS v t) vs ∧
     (t = Tchar ⇒ ?vs. v_to_char_list v = SOME vs) ∧
     (t = Tstring ⇒ ∃str. vs_to_string vs = SOME str)) ∧
  (type_v tvs ctMap tenvS v (Tapp ts ti) ∧
   ctMap_ok ctMap ∧
   FLOOKUP ctMap stamp = SOME (tvs',ts',ti) ⇒
   (?cn n pos vs. same_type stamp (TypeStamp cn n pos) ∧
     v = Conv (SOME (TypeStamp cn n pos)) vs) ∨
   (?n vs. same_type stamp (ExnStamp n) ∧ v = Conv (SOME (ExnStamp n)) vs)) -/
theorem ctor_canonical_values_thm (tvs : Nat) (cm : ctMap) (tenvS : tenv_store) (x : v) (ty : t)
    (ts : List t) (ti : type_ident) (sp : stamp) (tvs' : List tvarN) (ts' : List t) :
    (type_v tvs cm tenvS x Tbool ∧ ctMap_ok cm ∧ ctMap_has_bools cm → ∃ b, x = Boolv b) ∧
    (type_v tvs cm tenvS x (Tlist ty) ∧ ctMap_ok cm ∧ ctMap_has_lists cm →
      ∃ vs, v_to_list x = some vs ∧
        EVERY (fun y => type_v tvs cm tenvS y ty) vs ∧
        (ty = Tchar → ∃ vs, v_to_char_list x = some vs) ∧
        (ty = Tstring → ∃ str, vs_to_string vs = some str)) ∧
    (type_v tvs cm tenvS x (Tapp ts ti) ∧ ctMap_ok cm ∧ FLOOKUP cm sp = some (tvs', ts', ti) →
      (∃ cn n pos vs, same_type sp (TypeStamp cn n pos) ∧ x = Conv (some (TypeStamp cn n pos)) vs) ∨
      (∃ n vs, same_type sp (ExnStamp n) ∧ x = Conv (some (ExnStamp n)) vs)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨h, hok, hb⟩
    rcases Aux.Boolv_cases tvs cm tenvS x h hok hb with e | e
    · exact ⟨_, e⟩
    · exact ⟨_, e⟩
  · intro ⟨h, hok, hls⟩
    exact Aux.has_lists_aux h hok hls ty rfl
  · intro ⟨h, hok, hsp⟩
    obtain ⟨st, vs, tvs2, ts0, rfl, hst, -, -⟩ := Aux.inv_conv hok hsp h
    have hsame := hok.2.2.2 _ _ _ _ _ _ _ ⟨hsp, hst⟩
    cases st with
    | TypeStamp cn n pos => exact Or.inl ⟨cn, n, pos, vs, hsame, rfl⟩
    | ExnStamp n => exact Or.inr ⟨n, vs, hsame, rfl⟩

/- HOL4: Theorem same_type_refl[local]:
  !t. same_type t t -/
theorem same_type_refl : ∀ (sp : stamp), same_type sp sp := by
  intro sp; cases sp <;> simp [same_type]

theorem _root_.Aux.LIST_REL_of_EL {α β : Type} [Nonempty α] [Nonempty β] (R : α → β → Prop) :
    ∀ (l1 : List α) (l2 : List β), LENGTH l1 = LENGTH l2 →
      (∀ i, i < LENGTH l1 → R (EL i l1) (EL i l2)) → LIST_REL R l1 l2
  | [], [], _, _ => trivial
  | a :: l1, b :: l2, hl, h =>
    ⟨h 0 (by simp), Aux.LIST_REL_of_EL R l1 l2 (by simp at hl; exact hl)
      (fun i hi => h (i + 1) (by simp; omega))⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem _root_.Aux.inv_loc {tvs : Nat} {cm : ctMap} {tenvS : tenv_store} {x : v} {ts : List t}
    {ti : type_ident} (hok : ctMap_ok cm) (h : type_v tvs cm tenvS x (Tapp ts ti))
    (hti : ti = Tref_num ∨ ti = Tword8array_num ∨ ti = Tarray_num) : ∃ n, x = Loc True n := by
  generalize hT : Tapp ts ti = T at h
  cases h
  case loc_ref => exact ⟨_, rfl⟩
  case loc_w8array => exact ⟨_, rfl⟩
  case loc_varray => exact ⟨_, rfl⟩
  case conv_some =>
    simp only [t.Tapp.injEq] at hT
    obtain ⟨-, rfl⟩ := hT
    exact (Aux.conv_some_absurd hok ‹FLOOKUP cm _ = some _›
      (by rcases hti with h | h | h <;> rw [h] <;> decide)
      (by rcases hti with h | h | h <;> rw [h] <;> decide)).elim
  case recclosure =>
    obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
    simp only [Tfn, t.Tapp.injEq] at hT
    obtain ⟨-, rfl⟩ := hT
    rcases hti with h | h | h <;> simp [Tfn_num, Tref_num, Tword8array_num, Tarray_num] at h
  all_goals
    simp only [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tvector,
      t.Tapp.injEq] at hT
    obtain ⟨-, rfl⟩ := hT
    rcases hti with h | h | h <;> simp [Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num,
      Tdouble_num, Ttup_num, Tfn_num, Tvector_num, Tref_num, Tword8array_num, Tarray_num] at h

theorem _root_.Aux.inv_tup {tvs : Nat} {cm : ctMap} {tenvS : tenv_store} {x : v} {ts : List t}
    (hok : ctMap_ok cm) (h : type_v tvs cm tenvS x (Ttup ts)) :
    ∃ vs, x = Conv none vs ∧ LENGTH vs = LENGTH ts ∧
      ∀ i, i < LENGTH vs → type_v tvs cm tenvS (EL i vs) (EL i ts) := by
  generalize hT : Ttup ts = T at h
  cases h
  case conv_none =>
    simp only [Ttup, t.Tapp.injEq, and_true] at hT
    subst hT
    exact ⟨_, rfl, ‹LENGTH _ = LENGTH _›, ‹∀ i, i < _ → _›⟩
  case conv_some =>
    simp only [Ttup, t.Tapp.injEq] at hT
    obtain ⟨-, rfl⟩ := hT
    exact (Aux.conv_some_absurd hok ‹FLOOKUP cm _ = some _› (by decide) (by decide)).elim
  case recclosure =>
    obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
    simp [Ttup, Tfn, Ttup_num, Tfn_num] at hT
  all_goals simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num] at hT

theorem _root_.Aux.eq_same_type_aux (tvs : Nat) (cm : ctMap) (tenvS : tenv_store) (hok : ctMap_ok cm) :
    ∀ N : Nat,
      (∀ v1 v2 ty, sizeOf v1 < N → type_v tvs cm tenvS v1 ty → type_v tvs cm tenvS v2 ty →
        do_eq v1 v2 ≠ Eq_type_error) ∧
      (∀ vs1 vs2 ts, sizeOf vs1 < N → LIST_REL (type_v tvs cm tenvS) vs1 ts →
        LIST_REL (type_v tvs cm tenvS) vs2 ts → do_eq_list vs1 vs2 ≠ Eq_type_error) := by
  intro N
  induction N with
  | zero => exact ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    constructor
    · intro v1 v2 ty hs h1 h2
      have pc := prim_canonical_values_thm tvs cm tenvS v2
      cases h1
      case lit_int =>
        obtain ⟨m, rfl⟩ := (pc [] Tint Tint [] Tint).1 ⟨h2, hok⟩; simp [do_eq, lit_same_type]
      case lit_char =>
        obtain ⟨m, rfl⟩ := (pc [] Tint Tint [] Tint).2.1 ⟨h2, hok⟩; simp [do_eq, lit_same_type]
      case lit_str =>
        obtain ⟨m, rfl⟩ := (pc [] Tint Tint [] Tint).2.2.1 ⟨h2, hok⟩; simp [do_eq, lit_same_type]
      case lit_word8 =>
        obtain ⟨m, rfl⟩ := (pc [] Tint Tint [] Tint).2.2.2.1 ⟨h2, hok⟩; simp [do_eq, lit_same_type]
      case lit_word64 =>
        obtain ⟨m, rfl⟩ := (pc [] Tint Tint [] Tint).2.2.2.2.1 ⟨h2, hok⟩; simp [do_eq, lit_same_type]
      case lit_float64 =>
        obtain ⟨m, rfl⟩ := (pc [] Tint Tint [] Tint).2.2.2.2.2.1 ⟨h2, hok⟩; simp [do_eq, lit_same_type]
      case conv_some =>
        rename_i vs1 tvs1 st1 ts' ts1 ti _ _ _ _ _
        have hfl : FLOOKUP cm st1 = some (tvs1, ts1, ti) := ‹_›
        have hlen : LENGTH vs1 =
          LENGTH (MAP (type_subst (FUPDATE_LIST FEMPTY (REVERSE (ZIP (tvs1, ts'))))) ts1) := ‹_›
        have hel : ∀ i, i < LENGTH vs1 → type_v tvs cm tenvS (EL i vs1)
          (EL i (MAP (type_subst (FUPDATE_LIST FEMPTY (REVERSE (ZIP (tvs1, ts'))))) ts1)) := ‹_›
        obtain ⟨st2, vs2, tvs2, ts2, rfl, hfl2, hlen2, hel2⟩ := Aux.inv_conv hok hfl h2
        simp only [do_eq]
        by_cases hc : some st1 = some st2 ∧ LENGTH vs1 = LENGTH vs2
        · rw [if_pos hc]
          obtain ⟨he, hl⟩ := hc
          simp only [Option.some.injEq] at he
          subst he
          rw [hfl] at hfl2
          simp only [Option.some.injEq, Prod.mk.injEq] at hfl2
          obtain ⟨rfl, rfl, -⟩ := hfl2
          exact ih.2 vs1 vs2 _ (by simp at hs; omega)
            (Aux.LIST_REL_of_EL _ _ _ hlen hel) (Aux.LIST_REL_of_EL _ _ _ hlen2 hel2)
        · rw [if_neg hc]
          have hct : ctor_same_type (some st1) (some st2) := by
            simp only [ctor_same_type]; exact hok.2.2.2 _ _ _ _ _ _ _ ⟨hfl, hfl2⟩
          rw [if_pos hct]; simp
      case conv_none =>
        rename_i vs1 ts _ _
        have hlen : LENGTH vs1 = LENGTH ts := ‹_›
        have hel : ∀ i, i < LENGTH vs1 → type_v tvs cm tenvS (EL i vs1) (EL i ts) := ‹_›
        obtain ⟨vs2, rfl, hlen2, hel2⟩ := Aux.inv_tup hok h2
        simp only [do_eq]
        have hc : LENGTH vs1 = LENGTH vs2 := hlen.trans hlen2.symm
        rw [if_pos (by constructor <;> first | rfl | trivial | exact hc)]
        exact ih.2 vs1 vs2 ts (by simp at hs; omega)
          (Aux.LIST_REL_of_EL _ _ _ hlen hel) (Aux.LIST_REL_of_EL _ _ _ hlen2 hel2)
      case closure =>
        rcases (pc [] _ _ [] Tint).2.2.2.2.2.2.2.1 ⟨h2, hok⟩ with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
          simp [do_eq]
      case recclosure =>
        obtain ⟨t1, t2, rfl⟩ := Aux.type_funs_Tfn _ _ _ _ _ _ ‹type_funs _ _ _ _› ‹ALOOKUP _ _ = some _›
        rcases (pc [] t1 t2 [] Tint).2.2.2.2.2.2.2.1 ⟨h2, hok⟩ with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
          simp [do_eq]
      case loc_ref =>
        obtain ⟨m, rfl⟩ := Aux.inv_loc hok h2 (Or.inl rfl); simp [do_eq]
      case loc_w8array =>
        obtain ⟨m, rfl⟩ := Aux.inv_loc hok h2 (Or.inr (Or.inl rfl)); simp [do_eq]
      case loc_varray =>
        obtain ⟨m, rfl⟩ := Aux.inv_loc hok h2 (Or.inr (Or.inr rfl)); simp [do_eq]
      case vectorv =>
        rename_i vs1 ty' _ _
        have hm : ∀ x, MEM x vs1 → type_v tvs cm tenvS x ty' := ‹_›
        obtain ⟨vs2, rfl, hev2⟩ := (pc [] Tint Tint [] ty').2.2.2.2.2.2.2.2.2.2.2 ⟨h2, hok⟩
        simp only [do_eq]
        by_cases hl : LENGTH vs1 = LENGTH vs2
        · rw [if_pos hl]
          refine ih.2 vs1 vs2 (REPLICATE (LENGTH vs1) ty') (by simp at hs; omega)
            ((EVERY_LIST_REL_local _ _ _).1 ((Aux.PartB_EVERY_iff _ _).2 hm)) ?_
          rw [hl]; exact (EVERY_LIST_REL_local _ _ _).1 hev2
        · rw [if_neg hl]; simp
    · intro vs1 vs2 ts hs h1 h2
      rcases vs1 with _ | ⟨x, xs⟩ <;> rcases ts with _ | ⟨t0, ts⟩ <;> simp only [LIST_REL] at h1 <;>
        rcases vs2 with _ | ⟨y, ys⟩ <;> simp only [LIST_REL] at h2
      · simp [do_eq_list]
      · have e1 := ih.1 x y t0 (by simp at hs; omega) h1.1 h2.1
        simp only [do_eq_list]
        cases hxy : do_eq x y with
        | Eq_type_error => exact absurd hxy e1
        | Eq_val r =>
          simp only
          by_cases hr : r
          · rw [if_neg (not_not.mpr hr)]; exact ih.2 xs ys ts (by simp at hs; omega) h1.2 h2.2
          · rw [if_pos hr]; simp

/- HOL4: Theorem eq_same_type[local]:
  (!v1 v2 tvs ctMap cns tenvS t.
     ctMap_ok ctMap ∧
     type_v tvs ctMap tenvS v1 t ∧
     type_v tvs ctMap tenvS v2 t
     ⇒
     do_eq v1 v2 ≠ Eq_type_error) ∧
  (!vs1 vs2 tvs ctMap cns tenvS ts.
     ctMap_ok ctMap ∧
     LIST_REL (type_v tvs ctMap tenvS) vs1 ts ∧
     LIST_REL (type_v tvs ctMap tenvS) vs2 ts
     ⇒
     do_eq_list vs1 vs2 ≠ Eq_type_error)
  (the unused bound variables cns have unconstrained types: type variables α and β) -/
theorem eq_same_type {α β : Type} :
    (∀ (v1 v2 : v) (tvs : Nat) (cm : ctMap) (cns : α) (tenvS : tenv_store) (ty : t),
      ctMap_ok cm ∧ type_v tvs cm tenvS v1 ty ∧ type_v tvs cm tenvS v2 ty →
      do_eq v1 v2 ≠ Eq_type_error) ∧
    (∀ (vs1 vs2 : List v) (tvs : Nat) (cm : ctMap) (cns : β) (tenvS : tenv_store) (ts : List t),
      ctMap_ok cm ∧ LIST_REL (type_v tvs cm tenvS) vs1 ts ∧ LIST_REL (type_v tvs cm tenvS) vs2 ts →
      do_eq_list vs1 vs2 ≠ Eq_type_error) := by
  constructor
  · intro v1 v2 tvs cm cns tenvS ty ⟨hok, h1, h2⟩
    exact (Aux.eq_same_type_aux tvs cm tenvS hok (sizeOf v1 + 1)).1 v1 v2 ty (Nat.lt_succ_self _) h1 h2
  · intro vs1 vs2 tvs cm cns tenvS ts ⟨hok, h1, h2⟩
    exact (Aux.eq_same_type_aux tvs cm tenvS hok (sizeOf vs1 + 1)).2 vs1 vs2 ts (Nat.lt_succ_self _) h1 h2

/- HOL4: Theorem type_env_conv_thm[local]:
  ∀ctMap envC tenvC.
    nsAll2 (type_ctor ctMap) envC tenvC ⇒
    ∀cn tvs ts tn ti.
      (nsLookup tenvC cn = SOME (tvs,ts,ti) ⇒
       ?cn' stamp.
         nsLookup envC cn = SOME (LENGTH ts,stamp) ∧
         FLOOKUP ctMap stamp = SOME (tvs, ts, ti)) ∧
      (nsLookup tenvC cn = NONE ⇒ nsLookup envC cn = NONE)
  (cn' and tn are unused, with unconstrained types α and β; the namespace is polymorphic in
  its module and name types m n) -/
theorem type_env_conv_thm {α β m n κ τ σ υ : Type} [Nonempty α] :
    ∀ (cm : fmap κ (τ × List σ × υ)) (envC : «namespace» m n (Nat × κ))
      (tenvC : «namespace» m n (τ × List σ × υ)),
      nsAll2 (type_ctor cm) envC tenvC →
      ∀ (cn : «namespace».id m n) (tvs : τ) (ts : List σ) (tn : β) (ti : υ),
        (nsLookup tenvC cn = some (tvs, ts, ti) →
          ∃ (cn' : α) (sp : κ),
            nsLookup envC cn = some (LENGTH ts, sp) ∧ FLOOKUP cm sp = some (tvs, ts, ti)) ∧
        (nsLookup tenvC cn = none → nsLookup envC cn = none) := by
  intro cm envC tenvC h cn tvs ts tn ti
  obtain ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ := h
  constructor
  · intro hl
    obtain ⟨⟨k, sp⟩, he, hr⟩ := h2 cn (tvs, ts, ti) hl
    simp only [type_ctor] at hr
    exact ⟨Classical.choice ‹Nonempty α›, sp, by rw [he, hr.2], hr.1⟩
  · intro hl
    cases he : nsLookup envC cn with
    | none => rfl
    | some x =>
      obtain ⟨y, hy, _⟩ := h1 cn x he
      rw [hl] at hy; cases hy

/- HOL4: Theorem type_funs_fst[local]:
  !tenv tenvE funs tenv'.
    type_funs tenv tenvE funs tenv'
    ⇒
    MAP FST funs = MAP FST tenv' -/
theorem type_funs_fst :
    ∀ (tenv : type_env) (tenvE : tenv_val_exp) (funs : List (varN × varN × exp))
      (tenv' : List (varN × t)),
      type_funs tenv tenvE funs tenv' → MAP Prod.fst funs = MAP Prod.fst tenv' := by
  intro tenv tenvE funs
  induction funs with
  | nil => intro tenv' h; cases h; rfl
  | cons f funs ih =>
    intro tenv' h
    cases h
    have := ih _ ‹type_funs _ _ _ _›
    simp only [MAP] at this ⊢
    simp only [List.map_cons, this]

theorem _root_.Aux.type_all_env_v {cm : ctMap} {tenvS : tenv_store} {env : sem_env v}
    {tenv : type_env} (h : type_all_env cm tenvS env tenv) :
    nsAll2 (fun _ _ _ => True) env.v tenv.v ∧
    (∀ i x y, nsLookup env.v i = some x → nsLookup tenv.v i = some y →
      type_v y.1 cm tenvS x y.2) := by
  have h1 := h.2.1
  have h2 := h.2.2
  refine ⟨⟨⟨fun i x1 hx => ?_, h1.2⟩, ⟨fun i x1 hx => ?_, h2.2⟩⟩, ?_⟩
  · obtain ⟨x2, hx2, -⟩ := h1.1 i x1 hx; exact ⟨x2, hx2, trivial⟩
  · obtain ⟨x2, hx2, -⟩ := h2.1 i x1 hx; exact ⟨x2, hx2, trivial⟩
  · intro i x ⟨a, b⟩ hx hy
    obtain ⟨x2, hx2, hr⟩ := h1.1 i x hx
    rw [hy] at hx2
    cases hx2
    exact hr

theorem _root_.Aux.ALOOKUP_some_MEM_fst {α β : Type} :
    ∀ (l : List (α × β)) (k : α) (x : β), ALOOKUP l k = some x → MEM k (MAP Prod.fst l)
  | [], k, x, h => by simp [ALOOKUP] at h
  | (a, b) :: l, k, x, h => by
    simp only [ALOOKUP] at h
    split at h
    · rename_i hk; simp [hk]
    · simp [Aux.ALOOKUP_some_MEM_fst l k x h]

/- HOL4: Theorem type_recfun_env_help[local]:
  ∀fn funs funs' ctMap tenv bindings tenvE env tenvS tvs bindings'.
    ALL_DISTINCT (MAP FST funs') ∧
    tenv_ok tenv ∧
    type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
    tenv_val_exp_ok tenvE ∧
    num_tvs tenvE = 0 ∧
    (!fn t. (ALOOKUP bindings fn = SOME t) ⇒ (ALOOKUP bindings' fn = SOME t)) ∧
    type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs tenvE)) funs' bindings' ∧
    type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs tenvE)) funs bindings
    ⇒
    LIST_REL (λ(x,y) (x',y'). x = x' ∧ (λ(tvs,t). type_v tvs ctMap tenvS y t) y')
             (MAP (λ(fn,n,e). (fn,Recclosure env funs' fn)) funs)
             (MAP (λ(x,t). (x,tvs,t)) bindings)
  (the outermost bound fn is unused, with unconstrained type α) -/
theorem type_recfun_env_help {α : Type} :
    ∀ (fnm : α) (funs funs' : List (varN × varN × exp)) (cm : ctMap) (tenv : type_env)
      (bindings : List (varN × t)) (tenvE : tenv_val_exp) (env : sem_env v) (tenvS : tenv_store)
      (tvs : Nat) (bindings' : List (varN × t)),
      ALL_DISTINCT (MAP Prod.fst funs') ∧
      tenv_ok tenv ∧
      type_all_env cm tenvS env { tenv with v := add_tenvE tenvE tenv.v } ∧
      tenv_val_exp_ok tenvE ∧
      num_tvs tenvE = 0 ∧
      (∀ fnm ty, ALOOKUP bindings fnm = some ty → ALOOKUP bindings' fnm = some ty) ∧
      type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs tenvE)) funs' bindings' ∧
      type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs tenvE)) funs bindings →
      LIST_REL (fun ((x, y) : varN × v) ((x', y') : varN × Nat × t) =>
          x = x' ∧ (fun ((tvs, ty) : Nat × t) => type_v tvs cm tenvS y ty) y')
        (MAP (fun ((fnm, n, e) : varN × varN × exp) => (fnm, Recclosure env funs' fnm)) funs)
        (MAP (fun ((x, ty) : varN × t) => (x, tvs, ty)) bindings) := by
  intro _fn funs funs' cm tenv bindings tenvE env tenvS tvs bindings'
    ⟨hd, htok, hall, hvok, hnum, hsub, hf', hf⟩
  obtain ⟨hv1, hv2⟩ := Aux.type_all_env_v hall
  have hc := hall.1
  induction funs generalizing bindings with
  | nil => cases hf; trivial
  | cons f funs ih =>
    obtain ⟨fn, n, e⟩ := f
    cases hf
    rename_i bs t1 t2 _ _ _ _
    have hnone : ALOOKUP bs fn = none := ‹_›
    have hbs : type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs tenvE)) funs bs := ‹_›
    have hrec : type_v tvs cm tenvS (Recclosure env funs' fn) (Tfn t1 t2) := by
      refine type_v.recclosure (tenv := tenv) (tenvE := tenvE) (bindings := bindings')
        htok hvok hnum hc hv1 hv2 hf' ?_ hd ?_
      · exact hsub fn _ (by simp [ALOOKUP])
      · rw [type_funs_fst _ _ _ _ hf']
        exact Aux.ALOOKUP_some_MEM_fst _ _ _ (hsub fn (Tfn t1 t2) (by simp [ALOOKUP]))
    have htail := ih bs (fun fnm ty h => by
        have hne : fnm ≠ fn := fun e => by subst e; rw [hnone] at h; cases h
        exact hsub fnm ty (by simp [ALOOKUP, hne, Ne.symm hne, h])) hbs
    exact And.intro (And.intro rfl hrec) htail

/- HOL4: Theorem type_recfun_env[local]:
  ∀funs ctMap tenvS tvs tenv tenvE env bindings.
    tenv_ok tenv ∧
    type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
    tenv_val_exp_ok tenvE ∧
    num_tvs tenvE = 0 ∧
    type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs bindings ∧
    ALL_DISTINCT (MAP FST funs)
    ⇒
    LIST_REL (λ(x,y) (x',y'). x = x' ∧ (λ(tvs,t). type_v tvs ctMap tenvS y t) y')
             (MAP (λ(fn,n,e). (fn,Recclosure env funs fn)) funs)
             (MAP (λ(x,t). (x,tvs,t)) bindings) -/
theorem type_recfun_env :
    ∀ (funs : List (varN × varN × exp)) (cm : ctMap) (tenvS : tenv_store) (tvs : Nat)
      (tenv : type_env) (tenvE : tenv_val_exp) (env : sem_env v) (bindings : List (varN × t)),
      tenv_ok tenv ∧
      type_all_env cm tenvS env { tenv with v := add_tenvE tenvE tenv.v } ∧
      tenv_val_exp_ok tenvE ∧
      num_tvs tenvE = 0 ∧
      type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs bindings ∧
      ALL_DISTINCT (MAP Prod.fst funs) →
      LIST_REL (fun ((x, y) : varN × v) ((x', y') : varN × Nat × t) =>
          x = x' ∧ (fun ((tvs, ty) : Nat × t) => type_v tvs cm tenvS y ty) y')
        (MAP (fun ((fnm, n, e) : varN × varN × exp) => (fnm, Recclosure env funs fnm)) funs)
        (MAP (fun ((x, ty) : varN × t) => (x, tvs, ty)) bindings) := by
  intro funs cm tenvS tvs tenv tenvE env bindings ⟨htok, hall, hvok, hnum, hf, hd⟩
  exact type_recfun_env_help funs funs funs cm tenv bindings tenvE env tenvS tvs bindings
    ⟨hd, htok, hall, hvok, hnum, fun _ _ h => h, hf, hf⟩

/- HOL4: Theorem type_v_Boolv[local]:
  ctMap_has_bools ctMap ⇒ type_v tvs ctMap tenvS (Boolv b) Tbool -/
theorem type_v_Boolv (cm : ctMap) (tvs : Nat) (tenvS : tenv_store) (b : Prop) :
    ctMap_has_bools cm → type_v tvs cm tenvS (Boolv b) Tbool := by
  intro h
  unfold Boolv Tbool
  split
  · exact type_v.conv_some (tvs' := []) (ts := []) trivial rfl rfl
      (fun i hi => absurd hi (Nat.not_lt_zero _)) h.1
  · exact type_v.conv_some (tvs' := []) (ts := []) trivial rfl rfl
      (fun i hi => absurd hi (Nat.not_lt_zero _)) h.2.1

/- HOL4: Theorem remove_lambda_prod[local]:
  (\ (x,y). P x y) = (\xy. P (FST xy) (SND xy)) -/
theorem remove_lambda_prod {α β γ : Type} (P : α → β → γ) :
    (fun ((x, y) : α × β) => P x y) = (fun xy => P xy.1 xy.2) := by
  funext ⟨x, y⟩; rfl

theorem _root_.Aux.ALOOKUP_append_none {α β : Type} {x : α} {l2 : List (α × β)} :
    ∀ {l1 : List (α × β)}, ALOOKUP l1 x = none → ALOOKUP (l1 ++ l2) x = ALOOKUP l2 x
  | [], _ => rfl
  | (a, b) :: l1, h => by
    by_cases hab : a = x
    · simp [ALOOKUP, hab] at h
    · simp only [ALOOKUP, if_neg hab] at h
      simp only [List.cons_append, ALOOKUP, if_neg hab]
      exact Aux.ALOOKUP_append_none h

theorem _root_.Aux.nsSub_nsAppend {m n α β : Type} (R : «namespace».id m n → α → β → Prop)
    (e1 e1' : «namespace» m n α) (e2 e2' : «namespace» m n β)
    (h1 : nsSub R e1 e2) (h1' : nsSub (fun x y z => R x z y) e2 e1) (h2 : nsSub R e1' e2') :
    nsSub R (nsAppend e1 e1') (nsAppend e2 e2') := by
  cases e1 with
  | Bind v1 m1 =>
  cases e2 with
  | Bind v2 m2 =>
  cases e1' with
  | Bind v1' m1' =>
  cases e2' with
  | Bind v2' m2' =>
  -- module domains agree on the first components
  have hmod : ∀ mn, ALOOKUP m1 mn = none ↔ ALOOKUP m2 mn = none := by
    intro mn
    constructor
    · intro h
      have := h1'.2 [mn] (by simp only [nsLookupMod, h])
      cases h' : ALOOKUP m2 mn with
      | none => rfl
      | some _ => simp only [nsLookupMod, h'] at this; cases this
    · intro h
      have := h1.2 [mn] (by simp only [nsLookupMod, h])
      cases h' : ALOOKUP m1 mn with
      | none => rfl
      | some _ => simp only [nsLookupMod, h'] at this; cases this
  simp only [nsAppend]
  constructor
  · intro i x hx
    cases i with
    | Short k =>
      simp only [nsLookup] at hx ⊢
      cases hk : ALOOKUP v1 k with
      | some x0 =>
        rw [Aux.ALOOKUP_append_some _ _ _ _ hk] at hx
        cases hx
        obtain ⟨y, hy, hr⟩ := h1.1 (Short k) x (by simp only [nsLookup, hk])
        simp only [nsLookup] at hy
        exact ⟨y, Aux.ALOOKUP_append_some _ _ _ _ hy, hr⟩
      | none =>
        rw [Aux.ALOOKUP_append_none hk] at hx
        obtain ⟨y, hy, hr⟩ := h2.1 (Short k) x (by simp only [nsLookup, hx])
        simp only [nsLookup] at hy
        have hk2 : ALOOKUP v2 k = none := by
          cases h' : ALOOKUP v2 k with
          | none => rfl
          | some z =>
            obtain ⟨w, hw, _⟩ := h1'.1 (Short k) z (by simp only [nsLookup, h'])
            simp only [nsLookup, hk] at hw; cases hw
        exact ⟨y, by rw [Aux.ALOOKUP_append_none hk2]; exact hy, hr⟩
    | Long mn id =>
      simp only [nsLookup] at hx ⊢
      cases hk : ALOOKUP m1 mn with
      | some env1 =>
        rw [Aux.ALOOKUP_append_some _ _ _ _ hk] at hx
        simp only at hx
        obtain ⟨y, hy, hr⟩ := h1.1 (Long mn id) x (by simp only [nsLookup, hk]; exact hx)
        simp only [nsLookup] at hy
        cases hk2 : ALOOKUP m2 mn with
        | none => rw [hk2] at hy; cases hy
        | some env2 =>
          rw [hk2] at hy
          simp only at hy
          refine ⟨y, ?_, hr⟩
          rw [Aux.ALOOKUP_append_some _ _ _ _ hk2]
          exact hy
      | none =>
        rw [Aux.ALOOKUP_append_none hk] at hx
        obtain ⟨y, hy, hr⟩ := h2.1 (Long mn id) x (by simp only [nsLookup]; exact hx)
        simp only [nsLookup] at hy
        have hk2 : ALOOKUP m2 mn = none := (hmod mn).1 hk
        exact ⟨y, by rw [Aux.ALOOKUP_append_none hk2]; exact hy, hr⟩
  · intro path hp
    cases path with
    | nil => simp [nsLookupMod] at hp
    | cons mn p =>
      simp only [nsLookupMod] at hp ⊢
      cases hk2 : ALOOKUP m2 mn with
      | some env2 =>
        rw [Aux.ALOOKUP_append_some _ _ _ _ hk2] at hp
        simp only at hp
        have he1 := h1.2 (mn :: p) (by simp only [nsLookupMod, hk2]; exact hp)
        cases hk : ALOOKUP m1 mn with
        | none => rw [(hmod mn).1 hk] at hk2; cases hk2
        | some env1 =>
          simp only [nsLookupMod, hk] at he1
          rw [Aux.ALOOKUP_append_some _ _ _ _ hk]
          exact he1
      | none =>
        rw [Aux.ALOOKUP_append_none hk2] at hp
        have he1 := h2.2 (mn :: p) (by simp only [nsLookupMod]; exact hp)
        simp only [nsLookupMod] at he1
        rw [Aux.ALOOKUP_append_none ((hmod mn).2 hk2)]
        exact he1

theorem _root_.Aux.nsAll2_nsAppend {m n α β : Type} (R : «namespace».id m n → α → β → Prop)
    (e1 e1' : «namespace» m n α) (e2 e2' : «namespace» m n β)
    (h1 : nsAll2 R e1 e2) (h2 : nsAll2 R e1' e2') :
    nsAll2 R (nsAppend e1 e1') (nsAppend e2 e2') :=
  ⟨Aux.nsSub_nsAppend R e1 e1' e2 e2' h1.1 h1.2 h2.1,
   Aux.nsSub_nsAppend (fun x y z => R x z y) e2 e2' e1 e1' h1.2 h1.1 h2.2⟩

theorem _root_.Aux.type_all_env_of {cm : ctMap} {tenvS : tenv_store} {env : sem_env v}
    {tenv : type_env} (hc : nsAll2 (type_ctor cm) env.c tenv.c)
    (hv1 : nsAll2 (fun _ _ _ => True) env.v tenv.v)
    (hv2 : ∀ i x y, nsLookup env.v i = some x → nsLookup tenv.v i = some y →
      type_v y.1 cm tenvS x y.2) :
    type_all_env cm tenvS env tenv := by
  refine ⟨hc, ⟨⟨fun i x1 hx => ?_, hv1.1.2⟩, ⟨fun i y hy => ?_, hv1.2.2⟩⟩⟩
  · obtain ⟨⟨a, b⟩, hx2, -⟩ := hv1.1.1 i x1 hx
    exact ⟨(a, b), hx2, hv2 i x1 (a, b) hx hx2⟩
  · obtain ⟨x2, hx2, -⟩ := hv1.2.1 i y hy
    obtain ⟨a, b⟩ := y
    exact ⟨x2, hx2, hv2 i x2 (a, b) hx2 hy⟩

theorem _root_.Aux.nsSub_single {m n α β : Type} (R : «namespace».id m n → α → β → Prop) (k : n)
    (x : α) (y : β) (h : R (Short k) x y) :
    nsSub R («namespace».Bind [(k, x)] [] : «namespace» m n α) («namespace».Bind [(k, y)] []) := by
  refine ⟨fun i x1 hx => ?_, fun p hp => ?_⟩
  · cases i with
    | Short k' =>
      simp only [nsLookup, ALOOKUP] at hx
      by_cases hk : k = k'
      · subst hk
        rw [if_pos rfl] at hx
        cases hx
        exact ⟨y, by simp [nsLookup, ALOOKUP], h⟩
      · rw [if_neg hk] at hx; cases hx
    | Long mn i => simp [nsLookup, ALOOKUP] at hx
  · cases p with
    | nil => simp [nsLookupMod] at hp
    | cons mn p => simp [nsLookupMod, ALOOKUP]

theorem _root_.Aux.nsAll2_nsBind {m n α β : Type} (R : «namespace».id m n → α → β → Prop) (k : n)
    (x : α) (y : β) (A : «namespace» m n α) (B : «namespace» m n β) (h : R (Short k) x y)
    (hab : nsAll2 R A B) : nsAll2 R (nsBind k x A) (nsBind k y B) := by
  have e1 : nsBind k x A = nsAppend («namespace».Bind [(k, x)] []) A := by cases A; rfl
  have e2 : nsBind k y B = nsAppend («namespace».Bind [(k, y)] []) B := by cases B; rfl
  rw [e1, e2]
  exact Aux.nsAll2_nsAppend _ _ _ _ _
    ⟨Aux.nsSub_single R k x y h,
      Aux.nsSub_single (fun i b a => R i a b) k y x (show R (Short k) x y from h)⟩ hab

def _root_.Aux.bindAll {m n β : Type} : List (n × β) → «namespace» m n β → «namespace» m n β
  | [], A => A
  | (k, x) :: l, A => nsBind k x (Aux.bindAll l A)

theorem _root_.Aux.nsAll2_bindAll {cm : ctMap} {tenvS : tenv_store} :
    ∀ (l1 : List (varN × v)) (l2 : List (varN × Nat × t)) (A : «namespace» modN varN v)
      (B : «namespace» modN varN (Nat × t)),
      LIST_REL (fun ((x, y) : varN × v) ((x', y') : varN × Nat × t) =>
          x = x' ∧ (fun ((tvs, ty) : Nat × t) => type_v tvs cm tenvS y ty) y') l1 l2 →
      nsAll2 (fun _ x (tvs, ty) => type_v tvs cm tenvS x ty) A B →
      nsAll2 (fun _ x (tvs, ty) => type_v tvs cm tenvS x ty) (Aux.bindAll l1 A) (Aux.bindAll l2 B)
  | [], [], A, B, _, hab => hab
  | (k, x) :: l1, (k', (a, b)) :: l2, A, B, ⟨⟨hk, hx⟩, hl⟩, hab => by
    subst hk
    exact Aux.nsAll2_nsBind _ k x (a, b) _ _ hx (Aux.nsAll2_bindAll l1 l2 A B hl hab)
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem _root_.Aux.build_rec_env_bindAll (cl : sem_env v) (funs : List (varN × varN × exp))
    (A : «namespace» modN varN v) :
    ∀ (l : List (varN × varN × exp)),
      FOLDR (fun ((f, _x, _e) : varN × varN × exp) env' => nsBind f (Recclosure cl funs f) env') A l =
        Aux.bindAll (MAP (fun ((fnm, n, e) : varN × varN × exp) => (fnm, Recclosure cl funs fnm)) l) A
  | [] => rfl
  | (f, x, e) :: l => by
    simp only [FOLDR, MAP, List.map_cons, Aux.bindAll]
    rw [← Aux.build_rec_env_bindAll cl funs A l]
    rfl

theorem _root_.Aux.add_tenvE_bind_var_list (tenvE : tenv_val_exp) (V : «namespace» modN varN (Nat × t)) :
    ∀ (bs : List (varN × t)),
      add_tenvE (bind_var_list 0 bs tenvE) V =
        Aux.bindAll (MAP (fun ((x, ty) : varN × t) => (x, 0, ty)) bs) (add_tenvE tenvE V)
  | [] => rfl
  | (x, ty) :: bs => by
    simp only [bind_var_list, add_tenvE, MAP, List.map_cons, Aux.bindAll]
    rw [Aux.add_tenvE_bind_var_list tenvE V bs]

theorem _root_.Aux.num_tvs_bind_var_list (tenvE : tenv_val_exp) :
    ∀ (bs : List (varN × t)), num_tvs (bind_var_list 0 bs tenvE) = num_tvs tenvE
  | [] => rfl
  | (x, ty) :: bs => by
    simp only [bind_var_list, num_tvs]
    exact Aux.num_tvs_bind_var_list tenvE bs

theorem _root_.Aux.type_funs_find {tenv : type_env} {E : tenv_val_exp} :
    ∀ (funs : List (varN × varN × exp)) (bs : List (varN × t)) (n : varN) (t1 t2 : t),
      type_funs tenv E funs bs → ALOOKUP bs n = some (Tfn t1 t2) →
      ∃ x e, find_recfun n funs = some (x, e) ∧ type_e tenv (Bind_name x 0 t1 E) e t2
  | [], bs, n, t1, t2, h, hl => by cases h; simp [ALOOKUP] at hl
  | (fn, x, e) :: funs, bs, n, t1, t2, h, hl => by
    cases h
    rename_i bs' a b _ _ _ _
    have hte : type_e tenv (Bind_name x 0 a E) e b := ‹_›
    have hbs : type_funs tenv E funs bs' := ‹_›
    simp only [ALOOKUP] at hl
    simp only [find_recfun]
    by_cases hk : fn = n
    · rw [if_pos hk] at hl
      rw [if_pos hk]
      simp only [Tfn, Option.some.injEq, t.Tapp.injEq, List.cons.injEq, and_true] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨x, e, rfl, hte⟩
    · rw [if_neg hk] at hl
      rw [if_neg hk]
      exact Aux.type_funs_find funs bs' n t1 t2 hbs hl

theorem _root_.Aux.type_funs_ok {tenv : type_env} {E : tenv_val_exp} :
    ∀ (funs : List (varN × varN × exp)) (bs : List (varN × t)) (tenvE : tenv_val_exp),
      type_funs tenv E funs bs → num_tvs E = 0 → num_tvs tenvE = 0 → tenv_val_exp_ok tenvE →
      tenv_val_exp_ok (bind_var_list 0 bs tenvE)
  | [], bs, tenvE, h, _, _, hok => by cases h; exact hok
  | (fn, x, e) :: funs, bs, tenvE, h, hE, hn, hok => by
    cases h
    rename_i bs' a b _ _ _ _
    have hfv : check_freevars (num_tvs E) [] (Tfn a b) := ‹_›
    have hbs : type_funs tenv E funs bs' := ‹_›
    simp only [bind_var_list, tenv_val_exp_ok]
    refine ⟨?_, Aux.type_funs_ok funs bs' tenvE hbs hE hn hok⟩
    rw [Aux.num_tvs_bind_var_list, hn]
    rw [hE] at hfv
    exact hfv

theorem _root_.Aux.type_funs_check {tenv : type_env} {E : tenv_val_exp} :
    ∀ (funs : List (varN × varN × exp)) (bs : List (varN × t)) (n : varN) (ty : t),
      type_funs tenv E funs bs → ALOOKUP bs n = some ty → check_freevars (num_tvs E) [] ty
  | [], bs, n, ty, h, hl => by cases h; simp [ALOOKUP] at hl
  | (fn, x, e) :: funs, bs, n, ty, h, hl => by
    cases h
    rename_i bs' a b _ _ _ _
    have hfv : check_freevars (num_tvs E) [] (Tfn a b) := ‹_›
    have hbs : type_funs tenv E funs bs' := ‹_›
    simp only [ALOOKUP] at hl
    by_cases hk : fn = n
    · rw [if_pos hk] at hl
      cases hl
      exact hfv
    · rw [if_neg hk] at hl
      exact Aux.type_funs_check funs bs' n ty hbs hl

/- HOL4: Theorem opapp_type_sound:
  !ctMap tenvS vs ts t.
    ctMap_ok ctMap ∧
    type_op Opapp ts t ∧
    LIST_REL (type_v 0 ctMap tenvS) vs ts
    ⇒
    ?env e tenv tenvE.
      tenv_ok tenv ∧
      tenv_val_exp_ok tenvE ∧
      num_tvs tenvE = 0 ∧
      type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
      type_e tenv tenvE e t ∧
      do_opapp vs = SOME (env,e) -/
theorem opapp_type_sound :
    ∀ (cm : ctMap) (tenvS : tenv_store) (vs : List v) (ts : List t) (ty : t),
      ctMap_ok cm ∧ type_op Opapp ts ty ∧ LIST_REL (type_v 0 cm tenvS) vs ts →
      ∃ (env : sem_env v) (e : exp) (tenv : type_env) (tenvE : tenv_val_exp),
        tenv_ok tenv ∧
        tenv_val_exp_ok tenvE ∧
        num_tvs tenvE = 0 ∧
        type_all_env cm tenvS env { tenv with v := add_tenvE tenvE tenv.v } ∧
        type_e tenv tenvE e ty ∧
        do_opapp vs = some (env, e) := by
  intro cm tenvS vs ts ty ⟨hok, hop, hrel⟩
  rcases ts with _ | ⟨ta, _ | ⟨tb, _ | ⟨tc, ts⟩⟩⟩
  · simp [type_op] at hop
  · simp [type_op] at hop
  rotate_left
  · simp [type_op] at hop
  rcases vs with _ | ⟨f, _ | ⟨xv, _ | ⟨_, _⟩⟩⟩
  · exact hrel.elim
  · exact hrel.2.elim
  rotate_left
  · exact hrel.2.2.elim
  obtain ⟨hf, hx, -⟩ := hrel
  simp only [type_op] at hop
  subst hop
  generalize hT : Tfn tb ty = T at hf
  cases hf
  case closure =>
    rename_i env tenv tenvE n e t1 t2 _ _ _ _ _ _ _ _
    simp [Tfn] at hT
    obtain ⟨rfl, rfl⟩ := hT
    have htok : tenv_ok tenv := ‹_›
    have hvok : tenv_val_exp_ok tenvE := ‹_›
    have hnum : num_tvs tenvE = 0 := ‹_›
    have hc : nsAll2 (type_ctor cm) env.c tenv.c := ‹_›
    have hv1 : nsAll2 (fun _ _ _ => True) env.v (add_tenvE tenvE tenv.v) := ‹_›
    have hv2 : ∀ i x y, nsLookup env.v i = some x → nsLookup (add_tenvE tenvE tenv.v) i = some y →
        type_v y.1 cm tenvS x y.2 := ‹_›
    have hfv : check_freevars 0 [] tb := ‹_›
    have hte : type_e tenv (Bind_name n 0 tb (bind_tvar 0 tenvE)) e ty := ‹_›
    have base := Aux.type_all_env_of (tenv := { tenv with v := add_tenvE tenvE tenv.v }) hc hv1 hv2
    refine ⟨{ env with v := nsBind n xv env.v }, e, tenv, Bind_name n 0 tb tenvE, htok, ?_, ?_, ?_,
      ?_, rfl⟩
    · simp only [tenv_val_exp_ok, hnum, Nat.add_zero]; exact ⟨hfv, hvok⟩
    · simp only [num_tvs]; exact hnum
    · exact ⟨base.1, Aux.nsAll2_nsBind _ n xv (0, tb) _ _ hx base.2⟩
    · unfold bind_tvar at hte; rw [if_pos rfl] at hte; exact hte
  case recclosure =>
    rename_i env funs n tenv tenvE bindings _ _ _ _ _ _ _ _ _ _
    subst hT
    have htok : tenv_ok tenv := ‹_›
    have hvok : tenv_val_exp_ok tenvE := ‹_›
    have hnum : num_tvs tenvE = 0 := ‹_›
    have hc : nsAll2 (type_ctor cm) env.c tenv.c := ‹_›
    have hv1 : nsAll2 (fun _ _ _ => True) env.v (add_tenvE tenvE tenv.v) := ‹_›
    have hv2 : ∀ i x y, nsLookup env.v i = some x → nsLookup (add_tenvE tenvE tenv.v) i = some y →
        type_v y.1 cm tenvS x y.2 := ‹_›
    have hfs : type_funs tenv (bind_var_list 0 bindings (bind_tvar 0 tenvE)) funs bindings := ‹_›
    have hal : ALOOKUP bindings n = some (Tfn tb ty) := ‹_›
    have hd : ALL_DISTINCT (MAP Prod.fst funs) := ‹_›
    have hbt : bind_tvar 0 tenvE = tenvE := by unfold bind_tvar; rw [if_pos rfl]
    rw [hbt] at hfs
    have base := Aux.type_all_env_of (tenv := { tenv with v := add_tenvE tenvE tenv.v }) hc hv1 hv2
    have henv : type_all_env cm tenvS env { tenv with v := add_tenvE tenvE tenv.v } := base
    have hrec := type_recfun_env funs cm tenvS 0 tenv tenvE env bindings
      ⟨htok, henv, hvok, hnum, by rw [hbt]; exact hfs, hd⟩
    obtain ⟨x, e, hfind, hte⟩ := Aux.type_funs_find funs bindings n tb ty hfs hal
    have hnE : num_tvs (bind_var_list 0 bindings tenvE) = 0 := by
      rw [Aux.num_tvs_bind_var_list]; exact hnum
    have hEok : tenv_val_exp_ok (bind_var_list 0 bindings tenvE) :=
      Aux.type_funs_ok funs bindings tenvE hfs hnE hnum hvok
    have hfvb : check_freevars 0 [] (Tfn tb ty) := by
      have := Aux.type_funs_check funs bindings n _ hfs hal
      rw [hnE] at this; exact this
    have hfv : check_freevars 0 [] tb := by
      simp only [Tfn] at hfvb
      rw [check_freevars] at hfvb
      exact hfvb.1
    refine ⟨{ env with v := nsBind x xv (build_rec_env funs env env.v) }, e, tenv,
      Bind_name x 0 tb (bind_var_list 0 bindings tenvE), htok, ?_, ?_, ?_, hte, ?_⟩
    · simp only [tenv_val_exp_ok, hnE, Nat.add_zero]; exact ⟨hfv, hEok⟩
    · simp only [num_tvs]; exact hnE
    · refine ⟨base.1, ?_⟩
      show nsAll2 _ (nsBind x xv (build_rec_env funs env env.v))
        (nsBind x (0, tb) (add_tenvE (bind_var_list 0 bindings tenvE) tenv.v))
      refine Aux.nsAll2_nsBind _ x xv (0, tb) _ _ hx ?_
      unfold build_rec_env
      rw [Aux.build_rec_env_bindAll, Aux.add_tenvE_bind_var_list]
      exact Aux.nsAll2_bindAll _ _ _ _ hrec base.2
    · have hd' : ALL_DISTINCT (MAP (fun (p : varN × varN × exp) => p.1) funs) := hd
      simp [do_opapp, hfind, hd']
  case conv_some =>
    simp only [Tfn, t.Tapp.injEq] at hT
    obtain ⟨-, rfl⟩ := hT
    exact (Aux.conv_some_absurd hok ‹FLOOKUP cm _ = some _› (by decide) (by decide)).elim
  all_goals
    simp [Tint, Tchar, Tstring, Tword8, Tword64, Tdouble, Ttup, Tfn, Tref, Tword8array,
      Tarray, Tvector, Tint_num, Tchar_num, Tstring_num, Tword8_num, Tword64_num, Tdouble_num,
      Ttup_num, Tfn_num, Tref_num, Tword8array_num, Tarray_num, Tvector_num] at hT

end

/- HOL4: Definition store_type_extension_def:
  store_type_extension tenvS1 tenvS2 =
  ?tenvS'. (tenvS2 = FUNION tenvS' tenvS1) ∧
           (!l. (FLOOKUP tenvS' l = NONE) ∨ (FLOOKUP tenvS1 l = NONE)) -/
def store_type_extension {α β : Type} (tenvS1 tenvS2 : fmap α β) : Prop :=
  ∃ tenvS', tenvS2 = FUNION tenvS' tenvS1 ∧ ∀ l, FLOOKUP tenvS' l = none ∨ FLOOKUP tenvS1 l = none

section
open mlstring ast «namespace» ffi semanticPrimitives evaluate namespaceProps semanticPrimitivesProps
  weakening typeSystem typeSysProps typeSoundInvariants

theorem _root_.Aux.FUNION_look_some {α β : Type} {f g : fmap α β} {x : α} {y : β}
    (h : f.look x = some y) : (FUNION f g).look x = some y := by
  simp only [FUNION, h]

theorem _root_.Aux.FUNION_look_none {α β : Type} {f g : fmap α β} {x : α}
    (h : f.look x = none) : (FUNION f g).look x = g.look x := by
  simp only [FUNION, h]

/- HOL4: Theorem store_type_extension_weakS:
  !tenvS1 tenvS2.
    store_type_extension tenvS1 tenvS2 ⇒ weakS tenvS2 tenvS1 -/
theorem store_type_extension_weakS {α β : Type} [Nonempty β] :
    ∀ (tenvS1 tenvS2 : fmap α β), store_type_extension tenvS1 tenvS2 → weakS tenvS2 tenvS1 := by
  intro s1 s2 ⟨s', he, hd⟩
  subst he
  intro x hx
  have hn : s'.look x = none := by
    rcases hd x with h | h
    · exact h
    · simp only [FDOM, FLOOKUP] at hx h; rw [h] at hx; simp at hx
  have e : (FUNION s' s1).look x = s1.look x := Aux.FUNION_look_none hn
  refine ⟨?_, ?_⟩
  · simp only [FDOM] at hx ⊢; rw [e]; exact hx
  · simp only [FAPPLY]; rw [e]

theorem _root_.Aux.PartB_fmap_ext {α β : Type} {f g : fmap α β} (h : ∀ x, f.look x = g.look x) : f = g := by
  cases f; cases g
  simp only [fmap.mk.injEq]
  funext x; exact h x

/- HOL4: Theorem store_type_extension_refl:
  !tenvS. store_type_extension tenvS tenvS -/
theorem store_type_extension_refl {α β : Type} :
    ∀ (tenvS : fmap α β), store_type_extension tenvS tenvS := by
  intro s
  exact ⟨FEMPTY, Aux.PartB_fmap_ext (fun x => rfl), fun l => Or.inl rfl⟩

/- HOL4: Theorem store_type_extension_trans:
  !s1 s2 s3.
    store_type_extension s1 s2 ∧ store_type_extension s2 s3 ⇒
    store_type_extension s1 s3 -/
theorem store_type_extension_trans {α β : Type} :
    ∀ (s1 s2 s3 : fmap α β),
      store_type_extension s1 s2 ∧ store_type_extension s2 s3 → store_type_extension s1 s3 := by
  intro s1 s2 s3 ⟨⟨a, ha, hda⟩, ⟨b, hb, hdb⟩⟩
  subst ha; subst hb
  refine ⟨FUNION b a, Aux.PartB_fmap_ext (fun x => ?_), fun l => ?_⟩
  · cases hbx : b.look x with
    | some y => rw [Aux.FUNION_look_some hbx, Aux.FUNION_look_some (Aux.FUNION_look_some hbx)]
    | none =>
      rw [Aux.FUNION_look_none hbx]
      cases hax : a.look x with
      | some y =>
        rw [Aux.FUNION_look_some hax, Aux.FUNION_look_some (by rw [Aux.FUNION_look_none hbx, hax])]
      | none =>
        rw [Aux.FUNION_look_none hax, Aux.FUNION_look_none (by rw [Aux.FUNION_look_none hbx, hax])]
  · simp only [FLOOKUP] at hda hdb ⊢
    cases h1 : s1.look l with
    | none => exact Or.inr rfl
    | some z =>
      left
      have h2 : a.look l = none := by
        rcases hda l with h | h
        · exact h
        · rw [h1] at h; cases h
      have h3 : b.look l = none := by
        rcases hdb l with h | h
        · exact h
        · have : (FUNION a s1).look l = some z := by
            rw [Aux.FUNION_look_none h2, h1]
          rw [this] at h; cases h
      rw [Aux.FUNION_look_none h3, h2]

theorem _root_.Aux.submap_flookup {α β : Type} [Nonempty β] {f g : fmap α β} {x : α} {y : β}
    (hs : SUBMAP f g) (h : FLOOKUP f x = some y) : FLOOKUP g x = some y := by
  simp only [FLOOKUP] at h ⊢
  have hd : FDOM f x := by simp only [FDOM, h]; rfl
  obtain ⟨h1, h2⟩ := hs x hd
  simp only [FAPPLY, h] at h2
  simp only [FDOM] at h1
  cases hg : g.look x with
  | none => rw [hg] at h1; simp at h1
  | some z => rw [hg] at h2; simp only at h2; rw [h2]

theorem _root_.Aux.type_v_weakS {tvs : Nat} {cm : ctMap} {tenvS : tenv_store} {x : v} {ty : t}
    (h : type_v tvs cm tenvS x ty) (tenvS' : tenv_store) :
    SUBMAP tenvS tenvS' → type_v tvs cm tenvS' x ty := by
  induction h
  all_goals intro hw
  case lit_int => exact type_v.lit_int
  case lit_char => exact type_v.lit_char
  case lit_str => exact type_v.lit_str
  case lit_word8 => exact type_v.lit_word8
  case lit_word64 => exact type_v.lit_word64
  case lit_float64 => exact type_v.lit_float64
  case conv_some =>
    rename_i h1 h2 h3 h4 h5 ih
    exact type_v.conv_some h1 h2 h3 (fun i hi => ih i hi hw) h5
  case conv_none =>
    rename_i h1 h2 ih
    exact type_v.conv_none h1 (fun i hi => ih i hi hw)
  case closure =>
    rename_i h1 h2 h3 h4 h5 h6 h7 h8 ih
    exact type_v.closure h1 h2 h3 h4 h5 (fun i x y a b => ih i x y a b hw) h7 h8
  case recclosure =>
    rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih
    exact type_v.recclosure h1 h2 h3 h4 h5 (fun i x y a b => ih i x y a b hw) h7 h8 h9 h10
  case loc_ref =>
    rename_i hc hl
    exact type_v.loc_ref hc (Aux.submap_flookup hw hl)
  case loc_w8array =>
    rename_i hl
    exact type_v.loc_w8array (Aux.submap_flookup hw hl)
  case loc_varray =>
    rename_i hc hl
    exact type_v.loc_varray hc (Aux.submap_flookup hw hl)
  case vectorv =>
    rename_i hc hm ih
    exact type_v.vectorv hc (fun x hx => ih x hx hw)

theorem _root_.Aux.type_sv_weakS {cm : ctMap} {tenvS tenvS' : tenv_store} {sv : store_v v} {st : store_t}
    (h : type_sv cm tenvS sv st) (hw : SUBMAP tenvS tenvS') : type_sv cm tenvS' sv st := by
  cases sv <;> cases st <;> simp only [type_sv] at h ⊢
  · exact Aux.type_v_weakS h tenvS' hw
  · rw [Aux.PartB_EVERY_iff] at h ⊢
    exact fun x hx => Aux.type_v_weakS (h x hx) tenvS' hw

theorem _root_.Aux.PartB_LUPDATE_eq {α : Type} (e : α) : ∀ (n : Nat) (l : List α), LUPDATE e n l = l.set n e
  | n, [] => by cases n <;> simp [LUPDATE]
  | 0, a :: l => by simp [LUPDATE]
  | n + 1, a :: l => by simp [LUPDATE, Aux.PartB_LUPDATE_eq e n l]

theorem _root_.Aux.store_lookup_LUPDATE {α : Type} (sv : store_v α) (l l' : Nat) (s : List (store_v α)) :
    store_lookup l' (LUPDATE sv l s) = if l' = l ∧ l < LENGTH s then some sv else store_lookup l' s := by
  simp only [store_lookup, Aux.PartB_LUPDATE_eq, LENGTH, List.length_set]
  by_cases h1 : l' < s.length
  · rw [if_pos h1, if_pos h1, Aux.PartB_EL_eq _ _ (by simp [h1]), Aux.PartB_EL_eq _ _ h1]
    by_cases h2 : l' = l
    · subst h2; simp [h1]
    · simp [h2, List.getElem_set, Ne.symm h2]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : l' = l
    · subst h2; simp [h1]
    · simp [h2]

theorem _root_.Aux.store_lookup_append_one {α : Type} (s : List (store_v α)) (sv : store_v α) (l : Nat) :
    store_lookup l (s ++ [sv]) = if l = LENGTH s then some sv else store_lookup l s := by
  simp only [store_lookup, LENGTH, List.length_append, List.length_singleton]
  by_cases h1 : l < s.length
  · rw [if_pos (by omega), if_neg (by omega), if_pos h1, Aux.PartB_EL_eq _ _ (by simp; omega), Aux.PartB_EL_eq _ _ h1]
    simp [List.getElem_append, h1]
  · by_cases h2 : l = s.length
    · subst h2
      rw [if_pos (by omega), if_pos rfl, Aux.PartB_EL_eq _ _ (by simp)]
      simp
    · rw [if_neg (by omega), if_neg h2, if_neg h1]

/- HOL4: Theorem store_assign_type_sound:
  !ctMap tenvS store sv st l.
    type_s ctMap store tenvS ∧
    FLOOKUP tenvS l = SOME st ∧
    type_sv ctMap tenvS sv st
    ⇒
    ?store'.
      store_assign l sv store = SOME store' ∧
      type_s ctMap store' tenvS -/
theorem store_assign_type_sound :
    ∀ (cm : ctMap) (tenvS : tenv_store) (store : List (store_v v)) (sv : store_v v) (st : store_t)
      (l : Nat),
      type_s cm store tenvS ∧ FLOOKUP tenvS l = some st ∧ type_sv cm tenvS sv st →
      ∃ store', store_assign l sv store = some store' ∧ type_s cm store' tenvS := by
  intro cm tenvS store sv st l ⟨hs, hl, hsv⟩
  obtain ⟨sv0, hx, htv0⟩ := Aux.type_s_lookup hs hl
  have hlt : l < LENGTH store := by
    simp only [store_lookup] at hx
    split at hx
    · assumption
    · cases hx
  have hel : EL l store = sv0 := by
    simp only [store_lookup, if_pos hlt, Option.some.injEq] at hx; exact hx
  have hsame : store_v_same_type (EL l store) sv := by
    rw [hel]
    cases sv0 <;> cases sv <;> cases st <;> simp only [type_sv] at htv0 hsv <;>
      simp [store_v_same_type]
  refine ⟨_, by simp only [store_assign]; rw [if_pos ⟨hlt, hsame⟩], ?_⟩
  intro l'
  rw [Aux.store_lookup_LUPDATE]
  by_cases h : l' = l ∧ l < LENGTH store
  · obtain ⟨rfl, _⟩ := h
    rw [if_pos ⟨rfl, hlt⟩]
    refine ⟨⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨st, hl⟩⟩, ?_⟩
    intro st' sv' ⟨h1, h2⟩
    rw [hl] at h1; cases h1; cases h2; exact hsv
  · rw [if_neg h]; exact hs l'

/- HOL4: Theorem store_alloc_type_sound:
  !ctMap tenvS store sv st.
    ctMap_ok ctMap ∧
    type_s ctMap store tenvS ∧
    type_sv ctMap tenvS sv st
    ⇒
    ?store' tenvS' n.
      store_type_extension tenvS tenvS' ∧
      store_alloc sv store = (store', n) ∧
      type_s ctMap store' tenvS' ∧
      FLOOKUP tenvS' n = SOME st -/
theorem store_alloc_type_sound :
    ∀ (cm : ctMap) (tenvS : tenv_store) (store : List (store_v v)) (sv : store_v v) (st : store_t),
      ctMap_ok cm ∧ type_s cm store tenvS ∧ type_sv cm tenvS sv st →
      ∃ (store' : List (store_v v)) (tenvS' : tenv_store) (n : Nat),
        store_type_extension tenvS tenvS' ∧
        store_alloc sv store = (store', n) ∧
        type_s cm store' tenvS' ∧
        FLOOKUP tenvS' n = some st := by
  intro cm tenvS store sv st ⟨hok, hs, hsv⟩
  have hnone : FLOOKUP tenvS (LENGTH store) = none := by
    cases h : FLOOKUP tenvS (LENGTH store) with
    | none => rfl
    | some z =>
      obtain ⟨x, hx⟩ := (hs (LENGTH store)).1.1 ⟨z, h⟩
      simp [store_lookup] at hx
  have hlook : ∀ l, FLOOKUP (FUNION (FUPDATE FEMPTY (LENGTH store, st)) tenvS) l =
      if l = LENGTH store then some st else FLOOKUP tenvS l := by
    intro l
    by_cases hl : l = LENGTH store
    · rw [if_pos hl]
      exact Aux.FUNION_look_some (by simp [FUPDATE, hl])
    · rw [if_neg hl]
      exact Aux.FUNION_look_none (by simp [FUPDATE, FEMPTY, hl])
  have hsub : SUBMAP tenvS (FUNION (FUPDATE FEMPTY (LENGTH store, st)) tenvS) := by
    intro x hx
    have hne : x ≠ LENGTH store := by
      rintro rfl
      simp only [FDOM] at hx
      simp only [FLOOKUP] at hnone
      rw [hnone] at hx; simp at hx
    have e : (FUNION (FUPDATE FEMPTY (LENGTH store, st)) tenvS).look x = tenvS.look x := by
      have := hlook x; simp only [FLOOKUP] at this; rw [this, if_neg hne]
    simp only [FDOM, FAPPLY, e]
    exact ⟨hx, trivial⟩
  refine ⟨store ++ [sv], FUNION (FUPDATE FEMPTY (LENGTH store, st)) tenvS, LENGTH store,
    ⟨FUPDATE FEMPTY (LENGTH store, st), rfl, fun l => ?_⟩, rfl, ?_, by rw [hlook, if_pos rfl]⟩
  · by_cases hl : l = LENGTH store
    · right; rw [hl]; exact hnone
    · left; simp [FLOOKUP, FUPDATE, FEMPTY, hl]
  · intro l
    rw [hlook, Aux.store_lookup_append_one]
    by_cases hl : l = LENGTH store
    · rw [if_pos hl, if_pos hl]
      refine ⟨⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩, ?_⟩
      intro st' sv' ⟨h1, h2⟩
      cases h1; cases h2
      exact Aux.type_sv_weakS hsv hsub
    · rw [if_neg hl, if_neg hl]
      refine ⟨(hs l).1, ?_⟩
      intro st' sv' hh
      exact Aux.type_sv_weakS ((hs l).2 st' sv' hh) hsub

theorem _root_.Aux.list_to_v_of_v_to_list :
    ∀ (xs : List v) (x : v), v_to_list x = some xs → list_to_v xs = x := by
  intro xs
  induction xs with
  | nil =>
    intro x h
    cases x with
    | Conv st l =>
      rcases st with _ | st
      · simp [v_to_list] at h
      · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
        · simp only [v_to_list] at h
          split at h
          · rename_i hst; subst hst; rfl
          · cases h
        · simp [v_to_list] at h
        · simp only [v_to_list] at h
          split at h
          · cases hv : v_to_list b <;> rw [hv] at h <;> simp at h
          · cases h
        · simp [v_to_list] at h
    | _ => simp [v_to_list] at h
  | cons y ys ih =>
    intro x h
    cases x with
    | Conv st l =>
      rcases st with _ | st
      · simp [v_to_list] at h
      · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
        · simp only [v_to_list] at h; split at h <;> simp at h
        · simp [v_to_list] at h
        · simp only [v_to_list] at h
          split at h
          · rename_i hst; subst hst
            cases hv : v_to_list b with
            | none => rw [hv] at h; cases h
            | some vs =>
              rw [hv] at h
              simp only [Option.some.injEq, List.cons.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [list_to_v, ih b hv]
          · cases h
        · simp [v_to_list] at h
    | _ => simp [v_to_list] at h

/- HOL4: Theorem type_v_list_to_v:
  !x xs t.
    type_v n ctMap tenvS x t /\
    v_to_list x = SOME xs ==>
    type_v n ctMap tenvS (list_to_v xs) t -/
theorem type_v_list_to_v (n : Nat) (cm : ctMap) (tenvS : tenv_store) :
    ∀ (x : v) (xs : List v) (ty : t),
      type_v n cm tenvS x ty ∧ v_to_list x = some xs → type_v n cm tenvS (list_to_v xs) ty := by
  intro x xs ty ⟨h, hv⟩
  rw [Aux.list_to_v_of_v_to_list xs x hv]; exact h

/- HOL4: Theorem type_v_list_to_v_APPEND:
  !xs ys t.
    ctMap_has_lists ctMap /\
    type_v 0 ctMap tenvS (list_to_v xs) (Tapp [t] Tlist_num) /\
    type_v 0 ctMap tenvS (list_to_v ys) (Tapp [t] Tlist_num)
    ==>
    type_v 0 ctMap tenvS (list_to_v (xs ++ ys)) (Tapp [t] Tlist_num) -/
theorem type_v_list_to_v_APPEND (cm : ctMap) (tenvS : tenv_store) :
    ∀ (xs ys : List v) (ty : t),
      ctMap_has_lists cm ∧
      type_v 0 cm tenvS (list_to_v xs) (Tapp [ty] Tlist_num) ∧
      type_v 0 cm tenvS (list_to_v ys) (Tapp [ty] Tlist_num) →
      type_v 0 cm tenvS (list_to_v (xs ++ ys)) (Tapp [ty] Tlist_num) := by
  intro xs
  induction xs with
  | nil => intro ys ty ⟨_, _, h⟩; simpa using h
  | cons x xs ih =>
    intro ys ty ⟨hls, hx, hy⟩
    simp only [list_to_v, List.cons_append] at hx ⊢
    cases hx
    have hl : FLOOKUP cm (TypeStamp (mlit "::") list_type_num 1) = some _ := ‹_›
    have hfv : EVERY (check_freevars 0 []) [ty] := ‹_›
    have h4 : ∀ i, i < LENGTH [x, list_to_v xs] → _ := ‹∀ i, i < LENGTH [x, list_to_v xs] → _›
    rw [hls.2.1] at hl
    simp only [Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, -⟩ := hl
    have e0 : type_v 0 cm tenvS x ty := by
      have := h4 0 (by simp)
      simpa [EL, HD, TL, typeSystem.type_subst, FUPDATE_LIST, FUPDATE, FLOOKUP, FEMPTY, ZIP]
        using this
    have e1 : type_v 0 cm tenvS (list_to_v xs) (Tapp [ty] Tlist_num) := by
      have := h4 1 (by simp)
      simpa [EL, HD, TL, typeSystem.type_subst, FUPDATE_LIST, FUPDATE, FLOOKUP, FEMPTY, ZIP, Tlist]
        using this
    have hall := ih ys ty ⟨hls, e1, hy⟩
    refine type_v.conv_some (tvs' := [mlit "'a"])
      (ts := [Tvar (mlit "'a"), Tlist (Tvar (mlit "'a"))]) hfv rfl (by simp) ?_ hls.2.1
    intro i hi
    rcases i with _ | _ | i
    · simpa [EL, HD, TL, typeSystem.type_subst, FUPDATE_LIST, FUPDATE, FLOOKUP, FEMPTY, ZIP]
        using e0
    · simpa [EL, HD, TL, typeSystem.type_subst, FUPDATE_LIST, FUPDATE, FLOOKUP, FEMPTY, ZIP, Tlist]
        using hall
    · exfalso; simp at hi; omega

/- HOL4: Theorem do_eq_Boolv:
  do_eq (Boolv b) (Boolv b') = Eq_val (b = b') -/
theorem do_eq_Boolv (b b' : Prop) : do_eq (Boolv b) (Boolv b') = Eq_val (b ↔ b') := by
  by_cases hb : b <;> by_cases hb' : b' <;>
    simp [Boolv, hb, hb', do_eq, do_eq_list, ctor_same_type, same_type]

/- HOL4: Theorem prim_canonical_Boolv_thm:
  (type_v tvs ctMap tenvS v Tbool ∧ ctMap_ok ctMap ∧ ctMap_has_bools ctMap ⇒
  (∃b. v = Boolv b)) -/
theorem prim_canonical_Boolv_thm (tvs : Nat) (cm : ctMap) (tenvS : tenv_store) (x : v) :
    type_v tvs cm tenvS x Tbool ∧ ctMap_ok cm ∧ ctMap_has_bools cm → ∃ b, x = Boolv b := by
  intro ⟨h, hok, hb⟩
  rcases Aux.Boolv_cases tvs cm tenvS x h hok hb with e | e
  · exact ⟨_, e⟩
  · exact ⟨_, e⟩

/- HOL4: Theorem prim_canonical_Boolv_cases[local]:
  type_v tvs ctMap tenvS v (Tapp [] Tbool_num) ∧
  ctMap_ok ctMap ∧
  ctMap_has_bools ctMap ⇒
  v = Boolv T ∨ v = Boolv F -/
theorem prim_canonical_Boolv_cases (tvs : Nat) (cm : ctMap) (tenvS : tenv_store) (x : v) :
    type_v tvs cm tenvS x (Tapp [] Tbool_num) ∧ ctMap_ok cm ∧ ctMap_has_bools cm →
    x = Boolv True ∨ x = Boolv False := by
  intro ⟨h, hok, hb⟩
  exact Aux.Boolv_cases tvs cm tenvS x h hok hb


def _root_.Aux.TypedPrimitive {φ : Type} (cm : ctMap) (S : tenv_store) (ty : t)
    (out : Option ((List (store_v v) × ffi_state φ) × result v v)) : Prop :=
  ∃ S' s' f' r, store_type_extension S S' ∧ type_s cm s' S' ∧ out = some ((s', f'), r) ∧
    match r with
    | Rval x => type_v 0 cm S' x ty
    | Rerr (Rraise x) => type_v 0 cm S' x Texn
    | Rerr (Rabort (Rffi_error _)) => True
    | Rerr (Rabort _) => False

section
variable {φ : Type} {cm : ctMap} {S : tenv_store} {s : List (store_v v)} {f : ffi_state φ}

theorem _root_.Aux.returnsTyped {x ty} (hs : type_s cm s S) (hx : type_v 0 cm S x ty) :
    Aux.TypedPrimitive cm S ty (some ((s, f), Rval x)) :=
  ⟨S, s, f, Rval x, store_type_extension_refl S, hs, rfl, hx⟩

theorem _root_.Aux.raisesTyped {x ty} (hs : type_s cm s S) (hx : type_v 0 cm S x Texn) :
    Aux.TypedPrimitive cm S ty (some ((s, f), Rerr (Rraise x))) :=
  ⟨S, s, f, Rerr (Rraise x), store_type_extension_refl S, hs, rfl, hx⟩

theorem _root_.Aux.exceptionTyped {st} (hl : FLOOKUP cm st = some ([], [], Texn_num)) :
    type_v 0 cm S (Conv (some st) []) Texn :=
  type_v.conv_some (tvs' := []) (ts := []) trivial rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero _)) hl

theorem _root_.Aux.unitTyped : type_v 0 cm S (Conv none []) (Ttup []) :=
  type_v.conv_none rfl (fun i hi => absurd hi (Nat.not_lt_zero _))

theorem _root_.Aux.typedElement {xs : List v} {ty} (hx : EVERY (fun x => type_v 0 cm S x ty) xs)
    (n) (hn : n < LENGTH xs) : type_v 0 cm S (EL n xs) ty := by
  rw [Aux.PartB_EL_eq n xs hn]
  exact (Aux.PartB_EVERY_iff _ _).1 hx _ (List.getElem_mem _)

theorem _root_.Aux.updatedElements {α : Type} {P : α → Prop} {x} (hx : P x) :
    ∀ {xs} n, EVERY P xs → EVERY P (LUPDATE x n xs)
  | [], _, _ => by cases ‹Nat› <;> trivial
  | _::_, 0, h => ⟨hx, h.2⟩
  | _::_, n+1, h => ⟨h.1, Aux.updatedElements hx n h.2⟩

theorem _root_.Aux.repeatedElements {α : Type} {P : α → Prop} {x} (hx : P x) :
    ∀ n, EVERY P (REPLICATE n x)
  | 0 => trivial
  | n+1 => ⟨hx, Aux.repeatedElements hx n⟩

theorem _root_.Aux.checkedValue {x ty} (good : good_ctMap cm) (hv : type_v 0 cm S x (t_of ty)) :
    check_type ty x := by
  have pc := prim_canonical_values_thm 0 cm S x [] Tint Tint [] Tint
  cases ty with
  | BoolT => exact Aux.Boolv_cases 0 cm S x hv good.1 good.2.1
  | IntT => exact pc.1 ⟨hv, good.1⟩
  | CharT => exact pc.2.1 ⟨hv, good.1⟩
  | StrT => exact pc.2.2.1 ⟨hv, good.1⟩
  | WordT w => cases w <;> first | exact pc.2.2.2.1 ⟨hv, good.1⟩ | exact pc.2.2.2.2.1 ⟨hv, good.1⟩
  | Float64T => exact pc.2.2.2.2.2.1 ⟨hv, good.1⟩

theorem _root_.Aux.checkedTyped {x ty} (good : good_ctMap cm) (hv : check_type ty x) :
    type_v 0 cm S x (t_of ty) := by
  rcases prim_type_cases ty with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | (rcases hv with rfl | rfl <;> exact type_v_Boolv _ _ _ _ good.2.1)
          | (obtain ⟨_, rfl⟩ := hv; constructor)

local macro "typedResult" good:ident hs:ident : tactic => `(tactic| first
  | exact Aux.raisesTyped $hs (Aux.exceptionTyped (show ctMap_has_exns _ from ($good).2.2.1).2.2.2)
  | (apply Aux.returnsTyped $hs; first
    | assumption | exact Aux.unitTyped
    | exact type_v.lit_int | exact type_v.lit_str | exact type_v.lit_char | exact type_v.lit_word8
    | exact type_v_Boolv _ _ _ _ ($good).2.1
    | exact Aux.typedElement (by assumption) _ (by omega)))

theorem _root_.Aux.typedVector {a xs} (hf : check_freevars 0 [] (Tvector a))
    (h : EVERY (fun x => type_v 0 cm S x a) xs) : type_v 0 cm S (Vectorv xs) (Tvector a) :=
  type_v.vectorv (by simpa [Tvector, check_freevars, EVERY] using hf) ((Aux.PartB_EVERY_iff _ _).1 h)

theorem _root_.Aux.resultAllocation {n ty cell s' S'} (hs : type_s cm s' S')
    (ext : store_type_extension S S') (hv : type_v 0 cm S' (Loc True n) ty)
    (he : store_alloc cell s = (s', n)) :
    Aux.TypedPrimitive cm S ty (some (((store_alloc cell s).1, f), Rval (Loc True (store_alloc cell s).2))) := by
  rw [he]
  exact ⟨S', s', f, _, ext, hs, rfl, hv⟩

theorem _root_.Aux.typedChars (ls : ctMap_has_lists cm) (cs : List char) :
    type_v 0 cm S (list_to_v (MAP (fun c => Litv (.Char c)) cs)) (Tlist Tchar) := by
  induction cs with
  | nil =>
    exact type_v.conv_some (tvs' := [mlit "'a"]) (ts := []) (ts' := [Tchar])
      ⟨by simp [Tchar, check_freevars, EVERY], trivial⟩ rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero _)) ls.1
  | cons c cs ih =>
    refine type_v.conv_some (tvs' := [mlit "'a"]) (ts := [Tvar (mlit "'a"), Tlist (Tvar (mlit "'a"))])
      (ts' := [Tchar]) ⟨by simp [Tchar, check_freevars, EVERY], trivial⟩ rfl rfl ?_ ls.2.1
    intro i hi
    rcases i with _ | _ | i
    · simpa [EL, HD, TL, MAP, typeSystem.type_subst, FUPDATE_LIST, FUPDATE, FLOOKUP, FEMPTY, ZIP]
        using (type_v.lit_char (tvs := 0) (cm := cm) (tenvS := S) (c := c))
    · simpa [EL, HD, TL, MAP, typeSystem.type_subst, FUPDATE_LIST, FUPDATE, FLOOKUP, FEMPTY, ZIP, Tlist]
        using ih
    · simp [LENGTH, MAP] at hi
      omega

theorem _root_.Aux.arithDefined {a ty xs} (ha : supported_arith a ty = some (LENGTH xs)) :
    ∃ z, do_arith a ty xs = some z := by
  rcases prim_type_cases ty with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases a
  all_goals try (rename_i d; first | (guard_hyp d : div_round; cases d) | (guard_hyp d : shift; cases d))
  all_goals simp [supported_arith, MEM] at ha
  all_goals rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, xs⟩⟩⟩⟩ <;> simp [LENGTH] at ha
  all_goals exact ⟨_, rfl⟩

theorem _root_.Aux.checkedArithmeticArgs {ty} (good : good_ctMap cm) :
    ∀ {xs ts}, LIST_REL (type_v 0 cm S) xs ts → EVERY (fun t => t = t_of ty) ts → EVERY (check_type ty) xs
  | [], [], _, _ => trivial
  | _::_, _::_, hr, he => ⟨Aux.checkedValue good (he.1 ▸ hr.1), Aux.checkedArithmeticArgs good hr.2 he.2⟩
  | [], _::_, hr, _ | _::_, [], hr, _ => hr.elim

theorem _root_.Aux.byteWriteSome {n ws s'} (hs : type_s cm s S) (hl : FLOOKUP S n = some W8array_t)
    (he : store_assign n (W8array ws) s = some s') : type_s cm s' S := by
  obtain ⟨_, hu, hs'⟩ := store_assign_type_sound cm S s (W8array ws) W8array_t n ⟨hs, hl, trivial⟩
  cases hu.symm.trans he
  exact hs'

theorem _root_.Aux.byteWriteDefined {n ws} (hs : type_s cm s S) (hl : FLOOKUP S n = some W8array_t) :
    store_assign n (W8array ws) s ≠ none := by
  obtain ⟨_, hu, _⟩ := store_assign_type_sound cm S s (W8array ws) W8array_t n ⟨hs, hl, trivial⟩
  rw [hu]
  exact Option.some_ne_none _

theorem _root_.Aux.reverseTypedArgs {α β : Type} {R : α → β → Prop} :
    ∀ {xs ys}, LIST_REL R xs ys → LIST_REL R xs.reverse ys.reverse
  | [], [], _ => trivial
  | _::xs, _::ys, h => by
    simp only [List.reverse_cons]
    exact Aux.LIST_REL_append _ _ _ _ _ (Aux.reverseTypedArgs h.2) ⟨h.1, trivial⟩
  | [], _::_, h | _::_, [], h => h.elim

theorem _root_.Aux.byteWritePossible {n ws} (hs : type_s cm s S) (hl : FLOOKUP S n = some W8array_t) :
    ¬ (∀ s', store_assign n (W8array ws) s = some s' → False) := by
  obtain ⟨_, hu, _⟩ := store_assign_type_sound cm S s (W8array ws) W8array_t n ⟨hs, hl, trivial⟩
  exact fun hn => hn _ hu

theorem _root_.Aux.typedArguments1 {xs t0} (hr : LIST_REL (type_v 0 cm S) xs [t0]) :
    ∃ x0, xs = [x0] ∧ type_v 0 cm S x0 t0 := by
  have tail0 := Aux.LIST_REL_flip _ _ hr
  obtain ⟨x0, _, rfl, h0, tail1⟩ := Aux.consRelated tail0
  obtain rfl := Aux.nilRelated tail1
  exact ⟨x0, rfl, h0⟩

theorem _root_.Aux.typedArguments2 {xs t0 t1} (hr : LIST_REL (type_v 0 cm S) xs [t0, t1]) :
    ∃ x0 x1, xs = [x0, x1] ∧ type_v 0 cm S x0 t0 ∧ type_v 0 cm S x1 t1 := by
  have tail0 := Aux.LIST_REL_flip _ _ hr
  obtain ⟨x0, _, rfl, h0, tail1⟩ := Aux.consRelated tail0
  obtain ⟨x1, _, rfl, h1, tail2⟩ := Aux.consRelated tail1
  obtain rfl := Aux.nilRelated tail2
  exact ⟨x0, x1, rfl, h0, h1⟩

theorem _root_.Aux.typedArguments3 {xs t0 t1 t2} (hr : LIST_REL (type_v 0 cm S) xs [t0, t1, t2]) :
    ∃ x0 x1 x2, xs = [x0, x1, x2] ∧ type_v 0 cm S x0 t0 ∧ type_v 0 cm S x1 t1 ∧ type_v 0 cm S x2 t2 := by
  have tail0 := Aux.LIST_REL_flip _ _ hr
  obtain ⟨x0, _, rfl, h0, tail1⟩ := Aux.consRelated tail0
  obtain ⟨x1, _, rfl, h1, tail2⟩ := Aux.consRelated tail1
  obtain ⟨x2, _, rfl, h2, tail3⟩ := Aux.consRelated tail2
  obtain rfl := Aux.nilRelated tail3
  exact ⟨x0, x1, x2, rfl, h0, h1, h2⟩

theorem _root_.Aux.typedArguments4 {xs t0 t1 t2 t3} (hr : LIST_REL (type_v 0 cm S) xs [t0, t1, t2, t3]) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] ∧ type_v 0 cm S x0 t0 ∧ type_v 0 cm S x1 t1 ∧ type_v 0 cm S x2 t2 ∧ type_v 0 cm S x3 t3 := by
  have tail0 := Aux.LIST_REL_flip _ _ hr
  obtain ⟨x0, _, rfl, h0, tail1⟩ := Aux.consRelated tail0
  obtain ⟨x1, _, rfl, h1, tail2⟩ := Aux.consRelated tail1
  obtain ⟨x2, _, rfl, h2, tail3⟩ := Aux.consRelated tail2
  obtain ⟨x3, _, rfl, h3, tail4⟩ := Aux.consRelated tail3
  obtain rfl := Aux.nilRelated tail4
  exact ⟨x0, x1, x2, x3, rfl, h0, h1, h2, h3⟩

theorem _root_.Aux.typedArguments5 {xs t0 t1 t2 t3 t4} (hr : LIST_REL (type_v 0 cm S) xs [t0, t1, t2, t3, t4]) :
    ∃ x0 x1 x2 x3 x4, xs = [x0, x1, x2, x3, x4] ∧ type_v 0 cm S x0 t0 ∧ type_v 0 cm S x1 t1 ∧ type_v 0 cm S x2 t2 ∧ type_v 0 cm S x3 t3 ∧ type_v 0 cm S x4 t4 := by
  have tail0 := Aux.LIST_REL_flip _ _ hr
  obtain ⟨x0, _, rfl, h0, tail1⟩ := Aux.consRelated tail0
  obtain ⟨x1, _, rfl, h1, tail2⟩ := Aux.consRelated tail1
  obtain ⟨x2, _, rfl, h2, tail3⟩ := Aux.consRelated tail2
  obtain ⟨x3, _, rfl, h3, tail4⟩ := Aux.consRelated tail3
  obtain ⟨x4, _, rfl, h4, tail5⟩ := Aux.consRelated tail4
  obtain rfl := Aux.nilRelated tail5
  exact ⟨x0, x1, x2, x3, x4, rfl, h0, h1, h2, h3, h4⟩

theorem _root_.Aux.typedEquality {a : t} {x0 x1 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tbool)
    (h0 : type_v 0 cm S x0 a) (h1 : type_v 0 cm S x1 a) :
    Aux.TypedPrimitive cm S Tbool (do_app (s, f) Equality [x0, x1]) := by
  have hn := (eq_same_type (β := Unit)).1 x0 x1 0 cm () S a ⟨good.1, h0, h1⟩
  dsimp only [do_app]
  repeat' split
  all_goals first | contradiction | typedResult good hs

theorem _root_.Aux.typedPolyCompare {a : t} {x0 x1 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tint)
    (h0 : type_v 0 cm S x0 a) (h1 : type_v 0 cm S x1 a) :
    Aux.TypedPrimitive cm S Tint (do_app (s, f) PolyCompare [x0, x1]) := by
  have hn := (eq_same_type (β := Unit)).1 x0 x1 0 cm () S a ⟨good.1, h0, h1⟩
  have he := do_compare_eq.1 x0 x1
  dsimp only [do_app]
  repeat' split
  all_goals first | typedResult good hs | grind

theorem _root_.Aux.typedOpassign {a : t} {x0 x1 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Ttup []))
    (h0 : type_v 0 cm S x0 (Tref a)) (h1 : type_v 0 cm S x1 a) :
    Aux.TypedPrimitive cm S (Ttup []) (do_app (s, f) Opassign [x0, x1]) := by
  obtain ⟨n0, val0, rfl, look0, typed0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] a Tint s a).2.2.2.2.2.2.2.2.1 ⟨h0, good.1, hs⟩
  have hl : FLOOKUP S n0 = some (Ref_t a) := by cases h0; assumption
  dsimp only [do_app]
  obtain ⟨s', hu, hs'⟩ := store_assign_type_sound cm S s (Refv x1) (Ref_t a) n0 ⟨hs, hl, h1⟩
  rw [hu]
  exact Aux.returnsTyped hs' Aux.unitTyped

theorem _root_.Aux.typedOpref {a : t} {x0 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Tref a))
    (h0 : type_v 0 cm S x0 a) :
    Aux.TypedPrimitive cm S (Tref a) (do_app (s, f) Opref [x0]) := by
  dsimp only [do_app]
  obtain ⟨s', S', n, ext, he, hs', hl⟩ := store_alloc_type_sound cm S s
    (Refv x0) (Ref_t a) ⟨good.1, hs, h0⟩
  exact Aux.resultAllocation hs' ext (type_v.loc_ref (by simpa [Tref, Tarray, check_freevars, EVERY] using hf) hl) he

theorem _root_.Aux.typedOpderef {a : t} {x0 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] a)
    (h0 : type_v 0 cm S x0 (Tref a)) :
    Aux.TypedPrimitive cm S a (do_app (s, f) Opderef [x0]) := by
  obtain ⟨n0, val0, rfl, look0, typed0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] a Tint s a).2.2.2.2.2.2.2.2.1 ⟨h0, good.1, hs⟩
  dsimp only [do_app]
  simp only [look0]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedAw8alloc {x0 x1 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tword8array)
    (h0 : type_v 0 cm S x0 Tint) (h1 : type_v 0 cm S x1 Tword8) :
    Aux.TypedPrimitive cm S Tword8array (do_app (s, f) Aw8alloc [x0, x1]) := by
  obtain ⟨z0, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).1 ⟨h0, good.1⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).2.2.2.1 ⟨h1, good.1⟩
  dsimp only [do_app]
  split
  · typedResult good hs
  obtain ⟨s', S', n, ext, he, hs', hl⟩ := store_alloc_type_sound cm S s
    (W8array (REPLICATE (Num (ABS (I z0))) z1)) W8array_t ⟨good.1, hs, trivial⟩
  exact Aux.resultAllocation hs' ext (type_v.loc_w8array hl) he

theorem _root_.Aux.typedAw8sub {x0 x1 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tword8)
    (h0 : type_v 0 cm S x0 Tword8array) (h1 : type_v 0 cm S x1 Tint) :
    Aux.TypedPrimitive cm S Tword8 (do_app (s, f) Aw8sub [x0, x1]) := by
  obtain ⟨n0, ws0, rfl, look0, map0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).2.2.2.2.2.2.2.2.2.1 ⟨h0, good.1, hs⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  dsimp only [do_app]
  simp only [look0]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedAw8ScanEq {x0 x1 x2 x3 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tint)
    (h0 : type_v 0 cm S x0 Tint) (h1 : type_v 0 cm S x1 Tint) (h2 : type_v 0 cm S x2 Tword8) (h3 : type_v 0 cm S x3 Tword8array) :
    Aux.TypedPrimitive cm S Tint (do_app (s, f) Aw8ScanEq [x0, x1, x2, x3]) := by
  obtain ⟨z0, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).1 ⟨h0, good.1⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  obtain ⟨z2, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x2 [] Tint Tint s Tint).2.2.2.1 ⟨h2, good.1⟩
  obtain ⟨n3, ws3, rfl, look3, map3⟩ :=
    (prim_canonical_values_thm 0 cm S x3 [] Tint Tint s Tint).2.2.2.2.2.2.2.2.2.1 ⟨h3, good.1, hs⟩
  dsimp only [do_app]
  simp only [look3]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedAw8ScanNeq {x0 x1 x2 x3 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tint)
    (h0 : type_v 0 cm S x0 Tint) (h1 : type_v 0 cm S x1 Tint) (h2 : type_v 0 cm S x2 Tword8) (h3 : type_v 0 cm S x3 Tword8array) :
    Aux.TypedPrimitive cm S Tint (do_app (s, f) Aw8ScanNeq [x0, x1, x2, x3]) := by
  obtain ⟨z0, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).1 ⟨h0, good.1⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  obtain ⟨z2, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x2 [] Tint Tint s Tint).2.2.2.1 ⟨h2, good.1⟩
  obtain ⟨n3, ws3, rfl, look3, map3⟩ :=
    (prim_canonical_values_thm 0 cm S x3 [] Tint Tint s Tint).2.2.2.2.2.2.2.2.2.1 ⟨h3, good.1, hs⟩
  dsimp only [do_app]
  simp only [look3]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedAw8length {x0 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tint)
    (h0 : type_v 0 cm S x0 Tword8array) :
    Aux.TypedPrimitive cm S Tint (do_app (s, f) Aw8length [x0]) := by
  obtain ⟨n0, ws0, rfl, look0, map0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).2.2.2.2.2.2.2.2.2.1 ⟨h0, good.1, hs⟩
  dsimp only [do_app]
  simp only [look0]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedAw8update {x0 x1 x2 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Ttup []))
    (h0 : type_v 0 cm S x0 Tword8array) (h1 : type_v 0 cm S x1 Tint) (h2 : type_v 0 cm S x2 Tword8) :
    Aux.TypedPrimitive cm S (Ttup []) (do_app (s, f) Aw8update [x0, x1, x2]) := by
  obtain ⟨n0, ws0, rfl, look0, map0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).2.2.2.2.2.2.2.2.2.1 ⟨h0, good.1, hs⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  obtain ⟨z2, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x2 [] Tint Tint s Tint).2.2.2.1 ⟨h2, good.1⟩
  dsimp only [do_app]
  simp only [look0]
  repeat' split
  all_goals first
    | typedResult good hs
    | exact ⟨S, s, f, _, store_type_extension_refl _, hs, rfl, trivial⟩
    | (rename_i hu; exact Aux.returnsTyped (Aux.byteWriteSome hs map0 hu) Aux.unitTyped)
    | (rename_i hu; exact (Aux.byteWriteDefined hs map0 hu).elim)

theorem _root_.Aux.typedAw8subBit {x0 x1 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tbool)
    (h0 : type_v 0 cm S x0 Tword8array) (h1 : type_v 0 cm S x1 Tint) :
    Aux.TypedPrimitive cm S Tbool (do_app (s, f) Aw8subBit [x0, x1]) := by
  obtain ⟨n0, ws0, rfl, look0, map0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).2.2.2.2.2.2.2.2.2.1 ⟨h0, good.1, hs⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  dsimp only [do_app]
  simp only [look0]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedAw8updateBit {x0 x1 x2 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Ttup []))
    (h0 : type_v 0 cm S x0 Tword8array) (h1 : type_v 0 cm S x1 Tint) (h2 : type_v 0 cm S x2 Tbool) :
    Aux.TypedPrimitive cm S (Ttup []) (do_app (s, f) Aw8updateBit [x0, x1, x2]) := by
  obtain ⟨n0, ws0, rfl, look0, map0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).2.2.2.2.2.2.2.2.2.1 ⟨h0, good.1, hs⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  have hb := prim_canonical_Boolv_cases 0 cm S x2 ⟨h2, good.1, good.2.1⟩
  dsimp only [do_app]
  simp only [look0, hb, not_true_eq_false, if_false]
  repeat' split
  all_goals first
    | typedResult good hs
    | exact ⟨S, s, f, _, store_type_extension_refl _, hs, rfl, trivial⟩
    | (rename_i hu; exact Aux.returnsTyped (Aux.byteWriteSome hs map0 hu) Aux.unitTyped)
    | (rename_i hu; exact (Aux.byteWriteDefined hs map0 hu).elim)

theorem _root_.Aux.typedCopyStrStr {x0 x1 x2 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tstring)
    (h0 : type_v 0 cm S x0 Tstring) (h1 : type_v 0 cm S x1 Tint) (h2 : type_v 0 cm S x2 Tint) :
    Aux.TypedPrimitive cm S Tstring (do_app (s, f) CopyStrStr [x0, x1, x2]) := by
  obtain ⟨z0, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).2.2.1 ⟨h0, good.1⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  obtain ⟨z2, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x2 [] Tint Tint s Tint).1 ⟨h2, good.1⟩
  dsimp only [do_app]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedCopyStrAw8 {x0 x1 x2 x3 x4 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Ttup []))
    (h0 : type_v 0 cm S x0 Tstring) (h1 : type_v 0 cm S x1 Tint) (h2 : type_v 0 cm S x2 Tint) (h3 : type_v 0 cm S x3 Tword8array) (h4 : type_v 0 cm S x4 Tint) :
    Aux.TypedPrimitive cm S (Ttup []) (do_app (s, f) CopyStrAw8 [x0, x1, x2, x3, x4]) := by
  obtain ⟨z0, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).2.2.1 ⟨h0, good.1⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  obtain ⟨z2, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x2 [] Tint Tint s Tint).1 ⟨h2, good.1⟩
  obtain ⟨n3, ws3, rfl, look3, map3⟩ :=
    (prim_canonical_values_thm 0 cm S x3 [] Tint Tint s Tint).2.2.2.2.2.2.2.2.2.1 ⟨h3, good.1, hs⟩
  obtain ⟨z4, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x4 [] Tint Tint s Tint).1 ⟨h4, good.1⟩
  dsimp only [do_app]
  simp only [look3]
  repeat' split
  all_goals first
    | typedResult good hs
    | exact ⟨S, s, f, _, store_type_extension_refl _, hs, rfl, trivial⟩
    | (rename_i hu; exact Aux.returnsTyped (Aux.byteWriteSome hs map3 hu) Aux.unitTyped)
    | (rename_i hu; exact (Aux.byteWritePossible hs map3 hu).elim)

theorem _root_.Aux.typedCopyAw8Str {x0 x1 x2 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tstring)
    (h0 : type_v 0 cm S x0 Tword8array) (h1 : type_v 0 cm S x1 Tint) (h2 : type_v 0 cm S x2 Tint) :
    Aux.TypedPrimitive cm S Tstring (do_app (s, f) CopyAw8Str [x0, x1, x2]) := by
  obtain ⟨n0, ws0, rfl, look0, map0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).2.2.2.2.2.2.2.2.2.1 ⟨h0, good.1, hs⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  obtain ⟨z2, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x2 [] Tint Tint s Tint).1 ⟨h2, good.1⟩
  dsimp only [do_app]
  simp only [look0]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedCopyAw8Aw8 {x0 x1 x2 x3 x4 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Ttup []))
    (h0 : type_v 0 cm S x0 Tword8array) (h1 : type_v 0 cm S x1 Tint) (h2 : type_v 0 cm S x2 Tint) (h3 : type_v 0 cm S x3 Tword8array) (h4 : type_v 0 cm S x4 Tint) :
    Aux.TypedPrimitive cm S (Ttup []) (do_app (s, f) CopyAw8Aw8 [x0, x1, x2, x3, x4]) := by
  obtain ⟨n0, ws0, rfl, look0, map0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).2.2.2.2.2.2.2.2.2.1 ⟨h0, good.1, hs⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  obtain ⟨z2, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x2 [] Tint Tint s Tint).1 ⟨h2, good.1⟩
  obtain ⟨n3, ws3, rfl, look3, map3⟩ :=
    (prim_canonical_values_thm 0 cm S x3 [] Tint Tint s Tint).2.2.2.2.2.2.2.2.2.1 ⟨h3, good.1, hs⟩
  obtain ⟨z4, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x4 [] Tint Tint s Tint).1 ⟨h4, good.1⟩
  dsimp only [do_app]
  simp only [look0, look3]
  repeat' split
  all_goals first
    | typedResult good hs
    | exact ⟨S, s, f, _, store_type_extension_refl _, hs, rfl, trivial⟩
    | (rename_i hu; exact Aux.returnsTyped (Aux.byteWriteSome hs map3 hu) Aux.unitTyped)
    | (rename_i hu; exact (Aux.byteWritePossible hs map3 hu).elim)

theorem _root_.Aux.typedCopyVecVec {a : t} {x0 x1 x2 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Tvector a))
    (h0 : type_v 0 cm S x0 (Tvector a)) (h1 : type_v 0 cm S x1 Tint) (h2 : type_v 0 cm S x2 Tint) :
    Aux.TypedPrimitive cm S (Tvector a) (do_app (s, f) CopyVecVec [x0, x1, x2]) := by
  obtain ⟨vs0, rfl, every0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] a Tint s a).2.2.2.2.2.2.2.2.2.2.2 ⟨h0, good.1⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  obtain ⟨z2, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x2 [] Tint Tint s Tint).1 ⟨h2, good.1⟩
  dsimp only [do_app]
  split
  · typedResult good hs
  · rename_i ys he
    apply Aux.returnsTyped hs (Aux.typedVector hf _)
    exact EVERY_copy_array _ _ none _ _ ys ⟨every0, trivial, he⟩

theorem _root_.Aux.typedCopyVecArr {a : t} {x0 x1 x2 x3 x4 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Ttup []))
    (h0 : type_v 0 cm S x0 (Tvector a)) (h1 : type_v 0 cm S x1 Tint) (h2 : type_v 0 cm S x2 Tint) (h3 : type_v 0 cm S x3 (Tarray a)) (h4 : type_v 0 cm S x4 Tint) :
    Aux.TypedPrimitive cm S (Ttup []) (do_app (s, f) CopyVecArr [x0, x1, x2, x3, x4]) := by
  obtain ⟨vs0, rfl, every0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] a Tint s a).2.2.2.2.2.2.2.2.2.2.2 ⟨h0, good.1⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  obtain ⟨z2, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x2 [] Tint Tint s Tint).1 ⟨h2, good.1⟩
  obtain ⟨n3, vs3, rfl, look3, every3, map3⟩ :=
    (prim_canonical_values_thm 0 cm S x3 [] a Tint s a).2.2.2.2.2.2.2.2.2.2.1 ⟨h3, good.1, hs⟩
  obtain ⟨z4, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x4 [] Tint Tint s Tint).1 ⟨h4, good.1⟩
  dsimp only [do_app]
  simp only [look3]
  split
  · typedResult good hs
  · rename_i ys he
    have hys := EVERY_copy_array _ _ (some (vs3, z4)) _ _ ys ⟨every0, every3, he⟩
    obtain ⟨s', hu, hs'⟩ := store_assign_type_sound cm S s (Varray ys) (Varray_t a) n3 ⟨hs, map3, hys⟩
    rw [hu]
    exact Aux.returnsTyped hs' Aux.unitTyped

theorem _root_.Aux.typedCopyArrVec {a : t} {x0 x1 x2 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Tvector a))
    (h0 : type_v 0 cm S x0 (Tarray a)) (h1 : type_v 0 cm S x1 Tint) (h2 : type_v 0 cm S x2 Tint) :
    Aux.TypedPrimitive cm S (Tvector a) (do_app (s, f) CopyArrVec [x0, x1, x2]) := by
  obtain ⟨n0, vs0, rfl, look0, every0, map0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] a Tint s a).2.2.2.2.2.2.2.2.2.2.1 ⟨h0, good.1, hs⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  obtain ⟨z2, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x2 [] Tint Tint s Tint).1 ⟨h2, good.1⟩
  dsimp only [do_app]
  simp only [look0]
  split
  · typedResult good hs
  · rename_i ys he
    apply Aux.returnsTyped hs (Aux.typedVector hf _)
    exact EVERY_copy_array _ _ none _ _ ys ⟨every0, trivial, he⟩

theorem _root_.Aux.typedCopyArrArr {a : t} {x0 x1 x2 x3 x4 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Ttup []))
    (h0 : type_v 0 cm S x0 (Tarray a)) (h1 : type_v 0 cm S x1 Tint) (h2 : type_v 0 cm S x2 Tint) (h3 : type_v 0 cm S x3 (Tarray a)) (h4 : type_v 0 cm S x4 Tint) :
    Aux.TypedPrimitive cm S (Ttup []) (do_app (s, f) CopyArrArr [x0, x1, x2, x3, x4]) := by
  obtain ⟨n0, vs0, rfl, look0, every0, map0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] a Tint s a).2.2.2.2.2.2.2.2.2.2.1 ⟨h0, good.1, hs⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  obtain ⟨z2, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x2 [] Tint Tint s Tint).1 ⟨h2, good.1⟩
  obtain ⟨n3, vs3, rfl, look3, every3, map3⟩ :=
    (prim_canonical_values_thm 0 cm S x3 [] a Tint s a).2.2.2.2.2.2.2.2.2.2.1 ⟨h3, good.1, hs⟩
  obtain ⟨z4, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x4 [] Tint Tint s Tint).1 ⟨h4, good.1⟩
  dsimp only [do_app]
  simp only [look0, look3]
  split
  · typedResult good hs
  · rename_i ys he
    have hys := EVERY_copy_array _ _ (some (vs3, z4)) _ _ ys ⟨every0, every3, he⟩
    obtain ⟨s', hu, hs'⟩ := store_assign_type_sound cm S s (Varray ys) (Varray_t a) n3 ⟨hs, map3, hys⟩
    rw [hu]
    exact Aux.returnsTyped hs' Aux.unitTyped

theorem _root_.Aux.typedImplode {x0 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tstring)
    (h0 : type_v 0 cm S x0 (Tlist Tchar)) :
    Aux.TypedPrimitive cm S Tstring (do_app (s, f) Implode [x0]) := by
  obtain ⟨vs0, list0, every0, chars0, strs0⟩ := has_lists_v_to_list x0 cm 0 S Tchar ⟨good.1, good.2.2.2, h0⟩
  obtain ⟨res0, parse0⟩ := chars0 rfl
  dsimp only [do_app]
  simp only [list0, parse0]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedExplode {x0 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Tlist Tchar))
    (h0 : type_v 0 cm S x0 Tstring) :
    Aux.TypedPrimitive cm S (Tlist Tchar) (do_app (s, f) Explode [x0]) := by
  obtain ⟨z0, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).2.2.1 ⟨h0, good.1⟩
  dsimp only [do_app]
  exact Aux.returnsTyped hs (Aux.typedChars good.2.2.2 _)

theorem _root_.Aux.typedStrsub {x0 x1 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tchar)
    (h0 : type_v 0 cm S x0 Tstring) (h1 : type_v 0 cm S x1 Tint) :
    Aux.TypedPrimitive cm S Tchar (do_app (s, f) Strsub [x0, x1]) := by
  obtain ⟨z0, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).2.2.1 ⟨h0, good.1⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  dsimp only [do_app]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedStrScanEq {x0 x1 x2 x3 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tint)
    (h0 : type_v 0 cm S x0 Tint) (h1 : type_v 0 cm S x1 Tint) (h2 : type_v 0 cm S x2 Tchar) (h3 : type_v 0 cm S x3 Tstring) :
    Aux.TypedPrimitive cm S Tint (do_app (s, f) StrScanEq [x0, x1, x2, x3]) := by
  obtain ⟨z0, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).1 ⟨h0, good.1⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  obtain ⟨z2, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x2 [] Tint Tint s Tint).2.1 ⟨h2, good.1⟩
  obtain ⟨z3, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x3 [] Tint Tint s Tint).2.2.1 ⟨h3, good.1⟩
  dsimp only [do_app]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedStrScanNeq {x0 x1 x2 x3 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tint)
    (h0 : type_v 0 cm S x0 Tint) (h1 : type_v 0 cm S x1 Tint) (h2 : type_v 0 cm S x2 Tchar) (h3 : type_v 0 cm S x3 Tstring) :
    Aux.TypedPrimitive cm S Tint (do_app (s, f) StrScanNeq [x0, x1, x2, x3]) := by
  obtain ⟨z0, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).1 ⟨h0, good.1⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  obtain ⟨z2, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x2 [] Tint Tint s Tint).2.1 ⟨h2, good.1⟩
  obtain ⟨z3, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x3 [] Tint Tint s Tint).2.2.1 ⟨h3, good.1⟩
  dsimp only [do_app]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedStrlen {x0 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tint)
    (h0 : type_v 0 cm S x0 Tstring) :
    Aux.TypedPrimitive cm S Tint (do_app (s, f) Strlen [x0]) := by
  obtain ⟨z0, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).2.2.1 ⟨h0, good.1⟩
  dsimp only [do_app]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedStrcat {x0 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tstring)
    (h0 : type_v 0 cm S x0 (Tlist Tstring)) :
    Aux.TypedPrimitive cm S Tstring (do_app (s, f) Strcat [x0]) := by
  obtain ⟨vs0, list0, every0, chars0, strs0⟩ := has_lists_v_to_list x0 cm 0 S Tstring ⟨good.1, good.2.2.2, h0⟩
  obtain ⟨res0, parse0⟩ := strs0 rfl
  dsimp only [do_app]
  simp only [list0, parse0]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedVfromList {a : t} {x0 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Tvector a))
    (h0 : type_v 0 cm S x0 (Tlist a)) :
    Aux.TypedPrimitive cm S (Tvector a) (do_app (s, f) VfromList [x0]) := by
  obtain ⟨vs0, list0, every0, chars0, strs0⟩ := has_lists_v_to_list x0 cm 0 S a ⟨good.1, good.2.2.2, h0⟩
  dsimp only [do_app]
  simp only [list0]
  exact Aux.returnsTyped hs (Aux.typedVector hf every0)

theorem _root_.Aux.typedVsub {a : t} {x0 x1 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] a)
    (h0 : type_v 0 cm S x0 (Tvector a)) (h1 : type_v 0 cm S x1 Tint) :
    Aux.TypedPrimitive cm S a (do_app (s, f) Vsub [x0, x1]) := by
  obtain ⟨vs0, rfl, every0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] a Tint s a).2.2.2.2.2.2.2.2.2.2.2 ⟨h0, good.1⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  dsimp only [do_app]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedVlength {a : t} {x0 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tint)
    (h0 : type_v 0 cm S x0 (Tvector a)) :
    Aux.TypedPrimitive cm S Tint (do_app (s, f) Vlength [x0]) := by
  obtain ⟨vs0, rfl, every0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] a Tint s a).2.2.2.2.2.2.2.2.2.2.2 ⟨h0, good.1⟩
  dsimp only [do_app]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedAalloc {a : t} {x0 x1 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Tarray a))
    (h0 : type_v 0 cm S x0 Tint) (h1 : type_v 0 cm S x1 a) :
    Aux.TypedPrimitive cm S (Tarray a) (do_app (s, f) Aalloc [x0, x1]) := by
  obtain ⟨z0, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).1 ⟨h0, good.1⟩
  dsimp only [do_app]
  split
  · typedResult good hs
  obtain ⟨s', S', n, ext, he, hs', hl⟩ := store_alloc_type_sound cm S s
    (Varray (REPLICATE (Num (ABS (I z0))) x1)) (Varray_t a) ⟨good.1, hs, (Aux.repeatedElements (P := fun x => type_v 0 cm S x a) h1 _)⟩
  exact Aux.resultAllocation hs' ext (type_v.loc_varray (by simpa [Tref, Tarray, check_freevars, EVERY] using hf) hl) he

theorem _root_.Aux.typedAallocEmpty {a : t} {x0 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Tarray a))
    (h0 : type_v 0 cm S x0 (Ttup [])) :
    Aux.TypedPrimitive cm S (Tarray a) (do_app (s, f) AallocEmpty [x0]) := by
  obtain ⟨vs0, rfl, len0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).2.2.2.2.2.2.1 ⟨h0, good.1⟩
  have e : vs0 = [] := List.length_eq_zero_iff.mp len0.symm
  subst vs0
  dsimp only [do_app]
  obtain ⟨s', S', n, ext, he, hs', hl⟩ := store_alloc_type_sound cm S s
    (Varray []) (Varray_t a) ⟨good.1, hs, trivial⟩
  exact Aux.resultAllocation hs' ext (type_v.loc_varray (by simpa [Tref, Tarray, check_freevars, EVERY] using hf) hl) he

theorem _root_.Aux.typedAsub {a : t} {x0 x1 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] a)
    (h0 : type_v 0 cm S x0 (Tarray a)) (h1 : type_v 0 cm S x1 Tint) :
    Aux.TypedPrimitive cm S a (do_app (s, f) Asub [x0, x1]) := by
  obtain ⟨n0, vs0, rfl, look0, every0, map0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] a Tint s a).2.2.2.2.2.2.2.2.2.2.1 ⟨h0, good.1, hs⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  dsimp only [do_app]
  simp only [look0]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedAlength {a : t} {x0 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tint)
    (h0 : type_v 0 cm S x0 (Tarray a)) :
    Aux.TypedPrimitive cm S Tint (do_app (s, f) Alength [x0]) := by
  obtain ⟨n0, vs0, rfl, look0, every0, map0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] a Tint s a).2.2.2.2.2.2.2.2.2.2.1 ⟨h0, good.1, hs⟩
  dsimp only [do_app]
  simp only [look0]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedAupdate {a : t} {x0 x1 x2 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Ttup []))
    (h0 : type_v 0 cm S x0 (Tarray a)) (h1 : type_v 0 cm S x1 Tint) (h2 : type_v 0 cm S x2 a) :
    Aux.TypedPrimitive cm S (Ttup []) (do_app (s, f) Aupdate [x0, x1, x2]) := by
  obtain ⟨n0, vs0, rfl, look0, every0, map0⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] a Tint s a).2.2.2.2.2.2.2.2.2.2.1 ⟨h0, good.1, hs⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  obtain ⟨s', hu, hs'⟩ := store_assign_type_sound cm S s (Varray (LUPDATE x2 (Num (ABS (I z1))) vs0)) (Varray_t a) n0
    ⟨hs, map0, Aux.updatedElements (P := fun x => type_v 0 cm S x a) h2 _ every0⟩
  dsimp only [do_app]
  simp only [look0, hu]
  repeat' split
  all_goals first | typedResult good hs | exact Aux.returnsTyped hs' Aux.unitTyped

theorem _root_.Aux.typedConfigGC {x0 x1 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Ttup []))
    (h0 : type_v 0 cm S x0 Tint) (h1 : type_v 0 cm S x1 Tint) :
    Aux.TypedPrimitive cm S (Ttup []) (do_app (s, f) ConfigGC [x0, x1]) := by
  obtain ⟨z0, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).1 ⟨h0, good.1⟩
  obtain ⟨z1, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).1 ⟨h1, good.1⟩
  dsimp only [do_app]
  repeat' split
  all_goals typedResult good hs

theorem _root_.Aux.typedFFI {name} {x0 x1 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Ttup []))
    (h0 : type_v 0 cm S x0 Tstring) (h1 : type_v 0 cm S x1 Tword8array) :
    Aux.TypedPrimitive cm S (Ttup []) (do_app (s, f) (FFI name) [x0, x1]) := by
  obtain ⟨z0, rfl⟩ :=
    (prim_canonical_values_thm 0 cm S x0 [] Tint Tint s Tint).2.2.1 ⟨h0, good.1⟩
  obtain ⟨n1, ws1, rfl, look1, map1⟩ :=
    (prim_canonical_values_thm 0 cm S x1 [] Tint Tint s Tint).2.2.2.2.2.2.2.2.2.1 ⟨h1, good.1, hs⟩
  dsimp only [do_app]
  simp only [look1]
  repeat' split
  all_goals first
    | typedResult good hs
    | exact ⟨S, s, f, _, store_type_extension_refl _, hs, rfl, trivial⟩
    | (rename_i hu; exact Aux.returnsTyped (Aux.byteWriteSome hs map1 hu) Aux.unitTyped)
    | (rename_i hu; exact (Aux.byteWriteDefined hs map1 hu).elim)

theorem _root_.Aux.typedListAppend {a : t} {x0 x1 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (Tlist a))
    (h0 : type_v 0 cm S x0 (Tlist a)) (h1 : type_v 0 cm S x1 (Tlist a)) :
    Aux.TypedPrimitive cm S (Tlist a) (do_app (s, f) ListAppend [x0, x1]) := by
  obtain ⟨vs0, list0, every0, chars0, strs0⟩ := has_lists_v_to_list x0 cm 0 S a ⟨good.1, good.2.2.2, h0⟩
  obtain ⟨vs1, list1, every1, chars1, strs1⟩ := has_lists_v_to_list x1 cm 0 S a ⟨good.1, good.2.2.2, h1⟩
  dsimp only [do_app]
  simp only [list0, list1]
  exact Aux.returnsTyped hs (type_v_list_to_v_APPEND cm S _ _ _ ⟨good.2.2.2,
    type_v_list_to_v _ _ _ _ _ _ ⟨h0, list0⟩, type_v_list_to_v _ _ _ _ _ _ ⟨h1, list1⟩⟩)

theorem _root_.Aux.typedFromTo {src dst} {x0 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] (t_of dst))
    (h0 : type_v 0 cm S x0 (t_of src)) (supp : supported_conversion src dst) :
    Aux.TypedPrimitive cm S (t_of dst) (do_app (s, f) (FromTo src dst) [x0]) := by
  have hx := Aux.checkedValue good h0
  have hd : ∃ z, do_conversion x0 src dst = some z := by
    rcases prim_type_cases src with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases prim_type_cases dst with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [supported_conversion] at supp
    all_goals simp only [do_conversion] <;> (try split) <;> exact ⟨_, rfl⟩
  obtain ⟨z, he⟩ := hd
  dsimp only [do_app]
  rw [if_pos hx, he]
  cases z with
  | inr x => exact Aux.returnsTyped hs (Aux.checkedTyped good (do_conversion_check_type _ _ _ _ he))
  | inl x =>
    rcases do_conversion_INL _ _ _ _ he with rfl | rfl
    · exact Aux.raisesTyped hs (Aux.exceptionTyped good.2.2.1.2.2.1)
    · exact Aux.raisesTyped hs (Aux.exceptionTyped good.2.2.1.2.1)

theorem _root_.Aux.typedTest {tst src} {x0 x1 : v}
    (good : good_ctMap cm) (hs : type_s cm s S) (hf : check_freevars 0 [] Tbool)
    (h0 : type_v 0 cm S x0 (t_of src)) (h1 : type_v 0 cm S x1 (t_of src)) (supp : supported_test tst src) :
    Aux.TypedPrimitive cm S Tbool (do_app (s, f) (Test tst src) [x0, x1]) := by
  have hx := Aux.checkedValue good h0
  have hy := Aux.checkedValue good h1
  have hd : ∃ b, do_test tst src x0 x1 = Eq_val b := by
    cases tst with
    | Equal =>
      have hn := (eq_same_type (β := Unit)).1 x0 x1 0 cm () S (t_of src) ⟨good.1, h0, h1⟩
      simp only [do_test, if_pos (And.intro hx hy)]
      split
      · exact ⟨_, rfl⟩
      · cases he : do_eq x0 x1 with
        | Eq_val b => exact ⟨_, rfl⟩
        | Eq_type_error => exact (hn he).elim
    | Compare cmp =>
      rcases prim_type_cases src with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [supported_test, MEM] at supp
      all_goals obtain ⟨_, rfl⟩ := hx; obtain ⟨_, rfl⟩ := hy; exact ⟨_, rfl⟩
    | AltCompare cmp =>
      change src = StrT at supp
      subst src
      obtain ⟨_, rfl⟩ := hx
      obtain ⟨_, rfl⟩ := hy
      exact ⟨_, rfl⟩
  obtain ⟨b, he⟩ := hd
  dsimp only [do_app]
  rw [he]
  exact Aux.returnsTyped hs (type_v_Boolv _ _ _ _ good.2.1)

theorem _root_.Aux.typedArith {a ty xs ts} (good : good_ctMap cm) (hs : type_s cm s S)
    (hr : LIST_REL (type_v 0 cm S) xs ts) (ht : EVERY (fun t => t = t_of ty) ts)
    (ha : supported_arith a ty = some (LENGTH ts)) :
    Aux.TypedPrimitive cm S (t_of ty) (do_app (s, f) (Arith a ty) xs) := by
  have hx := Aux.checkedArithmeticArgs good hr ht
  have hl : LENGTH xs = LENGTH ts := Aux.PartB_LIST_REL_length _ _ _ hr
  rw [← hl] at ha
  obtain ⟨z, he⟩ := Aux.arithDefined ha
  dsimp only [do_app]
  rw [if_pos hx, he]
  cases z with
  | inr x => exact Aux.returnsTyped hs (Aux.checkedTyped good (do_arith_check_type _ _ _ _ he))
  | inl x =>
    rcases do_arith_INL _ _ _ _ he with rfl | rfl
    · exact Aux.raisesTyped hs (Aux.exceptionTyped good.2.2.1.2.2.1)
    · exact Aux.raisesTyped hs (Aux.exceptionTyped good.2.2.1.2.1)

theorem _root_.Aux.primitiveTyped {xs ts o ty} (good : good_ctMap cm)
    (notApp : o ≠ Opapp) (notPtr : o ≠ PtrEq) (hs : type_s cm s S) (hop : type_op o ts ty)
    (hf : check_freevars 0 [] ty) (hr : LIST_REL (type_v 0 cm S) xs ts) :
    Aux.TypedPrimitive cm S ty (do_app (s, f) o xs) := by
  unfold type_op at hop
  split at hop <;> try contradiction
  · obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨_, _, rfl, h0, h1⟩ := Aux.typedArguments2 hr
    exact Aux.typedEquality good hs hf h0 h1
  · obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨_, _, rfl, h0, h1⟩ := Aux.typedArguments2 hr
    exact Aux.typedPolyCompare good hs hf h0 h1
  · obtain ⟨ht, rfl, ha⟩ := hop
    exact Aux.typedArith good hs hr ht ha
  · obtain ⟨rfl, rfl, supp⟩ := hop
    obtain ⟨_, rfl, h0⟩ := Aux.typedArguments1 hr
    exact Aux.typedFromTo good hs hf h0 supp
  · obtain ⟨rfl, rfl, rfl, supp⟩ := hop
    obtain ⟨_, _, rfl, h0, h1⟩ := Aux.typedArguments2 hr
    exact Aux.typedTest good hs hf h0 h1 supp
  · obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨_, _, rfl, h0, h1⟩ := Aux.typedArguments2 hr
    exact Aux.typedOpassign good hs hf h0 h1
  · obtain rfl := hop
    obtain ⟨_, rfl, h0⟩ := Aux.typedArguments1 hr
    exact Aux.typedOpref good hs hf h0
  · obtain rfl := hop
    obtain ⟨_, rfl, h0⟩ := Aux.typedArguments1 hr
    exact Aux.typedOpderef good hs hf h0
  · obtain ⟨rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, rfl, h0, h1⟩ := Aux.typedArguments2 hr
    exact Aux.typedAw8alloc good hs hf h0 h1
  · obtain ⟨rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, rfl, h0, h1⟩ := Aux.typedArguments2 hr
    exact Aux.typedAw8sub good hs hf h0 h1
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, _, _, rfl, h0, h1, h2, h3⟩ := Aux.typedArguments4 hr
    exact Aux.typedAw8ScanEq good hs hf h0 h1 h2 h3
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, _, _, rfl, h0, h1, h2, h3⟩ := Aux.typedArguments4 hr
    exact Aux.typedAw8ScanNeq good hs hf h0 h1 h2 h3
  · obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨_, rfl, h0⟩ := Aux.typedArguments1 hr
    exact Aux.typedAw8length good hs hf h0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, _, rfl, h0, h1, h2⟩ := Aux.typedArguments3 hr
    exact Aux.typedAw8update good hs hf h0 h1 h2
  · obtain ⟨rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, rfl, h0, h1⟩ := Aux.typedArguments2 hr
    exact Aux.typedAw8subBit good hs hf h0 h1
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, _, rfl, h0, h1, h2⟩ := Aux.typedArguments3 hr
    exact Aux.typedAw8updateBit good hs hf h0 h1 h2
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, _, rfl, h0, h1, h2⟩ := Aux.typedArguments3 hr
    exact Aux.typedCopyStrStr good hs hf h0 h1 h2
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, _, _, _, rfl, h0, h1, h2, h3, h4⟩ := Aux.typedArguments5 hr
    exact Aux.typedCopyStrAw8 good hs hf h0 h1 h2 h3 h4
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, _, rfl, h0, h1, h2⟩ := Aux.typedArguments3 hr
    exact Aux.typedCopyAw8Str good hs hf h0 h1 h2
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, _, _, _, rfl, h0, h1, h2, h3, h4⟩ := Aux.typedArguments5 hr
    exact Aux.typedCopyAw8Aw8 good hs hf h0 h1 h2 h3 h4
  · obtain ⟨⟨a, rfl, rfl⟩, rfl, rfl⟩ := hop
    obtain ⟨_, _, _, rfl, h0, h1, h2⟩ := Aux.typedArguments3 hr
    exact Aux.typedCopyVecVec good hs hf h0 h1 h2
  · obtain ⟨⟨a, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, _, _, _, rfl, h0, h1, h2, h3, h4⟩ := Aux.typedArguments5 hr
    exact Aux.typedCopyVecArr good hs hf h0 h1 h2 h3 h4
  · obtain ⟨⟨a, rfl, rfl⟩, rfl, rfl⟩ := hop
    obtain ⟨_, _, _, rfl, h0, h1, h2⟩ := Aux.typedArguments3 hr
    exact Aux.typedCopyArrVec good hs hf h0 h1 h2
  · obtain ⟨⟨a, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, _, _, _, rfl, h0, h1, h2, h3, h4⟩ := Aux.typedArguments5 hr
    exact Aux.typedCopyArrArr good hs hf h0 h1 h2 h3 h4
  · obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨_, rfl, h0⟩ := Aux.typedArguments1 hr
    exact Aux.typedImplode good hs hf h0
  · obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨_, rfl, h0⟩ := Aux.typedArguments1 hr
    exact Aux.typedExplode good hs hf h0
  · obtain ⟨rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, rfl, h0, h1⟩ := Aux.typedArguments2 hr
    exact Aux.typedStrsub good hs hf h0 h1
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, _, _, rfl, h0, h1, h2, h3⟩ := Aux.typedArguments4 hr
    exact Aux.typedStrScanEq good hs hf h0 h1 h2 h3
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, _, _, rfl, h0, h1, h2, h3⟩ := Aux.typedArguments4 hr
    exact Aux.typedStrScanNeq good hs hf h0 h1 h2 h3
  · obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨_, rfl, h0⟩ := Aux.typedArguments1 hr
    exact Aux.typedStrlen good hs hf h0
  · obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨_, rfl, h0⟩ := Aux.typedArguments1 hr
    exact Aux.typedStrcat good hs hf h0
  · obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨_, rfl, h0⟩ := Aux.typedArguments1 hr
    exact Aux.typedVfromList good hs hf h0
  · obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨_, _, rfl, h0, h1⟩ := Aux.typedArguments2 hr
    exact Aux.typedVsub good hs hf h0 h1
  · obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨_, rfl, h0⟩ := Aux.typedArguments1 hr
    exact Aux.typedVlength good hs hf h0
  · obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨_, _, rfl, h0, h1⟩ := Aux.typedArguments2 hr
    exact Aux.typedAalloc good hs hf h0 h1
  · obtain ⟨rfl, a, rfl⟩ := hop
    obtain ⟨_, rfl, h0⟩ := Aux.typedArguments1 hr
    exact Aux.typedAallocEmpty good hs hf h0
  · obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨_, _, rfl, h0, h1⟩ := Aux.typedArguments2 hr
    exact Aux.typedAsub good hs hf h0 h1
  · obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨_, rfl, h0⟩ := Aux.typedArguments1 hr
    exact Aux.typedAlength good hs hf h0
  · obtain ⟨rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, _, rfl, h0, h1, h2⟩ := Aux.typedArguments3 hr
    exact Aux.typedAupdate good hs hf h0 h1 h2
  · obtain ⟨rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, rfl, h0, h1⟩ := Aux.typedArguments2 hr
    exact Aux.typedConfigGC good hs hf h0 h1
  · obtain ⟨rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, rfl, h0, h1⟩ := Aux.typedArguments2 hr
    exact Aux.typedFFI good hs hf h0 h1
  · obtain ⟨rfl, rfl, rfl⟩ := hop
    obtain ⟨_, _, rfl, h0, h1⟩ := Aux.typedArguments2 hr
    exact Aux.typedListAppend good hs hf h0 h1
end

/- HOL4: Theorem op_type_sound:
 !ctMap tenvS vs op ts t store (ffi : 'ffi ffi_state).
   good_ctMap ctMap ∧
   op ≠ Opapp ∧
   op ≠ PtrEq ∧
   type_s ctMap store tenvS ∧
   type_op op ts t ∧
   check_freevars 0 [] t ∧
   LIST_REL (type_v 0 ctMap tenvS) vs (REVERSE ts)
 ⇒
 ?tenvS' store' ffi' r.
   store_type_extension tenvS tenvS' ∧
   type_s ctMap store' tenvS' ∧
   do_app (store,ffi) op (REVERSE vs) = SOME ((store', ffi'), r) ∧
   case r of
   | Rval v => type_v 0 ctMap tenvS' v t
   | Rerr (Rraise v) => type_v 0 ctMap tenvS' v Texn
   | Rerr (Rabort(Rffi_error _)) => T
   | Rerr (Rabort _) => F -/
theorem op_type_sound {φ : Type} :
    ∀ (cm : ctMap) (tenvS : tenv_store) (vs : List v) (o : op) (ts : List t) (ty : t)
      (store : List (store_v v)) (ffi0 : ffi_state φ),
      good_ctMap cm ∧
      o ≠ Opapp ∧
      o ≠ PtrEq ∧
      type_s cm store tenvS ∧
      type_op o ts ty ∧
      check_freevars 0 [] ty ∧
      LIST_REL (type_v 0 cm tenvS) vs (REVERSE ts) →
      ∃ (tenvS' : tenv_store) (store' : List (store_v v)) (ffi' : ffi_state φ) (r : result v v),
        store_type_extension tenvS tenvS' ∧
        type_s cm store' tenvS' ∧
        do_app (store, ffi0) o (REVERSE vs) = some ((store', ffi'), r) ∧
        (match r with
         | Rval x => type_v 0 cm tenvS' x ty
         | Rerr (Rraise x) => type_v 0 cm tenvS' x Texn
         | Rerr (Rabort (Rffi_error _)) => True
         | Rerr (Rabort _) => False) := by
  rintro cm S vs o ts ty s f ⟨good, notApp, notPtr, hs, hop, hf, hr⟩
  have hvs := Aux.reverseTypedArgs hr
  simp only [REVERSE, List.reverse_reverse] at hvs
  exact Aux.primitiveTyped good notApp notPtr hs hop hf hvs

theorem _root_.Aux.LIST_REL_rev {α β : Type} (R : α → β → Prop) :
    ∀ (l1 : List α) (l2 : List β), LIST_REL R l1 l2 → LIST_REL R l1.reverse l2.reverse
  | [], [], _ => trivial
  | a :: l1, b :: l2, ⟨h1, h2⟩ => by
    simp only [List.reverse_cons]
    exact Aux.LIST_REL_append R _ _ _ _ (Aux.LIST_REL_rev R l1 l2 h2) ⟨h1, trivial⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem _root_.Aux.FUPDATE_LIST_REVERSE {α β : Type} (l : List (α × β)) :
    FUPDATE_LIST FEMPTY (REVERSE l) = alist_to_fmap l := by
  simp [FUPDATE_LIST, alist_to_fmap, List.foldl_reverse]

/- HOL4: Theorem build_conv_type_sound:
 !envC cn vs tvs ts ctMap tenvS ts' tn tenvC tvs' tenvE l.
 nsAll2 (type_ctor ctMap) envC tenvC ∧
 do_con_check envC (SOME cn) l ∧
 num_tvs tenvE = 0 ∧
 EVERY (check_freevars (num_tvs (bind_tvar tvs tenvE)) []) ts' ∧
 LENGTH tvs' = LENGTH ts' ∧
 LIST_REL (type_v tvs ctMap tenvS) vs
   (REVERSE (MAP (type_subst (alist_to_fmap (ZIP (tvs',ts')))) ts)) ∧
 nsLookup tenvC cn = SOME (tvs',ts,tn)
 ⇒
 ?v.
   build_conv envC (SOME cn) (REVERSE vs) = SOME v ∧
   type_v tvs ctMap tenvS v (Tapp ts' tn) -/
theorem build_conv_type_sound :
    ∀ (envC : «namespace» mlstring mlstring (Nat × stamp)) (cn : «namespace».id mlstring mlstring)
      (vs : List v) (tvs : Nat) (ts : List t) (cm : ctMap) (tenvS : tenv_store) (ts' : List t)
      (tn : type_ident) (tenvC : «namespace» mlstring mlstring (List tvarN × List t × type_ident))
      (tvs' : List tvarN) (tenvE : tenv_val_exp) (l : Nat),
      nsAll2 (type_ctor cm) envC tenvC ∧
      do_con_check envC (some cn) l ∧
      num_tvs tenvE = 0 ∧
      EVERY (check_freevars (num_tvs (bind_tvar tvs tenvE)) []) ts' ∧
      LENGTH tvs' = LENGTH ts' ∧
      LIST_REL (type_v tvs cm tenvS) vs
        (REVERSE (MAP (type_subst (alist_to_fmap (ZIP (tvs', ts')))) ts)) ∧
      nsLookup tenvC cn = some (tvs', ts, tn) →
      ∃ x, build_conv envC (some cn) (REVERSE vs) = some x ∧
        type_v tvs cm tenvS x (Tapp ts' tn) := by
  intro envC cn vs tvs ts cm tenvS ts' tn tenvC tvs' tenvE l ⟨hall, hcc, hnum, hfv, hlen, hrel, hlk⟩
  simp only [do_con_check] at hcc
  cases hce : nsLookup envC cn with
  | none => rw [hce] at hcc; exact hcc.elim
  | some p =>
    obtain ⟨n, st⟩ := p
    obtain ⟨x2, hx2, hr⟩ := hall.1.1 cn (n, st) hce
    rw [hlk] at hx2
    cases hx2
    simp only [type_ctor] at hr
    refine ⟨Conv (some st) (REVERSE vs), by simp [build_conv, hce], ?_⟩
    have hrel' := Aux.LIST_REL_rev _ _ _ hrel
    simp only [REVERSE, List.reverse_reverse] at hrel'
    have htv : num_tvs (bind_tvar tvs tenvE) = tvs := by
      unfold bind_tvar
      by_cases h0 : tvs = 0
      · rw [if_pos h0]; omega
      · rw [if_neg h0]; simp [num_tvs, hnum]
    rw [htv] at hfv
    obtain ⟨hl, hall'⟩ := (Aux.PartB_LIST_REL_iff _ _ _).1 hrel'
    refine type_v.conv_some hfv hlen ?_ ?_ hr.1
    · rw [Aux.FUPDATE_LIST_REVERSE]; exact hl
    · intro i hi
      rw [Aux.FUPDATE_LIST_REVERSE]
      have hi2 : i < (MAP (typeSystem.type_subst (alist_to_fmap (ZIP (tvs', ts')))) ts).length := by
        simp only [REVERSE, LENGTH] at hi hl ⊢; omega
      rw [Aux.PartB_EL_eq _ _ hi, Aux.PartB_EL_eq _ _ hi2]
      exact hall' i hi hi2

/- HOL4: Theorem same_ctor_and_same_tid:
   !stamp1 stamp2.
    same_ctor stamp1 stamp2 ∧
    same_type stamp1 stamp2
    ⇒
    stamp1 = stamp2 -/
theorem same_ctor_and_same_tid :
    ∀ (stamp1 stamp2 : stamp), same_ctor stamp1 stamp2 ∧ same_type stamp1 stamp2 → stamp1 = stamp2 := by
  intro s1 s2 h; exact h.1

def _root_.Aux.typedBindings (tvs : Nat) (cm : ctMap) (S : tenv_store) :
    List (varN × v) → List (varN × t) → Prop :=
  LIST_REL (fun (n,x) (m,ty) => n = m ∧ type_v tvs cm S x ty)

def _root_.Aux.typedMatch (tvs : Nat) (cm : ctMap) (S : tenv_store) (bs : List (varN × t))
    (res : match_result (List (varN × v))) : Prop :=
  res = No_match ∨ ∃ xs, res = Match xs ∧ Aux.typedBindings tvs cm S xs bs

mutual
theorem _root_.Aux.matchPattern {tvs : Nat} {cm : ctMap} {S : tenv_store} {tenv : type_env}
    {ce : env_ctor} {st : List (store_v v)} (hok : ctMap_ok cm) (hc : nsAll2 (type_ctor cm) ce tenv.c)
    (hs : type_s cm st S) {p : pat} {ty : t} {bs : List (varN × t)} (hp : type_p tvs tenv p ty bs)
    {x : v} (hv : type_v tvs cm S x ty) {env ts} (hb : Aux.typedBindings tvs cm S env ts) :
    Aux.typedMatch tvs cm S (bs ++ ts) (pmatch ce st p x env) := by
  cases hp
  case pany => exact Or.inr ⟨env,rfl,hb⟩
  case pvar => exact Or.inr ⟨_,rfl,⟨rfl,hv⟩,hb⟩
  case pref h =>
    obtain ⟨n,y,rfl,hl,hy⟩ := (prim_canonical_values_thm tvs cm S x [] _ Tint st Tint).2.2.2.2.2.2.2.2.1 ⟨hv,hok,hs⟩
    simp only [pmatch, hl]
    exact Aux.matchPattern hok hc hs h (type_v_weakening _ _ _ _ _ hy tvs _ _ ⟨Or.inl rfl, weakCT_refl _, weakS_refl _⟩) hb
  case pas h =>
    simp only [pmatch, List.append_assoc, List.singleton_append]
    exact Aux.matchPattern hok hc hs h hv (show Aux.typedBindings _ _ _ (_ :: env) (_ :: ts) from ⟨⟨rfl,hv⟩,hb⟩)
  case ptannot h => exact Aux.matchPattern hok hc hs h hv hb
  case pcon_none h =>
    obtain ⟨vs,rfl,hl,ht⟩ := Aux.inv_tup hok hv
    have hlen := type_ps_length _ _ _ _ _ h
    rw [pmatch, if_pos (hlen.trans hl.symm)]
    exact Aux.matchPatterns hok hc hs h (Aux.LIST_REL_of_EL _ _ _ hl ht) hb
  case pcon_some =>
    have hp := ‹type_ps _ _ _ _ _›
    obtain ⟨⟨arity,stamp⟩,hl,hcm,ha⟩ := hc.2.1 _ _ ‹nsLookup tenv.c _ = some _›
    obtain ⟨stamp',vs,names,params,rfl,hl',hlen',hel⟩ := Aux.inv_conv hok hcm hv
    have same := hok.2.2.2 _ _ _ _ _ _ _ ⟨hcm,hl'⟩
    have hps := type_ps_length _ _ _ _ _ hp
    simp only [MAP, LENGTH, List.length_map] at hps
    have hps := hps.trans ha
    simp only [pmatch, hl, same, hps, and_self, if_true]
    by_cases heq : same_ctor stamp stamp'
    · have eq := same_ctor_and_same_tid _ _ ⟨heq,same⟩
      subst stamp'
      rw [hcm] at hl'
      cases hl'
      have hva : LENGTH vs = arity := by simpa [← ha] using hlen'
      simp only [same_ctor, hva, if_true]
      rw [Aux.FUPDATE_LIST_REVERSE] at hel hlen'
      exact Aux.matchPatterns hok hc hs hp (Aux.LIST_REL_of_EL _ _ _ hlen' hel) hb
    · exact Or.inl (by simp [heq])
  case plit_int =>
    obtain ⟨z,rfl⟩ := (prim_canonical_values_thm tvs cm S x [] Tint Tint st Tint).1 ⟨hv,hok⟩
    simp only [pmatch, lit_same_type, if_true]
    split <;> first | exact Or.inl rfl | exact Or.inr ⟨_,rfl,hb⟩
  case plit_char =>
    obtain ⟨z,rfl⟩ := (prim_canonical_values_thm tvs cm S x [] Tint Tint st Tint).2.1 ⟨hv,hok⟩
    simp only [pmatch, lit_same_type, if_true]
    split <;> first | exact Or.inl rfl | exact Or.inr ⟨_,rfl,hb⟩
  case plit_str =>
    obtain ⟨z,rfl⟩ := (prim_canonical_values_thm tvs cm S x [] Tint Tint st Tint).2.2.1 ⟨hv,hok⟩
    simp only [pmatch, lit_same_type, if_true]
    split <;> first | exact Or.inl rfl | exact Or.inr ⟨_,rfl,hb⟩
  case plit_word8 =>
    obtain ⟨z,rfl⟩ := (prim_canonical_values_thm tvs cm S x [] Tint Tint st Tint).2.2.2.1 ⟨hv,hok⟩
    simp only [pmatch, lit_same_type, if_true]
    split <;> first | exact Or.inl rfl | exact Or.inr ⟨_,rfl,hb⟩
  case plit_word64 =>
    obtain ⟨z,rfl⟩ := (prim_canonical_values_thm tvs cm S x [] Tint Tint st Tint).2.2.2.2.1 ⟨hv,hok⟩
    simp only [pmatch, lit_same_type, if_true]
    split <;> first | exact Or.inl rfl | exact Or.inr ⟨_,rfl,hb⟩
termination_by sizeOf p
decreasing_by all_goals subst_vars; hol_decr

theorem _root_.Aux.matchPatterns {tvs : Nat} {cm : ctMap} {S : tenv_store} {tenv : type_env}
    {ce : env_ctor} {st : List (store_v v)} (hok : ctMap_ok cm) (hc : nsAll2 (type_ctor cm) ce tenv.c)
    (hs : type_s cm st S) {ps : List pat} {tys : List t} {bs : List (varN × t)}
    (hp : type_ps tvs tenv ps tys bs) {xs : List v} (hv : LIST_REL (type_v tvs cm S) xs tys)
    {env ts} (hb : Aux.typedBindings tvs cm S env ts) :
    Aux.typedMatch tvs cm S (bs ++ ts) (pmatch_list ce st ps xs env) := by
  cases hp with
  | nil => cases xs with
           | nil => exact Or.inr ⟨_,rfl,hb⟩
           | cons => exact hv.elim
  | cons h ht =>
    cases xs with
    | nil => exact hv.elim
    | cons x xs =>
      rcases Aux.matchPattern hok hc hs h hv.1 hb with hn | ⟨ys,hm,hy⟩
      · rcases Aux.matchPatterns hok hc hs ht hv.2 hb with htail | ⟨_,htail,_⟩ <;>
          exact Or.inl (by simp [pmatch_list, hn, htail])
      · simpa only [pmatch_list, hm, List.append_assoc] using Aux.matchPatterns hok hc hs ht hv.2 hy
termination_by sizeOf ps
decreasing_by all_goals subst_vars; hol_decr
end

/- HOL4: Theorem pat_type_sound:
  (∀(cenv : env_ctor) st p v bindings tenv ctMap tbindings t new_tbindings tenvS tvs.
   ctMap_ok ctMap ∧
   nsAll2 (type_ctor ctMap) cenv tenv.c ∧
   type_v tvs ctMap tenvS v t ∧
   type_p tvs tenv p t new_tbindings ∧
   type_s ctMap st tenvS ∧
   LIST_REL (λ(x,v) (x',t). x = x' ∧ type_v tvs ctMap tenvS v t) bindings tbindings
   ⇒
   pmatch cenv st p v bindings = No_match ∨
   (?bindings'.
     pmatch cenv st p v bindings = Match bindings' ∧
     LIST_REL (\ (x,v) (x',t). x = x' ∧ type_v tvs ctMap tenvS v t) bindings'
       (new_tbindings ++ tbindings))) ∧
  (∀(cenv : env_ctor) st ps vs bindings tenv ctMap tbindings new_tbindings ts tenvS tvs.
   ctMap_ok ctMap ∧
   nsAll2 (type_ctor ctMap) cenv tenv.c ∧
   LIST_REL (type_v tvs ctMap tenvS) vs ts ∧
   type_ps tvs tenv ps ts new_tbindings ∧
   type_s ctMap st tenvS ∧
   LIST_REL (λ(x,v) (x',t). x = x' ∧ type_v tvs ctMap tenvS v t) bindings tbindings
   ⇒
   pmatch_list cenv st ps vs bindings = No_match ∨
   (?bindings'.
     pmatch_list cenv st ps vs bindings = Match bindings' ∧
     LIST_REL (\ (x,v) (x',t). x = x' ∧ type_v tvs ctMap tenvS v t) bindings'
       (new_tbindings ++ tbindings))) -/
theorem pat_type_sound :
    (∀ (cenv : env_ctor) (st : List (store_v v)) (p : pat) (x : v) (bindings : List (varN × v))
      (tenv : type_env) (cm : ctMap) (tbindings : List (varN × t)) (ty : t)
      (new_tbindings : List (varN × t)) (tenvS : tenv_store) (tvs : Nat),
      ctMap_ok cm ∧
      nsAll2 (type_ctor cm) cenv tenv.c ∧
      type_v tvs cm tenvS x ty ∧
      type_p tvs tenv p ty new_tbindings ∧
      type_s cm st tenvS ∧
      LIST_REL (fun ((a, y) : varN × v) ((a', ty') : varN × t) => a = a' ∧ type_v tvs cm tenvS y ty')
        bindings tbindings →
      pmatch cenv st p x bindings = No_match ∨
      (∃ bindings',
        pmatch cenv st p x bindings = Match bindings' ∧
        LIST_REL (fun ((a, y) : varN × v) ((a', ty') : varN × t) => a = a' ∧ type_v tvs cm tenvS y ty')
          bindings' (new_tbindings ++ tbindings))) ∧
    (∀ (cenv : env_ctor) (st : List (store_v v)) (ps : List pat) (vs : List v)
      (bindings : List (varN × v)) (tenv : type_env) (cm : ctMap) (tbindings : List (varN × t))
      (new_tbindings : List (varN × t)) (ts : List t) (tenvS : tenv_store) (tvs : Nat),
      ctMap_ok cm ∧
      nsAll2 (type_ctor cm) cenv tenv.c ∧
      LIST_REL (type_v tvs cm tenvS) vs ts ∧
      type_ps tvs tenv ps ts new_tbindings ∧
      type_s cm st tenvS ∧
      LIST_REL (fun ((a, y) : varN × v) ((a', ty') : varN × t) => a = a' ∧ type_v tvs cm tenvS y ty')
        bindings tbindings →
      pmatch_list cenv st ps vs bindings = No_match ∨
      (∃ bindings',
        pmatch_list cenv st ps vs bindings = Match bindings' ∧
        LIST_REL (fun ((a, y) : varN × v) ((a', ty') : varN × t) => a = a' ∧ type_v tvs cm tenvS y ty')
          bindings' (new_tbindings ++ tbindings))) := by
  constructor
  · intro ce st p x env tenv cm ts ty bs S n ⟨hok,hc,hv,hp,hs,hb⟩
    exact Aux.matchPattern hok hc hs hp hv hb
  · intro ce st ps xs env tenv cm ts bs tys S n ⟨hok,hc,hv,hp,hs,hb⟩
    exact Aux.matchPatterns hok hc hs hp hv hb

/- HOL4: Theorem lookup_var_sound:
   !n tvs tenvE targs t ctMap tenvS env tenv.
    lookup_var n (bind_tvar tvs tenvE) tenv = SOME (LENGTH targs, t) ∧
    ctMap_ok ctMap ∧
    tenv_val_exp_ok tenvE ∧
    num_tvs tenvE = 0 ∧
    EVERY (check_freevars tvs []) targs ∧
    type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v)
    ⇒
    ?v. nsLookup env.v n = SOME v ∧ type_v tvs ctMap tenvS v (deBruijn_subst 0 targs t) -/
theorem lookup_var_sound :
    ∀ (n : «namespace».id modN varN) (tvs : Nat) (tenvE : tenv_val_exp) (targs : List t) (ty : t)
      (cm : ctMap) (tenvS : tenv_store) (env : sem_env v) (tenv : type_env),
      lookup_var n (bind_tvar tvs tenvE) tenv = some (LENGTH targs, ty) ∧
      ctMap_ok cm ∧
      tenv_val_exp_ok tenvE ∧
      num_tvs tenvE = 0 ∧
      EVERY (check_freevars tvs []) targs ∧
      type_all_env cm tenvS env { tenv with v := add_tenvE tenvE tenv.v } →
      ∃ x, nsLookup env.v n = some x ∧ type_v tvs cm tenvS x (deBruijn_subst 0 targs ty) := by
  intro n tvs E ts ty cm S env tenv ⟨hl, hc, he, hz, hts, henv⟩
  have hy : nsLookup (add_tenvE E tenv.v) n = some (LENGTH ts, ty) := by
    cases n with
    | Long m i => exact nsLookup_add_tenvE3 _ _ _ _ _ _ hl
    | Short x =>
      have eqn : lookup_varE (Short x) (bind_tvar tvs E) = tveLookup x tvs E := by
        by_cases h : tvs = 0 <;> simp [bind_tvar, h, lookup_varE, tveLookup]
      simp only [lookup_var, eqn] at hl
      cases hh : tveLookup x tvs E with
      | none => rw [hh] at hl; exact nsLookup_add_tenvE2 _ _ _ _ _ _ ⟨hh, hl⟩
      | some val =>
        rw [hh] at hl
        cases Option.some.inj hl
        have hh₀ := (tveLookup_no_tvs tvs _ _ _ _ ⟨he, hz⟩).mp hh
        have hfv := tveLookup_freevars' _ _ _ _ _ ⟨he, hh₀⟩
        exact nsLookup_add_tenvE1 _ _ _ tvs _ _ ⟨by simpa [hz] using hfv, hh⟩
  obtain ⟨x, hx, hty⟩ := henv.2.2.1 n _ hy
  exact ⟨x, hx, typeSysProps.type_subst ts tvs _ cm S x ty hty
    ⟨rfl, hc, hts, type_v_freevars _ _ _ _ _ hty⟩⟩

/- HOL4: Theorem EVERY_REPLICATE:
  EVERY (\x. type_v tvs ctMap tenv x t') vs =
  EVERY (\x. type_v tvs ctMap tenv (FST x) (SND x)) (ZIP (vs, REPLICATE (LENGTH vs) t')) -/
theorem EVERY_REPLICATE (tvs : Nat) (cm : ctMap) (tenv : tenv_store) (t' : t) (vs : List v) :
    EVERY (fun x => type_v tvs cm tenv x t') vs ↔
    EVERY (fun x => type_v tvs cm tenv x.1 x.2) (ZIP (vs, REPLICATE (LENGTH vs) t')) := by
  induction vs with
  | nil => simp [EVERY, ZIP, REPLICATE]
  | cons a l ih =>
    simp only [EVERY, LENGTH, List.length_cons, REPLICATE, ZIP] at ih ⊢; rw [ih]

/- HOL4: Theorem EVERY_LIST_REL:
  EVERY (\ v. type_v n ctMap tenvS v t) vs =
  LIST_REL (type_v n ctMap tenvS) vs (REPLICATE (LENGTH vs) t) -/
theorem EVERY_LIST_REL (n : Nat) (cm : ctMap) (tenvS : tenv_store) (ty : t) (vs : List v) :
    EVERY (fun x => type_v n cm tenvS x ty) vs ↔
    LIST_REL (type_v n cm tenvS) vs (REPLICATE (LENGTH vs) ty) :=
  EVERY_LIST_REL_local (fun x y => type_v n cm tenvS x y) ty vs


/- HOL4: Theorem type_all_env_extend:
   type_all_env ctMap tenvS env1 tenv1
    /\ type_all_env ctMap tenvS env2 tenv2
    ==> type_all_env ctMap tenvS (extend_dec_env env1 env2)
        (extend_dec_tenv tenv1 tenv2) -/
theorem type_all_env_extend (cm : ctMap) (tenvS : tenv_store) (env1 env2 : sem_env v)
    (tenv1 tenv2 : type_env) :
    type_all_env cm tenvS env1 tenv1 ∧ type_all_env cm tenvS env2 tenv2 →
    type_all_env cm tenvS (extend_dec_env env1 env2) (extend_dec_tenv tenv1 tenv2) := by
  intro ⟨⟨hc1, hv1⟩, ⟨hc2, hv2⟩⟩
  exact ⟨Aux.nsAll2_nsAppend _ _ _ _ _ hc1 hc2, Aux.nsAll2_nsAppend _ _ _ _ _ hv1 hv2⟩


theorem _root_.Aux.nsAll_open {m n β : Type} {P : «namespace».id m n → β → Prop}
    (hP : ∀ i j x, P i x → P j x) {e o : «namespace» m n β} {p : List m}
    (h : nsAll P e) (ho : nsLookupMod e p = some o) : nsAll P o := by
  intro i x hx
  have : nsLookup e (Aux.longId p i) = some x := by rw [Aux.nsLookup_longId_some i ho]; exact hx
  exact hP _ _ _ (h _ x this)

theorem _root_.Aux.nsLookup_nsAppend_cases {m n β : Type} (e1 e2 : «namespace» m n β)
    (i : «namespace».id m n) (x : β) (h : nsLookup (nsAppend e1 e2) i = some x) :
    nsLookup e1 i = some x ∨ nsLookup e2 i = some x := by
  cases e1 with
  | Bind v1 m1 =>
  cases e2 with
  | Bind v2 m2 =>
  cases i with
  | Short k =>
    simp only [nsAppend, nsLookup] at h ⊢
    cases hk : ALOOKUP v1 k with
    | some y => rw [Aux.ALOOKUP_append_some _ _ _ _ hk] at h; exact Or.inl h
    | none => rw [Aux.ALOOKUP_append_none hk] at h; exact Or.inr h
  | Long mn id =>
    simp only [nsAppend, nsLookup] at h ⊢
    cases hk : ALOOKUP m1 mn with
    | some y => rw [Aux.ALOOKUP_append_some _ _ _ _ hk] at h; exact Or.inl h
    | none => rw [Aux.ALOOKUP_append_none hk] at h; exact Or.inr h

theorem _root_.Aux.nsAll_nsAppend {m n β : Type} {P : «namespace».id m n → β → Prop}
    {e1 e2 : «namespace» m n β} (h1 : nsAll P e1) (h2 : nsAll P e2) : nsAll P (nsAppend e1 e2) := by
  intro i x hx
  rcases Aux.nsLookup_nsAppend_cases e1 e2 i x hx with h | h
  · exact h1 i x h
  · exact h2 i x h

theorem _root_.Aux.nsAll2_nsLift {m n α β : Type} {R : «namespace».id m n → α → β → Prop}
    (hR : ∀ i j x y, R i x y → R j x y) {e1 : «namespace» m n α} {e2 : «namespace» m n β} {mn : m}
    (h : nsAll2 R e1 e2) : nsAll2 R (nsLift mn e1) (nsLift mn e2) := by
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ := h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i x hx
    cases i with
    | Short k => simp [nsLift, nsLookup, ALOOKUP] at hx
    | Long mn' id =>
      simp only [nsLift, nsLookup, ALOOKUP] at hx ⊢
      by_cases hm : mn = mn'
      · simp only [if_pos hm] at hx ⊢
        obtain ⟨y, hy, hr⟩ := a1 id x hx
        exact ⟨y, hy, hR _ _ _ _ hr⟩
      · simp only [if_neg hm] at hx
        cases hx
  · intro p hp
    cases p with
    | nil => simp [nsLookupMod] at hp
    | cons mn' q =>
      simp only [nsLift, nsLookupMod, ALOOKUP] at hp ⊢
      by_cases hm : mn = mn'
      · simp only [if_pos hm] at hp ⊢; exact b1 q hp
      · simp only [if_neg hm]
  · intro i x hx
    cases i with
    | Short k => simp [nsLift, nsLookup, ALOOKUP] at hx
    | Long mn' id =>
      simp only [nsLift, nsLookup, ALOOKUP] at hx ⊢
      by_cases hm : mn = mn'
      · simp only [if_pos hm] at hx ⊢
        obtain ⟨y, hy, hr⟩ := a2 id x hx
        exact ⟨y, hy, hR _ _ _ _ hr⟩
      · simp only [if_neg hm] at hx
        cases hx
  · intro p hp
    cases p with
    | nil => simp [nsLookupMod] at hp
    | cons mn' q =>
      simp only [nsLift, nsLookupMod, ALOOKUP] at hp ⊢
      by_cases hm : mn = mn'
      · simp only [if_pos hm] at hp ⊢; exact b2 q hp
      · simp only [if_neg hm]

/- HOL4: Theorem type_ctor_nsAll2_before_open[local]:
   nsAll2 (type_ctor ctMap) envC tenvC ∧
   nsOpen path tenvC = SOME openedT ⇒
   ∃openedE.
     nsOpen path envC = SOME openedE ∧
     nsAll2 (type_ctor ctMap) openedE openedT
  (the namespaces are polymorphic in their module and name types m n, the map in its key and entry types) -/
theorem type_ctor_nsAll2_before_open {m n κ τ σ υ : Type} (cm : fmap κ (τ × List σ × υ))
    (envC : «namespace» m n (Nat × κ)) (tenvC : «namespace» m n (τ × List σ × υ))
    (path : List m) (openedT : «namespace» m n (τ × List σ × υ)) :
    nsAll2 (type_ctor cm) envC tenvC ∧ nsOpen path tenvC = some openedT →
    ∃ openedE, nsOpen path envC = some openedE ∧ nsAll2 (type_ctor cm) openedE openedT := by
  intro ⟨h, ho⟩
  simp only [nsOpen] at ho ⊢
  split at ho
  · cases ho
  · rename_i hnull
    rw [if_neg hnull]
    exact Aux.nsAll2_open (fun _ _ _ _ h => h) h ho

/- HOL4: Theorem type_v_nsAll2_before_open[local]:
   nsAll2 (λi v (tvs,t). type_v tvs ctMap tenvS v t) envV tenvV ∧
   nsOpen path tenvV = SOME openedT ⇒
   ∃openedE.
     nsOpen path envV = SOME openedE ∧
     nsAll2 (λi v (tvs,t). type_v tvs ctMap tenvS v t) openedE openedT
  (the namespaces are polymorphic in their module and name types m n) -/
theorem type_v_nsAll2_before_open {m n : Type} (cm : ctMap) (tenvS : tenv_store)
    (envV : «namespace» m n v) (tenvV : «namespace» m n (Nat × t)) (path : List m)
    (openedT : «namespace» m n (Nat × t)) :
    nsAll2 (fun _ x ((tvs, ty) : Nat × t) => type_v tvs cm tenvS x ty) envV tenvV ∧
    nsOpen path tenvV = some openedT →
    ∃ openedE, nsOpen path envV = some openedE ∧
      nsAll2 (fun _ x ((tvs, ty) : Nat × t) => type_v tvs cm tenvS x ty) openedE openedT := by
  intro ⟨h, ho⟩
  simp only [nsOpen] at ho ⊢
  split at ho
  · cases ho
  · rename_i hnull
    rw [if_neg hnull]
    exact Aux.nsAll2_open (fun _ _ _ _ h => h) h ho

/- HOL4: Theorem type_all_env_before_open[local]:
   type_all_env ctMap tenvS env tenv ∧
   open_tenv path tenv = SOME openedT ⇒
   ∃openedE.
     open_dec_env path env = SOME openedE ∧
     type_all_env ctMap tenvS openedE openedT -/
theorem type_all_env_before_open (cm : ctMap) (tenvS : tenv_store) (env : sem_env v)
    (tenv : type_env) (path : List mlstring) (openedT : type_env) :
    type_all_env cm tenvS env tenv ∧ open_tenv path tenv = some openedT →
    ∃ openedE, open_dec_env path env = some openedE ∧ type_all_env cm tenvS openedE openedT := by
  intro ⟨⟨hc, hv⟩, ho⟩
  simp only [open_tenv] at ho
  cases h1 : nsOpen path tenv.v with
  | none => rw [h1] at ho; cases ho
  | some tv =>
    rw [h1] at ho; simp only at ho
    cases h2 : nsOpen path tenv.c with
    | none => rw [h2] at ho; cases ho
    | some tc =>
      rw [h2] at ho; simp only at ho
      cases h3 : nsOpen path tenv.t with
      | none => rw [h3] at ho; cases ho
      | some tt =>
        rw [h3] at ho; simp only [Option.some.injEq] at ho; subst ho
        obtain ⟨ev, hev, hv'⟩ := type_v_nsAll2_before_open cm tenvS env.v tenv.v path tv ⟨hv, h1⟩
        obtain ⟨ec, hec, hc'⟩ := type_ctor_nsAll2_before_open cm env.c tenv.c path tc ⟨hc, h2⟩
        refine ⟨{ v := ev, c := ec }, ?_, hc', hv'⟩
        simp only [open_dec_env, hev, hec]

/- HOL4: Theorem nsOpen_add_tenvE[local]:
  ∀tenvE tenvV. nsOpen path (add_tenvE tenvE tenvV) = nsOpen path tenvV -/
theorem nsOpen_add_tenvE {m : Type} (path : List m) :
    ∀ (tenvE : tenv_val_exp) (tenvV : «namespace» m mlstring (Nat × t)),
      nsOpen path (add_tenvE tenvE tenvV) = nsOpen path tenvV := by
  intro tenvE
  induction tenvE with
  | Empty => intro tenvV; rfl
  | Bind_tvar _ e ih => intro tenvV; exact ih tenvV
  | Bind_name x tvs ty e ih =>
    intro tenvV
    simp only [add_tenvE]
    rw [← ih tenvV]
    generalize add_tenvE e tenvV = E
    cases path with
    | nil => simp [nsOpen, NULL]
    | cons mn p => cases E; simp [nsOpen, NULL, nsBind, nsLookupMod]

theorem _root_.Aux.nsLookup_nsBind_eq {m n β : Type} (x : n) (w : β) (E : «namespace» m n β)
    (i : «namespace».id m n) :
    nsLookup (nsBind x w E) i = if i = Short x then some w else nsLookup E i := by
  cases E with
  | Bind ev em =>
  cases i with
  | Short k =>
    simp only [nsBind, nsLookup, ALOOKUP]
    by_cases h : x = k
    · subst h; simp
    · rw [if_neg h, if_neg (by intro e; cases e; exact h rfl)]
  | Long mn id =>
    simp only [nsBind, nsLookup]
    rw [if_neg (by intro e; cases e)]

theorem _root_.Aux.add_tenvE_shape {m : Type} (e : tenv_val_exp) (bv : List (mlstring × (Nat × t)))
    (bm : List (m × «namespace» m mlstring (Nat × t))) :
    ∃ l, add_tenvE e (.Bind bv bm) = .Bind l bm := by
  induction e with
  | Empty => exact ⟨bv, rfl⟩
  | Bind_tvar _ e ih => exact ih
  | Bind_name x tvs ty e ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨(x, tvs, ty) :: l, by simp only [add_tenvE, hl, nsBind]⟩

theorem _root_.Aux.nsLookupMod_nsAppend_add_tenvE {m : Type} (opened base : «namespace» m mlstring (Nat × t))
    (e : tenv_val_exp) (p : List m) :
    nsLookupMod (nsAppend opened (add_tenvE e base)) p = none ↔
      nsLookupMod (nsAppend opened base) p = none := by
  cases opened with
  | Bind ov om =>
  cases base with
  | Bind bv bm =>
  obtain ⟨l, hl⟩ := Aux.add_tenvE_shape e bv bm
  rw [hl]
  cases p with
  | nil => simp [nsLookupMod]
  | cons mn p => simp only [nsAppend, nsLookupMod]

/- HOL4: Theorem nsLookup_nsAppend_bind_mask[local]:
  nsLookup (nsAppend opened (nsBind name value base)) id =
  if IS_SOME (nsLookup opened (Short name)) then
    nsLookup (nsAppend opened base) id
  else nsLookup (nsBind name value (nsAppend opened base)) id -/
theorem nsLookup_nsAppend_bind_mask {m n β : Type} (opened base : «namespace» m n β) (name : n)
    (value : β) (i : «namespace».id m n) :
    nsLookup (nsAppend opened (nsBind name value base)) i =
      (if IS_SOME (nsLookup opened (Short name)) then nsLookup (nsAppend opened base) i
       else nsLookup (nsBind name value (nsAppend opened base)) i) := by
  cases opened with
  | Bind ov om =>
  cases base with
  | Bind bv bm =>
  cases i with
  | Short n =>
    simp only [nsAppend, nsBind, nsLookup]
    cases ho : ALOOKUP ov name with
    | some y =>
      rw [if_pos (by simp [IS_SOME])]
      cases hn : ALOOKUP ov n with
      | some z => rw [Aux.ALOOKUP_append_some _ _ _ _ hn, Aux.ALOOKUP_append_some _ _ _ _ hn]
      | none =>
        rw [Aux.ALOOKUP_append_none hn, Aux.ALOOKUP_append_none hn]
        have : name ≠ n := by rintro rfl; rw [ho] at hn; cases hn
        simp [ALOOKUP, this]
    | none =>
      rw [if_neg (by simp [IS_SOME])]
      simp only [List.cons_append, ALOOKUP]
      by_cases hn : name = n
      · subst hn; rw [if_pos rfl, Aux.ALOOKUP_append_none ho]; simp [ALOOKUP]
      · rw [if_neg hn]
        cases h2 : ALOOKUP ov n with
        | some z => rw [Aux.ALOOKUP_append_some _ _ _ _ h2, Aux.ALOOKUP_append_some _ _ _ _ h2]
        | none => rw [Aux.ALOOKUP_append_none h2, Aux.ALOOKUP_append_none h2]; simp [ALOOKUP, hn]
  | Long mn id =>
    simp only [nsAppend, nsBind, nsLookup]
    by_cases hc : IS_SOME (ALOOKUP ov name)
    · rw [if_pos hc]
    · rw [if_neg hc]

/- HOL4: Theorem nsLookup_add_tenvE_mask_append[local]:
  ∀tenvE base opened id.
    nsLookup
      (add_tenvE (tveMask (λn. IS_SOME (nsLookup opened (Short n))) tenvE)
        (nsAppend opened base)) id =
    nsLookup (nsAppend opened (add_tenvE tenvE base)) id -/
theorem nsLookup_add_tenvE_mask_append {m : Type} :
    ∀ (tenvE : tenv_val_exp) (base opened : «namespace» m mlstring (Nat × t))
      (i : «namespace».id m mlstring),
      nsLookup
          (add_tenvE (tveMask (fun n => IS_SOME (nsLookup opened (Short n))) tenvE)
            (nsAppend opened base)) i =
        nsLookup (nsAppend opened (add_tenvE tenvE base)) i := by
  intro tenvE
  induction tenvE with
  | Empty => intro base opened i; rfl
  | Bind_tvar _ e ih => intro base opened i; exact ih base opened i
  | Bind_name x tvs ty e ih =>
    intro base opened i
    simp only [add_tenvE, tveMask]
    rw [nsLookup_nsAppend_bind_mask]
    by_cases hc : IS_SOME (nsLookup opened (Short x))
    · rw [if_pos hc, if_pos hc]; exact ih base opened i
    · rw [if_neg hc, if_neg hc]
      simp only [add_tenvE]
      rw [Aux.nsLookup_nsBind_eq, Aux.nsLookup_nsBind_eq, ih base opened i]

/- HOL4: Theorem nsLookupMod_add_tenvE_none[local]:
  nsLookupMod (add_tenvE tenvE base) path = NONE ⇔
  nsLookupMod base path = NONE -/
theorem nsLookupMod_add_tenvE_none {m : Type} (tenvE : tenv_val_exp)
    (base : «namespace» m mlstring (Nat × t)) (path : List m) :
    nsLookupMod (add_tenvE tenvE base) path = none ↔ nsLookupMod base path = none := by
  induction tenvE with
  | Empty => exact Iff.rfl
  | Bind_tvar _ e ih => exact ih
  | Bind_name x tvs ty e ih =>
    simp only [add_tenvE]
    rw [← ih]
    generalize add_tenvE e base = E
    cases path with
    | nil => simp [nsLookupMod]
    | cons mn p => cases E; simp [nsBind, nsLookupMod]

/- HOL4: Theorem nsAll2_add_tenvE_mask_append[local]:
  nsAll2 R env
    (add_tenvE (tveMask (λn. IS_SOME (nsLookup opened (Short n))) tenvE)
      (nsAppend opened base)) ⇔
  nsAll2 R env (nsAppend opened (add_tenvE tenvE base)) -/
theorem nsAll2_add_tenvE_mask_append {m γ : Type}
    (R : «namespace».id m mlstring → γ → Nat × t → Prop) (env : «namespace» m mlstring γ)
    (opened base : «namespace» m mlstring (Nat × t)) (tenvE : tenv_val_exp) :
    nsAll2 R env
        (add_tenvE (tveMask (fun n => IS_SOME (nsLookup opened (Short n))) tenvE)
          (nsAppend opened base)) ↔
      nsAll2 R env (nsAppend opened (add_tenvE tenvE base)) := by
  have hl : ∀ i, nsLookup (add_tenvE (tveMask (fun n => IS_SOME (nsLookup opened (Short n))) tenvE)
      (nsAppend opened base)) i = nsLookup (nsAppend opened (add_tenvE tenvE base)) i :=
    nsLookup_add_tenvE_mask_append tenvE base opened
  have hm : ∀ p, nsLookupMod (add_tenvE (tveMask (fun n => IS_SOME (nsLookup opened (Short n))) tenvE)
      (nsAppend opened base)) p = none ↔ nsLookupMod (nsAppend opened (add_tenvE tenvE base)) p = none := by
    intro p
    rw [nsLookupMod_add_tenvE_none, Aux.nsLookupMod_nsAppend_add_tenvE]
  simp only [nsAll2, nsSub, hl, hm]

/- HOL4: Theorem type_all_env_open_mask[local]:
  type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
  open_tenv path tenv = SOME openedT ⇒
  ∃openedE.
    open_dec_env path env = SOME openedE ∧
    type_all_env ctMap tenvS (extend_dec_env openedE env)
      ((extend_dec_tenv openedT tenv) with v :=
        add_tenvE (tveMask (λn. IS_SOME (nsLookup openedT.v (Short n))) tenvE)
          (extend_dec_tenv openedT tenv).v) -/
theorem type_all_env_open_mask (cm : ctMap) (tenvS : tenv_store) (env : sem_env v)
    (tenv : type_env) (tenvE : tenv_val_exp) (path : List mlstring) (openedT : type_env) :
    type_all_env cm tenvS env { tenv with v := add_tenvE tenvE tenv.v } ∧
    open_tenv path tenv = some openedT →
    ∃ openedE, open_dec_env path env = some openedE ∧
      type_all_env cm tenvS (extend_dec_env openedE env)
        { extend_dec_tenv openedT tenv with
          v := add_tenvE (tveMask (fun n => IS_SOME (nsLookup openedT.v (Short n))) tenvE)
            (extend_dec_tenv openedT tenv).v } := by
  intro ⟨h, ho⟩
  have ho' : open_tenv path { tenv with v := add_tenvE tenvE tenv.v } = some openedT := by
    simp only [open_tenv] at ho ⊢; rw [nsOpen_add_tenvE]; exact ho
  obtain ⟨oE, hoE, hT⟩ := type_all_env_before_open cm tenvS env _ path openedT ⟨h, ho'⟩
  refine ⟨oE, hoE, ?_⟩
  have hx := type_all_env_extend cm tenvS oE env openedT _ ⟨hT, h⟩
  refine ⟨hx.1, ?_⟩
  simp only [extend_dec_tenv] at hx ⊢
  exact (nsAll2_add_tenvE_mask_append _ _ _ _ _).2 hx.2

/- HOL4: Theorem pmatch_list_REPLICATE_Pany[local]:
  ∀n vs env.
    pmatch_list envC st (REPLICATE n Pany) vs env =
    if LENGTH vs = n then Match env else Match_type_error -/
theorem pmatch_list_REPLICATE_Pany (envC : «namespace» mlstring mlstring (Nat × stamp))
    (st : List (store_v v)) :
    ∀ (n : Nat) (vs : List v) (env : List (varN × v)),
      pmatch_list envC st (REPLICATE n Pany) vs env =
        (if LENGTH vs = n then Match env else Match_type_error) := by
  intro n
  induction n with
  | zero => intro vs env; cases vs <;> simp [REPLICATE, pmatch_list]
  | succ n ih =>
    intro vs env
    cases vs with
    | nil => simp [REPLICATE, pmatch_list]
    | cons x vs => simp [REPLICATE, pmatch_list, pmatch, ih]

/- HOL4: Theorem pmatch_ConsA_store[local]:
  pmatch envC st (Pcon (SOME cn) (REPLICATE n Pany)) v [] =
  pmatch envC [] (Pcon (SOME cn) (REPLICATE n Pany)) v [] -/
theorem pmatch_ConsA_store (envC : «namespace» mlstring mlstring (Nat × stamp))
    (st : List (store_v v)) (cn : «namespace».id mlstring mlstring) (n : Nat) (x : v) :
    pmatch envC st (Pcon (some cn) (REPLICATE n Pany)) x [] =
      pmatch envC [] (Pcon (some cn) (REPLICATE n Pany)) x [] := by
  cases x with
  | Conv st vs =>
    cases st with
    | none => simp [pmatch]
    | some s' => simp only [pmatch, pmatch_list_REPLICATE_Pany]
  | _ => simp [pmatch]

/- HOL4: Theorem type_v_t_of_check_type[local]:
  type_v tvs ctMap tenvS v (t_of ty) ∧ ctMap_ok ctMap ∧ ctMap_has_bools ctMap ⇒
  check_type ty v -/
theorem type_v_t_of_check_type (tvs : Nat) (cm : ctMap) (tenvS : tenv_store) (x : v)
    (ty : prim_type) :
    type_v tvs cm tenvS x (t_of ty) ∧ ctMap_ok cm ∧ ctMap_has_bools cm → check_type ty x := by
  intro ⟨h, hok, hb⟩
  have pc := prim_canonical_values_thm tvs cm tenvS x [] Tint Tint [] Tint
  cases ty with
  | BoolT => exact Aux.Boolv_cases tvs cm tenvS x h hok hb
  | IntT => exact pc.1 ⟨h, hok⟩
  | CharT => exact pc.2.1 ⟨h, hok⟩
  | StrT => exact pc.2.2.1 ⟨h, hok⟩
  | WordT w =>
    cases w with
    | W8 => exact pc.2.2.2.1 ⟨h, hok⟩
    | W64 => exact pc.2.2.2.2.1 ⟨h, hok⟩
  | Float64T => exact pc.2.2.2.2.2.1 ⟨h, hok⟩

theorem _root_.Aux.replicateLength {α : Type} (n : Nat) (x : α) : LENGTH (REPLICATE n x) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [REPLICATE] using congrArg Nat.succ ih

theorem _root_.Aux.patternArity {n tvs : Nat} {tenv : type_env} {cn : «namespace».id modN conN}
    {ty : t} {bs : List (varN × t)} {cm : ctMap} {cenv : env_ctor}
    (hc : nsAll2 (type_ctor cm) cenv tenv.c)
    (hp : type_p tvs tenv (Pcon (some cn) (REPLICATE n Pany)) ty bs) : con_arity cenv cn = n := by
  cases hp
  obtain ⟨⟨arity, stamp⟩, hl, _, har⟩ := hc.2.1 cn _ ‹nsLookup tenv.c cn = some _›
  have hlen := type_ps_length _ _ _ _ _ ‹type_ps _ _ _ _ _›
  rw [Aux.replicateLength] at hlen
  simpa [con_arity, hl, ← har] using hlen.symm

mutual
theorem _root_.Aux.typedShape {tvs : Nat} {tenv : type_env} {cenv : env_ctor} {cm : ctMap}
    {S : tenv_store} {st : List (store_v v)} (hok : ctMap_ok cm) (hb : ctMap_has_bools cm)
    (hl : ctMap_has_lists cm) (hc : nsAll2 (type_ctor cm) cenv tenv.c) (hs : type_s cm st S)
    (sa : shape_assert) {ty : t} (ht : type_shape tvs tenv sa ty) {x : v} (hv : type_v tvs cm S x ty) :
    check_shape cenv sa x := by
  cases sa with
  | AnyA => trivial
  | PrimA p => change ty = t_of p at ht; subst ty; exact type_v_t_of_check_type _ _ _ _ _ ⟨hv, hok, hb⟩
  | ConsA cn =>
    obtain ⟨n, bs, hp⟩ := ht
    rw [check_shape, Aux.patternArity hc hp, ← pmatch_ConsA_store cenv st]
    rcases pat_type_sound.1 cenv st _ x [] tenv cm [] ty bs S tvs ⟨hok, hc, hv, hp, hs, trivial⟩ with
h | ⟨_, h, _⟩ <;> simp [h]
  | TupleA sas =>
    obtain ⟨ts, rfl, ht⟩ := ht
    obtain ⟨vs, rfl, hlen, hel⟩ := Aux.inv_tup hok hv
    exact Aux.typedShapes hok hb hl hc hs sas ht (Aux.LIST_REL_of_EL _ _ _ hlen hel)
  | ListA sa =>
    obtain ⟨t1, rfl, ht⟩ := ht
    obtain ⟨vs, he, hv, _⟩ := has_lists_v_to_list x cm tvs S t1 ⟨hok, hl, hv⟩
    simp only [check_shape, he, Aux.PartB_EVERY_iff]
    intro y hy
    exact Aux.typedShape hok hb hl hc hs sa ht ((Aux.PartB_EVERY_iff _ _).mp hv y hy)
termination_by sizeOf sa

theorem _root_.Aux.typedShapes {tvs : Nat} {tenv : type_env} {cenv : env_ctor} {cm : ctMap}
    {S : tenv_store} {st : List (store_v v)} (hok : ctMap_ok cm) (hb : ctMap_has_bools cm)
    (hl : ctMap_has_lists cm) (hc : nsAll2 (type_ctor cm) cenv tenv.c) (hs : type_s cm st S)
    (sas : List shape_assert) {ts : List t} (ht : type_shapes tvs tenv sas ts) {vs : List v}
    (hv : LIST_REL (type_v tvs cm S) vs ts) : check_shapes cenv sas vs := by
  cases sas <;> cases ts <;> cases vs <;>
    simp only [type_shapes, LIST_REL, check_shapes] at ht hv ⊢
  all_goals first | contradiction | trivial | exact ⟨Aux.typedShape hok hb hl hc hs _ ht.1 hv.1,
    Aux.typedShapes hok hb hl hc hs _ ht.2 hv.2⟩
termination_by sizeOf sas
end

/- HOL4: Theorem shape_type_sound:
  (∀tvs tenv sa t. type_shape tvs tenv sa t ⇒
     ∀cenv ctMap tenvS st v.
       ctMap_ok ctMap ∧ ctMap_has_bools ctMap ∧ ctMap_has_lists ctMap ∧
       nsAll2 (type_ctor ctMap) cenv tenv.c ∧ type_s ctMap st tenvS ∧
       type_v tvs ctMap tenvS v t ⇒
       check_shape cenv sa v) ∧
  (∀tvs tenv sas ts. type_shapes tvs tenv sas ts ⇒
     ∀cenv ctMap tenvS st vs.
       ctMap_ok ctMap ∧ ctMap_has_bools ctMap ∧ ctMap_has_lists ctMap ∧
       nsAll2 (type_ctor ctMap) cenv tenv.c ∧ type_s ctMap st tenvS ∧
       LIST_REL (type_v tvs ctMap tenvS) vs ts ⇒
       check_shapes cenv sas vs) -/
theorem shape_type_sound :
    (∀ (tvs : Nat) (tenv : type_env) (sa : shape_assert) (ty : t), type_shape tvs tenv sa ty →
      ∀ (cenv : «namespace» mlstring mlstring (Nat × stamp)) (cm : ctMap) (tenvS : tenv_store)
        (st : List (store_v v)) (x : v),
        ctMap_ok cm ∧ ctMap_has_bools cm ∧ ctMap_has_lists cm ∧
        nsAll2 (type_ctor cm) cenv tenv.c ∧ type_s cm st tenvS ∧
        type_v tvs cm tenvS x ty →
        check_shape cenv sa x) ∧
    (∀ (tvs : Nat) (tenv : type_env) (sas : List shape_assert) (ts : List t), type_shapes tvs tenv sas ts →
      ∀ (cenv : «namespace» mlstring mlstring (Nat × stamp)) (cm : ctMap) (tenvS : tenv_store)
        (st : List (store_v v)) (vs : List v),
        ctMap_ok cm ∧ ctMap_has_bools cm ∧ ctMap_has_lists cm ∧
        nsAll2 (type_ctor cm) cenv tenv.c ∧ type_s cm st tenvS ∧
        LIST_REL (type_v tvs cm tenvS) vs ts →
        check_shapes cenv sas vs) := by
  constructor
  · intro tvs tenv sa ty ht cenv cm S st x ⟨hok, hb, hl, hc, hs, hv⟩
    exact Aux.typedShape hok hb hl hc hs sa ht hv
  · intro tvs tenv sas ts ht cenv cm S st vs ⟨hok, hb, hl, hc, hs, hv⟩
    exact Aux.typedShapes hok hb hl hc hs sas ht hv

section
variable {φ : Type}

def _root_.Aux.Expression.EvalFrame (cm : ctMap) (S : tenv_store) (st : state φ) (env : sem_env v)
    (tenv : type_env) (E : tenv_val_exp) : Prop :=
  tenv_ok tenv ∧ tenv_val_exp_ok E ∧ good_ctMap cm ∧ num_tvs E = 0 ∧
  type_all_env cm S env {tenv with v := add_tenvE E tenv.v} ∧ type_s cm st.refs S

def _root_.Aux.Expression.EvalStep (cm : ctMap) (S S' : tenv_store) (st st' : state φ) : Prop :=
  type_s cm st'.refs S' ∧ store_type_extension S S' ∧
  st'.next_type_stamp = st.next_type_stamp ∧ st'.next_exn_stamp = st.next_exn_stamp

def _root_.Aux.Expression.EvalError (cm : ctMap) (S : tenv_store) : error_result v → Prop
  | Rraise x => type_v 0 cm S x Texn
  | Rabort Rtype_error => False
  | Rabort _ => True

def _root_.Aux.Expression.EvalValues (cm : ctMap) (S : tenv_store) (n : Nat) (ts : List t) : result (List v) v → Prop
  | Rval xs => LIST_REL (type_v n cm S) xs ts
  | Rerr er => Aux.Expression.EvalError cm S er

def _root_.Aux.Expression.EvalOutcome (cm : ctMap) (S : tenv_store) (st : state φ) (n : Nat) (ts : List t)
    (out : state φ × result (List v) v) : Prop :=
  ∃ S', Aux.Expression.EvalStep cm S S' st out.1 ∧ Aux.Expression.EvalValues cm S' n ts out.2

def _root_.Aux.Expression.ExpressionsSound (cm : ctMap) (st : state φ) (env : sem_env v) (es : List exp) : Prop :=
  ∀ {S tenv E n ts}, Aux.Expression.EvalFrame cm S st env tenv E →
    (n ≠ 0 → EVERY is_value es) → type_es tenv (bind_tvar n E) es ts →
    Aux.Expression.EvalOutcome cm S st n ts (evaluate st env es)

def _root_.Aux.Expression.MatchesSound (cm : ctMap) (st : state φ) (env : sem_env v) (x : v) (pes : List (pat × exp))
    (err : v) : Prop :=
  ∀ {S tenv E n a b}, Aux.Expression.EvalFrame cm S st env tenv E → type_v n cm S x a → type_v 0 cm S err Texn →
    type_pes n n tenv E pes a b → Aux.Expression.EvalOutcome cm S st n [b] (evaluate_match st env x pes err)

theorem _root_.Aux.Expression.stepRefl {cm S st env tenv E} (f : Aux.Expression.EvalFrame (φ := φ) cm S st env tenv E) :
    Aux.Expression.EvalStep cm S S st st := ⟨f.2.2.2.2.2, store_type_extension_refl _, rfl, rfl⟩

theorem _root_.Aux.Expression.nextFrame {cm S S' st st' env tenv E} (f : Aux.Expression.EvalFrame (φ := φ) cm S st env tenv E)
    (h : Aux.Expression.EvalStep cm S S' st st') : Aux.Expression.EvalFrame cm S' st' env tenv E :=
  ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, type_all_env_weakening _ _ _ _ _ _
    ⟨weakCT_refl _, store_type_extension_weakS _ _ h.2.1, f.2.2.2.2.1⟩, h.1⟩

theorem _root_.Aux.Expression.joinEval {cm S S' st st' n ts out}
    (a : Aux.Expression.EvalStep (φ := φ) cm S S' st st') (h : Aux.Expression.EvalOutcome cm S' st' n ts out) :
    Aux.Expression.EvalOutcome cm S st n ts out := by
  obtain ⟨S2, b, hv⟩ := h
  exact ⟨S2, ⟨b.1, store_type_extension_trans _ _ _ ⟨a.2.1,b.2.1⟩, b.2.2.1.trans a.2.2.1,
    b.2.2.2.trans a.2.2.2⟩, hv⟩

theorem _root_.Aux.Expression.expSingle {tenv E e ts} (h : type_es tenv E [e] ts) :
    ∃ ty, ts = [ty] ∧ type_e tenv E e ty := by cases h with | cons hx hs => cases hs; exact ⟨_,rfl,hx⟩

theorem _root_.Aux.Expression.valSingle {cm S n xs ty} (h : LIST_REL (type_v n cm S) xs [ty]) :
    ∃ x, xs = [x] ∧ type_v n cm S x ty := by
  obtain ⟨x, ys, rfl, hx, hr⟩ := Aux.consRelated (Aux.LIST_REL_flip _ _ h)
  obtain rfl := Aux.nilRelated hr
  exact ⟨_,rfl,hx⟩

theorem _root_.Aux.Expression.evalMono {cm S st env tenv E e ty} (ih : Aux.Expression.ExpressionsSound (φ := φ) cm st env [e])
    (f : Aux.Expression.EvalFrame cm S st env tenv E) (h : type_e tenv E e ty) :
    Aux.Expression.EvalOutcome cm S st 0 [ty] (evaluate st env [e]) :=
  ih f (by simp) (.cons (by simpa only [bind_tvar0] using h) .nil)

theorem _root_.Aux.Expression.evalRevTypes {tenv E es ts} (h : type_es tenv E es ts) :
    type_es tenv E (REVERSE es) (REVERSE ts) :=
  (type_es_list_rel _ _ _ _).2 (Aux.reverseTypedArgs ((type_es_list_rel _ _ _ _).1 h))

theorem _root_.Aux.Expression.boundCount {E} (h : num_tvs E = 0) (n) : num_tvs (bind_tvar n E) = n := by
  by_cases hn : n = 0 <;> simp [bind_tvar, num_tvs, hn, h]

theorem _root_.Aux.Expression.canMatchTyped {cm S tenv c s n a b E x pes}
    (good : ctMap_ok cm) (hc : nsAll2 (type_ctor cm) c tenv.c) (hs : type_s cm s S)
    (hx : type_v n cm S x a) (ht : type_pes n n tenv E pes a b) :
    can_pmatch_all c s (MAP Prod.fst pes) x := by
  induction pes with
  | nil => trivial
  | cons pe pes ih =>
    rcases pe with ⟨p,e⟩
    obtain ⟨hd, ⟨bs,hp,_⟩, htl⟩ := (type_pes_cons _ _ _ _ _ _ _ _ _).1 ht
    have hm := pat_type_sound.1 c s p x [] tenv cm [] a bs S n ⟨good, hc, hx, hp, hs, trivial⟩
    have hn : pmatch c s p x [] ≠ Match_type_error := by rcases hm with h | ⟨bs, h, _⟩ <;> rw [h] <;> simp
    simpa only [MAP, List.map_cons, can_pmatch_all, if_neg hn] using ih htl

theorem _root_.Aux.Expression.matchBindingsOK {n tenv p a bs E} (hp : type_p n tenv p a bs)
    (he : tenv_val_exp_ok E) (hz : num_tvs E = 0) : tenv_val_exp_ok (bind_var_list n bs E) := by
  have hf := (type_p_freevars.1 _ _ _ _ _ hp).2
  clear hp
  induction bs with
  | nil => exact he
  | cons p bs ih =>
    obtain ⟨x, ty⟩ := p
    exact ⟨by simpa [num_tvs_bind_var_list, hz] using hf.1, ih hf.2⟩

theorem _root_.Aux.Expression.typedConstructor {cm S st env tenv E n cn es ty}
    (f : Aux.Expression.EvalFrame (φ := φ) cm S st env tenv E) (he : type_e tenv (bind_tvar n E) (Con cn es) ty) :
    ∃ ts, type_es tenv (bind_tvar n E) es ts ∧ do_con_check env.c cn (LENGTH es) ∧
      ∀ S' xs, LIST_REL (type_v n cm S') xs (REVERSE ts) →
      ∃ x, build_conv env.c cn (REVERSE xs) = some x ∧ type_v n cm S' x ty := by
  cases he with
  | @con_some _ _ cname _ _ _ _ _ hf hl hargs hlook =>
    obtain ⟨⟨arity,stamp⟩, hc, _, ha⟩ := f.2.2.2.2.1.1.2.1 _ _ hlook
    have hlen := type_es_length _ _ _ _ hargs
    have check : do_con_check env.c (some cname) (LENGTH es) := by simp [do_con_check, hc, ← ha, hlen]
    exact ⟨_,hargs,check,fun S' xs hr => build_conv_type_sound _ _ _ _ _ _ _ _ _ _ _ _ _
      ⟨f.2.2.2.2.1.1, check, f.2.2.2.1, hf, hl, hr, hlook⟩⟩
  | con_none hargs =>
    refine ⟨_,hargs,trivial,?_⟩
    intro S' xs hr
    have hh := Aux.reverseTypedArgs hr
    simp only [REVERSE,List.reverse_reverse] at hh
    obtain ⟨hl, ha⟩ := (Aux.PartB_LIST_REL_iff _ _ _).1 hh
    refine ⟨_,rfl,type_v.conv_none hl ?_⟩
    intro i hi
    change i < xs.reverse.length at hi
    have hi' := hl ▸ hi
    rw [Aux.PartB_EL_eq _ _ hi, Aux.PartB_EL_eq _ _ hi']
    exact ha i hi hi'

theorem _root_.Aux.Expression.evalNil {cm : ctMap} :
    ∀ (st : state φ) env, Aux.Expression.ExpressionsSound cm st env [] := by
  intro st env S tenv E n ts f hv ht
  cases ht
  rw [evaluate_def.1]
  exact ⟨S, Aux.Expression.stepRefl f, trivial⟩

theorem _root_.Aux.Expression.evalLit {cm : ctMap} :
    ∀ (st : state φ) env l, Aux.Expression.ExpressionsSound cm st env [Lit l] := by
  intro st env l S tenv E n ts f hv ht
  obtain ⟨ty, rfl, hx⟩ := Aux.Expression.expSingle ht
  rw [evaluate_def.2.2.1]
  cases hx <;> exact ⟨S, Aux.Expression.stepRefl f, by constructor <;> constructor⟩

theorem _root_.Aux.Expression.evalVar {cm : ctMap} :
    ∀ (st : state φ) env n, Aux.Expression.ExpressionsSound cm st env [Ident n] := by
  intro st env name S tenv E n ts f hv ht
  obtain ⟨ty, rfl, hx⟩ := Aux.Expression.expSingle ht
  cases hx with
  | var he hf hl =>
    obtain ⟨x, hx, hty⟩ := lookup_var_sound name n E _ _ cm S env tenv
      ⟨he ▸ hl, f.2.2.1.1, f.2.1, f.2.2.2.1, by simpa only [Aux.Expression.boundCount f.2.2.2.1] using hf, f.2.2.2.2.1⟩
    rw [evaluate_def.2.2.2.2.2.2.1, hx]
    exact ⟨S, Aux.Expression.stepRefl f, hty, trivial⟩

theorem _root_.Aux.Expression.evalFun {cm : ctMap} :
    ∀ (st : state φ) env x e, Aux.Expression.ExpressionsSound cm st env [Fun x e] := by
  intro st env x e S tenv E n ts f hv ht
  obtain ⟨ty, rfl, hx⟩ := Aux.Expression.expSingle ht
  cases hx with
  | fn hfv hb =>
    rw [evaluate_def.2.2.2.2.2.2.2.1]
    have hall := f.2.2.2.2.1
    have dom := Aux.type_all_env_v hall
    exact ⟨S, Aux.Expression.stepRefl f, type_v.closure f.1 f.2.1 f.2.2.2.1 hall.1 dom.1 dom.2
      (by simpa only [Aux.Expression.boundCount f.2.2.2.1] using hfv) hb, trivial⟩

theorem _root_.Aux.Expression.evalTannot {cm : ctMap} :
    ∀ (st : state φ) env e t, Aux.Expression.ExpressionsSound cm st env [e] → Aux.Expression.ExpressionsSound cm st env [Tannot e t] := by
  intro st env e ann ih S tenv E n ts f hv ht
  obtain ⟨ty, rfl, hx⟩ := Aux.Expression.expSingle ht
  cases hx with
  | tannot _ _ he =>
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact ih f (fun hn => ⟨by simpa only [is_value] using (hv hn).1, trivial⟩) (.cons he .nil)

theorem _root_.Aux.Expression.evalLannot {cm : ctMap} :
    ∀ (st : state φ) env e l, Aux.Expression.ExpressionsSound cm st env [e] → Aux.Expression.ExpressionsSound cm st env [Lannot e l] := by
  intro st env e ann ih S tenv E n ts f hv ht
  obtain ⟨ty, rfl, hx⟩ := Aux.Expression.expSingle ht
  cases hx with
  | lannot he =>
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact ih f (fun hn => ⟨by simpa only [is_value] using (hv hn).1, trivial⟩) (.cons he .nil)

theorem _root_.Aux.Expression.evalOpen {cm : ctMap} :
    ∀ (st : state φ) env path e,
       (∀ opened, open_dec_env path env = some opened → Aux.Expression.ExpressionsSound cm st (extend_dec_env opened env) [e]) →
       Aux.Expression.ExpressionsSound cm st env [Open path e] := by
  intro st env path e ih S tenv E n ts f hv ht
  obtain ⟨ty, rfl, hx⟩ := Aux.Expression.expSingle ht
  cases hx with
  | «open» ho hb =>
    obtain ⟨opened, he, hall⟩ := type_all_env_open_mask _ _ _ _ _ _ _ ⟨f.2.2.2.2.1, ho⟩
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, he]
    have maskBind (hidden : varN → Prop) : tveMask hidden (bind_tvar n E) = bind_tvar n (tveMask hidden E) := by
      by_cases hn : n = 0 <;> simp [bind_tvar, tveMask, hn]
    rw [maskBind] at hb
    exact ih _ he ⟨extend_dec_tenv_ok _ _ ⟨tenv_ok_open_tenv _ _ _ ⟨f.1, ho⟩, f.1⟩,
      tenv_val_exp_ok_tveMask _ _ f.2.1, f.2.2.1, by simpa only [num_tvs_tveMask] using f.2.2.2.1,
      hall, f.2.2.2.2.2⟩ (fun hn => ⟨by simpa only [is_value] using (hv hn).1, trivial⟩) (.cons hb .nil)

theorem _root_.Aux.Expression.evalMatchNil {cm : ctMap} :
    ∀ (st : state φ) env x err_v, Aux.Expression.MatchesSound cm st env x [] err_v := by
  intro st env x err S tenv E n a b f hx he ht
  rw [evaluate_match_def.1]
  exact ⟨S, Aux.Expression.stepRefl f, he⟩

theorem _root_.Aux.Expression.evalRaise {cm : ctMap} :
    ∀ (st : state φ) env e, Aux.Expression.ExpressionsSound cm st env [e] → Aux.Expression.ExpressionsSound cm st env [Raise e] := by
  intro st env e ih S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.Expression.expSingle ht
  cases hx with
  | raise _ h =>
    rw [evaluate_def.2.2.2.1]
    cases he : evaluate st env [e] with
    | mk s1 r =>
      have sub := Aux.Expression.evalMono ih f h
      rw [he] at sub
      obtain ⟨S1, step, post⟩ := sub
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        obtain ⟨x, rfl, hty⟩ := Aux.Expression.valSingle post
        exact ⟨S1,step,hty⟩

theorem _root_.Aux.Expression.evalAssert {cm : ctMap} :
    ∀ (st : state φ) env e sa, Aux.Expression.ExpressionsSound cm st env [e] → Aux.Expression.ExpressionsSound cm st env [Assert e sa] := by
  intro st env e sa ih S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.Expression.expSingle ht
  cases hx with
  | assert h hsa =>
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    cases he : evaluate st env [e] with
    | mk s1 r =>
      have sub := Aux.Expression.evalMono ih f h
      rw [he] at sub
      obtain ⟨S1, step, post⟩ := sub
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        obtain ⟨x, rfl, hty⟩ := Aux.Expression.valSingle post
        have hz := f.2.2.2.1
        rw [hz] at hsa
        have check := shape_type_sound.1 0 tenv sa _ hsa env.c cm S1 s1.refs x
          ⟨f.2.2.1.1, f.2.2.1.2.1, f.2.2.1.2.2.2, f.2.2.2.2.1.1, step.1, hty⟩
        simp only [HD, if_pos check]
        exact ⟨S1,step,post⟩

theorem _root_.Aux.Expression.evalIf {cm : ctMap} :
    ∀ (st : state φ) env e1 e2 e3,
       (∀ st' x e, evaluate st env [e1] = (st', Rval x) ∧ do_if (HD x) e2 e3 = some e → Aux.Expression.ExpressionsSound cm st' env [e]) ∧
       Aux.Expression.ExpressionsSound cm st env [e1] →
       Aux.Expression.ExpressionsSound cm st env [If e1 e2 e3] := by
  rintro st env e yes no ⟨next, ih⟩ S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.Expression.expSingle ht
  cases hx with
  | «if» h hy hn =>
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.1]
    cases he : evaluate st env [e] with
    | mk s1 r =>
      have sub := Aux.Expression.evalMono ih f h
      rw [he] at sub
      obtain ⟨S1, step, post⟩ := sub
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        obtain ⟨x, rfl, hty⟩ := Aux.Expression.valSingle post
        obtain htrue | hfalse := Aux.Boolv_cases 0 cm S1 x hty f.2.2.1.1 f.2.2.1.2.1
        · subst x
          have hd : do_if (Boolv True) yes no = some yes := by simp [do_if]
          simp only [HD, hd]
          exact Aux.Expression.joinEval step (Aux.Expression.evalMono (next _ _ yes ⟨he,hd⟩) (Aux.Expression.nextFrame f step) hy)
        · subst x
          have hd : do_if (Boolv False) yes no = some no := by simp [do_if, Boolv_11]
          simp only [HD, hd]
          exact Aux.Expression.joinEval step (Aux.Expression.evalMono (next _ _ no ⟨he,hd⟩) (Aux.Expression.nextFrame f step) hn)

theorem _root_.Aux.Expression.evalLog {cm : ctMap} :
    ∀ (st : state φ) env lop e1 e2,
       (∀ st' v1 e,
          evaluate st env [e1] = (st', Rval v1) ∧ do_log lop (HD v1) e2 = some (Exp e) → Aux.Expression.ExpressionsSound cm st' env [e]) ∧
       Aux.Expression.ExpressionsSound cm st env [e1] →
       Aux.Expression.ExpressionsSound cm st env [Log lop e1 e2] := by
  rintro st env lop e e2 ⟨next, ih⟩ S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.Expression.expSingle ht
  cases hx with
  | log h h2 =>
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.1]
    cases he : evaluate st env [e] with
    | mk s1 r =>
      have sub := Aux.Expression.evalMono ih f h
      rw [he] at sub
      obtain ⟨S1, step, post⟩ := sub
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        obtain ⟨x, rfl, hty⟩ := Aux.Expression.valSingle post
        rcases Aux.Boolv_cases 0 cm S1 x hty f.2.2.1.1 f.2.2.1.2.1 with rfl | rfl <;> cases lop
        all_goals simp only [HD, do_log, Boolv_11, reduceCtorEq, true_and, false_and, false_or, or_false,
          true_iff, false_iff, not_true_eq_false, if_false, if_true]
        all_goals first
          | exact ⟨S1,step,post⟩
          | exact Aux.Expression.joinEval step (Aux.Expression.evalMono (next _ _ e2 ⟨he, by simp [HD,do_log,Boolv_11]⟩)
              (Aux.Expression.nextFrame f step) h2)

theorem _root_.Aux.Expression.evalLet {cm : ctMap} :
    ∀ (st : state φ) env xo e1 e2,
       (∀ st' x, evaluate st env [e1] = (st', Rval x) → Aux.Expression.ExpressionsSound cm st' { env with v := nsOptBind xo (HD x) env.v } [e2]) ∧
       Aux.Expression.ExpressionsSound cm st env [e1] →
       Aux.Expression.ExpressionsSound cm st env [Let xo e1 e2] := by
  rintro st env xo e body ⟨next, ih⟩ S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.Expression.expSingle ht
  cases hx with
  | «let» h hb =>
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1]
    cases he : evaluate st env [e] with
    | mk s1 r =>
      have sub := Aux.Expression.evalMono ih f h
      rw [he] at sub
      obtain ⟨S1, step, post⟩ := sub
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        obtain ⟨x, rfl, hty⟩ := Aux.Expression.valSingle post
        apply Aux.Expression.joinEval step
        have f1 := Aux.Expression.nextFrame f step
        apply Aux.Expression.evalMono (next s1 [x] he) _ hb
        cases xo with
        | none => exact f1
        | some k =>
          refine ⟨f1.1, ⟨?_,f1.2.1⟩, f1.2.2.1, f1.2.2.2.1, ⟨f1.2.2.2.2.1.1, ?_⟩, step.1⟩
          · simpa [f1.2.2.2.1] using (type_v_freevars _ _ _ _ _ hty)
          · exact Aux.nsAll2_nsBind _ _ x _ _ _ hty f1.2.2.2.2.1.2

theorem _root_.Aux.Expression.evalLetrec {cm : ctMap} :
    ∀ (st : state φ) env funs e,
       (ALL_DISTINCT (MAP (fun (x, _y, _z) => x) funs) →
          Aux.Expression.ExpressionsSound cm st { env with v := build_rec_env funs env env.v } [e]) →
       Aux.Expression.ExpressionsSound cm st env [Letrec funs e] := by
  intro st env fs e next S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.Expression.expSingle ht
  cases hx with
  | letrec hf hb =>
    have dis := type_funs_distinct _ _ _ _ hf
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.1, if_pos dis]
    apply Aux.Expression.evalMono (next dis) _ hb
    refine ⟨f.1, tenv_val_exp_ok_bvl_funs (α := Unit) _ _ _ _ () E ⟨hf,f.2.1⟩, f.2.2.1, ?_, ⟨f.2.2.2.2.1.1, ?_⟩, f.2.2.2.2.2⟩
    · simpa only [Aux.num_tvs_bind_var_list] using f.2.2.2.1
    · have binds := type_recfun_env fs cm S 0 tenv E env _ ⟨f.1, f.2.2.2.2.1, f.2.1, f.2.2.2.1,
        by simpa only [bind_tvar0] using hf, dis⟩
      change nsAll2 _ (build_rec_env fs env env.v) (add_tenvE (bind_var_list 0 _ E) tenv.v)
      rw [Aux.add_tenvE_bind_var_list]
      unfold build_rec_env
      rw [Aux.build_rec_env_bindAll]
      exact Aux.nsAll2_bindAll _ _ _ _ binds f.2.2.2.2.1.2

theorem _root_.Aux.Expression.evalCons {cm : ctMap} :
    ∀ (st : state φ) env e1 e2 es,
       (∀ st' v1, evaluate st env [e1] = (st', Rval v1) → Aux.Expression.ExpressionsSound cm st' env (e2 :: es)) ∧ Aux.Expression.ExpressionsSound cm st env [e1] →
       Aux.Expression.ExpressionsSound cm st env (e1 :: e2 :: es) := by
  rintro st env e1 e2 es ⟨tail, ih⟩ S tenv E n ts f hv ht
  cases ht with
  | cons head rest =>
    have first := ih f (fun hn => ⟨(hv hn).1,trivial⟩) (.cons head .nil)
    rw [evaluate_def.2.1]
    cases he : evaluate st env [e1] with
    | mk s1 r =>
      rw [he] at first
      obtain ⟨S1, step, post⟩ := first
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        obtain ⟨x,rfl,hx⟩ := Aux.Expression.valSingle post
        have second := tail s1 [x] he (Aux.Expression.nextFrame f step) (fun hn => (hv hn).2) rest
        apply Aux.Expression.joinEval step
        cases he2 : evaluate s1 env (e2::es) with
        | mk s2 r2 =>
          rw [he2] at second
          simp only [he2]
          obtain ⟨S2,step2,post2⟩ := second
          cases r2 with
          | Rerr er => exact ⟨S2,step2,post2⟩
          | Rval ys =>
            exact ⟨S2,step2,Aux.type_v_weakS hx S2 (store_type_extension_weakS _ _ step2.2.1),post2⟩

theorem _root_.Aux.Expression.bindingSchemes {cm S n} :
    ∀ {vs bs}, LIST_REL (fun (a : varN × v) (b : varN × t) => a.1 = b.1 ∧ type_v n cm S a.2 b.2) vs bs →
      LIST_REL (fun (a : varN × v) (b : varN × Nat × t) => a.1 = b.1 ∧ type_v b.2.1 cm S a.2 b.2.2)
        vs (tenv_add_tvs n bs)
  | [], [], _ => trivial
  | _::_, (_, _)::_, h => ⟨h.1, Aux.Expression.bindingSchemes h.2⟩
  | [], _::_, h | _::_, [], h => h.elim

theorem _root_.Aux.Expression.evalMatchCons {cm : ctMap} :
    ∀ (st : state φ) env x p e pes err_v,
       (∀ env_v',
          ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p x [] = Match env_v' →
          Aux.Expression.ExpressionsSound cm st { env with v := nsAppend (alist_to_ns env_v') env.v } [e]) ∧
       (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p x [] = No_match → Aux.Expression.MatchesSound cm st env x pes err_v) →
       Aux.Expression.MatchesSound cm st env x ((p, e) :: pes) err_v := by
  rintro st env x p e pes err ⟨body, rest⟩ S tenv E n a b f hx herr ht
  obtain ⟨hd, ⟨bs,hp,hb⟩, htl⟩ := (type_pes_cons _ _ _ _ _ _ _ _ _).1 ht
  rw [evaluate_match_def.2, if_pos hd]
  rcases pat_type_sound.1 env.c st.refs p x [] tenv cm [] a bs S n
    ⟨f.2.2.1.1, f.2.2.2.2.1.1, hx, hp, f.2.2.2.2.2, trivial⟩ with hn | ⟨ls, he, hr⟩
  · rw [hn]
    exact rest ⟨hd,hn⟩ f hx herr htl
  · rw [he]
    simp only [List.append_nil] at hr
    have fr : Aux.Expression.EvalFrame cm S st {env with v := nsAppend (alist_to_ns ls) env.v}
        tenv (bind_var_list n bs E) := by
      refine ⟨f.1, Aux.Expression.matchBindingsOK hp f.2.1 f.2.2.2.1, f.2.2.1, ?_, ⟨f.2.2.2.2.1.1, ?_⟩, f.2.2.2.2.2⟩
      · simpa only [num_tvs_bind_var_list] using f.2.2.2.1
      · change nsAll2 _ (nsAppend (alist_to_ns ls) env.v) (add_tenvE (bind_var_list n bs E) tenv.v)
        rw [add_tenvE_bvl, ← nsAppend_to_nsBindList]
        apply Aux.nsAll2_nsAppend _ _ _ _ _ _ f.2.2.2.2.1.2
        exact nsAll2_alist_to_ns _ _ _ (Aux.Expression.bindingSchemes hr)
    have out := Aux.Expression.evalMono (body ls ⟨hd,he⟩) fr hb
    obtain ⟨S',step,post⟩ := out
    refine ⟨S',step,?_⟩
    cases er : (evaluate st {env with v := nsAppend (alist_to_ns ls) env.v} [e]).2 with
    | Rerr er => rw [er] at post; exact post
    | Rval vs =>
      rw [er] at post
      obtain ⟨x,rfl,hx⟩ := Aux.Expression.valSingle post
      exact ⟨type_v_weakening _ _ _ _ _ hx _ _ _ ⟨.inl rfl, weakCT_refl _, weakS_refl _⟩,trivial⟩

theorem _root_.Aux.Expression.evalMat {cm : ctMap} :
    ∀ (st : state φ) env e pes,
       (∀ st' x,
          evaluate st env [e] = (st', Rval x) ∧ can_pmatch_all env.c st'.refs (MAP Prod.fst pes) (HD x) →
          Aux.Expression.MatchesSound cm st' env (HD x) pes bind_exn_v) ∧ Aux.Expression.ExpressionsSound cm st env [e] →
       Aux.Expression.ExpressionsSound cm st env [Mat e pes] := by
  rintro st env e pes ⟨next, ih⟩ S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.Expression.expSingle ht
  cases hx with
  | @mat _ _ _ _ a _ bs h _ pats bodies =>
    have hpes : type_pes 0 0 tenv E pes a ty := by
      intro p e hm
      obtain ⟨hd,hp⟩ := pats (p,e) hm
      exact ⟨_, hd, by simpa only [f.2.2.2.1] using hp, bodies (p,e) hm⟩
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1]
    cases he : evaluate st env [e] with
    | mk s1 r =>
      have sub := Aux.Expression.evalMono ih f h
      rw [he] at sub
      obtain ⟨S1, step, post⟩ := sub
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        obtain ⟨x, rfl, hty⟩ := Aux.Expression.valSingle post
        have hc := Aux.Expression.canMatchTyped (tenv := tenv) f.2.2.1.1 f.2.2.2.2.1.1 step.1 hty hpes
        simp only [HD, if_pos hc]
        exact Aux.Expression.joinEval step (next s1 [x] ⟨he,hc⟩ (Aux.Expression.nextFrame f step) hty
          (Aux.exceptionTyped f.2.2.1.2.2.1.1) hpes)

theorem _root_.Aux.Expression.evalHandle {cm : ctMap} :
    ∀ (st : state φ) env e pes,
       (∀ st' x,
          evaluate st env [e] = (st', Rerr (Rraise x)) ∧ can_pmatch_all env.c st'.refs (MAP Prod.fst pes) x →
          Aux.Expression.MatchesSound cm st' env x pes x) ∧ Aux.Expression.ExpressionsSound cm st env [e] →
       Aux.Expression.ExpressionsSound cm st env [Handle e pes] := by
  rintro st env e pes ⟨next, ih⟩ S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.Expression.expSingle ht
  cases hx with
  | handle bs h _ pats bodies =>
    have hpes : type_pes 0 0 tenv E pes Texn ty := by
      intro p e hm
      obtain ⟨hd,hp⟩ := pats (p,e) hm
      exact ⟨_, hd, by simpa only [f.2.2.2.1] using hp, bodies (p,e) hm⟩
    rw [evaluate_def.2.2.2.2.1]
    cases he : evaluate st env [e] with
    | mk s1 r =>
      have out := Aux.Expression.evalMono ih f h
      rw [he] at out
      obtain ⟨S1,step,post⟩ := out
      cases r with
      | Rval xs => exact ⟨S1,step,post⟩
      | Rerr er =>
        cases er with
        | Rabort a => exact ⟨S1,step,post⟩
        | Rraise x =>
          have hty : type_v 0 cm S1 x Texn := post
          have hc := Aux.Expression.canMatchTyped (tenv := tenv) f.2.2.1.1 f.2.2.2.2.1.1 step.1 hty hpes
          simp only [if_pos hc]
          exact Aux.Expression.joinEval step (next s1 x ⟨he,hc⟩ (Aux.Expression.nextFrame f step) hty hty hpes)

theorem _root_.Aux.Expression.evalCon {cm : ctMap} :
    ∀ (st : state φ) env cn es, (do_con_check env.c cn (LENGTH es) → Aux.Expression.ExpressionsSound cm st env (REVERSE es)) → Aux.Expression.ExpressionsSound cm st env [Con cn es] := by
  intro st env cn es ih S tenv E n ts f hv ht
  obtain ⟨ty,rfl,hx⟩ := Aux.Expression.expSingle ht
  obtain ⟨args,ha,hc,build⟩ := Aux.Expression.typedConstructor f hx
  rw [evaluate_def.2.2.2.2.2.1, if_pos hc]
  have vals (hn : n ≠ 0) : EVERY is_value (REVERSE es) := by
    have hv' : EVERY is_value es := by simpa only [is_value] using (hv hn).1
    exact (Aux.PartB_EVERY_iff _ _).2 (fun x hm => (Aux.PartB_EVERY_iff _ _).1 hv' x (List.mem_reverse.mp hm))
  have out := ih hc f vals (Aux.Expression.evalRevTypes ha)
  cases he : evaluate st env (REVERSE es) with
  | mk s1 r =>
    rw [he] at out
    obtain ⟨S1,step,post⟩ := out
    cases r with
    | Rerr er => exact ⟨S1,step,post⟩
    | Rval xs =>
      obtain ⟨x,he,hx⟩ := build S1 xs post
      simp only [he]
      exact ⟨S1,step,hx,trivial⟩

theorem _root_.Aux.Expression.evalApp {cm : ctMap} :
    ∀ (st : state φ) env o es,
       (∀ st' vs env' e,
          evaluate st env (REVERSE es) = (st', Rval vs) ∧ o = Opapp ∧
            do_opapp (REVERSE vs) = some (env', e) ∧ st'.clock ≠ 0 →
          Aux.Expression.ExpressionsSound cm (dec_clock st') env' [e]) ∧
       (∀ st' vs x env' e,
          evaluate st env (REVERSE es) = (st', Rval vs) ∧ o ≠ Opapp ∧ o = ThunkOp ForceThunk ∧
            dest_thunk (REVERSE vs) st'.refs = IsThunk NotEvaluated x ∧
            do_opapp [x, Conv none []] = some (env', e) ∧ st'.clock ≠ 0 →
          Aux.Expression.ExpressionsSound cm (dec_clock st') env' [e]) ∧ Aux.Expression.ExpressionsSound cm st env (REVERSE es) →
       Aux.Expression.ExpressionsSound cm st env [App o es] := by
  rintro st env o es ⟨body, _, args⟩ S tenv E n ts f hv ht
  have hn : n = 0 := by
    apply Classical.byContradiction
    intro hn
    have hbad := (hv hn).1
    simp only [is_value] at hbad
  subst n
  simp only [bind_tvar0] at ht
  obtain ⟨ty, rfl, hx⟩ := Aux.Expression.expSingle ht
  cases hx with
  | @app _ _ _ _ tys _ ha hop hf =>
    have ha' := Aux.Expression.evalRevTypes ha
    rw [evaluate_def.2.2.2.2.2.2.2.2.1]
    have out := args f (n := 0) (by simp) (by simpa only [bind_tvar0] using ha')
    cases he : evaluate st env (REVERSE es) with
    | mk s1 r =>
      rw [he] at out
      obtain ⟨S1,step,post⟩ := out
      cases r with
      | Rerr er => exact ⟨S1,step,post⟩
      | Rval xs =>
        apply Aux.Expression.joinEval step
        have hr := Aux.reverseTypedArgs (show LIST_REL _ xs (REVERSE _) from post)
        simp only [REVERSE,List.reverse_reverse] at hr
        by_cases hApp : o = Opapp
        · subst o
          obtain ⟨env',e',T',E', hT,hE,hz,hAll,hx,hcall⟩ := opapp_type_sound cm S1 (REVERSE xs) _ _
            ⟨f.2.2.1.1,hop,hr⟩
          simp only [if_true,hcall]
          split
          · exact ⟨S1,⟨step.1,store_type_extension_refl _,rfl,rfl⟩,trivial⟩
          · rename_i hn
            have fr : Aux.Expression.EvalFrame cm S1 (dec_clock s1) env' T' E' := ⟨hT,hE,f.2.2.1,hz,hAll,step.1⟩
            exact Aux.Expression.evalMono (body s1 xs env' e' ⟨he,rfl,hcall,hn⟩) fr hx
        · have nth : o ≠ ThunkOp ForceThunk := by rintro rfl; contradiction
          have nev : o ≠ Eval := by rintro rfl; contradiction
          simp only [if_neg hApp,if_neg nth,if_neg nev]
          by_cases ptr : o = PtrEq
          · subst o
            have hptr : ∃ a, tys = [a,a] ∧ ty = Tbool := by
              unfold type_op at hop
              split at hop <;> try contradiction
              obtain ⟨rfl,rfl⟩ := hop
              exact ⟨_,rfl,rfl⟩
            obtain ⟨a,heq,rfl⟩ := hptr
            rw [heq] at hr
            obtain ⟨x,y,eqs,hx,hy⟩ := Aux.typedArguments2 hr
            have hEq := (eq_same_type (β := Unit)).1 x y 0 cm () S1 a ⟨f.2.2.1.1,hx,hy⟩
            change REVERSE xs = [x,y] at eqs
            simp only [if_true,eqs]
            split
            · exact ⟨S1,⟨step.1,store_type_extension_refl _,rfl,rfl⟩,type_v_Boolv _ _ _ _ f.2.2.1.2.1,trivial⟩
            · contradiction
          · have hfv : check_freevars 0 [] ty := by simpa only [f.2.2.2.1] using hf
            obtain ⟨S2,s',f',res,ext,hs',run,hres⟩ := op_type_sound cm S1 xs o _ ty s1.refs s1.ffi
              ⟨f.2.2.1,hApp,ptr,step.1,hop,hfv,post⟩
            simp only [if_neg ptr,run]
            refine ⟨S2,⟨hs',ext,rfl,rfl⟩,?_⟩
            cases res with
            | Rval x => exact ⟨hres,trivial⟩
            | Rerr er => cases er with
              | Rraise _ => exact hres
              | Rabort a => cases a <;> first | trivial | exact hres

end

/- HOL4: Theorem exp_type_sound:
  (!(s:'ffi semanticPrimitives$state) env es r s' tenv tenvE ts tvs tenvS.
    evaluate s env es = (s', r) ∧
    tenv_ok tenv ∧
    tenv_val_exp_ok tenvE ∧
    good_ctMap ctMap ∧
    num_tvs tenvE = 0 ∧
    type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
    type_s ctMap s.refs tenvS ∧
    (tvs ≠ 0 ⇒ EVERY is_value es) ∧
    type_es tenv (bind_tvar tvs tenvE) es ts
    ⇒
    ∃tenvS'.
      type_s ctMap s'.refs tenvS' ∧
      store_type_extension tenvS tenvS' ∧
      s'.next_type_stamp = s.next_type_stamp ∧
      s'.next_exn_stamp = s.next_exn_stamp ∧
      case r of
         | Rval vs => LIST_REL (type_v tvs ctMap tenvS') vs ts
         | Rerr (Rraise v) => type_v 0 ctMap tenvS' v Texn
         | Rerr (Rabort Rtimeout_error) => T
         | Rerr (Rabort (Rffi_error _)) => T
         | Rerr (Rabort Rtype_error) => F) ∧
 (!(s:'ffi semanticPrimitives$state) env v pes err_v r s' tenv tenvE t1 t2 tvs tenvS.
    evaluate_match s env v pes err_v = (s', r) ∧
    tenv_ok tenv ∧
    tenv_val_exp_ok tenvE ∧
    good_ctMap ctMap ∧
    num_tvs tenvE = 0 ∧
    type_all_env ctMap tenvS env (tenv with v := add_tenvE tenvE tenv.v) ∧
    type_s ctMap s.refs tenvS ∧
    type_v tvs ctMap tenvS v t1 ∧
    type_v 0 ctMap tenvS err_v Texn ∧
    type_pes tvs tvs tenv tenvE pes t1 t2
    ⇒
    ∃tenvS'.
      type_s ctMap s'.refs tenvS' ∧
      store_type_extension tenvS tenvS' ∧
      s'.next_type_stamp = s.next_type_stamp ∧
      s'.next_exn_stamp = s.next_exn_stamp ∧
      case r of
         | Rval vs => type_v tvs ctMap tenvS' (HD vs) t2
         | Rerr (Rraise v) => type_v 0 ctMap tenvS' v Texn
         | Rerr (Rabort Rtimeout_error) => T
         | Rerr (Rabort (Rffi_error _)) => T
         | Rerr (Rabort Rtype_error) => F) -/
theorem exp_type_sound {φ : Type} (cm : ctMap) :
    (∀ (s : semanticPrimitives.state φ) (env : sem_env v) (es : List exp) (r : result (List v) v)
      (s' : semanticPrimitives.state φ) (tenv : type_env) (tenvE : tenv_val_exp) (ts : List t)
      (tvs : Nat) (tenvS : tenv_store),
      evaluate s env es = (s', r) ∧
      tenv_ok tenv ∧
      tenv_val_exp_ok tenvE ∧
      good_ctMap cm ∧
      num_tvs tenvE = 0 ∧
      type_all_env cm tenvS env { tenv with v := add_tenvE tenvE tenv.v } ∧
      type_s cm s.refs tenvS ∧
      (tvs ≠ 0 → EVERY is_value es) ∧
      type_es tenv (bind_tvar tvs tenvE) es ts →
      ∃ (tenvS' : tenv_store),
        type_s cm s'.refs tenvS' ∧
        store_type_extension tenvS tenvS' ∧
        s'.next_type_stamp = s.next_type_stamp ∧
        s'.next_exn_stamp = s.next_exn_stamp ∧
        (match r with
         | Rval vs => LIST_REL (type_v tvs cm tenvS') vs ts
         | Rerr (Rraise x) => type_v 0 cm tenvS' x Texn
         | Rerr (Rabort Rtimeout_error) => True
         | Rerr (Rabort (Rffi_error _)) => True
         | Rerr (Rabort Rtype_error) => False)) ∧
    (∀ (s : semanticPrimitives.state φ) (env : sem_env v) (x : v) (pes : List (pat × exp))
      (err_v : v) (r : result (List v) v) (s' : semanticPrimitives.state φ) (tenv : type_env)
      (tenvE : tenv_val_exp) (t1 t2 : t) (tvs : Nat) (tenvS : tenv_store),
      evaluate_match s env x pes err_v = (s', r) ∧
      tenv_ok tenv ∧
      tenv_val_exp_ok tenvE ∧
      good_ctMap cm ∧
      num_tvs tenvE = 0 ∧
      type_all_env cm tenvS env { tenv with v := add_tenvE tenvE tenv.v } ∧
      type_s cm s.refs tenvS ∧
      type_v tvs cm tenvS x t1 ∧
      type_v 0 cm tenvS err_v Texn ∧
      type_pes tvs tvs tenv tenvE pes t1 t2 →
      ∃ (tenvS' : tenv_store),
        type_s cm s'.refs tenvS' ∧
        store_type_extension tenvS tenvS' ∧
        s'.next_type_stamp = s.next_type_stamp ∧
        s'.next_exn_stamp = s.next_exn_stamp ∧
        (match r with
         | Rval vs => type_v tvs cm tenvS' (HD vs) t2
         | Rerr (Rraise y) => type_v 0 cm tenvS' y Texn
         | Rerr (Rabort Rtimeout_error) => True
         | Rerr (Rabort (Rffi_error _)) => True
         | Rerr (Rabort Rtype_error) => False)) := by
  obtain ⟨evals, matchSound⟩ := evaluate_ind (Aux.Expression.ExpressionsSound (φ := φ) cm)
    (Aux.Expression.MatchesSound cm)
    ⟨Aux.Expression.evalNil, Aux.Expression.evalCons, Aux.Expression.evalLit, Aux.Expression.evalRaise,
     Aux.Expression.evalHandle, Aux.Expression.evalCon, Aux.Expression.evalVar, Aux.Expression.evalFun,
     Aux.Expression.evalApp, Aux.Expression.evalLog, Aux.Expression.evalIf, Aux.Expression.evalMat,
     Aux.Expression.evalLet, Aux.Expression.evalLetrec, Aux.Expression.evalTannot, Aux.Expression.evalLannot,
     Aux.Expression.evalOpen, Aux.Expression.evalAssert, Aux.Expression.evalMatchNil, Aux.Expression.evalMatchCons⟩
  constructor
  · rintro st env es r st' tenv E ts n S ⟨he, ht, hE, hg, hz, ha, hs, hv, htypes⟩
    have out := evals st env es (S := S) ⟨ht, hE, hg, hz, ha, hs⟩ hv htypes
    rw [he] at out
    obtain ⟨S', step, post⟩ := out
    refine ⟨S', step.1, step.2.1, step.2.2.1, step.2.2.2, ?_⟩
    cases r with
    | Rval vs => exact post
    | Rerr err => cases err with
      | Rraise x => exact post
      | Rabort a => cases a <;> exact post
  · rintro st env x pes err r st' tenv E a b n S ⟨he, ht, hE, hg, hz, ha, hs, hx, herr, hpes⟩
    have out := matchSound st env x pes err ⟨ht, hE, hg, hz, ha, hs⟩ hx herr hpes
    rw [he] at out
    obtain ⟨S', step, post⟩ := out
    refine ⟨S', step.1, step.2.1, step.2.2.1, step.2.2.2, ?_⟩
    cases r with
    | Rval vs =>
      obtain ⟨y, rfl, hy⟩ := Aux.Expression.valSingle post
      exact hy
    | Rerr err => cases err with
      | Rraise y => exact post
      | Rabort a => cases a <;> exact post

theorem _root_.Aux.memMapiSource {α β : Type} {f : Nat → α → β} {xs : List α} {y : β}
    (hy : y ∈ MAPi f xs) : ∃ n x, x ∈ xs ∧ y = f n x := by
  induction xs generalizing f with
  | nil => cases hy
  | cons x xs ih =>
    rcases List.mem_cons.mp hy with h | h
    · exact ⟨0, x, .head _, h⟩
    · obtain ⟨n, a, ha, rfl⟩ := ih h
      exact ⟨n+1, a, .tail _ ha, rfl⟩

theorem _root_.Aux.foldUpdateLookup {α β : Type} (l : List (α × β)) (m : fmap α β) (k : α) (z : β)
    (h : ∀ y, (k,y) ∈ l → y = z) (hi : (k,z) ∈ l ∨ FLOOKUP m k = some z) :
    FLOOKUP (FUPDATE_LIST m l) k = some z := by
  induction l generalizing m with
  | nil => exact hi.resolve_left (by simp)
  | cons p l ih =>
    apply ih (FUPDATE m p) (fun y hy => h y (.tail _ hy))
    by_cases hmem : (k,z) ∈ l
    · exact Or.inl hmem
    · right
      obtain ⟨a,b⟩ := p
      by_cases hk : k = a
      · subst a
        simpa [FLOOKUP, FUPDATE] using h b (.head _)
      · simp [FLOOKUP, FUPDATE, hk]
        rcases hi with h' | h'
        · rcases List.mem_cons.mp h' with eq | hm
          · exact (hk (congrArg Prod.fst eq)).elim
          · exact (hmem hm).elim
        · exact h'

theorem _root_.Aux.ctorEntryRelations (tenvT : tenv_abbrev) (cm : ctMap)
    (tvs : List tvarN) (i : type_ident) (next : Nat) (pos : Nat → Nat)
    (ctors : List (conN × List ast_t))
    (hu : ∀ k v, (k,v) ∈ MAPi (fun p (n, ts) =>
      (TypeStamp n next (pos p), (tvs, MAP (type_name_subst tenvT) ts, i))) ctors → FLOOKUP cm k = some v) :
    LIST_REL (fun (x : conN × Nat × stamp) (y : conN × List tvarN × List t × type_ident) =>
      x.1 = y.1 ∧ type_ctor cm (Short (m := modN) x.1) x.2 y.2)
      (MAPi (fun p (n, ts) => (n, LENGTH ts, TypeStamp n next (pos p))) ctors)
      (MAP (fun (n, ts) => (n, tvs, MAP (type_name_subst tenvT) ts, i)) ctors) := by
  induction ctors generalizing pos with
  | nil => trivial
  | cons pair cs ih =>
    obtain ⟨n,ts⟩ := pair
    exact ⟨⟨rfl, hu _ _ (.head _), by simp⟩,
      ih (fun p => pos (p+1)) (fun k v hm => hu k v (.tail _ hm))⟩

/- HOL4: Theorem build_tdefs_build_tenv[local]:
  !tenvT (tds : type_def) (tids : type_ident list) next (ctMap : ctMap).
    EVERY (λ(_, _, ctors). ALL_DISTINCT (MAP FST ctors)) tds ∧
    LENGTH tds = LENGTH tids ⇒
    nsAll2
      (type_ctor (ctMap |++ REVERSE (type_def_to_ctMap tenvT next tds tids)))
      (build_tdefs next tds : env_ctor)
      (build_ctor_tenv tenvT tds tids) -/
theorem build_tdefs_build_tenv :
    ∀ (tenvT : «namespace» mlstring mlstring (List mlstring × t)) (tds : type_def)
      (tids : List type_ident) (next : Nat) (cm : ctMap),
      EVERY (fun ((_, _, ctors) : List tvarN × typeN × List (conN × List ast_t)) =>
        ALL_DISTINCT (MAP Prod.fst ctors)) tds ∧
      LENGTH tds = LENGTH tids →
      nsAll2
        (type_ctor (FUPDATE_LIST cm (REVERSE (type_def_to_ctMap tenvT next tds tids))))
        (build_tdefs next tds : env_ctor)
        (build_ctor_tenv tenvT tds tids) := by
  intro tenvT tds
  induction tds with
  | nil =>
    intro tids next cm ⟨_, hl⟩
    cases tids with
    | nil => exact nsAll2_alist_to_ns _ [] [] trivial
    | cons _ _ => simp at hl
  | cons entry tds ih =>
    intro tids next cm ⟨hd, hl⟩
    obtain ⟨tvs,tn,cs⟩ := entry
    cases tids with
    | nil => simp at hl
    | cons i ids =>
      have hlen : LENGTH tds = LENGTH ids := by simpa using hl
      let entries := MAPi (fun p (n,ts) => (TypeStamp n next p, (tvs, MAP (type_name_subst tenvT) ts, i))) cs
      let rest := type_def_to_ctMap tenvT (next+1) tds ids
      let curr := FUPDATE_LIST cm entries
      let finalMap := FUPDATE_LIST curr (REVERSE rest)
      have heq : FUPDATE_LIST cm (REVERSE (type_def_to_ctMap tenvT next ((tvs,tn,cs)::tds) (i::ids))) = finalMap := by
        simp [type_def_to_ctMap, finalMap, curr, rest, entries, FUPDATE_LIST]
      rw [heq, build_tdefs, build_ctor_tenv]
      apply Aux.nsAll2_nsAppend
      · exact ih ids (next+1) curr ⟨hd.2, hlen⟩
      · apply nsAll2_alist_to_ns
        apply Aux.LIST_REL_rev
        apply Aux.ctorEntryRelations tenvT finalMap tvs i next id cs
        intro k val hm
        change (k,val) ∈ entries at hm
        obtain ⟨p, ⟨n, ts⟩, hn, he⟩ := Aux.memMapiSource hm
        cases he
        have hcur : FLOOKUP curr (TypeStamp n next p) = some (tvs, MAP (type_name_subst tenvT) ts, i) := by
          apply Aux.foldUpdateLookup
          · intro y hy
            obtain ⟨q, ⟨m,us⟩, hu, eq⟩ := Aux.memMapiSource hy
            simp only [Prod.mk.injEq, stamp.TypeStamp.injEq, true_and, and_true] at eq
            obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
            have h₁ := (misc.MEM_ALOOKUP cs n ts hd.1).mp hn
            have h₂ := (misc.MEM_ALOOKUP cs n us hd.1).mp hu
            rw [h₁] at h₂
            cases h₂
            rfl
          · exact Or.inl hm
        apply Aux.foldUpdateLookup _ _ _ _ _ (Or.inr hcur)
        intro y hy
        have ht : (TypeStamp n next p, y) ∈ rest := by simpa [REVERSE] using hy
        obtain ⟨_, j, _, he, hj, _⟩ := mem_type_def_to_ctMap _ _ _ _ _ _ ⟨ht, hlen⟩
        cases he
        omega

/- HOL4: Theorem type_sound_invariant_union[local]:
  type_sound_invariant st env ctMap tenvS (tids1 ∪ tids2) tenv
   ⇒
   type_sound_invariant st env ctMap tenvS tids1 tenv -/
theorem type_sound_invariant_union {φ : Type} (st : semanticPrimitives.state φ) (env : sem_env v)
    (cm : ctMap) (tenvS : tenv_store) (tids1 tids2 : set type_ident) (tenv : type_env) :
    type_sound_invariant st env cm tenvS (UNION tids1 tids2) tenv →
    type_sound_invariant st env cm tenvS tids1 tenv := by
  intro ⟨h1, h2, ⟨hd, hc⟩, h4, h5⟩
  refine ⟨h1, h2, ⟨?_, hc⟩, h4, h5⟩
  funext x
  apply propext
  constructor
  · intro hx
    have e := congrFun hd x
    have hh : INTER (UNION tids1 tids2) (FRANGE (o_f (Prod.snd ∘ Prod.snd) cm)) x := ⟨Or.inl hx.1, hx.2⟩
    rw [e] at hh; exact hh
  · intro hx; exact hx.elim

/- HOL4: Theorem check_ctor_tenv_dups[local]:
  !tenvT tds. check_ctor_tenv tenvT tds ⇒ EVERY check_dup_ctors tds -/
theorem check_ctor_tenv_dups :
    ∀ (tenvT : «namespace» modN typeN (List tvarN × t))
      (tds : List (List tvarN × mlstring × List (conN × List ast_t))),
      check_ctor_tenv tenvT tds → EVERY check_dup_ctors tds := by
  intro tenvT tds
  induction tds with
  | nil => intro _; trivial
  | cons a tds ih =>
    obtain ⟨tvs, tn, ctors⟩ := a
    intro h
    simp only [check_ctor_tenv] at h
    exact ⟨h.1, ih h.2.2.2.2⟩

/- HOL4: Theorem dopen_type_sound_invariant[local]:
   type_sound_invariant st env ctMap tenvS {} tenv ∧
   open_tenv path tenv = SOME openedT ⇒
   ∃openedE.
     open_dec_env path env = SOME openedE ∧
     type_all_env ctMap tenvS openedE openedT ∧
     type_sound_invariant st (extend_dec_env openedE env)
       ctMap tenvS {} (extend_dec_tenv openedT tenv) -/
theorem dopen_type_sound_invariant {φ : Type} (st : semanticPrimitives.state φ) (env : sem_env v)
    (cm : ctMap) (tenvS : tenv_store) (tenv : type_env) (path : List mlstring) (openedT : type_env) :
    type_sound_invariant st env cm tenvS EMPTY tenv ∧ open_tenv path tenv = some openedT →
    ∃ openedE,
      open_dec_env path env = some openedE ∧
      type_all_env cm tenvS openedE openedT ∧
      type_sound_invariant st (extend_dec_env openedE env) cm tenvS EMPTY
        (extend_dec_tenv openedT tenv) := by
  intro ⟨⟨hok, hgood, hcons, htae, hs⟩, ho⟩
  obtain ⟨oE, hoE, hT⟩ := type_all_env_before_open cm tenvS env tenv path openedT ⟨htae, ho⟩
  refine ⟨oE, hoE, hT, ?_, hgood, hcons, type_all_env_extend cm tenvS oE env openedT tenv ⟨hT, htae⟩, hs⟩
  have hoT : tenv_ok openedT := by
    simp only [open_tenv] at ho
    cases h1 : nsOpen path tenv.v with
    | none => rw [h1] at ho; cases ho
    | some tv =>
      rw [h1] at ho; simp only at ho
      cases h2 : nsOpen path tenv.c with
      | none => rw [h2] at ho; cases ho
      | some tc =>
        rw [h2] at ho; simp only at ho
        cases h3 : nsOpen path tenv.t with
        | none => rw [h3] at ho; cases ho
        | some tt =>
          rw [h3] at ho; simp only [Option.some.injEq] at ho; subst ho
          exact ⟨Aux.nsAll_open (fun _ _ _ h => h) hok.1 (Aux.nsOpen_some h1),
            Aux.nsAll_open (fun _ _ _ h => h) hok.2.1 (Aux.nsOpen_some h2),
            Aux.nsAll_open (fun _ _ _ h => h) hok.2.2 (Aux.nsOpen_some h3)⟩
  exact ⟨Aux.nsAll_nsAppend hoT.1 hok.1, Aux.nsAll_nsAppend hoT.2.1 hok.2.1,
    Aux.nsAll_nsAppend hoT.2.2 hok.2.2⟩

theorem _root_.Aux.typedConCheck {cm : ctMap} {tenv : type_env} {E : tenv_val_exp} {c : env_ctor}
    {cn : «namespace».id modN conN} {es : List exp} {tvs : List tvarN} {ts : List t} {ti : type_ident}
    {f : t → t} (hc : nsAll2 (type_ctor cm) c tenv.c) (he : type_es tenv E es (MAP f ts))
    (hn : nsLookup tenv.c cn = some (tvs, ts, ti)) : do_con_check c (some cn) (LENGTH es) := by
  obtain ⟨⟨a, s⟩, hl, _, ha⟩ := hc.2.1 _ _ hn
  have hlen := type_es_length _ _ _ _ he
  simp [do_con_check, hl, ← ha, hlen]

mutual
theorem _root_.Aux.typedExpChecks (cm : ctMap) {tenv E e ty} (h : type_e tenv E e ty)
    (c : env_ctor) (hc : nsAll2 (type_ctor cm) c tenv.c) : check_exp_constructors c e := by
  cases h <;> rw [check_exp_constructors]
  all_goals first
    | trivial
    | exact Aux.typedExpChecks cm (by assumption) c hc
    | exact Aux.typedExpsCheck cm (by assumption) c hc
    | exact ⟨Aux.typedConCheck hc (by assumption) (by assumption), Aux.typedExpsCheck cm (by assumption) c hc⟩
    | exact ⟨trivial, Aux.typedExpsCheck cm (by assumption) c hc⟩
    | exact ⟨Aux.typedFunsCheck cm (by assumption) c hc, Aux.typedExpChecks cm (by assumption) c hc⟩
    | exact ⟨Aux.typedExpChecks cm (by assumption) c hc, Aux.typedExpChecks cm (by assumption) c hc⟩
    | exact ⟨Aux.typedExpChecks cm (by assumption) c hc, Aux.typedExpChecks cm (by assumption) c hc,
        Aux.typedExpChecks cm (by assumption) c hc⟩
    | (refine ⟨Aux.typedExpChecks cm (by assumption) c hc, (Aux.PartB_EVERY_iff _ _).mpr ?_⟩
       intro pe hpe
       rename_i hbody
       exact Aux.typedExpChecks cm (hbody pe hpe) c hc)
    | (have ho := (open_tenv_success_components _ _ _ ‹open_tenv _ _ = some _›).2.1
       obtain ⟨u, hu, hr⟩ := type_ctor_nsAll2_before_open cm _ _ _ _ ⟨hc, ho⟩
       rw [hu]
       exact Aux.typedExpChecks cm (by assumption) _ (Aux.nsAll2_nsAppend _ _ _ _ _ hr hc))
termination_by sizeOf e
decreasing_by all_goals subst_vars; hol_decr

theorem _root_.Aux.typedExpsCheck (cm : ctMap) {tenv E es ts} (h : type_es tenv E es ts)
    (c : env_ctor) (hc : nsAll2 (type_ctor cm) c tenv.c) : EVERY (check_exp_constructors c) es := by
  cases h with
  | nil => trivial
  | cons he hs => exact ⟨Aux.typedExpChecks cm he c hc, Aux.typedExpsCheck cm hs c hc⟩
termination_by sizeOf es
decreasing_by all_goals subst_vars; hol_decr

theorem _root_.Aux.typedFunsCheck (cm : ctMap) {tenv E fs bs} (h : type_funs tenv E fs bs)
    (c : env_ctor) (hc : nsAll2 (type_ctor cm) c tenv.c) :
    EVERY (fun f : varN × varN × exp => check_exp_constructors c f.2.2) fs := by
  cases h with
  | nil => trivial
  | cons _ he hs _ => exact ⟨Aux.typedExpChecks cm he c hc, Aux.typedFunsCheck cm hs c hc⟩
termination_by sizeOf fs
decreasing_by all_goals subst_vars; hol_decr
end

/- HOL4: Theorem type_e_con_check:
 (!tenv tenvE e t.
   type_e tenv tenvE e t ⇒
   ∀envc.
   nsAll2 (type_ctor ctMap) envc tenv.c ⇒
   check_exp_constructors envc e) ∧
 (!tenv tenvE es ts.
   type_es tenv tenvE es ts ⇒
   ∀envc.
   nsAll2 (type_ctor ctMap) envc tenv.c ⇒
   EVERY (check_exp_constructors envc) es) ∧
 (!tenv tenvE funs env.
   type_funs tenv tenvE funs env ⇒
   ∀envc.
   nsAll2 (type_ctor ctMap) envc tenv.c ⇒
   EVERY (λ(f,n,e). check_exp_constructors envc e) funs) -/
theorem type_e_con_check (cm : ctMap) :
    (∀ (tenv : type_env) (tenvE : tenv_val_exp) (e : exp) (ty : t),
      type_e tenv tenvE e ty →
      ∀ (envc : «namespace» mlstring mlstring (Nat × stamp)),
        nsAll2 (type_ctor cm) envc tenv.c → check_exp_constructors envc e) ∧
    (∀ (tenv : type_env) (tenvE : tenv_val_exp) (es : List exp) (ts : List t),
      type_es tenv tenvE es ts →
      ∀ (envc : «namespace» mlstring mlstring (Nat × stamp)),
        nsAll2 (type_ctor cm) envc tenv.c → EVERY (check_exp_constructors envc) es) ∧
    (∀ (tenv : type_env) (tenvE : tenv_val_exp) (funs : List (varN × varN × exp))
      (env : List (varN × t)),
      type_funs tenv tenvE funs env →
      ∀ (envc : «namespace» mlstring mlstring (Nat × stamp)),
        nsAll2 (type_ctor cm) envc tenv.c →
        EVERY (fun ((f, n, e) : varN × varN × exp) => check_exp_constructors envc e) funs) := by
  exact ⟨fun _ _ _ _ => Aux.typedExpChecks cm, fun _ _ _ _ => Aux.typedExpsCheck cm,
    fun _ _ _ _ => Aux.typedFunsCheck cm⟩

theorem _root_.Aux.disjointAt {α : Type} {s t : set α} :
    DISJOINT s t ↔ ∀ x, s x → t x → False := by
  constructor
  · intro h x hs ht
    exact Eq.mp (congrFun h x) (And.intro hs ht)
  · intro h
    funext x
    exact propext ⟨fun ⟨hs,ht⟩ => h x hs ht, False.elim⟩

theorem _root_.Aux.projectedRange (m : ctMap) (i : type_ident) :
    FRANGE (o_f (Prod.snd ∘ Prod.snd) m) i ↔ ∃ k tvs ts, FLOOKUP m k = some (tvs,ts,i) := by
  constructor
  · rintro ⟨k,hk,hi⟩
    cases h : m.look k with
    | none => simp [FDOM, o_f, h] at hk
    | some val =>
      obtain ⟨vs,ts,tid⟩ := val
      simp [FAPPLY, o_f, h] at hi
      exact ⟨k, vs, ts, hi ▸ h⟩
  · rintro ⟨k,vs,ts,h⟩
    change m.look k = _ at h
    exact ⟨k, by simp [FDOM, o_f, h], by simp [FAPPLY, o_f, h]⟩

theorem _root_.Aux.lookAlist {α β : Type} (xs : List (α × β)) (k : α) :
    FLOOKUP (alist_to_fmap xs) k = ALOOKUP xs k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    by_cases h : a = k <;> simp [alist_to_fmap, FLOOKUP, FUPDATE, ALOOKUP, h, Ne.symm] at * <;> exact ih

theorem _root_.Aux.alookupMember {α β : Type} {xs : List (α × β)} {k : α} {b : β}
    (hb : ALOOKUP xs k = some b) : (k,b) ∈ xs := by
  induction xs with
  | nil => cases hb
  | cons x xs ih =>
    obtain ⟨a,c⟩ := x
    simp only [ALOOKUP] at hb
    split at hb
    · rename_i eq; subst a; cases hb; exact .head _
    · exact .tail _ (ih hb)

theorem _root_.Aux.datatypeAbbrevs (tds : type_def) (ids : List type_ident) :
    tenv_abbrev_ok (m := mlstring) (alist_to_ns (MAP2 (fun ((vs,n,_) : List tvarN × mlstring × List (conN × List ast_t)) i =>
      (n,vs,Tapp (MAP Tvar vs) i)) tds ids)) := by
  apply nsAll_alist_to_ns
  induction tds generalizing ids with
  | nil => cases ids <;> trivial
  | cons td tds ih =>
    obtain ⟨vs,n,cs⟩ := td
    cases ids with
    | nil => trivial
    | cons i ids =>
      refine ⟨?_, ih ids⟩
      change check_freevars 0 vs (Tapp (MAP Tvar vs) i)
      rw [check_freevars, Aux.PartB_EVERY_iff]
      intro ty hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      simpa [check_freevars] using ha

/- HOL4: Theorem datatype_allocation_type_sound:
  ALL_DISTINCT type_identities /\
  DISJOINT (set type_identities) (set (Tlist_num :: Tbool_num :: prim_type_nums)) /\
  LENGTH type_identities = LENGTH tds /\
  tenvT = alist_to_ns
    (MAP2 (\(tvs,tn,ctors) ti. (tn,(tvs,Tapp (MAP Tvar tvs) ti)))
      tds type_identities) /\
  check_ctor_tenv (nsAppend tenvT tenv.t) tds /\
  type_sound_invariant (st:'ffi semanticPrimitives$state) env ctMap tenvS
    (set type_identities) tenv
  ==>
  let allocated = FEMPTY |++ REVERSE
        (type_def_to_ctMap (nsAppend tenvT tenv.t) st.next_type_stamp tds type_identities);
      ctMap' = FUNION allocated ctMap;
      env' = <|v := nsEmpty; c := build_tdefs st.next_type_stamp tds|>;
      tenv' = <|v := nsEmpty;
        c := build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities; t := tenvT|>
  in
    weakCT ctMap' ctMap /\
    FRANGE ((SND o SND) o_f ctMap') DIFF FRANGE ((SND o SND) o_f ctMap)
      SUBSET set type_identities /\
    preserves_datatype_signatures (set type_identities) ctMap ctMap' /\
    (!ti. MEM ti type_identities ==>
      datatype_signature ctMap' ti = datatype_signature allocated ti) /\
    type_all_env ctMap' tenvS env' tenv' /\
    type_sound_invariant (st with next_type_stamp := st.next_type_stamp + LENGTH tds)
      (extend_dec_env env' env) ctMap' tenvS {} (extend_dec_tenv tenv' tenv) -/
theorem datatype_allocation_type_sound {φ : Type} (type_identities : List type_ident)
    (tds : List (List tvarN × mlstring × List (conN × List ast_t)))
    (tenvT : «namespace» mlstring mlstring (List tvarN × t)) (tenv : type_env)
    (st : semanticPrimitives.state φ) (env : sem_env v) (cm : ctMap) (tenvS : tenv_store) :
    ALL_DISTINCT type_identities ∧
    DISJOINT (LIST_TO_SET type_identities) (LIST_TO_SET (Tlist_num :: Tbool_num :: prim_type_nums)) ∧
    LENGTH type_identities = LENGTH tds ∧
    tenvT = alist_to_ns
      (MAP2 (fun ((tvs, tn, ctors) : List tvarN × mlstring × List (conN × List ast_t)) ti =>
        (tn, (tvs, Tapp (MAP Tvar tvs) ti))) tds type_identities) ∧
    check_ctor_tenv (nsAppend tenvT tenv.t) tds ∧
    type_sound_invariant st env cm tenvS (LIST_TO_SET type_identities) tenv →
    (let allocated : ctMap := FUPDATE_LIST FEMPTY
          (REVERSE (type_def_to_ctMap (nsAppend tenvT tenv.t) st.next_type_stamp tds type_identities))
     let ctMap' : ctMap := FUNION allocated cm
     let env' : sem_env v := { v := nsEmpty, c := build_tdefs st.next_type_stamp tds }
     let tenv' : type_env :=
       { v := nsEmpty, c := build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities, t := tenvT }
     weakCT ctMap' cm ∧
     SUBSET (DIFF (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap')) (FRANGE (o_f (Prod.snd ∘ Prod.snd) cm)))
       (LIST_TO_SET type_identities) ∧
     preserves_datatype_signatures (LIST_TO_SET type_identities) cm ctMap' ∧
     (∀ ti, MEM ti type_identities → datatype_signature ctMap' ti = datatype_signature allocated ti) ∧
     type_all_env ctMap' tenvS env' tenv' ∧
     type_sound_invariant { st with next_type_stamp := st.next_type_stamp + LENGTH tds }
       (extend_dec_env env' env) ctMap' tenvS EMPTY (extend_dec_tenv tenv' tenv)) := by
  intro ⟨hd, hprim, hl, ht, hcheck, hok, hgood, hcons, he, hs⟩
  let T := nsAppend tenvT tenv.t
  let entries := type_def_to_ctMap T st.next_type_stamp tds type_identities
  let a : ctMap := FUPDATE_LIST FEMPTY (REVERSE entries)
  let u := FUNION a cm
  have hin {k x} (h : FLOOKUP a k = some x) : ALOOKUP entries k = some x := by
    simpa only [a, Aux.FUPDATE_LIST_REVERSE, Aux.lookAlist] using h
  have bound {k} (h : FDOM a k) : ∃ n i p, k = TypeStamp n i p ∧
      st.next_type_stamp ≤ i ∧ i < st.next_type_stamp + LENGTH tds := by
    cases hh : a.look k with
    | none => simp [FDOM, hh] at h
    | some val => exact mem_type_def_to_ctMap _ _ _ _ _ _ ⟨Aux.alookupMember (hin hh), hl.symm⟩
  have absent {k} (hn : ¬FDOM a k) : a.look k = none := by
    cases hh : a.look k with
    | none => rfl
    | some z => exact (hn (by simp [FDOM, hh])).elim
  have dis : DISJOINT (FDOM a) (FDOM cm) := by
    apply Aux.disjointAt.mpr
    intro k ha hm
    obtain ⟨n,i,p,rfl,hlo,_⟩ := bound ha
    exact (Nat.not_lt_of_ge hlo) ((hcons.2 n i p).1 hm)
  have w : weakCT u cm := disjoint_env_weakCT _ _ dis
  have aid : SUBSET (FRANGE (o_f (Prod.snd ∘ Prod.snd) a)) (LIST_TO_SET type_identities) := by
    intro i hi
    obtain ⟨k,vs,ts,h⟩ := (Aux.projectedRange _ _).mp hi
    exact type_def_to_ctMap_mem _ _ _ _ _ _ ⟨hin h, hl.symm⟩
  have dr : SUBSET (DIFF (FRANGE (o_f (Prod.snd ∘ Prod.snd) u)) (FRANGE (o_f (Prod.snd ∘ Prod.snd) cm)))
      (LIST_TO_SET type_identities) := by
    intro i ⟨hi, hnot⟩
    obtain ⟨k,vs,ts,h⟩ := (Aux.projectedRange _ _).mp hi
    change (FUNION a cm).look k = _ at h
    cases hh : a.look k with
    | none =>
      rw [Aux.FUNION_look_none hh] at h
      exact (hnot ((Aux.projectedRange _ _).mpr ⟨_,_,_,h⟩)).elim
    | some val =>
      have eq := Aux.FUNION_look_some (g := cm) hh
      rw [eq] at h
      cases h
      exact aid i ((Aux.projectedRange _ _).mpr ⟨_,_,_,hh⟩)
  have hT : tenv_abbrev_ok tenvT := ht ▸ Aux.datatypeAbbrevs tds type_identities
  have hT' : tenv_abbrev_ok T := Aux.nsAll_nsAppend hT hok.2.2
  have hpa : DISJOINT (LIST_TO_SET type_identities) (LIST_TO_SET prim_type_nums) :=
    Aux.disjointAt.mpr (fun i hi hp => Aux.disjointAt.mp hprim i hi (.tail _ (.tail _ hp)))
  have hgood' : good_ctMap u := by
    have haok : ctMap_ok a := ctMap_ok_type_defs _ _ _ _ ⟨hd,hpa,hl.symm,hcheck,hT'⟩
    have hold {k val} (h : FLOOKUP cm k = some val) : FLOOKUP u k = some val :=
      weak_ctMap_lookup cm u _ _ _ ⟨w,h⟩
    have below {n i p} (hi : i < st.next_type_stamp) :
        FLOOKUP u (TypeStamp n i p) = FLOOKUP cm (TypeStamp n i p) := by
      apply Aux.FUNION_look_none
      apply absent
      intro hh
      obtain ⟨_,_,_,eq,hlo,_⟩ := bound hh
      cases eq; omega
    obtain ⟨hb1,hb2,hb3⟩ := hgood.2.1
    obtain ⟨hx1,hx2,hx3,hx4⟩ := hgood.2.2.1
    obtain ⟨hl1,hl2,hl3⟩ := hgood.2.2.2
    have dom {k x} (h : FLOOKUP cm k = some x) : FDOM cm k := by
      change cm.look k = _ at h; simp [FDOM, h]
    have hb := (hcons.2 _ _ _).1 (dom hb1)
    have hls := (hcons.2 _ _ _).1 (dom hl1)
    exact ⟨ctMap_ok_merge_imp a cm ⟨Aux.disjointAt.mpr (fun i hi => Aux.disjointAt.mp hcons.1 i (aid i hi)), haok, hgood.1⟩,
      ⟨hold hb1, hold hb2, fun n p hp => (below hb).trans (hb3 n p hp)⟩,
      ⟨hold hx1, hold hx2, hold hx3, hold hx4⟩,
      ⟨hold hl1, hold hl2, fun n p hp => (below hls).trans (hl3 n p hp)⟩⟩
  let env' : sem_env v := ⟨nsEmpty, build_tdefs st.next_type_stamp tds⟩
  let tenv' : type_env := {v := nsEmpty, c := build_ctor_tenv T tds type_identities, t := tenvT}
  have hnew : type_all_env u tenvS env' tenv' := by
    constructor
    · apply type_tenv_ctor_weakening a _ _ _ ⟨weakCT2 _ _, ?_⟩
      apply build_tdefs_build_tenv
      refine ⟨(Aux.PartB_EVERY_iff _ _).mpr ?_, hl.symm⟩
      rintro ⟨vs,n,ctors⟩ hm
      exact (check_dup_ctors_thm _ _ _).mp ((Aux.PartB_EVERY_iff _ _).mp (check_ctor_tenv_dups T tds hcheck) _ hm)
    · exact nsAll2_nsEmpty _
  refine ⟨w, dr, type_def_to_ctMap_preserves _ _ _ _ _ ⟨hl.symm,w⟩,
    fun i hi => type_def_to_ctMap_new_signature _ _ _ _ _ _ ⟨hcons.1,hi⟩, hnew, ?_, hgood', ?_,
    type_all_env_extend u tenvS env' env tenv' tenv ⟨hnew, type_all_env_weakening _ _ _ _ _ _ ⟨w,weakS_refl _,he⟩⟩,
    type_s_weakening _ _ _ _ ⟨hs,w⟩⟩
  · exact ⟨Aux.nsAll_nsAppend (nsAll_nsEmpty _) hok.1, Aux.nsAll_nsAppend (check_ctor_tenv_ok _ _ _
      ⟨hl.symm,hcheck,hT'⟩) hok.2.1, hT'⟩
  · refine ⟨Aux.disjointAt.mpr (fun _ h => h.elim), ?_⟩
    intro n i p
    constructor
    · intro hu
      by_cases ha : FDOM a (TypeStamp n i p)
      · obtain ⟨_,_,_,eq,_,hhi⟩ := bound ha; cases eq; exact hhi
      · change ((FUNION a cm).look (TypeStamp n i p)).isSome = true at hu
        have hm : FDOM cm (TypeStamp n i p) := by rwa [Aux.FUNION_look_none (absent ha)] at hu
        have := (hcons.2 n i p).1 hm
        change i < st.next_type_stamp + LENGTH tds
        omega
    · intro hu
      have ha : ¬FDOM a (ExnStamp i) := by
        intro h; obtain ⟨_,_,_,eq,_⟩ := bound h; contradiction
      apply (hcons.2 n i p).2
      change ((FUNION a cm).look (ExnStamp i)).isSome = true at hu
      rwa [Aux.FUNION_look_none (absent ha)] at hu

/- HOL4: Theorem datatype_allocation_type_sound_retarget:
  ALL_DISTINCT type_identities /\
  DISJOINT (set type_identities) (set (Tlist_num :: Tbool_num :: prim_type_nums)) /\
  LENGTH type_identities = LENGTH tds /\
  tenvT = alist_to_ns
    (MAP2 (\(tvs,tn,ctors) ti. (tn,(tvs,Tapp (MAP Tvar tvs) ti)))
      tds type_identities) /\
  check_ctor_tenv (nsAppend tenvT tenv.t) tds /\
  type_sound_invariant (st:'ffi semanticPrimitives$state) env ctMap tenvS {} tenv /\
  DISJOINT (set type_identities) (FRANGE ((SND o SND) o_f ctMap)) /\
  tenv_ok target_tenv /\
  target_tenv.c = nsAppend
    (build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities) tenv.c /\
  target_tenv.v = tenv.v
  ==>
  let allocated = FEMPTY |++ REVERSE
        (type_def_to_ctMap (nsAppend tenvT tenv.t) st.next_type_stamp tds type_identities);
      ctMap' = FUNION allocated ctMap;
      env' = <|v := nsEmpty; c := build_tdefs st.next_type_stamp tds|>;
      tenv' = <|v := nsEmpty;
        c := build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities; t := tenvT|>
  in
    weakCT ctMap' ctMap /\
    FRANGE ((SND o SND) o_f ctMap') DIFF FRANGE ((SND o SND) o_f ctMap)
      SUBSET set type_identities /\
    preserves_datatype_signatures (set type_identities) ctMap ctMap' /\
    (!ti. MEM ti type_identities ==>
      datatype_signature ctMap' ti = datatype_signature allocated ti) /\
    type_all_env ctMap' tenvS env' tenv' /\
    type_sound_invariant (st with next_type_stamp := st.next_type_stamp + LENGTH tds)
      (extend_dec_env env' env) ctMap' tenvS {} target_tenv -/
theorem datatype_allocation_type_sound_retarget {φ : Type} (type_identities : List type_ident)
    (tds : List (List tvarN × mlstring × List (conN × List ast_t)))
    (tenvT : «namespace» mlstring mlstring (List tvarN × t)) (tenv : type_env)
    (st : semanticPrimitives.state φ) (env : sem_env v) (cm : ctMap) (tenvS : tenv_store)
    (target_tenv : type_env) :
    ALL_DISTINCT type_identities ∧
    DISJOINT (LIST_TO_SET type_identities) (LIST_TO_SET (Tlist_num :: Tbool_num :: prim_type_nums)) ∧
    LENGTH type_identities = LENGTH tds ∧
    tenvT = alist_to_ns
      (MAP2 (fun ((tvs, tn, ctors) : List tvarN × mlstring × List (conN × List ast_t)) ti =>
        (tn, (tvs, Tapp (MAP Tvar tvs) ti))) tds type_identities) ∧
    check_ctor_tenv (nsAppend tenvT tenv.t) tds ∧
    type_sound_invariant st env cm tenvS EMPTY tenv ∧
    DISJOINT (LIST_TO_SET type_identities) (FRANGE (o_f (Prod.snd ∘ Prod.snd) cm)) ∧
    tenv_ok target_tenv ∧
    target_tenv.c = nsAppend (build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities) tenv.c ∧
    target_tenv.v = tenv.v →
    (let allocated : ctMap := FUPDATE_LIST FEMPTY
          (REVERSE (type_def_to_ctMap (nsAppend tenvT tenv.t) st.next_type_stamp tds type_identities))
     let ctMap' : ctMap := FUNION allocated cm
     let env' : sem_env v := { v := nsEmpty, c := build_tdefs st.next_type_stamp tds }
     let tenv' : type_env :=
       { v := nsEmpty, c := build_ctor_tenv (nsAppend tenvT tenv.t) tds type_identities, t := tenvT }
     weakCT ctMap' cm ∧
     SUBSET (DIFF (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap')) (FRANGE (o_f (Prod.snd ∘ Prod.snd) cm)))
       (LIST_TO_SET type_identities) ∧
     preserves_datatype_signatures (LIST_TO_SET type_identities) cm ctMap' ∧
     (∀ ti, MEM ti type_identities → datatype_signature ctMap' ti = datatype_signature allocated ti) ∧
     type_all_env ctMap' tenvS env' tenv' ∧
     type_sound_invariant { st with next_type_stamp := st.next_type_stamp + LENGTH tds }
       (extend_dec_env env' env) ctMap' tenvS EMPTY target_tenv) := by
  rintro ⟨hd, hp, hl, ht, hc, hi, hf, hok, hctor, hval⟩
  obtain ⟨hw, hr, hs, hsig, he, hinv⟩ :=
    datatype_allocation_type_sound type_identities tds tenvT tenv st env cm tenvS
      ⟨hd, hp, hl, ht, hc, type_sound_invariant_reserve _ _ _ _ _ _ ⟨hi, hf⟩⟩
  refine ⟨hw, hr, hs, hsig, he, type_sound_invariant_retarget _ _ _ _ _ _ _ ⟨hinv, hok, hctor, ?_⟩⟩
  rw [hval]
  change tenv.v = nsAppend nsEmpty tenv.v
  cases tenv.v <;> rfl

/- HOL4: Theorem type_all_env_module:
  type_all_env ctMap tenvS body_env body_tenv ==>
  type_all_env ctMap tenvS
    <|v := nsLift mn body_env.v; c := nsLift mn body_env.c|>
    (tenvLift mn body_tenv) -/
theorem type_all_env_module (cm : ctMap) (tenvS : tenv_store) (body_env : sem_env v)
    (body_tenv : type_env) (mn : mlstring) :
    type_all_env cm tenvS body_env body_tenv →
    type_all_env cm tenvS ({ v := nsLift mn body_env.v, c := nsLift mn body_env.c } : sem_env v)
      (tenvLift mn body_tenv) := by
  intro ⟨hc, hv⟩
  exact ⟨Aux.nsAll2_nsLift (fun _ _ _ _ h => h) hc, Aux.nsAll2_nsLift (fun _ _ _ _ h => h) hv⟩

section
variable {φ : Type}

def _root_.Aux.DeclState (st : state φ) (cm : ctMap) (S : tenv_store) : Prop :=
  good_ctMap cm ∧ consistent_ctMap st EMPTY cm ∧ type_s cm st.refs S

def _root_.Aux.DeclPost (st : state φ) (r : result (sem_env v) v) (cm : ctMap) (S : tenv_store)
    (outT : type_env) : Prop :=
  match r with
  | Rval e => Aux.DeclState st cm S ∧ type_all_env cm S e outT
  | Rerr (Rraise v) => Aux.DeclState st cm S ∧ type_v 0 cm S v Texn
  | Rerr (Rabort Rtype_error) => False
  | Rerr (Rabort _) => True

def _root_.Aux.DeclEffects (ids : set type_ident) (cm cm' : ctMap) (S S' : tenv_store) : Prop :=
  weakCT cm' cm ∧ preserves_datatype_signatures ids cm cm' ∧
  SUBSET (DIFF (FRANGE (o_f (Prod.snd ∘ Prod.snd) cm')) (FRANGE (o_f (Prod.snd ∘ Prod.snd) cm))) ids ∧
  store_type_extension S S'

def _root_.Aux.DeclOutcome (cm : ctMap) (S : tenv_store) (ids : set type_ident) (outT : type_env)
    (out : state φ × result (sem_env v) v) : Prop :=
  ∃ cm' S', Aux.DeclEffects ids cm cm' S S' ∧ Aux.DeclPost out.1 out.2 cm' S' outT

def _root_.Aux.DeclSound (st : state φ) (env : sem_env v) (ds : List dec) : Prop :=
  ∀ {cm S ids tenv outT}, type_ds False tenv ds ids outT → type_sound_invariant st env cm S ids tenv →
    Aux.DeclOutcome cm S ids outT (evaluate_decs st env ds)

theorem _root_.Aux.sameMapEffects {ids : set type_ident} {cm : ctMap} {S S' : tenv_store}
    (ext : store_type_extension S S') : Aux.DeclEffects ids cm cm S S' :=
  ⟨weakCT_refl _, fun _ _ => rfl, fun _ h => (h.2 h.1).elim, ext⟩

theorem _root_.Aux.initialDeclState {st : state φ} {env cm S ids tenv}
    (h : type_sound_invariant st env cm S ids tenv) : Aux.DeclState st cm S :=
  ⟨h.2.1, ⟨Aux.disjointAt.2 (fun _ h _ => h), h.2.2.1.2⟩, h.2.2.2.2⟩

theorem _root_.Aux.composeDeclEffects {ids js cm cm' cm'' S S' S''}
    (a : Aux.DeclEffects ids cm cm' S S') (b : Aux.DeclEffects js cm' cm'' S' S'') :
    Aux.DeclEffects (UNION ids js) cm cm'' S S'' := by
  refine ⟨weakCT_trans _ _ _ ⟨b.1, a.1⟩, preserves_datatype_signatures_trans _ _ _ _ _ ⟨a.2.1, b.2.1⟩,
    ?_, store_type_extension_trans _ _ _ ⟨a.2.2.2, b.2.2.2⟩⟩
  rintro i ⟨hi, hn⟩
  by_cases hm : FRANGE (o_f (Prod.snd ∘ Prod.snd) cm') i
  · exact Or.inl (a.2.2.1 _ ⟨hm, hn⟩)
  · exact Or.inr (b.2.2.1 _ ⟨hi, hm⟩)

theorem _root_.Aux.declEnvironment {e tenv cm cm' S S' ids}
    (h : type_all_env cm S e tenv) (he : Aux.DeclEffects ids cm cm' S S') : type_all_env cm' S' e tenv :=
  type_all_env_weakening _ _ _ _ _ _ ⟨he.1, store_type_extension_weakS _ _ he.2.2.2, h⟩

theorem _root_.Aux.extendInvariant {st st' : state φ} {env e cm cm' S S' ids tenv outT}
    (hi : type_sound_invariant st env cm S ids tenv) (ok : tenv_ok (extend_dec_tenv outT tenv))
    (he : Aux.DeclEffects ids cm cm' S S') (hc : Aux.DeclState st' cm' S') (h : type_all_env cm' S' e outT) :
    type_sound_invariant st' (extend_dec_env e env) cm' S' EMPTY (extend_dec_tenv outT tenv) :=
  ⟨ok, hc.1, hc.2.1, type_all_env_extend _ _ _ _ _ _ ⟨h, Aux.declEnvironment hi.2.2.2.1 he⟩, hc.2.2⟩

theorem _root_.Aux.sequentialDeclarations {st : state φ} {env : sem_env v} {ds1 ds2 : List dec}
    {cm S ids js tenv t1 t2} (i1 : Aux.DeclSound st env ds1)
    (i2 : ∀ st1 e1, evaluate_decs st env ds1 = (st1, Rval e1) → Aux.DeclSound st1 (extend_dec_env e1 env) ds2)
    (h1 : type_ds False tenv ds1 ids t1) (h2 : type_ds False (extend_dec_tenv t1 tenv) ds2 js t2)
    (hd : DISJOINT ids js) (hi : type_sound_invariant st env cm S (UNION ids js) tenv)
    (keep : Bool) :
    Aux.DeclOutcome cm S (UNION ids js) (if keep then extend_dec_tenv t2 t1 else t2)
      (match evaluate_decs st env ds1 with
       | (st1, Rerr er) => (st1, Rerr er)
       | (st1, Rval e1) =>
         let (st2, r) := evaluate_decs st1 (extend_dec_env e1 env) ds2
         (st2, if keep then combine_dec_result e1 r else r)) := by
  have hin := type_sound_invariant_union _ _ _ _ _ _ _ hi
  obtain ⟨m, S1, eff, post⟩ := i1 h1 hin
  cases eq1 : evaluate_decs st env ds1 with
  | mk st1 r =>
    rw [eq1] at post
    cases r with
    | Rerr er =>
      refine ⟨m, S1, ?_, ?_⟩
      · exact ⟨eff.1, fun i hn => eff.2.1 i (fun h => hn (Or.inl h)),
          fun i h => Or.inl (eff.2.2.1 i h), eff.2.2.2⟩
      · cases er with
        | Rraise v => exact post
        | Rabort a => cases a <;> exact post
    | Rval e1 =>
      obtain ⟨core, henv⟩ := post
      have okt := type_d_tenv_ok_helper.2 _ _ _ _ _ h1 hi.1
      have iv := Aux.extendInvariant hin (extend_dec_tenv_ok _ _ ⟨okt, hi.1⟩) eff core henv
      have hj : DISJOINT js (FRANGE (o_f (Prod.snd ∘ Prod.snd) m)) := by
        apply Aux.disjointAt.2
        intro i hj hm
        by_cases old : FRANGE (o_f (Prod.snd ∘ Prod.snd) cm) i
        · exact Aux.disjointAt.1 hi.2.2.1.1 i (.inr hj) old
        · exact Aux.disjointAt.1 hd i (eff.2.2.1 i ⟨hm, old⟩) hj
      obtain ⟨m2, S2, eff2, post2⟩ := (i2 st1 e1 eq1) h2 (type_sound_invariant_reserve _ _ _ _ _ _ ⟨iv, hj⟩)
      refine ⟨m2, S2, Aux.composeDeclEffects eff eff2, ?_⟩
      cases eq2 : evaluate_decs st1 (extend_dec_env e1 env) ds2 with
      | mk st2 r2 =>
        rw [eq2] at post2
        simp only [eq2]
        cases keep <;> cases r2 with
        | Rval e2 => first | exact post2 | exact ⟨post2.1, type_all_env_extend _ _ _ _ _ _ ⟨post2.2, Aux.declEnvironment henv eff2⟩⟩
        | Rerr er => cases er with
          | Rraise v => exact post2
          | Rabort a => cases a <;> exact post2

theorem _root_.Aux.bindingSchemes {cm S n} :
    ∀ {vs bs}, LIST_REL (fun (a : varN × v) (b : varN × t) => a.1 = b.1 ∧ type_v n cm S a.2 b.2) vs bs →
      LIST_REL (fun (a : varN × v) (b : varN × Nat × t) => a.1 = b.1 ∧ type_v b.2.1 cm S a.2 b.2.2)
        vs (tenv_add_tvs n bs)
  | [], [], _ => trivial
  | _::_, (_, _)::_, h => ⟨h.1, Aux.bindingSchemes h.2⟩
  | [], _::_, h | _::_, [], h => h.elim

theorem _root_.Aux.declareLet {st : state φ} {env cm S tenv locs p e n ty bs}
    (iv : type_sound_invariant st env cm S EMPTY tenv) (hd : ALL_DISTINCT (pat_bindings p))
    (hp : type_p n tenv p ty bs) (hx : type_e tenv (bind_tvar n .Empty) e ty)
    (hv : n ≠ 0 → is_value e) :
    Aux.DeclOutcome cm S EMPTY { v := alist_to_ns (tenv_add_tvs n bs), c := nsEmpty, t := nsEmpty }
      (evaluate_decs st env [Dlet locs p e]) := by
  have hcon := (type_e_con_check cm).1 _ _ _ _ hx _ iv.2.2.2.1.1
  rw [evaluate_decs_def.2.2.1, if_pos ⟨hd, hcon⟩]
  cases he : evaluate st env [e] with
  | mk st' r =>
    obtain ⟨S', hs', ext, ht, hn, res⟩ := (exp_type_sound cm).1 st env [e] r st' tenv .Empty [ty] n S
      ⟨he, iv.1, trivial, iv.2.1, rfl, iv.2.2.2.1, iv.2.2.2.2, fun hz => ⟨hv hz, trivial⟩, .cons hx .nil⟩
    have core : Aux.DeclState st' cm S' := by
      refine ⟨iv.2.1, ⟨iv.2.2.1.1, ?_⟩, hs'⟩
      simpa only [ht, hn] using iv.2.2.1.2
    refine ⟨cm, S', Aux.sameMapEffects ext, ?_⟩
    cases r with
    | Rerr er =>
      cases er with
      | Rraise x => exact ⟨core, res⟩
      | Rabort a => cases a <;> exact res
    | Rval vs =>
      have tv : LIST_REL (type_v n cm S') vs [ty] := res
      cases vs with
      | nil => exact tv.elim
      | cons x xs =>
        have hty := tv.1
        have hnil := Aux.nilRelated (Aux.LIST_REL_flip _ _ tv.2)
        subst xs
        obtain hno | ⟨ls, hm, hls⟩ := (pat_type_sound.1 env.c st'.refs p x [] tenv cm [] ty bs S' n
          ⟨iv.2.1.1, iv.2.2.2.1.1, hty, hp, hs', trivial⟩)
        · simp only [HD, hno]
          exact ⟨core, Aux.exceptionTyped iv.2.1.2.2.1.1⟩
        · simp only [HD, hm]
          refine ⟨core, nsAll2_nsEmpty _, nsAll2_alist_to_ns _ _ _ ?_⟩
          apply Aux.bindingSchemes
          simpa only [List.append_nil] using hls

theorem _root_.Aux.exnDecl {st : state φ} {env cm S tenv cn locs ts}
    (hi : type_sound_invariant st env cm S EMPTY tenv)
    (hf : EVERY (check_freevars_ast []) ts) (ht : EVERY (check_type_names tenv.t) ts) :
    Aux.DeclOutcome cm S EMPTY { v := nsEmpty, c := nsSing cn ([], MAP (type_name_subst tenv.t) ts, Texn_num), t := nsEmpty }
      (evaluate_decs st env [Dexn locs cn ts]) := by
  let fs := MAP (type_name_subst tenv.t) ts
  let key := ExnStamp st.next_exn_stamp
  let m : ctMap := FUPDATE cm (key, [], fs, Texn_num)
  have fresh : FLOOKUP cm key = none := by
    cases he : FLOOKUP cm key with
    | none => rfl
    | some z =>
      have hd : FDOM cm key := by change (FLOOKUP cm key).isSome; simp [he]
      exact (Nat.lt_irrefl _ ((hi.2.2.1.2 cn st.next_exn_stamp 0).2 hd)).elim
  have old {k z} (he : FLOOKUP cm k = some z) : FLOOKUP m k = some z := by
    have ne : k ≠ key := by rintro rfl; rw [fresh] at he; contradiction
    simpa [m, FLOOKUP, FUPDATE, ne] using he
  have atKey : FLOOKUP m key = some ([], fs, Texn_num) := by simp [m, FLOOKUP, FUPDATE]
  have other {k} (hn : k ≠ key) : FLOOKUP m k = FLOOKUP cm k := by simp [m, FLOOKUP, FUPDATE, hn]
  have ext : weakCT m cm := by
    intro k hk
    have ne : k ≠ key := by rintro rfl; change (FLOOKUP cm _).isSome at hk; simp [fresh] at hk
    have he := other ne
    change m.look k = cm.look k at he
    simpa only [FDOM, FAPPLY, he, true_and, hk] using And.intro hk (rfl : FAPPLY cm k = FAPPLY cm k)
  have hfix : ∀ cn i pos, FLOOKUP m (TypeStamp cn i pos) = FLOOKUP cm (TypeStamp cn i pos) :=
    fun _ _ _ => other (by simp [key])
  have good := hi.2.1
  have fields : EVERY (check_freevars 0 []) fs := by
    apply (Aux.PartB_EVERY_iff _ _).2
    intro ty hty
    obtain ⟨t, hm, rfl⟩ := List.mem_map.mp hty
    exact check_freevars_type_name_subst [] _ 0 _ ⟨hi.1.2.2, (Aux.PartB_EVERY_iff _ _).1 ht _ hm, (Aux.PartB_EVERY_iff _ _).1 hf _ hm⟩
  have hok : ctMap_ok m := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      by_cases hn : k = key
      · subst k
        simpa [FAPPLY, m, FUPDATE] using fields
      · have he := other hn
        change m.look k = cm.look k at he
        change (m.look k).isSome at hk
        rw [he] at hk
        have ho := good.1.1 k hk
        simpa only [FAPPLY, he] using ho
    · intro i ps us ti he
      by_cases hn : ExnStamp i = key
      · rw [hn, atKey] at he; cases he; exact ⟨rfl,rfl⟩
      · exact good.1.2.1 _ _ _ _ ((other hn).symm.trans he)
    · intro cn i pos ps us ti he
      exact good.1.2.2.1 _ _ _ _ _ _ ((hfix _ _ _).symm.trans he)
    · rintro k ps us ti k' qs vs ⟨h1,h2⟩
      by_cases hn : k = key
      · subst k; rw [atKey] at h1; cases h1
        cases k' with
        | ExnStamp _ => trivial
        | TypeStamp c i pos => exact (good.1.2.2.1 _ _ _ _ _ _ ((hfix _ _ _).symm.trans h2) (by decide)).elim
      · by_cases hn' : k' = key
        · subst k'; rw [atKey] at h2; cases h2
          cases k with
          | ExnStamp _ => trivial
          | TypeStamp c i pos => exact (good.1.2.2.1 _ _ _ _ _ _ ((hfix _ _ _).symm.trans h1) (by decide)).elim
        · exact good.1.2.2.2 _ _ _ _ _ _ _ ⟨(other hn).symm.trans h1, (other hn').symm.trans h2⟩
  have hg : good_ctMap m := by
    refine ⟨hok, ?_, ⟨old good.2.2.1.1, old good.2.2.1.2.1, old good.2.2.1.2.2.1, old good.2.2.1.2.2.2⟩, ?_⟩
    · simpa only [ctMap_has_bools, hfix] using good.2.1
    · simpa only [ctMap_has_lists, hfix] using good.2.2.2
  rw [evaluate_decs_def.2.2.2.2.2.2.2.1]
  refine ⟨m, S, ⟨ext, preserves_datatype_signatures_exn _ _ _ _, ?_, store_type_extension_refl _⟩,
    ⟨hg, ⟨Aux.disjointAt.2 (fun _ h _ => h), ?_⟩, type_s_weakening _ _ _ _ ⟨hi.2.2.2.2, ext⟩⟩,
    (nsAll2_nsSing _ _ _ _ _).2 ⟨rfl, atKey, by simp [fs, LENGTH, MAP]⟩, nsAll2_nsEmpty _⟩
  · rintro i ⟨hm, hn⟩
    obtain ⟨k,ps,us,hu⟩ := (Aux.projectedRange _ _).1 hm
    apply hn
    by_cases ne : k = key
    · rw [ne, atKey] at hu; cases hu
      exact (Aux.projectedRange _ _).2 ⟨bind_stamp, [], [], good.2.2.1.1⟩
    · exact (Aux.projectedRange _ _).2 ⟨k,ps,us,(other ne).symm.trans hu⟩
  · intro cn i pos
    constructor
    · have he := hfix cn i pos
      change m.look _ = cm.look _ at he
      exact fun h => (hi.2.2.1.2 cn i pos).1 (by simpa only [IN, FDOM, he] using h)
    · intro hd
      by_cases eq : i = st.next_exn_stamp
      · subst i; exact Nat.lt_succ_self _
      · have he := other (k := ExnStamp i) (by simpa [key] using eq)
        change m.look _ = cm.look _ at he
        exact Nat.lt_succ_of_lt ((hi.2.2.1.2 cn i pos).2 (by simpa only [IN, FDOM, he] using hd))

theorem _root_.Aux.declarationInduction (st : state φ) (env : sem_env v) (ds : List dec) :
    Aux.DeclSound st env ds := by
  refine evaluate_decs_ind (φ := φ) Aux.DeclSound ?_ st env ds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro st env cm S ids tenv outT hd hi
    cases hd
    rw [evaluate_decs_def.1]
    exact ⟨cm, S, Aux.sameMapEffects (store_type_extension_refl _), Aux.initialDeclState hi,
      nsAll2_nsEmpty _, nsAll2_nsEmpty _⟩
  · rintro st env d1 d2 ds ⟨tail, head⟩ cm S ids tenv outT hd hi
    cases hd with
    | cons h1 h2 dis =>
      have step := Aux.sequentialDeclarations head tail ((type_ds_sing _ _ _ _ _).2 h1) h2 dis hi true
      rw [evaluate_decs_def.2.1]
      cases e1 : evaluate_decs st env [d1] with
      | mk s1 r1 =>
        rw [e1] at step
        cases r1 with
        | Rerr e => exact step
        | Rval e =>
          cases er : evaluate_decs s1 (extend_dec_env e env) (d2::ds)
          simpa only [er, ↓reduceIte] using step
  · intro st env locs p e cm S ids tenv outT hd hi
    have ht := (type_ds_sing _ _ _ _ _).1 hd
    cases ht with
    | dlet_poly hv distinct hp hx extra => exact Aux.declareLet hi distinct hp hx (fun _ => hv)
    | dlet_mono extra distinct hp hx => exact Aux.declareLet (n := 0) hi distinct hp (by simpa [bind_tvar] using hx) (by simp)
  · intro st env locs funs cm S ids tenv outT hd hi
    have ht := (type_ds_sing _ _ _ _ _).1 hd
    cases ht with
    | dletrec hf extra =>
      have dis := type_funs_distinct _ _ _ _ hf
      have hc := (type_e_con_check cm).2.2 _ _ _ _ hf _ hi.2.2.2.1.1
      rw [evaluate_decs_def.2.2.2.1, if_pos ⟨dis, hc⟩]
      refine ⟨cm, S, Aux.sameMapEffects (store_type_extension_refl _), Aux.initialDeclState hi,
        nsAll2_nsEmpty _, ?_⟩
      have binds := type_recfun_env funs cm S _ tenv .Empty env _ ⟨hi.1, hi.2.2.2.1,
        trivial, rfl, hf, dis⟩
      change nsAll2 _ (build_rec_env funs env nsEmpty) (alist_to_ns _)
      rw [build_rec_env_nsBindList, ← nsAppend_to_nsBindList, (nsAppend_nsEmpty _).1]
      exact nsAll2_alist_to_ns _ _ _ binds
  · intro st env locs tds cm S ids tenv outT hd hi
    have ht := (type_ds_sing _ _ _ _ _).1 hd
    cases ht with
    | dtype dist dis check len eqT =>
      obtain ⟨weak,sub,sig,_,hAll,inv⟩ := datatype_allocation_type_sound _ _ _ _ _ _ _ _
        ⟨dist,dis,len,eqT,check,hi⟩
      rw [evaluate_decs_def.2.2.2.2.1, if_pos (check_ctor_tenv_dups _ _ check)]
      exact ⟨_, S, ⟨weak,sig,sub,store_type_extension_refl _⟩, Aux.initialDeclState inv, hAll⟩
  · intro st env locs tvs tn ty cm S ids tenv outT hd hi
    have ht := (type_ds_sing _ _ _ _ _).1 hd
    cases ht
    rw [evaluate_decs_def.2.2.2.2.2.1]
    exact ⟨cm, S, Aux.sameMapEffects (store_type_extension_refl _), Aux.initialDeclState hi,
      nsAll2_nsEmpty _, nsAll2_nsEmpty _⟩
  · intro st env name cm S ids tenv outT hd hi
    have ht := (type_ds_sing _ _ _ _ _).1 hd
    cases ht
  · intro st env locs cn ts cm S ids tenv outT hd hi
    have ht := (type_ds_sing _ _ _ _ _).1 hd
    cases ht with
    | dexn hf ht => exact Aux.exnDecl hi hf ht
  · intro st env locs path cm S ids tenv outT hd hi
    have ht := (type_ds_sing _ _ _ _ _).1 hd
    cases ht with
    | dopen ho =>
      obtain ⟨e, he, hAll, _⟩ := dopen_type_sound_invariant _ _ _ _ _ _ _ ⟨hi, ho⟩
      rw [evaluate_decs_def.2.2.2.2.2.2.2.2.1, he]
      exact ⟨cm, S, Aux.sameMapEffects (store_type_extension_refl _), Aux.initialDeclState hi, hAll⟩
  · intro st env mn ds ih cm S ids tenv outT hd hi
    have ht := (type_ds_sing _ _ _ _ _).1 hd
    cases ht with
    | dmod body =>
      obtain ⟨m, S', eff, post⟩ := ih body hi
      rw [evaluate_decs_def.2.2.2.2.2.2.2.2.2.1]
      cases he : evaluate_decs st env ds with
      | mk st' r =>
        rw [he] at post
        refine ⟨m, S', eff, ?_⟩
        cases r with
        | Rval e => exact ⟨post.1, type_all_env_module _ _ _ _ _ post.2⟩
        | Rerr e => cases e with
          | Rraise _ => exact post
          | Rabort a => cases a <;> exact post
  · rintro st env lds ds ⟨tail, head⟩ cm S ids tenv outT hd hi
    have ht := (type_ds_sing _ _ _ _ _).1 hd
    cases ht with
    | dlocal h1 h2 dis =>
      have step := Aux.sequentialDeclarations head tail h1 h2 dis hi false
      rw [evaluate_decs_def.2.2.2.2.2.2.2.2.2.2]
      cases e1 : evaluate_decs st env lds with
      | mk s1 r1 =>
        rw [e1] at step
        cases r1 with
        | Rerr e => exact step
        | Rval e =>
          cases er : evaluate_decs s1 (extend_dec_env e env) ds
          simpa only [er, Bool.false_eq_true, if_false] using step

end

/- HOL4: Theorem decs_type_sound_no_check:
  ∀(st:'ffi semanticPrimitives$state) env ds st' r ctMap tenvS tenv tids tenv'.
   evaluate_decs st env ds = (st',r) ∧
   type_ds F tenv ds tids tenv' ∧
   type_sound_invariant st env ctMap tenvS tids tenv
   ⇒
   ∃ctMap' tenvS'.
     weakCT ctMap' ctMap ∧
     preserves_datatype_signatures tids ctMap ctMap' ∧
     FRANGE ((SND o SND) o_f ctMap') DIFF FRANGE ((SND o SND) o_f ctMap) ⊆ tids ∧
     store_type_extension tenvS tenvS' ∧
     case r of
     | Rval env' =>
       type_all_env ctMap' tenvS' env' tenv' ∧
       type_sound_invariant st' (extend_dec_env env' env)
         ctMap' tenvS' {} (extend_dec_tenv tenv' tenv)
     | Rerr (Rraise err_v) =>
       type_v 0 ctMap' tenvS' err_v Texn ∧
       type_sound_invariant st' env ctMap' tenvS' {} tenv
     | Rerr (Rabort Rtype_error) => F
     | Rerr (Rabort Rtimeout_error) => T
     | Rerr (Rabort(Rffi_error _)) => T -/
theorem decs_type_sound_no_check {φ : Type} :
    ∀ (st : semanticPrimitives.state φ) (env : sem_env v) (ds : List dec)
      (st' : semanticPrimitives.state φ) (r : result (sem_env v) v) (cm : ctMap) (tenvS : tenv_store)
      (tenv : type_env) (tids : set type_ident) (tenv' : type_env),
      evaluate_decs st env ds = (st', r) ∧
      type_ds False tenv ds tids tenv' ∧
      type_sound_invariant st env cm tenvS tids tenv →
      ∃ (ctMap' : ctMap) (tenvS' : tenv_store),
        weakCT ctMap' cm ∧
        preserves_datatype_signatures tids cm ctMap' ∧
        SUBSET (DIFF (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap')) (FRANGE (o_f (Prod.snd ∘ Prod.snd) cm)))
          tids ∧
        store_type_extension tenvS tenvS' ∧
        (match r with
         | Rval env' =>
           type_all_env ctMap' tenvS' env' tenv' ∧
           type_sound_invariant st' (extend_dec_env env' env) ctMap' tenvS' EMPTY
             (extend_dec_tenv tenv' tenv)
         | Rerr (Rraise err_v) =>
           type_v 0 ctMap' tenvS' err_v Texn ∧ type_sound_invariant st' env ctMap' tenvS' EMPTY tenv
         | Rerr (Rabort Rtype_error) => False
         | Rerr (Rabort Rtimeout_error) => True
         | Rerr (Rabort (Rffi_error _)) => True) := by
  rintro st env ds st' r cm S tenv ids outT ⟨he, hd, hi⟩
  obtain ⟨m, S', eff, post⟩ := Aux.declarationInduction st env ds hd hi
  rw [he] at post
  refine ⟨m, S', eff.1, eff.2.1, eff.2.2.1, eff.2.2.2, ?_⟩
  cases r with
  | Rval e =>
    have ok := extend_dec_tenv_ok _ _ ⟨type_d_tenv_ok_helper.2 _ _ _ _ _ hd hi.1, hi.1⟩
    exact ⟨post.2, Aux.extendInvariant hi ok eff post.1 post.2⟩
  | Rerr er =>
    cases er with
    | Rraise x =>
      obtain ⟨core, hx⟩ := post
      exact ⟨hx, hi.1, core.1, core.2.1, Aux.declEnvironment hi.2.2.2.1 eff, core.2.2⟩
    | Rabort a => cases a <;> exact post

/- HOL4: Theorem decs_type_sound:
  ∀(st:'ffi semanticPrimitives$state) env ds extra_checks st' r ctMap tenvS tenv tids tenv'.
   evaluate_decs st env ds = (st',r) ∧
   type_ds extra_checks tenv ds tids tenv' ∧
   type_sound_invariant st env ctMap tenvS tids tenv
   ⇒
   ∃ctMap' tenvS'.
     weakCT ctMap' ctMap ∧
     preserves_datatype_signatures tids ctMap ctMap' ∧
     FRANGE ((SND o SND) o_f ctMap') DIFF FRANGE ((SND o SND) o_f ctMap) ⊆ tids ∧
     store_type_extension tenvS tenvS' ∧
     case r of
     | Rval env' =>
       type_all_env ctMap' tenvS' env' tenv' ∧
       type_sound_invariant st' (extend_dec_env env' env)
         ctMap' tenvS' {} (extend_dec_tenv tenv' tenv)
     | Rerr (Rraise err_v) =>
       type_v 0 ctMap' tenvS' err_v Texn ∧
       type_sound_invariant st' env ctMap' tenvS' {} tenv
     | Rerr (Rabort Rtype_error) => F
     | Rerr (Rabort (Rffi_error _)) => T
     | Rerr (Rabort Rtimeout_error) => T -/
theorem decs_type_sound {φ : Type} :
    ∀ (st : semanticPrimitives.state φ) (env : sem_env v) (ds : List dec) (extra_checks : Prop)
      (st' : semanticPrimitives.state φ) (r : result (sem_env v) v) (cm : ctMap) (tenvS : tenv_store)
      (tenv : type_env) (tids : set type_ident) (tenv' : type_env),
      evaluate_decs st env ds = (st', r) ∧
      type_ds extra_checks tenv ds tids tenv' ∧
      type_sound_invariant st env cm tenvS tids tenv →
      ∃ (ctMap' : ctMap) (tenvS' : tenv_store),
        weakCT ctMap' cm ∧
        preserves_datatype_signatures tids cm ctMap' ∧
        SUBSET (DIFF (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap')) (FRANGE (o_f (Prod.snd ∘ Prod.snd) cm)))
          tids ∧
        store_type_extension tenvS tenvS' ∧
        (match r with
         | Rval env' =>
           type_all_env ctMap' tenvS' env' tenv' ∧
           type_sound_invariant st' (extend_dec_env env' env) ctMap' tenvS' EMPTY
             (extend_dec_tenv tenv' tenv)
         | Rerr (Rraise err_v) =>
           type_v 0 ctMap' tenvS' err_v Texn ∧ type_sound_invariant st' env ctMap' tenvS' EMPTY tenv
         | Rerr (Rabort Rtype_error) => False
         | Rerr (Rabort (Rffi_error _)) => True
         | Rerr (Rabort Rtimeout_error) => True) := by
  intro st env ds checks st' r cm tenvS tenv tids tenv' ⟨hev, hty, hi⟩
  obtain ⟨cm', s', hw, hp, hf, hs, hr⟩ := decs_type_sound_no_check st env ds st' r cm tenvS tenv tids tenv'
    ⟨hev, typeSysProps.type_d_check_uniq.2 _ _ _ _ _ hty, hi⟩
  refine ⟨cm', s', hw, hp, hf, hs, ?_⟩
  split <;> exact hr

/- HOL4: Theorem semantics_type_sound:
  ∀(st:'ffi semanticPrimitives$state) env tops r checks ctMap tenvS tenv new_tenv tids.
   semantics_prog st env tops r ∧
   type_ds checks tenv tops tids new_tenv ∧
   type_sound_invariant st env ctMap tenvS tids tenv ⇒
   r ≠ Fail -/
theorem semantics_type_sound {φ : Type} :
    ∀ (st : semanticPrimitives.state φ) (env : sem_env v) (tops : List dec) (r : behaviour)
      (checks : Prop) (cm : ctMap) (tenvS : tenv_store) (tenv : type_env) (new_tenv : type_env)
      (tids : set type_ident),
      semantics.semantics_prog st env tops r ∧
      type_ds checks tenv tops tids new_tenv ∧
      type_sound_invariant st env cm tenvS tids tenv →
      r ≠ Fail := by
  rintro st env tops r checks cm tenvS tenv new_tenv tids ⟨⟨po, eo, h⟩, hty, hi⟩ rfl
  obtain ⟨k, hk⟩ := h
  let s := { st with ptr_eq_oracle := po, eval_oracle := eo, clock := k }
  cases hh : evaluate_decs s env tops with
  | mk s' r =>
    change (match evaluate_decs s env tops with | (u, v) => (u.ffi, v)).2 = _ at hk
    rw [hh] at hk
    change r = _ at hk
    subst r
    obtain ⟨_, _, _, _, _, _, hf⟩ := decs_type_sound s env tops checks s' _ cm tenvS tenv tids new_tenv
      ⟨hh, hty, hi⟩
    exact hf

end

end typeSound

end
