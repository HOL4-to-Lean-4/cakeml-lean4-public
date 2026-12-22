/-
  Translation of CakeML `semantics/proofs/typeSysPropsScript.sml` (milestone 1).
  Everything of HOL4 theory `typeSysProps` is in namespace `typeSysProps`.
  Ancestors: ast namespace typeSystem typeSoundInvariants namespaceProps
  semanticPrimitivesProps[qualified].
  Variables named `t` in HOL4 are renamed (`ty`) because of the type `typeSystem.t`.
-/
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace typeSysProps
open HOL mlstring ast «namespace» semanticPrimitives typeSystem typeSoundInvariants

theorem _root_.Aux.PD_t_ind {P : t → Prop} (h1 : ∀ tv, P (Tvar tv))
    (h2 : ∀ ts tn, (∀ x, x ∈ ts → P x) → P (Tapp ts tn)) (h3 : ∀ n, P (Tvar_db n)) : ∀ ty, P ty
  | Tvar tv => h1 tv
  | Tapp ts tn => h2 ts tn (fun x _ => Aux.PD_t_ind h1 h2 h3 x)
  | Tvar_db n => h3 n
termination_by ty => sizeOf ty
decreasing_by hol_decr

theorem _root_.Aux.PD_ast_t_ind {P : ast_t → Prop} (h1 : ∀ tv, P (Atvar tv))
    (h2 : ∀ t1 t2, P t1 → P t2 → P (Atfun t1 t2))
    (h3 : ∀ ts, (∀ x, x ∈ ts → P x) → P (Attup ts))
    (h4 : ∀ ts tc, (∀ x, x ∈ ts → P x) → P (Atapp ts tc)) : ∀ ty, P ty
  | Atvar tv => h1 tv
  | Atfun t1 t2 => h2 t1 t2 (Aux.PD_ast_t_ind h1 h2 h3 h4 t1) (Aux.PD_ast_t_ind h1 h2 h3 h4 t2)
  | Attup ts => h3 ts (fun x _ => Aux.PD_ast_t_ind h1 h2 h3 h4 x)
  | Atapp ts tc => h4 ts tc (fun x _ => Aux.PD_ast_t_ind h1 h2 h3 h4 x)
termination_by ty => sizeOf ty
decreasing_by all_goals hol_decr

theorem _root_.Aux.PD_EVERY_iff {α : Type} (P : α → Prop) (l : List α) :
    EVERY P l ↔ ∀ x, x ∈ l → P x := by
  induction l with
  | nil => simp [EVERY]
  | cons h t ih => simp [EVERY, ih]

theorem _root_.Aux.PD_map_congr_id {α : Type} {f : α → α} :
    ∀ {l : List α}, (∀ x, x ∈ l → f x = x) → l.map f = l
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons]
    rw [h a (by simp), Aux.PD_map_congr_id (fun x hx => h x (by simp [hx]))]

theorem _root_.Aux.PD_map_congr {α β : Type} {f g : α → β} :
    ∀ {l : List α}, (∀ x, x ∈ l → f x = g x) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons]
    rw [h a (by simp), Aux.PD_map_congr (fun x hx => h x (by simp [hx]))]

theorem _root_.Aux.PD_EL_mem {α : Type} [Nonempty α] {n : Nat} {l : List α} (h : n < l.length) :
    EL n l ∈ l := by
  rw [Aux.PD_EL_eq n l h]; exact List.getElem_mem h

theorem _root_.Aux.PD_EL_map {α β : Type} [Nonempty α] [Nonempty β] (f : α → β) {n : Nat} {l : List α}
    (h : n < l.length) : EL n (l.map f) = f (EL n l) := by
  rw [Aux.PD_EL_eq n (l.map f) (by simpa using h), Aux.PD_EL_eq n l h, List.getElem_map]

theorem _root_.Aux.PD_ALOOKUP_append {α β : Type} :
    ∀ (l1 l2 : List (α × β)) (k : α),
      ALOOKUP (l1 ++ l2) k = (match ALOOKUP l1 k with | some y => some y | none => ALOOKUP l2 k)
  | [], l2, k => rfl
  | (x, y) :: l1, l2, k => by
    simp only [List.cons_append, ALOOKUP]
    by_cases h : x = k
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; exact Aux.PD_ALOOKUP_append l1 l2 k

theorem _root_.Aux.PD_nsLookup_nsAppend_some {m n w : Type} (e1 e2 : «namespace» m n w) (i : id m n)
    (x : w) (h : nsLookup (nsAppend e1 e2) i = some x) :
    nsLookup e1 i = some x ∨ nsLookup e2 i = some x := by
  cases e1 with
  | Bind v1 m1 =>
    cases e2 with
    | Bind v2 m2 =>
      cases i with
      | Short k =>
        simp only [nsAppend, nsLookup, Aux.PD_ALOOKUP_append] at h ⊢
        cases h1 : ALOOKUP v1 k with
        | none => rw [h1] at h; exact Or.inr h
        | some y => rw [h1] at h; exact Or.inl h
      | Long mn i' =>
        simp only [nsAppend, nsLookup, Aux.PD_ALOOKUP_append] at h ⊢
        cases h1 : ALOOKUP m1 mn with
        | none => rw [h1] at h; exact Or.inr h
        | some y => rw [h1] at h; exact Or.inl h

theorem _root_.Aux.PD_nsAll_nsAppend {m n w : Type} {P : id m n → w → Prop} {e1 e2 : «namespace» m n w}
    (h1 : nsAll P e1) (h2 : nsAll P e2) : nsAll P (nsAppend e1 e2) := by
  intro i x hx
  rcases Aux.PD_nsLookup_nsAppend_some e1 e2 i x hx with h | h
  · exact h1 i x h
  · exact h2 i x h

theorem _root_.Aux.PD_nsLookup_nsEmpty {m n w : Type} (i : id m n) :
    nsLookup (nsEmpty : «namespace» m n w) i = none := by
  cases i <;> rfl

theorem _root_.Aux.PD_nsAppend_assoc {m n w : Type} (a b c : «namespace» m n w) :
    nsAppend a (nsAppend b c) = nsAppend (nsAppend a b) c := by
  cases a; cases b; cases c; simp [nsAppend, List.append_assoc]

theorem _root_.Aux.PD_nsLookupMod_some {m n w : Type} :
    ∀ (path : List m) (env e' : «namespace» m n w), nsLookupMod env path = some e' →
      ∀ i x, nsLookup e' i = some x → ∃ i', nsLookup env i' = some x
  | [], env, e', h, i, x, hx => by
    simp only [nsLookupMod, Option.some.injEq] at h; subst h; exact ⟨i, hx⟩
  | mn :: path, «namespace».Bind v1 m1, e', h, i, x, hx => by
    simp only [nsLookupMod] at h
    cases h1 : ALOOKUP m1 mn with
    | none => rw [h1] at h; simp at h
    | some env1 =>
      rw [h1] at h
      obtain ⟨i', hi'⟩ := Aux.PD_nsLookupMod_some path env1 e' h i x hx
      refine ⟨Long mn i', ?_⟩
      simp only [nsLookup, h1]
      exact hi'

theorem _root_.Aux.PD_nsAll_nsOpen {m n w : Type} {P : id m n → w → Prop} {env e' : «namespace» m n w}
    (hP : ∀ i i' x, P i x → P i' x) (path : List m)
    (h1 : nsAll P env) (h2 : nsOpen path env = some e') : nsAll P e' := by
  intro i x hx
  unfold nsOpen at h2
  by_cases hn : NULL path
  · rw [if_pos hn] at h2; simp at h2
  · rw [if_neg hn] at h2
    obtain ⟨i', hi'⟩ := Aux.PD_nsLookupMod_some path env e' h2 i x hx
    exact hP i' i x (h1 i' x hi')

theorem _root_.Aux.PD_num_tvs_tveMask (hidden : varN → Prop) :
    ∀ (e : tenv_val_exp), num_tvs (tveMask hidden e) = num_tvs e
  | .Empty => rfl
  | Bind_tvar k e => by simp only [tveMask, num_tvs, Aux.PD_num_tvs_tveMask hidden e]
  | Bind_name n k ty e => by
    simp only [tveMask]
    by_cases h : hidden n
    · rw [if_pos h, Aux.PD_num_tvs_tveMask hidden e]; rfl
    · rw [if_neg h]; simp only [num_tvs, Aux.PD_num_tvs_tveMask hidden e]

theorem _root_.Aux.PD_nsLookup_nsBind_short {m n w : Type} (x : n) (p : w) (e : «namespace» m n w)
    (k : n) : nsLookup (nsBind x p e) (Short k) = if x = k then some p else nsLookup e (Short k) := by
  cases e; rfl

theorem _root_.Aux.PD_nsLookup_nsBind_long {m n w : Type} (x : n) (p : w) (e : «namespace» m n w)
    (mn : m) (i : id m n) : nsLookup (nsBind x p e) (Long mn i) = nsLookup e (Long mn i) := by
  cases e; rfl

theorem _root_.Aux.PD_fmap_ext {α β : Type} {f g : fmap α β} (h : ∀ k, FLOOKUP f k = FLOOKUP g k) :
    f = g := by
  cases f with
  | mk lf hf =>
    cases g with
    | mk lg hg =>
      have : lf = lg := funext h
      subst this; rfl

theorem _root_.Aux.PD_FUPDATE_LIST_FLOOKUP {α β : Type} :
    ∀ (l : List (α × β)) (f : fmap α β) (k : α),
      FLOOKUP (FUPDATE_LIST f l) k =
        (match FLOOKUP (FUPDATE_LIST FEMPTY l) k with | some y => some y | none => FLOOKUP f k)
  | [], f, k => rfl
  | p :: l, f, k => by
    have e1 : FUPDATE_LIST f (p :: l) = FUPDATE_LIST (FUPDATE f p) l := rfl
    have e2 : FUPDATE_LIST FEMPTY (p :: l) = FUPDATE_LIST (FUPDATE FEMPTY p) l := rfl
    rw [e1, e2, Aux.PD_FUPDATE_LIST_FLOOKUP l (FUPDATE f p) k,
      Aux.PD_FUPDATE_LIST_FLOOKUP l (FUPDATE FEMPTY p) k]
    cases FLOOKUP (FUPDATE_LIST FEMPTY l) k with
    | some y => rfl
    | none =>
      simp only [Aux.PD_FUPDATE_FLOOKUP]
      by_cases h : k = p.1
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]; rfl

theorem _root_.Aux.PD_alist_cons {α β : Type} (k : α) (x : β) (l : List (α × β)) (a : α) :
    FLOOKUP (alist_to_fmap ((k, x) :: l)) a = if a = k then some x else FLOOKUP (alist_to_fmap l) a := rfl

theorem _root_.Aux.PD_alist_zip_map {β : Type} (f : t → β) :
    ∀ (tvs : List mlstring) (ts : List t) (a : mlstring),
      FLOOKUP (alist_to_fmap (ZIP (tvs, ts.map f))) a = (FLOOKUP (alist_to_fmap (ZIP (tvs, ts))) a).map f
  | [], _, a => by simp [ZIP, alist_to_fmap, FLOOKUP, FEMPTY]
  | _ :: _, [], a => by simp [ZIP, alist_to_fmap, FLOOKUP, FEMPTY]
  | k :: tvs, x :: ts, a => by
    simp only [List.map_cons, ZIP, Aux.PD_alist_cons]
    by_cases h : a = k
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; exact Aux.PD_alist_zip_map f tvs ts a

theorem _root_.Aux.PD_alist_zip_some :
    ∀ (tvs : List mlstring) (ts : List t) (a : mlstring) (y : t),
      FLOOKUP (alist_to_fmap (ZIP (tvs, ts))) a = some y → y ∈ ts
  | [], _, a, y, h => by simp [ZIP, alist_to_fmap, FLOOKUP, FEMPTY] at h
  | _ :: _, [], a, y, h => by simp [ZIP, alist_to_fmap, FLOOKUP, FEMPTY] at h
  | k :: tvs, x :: ts, a, y, h => by
    simp only [ZIP, Aux.PD_alist_cons] at h
    by_cases hk : a = k
    · rw [if_pos hk] at h; cases h; simp
    · rw [if_neg hk] at h; exact List.mem_cons_of_mem _ (Aux.PD_alist_zip_some tvs ts a y h)

theorem _root_.Aux.PD_alist_zip_mem :
    ∀ (tvs : List mlstring) (ts : List t) (a : mlstring),
      tvs.length = ts.length → a ∈ tvs → ∃ y, FLOOKUP (alist_to_fmap (ZIP (tvs, ts))) a = some y
  | [], _, a, _, h => by simp at h
  | _ :: _, [], a, hl, _ => by simp at hl
  | k :: tvs, x :: ts, a, hl, h => by
    simp only [ZIP, Aux.PD_alist_cons]
    by_cases hk : a = k
    · rw [if_pos hk]; exact ⟨x, rfl⟩
    · rw [if_neg hk]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have : a ∈ tvs := by simpa [hk] using h
      exact Aux.PD_alist_zip_mem tvs ts a hl this

theorem _root_.Aux.PD_DISJOINT_iff {α : Type} (s r : set α) :
    DISJOINT s r ↔ ∀ x, s x → r x → False := by
  unfold DISJOINT
  constructor
  · intro h x hs hr
    have h2 : INTER s r x = EMPTY x := congrFun h x
    exact (cast h2 ⟨hs, hr⟩ : EMPTY x)
  · intro h
    funext x
    apply propext
    exact ⟨fun ⟨hs, hr⟩ => h x hs hr, fun hf => False.elim hf⟩

theorem _root_.Aux.PD_DISJOINT_EMPTY {α : Type} (r : set α) : DISJOINT EMPTY r :=
  (Aux.PD_DISJOINT_iff _ _).2 (fun _ hs _ => hs)

theorem _root_.Aux.PD_DISJOINT_UNION {α : Type} {s1 s2 r : set α}
    (h1 : DISJOINT s1 r) (h2 : DISJOINT s2 r) : DISJOINT (UNION s1 s2) r := by
  rw [Aux.PD_DISJOINT_iff] at h1 h2 ⊢
  intro x hs hr
  cases hs with
  | inl h => exact h1 x h hr
  | inr h => exact h2 x h hr

theorem _root_.Aux.PD_tids_d {b : Prop} {tenv : type_env} {d : dec}
    {tids : set type_ident} {tenv' : type_env} (h : type_d b tenv d tids tenv') :
    DISJOINT tids (LIST_TO_SET (Tlist_num :: Tbool_num :: prim_type_nums)) := by
  refine @type_d.rec b
    (fun _ _ tids _ _ => DISJOINT tids (LIST_TO_SET (Tlist_num :: Tbool_num :: prim_type_nums)))
    (fun _ _ tids _ _ => DISJOINT tids (LIST_TO_SET (Tlist_num :: Tbool_num :: prim_type_nums)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ tenv d tids tenv' h
  · intro _ _ _ _ _ _ _ _ _ _ _ _; exact Aux.PD_DISJOINT_EMPTY _
  · intro _ _ _ _ _ _ _ _ _ _; exact Aux.PD_DISJOINT_EMPTY _
  · intro _ _ _ _ _ _ _; exact Aux.PD_DISJOINT_EMPTY _
  · intro _ _ _ _ _ _ b _ _ _; exact b
  · intro _ _ _ _ _ _ _ _; exact Aux.PD_DISJOINT_EMPTY _
  · intro _ _ _ _ _ _; exact Aux.PD_DISJOINT_EMPTY _
  · intro _ _ _ _ _; exact Aux.PD_DISJOINT_EMPTY _
  · intro _ _ _ _ _ _ ih; exact ih
  · intro _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact Aux.PD_DISJOINT_UNION ih1 ih2
  · intro _; exact Aux.PD_DISJOINT_EMPTY _
  · intro _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact Aux.PD_DISJOINT_UNION ih1 ih2

/- HOL4: Theorem type_d_tids_disjoint:
  (!b tenv d tids tenv'.
   type_d b tenv d tids tenv' ==>
     DISJOINT tids (set (Tlist_num::Tbool_num::prim_type_nums))) /\
  (!b tenv ds tids tenv'.
   type_ds b tenv ds tids tenv' ==>
     DISJOINT tids (set (Tlist_num::Tbool_num::prim_type_nums))) -/
theorem type_d_tids_disjoint :
    (∀ (b : Prop) (tenv : type_env) (d : dec) (tids : set type_ident) (tenv' : type_env),
      type_d b tenv d tids tenv' →
        DISJOINT tids (LIST_TO_SET (Tlist_num :: Tbool_num :: prim_type_nums))) ∧
    (∀ (b : Prop) (tenv : type_env) (ds : List dec) (tids : set type_ident) (tenv' : type_env),
      type_ds b tenv ds tids tenv' →
        DISJOINT tids (LIST_TO_SET (Tlist_num :: Tbool_num :: prim_type_nums))) := by
  refine ⟨fun _ _ _ _ _ h => Aux.PD_tids_d h, ?_⟩
  intro b tenv ds
  induction ds generalizing tenv with
  | nil => intro tids tenv' h; cases h; exact Aux.PD_DISJOINT_EMPTY _
  | cons d ds ih =>
    intro tids tenv' h
    cases h with
    | cons h1 h2 _ => exact Aux.PD_DISJOINT_UNION (Aux.PD_tids_d h1) (ih _ _ _ h2)

/- HOL4: Theorem unchanged_tenv[simp]:
  !(tenv : type_env).
  <| v := tenv.v; c := tenv.c; t := tenv.t |> = tenv -/
theorem unchanged_tenv :
    ∀ (tenv : type_env), ({ v := tenv.v, c := tenv.c, t := tenv.t } : type_env) = tenv := by
  intro tenv; rfl

/- HOL4: Theorem extend_dec_tenv_assoc[simp]:
   !tenv1 tenv2 tenv3.
    extend_dec_tenv tenv1 (extend_dec_tenv tenv2 tenv3)
    =
    extend_dec_tenv (extend_dec_tenv tenv1 tenv2) tenv3 -/
theorem extend_dec_tenv_assoc :
    ∀ (tenv1 tenv2 tenv3 : type_env),
      extend_dec_tenv tenv1 (extend_dec_tenv tenv2 tenv3) =
        extend_dec_tenv (extend_dec_tenv tenv1 tenv2) tenv3 := by
  intro tenv1 tenv2 tenv3
  simp only [extend_dec_tenv, Aux.PD_nsAppend_assoc]

/- HOL4: Theorem tenv_val_ok_nsEmpty[simp]:
   tenv_val_ok nsEmpty -/
theorem tenv_val_ok_nsEmpty {α β : Type} :
    tenv_val_ok (nsEmpty : «namespace» α β (Nat × t)) := by
  intro i x h; rw [Aux.PD_nsLookup_nsEmpty] at h; cases h

/- HOL4: Theorem tenv_ctor_ok_nsEmpty[simp]:
   tenv_ctor_ok nsEmpty -/
theorem tenv_ctor_ok_nsEmpty {α β γ : Type} :
    tenv_ctor_ok (nsEmpty : «namespace» α β (List mlstring × List t × γ)) := by
  intro i x h; rw [Aux.PD_nsLookup_nsEmpty] at h; cases h

/- HOL4: Theorem tenv_abbrev_ok_nsEmpty[simp]:
   tenv_abbrev_ok nsEmpty -/
theorem tenv_abbrev_ok_nsEmpty {α β : Type} :
    tenv_abbrev_ok (nsEmpty : «namespace» α β (List mlstring × t)) := by
  intro i x h; rw [Aux.PD_nsLookup_nsEmpty] at h; cases h

/- HOL4: Theorem tenv_ok_empty[simp]:
   tenv_ok <| v := nsEmpty; c := nsEmpty; t := nsEmpty |> -/
theorem tenv_ok_empty : tenv_ok { v := nsEmpty, c := nsEmpty, t := nsEmpty } := by
  exact ⟨tenv_val_ok_nsEmpty, tenv_ctor_ok_nsEmpty, tenv_abbrev_ok_nsEmpty⟩

/- HOL4: Definition type_pes_def:
  type_pes tvs tvs' tenv tenvE pes t1 t2 ⇔
    (∀(p,e)::set pes.
      ∃bindings.
        ALL_DISTINCT (pat_bindings p) ∧
        type_p tvs tenv p t1 bindings ∧
        type_e tenv (bind_var_list tvs' bindings tenvE) e t2)
  Lean: the restricted quantifier over pairs is written `∀ p e, MEM (p, e) pes → ...`. -/
def type_pes (tvs tvs' : Nat) (tenv : type_env) (tenvE : tenv_val_exp) (pes : List (pat × exp))
    (t1 t2 : t) : Prop :=
  ∀ p e, MEM (p, e) pes →
    ∃ bindings,
      ALL_DISTINCT (pat_bindings p) ∧
      type_p tvs tenv p t1 bindings ∧
      type_e tenv (bind_var_list tvs' bindings tenvE) e t2

/- HOL4: Theorem type_pes_cons:
   !tvs tvs' tenv tenvE p e pes t1 t2.
    type_pes tvs tvs' tenv tenvE ((p,e)::pes) t1 t2 ⇔
    (ALL_DISTINCT (pat_bindings p) ∧
     (?bindings.
         type_p tvs tenv p t1 bindings ∧
         type_e tenv (bind_var_list tvs' bindings tenvE) e t2) ∧
     type_pes tvs tvs' tenv tenvE pes t1 t2) -/
theorem type_pes_cons :
    ∀ (tvs tvs' : Nat) (tenv : type_env) (tenvE : tenv_val_exp) (p : pat) (e : exp)
      (pes : List (pat × exp)) (t1 t2 : t),
      type_pes tvs tvs' tenv tenvE ((p, e) :: pes) t1 t2 ↔
        (ALL_DISTINCT (pat_bindings p) ∧
         (∃ bindings,
            type_p tvs tenv p t1 bindings ∧
            type_e tenv (bind_var_list tvs' bindings tenvE) e t2) ∧
         type_pes tvs tvs' tenv tenvE pes t1 t2) := by
  intro tvs tvs' tenv tenvE p e pes t1 t2
  unfold type_pes
  constructor
  · intro h
    obtain ⟨b, h1, h2, h3⟩ := h p e (by simp)
    exact ⟨h1, ⟨b, h2, h3⟩, fun p' e' hm => h p' e' (List.mem_cons_of_mem _ hm)⟩
  · rintro ⟨h1, ⟨b, h2, h3⟩, h4⟩ p' e' hm
    simp only [MEM, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact ⟨b, h1, h2, h3⟩
    · exact h4 p' e' hm

/- HOL4: Theorem check_freevars_add:
 (!tvs tvs' t. check_freevars tvs tvs' t ⇒
  !tvs''. tvs'' ≥ tvs ⇒ check_freevars tvs'' tvs' t) -/
theorem check_freevars_add :
    ∀ (tvs : Nat) (tvs' : List mlstring) (ty : t), check_freevars tvs tvs' ty →
      ∀ (tvs'' : Nat), tvs'' ≥ tvs → check_freevars tvs'' tvs' ty := by
  intro tvs tvs' ty
  induction ty using Aux.PD_t_ind with
  | h1 tv => intro h _ _; rw [check_freevars] at h ⊢; exact h
  | h2 ts tn ih =>
    intro h tvs'' hge
    rw [check_freevars, Aux.PD_EVERY_iff] at h ⊢
    exact fun x hx => ih x hx (h x hx) tvs'' hge
  | h3 n => intro h tvs'' hge; rw [check_freevars] at h ⊢; omega

/- HOL4: Theorem check_freevars_subst_single:
 !dbmax tvs t tvs' ts.
  LENGTH tvs = LENGTH ts ∧
  check_freevars dbmax tvs t ∧
  EVERY (check_freevars dbmax tvs') ts
  ⇒
  check_freevars dbmax tvs' (type_subst (alist_to_fmap (ZIP (tvs,ts))) t) -/
theorem check_freevars_subst_single :
    ∀ (dbmax : Nat) (tvs : List mlstring) (ty : t) (tvs' : List mlstring) (ts : List t),
      LENGTH tvs = LENGTH ts ∧
      check_freevars dbmax tvs ty ∧
      EVERY (check_freevars dbmax tvs') ts →
      check_freevars dbmax tvs' (type_subst (alist_to_fmap (ZIP (tvs, ts))) ty) := by
  intro dbmax tvs ty tvs' ts ⟨hl, hc, he⟩
  rw [Aux.PD_EVERY_iff] at he
  induction ty using Aux.PD_t_ind with
  | h1 tv =>
    rw [check_freevars] at hc
    obtain ⟨y, hy⟩ := Aux.PD_alist_zip_mem tvs ts tv hl hc
    rw [type_subst, hy]
    exact he y (Aux.PD_alist_zip_some tvs ts tv y hy)
  | h2 xs tn ih =>
    rw [check_freevars, Aux.PD_EVERY_iff] at hc
    rw [type_subst, check_freevars, Aux.PD_EVERY_iff]
    intro y hy
    simp only [MAP, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ih x hx (hc x hx)
  | h3 n => rw [type_subst, check_freevars]; rw [check_freevars] at hc; exact hc

/- HOL4: Theorem check_freevars_subst_list:
 !dbmax tvs tvs' ts ts'.
  (LENGTH tvs = LENGTH ts) ∧
  EVERY (check_freevars dbmax tvs) ts' ∧
  EVERY (check_freevars dbmax tvs') ts
  ⇒
  EVERY (check_freevars dbmax tvs') (MAP (type_subst (alist_to_fmap (ZIP (tvs,ts)))) ts') -/
theorem check_freevars_subst_list :
    ∀ (dbmax : Nat) (tvs tvs' : List mlstring) (ts ts' : List t),
      LENGTH tvs = LENGTH ts ∧
      EVERY (check_freevars dbmax tvs) ts' ∧
      EVERY (check_freevars dbmax tvs') ts →
      EVERY (check_freevars dbmax tvs') (MAP (type_subst (alist_to_fmap (ZIP (tvs, ts)))) ts') := by
  intro dbmax tvs tvs' ts ts' ⟨hl, h1, h2⟩
  rw [Aux.PD_EVERY_iff] at h1 ⊢
  intro y hy
  simp only [MAP, List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact check_freevars_subst_single dbmax tvs x tvs' ts ⟨hl, h1 x hx, h2⟩

/- HOL4: Theorem deBruijn_inc0:
 (!t sk. deBruijn_inc sk 0 t = t) ∧
 (!ts sk. MAP (deBruijn_inc sk 0) ts = ts) -/
theorem deBruijn_inc0 :
    (∀ (ty : t) (sk : Nat), deBruijn_inc sk 0 ty = ty) ∧
    (∀ (ts : List t) (sk : Nat), MAP (deBruijn_inc sk 0) ts = ts) := by
  have h : ∀ (ty : t) (sk : Nat), deBruijn_inc sk 0 ty = ty := by
    intro ty sk
    induction ty using Aux.PD_t_ind with
    | h1 tv => rw [deBruijn_inc]
    | h2 ts tn ih => rw [deBruijn_inc, MAP, Aux.PD_map_congr_id ih]
    | h3 n => rw [deBruijn_inc]; by_cases hn : n < sk <;> simp [hn]
  exact ⟨h, fun ts sk => Aux.PD_map_congr_id (fun x _ => h x sk)⟩

/- HOL4: Theorem deBruijn_inc_deBruijn_inc:
 !sk i2 t i1.
  deBruijn_inc sk i1 (deBruijn_inc sk i2 t) = deBruijn_inc sk (i1 + i2) t -/
theorem deBruijn_inc_deBruijn_inc :
    ∀ (sk i2 : Nat) (ty : t) (i1 : Nat),
      deBruijn_inc sk i1 (deBruijn_inc sk i2 ty) = deBruijn_inc sk (i1 + i2) ty := by
  intro sk i2 ty i1
  induction ty using Aux.PD_t_ind with
  | h1 tv => rw [deBruijn_inc, deBruijn_inc, deBruijn_inc]
  | h2 ts tn ih =>
    rw [deBruijn_inc, deBruijn_inc, deBruijn_inc, MAP, MAP, MAP, List.map_map]
    congr 1
    exact Aux.PD_map_congr ih
  | h3 n =>
    by_cases hn : n < sk
    · simp [deBruijn_inc, hn]
    · simp only [deBruijn_inc, if_neg hn]
      rw [if_neg (by omega)]
      congr 1; omega

/- HOL4: Theorem deBuijn_inc_lem1[local]:
  !sk i2 t i1.
  deBruijn_inc sk i1 (deBruijn_inc 0 (sk + i2) t) = deBruijn_inc 0 (i1 + (sk + i2)) t -/
theorem deBuijn_inc_lem1 :
    ∀ (sk i2 : Nat) (ty : t) (i1 : Nat),
      deBruijn_inc sk i1 (deBruijn_inc 0 (sk + i2) ty) = deBruijn_inc 0 (i1 + (sk + i2)) ty := by
  intro sk i2 ty i1
  induction ty using Aux.PD_t_ind with
  | h1 tv => rw [deBruijn_inc, deBruijn_inc, deBruijn_inc]
  | h2 ts tn ih =>
    rw [deBruijn_inc, deBruijn_inc, deBruijn_inc, MAP, MAP, MAP, List.map_map]
    congr 1
    exact Aux.PD_map_congr ih
  | h3 n =>
    simp only [deBruijn_inc, if_neg (Nat.not_lt_zero _)]
    rw [if_neg (by omega)]
    congr 1; omega

/- HOL4: Theorem type_subst_deBruijn_inc_single[local]:
  !s t ts tvs inc sk.
  (LENGTH tvs = LENGTH ts) ∧
  (s = alist_to_fmap (ZIP (tvs,ts))) ∧
  check_freevars 0 tvs t ⇒
  (deBruijn_inc sk inc (type_subst s t) =
   type_subst (alist_to_fmap (ZIP (tvs, MAP (deBruijn_inc sk inc) ts))) t) -/
theorem type_subst_deBruijn_inc_single :
    ∀ (s : fmap mlstring t) (ty : t) (ts : List t) (tvs : List mlstring) (inc sk : Nat),
      LENGTH tvs = LENGTH ts ∧
      s = alist_to_fmap (ZIP (tvs, ts)) ∧
      check_freevars 0 tvs ty →
      deBruijn_inc sk inc (type_subst s ty) =
        type_subst (alist_to_fmap (ZIP (tvs, MAP (deBruijn_inc sk inc) ts))) ty := by
  intro s ty ts tvs inc sk ⟨_, hs, hc⟩
  subst hs
  induction ty using Aux.PD_t_ind with
  | h1 tv =>
    rw [type_subst, type_subst, MAP, Aux.PD_alist_zip_map]
    cases FLOOKUP (alist_to_fmap (ZIP (tvs, ts))) tv with
    | none => show deBruijn_inc sk inc (Tvar tv) = Tvar tv; rw [deBruijn_inc]
    | some y => rfl
  | h2 xs tn ih =>
    rw [check_freevars, Aux.PD_EVERY_iff] at hc
    rw [type_subst, type_subst, deBruijn_inc, MAP, MAP, MAP, List.map_map]
    congr 1
    exact Aux.PD_map_congr (fun x hx => ih x hx (hc x hx))
  | h3 n => rw [check_freevars] at hc; omega

/- HOL4: Theorem type_subst_deBruijn_inc_list:
 !ts' ts tvs inc sk.
  (LENGTH tvs = LENGTH ts) ∧
  EVERY (check_freevars 0 tvs) ts' ⇒
  (MAP (deBruijn_inc sk inc) (MAP (type_subst (alist_to_fmap (ZIP (tvs,ts)))) ts') =
   MAP (type_subst (alist_to_fmap (ZIP (tvs, MAP (deBruijn_inc sk inc) ts)))) ts') -/
theorem type_subst_deBruijn_inc_list :
    ∀ (ts' ts : List t) (tvs : List mlstring) (inc sk : Nat),
      LENGTH tvs = LENGTH ts ∧
      EVERY (check_freevars 0 tvs) ts' →
      MAP (deBruijn_inc sk inc) (MAP (type_subst (alist_to_fmap (ZIP (tvs, ts)))) ts') =
        MAP (type_subst (alist_to_fmap (ZIP (tvs, MAP (deBruijn_inc sk inc) ts)))) ts' := by
  intro ts' ts tvs inc sk ⟨hl, hc⟩
  rw [Aux.PD_EVERY_iff] at hc
  simp only [MAP, List.map_map]
  exact Aux.PD_map_congr (fun x hx =>
    type_subst_deBruijn_inc_single _ x ts tvs inc sk ⟨hl, rfl, hc x hx⟩)

/- HOL4: Theorem check_freevars_deBruijn_inc[local]:
  !tvs tvs' t. check_freevars tvs tvs' t ⇒
  !n n'. check_freevars (n+tvs) tvs' (deBruijn_inc n' n t) -/
theorem check_freevars_deBruijn_inc :
    ∀ (tvs : Nat) (tvs' : List mlstring) (ty : t), check_freevars tvs tvs' ty →
      ∀ (n n' : Nat), check_freevars (n + tvs) tvs' (deBruijn_inc n' n ty) := by
  intro tvs tvs' ty
  induction ty using Aux.PD_t_ind with
  | h1 tv => intro h n n'; rw [deBruijn_inc, check_freevars]; rw [check_freevars] at h; exact h
  | h2 xs tn ih =>
    intro h n n'
    rw [check_freevars, Aux.PD_EVERY_iff] at h
    rw [deBruijn_inc, check_freevars, Aux.PD_EVERY_iff]
    intro y hy
    simp only [MAP, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ih x hx (h x hx) n n'
  | h3 m =>
    intro h n n'
    rw [check_freevars] at h
    rw [deBruijn_inc]
    by_cases hm : m < n'
    · rw [if_pos hm, check_freevars]; omega
    · rw [if_neg hm, check_freevars]; omega

/- HOL4: Theorem nil_deBruijn_inc:
 ∀skip tvs t.
  (check_freevars skip [] t ∨ check_freevars skip [] (deBruijn_inc skip tvs t))
  ⇒
  (deBruijn_inc skip tvs t = t) -/
theorem nil_deBruijn_inc :
    ∀ (skip tvs : Nat) (ty : t),
      (check_freevars skip [] ty ∨ check_freevars skip [] (deBruijn_inc skip tvs ty)) →
      deBruijn_inc skip tvs ty = ty := by
  intro skip tvs ty
  induction ty using Aux.PD_t_ind with
  | h1 tv => intro _; rw [deBruijn_inc]
  | h2 xs tn ih =>
    intro h
    rw [deBruijn_inc, MAP, Aux.PD_map_congr_id]
    intro x hx
    apply ih x hx
    rcases h with h | h
    · rw [check_freevars, Aux.PD_EVERY_iff] at h; exact Or.inl (h x hx)
    · rw [deBruijn_inc, check_freevars, Aux.PD_EVERY_iff] at h
      exact Or.inr (h _ (List.mem_map_of_mem hx))
  | h3 m =>
    intro h
    rw [deBruijn_inc]
    by_cases hm : m < skip
    · rw [if_pos hm]
    · exfalso
      rcases h with h | h
      · rw [check_freevars] at h; omega
      · rw [deBruijn_inc, if_neg hm, check_freevars] at h; omega

/- HOL4: Theorem deBruijn_subst_check_freevars:
 !tvs tvs' t ts n.
  check_freevars tvs tvs' t ∧
  EVERY (check_freevars tvs tvs') ts
  ⇒
  check_freevars tvs tvs' (deBruijn_subst 0 ts t)
  (the bound `n` is unused; its type is the type variable 'a) -/
theorem deBruijn_subst_check_freevars {α : Type} :
    ∀ (tvs : Nat) (tvs' : List mlstring) (ty : t) (ts : List t) (n : α),
      check_freevars tvs tvs' ty ∧
      EVERY (check_freevars tvs tvs') ts →
      check_freevars tvs tvs' (deBruijn_subst 0 ts ty) := by
  intro tvs tvs' ty ts _ ⟨hc, he⟩
  rw [Aux.PD_EVERY_iff] at he
  induction ty using Aux.PD_t_ind with
  | h1 tv => rw [deBruijn_subst]; exact hc
  | h2 xs tn ih =>
    rw [check_freevars, Aux.PD_EVERY_iff] at hc
    rw [deBruijn_subst, check_freevars, Aux.PD_EVERY_iff]
    intro y hy
    simp only [MAP, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ih x hx (hc x hx)
  | h3 m =>
    rw [check_freevars] at hc
    rw [deBruijn_subst]
    by_cases hm : m < LENGTH ts
    · rw [if_pos ⟨Nat.not_lt_zero _, by omega⟩]
      exact he _ (Aux.PD_EL_mem (by simpa using hm))
    · rw [if_neg (fun h => hm (by omega)), if_pos (Nat.not_lt_zero _), check_freevars]; omega

/- HOL4: Theorem deBruijn_subst_check_freevars2:
 !tvs tvs' t ts n tvs''.
  check_freevars (LENGTH ts) tvs' t ∧
  EVERY (check_freevars tvs tvs') ts
  ⇒
  check_freevars tvs tvs' (deBruijn_subst 0 ts t)
  (the bound `n` and `tvs''` are unused; their types are type variables) -/
theorem deBruijn_subst_check_freevars2 {α β : Type} :
    ∀ (tvs : Nat) (tvs' : List mlstring) (ty : t) (ts : List t) (n : α) (tvs'' : β),
      check_freevars (LENGTH ts) tvs' ty ∧
      EVERY (check_freevars tvs tvs') ts →
      check_freevars tvs tvs' (deBruijn_subst 0 ts ty) := by
  intro tvs tvs' ty ts _ _ ⟨hc, he⟩
  rw [Aux.PD_EVERY_iff] at he
  induction ty using Aux.PD_t_ind with
  | h1 tv => rw [deBruijn_subst]; rw [check_freevars] at hc ⊢; exact hc
  | h2 xs tn ih =>
    rw [check_freevars, Aux.PD_EVERY_iff] at hc
    rw [deBruijn_subst, check_freevars, Aux.PD_EVERY_iff]
    intro y hy
    simp only [MAP, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ih x hx (hc x hx)
  | h3 m =>
    rw [check_freevars] at hc
    rw [deBruijn_subst, if_pos ⟨Nat.not_lt_zero _, by omega⟩]
    exact he _ (Aux.PD_EL_mem (by simpa using hc))

/- HOL4: Theorem check_freevars_subst_inc:
 ∀tvs tvs2 t.
  check_freevars tvs tvs2 t ⇒
  ∀tvs' targs tvs1.
  tvs = LENGTH targs + tvs' ∧
  EVERY (check_freevars (tvs1 + tvs') tvs2) targs
  ⇒
  check_freevars (tvs1 + tvs') tvs2
     (deBruijn_subst 0 targs (deBruijn_inc (LENGTH targs) tvs1 t)) -/
theorem check_freevars_subst_inc :
    ∀ (tvs : Nat) (tvs2 : List mlstring) (ty : t),
      check_freevars tvs tvs2 ty →
      ∀ (tvs' : Nat) (targs : List t) (tvs1 : Nat),
        tvs = LENGTH targs + tvs' ∧
        EVERY (check_freevars (tvs1 + tvs') tvs2) targs →
        check_freevars (tvs1 + tvs') tvs2
          (deBruijn_subst 0 targs (deBruijn_inc (LENGTH targs) tvs1 ty)) := by
  intro tvs tvs2 ty
  induction ty using Aux.PD_t_ind with
  | h1 tv => intro h _ _ _ _; rw [deBruijn_inc, deBruijn_subst]; rw [check_freevars] at h ⊢; exact h
  | h2 xs tn ih =>
    intro h tvs' targs tvs1 hh
    rw [check_freevars, Aux.PD_EVERY_iff] at h
    rw [deBruijn_inc, deBruijn_subst, check_freevars, Aux.PD_EVERY_iff]
    intro y hy
    simp only [MAP, List.map_map, List.mem_map, Function.comp] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ih x hx (h x hx) tvs' targs tvs1 hh
  | h3 m =>
    intro h tvs' targs tvs1 ⟨he, hev⟩
    rw [Aux.PD_EVERY_iff] at hev
    rw [check_freevars] at h
    rw [deBruijn_inc]
    by_cases hm : m < LENGTH targs
    · rw [if_pos hm, deBruijn_subst, if_pos ⟨Nat.not_lt_zero _, by omega⟩]
      exact hev _ (Aux.PD_EL_mem (by simpa using hm))
    · rw [if_neg hm, deBruijn_subst, if_neg (fun h => by omega), if_pos (Nat.not_lt_zero _),
        check_freevars]
      omega

/- HOL4: Theorem check_freevars_subst:
 ∀tvs tvs2 t.
  check_freevars tvs tvs2 t ⇒
  ∀tvs' targs tvs1.
  tvs = LENGTH targs + tvs' ∧
  EVERY (check_freevars (tvs1 + tvs') tvs2) targs
  ⇒
  check_freevars (tvs1 + tvs') tvs2 (deBruijn_subst 0 targs t) -/
theorem check_freevars_subst :
    ∀ (tvs : Nat) (tvs2 : List mlstring) (ty : t),
      check_freevars tvs tvs2 ty →
      ∀ (tvs' : Nat) (targs : List t) (tvs1 : Nat),
        tvs = LENGTH targs + tvs' ∧
        EVERY (check_freevars (tvs1 + tvs') tvs2) targs →
        check_freevars (tvs1 + tvs') tvs2 (deBruijn_subst 0 targs ty) := by
  intro tvs tvs2 ty
  induction ty using Aux.PD_t_ind with
  | h1 tv => intro h _ _ _ _; rw [deBruijn_subst]; rw [check_freevars] at h ⊢; exact h
  | h2 xs tn ih =>
    intro h tvs' targs tvs1 hh
    rw [check_freevars, Aux.PD_EVERY_iff] at h
    rw [deBruijn_subst, check_freevars, Aux.PD_EVERY_iff]
    intro y hy
    simp only [MAP, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ih x hx (h x hx) tvs' targs tvs1 hh
  | h3 m =>
    intro h tvs' targs tvs1 ⟨he, hev⟩
    rw [Aux.PD_EVERY_iff] at hev
    rw [check_freevars] at h
    rw [deBruijn_subst]
    by_cases hm : m < LENGTH targs
    · rw [if_pos ⟨Nat.not_lt_zero _, by omega⟩]
      exact hev _ (Aux.PD_EL_mem (by simpa using hm))
    · rw [if_neg (fun h => by omega), if_pos (Nat.not_lt_zero _), check_freevars]
      omega

/- HOL4: Theorem type_subst_deBruijn_subst_single[local]:
  !s t tvs tvs' ts ts' inc.
  (LENGTH tvs = LENGTH ts) ∧
  check_freevars 0 tvs t ∧
  (s = alist_to_fmap (ZIP (tvs,ts))) ⇒
  (deBruijn_subst inc ts' (type_subst (alist_to_fmap (ZIP (tvs,ts))) t) =
   type_subst (alist_to_fmap (ZIP (tvs,MAP (deBruijn_subst inc ts') ts))) t)
  (the bound `tvs'` is unused; its type is a type variable) -/
theorem type_subst_deBruijn_subst_single {α : Type} :
    ∀ (s : fmap mlstring t) (ty : t) (tvs : List mlstring) (tvs' : α) (ts ts' : List t) (inc : Nat),
      LENGTH tvs = LENGTH ts ∧
      check_freevars 0 tvs ty ∧
      s = alist_to_fmap (ZIP (tvs, ts)) →
      deBruijn_subst inc ts' (type_subst (alist_to_fmap (ZIP (tvs, ts))) ty) =
        type_subst (alist_to_fmap (ZIP (tvs, MAP (deBruijn_subst inc ts') ts))) ty := by
  intro s ty tvs _ ts ts' inc ⟨_, hc, _⟩
  induction ty using Aux.PD_t_ind with
  | h1 tv =>
    rw [type_subst, type_subst, MAP, Aux.PD_alist_zip_map]
    cases FLOOKUP (alist_to_fmap (ZIP (tvs, ts))) tv with
    | none => show deBruijn_subst inc ts' (Tvar tv) = Tvar tv; rw [deBruijn_subst]
    | some y => rfl
  | h2 xs tn ih =>
    rw [check_freevars, Aux.PD_EVERY_iff] at hc
    rw [type_subst, type_subst, deBruijn_subst, MAP, MAP, MAP, List.map_map]
    congr 1
    exact Aux.PD_map_congr (fun x hx => ih x hx (hc x hx))
  | h3 n => rw [check_freevars] at hc; omega

/- HOL4: Theorem type_subst_deBruijn_subst_list:
 !t tvs tvs' ts ts' ts'' inc.
  (LENGTH tvs = LENGTH ts) ∧
  EVERY (check_freevars 0 tvs) ts'' ⇒
  (MAP (deBruijn_subst inc ts') (MAP (type_subst (alist_to_fmap (ZIP (tvs,ts)))) ts'') =
   MAP (type_subst (alist_to_fmap (ZIP (tvs,MAP (deBruijn_subst inc ts') ts)))) ts'')
  (the bound `t` and `tvs'` are unused; export: type_vars 'a 'b) -/
theorem type_subst_deBruijn_subst_list {α β : Type} :
    ∀ (ty : α) (tvs : List mlstring) (tvs' : β) (ts ts' ts'' : List t) (inc : Nat),
      LENGTH tvs = LENGTH ts ∧
      EVERY (check_freevars 0 tvs) ts'' →
      MAP (deBruijn_subst inc ts') (MAP (type_subst (alist_to_fmap (ZIP (tvs, ts)))) ts'') =
        MAP (type_subst (alist_to_fmap (ZIP (tvs, MAP (deBruijn_subst inc ts') ts)))) ts'' := by
  intro _ tvs tvs' ts ts' ts'' inc ⟨hl, hc⟩
  rw [Aux.PD_EVERY_iff] at hc
  simp only [MAP, List.map_map]
  exact Aux.PD_map_congr (fun x hx =>
    type_subst_deBruijn_subst_single _ x tvs tvs' ts ts' inc ⟨hl, hc x hx, rfl⟩)

/- HOL4: Theorem check_freevars_lem[local]:
  !l tvs' t.
  check_freevars l tvs' t ⇒
  !targs n1 tvs.
    (l = n1 + (LENGTH targs)) ∧
    EVERY (check_freevars tvs tvs') targs
     ⇒
     check_freevars (n1 + tvs) tvs'
       (deBruijn_subst n1 (MAP (deBruijn_inc 0 n1) targs) t) -/
theorem check_freevars_lem :
    ∀ (l : Nat) (tvs' : List mlstring) (ty : t),
      check_freevars l tvs' ty →
      ∀ (targs : List t) (n1 tvs : Nat),
        l = n1 + LENGTH targs ∧
        EVERY (check_freevars tvs tvs') targs →
        check_freevars (n1 + tvs) tvs'
          (deBruijn_subst n1 (MAP (deBruijn_inc 0 n1) targs) ty) := by
  intro l tvs' ty
  induction ty using Aux.PD_t_ind with
  | h1 tv => intro h _ _ _ _; rw [deBruijn_subst]; rw [check_freevars] at h ⊢; exact h
  | h2 xs tn ih =>
    intro h targs n1 tvs hh
    rw [check_freevars, Aux.PD_EVERY_iff] at h
    rw [deBruijn_subst, check_freevars, Aux.PD_EVERY_iff]
    intro y hy
    simp only [MAP, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ih x hx (h x hx) targs n1 tvs hh
  | h3 m =>
    intro h targs n1 tvs ⟨he, hev⟩
    rw [Aux.PD_EVERY_iff] at hev
    rw [check_freevars] at h
    subst he
    have hA : LENGTH (MAP (deBruijn_inc 0 n1) targs) = LENGTH targs := by simp
    simp only [LENGTH] at hA h
    rw [deBruijn_subst]
    by_cases hm : m < n1
    · rw [if_neg (fun h => h.1 hm), if_neg (fun h => h hm), check_freevars]; omega
    · rw [if_pos ⟨hm, by simp only [LENGTH]; omega⟩]
      simp only [MAP]
      rw [Aux.PD_EL_map _ (by omega)]
      exact check_freevars_deBruijn_inc tvs tvs' _ (hev _ (Aux.PD_EL_mem (by omega))) n1 0

/- HOL4: Theorem nil_deBruijn_subst:
 ∀skip tvs t. check_freevars skip [] t ⇒ (deBruijn_subst skip tvs t = t) -/
theorem nil_deBruijn_subst :
    ∀ (skip : Nat) (tvs : List t) (ty : t), check_freevars skip [] ty → deBruijn_subst skip tvs ty = ty := by
  intro skip tvs ty
  induction ty using Aux.PD_t_ind with
  | h1 tv => intro _; rw [deBruijn_subst]
  | h2 xs tn ih =>
    intro h
    rw [check_freevars, Aux.PD_EVERY_iff] at h
    rw [deBruijn_subst, MAP, Aux.PD_map_congr_id (fun x hx => ih x hx (h x hx))]
  | h3 m =>
    intro h
    rw [check_freevars] at h
    rw [deBruijn_subst, if_neg (fun h' => h'.1 h), if_neg (fun h' => h' h)]

/- HOL4: Theorem deBruijn_subst2:
 (!t sk targs targs' tvs'.
  check_freevars (LENGTH targs) [] t ⇒
  (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs') (deBruijn_subst 0 targs t) =
   deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs) t)) ∧
 (!ts sk targs targs' tvs'.
  EVERY (check_freevars (LENGTH targs) []) ts ⇒
  (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) (MAP (deBruijn_subst 0 targs) ts) =
  (MAP (deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs)) ts)))
  (the bound `tvs'` of each conjunct is unused; export: type_vars 'a 'b) -/
theorem deBruijn_subst2 {α β : Type} :
    (∀ (ty : t) (sk : Nat) (targs targs' : List t) (tvs' : α),
      check_freevars (LENGTH targs) [] ty →
      deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs') (deBruijn_subst 0 targs ty) =
        deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs) ty) ∧
    (∀ (ts : List t) (sk : Nat) (targs targs' : List t) (tvs' : β),
      EVERY (check_freevars (LENGTH targs) []) ts →
      MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) (MAP (deBruijn_subst 0 targs) ts) =
        MAP (deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs)) ts) := by
  have h1 : ∀ (ty : t) (sk : Nat) (targs targs' : List t),
      check_freevars (LENGTH targs) [] ty →
      deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs') (deBruijn_subst 0 targs ty) =
        deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs) ty := by
    intro ty sk targs targs'
    induction ty using Aux.PD_t_ind with
    | h1 tv => intro _; rw [deBruijn_subst, deBruijn_subst, deBruijn_subst]
    | h2 xs tn ih =>
      intro h
      rw [check_freevars, Aux.PD_EVERY_iff] at h
      rw [deBruijn_subst, deBruijn_subst, deBruijn_subst, MAP, MAP, MAP, List.map_map]
      congr 1
      exact Aux.PD_map_congr (fun x hx => ih x hx (h x hx))
    | h3 m =>
      intro h
      rw [check_freevars] at h
      have hA : LENGTH (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs) =
        LENGTH targs := by simp
      simp only [LENGTH] at hA h
      rw [deBruijn_subst, if_pos ⟨Nat.not_lt_zero _, by simp only [LENGTH]; omega⟩,
        deBruijn_subst, if_pos ⟨Nat.not_lt_zero _, by simp only [LENGTH]; omega⟩]
      simp only [Nat.sub_zero, MAP]
      rw [Aux.PD_EL_map _ h]
  refine ⟨fun ty sk targs targs' _ h => h1 ty sk targs targs' h, ?_⟩
  intro ts sk targs targs' _ h
  rw [Aux.PD_EVERY_iff] at h
  simp only [MAP, List.map_map]
  exact Aux.PD_map_congr (fun x hx => h1 x sk targs targs' (h x hx))

/- HOL4: Theorem type_e_subst_lem3:
 ∀tvs tvs2 t.
  check_freevars tvs tvs2 t ⇒
  ∀tvs' targs n.
  (tvs = n + LENGTH targs) ∧
  EVERY (check_freevars tvs' tvs2) targs
  ⇒
  check_freevars (n + tvs') tvs2
     (deBruijn_subst n (MAP (deBruijn_inc 0 n) targs) t) -/
theorem type_e_subst_lem3 :
    ∀ (tvs : Nat) (tvs2 : List mlstring) (ty : t),
      check_freevars tvs tvs2 ty →
      ∀ (tvs' : Nat) (targs : List t) (n : Nat),
        tvs = n + LENGTH targs ∧
        EVERY (check_freevars tvs' tvs2) targs →
        check_freevars (n + tvs') tvs2
          (deBruijn_subst n (MAP (deBruijn_inc 0 n) targs) ty) := by
  intro tvs tvs2 ty h tvs' targs n hh
  exact check_freevars_lem tvs tvs2 ty h targs n tvs' hh

/- HOL4: Theorem type_e_subst_lem5[local]:
  (!t n inc n' targs.
   deBruijn_inc n inc
         (deBruijn_subst (n + n') (MAP (deBruijn_inc 0 (n + n')) targs) t) =
   deBruijn_subst (n + inc + n') (MAP (deBruijn_inc 0 (n + inc + n')) targs)
         (deBruijn_inc n inc t)) ∧
 (!ts n inc n' targs.
   MAP (deBruijn_inc n inc)
         (MAP (deBruijn_subst (n + n') (MAP (deBruijn_inc 0 (n + n')) targs)) ts) =
   MAP (deBruijn_subst (n + inc + n') (MAP (deBruijn_inc 0 (n + inc + n')) targs))
         (MAP (deBruijn_inc n inc) ts)) -/
theorem type_e_subst_lem5 :
    (∀ (ty : t) (n inc n' : Nat) (targs : List t),
      deBruijn_inc n inc
          (deBruijn_subst (n + n') (MAP (deBruijn_inc 0 (n + n')) targs) ty) =
        deBruijn_subst (n + inc + n') (MAP (deBruijn_inc 0 (n + inc + n')) targs)
          (deBruijn_inc n inc ty)) ∧
    (∀ (ts : List t) (n inc n' : Nat) (targs : List t),
      MAP (deBruijn_inc n inc)
          (MAP (deBruijn_subst (n + n') (MAP (deBruijn_inc 0 (n + n')) targs)) ts) =
        MAP (deBruijn_subst (n + inc + n') (MAP (deBruijn_inc 0 (n + inc + n')) targs))
          (MAP (deBruijn_inc n inc) ts)) := by
  have h1 : ∀ (ty : t) (n inc n' : Nat) (targs : List t),
      deBruijn_inc n inc
          (deBruijn_subst (n + n') (MAP (deBruijn_inc 0 (n + n')) targs) ty) =
        deBruijn_subst (n + inc + n') (MAP (deBruijn_inc 0 (n + inc + n')) targs)
          (deBruijn_inc n inc ty) := by
    intro ty n inc n' targs
    induction ty using Aux.PD_t_ind with
    | h1 tv => simp only [deBruijn_subst, deBruijn_inc]
    | h2 xs tn ih =>
      rw [deBruijn_subst, deBruijn_inc, deBruijn_inc, deBruijn_subst]
      simp only [MAP, List.map_map]
      congr 1
      exact Aux.PD_map_congr ih
    | h3 m =>
      have hA : LENGTH (MAP (deBruijn_inc 0 (n + n')) targs) = LENGTH targs := by simp
      have hB : LENGTH (MAP (deBruijn_inc 0 (n + inc + n')) targs) = LENGTH targs := by simp
      simp only [LENGTH] at hA hB
      by_cases c3 : n + n' ≤ m ∧ m < n + n' + targs.length
      · have e : m + inc - (n + inc + n') = m - (n + n') := by omega
        simp (disch := omega) only [deBruijn_subst, deBruijn_inc, LENGTH, hA, hB, if_pos, if_neg]
        rw [e]
        simp only [MAP]
        rw [Aux.PD_EL_map _ (by omega), Aux.PD_EL_map _ (by omega), deBuijn_inc_lem1]
        congr 1; omega
      · by_cases c1 : m < n
        · simp (disch := omega) only [deBruijn_subst, deBruijn_inc, LENGTH, hA, hB, if_pos, if_neg]
        · by_cases c2 : m < n + n'
          · simp (disch := omega) only [deBruijn_subst, deBruijn_inc, LENGTH, hA, hB, if_neg]
          · simp (disch := omega) only [deBruijn_subst, deBruijn_inc, LENGTH, hA, hB, if_pos, if_neg]
            congr 1; omega
  refine ⟨h1, ?_⟩
  intro ts n inc n' targs
  simp only [MAP, List.map_map]
  exact Aux.PD_map_congr (fun x _ => h1 x n inc n' targs)

/- HOL4: Theorem subst_inc_cancel:
 (!t ts inc.
  deBruijn_subst 0 ts (deBruijn_inc 0 (inc + LENGTH ts) t)
  =
  deBruijn_inc 0 inc t) ∧
 (!ts' ts inc.
  MAP (deBruijn_subst 0 ts) (MAP (deBruijn_inc 0 (inc + LENGTH ts)) ts')
  =
  MAP (deBruijn_inc 0 inc) ts') -/
theorem subst_inc_cancel :
    (∀ (ty : t) (ts : List t) (inc : Nat),
      deBruijn_subst 0 ts (deBruijn_inc 0 (inc + LENGTH ts) ty) = deBruijn_inc 0 inc ty) ∧
    (∀ (ts' ts : List t) (inc : Nat),
      MAP (deBruijn_subst 0 ts) (MAP (deBruijn_inc 0 (inc + LENGTH ts)) ts') =
        MAP (deBruijn_inc 0 inc) ts') := by
  have h1 : ∀ (ty : t) (ts : List t) (inc : Nat),
      deBruijn_subst 0 ts (deBruijn_inc 0 (inc + LENGTH ts) ty) = deBruijn_inc 0 inc ty := by
    intro ty ts inc
    induction ty using Aux.PD_t_ind with
    | h1 tv => simp only [deBruijn_subst, deBruijn_inc]
    | h2 xs tn ih =>
      rw [deBruijn_inc, deBruijn_inc, deBruijn_subst]
      simp only [MAP, List.map_map]
      congr 1
      exact Aux.PD_map_congr ih
    | h3 m =>
      simp (disch := omega) only [deBruijn_subst, deBruijn_inc, LENGTH, if_pos, if_neg]
      congr 1; omega
  refine ⟨h1, ?_⟩
  intro ts' ts inc
  simp only [MAP, List.map_map]
  exact Aux.PD_map_congr (fun x _ => h1 x ts inc)

/- HOL4: Theorem type_e_subst_lem7[local]:
  (!t sk targs targs' tvs' tvs''.
  (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs') (deBruijn_subst 0 targs t) =
   deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs)
     (deBruijn_subst (LENGTH targs + sk) (MAP (deBruijn_inc 0 (LENGTH targs + sk)) targs') t))) ∧
 (!ts sk targs targs' tvs' tvs''.
  (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) (MAP (deBruijn_subst 0 targs) ts) =
  (MAP (deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs))
       (MAP (deBruijn_subst (LENGTH targs + sk) (MAP (deBruijn_inc 0 (LENGTH targs + sk)) targs')) ts))))
  (the bound `tvs'` and `tvs''` of each conjunct are unused; their types are type variables) -/
theorem type_e_subst_lem7 {α β γ δ : Type} :
    (∀ (ty : t) (sk : Nat) (targs targs' : List t) (tvs' : α) (tvs'' : β),
      deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs') (deBruijn_subst 0 targs ty) =
        deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs)
          (deBruijn_subst (LENGTH targs + sk) (MAP (deBruijn_inc 0 (LENGTH targs + sk)) targs') ty)) ∧
    (∀ (ts : List t) (sk : Nat) (targs targs' : List t) (tvs' : γ) (tvs'' : δ),
      MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) (MAP (deBruijn_subst 0 targs) ts) =
        MAP (deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs))
          (MAP (deBruijn_subst (LENGTH targs + sk) (MAP (deBruijn_inc 0 (LENGTH targs + sk)) targs')) ts)) := by
  have h1 : ∀ (ty : t) (sk : Nat) (targs targs' : List t),
      deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs') (deBruijn_subst 0 targs ty) =
        deBruijn_subst 0 (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs)
          (deBruijn_subst (LENGTH targs + sk) (MAP (deBruijn_inc 0 (LENGTH targs + sk)) targs') ty) := by
    intro ty sk targs targs'
    induction ty using Aux.PD_t_ind with
    | h1 tv => simp only [deBruijn_subst]
    | h2 xs tn ih =>
      rw [deBruijn_subst, deBruijn_subst, deBruijn_subst, deBruijn_subst]
      simp only [MAP, List.map_map]
      congr 1
      exact Aux.PD_map_congr ih
    | h3 m =>
      have hA : LENGTH (MAP (deBruijn_inc 0 sk) targs') = LENGTH targs' := by simp
      have hB : LENGTH (MAP (deBruijn_inc 0 (LENGTH targs + sk)) targs') = LENGTH targs' := by simp
      have hC : LENGTH (MAP (deBruijn_subst sk (MAP (deBruijn_inc 0 sk) targs')) targs) =
        LENGTH targs := by simp
      simp only [LENGTH] at hA hB hC
      by_cases c1 : m < targs.length
      · simp (disch := omega) only [deBruijn_subst, LENGTH, hB, hC, if_pos, if_neg,
          Nat.sub_zero]
        simp only [MAP]
        rw [Aux.PD_EL_map _ c1]
      · by_cases c2 : m < targs.length + sk
        · simp (disch := omega) only [deBruijn_subst, LENGTH, hA, hB, hC, if_pos, if_neg,
            Nat.sub_zero]
        · by_cases c3 : m < targs.length + sk + targs'.length
          · simp (disch := omega) only [deBruijn_subst, LENGTH, hA, hB, if_pos, if_neg,
              Nat.sub_zero]
            have e : m - targs.length - sk = m - (targs.length + sk) := by omega
            rw [e]
            simp only [MAP]
            rw [Aux.PD_EL_map _ (by omega), Aux.PD_EL_map _ (by omega)]
            have := (subst_inc_cancel.1 (EL (m - (targs.length + sk)) targs')
              (List.map (deBruijn_subst sk (List.map (deBruijn_inc 0 sk) targs')) targs) sk)
            simp only [LENGTH, List.length_map] at this
            rw [Nat.add_comm sk] at this
            exact this.symm
          · simp (disch := omega) only [deBruijn_subst, LENGTH, hA, hB, hC, if_pos, if_neg,
              Nat.sub_zero]
            congr 1; omega
  refine ⟨fun ty sk targs targs' _ _ => h1 ty sk targs targs', ?_⟩
  intro ts sk targs targs' _ _
  simp only [MAP, List.map_map]
  exact Aux.PD_map_congr (fun x _ => h1 x sk targs targs')

/- HOL4: Theorem deBruijn_subst_id:
 (!t n. check_freevars n [] t ⇒ (deBruijn_subst 0 (MAP Tvar_db (COUNT_LIST n)) t = t)) ∧
 (!ts n. EVERY (check_freevars n []) ts ⇒ (MAP (deBruijn_subst 0 (MAP Tvar_db (COUNT_LIST n))) ts = ts)) -/
theorem deBruijn_subst_id :
    (∀ (ty : t) (n : Nat), check_freevars n [] ty →
      deBruijn_subst 0 (MAP t.Tvar_db (COUNT_LIST n)) ty = ty) ∧
    (∀ (ts : List t) (n : Nat), EVERY (check_freevars n []) ts →
      MAP (deBruijn_subst 0 (MAP t.Tvar_db (COUNT_LIST n))) ts = ts) := by
  have hc : ∀ n, COUNT_LIST n = List.range n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [COUNT_LIST, ih, List.range_succ_eq_map]
  have h1 : ∀ (ty : t) (n : Nat), check_freevars n [] ty →
      deBruijn_subst 0 (MAP t.Tvar_db (COUNT_LIST n)) ty = ty := by
    intro ty n
    induction ty using Aux.PD_t_ind with
    | h1 tv => intro _; rw [deBruijn_subst]
    | h2 xs tn ih =>
      intro h
      rw [check_freevars, Aux.PD_EVERY_iff] at h
      rw [deBruijn_subst, MAP, Aux.PD_map_congr_id (fun x hx => ih x hx (h x hx))]
    | h3 m =>
      intro h
      rw [check_freevars] at h
      rw [hc]
      have hl : LENGTH (MAP t.Tvar_db (List.range n)) = n := by simp
      rw [deBruijn_subst, if_pos ⟨Nat.not_lt_zero _, by rw [hl]; omega⟩, Nat.sub_zero]
      simp only [MAP]
      rw [Aux.PD_EL_map _ (by simpa using h), Aux.PD_EL_eq _ _ (by simpa using h),
        List.getElem_range]
  refine ⟨h1, ?_⟩
  intro ts n h
  rw [Aux.PD_EVERY_iff] at h
  exact Aux.PD_map_congr_id (fun x hx => h1 x n (h x hx))

/- HOL4: Theorem deBruijn_subst_freevars:
 !skip targs t tvs.
  skip = 0 ∧
  EVERY (check_freevars tvs []) targs ∧
  check_freevars (LENGTH targs) [] t
  ⇒
  check_freevars tvs [] (deBruijn_subst skip targs t) -/
theorem deBruijn_subst_freevars :
    ∀ (skip : Nat) (targs : List t) (ty : t) (tvs : Nat),
      skip = 0 ∧
      EVERY (check_freevars tvs []) targs ∧
      check_freevars (LENGTH targs) [] ty →
      check_freevars tvs [] (deBruijn_subst skip targs ty) := by
  intro skip targs ty tvs ⟨hs, h1, h2⟩
  subst hs
  exact deBruijn_subst_check_freevars2 (α := Unit) (β := Unit) tvs [] ty targs () () ⟨h2, h1⟩

/- HOL4: Theorem tenv_abbrev_ok_lookup:
 !tenvT tn tvs t.
  tenv_abbrev_ok tenvT ∧
  nsLookup tenvT tn = SOME (tvs,t)
  ⇒
  check_freevars 0 tvs t -/
theorem tenv_abbrev_ok_lookup {α β : Type} :
    ∀ (tenvT : «namespace» α β (List mlstring × t)) (tn : id α β) (tvs : List mlstring) (ty : t),
      tenv_abbrev_ok tenvT ∧
      nsLookup tenvT tn = some (tvs, ty) →
      check_freevars 0 tvs ty := by
  intro tenvT tn tvs ty ⟨h1, h2⟩
  exact h1 tn _ h2

/- HOL4: Theorem check_freevars_type_name_subst:
 !tvs t dbmax tenvT.
  tenv_abbrev_ok tenvT ∧
  check_type_names tenvT t ∧
  check_freevars_ast tvs t
  ⇒
  check_freevars dbmax tvs (type_name_subst tenvT t) -/
theorem check_freevars_type_name_subst :
    ∀ (tvs : List mlstring) (ty : ast_t) (dbmax : Nat)
      (tenvT : «namespace» mlstring mlstring (List mlstring × t)),
      tenv_abbrev_ok tenvT ∧
      check_type_names tenvT ty ∧
      check_freevars_ast tvs ty →
      check_freevars dbmax tvs (type_name_subst tenvT ty) := by
  intro tvs ty dbmax tenvT ⟨hok, hn, hf⟩
  induction ty using Aux.PD_ast_t_ind with
  | h1 tv => rw [type_name_subst, check_freevars]; rw [check_freevars_ast] at hf; exact hf
  | h2 t1 t2 ih1 ih2 =>
    rw [check_type_names] at hn
    rw [check_freevars_ast] at hf
    rw [type_name_subst, Tfn, check_freevars]
    simp only [EVERY]
    exact ⟨ih1 hn.1 hf.1, ih2 hn.2 hf.2, trivial⟩
  | h3 ts ih =>
    rw [check_type_names, Aux.PD_EVERY_iff] at hn
    rw [check_freevars_ast, Aux.PD_EVERY_iff] at hf
    rw [type_name_subst, Ttup, check_freevars, Aux.PD_EVERY_iff]
    intro y hy
    simp only [MAP, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ih x hx (hn x hx) (hf x hx)
  | h4 ts tc ih =>
    rw [check_type_names] at hn
    obtain ⟨hl, hn⟩ := hn
    rw [Aux.PD_EVERY_iff] at hn
    rw [check_freevars_ast, Aux.PD_EVERY_iff] at hf
    have hargs : EVERY (check_freevars dbmax tvs) (MAP (type_name_subst tenvT) ts) := by
      rw [Aux.PD_EVERY_iff]
      intro y hy
      simp only [MAP, List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ih x hx (hn x hx) (hf x hx)
    rw [type_name_subst]
    cases hc : nsLookup tenvT tc with
    | none => rw [hc] at hl; exact absurd hl id
    | some p =>
      obtain ⟨tvs', ty'⟩ := p
      rw [hc] at hl
      simp only
      apply check_freevars_subst_single dbmax tvs' ty' tvs _
      refine ⟨by simpa using hl, ?_, hargs⟩
      exact check_freevars_add 0 tvs' ty' (hok tc _ hc) dbmax (Nat.zero_le _)

/- HOL4: Theorem tenv_abbrev_ok_merge:
 !tenvT1 tenvT2.
  tenv_abbrev_ok tenvT1 ∧ tenv_abbrev_ok tenvT2
  ⇒
  tenv_abbrev_ok (nsAppend tenvT1 tenvT2) -/
theorem tenv_abbrev_ok_merge {α β : Type} :
    ∀ (tenvT1 tenvT2 : «namespace» α β (List mlstring × t)),
      tenv_abbrev_ok tenvT1 ∧ tenv_abbrev_ok tenvT2 →
      tenv_abbrev_ok (nsAppend tenvT1 tenvT2) := by
  intro tenvT1 tenvT2 ⟨h1, h2⟩
  exact Aux.PD_nsAll_nsAppend h1 h2

/- HOL4: Theorem type_ctor_long:
   !ctMap mn id. type_ctor ctMap (Long mn id) = type_ctor ctMap id
  (Lean: the bound `ctMap` is written `cm`, `id` is written `i`; HOL4 export: type_vars 'a .. 'f;
  in Lean: α β the id types, κ stamp, τ tvs, σ type list element, ι identity) -/
theorem type_ctor_long {α β κ τ σ ι : Type} :
    ∀ (cm : fmap κ (τ × List σ × ι)) (mn : α) (i : id α β),
      type_ctor cm (Long mn i) = type_ctor cm i := by
  intro cm mn i
  funext x y
  obtain ⟨n, st⟩ := x
  obtain ⟨tvs, ts, ti⟩ := y
  rfl

/- HOL4: Theorem tenv_ctor_ok_merge[simp]:
   !tenvC1 tenvC2.
    tenv_ctor_ok tenvC1 ∧ tenv_ctor_ok tenvC2
    ⇒
    tenv_ctor_ok (nsAppend tenvC1 tenvC2) -/
theorem tenv_ctor_ok_merge {α β γ : Type} :
    ∀ (tenvC1 tenvC2 : «namespace» α β (List mlstring × List t × γ)),
      tenv_ctor_ok tenvC1 ∧ tenv_ctor_ok tenvC2 →
      tenv_ctor_ok (nsAppend tenvC1 tenvC2) := by
  intro tenvC1 tenvC2 ⟨h1, h2⟩
  exact Aux.PD_nsAll_nsAppend h1 h2

/- HOL4: Theorem tenv_ctor_ok_lookup:
   !tenvC cn tvs ts tn.
    tenv_ctor_ok tenvC ∧ nsLookup tenvC cn = SOME (tvs,ts,tn)
    ⇒
    EVERY (check_freevars 0 tvs) ts -/
theorem tenv_ctor_ok_lookup {α β γ : Type} :
    ∀ (tenvC : «namespace» α β (List mlstring × List t × γ)) (cn : id α β) (tvs : List mlstring)
      (ts : List t) (tn : γ),
      tenv_ctor_ok tenvC ∧ nsLookup tenvC cn = some (tvs, ts, tn) →
      EVERY (check_freevars 0 tvs) ts := by
  intro tenvC cn tvs ts tn ⟨h1, h2⟩
  exact h1 cn _ h2

/- HOL4: Definition deBruijn_subst_tenvE_def:
(deBruijn_subst_tenvE targs Empty = Empty) ∧
(deBruijn_subst_tenvE targs (Bind_tvar tvs env) =
  Bind_tvar tvs (deBruijn_subst_tenvE targs env)) ∧
(deBruijn_subst_tenvE targs (Bind_name x tvs t env) =
  Bind_name x tvs (deBruijn_subst (tvs + num_tvs env)
                                  (MAP (deBruijn_inc 0 (tvs + num_tvs env)) targs)
                                  t)
       (deBruijn_subst_tenvE targs env)) -/
def deBruijn_subst_tenvE (targs : List t) : tenv_val_exp → tenv_val_exp
  | .Empty => .Empty
  | Bind_tvar tvs env => Bind_tvar tvs (deBruijn_subst_tenvE targs env)
  | Bind_name x tvs ty env =>
    Bind_name x tvs
      (deBruijn_subst (tvs + num_tvs env) (MAP (deBruijn_inc 0 (tvs + num_tvs env)) targs) ty)
      (deBruijn_subst_tenvE targs env)

/- HOL4: Definition db_merge_def:
(db_merge Empty e = e) ∧
(db_merge (Bind_tvar tvs e1) e2 = Bind_tvar tvs (db_merge e1 e2)) ∧
(db_merge (Bind_name x tvs t e1) e2 = Bind_name x tvs t (db_merge e1 e2)) -/
def db_merge : tenv_val_exp → tenv_val_exp → tenv_val_exp
  | .Empty, e => e
  | Bind_tvar tvs e1, e2 => Bind_tvar tvs (db_merge e1 e2)
  | Bind_name x tvs ty e1, e2 => Bind_name x tvs ty (db_merge e1 e2)

/- HOL4: Theorem bind_tvar_rewrites[simp]:
   (!tvs e1 e2. db_merge (bind_tvar tvs e1) e2 = bind_tvar tvs (db_merge e1 e2)) ∧
   (!tvs e. num_tvs (bind_tvar tvs e) = tvs + num_tvs e) ∧
   (!tvs e. num_tvs (Bind_tvar tvs e) = tvs + num_tvs e) ∧
   (!tvs n t e. num_tvs (Bind_name n tvs t e) = num_tvs e) ∧
   (!tvs e. num_tvs Empty = 0) ∧
   (!n inc tvs e. tveLookup n inc (bind_tvar tvs e) = tveLookup n (inc+tvs) e) ∧
   (!tvs e. tenv_val_exp_ok (bind_tvar tvs e) ⇔ tenv_val_exp_ok e) ∧
   (!targs tvs e.
     deBruijn_subst_tenvE targs (bind_tvar tvs e) =
     bind_tvar tvs (deBruijn_subst_tenvE targs e))
  (in the fifth conjunct the bound `tvs` and `e` are unused; export: type_vars 'a 'b) -/
theorem bind_tvar_rewrites {α β : Type} :
    (∀ (tvs : Nat) (e1 e2 : tenv_val_exp),
      db_merge (bind_tvar tvs e1) e2 = bind_tvar tvs (db_merge e1 e2)) ∧
    (∀ (tvs : Nat) (e : tenv_val_exp), num_tvs (bind_tvar tvs e) = tvs + num_tvs e) ∧
    (∀ (tvs : Nat) (e : tenv_val_exp), num_tvs (Bind_tvar tvs e) = tvs + num_tvs e) ∧
    (∀ (tvs : Nat) (n : varN) (ty : t) (e : tenv_val_exp), num_tvs (Bind_name n tvs ty e) = num_tvs e) ∧
    (∀ (tvs : α) (e : β), num_tvs tenv_val_exp.Empty = 0) ∧
    (∀ (n : mlstring) (inc tvs : Nat) (e : tenv_val_exp),
      tveLookup n inc (bind_tvar tvs e) = tveLookup n (inc + tvs) e) ∧
    (∀ (tvs : Nat) (e : tenv_val_exp), tenv_val_exp_ok (bind_tvar tvs e) ↔ tenv_val_exp_ok e) ∧
    (∀ (targs : List t) (tvs : Nat) (e : tenv_val_exp),
      deBruijn_subst_tenvE targs (bind_tvar tvs e) = bind_tvar tvs (deBruijn_subst_tenvE targs e)) := by
  refine ⟨?_, ?_, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro tvs e1 e2
    unfold bind_tvar
    by_cases h : tvs = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; rfl
  · intro tvs e
    unfold bind_tvar
    by_cases h : tvs = 0
    · rw [if_pos h, h, Nat.zero_add]
    · rw [if_neg h]; rfl
  · intro n inc tvs e
    unfold bind_tvar
    by_cases h : tvs = 0
    · rw [if_pos h, h, Nat.add_zero]
    · rw [if_neg h]; rfl
  · intro tvs e
    unfold bind_tvar
    by_cases h : tvs = 0
    · rw [if_pos h]
    · rw [if_neg h]; rfl
  · intro targs tvs e
    unfold bind_tvar
    by_cases h : tvs = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; rfl

/- HOL4: Theorem bind_tvar0[simp]:
 !x. bind_tvar 0 x = x -/
theorem bind_tvar0 : ∀ (x : tenv_val_exp), bind_tvar 0 x = x := by
  intro x; rfl

/- HOL4: Theorem tveLookup_subst_none:
 !n inc e.
 tveLookup n inc (deBruijn_subst_tenvE targs e) = NONE ⇔
 tveLookup n inc e = NONE
  (free `targs` quantified first) -/
theorem tveLookup_subst_none :
    ∀ (targs : List t), ∀ (n : mlstring) (inc : Nat) (e : tenv_val_exp),
      tveLookup n inc (deBruijn_subst_tenvE targs e) = none ↔ tveLookup n inc e = none := by
  intro targs n inc e
  induction e generalizing inc with
  | Empty => exact Iff.rfl
  | Bind_tvar tvs e ih => simp only [deBruijn_subst_tenvE, tveLookup]; exact ih _
  | Bind_name n' tvs ty e ih =>
    simp only [deBruijn_subst_tenvE, tveLookup]
    by_cases h : n' = n
    · rw [if_pos h, if_pos h]; simp
    · rw [if_neg h, if_neg h]; exact ih _

/- HOL4: Theorem tveLookup_db_merge_none:
 !n inc e1 e2.
  tveLookup n inc (db_merge e1 e2) = NONE
  ⇔
  tveLookup n inc e1 = NONE ∧ tveLookup n (num_tvs e1 + inc) e2 = NONE -/
theorem tveLookup_db_merge_none :
    ∀ (n : mlstring) (inc : Nat) (e1 e2 : tenv_val_exp),
      tveLookup n inc (db_merge e1 e2) = none ↔
        tveLookup n inc e1 = none ∧ tveLookup n (num_tvs e1 + inc) e2 = none := by
  intro n inc e1 e2
  induction e1 generalizing inc with
  | Empty => simp [db_merge, tveLookup, num_tvs]
  | Bind_tvar tvs e ih =>
    simp only [db_merge, tveLookup, num_tvs]
    rw [ih, show num_tvs e + (inc + tvs) = tvs + num_tvs e + inc by omega]
  | Bind_name n' tvs ty e ih =>
    simp only [db_merge, tveLookup, num_tvs]
    by_cases h : n' = n
    · rw [if_pos h, if_pos h]; simp
    · rw [if_neg h, if_neg h]; exact ih _

/- HOL4: Theorem tveLookup_inc_none:
 !n inc e.
  tveLookup n inc e = NONE
  ⇔
  tveLookup n 0 e = NONE -/
theorem tveLookup_inc_none :
    ∀ (n : mlstring) (inc : Nat) (e : tenv_val_exp), tveLookup n inc e = none ↔ tveLookup n 0 e = none := by
  intro n inc e
  induction e generalizing inc with
  | Empty => exact Iff.rfl
  | Bind_tvar tvs e ih => simp only [tveLookup]; rw [ih (inc + tvs), ih (0 + tvs)]
  | Bind_name n' tvs ty e ih =>
    simp only [tveLookup]
    by_cases h : n' = n
    · rw [if_pos h, if_pos h]; simp
    · rw [if_neg h, if_neg h]; exact ih _

/- HOL4: Theorem tveLookup_freevars:
   !n tvs tenvE tvs' t.
    tenv_val_exp_ok tenvE ∧
    num_tvs tenvE = 0 ∧
    tveLookup n tvs tenvE = SOME (tvs',t)
    ⇒
    check_freevars tvs' [] t -/
theorem tveLookup_freevars :
    ∀ (n : mlstring) (tvs : Nat) (tenvE : tenv_val_exp) (tvs' : Nat) (ty : t),
      tenv_val_exp_ok tenvE ∧
      num_tvs tenvE = 0 ∧
      tveLookup n tvs tenvE = some (tvs', ty) →
      check_freevars tvs' [] ty := by
  intro n tvs tenvE tvs' ty
  induction tenvE generalizing tvs with
  | Empty => rintro ⟨_, _, h⟩; cases h
  | Bind_tvar k e ih =>
    rintro ⟨hok, hn, hl⟩
    simp only [tenv_val_exp_ok, num_tvs, tveLookup] at hok hn hl
    exact ih (tvs + k) ⟨hok, by omega, hl⟩
  | Bind_name n' k ty' e ih =>
    rintro ⟨hok, hn, hl⟩
    simp only [tenv_val_exp_ok, num_tvs, tveLookup] at hok hn hl
    by_cases h : n' = n
    · rw [if_pos h] at hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      rw [hn, Nat.add_zero] at hok
      rw [nil_deBruijn_inc k tvs ty' (Or.inl hok.1)]
      exact hok.1
    · rw [if_neg h] at hl
      exact ih tvs ⟨hok.2, hn, hl⟩

/- HOL4: Theorem tveLookup_bvl:
   !x tvs tvs' bindings tenvE.
    tveLookup x tvs (bind_var_list tvs' bindings tenvE)
    =
    case ALOOKUP bindings x of
    | SOME t => SOME (tvs',deBruijn_inc tvs' tvs t)
    | NONE => tveLookup x tvs tenvE -/
theorem tveLookup_bvl :
    ∀ (x : mlstring) (tvs tvs' : Nat) (bindings : List (mlstring × t)) (tenvE : tenv_val_exp),
      tveLookup x tvs (bind_var_list tvs' bindings tenvE) =
        (match ALOOKUP bindings x with
         | some ty => some (tvs', deBruijn_inc tvs' tvs ty)
         | none => tveLookup x tvs tenvE) := by
  intro x tvs tvs' bindings tenvE
  induction bindings with
  | nil => rfl
  | cons p bs ih =>
    obtain ⟨n, ty⟩ := p
    simp only [bind_var_list, tveLookup, ALOOKUP]
    by_cases h : n = x
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; exact ih

/- HOL4: Theorem bind_var_list_append:
 !n te1 te2 te3.
  bind_var_list n (te1++te2) te3 = bind_var_list n te1 (bind_var_list n te2 te3) -/
theorem bind_var_list_append :
    ∀ (n : Nat) (te1 te2 : List (mlstring × t)) (te3 : tenv_val_exp),
      bind_var_list n (te1 ++ te2) te3 = bind_var_list n te1 (bind_var_list n te2 te3) := by
  intro n te1 te2 te3
  induction te1 with
  | nil => rfl
  | cons p bs ih => obtain ⟨x, ty⟩ := p; simp only [List.cons_append, bind_var_list, ih]

/- HOL4: Theorem num_tvs_bind_var_list[simp]:
 !tvs env tenvE. num_tvs (bind_var_list tvs env tenvE) = num_tvs tenvE -/
theorem num_tvs_bind_var_list :
    ∀ (tvs : Nat) (env : List (mlstring × t)) (tenvE : tenv_val_exp),
      num_tvs (bind_var_list tvs env tenvE) = num_tvs tenvE := by
  intro tvs env tenvE
  induction env with
  | nil => rfl
  | cons p bs ih => obtain ⟨x, ty⟩ := p; simp only [bind_var_list, num_tvs, ih]

/- HOL4: Theorem tenv_val_exp_ok_bvl:
 !tenvE env.
  tenv_val_exp_ok tenvE ∧ EVERY (check_freevars (num_tvs tenvE) []) (MAP SND env)
  ⇒
  tenv_val_exp_ok (bind_var_list 0 env tenvE) -/
theorem tenv_val_exp_ok_bvl :
    ∀ (tenvE : tenv_val_exp) (env : List (mlstring × t)),
      tenv_val_exp_ok tenvE ∧ EVERY (check_freevars (num_tvs tenvE) []) (MAP Prod.snd env) →
      tenv_val_exp_ok (bind_var_list 0 env tenvE) := by
  intro tenvE env
  induction env with
  | nil => rintro ⟨h, _⟩; exact h
  | cons p bs ih =>
    obtain ⟨x, ty⟩ := p
    rintro ⟨h1, h2⟩
    simp only [MAP, List.map_cons, EVERY] at h2
    simp only [bind_var_list, tenv_val_exp_ok, num_tvs_bind_var_list, Nat.zero_add]
    exact ⟨h2.1, ih ⟨h1, h2.2⟩⟩

/- HOL4: Theorem tveLookup_subst_some:
   ∀n e targs tvs t inc.
    tveLookup n inc e = SOME (tvs,t)
    ⇒
    tveLookup n inc (deBruijn_subst_tenvE targs e) =
      SOME (tvs, deBruijn_subst (tvs+inc+num_tvs e) (MAP (deBruijn_inc 0 (tvs+inc+num_tvs e)) targs) t) -/
theorem tveLookup_subst_some :
    ∀ (n : mlstring) (e : tenv_val_exp) (targs : List t) (tvs : Nat) (ty : t) (inc : Nat),
      tveLookup n inc e = some (tvs, ty) →
      tveLookup n inc (deBruijn_subst_tenvE targs e) =
        some (tvs, deBruijn_subst (tvs + inc + num_tvs e)
          (MAP (deBruijn_inc 0 (tvs + inc + num_tvs e)) targs) ty) := by
  intro n e targs tvs ty inc
  induction e generalizing inc with
  | Empty => intro h; cases h
  | Bind_tvar k e ih =>
    intro h
    simp only [tveLookup, deBruijn_subst_tenvE, num_tvs] at h ⊢
    rw [ih (inc + k) h, show tvs + (inc + k) + num_tvs e = tvs + inc + (k + num_tvs e) by omega]
  | Bind_name n' k ty' e ih =>
    intro h
    simp only [tveLookup, deBruijn_subst_tenvE, num_tvs] at h ⊢
    by_cases hn : n' = n
    · rw [if_pos hn] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [type_e_subst_lem5.1 ty' k inc (num_tvs e) targs]
    · rw [if_neg hn] at h ⊢
      exact ih inc h

/- HOL4: Theorem num_tvs_db_merge[simp]:
 !e1 e2. num_tvs (db_merge e1 e2) = num_tvs e1 + num_tvs e2 -/
theorem num_tvs_db_merge :
    ∀ (e1 e2 : tenv_val_exp), num_tvs (db_merge e1 e2) = num_tvs e1 + num_tvs e2 := by
  intro e1 e2
  induction e1 with
  | Empty => simp [db_merge, num_tvs]
  | Bind_tvar k e ih => simp only [db_merge, num_tvs, ih]; omega
  | Bind_name n k ty e ih => simp only [db_merge, num_tvs, ih]

/- HOL4: Theorem num_tvs_deBruijn_subst_tenvE[simp]:
 !targs tenvE. num_tvs (deBruijn_subst_tenvE targs tenvE) = num_tvs tenvE -/
theorem num_tvs_deBruijn_subst_tenvE :
    ∀ (targs : List t) (tenvE : tenv_val_exp),
      num_tvs (deBruijn_subst_tenvE targs tenvE) = num_tvs tenvE := by
  intro targs tenvE
  induction tenvE with
  | Empty => rfl
  | Bind_tvar k e ih => simp only [deBruijn_subst_tenvE, num_tvs, ih]
  | Bind_name n k ty e ih => simp only [deBruijn_subst_tenvE, num_tvs, ih]

/- HOL4: Theorem tveLookup_inc_some:
 !n inc e tvs t inc2.
   tveLookup n inc e = SOME (tvs, t)
   ⇒
   ?t'. (t = deBruijn_inc tvs inc t') ∧
        (tveLookup n inc2 e = SOME (tvs, deBruijn_inc tvs inc2 t')) -/
theorem tveLookup_inc_some :
    ∀ (n : mlstring) (inc : Nat) (e : tenv_val_exp) (tvs : Nat) (ty : t) (inc2 : Nat),
      tveLookup n inc e = some (tvs, ty) →
      ∃ t', ty = deBruijn_inc tvs inc t' ∧
        tveLookup n inc2 e = some (tvs, deBruijn_inc tvs inc2 t') := by
  intro n inc e tvs ty inc2
  induction e generalizing inc inc2 with
  | Empty => intro h; cases h
  | Bind_tvar k e ih =>
    intro h
    simp only [tveLookup] at h ⊢
    obtain ⟨t', h1, h2⟩ := ih (inc + k) (inc2 + k) h
    refine ⟨deBruijn_inc tvs k t', ?_, ?_⟩
    · rw [h1, deBruijn_inc_deBruijn_inc]
    · rw [h2, deBruijn_inc_deBruijn_inc]
  | Bind_name n' k ty' e ih =>
    intro h
    simp only [tveLookup] at h ⊢
    by_cases hn : n' = n
    · rw [if_pos hn] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ty', rfl, rfl⟩
    · rw [if_neg hn] at h ⊢
      exact ih inc inc2 h

/- HOL4: Theorem tveLookup_add_inc:
 !x inc tenv tvs t inc2.
  (tveLookup x inc tenv = SOME (tvs,t))
  ⇒
  (tveLookup x (inc2 + inc) tenv = SOME (tvs, deBruijn_inc tvs inc2 t)) -/
theorem tveLookup_add_inc :
    ∀ (x : mlstring) (inc : Nat) (tenv : tenv_val_exp) (tvs : Nat) (ty : t) (inc2 : Nat),
      tveLookup x inc tenv = some (tvs, ty) →
      tveLookup x (inc2 + inc) tenv = some (tvs, deBruijn_inc tvs inc2 ty) := by
  intro x inc tenv tvs ty inc2
  induction tenv generalizing inc with
  | Empty => intro h; cases h
  | Bind_tvar k e ih =>
    intro h
    simp only [tveLookup] at h ⊢
    rw [Nat.add_assoc]; exact ih (inc + k) h
  | Bind_name n' k ty' e ih =>
    intro h
    simp only [tveLookup] at h ⊢
    by_cases hn : n' = x
    · rw [if_pos hn] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [deBruijn_inc_deBruijn_inc]
    · rw [if_neg hn] at h ⊢
      exact ih inc h

theorem _root_.Aux.PD_tveLookup_fv :
    ∀ (e : tenv_val_exp) (n : mlstring) (inc : Nat) (ty : t) (tvs : Nat),
      tenv_val_exp_ok e ∧ tveLookup n inc e = some (tvs, ty) →
      check_freevars (tvs + inc + num_tvs e) [] ty := by
  intro e n inc ty tvs
  induction e generalizing inc with
  | Empty => rintro ⟨_, h⟩; cases h
  | Bind_tvar k e ih =>
    rintro ⟨hok, hl⟩
    simp only [tenv_val_exp_ok, num_tvs, tveLookup] at hok hl ⊢
    rw [show tvs + inc + (k + num_tvs e) = tvs + (inc + k) + num_tvs e by omega]
    exact ih (inc + k) ⟨hok, hl⟩
  | Bind_name n' k ty' e ih =>
    rintro ⟨hok, hl⟩
    simp only [tenv_val_exp_ok, num_tvs, tveLookup] at hok hl ⊢
    by_cases hn : n' = n
    · rw [if_pos hn] at hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have := check_freevars_deBruijn_inc _ [] ty' hok.1 inc k
      rw [show inc + (k + num_tvs e) = k + inc + num_tvs e by omega] at this
      exact this
    · rw [if_neg hn] at hl
      exact ih inc ⟨hok.2, hl⟩

/- HOL4: Theorem tveLookup_freevars_subst:
   !tenvE targs n t inc.
    EVERY (check_freevars (inc + num_tvs tenvE) []) targs ∧
    tveLookup n inc tenvE = SOME (LENGTH targs,t) ∧
    tenv_val_exp_ok tenvE
    ⇒
    check_freevars (inc + num_tvs tenvE) [] (deBruijn_subst 0 targs t) -/
theorem tveLookup_freevars_subst :
    ∀ (tenvE : tenv_val_exp) (targs : List t) (n : mlstring) (ty : t) (inc : Nat),
      EVERY (check_freevars (inc + num_tvs tenvE) []) targs ∧
      tveLookup n inc tenvE = some (LENGTH targs, ty) ∧
      tenv_val_exp_ok tenvE →
      check_freevars (inc + num_tvs tenvE) [] (deBruijn_subst 0 targs ty) := by
  intro tenvE targs n ty inc ⟨h1, h2, h3⟩
  have hc := Aux.PD_tveLookup_fv tenvE n inc ty (LENGTH targs) ⟨h3, h2⟩
  have := check_freevars_subst _ [] ty hc (inc + num_tvs tenvE) targs 0
    ⟨by omega, by rw [Nat.zero_add]; exact h1⟩
  rw [Nat.zero_add] at this
  exact this

/- HOL4: Theorem tenv_val_exp_ok_db_merge:
 !e1 e2. tenv_val_exp_ok (db_merge e1 e2) ⇒ tenv_val_exp_ok e2 -/
theorem tenv_val_exp_ok_db_merge :
    ∀ (e1 e2 : tenv_val_exp), tenv_val_exp_ok (db_merge e1 e2) → tenv_val_exp_ok e2 := by
  intro e1 e2
  induction e1 with
  | Empty => exact id
  | Bind_tvar k e ih => intro h; simp only [db_merge, tenv_val_exp_ok] at h; exact ih h
  | Bind_name n k ty e ih => intro h; simp only [db_merge, tenv_val_exp_ok] at h; exact ih h.2

/- HOL4: Theorem tveLookup_freevars[local]:
  !e n inc t tvs.
  tenv_val_exp_ok e ∧
  tveLookup n inc e = SOME (tvs, t)
  ⇒
  check_freevars (tvs+inc+num_tvs e) [] t
  (Lean name `tveLookup_freevars'`: the name `tveLookup_freevars` is already used by the
  exported theorem of the same name above) -/
theorem tveLookup_freevars' :
    ∀ (e : tenv_val_exp) (n : mlstring) (inc : Nat) (ty : t) (tvs : Nat),
      tenv_val_exp_ok e ∧
      tveLookup n inc e = some (tvs, ty) →
      check_freevars (tvs + inc + num_tvs e) [] ty := Aux.PD_tveLookup_fv

/- HOL4: Theorem tveLookup_no_tvs:
 !tvs l tenv n t.
  tenv_val_exp_ok tenv ∧
  num_tvs tenv = 0
  ⇒
  (tveLookup n tvs tenv = SOME (l,t)
   ⇔
   tveLookup n 0 tenv = SOME (l,t)) -/
theorem tveLookup_no_tvs :
    ∀ (tvs l : Nat) (tenv : tenv_val_exp) (n : mlstring) (ty : t),
      tenv_val_exp_ok tenv ∧
      num_tvs tenv = 0 →
      (tveLookup n tvs tenv = some (l, ty) ↔ tveLookup n 0 tenv = some (l, ty)) := by
  intro tvs l tenv n ty
  induction tenv generalizing tvs with
  | Empty => intro _; exact Iff.rfl
  | Bind_tvar k e ih =>
    rintro ⟨hok, hn⟩
    simp only [tenv_val_exp_ok, num_tvs, tveLookup] at hok hn ⊢
    have hk : k = 0 := by omega
    subst hk
    exact ih (tvs + 0) ⟨hok, by omega⟩
  | Bind_name n' k ty' e ih =>
    rintro ⟨hok, hn⟩
    simp only [tenv_val_exp_ok, num_tvs, tveLookup] at hok hn ⊢
    by_cases h : n' = n
    · rw [if_pos h, if_pos h]
      rw [hn, Nat.add_zero] at hok
      rw [nil_deBruijn_inc k tvs ty' (Or.inl hok.1), nil_deBruijn_inc k 0 ty' (Or.inl hok.1)]
    · rw [if_neg h, if_neg h]
      exact ih tvs ⟨hok.2, hn⟩

/- HOL4: Theorem deBruijn_subst_E_bvl:
 !tenv1 tenv2 tvs.
  deBruijn_subst_tenvE targs (bind_var_list tvs tenv1 tenv2)
  =
  bind_var_list tvs
          (MAP (\(x,t). (x, deBruijn_subst (tvs + num_tvs tenv2) (MAP (deBruijn_inc 0 (tvs + num_tvs tenv2)) targs) t)) tenv1)
          (deBruijn_subst_tenvE targs tenv2)
  (free `targs` quantified first) -/
theorem deBruijn_subst_E_bvl :
    ∀ (targs : List t), ∀ (tenv1 : List (mlstring × t)) (tenv2 : tenv_val_exp) (tvs : Nat),
      deBruijn_subst_tenvE targs (bind_var_list tvs tenv1 tenv2) =
        bind_var_list tvs
          (MAP (fun (x, ty) => (x, deBruijn_subst (tvs + num_tvs tenv2)
            (MAP (deBruijn_inc 0 (tvs + num_tvs tenv2)) targs) ty)) tenv1)
          (deBruijn_subst_tenvE targs tenv2) := by
  intro targs tenv1 tenv2 tvs
  induction tenv1 with
  | nil => rfl
  | cons p bs ih =>
    obtain ⟨x, ty⟩ := p
    simp only [bind_var_list, deBruijn_subst_tenvE, num_tvs_bind_var_list, MAP, List.map_cons]
    rw [← ih]

/- HOL4: Theorem db_merge_bvl:
 !tenv1 tenv2 tenv3 tvs.
  db_merge (bind_var_list tvs tenv1 tenv2) tenv3
  =
  bind_var_list tvs tenv1 (db_merge tenv2 tenv3) -/
theorem db_merge_bvl :
    ∀ (tenv1 : List (mlstring × t)) (tenv2 tenv3 : tenv_val_exp) (tvs : Nat),
      db_merge (bind_var_list tvs tenv1 tenv2) tenv3 = bind_var_list tvs tenv1 (db_merge tenv2 tenv3) := by
  intro tenv1 tenv2 tenv3 tvs
  induction tenv1 with
  | nil => rfl
  | cons p bs ih => obtain ⟨x, ty⟩ := p; simp only [bind_var_list, db_merge, ih]

/- HOL4: Theorem tveLookup_db_merge_some:
   !n inc tenvE1 tenvE2 tvs t.
    tveLookup n inc (db_merge tenvE1 tenvE2) = SOME (tvs,t)
    ⇔
    tveLookup n inc tenvE1 = SOME (tvs,t) ∨
    (tveLookup n inc tenvE1 = NONE ∧
     tveLookup n (num_tvs tenvE1 + inc) tenvE2 = SOME (tvs, t)) -/
theorem tveLookup_db_merge_some :
    ∀ (n : mlstring) (inc : Nat) (tenvE1 tenvE2 : tenv_val_exp) (tvs : Nat) (ty : t),
      tveLookup n inc (db_merge tenvE1 tenvE2) = some (tvs, ty) ↔
        tveLookup n inc tenvE1 = some (tvs, ty) ∨
        (tveLookup n inc tenvE1 = none ∧
         tveLookup n (num_tvs tenvE1 + inc) tenvE2 = some (tvs, ty)) := by
  intro n inc tenvE1 tenvE2 tvs ty
  induction tenvE1 generalizing inc with
  | Empty => simp [db_merge, tveLookup, num_tvs]
  | Bind_tvar k e ih =>
    simp only [db_merge, tveLookup, num_tvs]
    rw [ih, show num_tvs e + (inc + k) = k + num_tvs e + inc by omega]
  | Bind_name n' k ty' e ih =>
    simp only [db_merge, tveLookup, num_tvs]
    by_cases h : n' = n
    · rw [if_pos h, if_pos h]; simp
    · rw [if_neg h, if_neg h]; exact ih _

/- HOL4: Theorem type_op_cases (derived theorem; saved statement):
  type_op op ts t3 ⇔
  (∃a ty. op = Arith a ty ∧ EVERY (λarg. arg = t_of ty) ts ∧ t3 = t_of ty ∧ supported_arith a ty = SOME (LENGTH ts)) ∨
  (∃ty1 ty2. op = FromTo ty1 ty2 ∧ ts = [t_of ty1] ∧ t3 = t_of ty2 ∧ supported_conversion ty1 ty2) ∨
  (∃t1'. op = Equality ∧ ts = [t1'; t1'] ∧ t3 = Tapp [] Tbool_num) ∨
  (∃t1''. op = PolyCompare ∧ ts = [t1''; t1''] ∧ t3 = Tapp [] Tint_num) ∨
  (∃t1'³'. op = PtrEq ∧ ts = [t1'³'; t1'³'] ∧ t3 = Tapp [] Tbool_num) ∨
  (∃test ty'. op = Test test ty' ∧ ts = [t_of ty'; t_of ty'] ∧ t3 = Tapp [] Tbool_num ∧ supported_test test ty') ∨
  (∃t2. op = Opapp ∧ ts = [Tapp [t2; t3] Tfn_num; t2]) ∨
  (∃t2'⁵'. op = Opassign ∧ ts = [Tapp [t2'⁵'] Tref_num; t2'⁵'] ∧ t3 = Tapp [] Ttup_num) ∨
  (∃t1'⁷'. op = Opref ∧ ts = [t1'⁷'] ∧ t3 = Tapp [t1'⁷'] Tref_num) ∨ op = Opderef ∧ ts = [Tapp [t3] Tref_num] ∨
  op = Aw8alloc ∧ ts = [Tapp [] Tint_num; Tapp [] Tword8_num] ∧ t3 = Tapp [] Tword8array_num ∨
  op = Aw8sub ∧ ts = [Tapp [] Tword8array_num; Tapp [] Tint_num] ∧ t3 = Tapp [] Tword8_num ∨
  op = Aw8length ∧ ts = [Tapp [] Tword8array_num] ∧ t3 = Tapp [] Tint_num ∨
  op = Aw8ScanEq ∧ ts = [Tapp [] Tint_num; Tapp [] Tint_num; Tapp [] Tword8_num; Tapp [] Tword8array_num] ∧
  t3 = Tapp [] Tint_num ∨
  op = Aw8ScanNeq ∧ ts = [Tapp [] Tint_num; Tapp [] Tint_num; Tapp [] Tword8_num; Tapp [] Tword8array_num] ∧
  t3 = Tapp [] Tint_num ∨
  op = Aw8update ∧ ts = [Tapp [] Tword8array_num; Tapp [] Tint_num; Tapp [] Tword8_num] ∧ t3 = Tapp [] Ttup_num ∨
  op = Aw8subBit ∧ ts = [Tapp [] Tword8array_num; Tapp [] Tint_num] ∧ t3 = Tapp [] Tbool_num ∨
  op = Aw8updateBit ∧ ts = [Tapp [] Tword8array_num; Tapp [] Tint_num; Tapp [] Tbool_num] ∧ t3 = Tapp [] Ttup_num ∨
  op = CopyStrStr ∧ ts = [Tapp [] Tstring_num; Tapp [] Tint_num; Tapp [] Tint_num] ∧ t3 = Tapp [] Tstring_num ∨
  op = CopyStrAw8 ∧
  ts = [Tapp [] Tstring_num; Tapp [] Tint_num; Tapp [] Tint_num; Tapp [] Tword8array_num; Tapp [] Tint_num] ∧
  t3 = Tapp [] Ttup_num ∨
  op = CopyAw8Str ∧ ts = [Tapp [] Tword8array_num; Tapp [] Tint_num; Tapp [] Tint_num] ∧ t3 = Tapp [] Tstring_num ∨
  op = CopyAw8Aw8 ∧
  ts = [Tapp [] Tword8array_num; Tapp [] Tint_num; Tapp [] Tint_num; Tapp [] Tword8array_num; Tapp [] Tint_num] ∧
  t3 = Tapp [] Ttup_num ∨
  (∃a. op = CopyVecVec ∧ ts = [Tapp [a] Tvector_num; Tapp [] Tint_num; Tapp [] Tint_num] ∧ t3 = Tapp [a] Tvector_num) ∨
  (∃a. op = CopyVecArr ∧
       ts = [Tapp [a] Tvector_num; Tapp [] Tint_num; Tapp [] Tint_num; Tapp [a] Tarray_num; Tapp [] Tint_num] ∧
       t3 = Tapp [] Ttup_num) ∨
  (∃a. op = CopyArrVec ∧ ts = [Tapp [a] Tarray_num; Tapp [] Tint_num; Tapp [] Tint_num] ∧ t3 = Tapp [a] Tvector_num) ∨
  (∃a. op = CopyArrArr ∧
       ts = [Tapp [a] Tarray_num; Tapp [] Tint_num; Tapp [] Tint_num; Tapp [a] Tarray_num; Tapp [] Tint_num] ∧
       t3 = Tapp [] Ttup_num) ∨ op = Implode ∧ ts = [Tapp [Tapp [] Tchar_num] Tlist_num] ∧ t3 = Tapp [] Tstring_num ∨
  op = Explode ∧ ts = [Tapp [] Tstring_num] ∧ t3 = Tapp [Tapp [] Tchar_num] Tlist_num ∨
  op = Strsub ∧ ts = [Tapp [] Tstring_num; Tapp [] Tint_num] ∧ t3 = Tapp [] Tchar_num ∨
  op = Strlen ∧ ts = [Tapp [] Tstring_num] ∧ t3 = Tapp [] Tint_num ∨
  op = StrScanEq ∧ ts = [Tapp [] Tint_num; Tapp [] Tint_num; Tapp [] Tchar_num; Tapp [] Tstring_num] ∧
  t3 = Tapp [] Tint_num ∨
  op = StrScanNeq ∧ ts = [Tapp [] Tint_num; Tapp [] Tint_num; Tapp [] Tchar_num; Tapp [] Tstring_num] ∧
  t3 = Tapp [] Tint_num ∨ op = Strcat ∧ ts = [Tapp [Tapp [] Tstring_num] Tlist_num] ∧ t3 = Tapp [] Tstring_num ∨
  (∃t1'³²'. op = VfromList ∧ ts = [Tapp [t1'³²'] Tlist_num] ∧ t3 = Tapp [t1'³²'] Tvector_num) ∨
  op = Vsub ∧ ts = [Tapp [t3] Tvector_num; Tapp [] Tint_num] ∨
  (∃t1'³⁴'. op = Vlength ∧ ts = [Tapp [t1'³⁴'] Tvector_num] ∧ t3 = Tapp [] Tint_num) ∨
  (∃t2'²⁵'. op = Aalloc ∧ ts = [Tapp [] Tint_num; t2'²⁵'] ∧ t3 = Tapp [t2'²⁵'] Tarray_num) ∨
  (∃t2. op = AallocEmpty ∧ ts = [Tapp [] Ttup_num] ∧ t3 = Tapp [t2] Tarray_num) ∨
  op = Asub ∧ ts = [Tapp [t3] Tarray_num; Tapp [] Tint_num] ∨
  (∃t1'³⁸'. op = Alength ∧ ts = [Tapp [t1'³⁸'] Tarray_num] ∧ t3 = Tapp [] Tint_num) ∨
  (∃t3'¹⁴'. op = Aupdate ∧ ts = [Tapp [t3'¹⁴'] Tarray_num; Tapp [] Tint_num; t3'¹⁴'] ∧ t3 = Tapp [] Ttup_num) ∨
  (∃t1'⁴²'. op = ListAppend ∧ ts = [Tapp [t1'⁴²'] Tlist_num; Tapp [t1'⁴²'] Tlist_num] ∧ t3 = Tapp [t1'⁴²'] Tlist_num) ∨
  op = ConfigGC ∧ ts = [Tapp [] Tint_num; Tapp [] Tint_num] ∧ t3 = Tapp [] Ttup_num ∨
  ∃n. op = FFI n ∧ ts = [Tapp [] Tstring_num; Tapp [] Tword8array_num] ∧ t3 = Tapp [] Ttup_num
  (Lean: free `op ts t3` quantified first, the variable `op` is written `o`; the bound variables
  with superscript primes are renamed) -/
theorem type_op_cases :
    ∀ (o : op) (ts : List t) (t3 : t),
      type_op o ts t3 ↔
      (∃ a ty, o = Arith a ty ∧ EVERY (fun arg => arg = t_of ty) ts ∧ t3 = t_of ty ∧
        supported_arith a ty = some (LENGTH ts)) ∨
      (∃ ty1 ty2, o = FromTo ty1 ty2 ∧ ts = [t_of ty1] ∧ t3 = t_of ty2 ∧ supported_conversion ty1 ty2) ∨
      (∃ t1', o = Equality ∧ ts = [t1', t1'] ∧ t3 = Tapp [] Tbool_num) ∨
      (∃ t1'', o = PolyCompare ∧ ts = [t1'', t1''] ∧ t3 = Tapp [] Tint_num) ∨
      (∃ t1_3, o = PtrEq ∧ ts = [t1_3, t1_3] ∧ t3 = Tapp [] Tbool_num) ∨
      (∃ tst ty', o = Test tst ty' ∧ ts = [t_of ty', t_of ty'] ∧ t3 = Tapp [] Tbool_num ∧
        supported_test tst ty') ∨
      (∃ t2, o = Opapp ∧ ts = [Tapp [t2, t3] Tfn_num, t2]) ∨
      (∃ t2_5, o = Opassign ∧ ts = [Tapp [t2_5] Tref_num, t2_5] ∧ t3 = Tapp [] Ttup_num) ∨
      (∃ t1_7, o = Opref ∧ ts = [t1_7] ∧ t3 = Tapp [t1_7] Tref_num) ∨ o = Opderef ∧ ts = [Tapp [t3] Tref_num] ∨
      o = Aw8alloc ∧ ts = [Tapp [] Tint_num, Tapp [] Tword8_num] ∧ t3 = Tapp [] Tword8array_num ∨
      o = Aw8sub ∧ ts = [Tapp [] Tword8array_num, Tapp [] Tint_num] ∧ t3 = Tapp [] Tword8_num ∨
      o = Aw8length ∧ ts = [Tapp [] Tword8array_num] ∧ t3 = Tapp [] Tint_num ∨
      o = Aw8ScanEq ∧ ts = [Tapp [] Tint_num, Tapp [] Tint_num, Tapp [] Tword8_num, Tapp [] Tword8array_num] ∧
        t3 = Tapp [] Tint_num ∨
      o = Aw8ScanNeq ∧ ts = [Tapp [] Tint_num, Tapp [] Tint_num, Tapp [] Tword8_num, Tapp [] Tword8array_num] ∧
        t3 = Tapp [] Tint_num ∨
      o = Aw8update ∧ ts = [Tapp [] Tword8array_num, Tapp [] Tint_num, Tapp [] Tword8_num] ∧
        t3 = Tapp [] Ttup_num ∨
      o = Aw8subBit ∧ ts = [Tapp [] Tword8array_num, Tapp [] Tint_num] ∧ t3 = Tapp [] Tbool_num ∨
      o = Aw8updateBit ∧ ts = [Tapp [] Tword8array_num, Tapp [] Tint_num, Tapp [] Tbool_num] ∧
        t3 = Tapp [] Ttup_num ∨
      o = CopyStrStr ∧ ts = [Tapp [] Tstring_num, Tapp [] Tint_num, Tapp [] Tint_num] ∧
        t3 = Tapp [] Tstring_num ∨
      o = CopyStrAw8 ∧
        ts = [Tapp [] Tstring_num, Tapp [] Tint_num, Tapp [] Tint_num, Tapp [] Tword8array_num,
              Tapp [] Tint_num] ∧
        t3 = Tapp [] Ttup_num ∨
      o = CopyAw8Str ∧ ts = [Tapp [] Tword8array_num, Tapp [] Tint_num, Tapp [] Tint_num] ∧
        t3 = Tapp [] Tstring_num ∨
      o = CopyAw8Aw8 ∧
        ts = [Tapp [] Tword8array_num, Tapp [] Tint_num, Tapp [] Tint_num, Tapp [] Tword8array_num,
              Tapp [] Tint_num] ∧
        t3 = Tapp [] Ttup_num ∨
      (∃ a, o = CopyVecVec ∧ ts = [Tapp [a] Tvector_num, Tapp [] Tint_num, Tapp [] Tint_num] ∧
        t3 = Tapp [a] Tvector_num) ∨
      (∃ a, o = CopyVecArr ∧
        ts = [Tapp [a] Tvector_num, Tapp [] Tint_num, Tapp [] Tint_num, Tapp [a] Tarray_num,
              Tapp [] Tint_num] ∧
        t3 = Tapp [] Ttup_num) ∨
      (∃ a, o = CopyArrVec ∧ ts = [Tapp [a] Tarray_num, Tapp [] Tint_num, Tapp [] Tint_num] ∧
        t3 = Tapp [a] Tvector_num) ∨
      (∃ a, o = CopyArrArr ∧
        ts = [Tapp [a] Tarray_num, Tapp [] Tint_num, Tapp [] Tint_num, Tapp [a] Tarray_num,
              Tapp [] Tint_num] ∧
        t3 = Tapp [] Ttup_num) ∨
      o = Implode ∧ ts = [Tapp [Tapp [] Tchar_num] Tlist_num] ∧ t3 = Tapp [] Tstring_num ∨
      o = Explode ∧ ts = [Tapp [] Tstring_num] ∧ t3 = Tapp [Tapp [] Tchar_num] Tlist_num ∨
      o = Strsub ∧ ts = [Tapp [] Tstring_num, Tapp [] Tint_num] ∧ t3 = Tapp [] Tchar_num ∨
      o = Strlen ∧ ts = [Tapp [] Tstring_num] ∧ t3 = Tapp [] Tint_num ∨
      o = StrScanEq ∧ ts = [Tapp [] Tint_num, Tapp [] Tint_num, Tapp [] Tchar_num, Tapp [] Tstring_num] ∧
        t3 = Tapp [] Tint_num ∨
      o = StrScanNeq ∧ ts = [Tapp [] Tint_num, Tapp [] Tint_num, Tapp [] Tchar_num, Tapp [] Tstring_num] ∧
        t3 = Tapp [] Tint_num ∨
      o = Strcat ∧ ts = [Tapp [Tapp [] Tstring_num] Tlist_num] ∧ t3 = Tapp [] Tstring_num ∨
      (∃ t1_32, o = VfromList ∧ ts = [Tapp [t1_32] Tlist_num] ∧ t3 = Tapp [t1_32] Tvector_num) ∨
      o = Vsub ∧ ts = [Tapp [t3] Tvector_num, Tapp [] Tint_num] ∨
      (∃ t1_34, o = Vlength ∧ ts = [Tapp [t1_34] Tvector_num] ∧ t3 = Tapp [] Tint_num) ∨
      (∃ t2_25, o = Aalloc ∧ ts = [Tapp [] Tint_num, t2_25] ∧ t3 = Tapp [t2_25] Tarray_num) ∨
      (∃ t2, o = AallocEmpty ∧ ts = [Tapp [] Ttup_num] ∧ t3 = Tapp [t2] Tarray_num) ∨
      o = Asub ∧ ts = [Tapp [t3] Tarray_num, Tapp [] Tint_num] ∨
      (∃ t1_38, o = Alength ∧ ts = [Tapp [t1_38] Tarray_num] ∧ t3 = Tapp [] Tint_num) ∨
      (∃ t3_14, o = Aupdate ∧ ts = [Tapp [t3_14] Tarray_num, Tapp [] Tint_num, t3_14] ∧
        t3 = Tapp [] Ttup_num) ∨
      (∃ t1_42, o = ListAppend ∧ ts = [Tapp [t1_42] Tlist_num, Tapp [t1_42] Tlist_num] ∧
        t3 = Tapp [t1_42] Tlist_num) ∨
      o = ConfigGC ∧ ts = [Tapp [] Tint_num, Tapp [] Tint_num] ∧ t3 = Tapp [] Ttup_num ∨
      ∃ n, o = FFI n ∧ ts = [Tapp [] Tstring_num, Tapp [] Tword8array_num] ∧ t3 = Tapp [] Ttup_num := by
  intro o ts t3
  constructor
  · intro h
    unfold type_op at h
    split at h <;>
      first
      | exact h.elim
      | (try simp only [Tfn, Tbool, Tint, Tref, Ttup, Tword8, Tword8array, Tstring, Tchar, Tlist,
            Tvector, Tarray] at h ⊢
         simp_all
         try exact ⟨_, _, ⟨rfl, rfl⟩, by
           first | exact ⟨h.1 ▸ h.2.2.1, h.2.2.2⟩ | simp_all⟩)
  · simp only [or_imp, forall_exists_index, and_imp]
    repeat' apply And.intro
    all_goals
      intros
      subst_vars
      simp_all [type_op, Tfn, Tbool, Tint, Tref, Ttup, Tword8, Tword8array, Tstring, Tchar, Tlist,
        Tvector, Tarray]

theorem _root_.Aux.PD_cf_tapp (d : Nat) (tvs : List mlstring) (ts : List t) (tn : type_ident) :
    check_freevars d tvs (Tapp ts tn) ↔ EVERY (check_freevars d tvs) ts := by
  rw [check_freevars]

theorem _root_.Aux.PD_EVERY_append {α : Type} (P : α → Prop) (l1 l2 : List α) :
    EVERY P (l1 ++ l2) ↔ EVERY P l1 ∧ EVERY P l2 := by
  simp only [Aux.PD_EVERY_iff, List.mem_append]
  constructor
  · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h1 x hx
    · exact h2 x hx

mutual
theorem _root_.Aux.PD_tp_fv : ∀ {tvs : Nat} {tenv : type_env} {p : pat} {ty : t}
    {bs : List (varN × t)}, type_p tvs tenv p ty bs →
      check_freevars tvs [] ty ∧ EVERY (check_freevars tvs []) (MAP Prod.snd bs)
  | _, _, _, _, _, .pany h => ⟨h, trivial⟩
  | _, _, _, _, _, .pvar h => ⟨h, h, trivial⟩
  | _, _, _, _, _, .plit_int => ⟨by rw [Tint, Aux.PD_cf_tapp]; trivial, trivial⟩
  | _, _, _, _, _, .plit_char => ⟨by rw [Tchar, Aux.PD_cf_tapp]; trivial, trivial⟩
  | _, _, _, _, _, .plit_str => ⟨by rw [Tstring, Aux.PD_cf_tapp]; trivial, trivial⟩
  | _, _, _, _, _, .plit_word8 => ⟨by rw [Tword8, Aux.PD_cf_tapp]; trivial, trivial⟩
  | _, _, _, _, _, .plit_word64 => ⟨by rw [Tword64, Aux.PD_cf_tapp]; trivial, trivial⟩
  | _, _, _, _, _, .pcon_some h1 _ hps _ =>
    ⟨by rw [Aux.PD_cf_tapp]; exact h1, (Aux.PD_tps_fv hps).2⟩
  | _, _, _, _, _, .pcon_none hps =>
    ⟨by rw [Ttup, Aux.PD_cf_tapp]; exact (Aux.PD_tps_fv hps).1, (Aux.PD_tps_fv hps).2⟩
  | _, _, _, _, _, .pref h =>
    ⟨by rw [Tref, Aux.PD_cf_tapp]; exact ⟨(Aux.PD_tp_fv h).1, trivial⟩, (Aux.PD_tp_fv h).2⟩
  | _, _, _, _, _, .pas h =>
    ⟨(Aux.PD_tp_fv h).1, by
      simp only [MAP, List.map_append, Aux.PD_EVERY_append]
      exact ⟨(Aux.PD_tp_fv h).2, (Aux.PD_tp_fv h).1, trivial⟩⟩
  | _, _, _, _, _, .ptannot _ _ h => Aux.PD_tp_fv h
theorem _root_.Aux.PD_tps_fv : ∀ {tvs : Nat} {tenv : type_env} {ps : List pat} {ts : List t}
    {bs : List (varN × t)}, type_ps tvs tenv ps ts bs →
      EVERY (check_freevars tvs []) ts ∧ EVERY (check_freevars tvs []) (MAP Prod.snd bs)
  | _, _, _, _, _, .nil => ⟨trivial, trivial⟩
  | _, _, _, _, _, .cons hp hps =>
    ⟨⟨(Aux.PD_tp_fv hp).1, (Aux.PD_tps_fv hps).1⟩, by
      simp only [MAP, List.map_append, Aux.PD_EVERY_append]
      exact ⟨(Aux.PD_tps_fv hps).2, (Aux.PD_tp_fv hp).2⟩⟩
end

mutual
theorem _root_.Aux.PD_tp_indep : ∀ {tvs : Nat} {tenv : type_env} {p : pat} {ty : t}
    {bs : List (varN × t)}, type_p tvs tenv p ty bs →
      ∀ (V : tenv_val), type_p tvs { tenv with v := V } p ty bs
  | _, _, _, _, _, .pany h, _ => .pany h
  | _, _, _, _, _, .pvar h, _ => .pvar h
  | _, _, _, _, _, .plit_int, _ => .plit_int
  | _, _, _, _, _, .plit_char, _ => .plit_char
  | _, _, _, _, _, .plit_str, _ => .plit_str
  | _, _, _, _, _, .plit_word8, _ => .plit_word8
  | _, _, _, _, _, .plit_word64, _ => .plit_word64
  | _, _, _, _, _, .pcon_some h1 h2 hps hl, V => .pcon_some h1 h2 (Aux.PD_tps_indep hps V) hl
  | _, _, _, _, _, .pcon_none hps, V => .pcon_none (Aux.PD_tps_indep hps V)
  | _, _, _, _, _, .pref h, V => .pref (Aux.PD_tp_indep h V)
  | _, _, _, _, _, .pas h, V => .pas (Aux.PD_tp_indep h V)
  | _, _, _, _, _, .ptannot h1 h2 h, V => .ptannot h1 h2 (Aux.PD_tp_indep h V)
theorem _root_.Aux.PD_tps_indep : ∀ {tvs : Nat} {tenv : type_env} {ps : List pat} {ts : List t}
    {bs : List (varN × t)}, type_ps tvs tenv ps ts bs →
      ∀ (V : tenv_val), type_ps tvs { tenv with v := V } ps ts bs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons hp hps, V => .cons (Aux.PD_tp_indep hp V) (Aux.PD_tps_indep hps V)
end

theorem _root_.Aux.PD_ok_bvl (tvs : Nat) :
    ∀ (l : List (varN × t)) (E : tenv_val_exp),
      EVERY (check_freevars (tvs + num_tvs E) []) (MAP Prod.snd l) → tenv_val_exp_ok E →
      tenv_val_exp_ok (bind_var_list tvs l E)
  | [], E, _, h => h
  | (x, ty) :: l, E, h1, h2 => by
    simp only [MAP, List.map_cons, EVERY] at h1
    simp only [bind_var_list, tenv_val_exp_ok, num_tvs_bind_var_list]
    exact ⟨h1.1, Aux.PD_ok_bvl tvs l E h1.2 h2⟩

theorem _root_.Aux.PD_EVERY_mono {α : Type} {P Q : α → Prop} (h : ∀ x, P x → Q x) {l : List α}
    (hl : EVERY P l) : EVERY Q l := by
  rw [Aux.PD_EVERY_iff] at hl ⊢
  exact fun x hx => h x (hl x hx)

/- HOL4: Theorem type_ps_length:
 ∀tvs tenvC ps ts tenv.
  type_ps tvs tenvC ps ts tenv ⇒ (LENGTH ps = LENGTH ts) -/
theorem type_ps_length :
    ∀ (tvs : Nat) (tenvC : type_env) (ps : List pat) (ts : List t) (tenv : List (varN × t)),
      type_ps tvs tenvC ps ts tenv → LENGTH ps = LENGTH ts := by
  intro tvs tenvC ps
  induction ps with
  | nil => intro ts tenv h; cases h; rfl
  | cons p ps ih =>
    intro ts tenv h
    cases h with
    | cons _ h2 => simp only [LENGTH, List.length_cons]; exact congrArg (· + 1) (ih _ _ h2)

/- HOL4: Theorem type_p_freevars:
 (!tvs tenvC p t env'.
   type_p tvs tenvC p t env' ⇒
   check_freevars tvs [] t ∧
   EVERY (check_freevars tvs []) (MAP SND env')) ∧
 (!tvs tenvC ps ts env'.
   type_ps tvs tenvC ps ts env' ⇒
   EVERY (check_freevars tvs []) ts ∧
   EVERY (check_freevars tvs []) (MAP SND env')) -/
theorem type_p_freevars :
    (∀ (tvs : Nat) (tenvC : type_env) (p : pat) (ty : t) (env' : List (varN × t)),
      type_p tvs tenvC p ty env' →
      check_freevars tvs [] ty ∧
      EVERY (check_freevars tvs []) (MAP Prod.snd env')) ∧
    (∀ (tvs : Nat) (tenvC : type_env) (ps : List pat) (ts : List t) (env' : List (varN × t)),
      type_ps tvs tenvC ps ts env' →
      EVERY (check_freevars tvs []) ts ∧
      EVERY (check_freevars tvs []) (MAP Prod.snd env')) := by
  exact ⟨fun _ _ _ _ _ h => Aux.PD_tp_fv h, fun _ _ _ _ _ h => Aux.PD_tps_fv h⟩

theorem _root_.Aux.PD_tp_subst {n : Nat} {tenv : type_env} (inc tvs : Nat) (targs : List t)
    (hab : tenv_abbrev_ok tenv.t) (hc : tenv_ctor_ok tenv.c) (hn : n = inc + LENGTH targs)
    (he : EVERY (check_freevars tvs []) targs) {p : pat} {ty : t} {bs : List (varN × t)}
    (h : type_p n tenv p ty bs) :
    type_p (inc + tvs) tenv p (deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs) ty)
      (MAP (fun (x, ty) => (x, deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs) ty)) bs) := by
  refine @type_p.rec n tenv
    (fun p ty bs _ => type_p (inc + tvs) tenv p (deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs) ty)
      (MAP (fun (x, ty) => (x, deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs) ty)) bs))
    (fun ps ts bs _ => type_ps (inc + tvs) tenv ps
      (MAP (deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs)) ts)
      (MAP (fun (x, ty) => (x, deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs) ty)) bs))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p ty bs h
  · intro ty hcf
    exact type_p.pany (check_freevars_lem n [] ty hcf targs inc tvs ⟨hn, he⟩)
  · intro _ ty hcf
    exact type_p.pvar (check_freevars_lem n [] ty hcf targs inc tvs ⟨hn, he⟩)
  · intro _; rw [Tint, deBruijn_subst]; exact type_p.plit_int
  · intro _; rw [Tchar, deBruijn_subst]; exact type_p.plit_char
  · intro _; rw [Tstring, deBruijn_subst]; exact type_p.plit_str
  · intro _; rw [Tword8, deBruijn_subst]; exact type_p.plit_word8
  · intro _; rw [Tword64, deBruijn_subst]; exact type_p.plit_word64
  · intro cn ps ts tvs' tn ts' bindings h1 h2 _ h4 ih
    rw [deBruijn_subst]
    refine type_p.pcon_some (tvs' := tvs') (ts := ts) ?_ ?_ ?_ h4
    · rw [Aux.PD_EVERY_iff]
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact check_freevars_lem n [] z ((Aux.PD_EVERY_iff _ _).1 h1 z hz) targs inc tvs ⟨hn, he⟩
    · simp only [MAP, LENGTH, List.length_map]
      exact h2
    · have hts : EVERY (check_freevars 0 tvs') ts := hc cn (tvs', ts, tn) h4
      have e := type_subst_deBruijn_subst_list (α := Unit) (β := Unit) () tvs' () ts'
        (MAP (deBruijn_inc 0 inc) targs) ts inc ⟨h2.symm, hts⟩
      rw [← e]
      exact ih
  · intro _ ts _ _ ih
    rw [Ttup, deBruijn_subst]
    exact type_p.pcon_none ih
  · intro _ ty _ _ ih
    rw [Tref, deBruijn_subst]
    exact type_p.pref ih
  · intro _ _ _ _ _ ih
    simp only [MAP, List.map_append]
    exact type_p.pas ih
  · intro _ ty _ h1 h2 _ ih
    have hcf : check_freevars inc [] (type_name_subst tenv.t ty) :=
      check_freevars_type_name_subst [] ty inc tenv.t ⟨hab, h2, h1⟩
    have e := nil_deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs) _ hcf
    rw [e] at ih ⊢
    exact type_p.ptannot h1 h2 ih
  · exact type_ps.nil
  · intro _ _ _ _ _ _ _ _ ih1 ih2
    simp only [MAP, List.map_append, List.map_cons]
    exact type_ps.cons ih1 ih2

theorem _root_.Aux.PD_tps_subst {n : Nat} {tenv : type_env} (inc tvs : Nat) (targs : List t)
    (hab : tenv_abbrev_ok tenv.t) (hc : tenv_ctor_ok tenv.c) (hn : n = inc + LENGTH targs)
    (he : EVERY (check_freevars tvs []) targs) :
    ∀ {ps : List pat} {ts : List t} {bs : List (varN × t)}, type_ps n tenv ps ts bs →
    type_ps (inc + tvs) tenv ps (MAP (deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs)) ts)
      (MAP (fun (x, ty) => (x, deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs) ty)) bs)
  | [], _, _, h => by cases h; exact type_ps.nil
  | _ :: _, _, _, h => by
    cases h with
    | cons h1 h2 =>
      simp only [MAP, List.map_append, List.map_cons]
      exact type_ps.cons (Aux.PD_tp_subst inc tvs targs hab hc hn he h1)
        (Aux.PD_tps_subst inc tvs targs hab hc hn he h2)

/- HOL4: Theorem type_p_subst:
 (!n tenv p t new_bindings. type_p n tenv p t new_bindings ⇒
    !targs' inc tvs targs.
    tenv_abbrev_ok tenv.t ∧
    tenv_ctor_ok tenv.c ∧
    (n = inc + LENGTH targs) ∧
    EVERY (check_freevars tvs []) targs ∧
    (targs' = MAP (deBruijn_inc 0 inc) targs)
    ⇒
    type_p (inc + tvs) tenv
           p
           (deBruijn_subst inc targs' t)
           (MAP (\(x,t). (x, deBruijn_subst inc targs' t)) new_bindings)) ∧
 (!n tenv ps ts new_bindings. type_ps n tenv ps ts new_bindings ⇒
    !targs' inc targs tvs.
    tenv_abbrev_ok tenv.t ∧
    tenv_ctor_ok tenv.c ∧
    (n = inc + LENGTH targs) ∧
    EVERY (check_freevars tvs []) targs ∧
    (targs' = MAP (deBruijn_inc 0 inc) targs)
    ⇒
    type_ps (inc +  tvs) tenv
           ps
           (MAP (deBruijn_subst inc targs') ts)
           (MAP (\(x,t). (x, deBruijn_subst inc targs' t)) new_bindings)) -/
theorem type_p_subst :
    (∀ (n : Nat) (tenv : type_env) (p : pat) (ty : t) (new_bindings : List (varN × t)),
      type_p n tenv p ty new_bindings →
      ∀ (targs' : List t) (inc tvs : Nat) (targs : List t),
        tenv_abbrev_ok tenv.t ∧
        tenv_ctor_ok tenv.c ∧
        n = inc + LENGTH targs ∧
        EVERY (check_freevars tvs []) targs ∧
        targs' = MAP (deBruijn_inc 0 inc) targs →
        type_p (inc + tvs) tenv p
          (deBruijn_subst inc targs' ty)
          (MAP (fun (x, ty) => (x, deBruijn_subst inc targs' ty)) new_bindings)) ∧
    (∀ (n : Nat) (tenv : type_env) (ps : List pat) (ts : List t) (new_bindings : List (varN × t)),
      type_ps n tenv ps ts new_bindings →
      ∀ (targs' : List t) (inc : Nat) (targs : List t) (tvs : Nat),
        tenv_abbrev_ok tenv.t ∧
        tenv_ctor_ok tenv.c ∧
        n = inc + LENGTH targs ∧
        EVERY (check_freevars tvs []) targs ∧
        targs' = MAP (deBruijn_inc 0 inc) targs →
        type_ps (inc + tvs) tenv ps
          (MAP (deBruijn_subst inc targs') ts)
          (MAP (fun (x, ty) => (x, deBruijn_subst inc targs' ty)) new_bindings)) := by
  refine ⟨fun n tenv p ty nb h targs' inc tvs targs ⟨hab, hc, hn, he, ht⟩ => ?_,
    fun n tenv ps ts nb h targs' inc targs tvs ⟨hab, hc, hn, he, ht⟩ => ?_⟩
  · subst ht; exact Aux.PD_tp_subst inc tvs targs hab hc hn he h
  · subst ht; exact Aux.PD_tps_subst inc tvs targs hab hc hn he h

/- HOL4: Theorem type_p_bvl:
   (!tvs tenvC p t bindings. type_p tvs tenvC p t bindings ⇒
    !tenv'. tenv_val_exp_ok tenv' ⇒ tenv_val_exp_ok (bind_var_list tvs bindings tenv')) ∧
   (!tvs tenvC ps ts bindings. type_ps tvs tenvC ps ts bindings ⇒
    !tenv'. tenv_val_exp_ok tenv' ⇒ tenv_val_exp_ok (bind_var_list tvs bindings tenv')) -/
theorem type_p_bvl :
    (∀ (tvs : Nat) (tenvC : type_env) (p : pat) (ty : t) (bindings : List (varN × t)),
      type_p tvs tenvC p ty bindings →
      ∀ (tenv' : tenv_val_exp), tenv_val_exp_ok tenv' → tenv_val_exp_ok (bind_var_list tvs bindings tenv')) ∧
    (∀ (tvs : Nat) (tenvC : type_env) (ps : List pat) (ts : List t) (bindings : List (varN × t)),
      type_ps tvs tenvC ps ts bindings →
      ∀ (tenv' : tenv_val_exp), tenv_val_exp_ok tenv' → tenv_val_exp_ok (bind_var_list tvs bindings tenv')) := by
  constructor
  · intro tvs tenvC p ty bindings h tenv' hok
    exact Aux.PD_ok_bvl tvs bindings tenv'
      (Aux.PD_EVERY_mono (fun x hx => check_freevars_add tvs [] x hx _ (Nat.le_add_right _ _))
        (Aux.PD_tp_fv h).2) hok
  · intro tvs tenvC ps ts bindings h tenv' hok
    exact Aux.PD_ok_bvl tvs bindings tenv'
      (Aux.PD_EVERY_mono (fun x hx => check_freevars_add tvs [] x hx _ (Nat.le_add_right _ _))
        (Aux.PD_tps_fv h).2) hok

/- HOL4: Theorem type_p_tenvV_indep0[local]:
 (!tvs tenv p t bindings.
   type_p tvs tenv p t bindings ⇒
   ∀tenvV. type_p tvs (tenv with v := tenvV) p t bindings) ∧
 (!tvs tenv ps ts bindings.
   type_ps tvs tenv ps ts bindings ⇒
   ∀tenvV. type_ps tvs (tenv with v := tenvV) ps ts bindings) -/
theorem type_p_tenvV_indep0 :
    (∀ (tvs : Nat) (tenv : type_env) (p : pat) (ty : t) (bindings : List (varN × t)),
      type_p tvs tenv p ty bindings →
      ∀ (tenvV : tenv_val), type_p tvs { tenv with v := tenvV } p ty bindings) ∧
    (∀ (tvs : Nat) (tenv : type_env) (ps : List pat) (ts : List t) (bindings : List (varN × t)),
      type_ps tvs tenv ps ts bindings →
      ∀ (tenvV : tenv_val), type_ps tvs { tenv with v := tenvV } ps ts bindings) := by
  exact ⟨fun _ _ _ _ _ h => Aux.PD_tp_indep h, fun _ _ _ _ _ h => Aux.PD_tps_indep h⟩

/- HOL4: Theorem type_p_tenvV_indep:
 (!p tvs tenv t bindings tenvV.
  type_p tvs tenv p t bindings = type_p tvs (tenv with v := tenvV) p t bindings) ∧
 (!ps tvs tenv t bindings tenvV.
  type_ps tvs tenv ps t bindings = type_ps tvs (tenv with v := tenvV) ps t bindings)
  (Lean: equality of booleans written ↔; the second conjunct's `t` is a type list, written `ts`) -/
theorem type_p_tenvV_indep :
    (∀ (p : pat) (tvs : Nat) (tenv : type_env) (ty : t) (bindings : List (varN × t)) (tenvV : tenv_val),
      type_p tvs tenv p ty bindings ↔ type_p tvs { tenv with v := tenvV } p ty bindings) ∧
    (∀ (ps : List pat) (tvs : Nat) (tenv : type_env) (ts : List t) (bindings : List (varN × t))
      (tenvV : tenv_val),
      type_ps tvs tenv ps ts bindings ↔ type_ps tvs { tenv with v := tenvV } ps ts bindings) := by
  constructor
  · intro p tvs tenv ty bindings tenvV
    exact ⟨fun h => Aux.PD_tp_indep h tenvV, fun h => Aux.PD_tp_indep h tenv.v⟩
  · intro ps tvs tenv ts bindings tenvV
    exact ⟨fun h => Aux.PD_tps_indep h tenvV, fun h => Aux.PD_tps_indep h tenv.v⟩

/- HOL4: Theorem type_es_list_rel:
 !es ts tenv tenvE. type_es tenv tenvE es ts = LIST_REL (type_e tenv tenvE) es ts
  (Lean: equality of booleans written ↔) -/
theorem type_es_list_rel :
    ∀ (es : List exp) (ts : List t) (tenv : type_env) (tenvE : tenv_val_exp),
      type_es tenv tenvE es ts ↔ LIST_REL (type_e tenv tenvE) es ts := by
  intro es
  induction es with
  | nil =>
    intro ts tenv tenvE
    cases ts with
    | nil => exact ⟨fun _ => trivial, fun _ => type_es.nil⟩
    | cons y ys => exact ⟨fun h => (by cases h), fun h => (by simp [LIST_REL] at h)⟩
  | cons e es ih =>
    intro ts tenv tenvE
    cases ts with
    | nil => exact ⟨fun h => (by cases h), fun h => (by simp [LIST_REL] at h)⟩
    | cons y ys =>
      constructor
      · intro h
        cases h with
        | cons h1 h2 => exact ⟨h1, (ih ys tenv tenvE).1 h2⟩
      · rintro ⟨h1, h2⟩
        exact type_es.cons h1 ((ih ys tenv tenvE).2 h2)

/- HOL4: Theorem type_es_length:
 ∀tenv tenvE es ts.
  type_es tenv tenvE es ts ⇒ (LENGTH es = LENGTH ts) -/
theorem type_es_length :
    ∀ (tenv : type_env) (tenvE : tenv_val_exp) (es : List exp) (ts : List t),
      type_es tenv tenvE es ts → LENGTH es = LENGTH ts := by
  intro tenv tenvE es
  induction es with
  | nil => intro ts h; cases h; rfl
  | cons e es ih =>
    intro ts h
    cases h with
    | cons _ h2 => simp only [LENGTH, List.length_cons]; exact congrArg (· + 1) (ih _ h2)

/- HOL4: Theorem type_funs_MAP_FST:
 !funs tenv tenvE env.
  type_funs tenv tenvE funs env ⇒
  MAP FST funs = MAP FST env -/
theorem type_funs_MAP_FST :
    ∀ (funs : List (varN × varN × exp)) (tenv : type_env) (tenvE : tenv_val_exp) (env : List (varN × t)),
      type_funs tenv tenvE funs env →
      MAP Prod.fst funs = MAP Prod.fst env := by
  intro funs
  induction funs with
  | nil => intro tenv tenvE env h; cases h; rfl
  | cons f funs ih =>
    intro tenv tenvE env h
    cases h with
    | cons _ _ h3 _ =>
      have := ih _ _ _ h3
      simp only [MAP] at this
      simp only [MAP, List.map_cons]
      rw [this]

theorem _root_.Aux.PD_type_funs_fv {tenv : type_env} {E : tenv_val_exp} :
    ∀ (funs : List (varN × varN × exp)) (env : List (varN × t)),
      type_funs tenv E funs env → EVERY (check_freevars (num_tvs E) []) (MAP Prod.snd env)
  | [], env, h => by cases h; trivial
  | f :: funs, env, h => by
    cases h with
    | cons h1 _ h3 _ => exact ⟨h1, Aux.PD_type_funs_fv funs _ h3⟩

theorem _root_.Aux.PD_ALOOKUP_none {α β : Type} :
    ∀ (l : List (α × β)) (k : α), ALOOKUP l k = none → ¬ k ∈ l.map Prod.fst
  | [], _, _ => by simp
  | (x, y) :: l, k, h => by
    simp only [ALOOKUP] at h
    by_cases hx : x = k
    · rw [if_pos hx] at h; cases h
    · rw [if_neg hx] at h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun e => hx e.symm, Aux.PD_ALOOKUP_none l k h⟩

/- HOL4: Theorem tenv_val_exp_ok_bvl_tvs:
   !funs tenv env tvs bindings tenvE.
    type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs env ∧
    tenv_val_exp_ok tenvE
    ⇒
    tenv_val_exp_ok (bind_var_list tvs env tenvE) -/
theorem tenv_val_exp_ok_bvl_tvs :
    ∀ (funs : List (varN × varN × exp)) (tenv : type_env) (env : List (varN × t)) (tvs : Nat)
      (bindings : List (varN × t)) (tenvE : tenv_val_exp),
      type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs env ∧
      tenv_val_exp_ok tenvE →
      tenv_val_exp_ok (bind_var_list tvs env tenvE) := by
  intro funs tenv env tvs bindings tenvE ⟨h1, h2⟩
  have := Aux.PD_type_funs_fv funs env h1
  rw [num_tvs_bind_var_list, (bind_tvar_rewrites (α := Unit) (β := Unit)).2.1] at this
  exact Aux.PD_ok_bvl tvs env tenvE this h2

/- HOL4: Theorem tenv_val_exp_ok_bvl_funs:
   !funs env tenv bindings tenv_val tenvE.
    type_funs tenv (bind_var_list 0 bindings tenvE) funs env ∧
    tenv_val_exp_ok tenvE
    ⇒
    tenv_val_exp_ok (bind_var_list 0 env tenvE)
  (the bound `tenv_val` is unused; export: type_vars 'a) -/
theorem tenv_val_exp_ok_bvl_funs {α : Type} :
    ∀ (funs : List (varN × varN × exp)) (env : List (varN × t)) (tenv : type_env)
      (bindings : List (varN × t)) (tenv_val : α) (tenvE : tenv_val_exp),
      type_funs tenv (bind_var_list 0 bindings tenvE) funs env ∧
      tenv_val_exp_ok tenvE →
      tenv_val_exp_ok (bind_var_list 0 env tenvE) := by
  intro funs env tenv bindings _ tenvE ⟨h1, h2⟩
  have := Aux.PD_type_funs_fv funs env h1
  rw [num_tvs_bind_var_list] at this
  exact Aux.PD_ok_bvl 0 env tenvE (by rw [Nat.zero_add]; exact this) h2

/- HOL4: Theorem tenv_val_exp_ok_tveMask:
  ∀tenvE. tenv_val_exp_ok tenvE ⇒
    tenv_val_exp_ok (tveMask hidden tenvE)
  (free `hidden` quantified first) -/
theorem tenv_val_exp_ok_tveMask :
    ∀ (hidden : varN → Prop), ∀ (tenvE : tenv_val_exp),
      tenv_val_exp_ok tenvE → tenv_val_exp_ok (tveMask hidden tenvE) := by
  intro hidden tenvE
  induction tenvE with
  | Empty => exact id
  | Bind_tvar k e ih => intro h; simp only [tveMask, tenv_val_exp_ok] at h ⊢; exact ih h
  | Bind_name n k ty e ih =>
    intro h
    simp only [tveMask, tenv_val_exp_ok] at h ⊢
    by_cases hn : hidden n
    · rw [if_pos hn]; exact ih h.2
    · rw [if_neg hn]
      simp only [tenv_val_exp_ok, Aux.PD_num_tvs_tveMask]
      exact ⟨h.1, ih h.2⟩

theorem _root_.Aux.PD_lookup_var_fv {n : id modN varN} {tenvE : tenv_val_exp} {tenv : type_env}
    {tvs : Nat} {ty : t} (hok : tenv_val_exp_ok tenvE) (hv : tenv_val_ok tenv.v)
    (h : lookup_var n tenvE tenv = some (tvs, ty)) :
    check_freevars (tvs + num_tvs tenvE) [] ty := by
  unfold lookup_var at h
  cases hE : lookup_varE n tenvE with
  | some x =>
    rw [hE] at h; simp only [Option.some.injEq] at h; subst h
    unfold lookup_varE at hE
    cases n with
    | Short x' =>
      simp only at hE
      have := Aux.PD_tveLookup_fv tenvE x' 0 ty tvs ⟨hok, hE⟩
      simpa using this
    | Long _ _ => simp at hE
  | none =>
    rw [hE] at h; simp only at h
    exact check_freevars_add tvs [] ty (hv n _ h) _ (Nat.le_add_right _ _)

theorem _root_.Aux.PD_open_tenv_v {path : List mlstring} {tenv opened : type_env}
    (h : open_tenv path tenv = some opened) : nsOpen path tenv.v = some opened.v := by
  unfold open_tenv at h
  cases hv : nsOpen path tenv.v with
  | none => rw [hv] at h; cases h
  | some ev =>
    rw [hv] at h
    cases hc : nsOpen path tenv.c with
    | none => rw [hc] at h; cases h
    | some ec =>
      rw [hc] at h
      cases ht : nsOpen path tenv.t with
      | none => rw [ht] at h; cases h
      | some et => rw [ht] at h; simp only [Option.some.injEq] at h; subst h; rfl

theorem _root_.Aux.PD_ok_bind_name0 {n : varN} {ty : t} {E : tenv_val_exp}
    (h1 : check_freevars (num_tvs E) [] ty) (h2 : tenv_val_exp_ok E) :
    tenv_val_exp_ok (Bind_name n 0 ty E) := by
  simp only [tenv_val_exp_ok, Nat.zero_add]; exact ⟨h1, h2⟩

theorem _root_.Aux.PD_te_fv {tenv : type_env} {tenvE : tenv_val_exp} {e : exp} {ty : t}
    (h : type_e tenv tenvE e ty) : tenv_val_exp_ok tenvE → tenv_val_ok tenv.v →
      check_freevars (num_tvs tenvE) [] ty := by
  refine @type_e.rec
    (fun tenv tenvE _ ty _ => tenv_val_exp_ok tenvE → tenv_val_ok tenv.v →
      check_freevars (num_tvs tenvE) [] ty)
    (fun tenv tenvE _ ts _ => tenv_val_exp_ok tenvE → tenv_val_ok tenv.v →
      EVERY (check_freevars (num_tvs tenvE) []) ts)
    (fun _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    tenv tenvE e ty h
  · intro _ _ _ _ _; rw [Tint, Aux.PD_cf_tapp]; trivial
  · intro _ _ _ _ _; rw [Tchar, Aux.PD_cf_tapp]; trivial
  · intro _ _ _ _ _; rw [Tstring, Aux.PD_cf_tapp]; trivial
  · intro _ _ _ _ _; rw [Tword8, Aux.PD_cf_tapp]; trivial
  · intro _ _ _ _ _; rw [Tword64, Aux.PD_cf_tapp]; trivial
  · intro _ _ _ _ _; rw [Tdouble, Aux.PD_cf_tapp]; trivial
  · intro _ _ _ _ a _ _ _ _; exact a
  · intro _ _ _ _ _ _ _ _ _ _ ih _ hok hv; exact ih hok hv
  · intro _ _ _ _ _ _ _ _ a _ _ _ _ _ _; rw [Aux.PD_cf_tapp]; exact a
  · intro _ _ _ _ _ ih hok hv; rw [Ttup, Aux.PD_cf_tapp]; exact ih hok hv
  · intro tenv tenvE _ ty targs tvs h1 h2 h3 hok hv
    have hc := Aux.PD_lookup_var_fv hok hv h3
    have := check_freevars_subst (tvs + num_tvs tenvE) [] ty hc (num_tvs tenvE) targs 0
      ⟨by rw [h1], by rw [Nat.zero_add]; exact h2⟩
    rw [Nat.zero_add] at this
    exact this
  · intro _ _ _ _ _ _ h1 _ ih hok hv
    rw [Tfn, Aux.PD_cf_tapp]
    exact ⟨h1, ih (Aux.PD_ok_bind_name0 h1 hok) hv, trivial⟩
  · intro _ _ _ _ _ _ _ _ a2 _ _ _; exact a2
  · intro _ _ _ _ _ _ _ _ _ _ _; rw [Tbool, Aux.PD_cf_tapp]; trivial
  · intro _ _ _ _ _ _ _ _ _ _ ih2 _ hok hv; exact ih2 hok hv
  · intro tenv tenvE _ pes _ _ bs _ hne h2 _ _ ih2 hok hv
    obtain ⟨pe, hpe⟩ := List.exists_mem_of_ne_nil pes hne
    have hp := (Aux.PD_tp_fv (h2 pe hpe).2).2
    have hok' : tenv_val_exp_ok (bind_var_list 0 (bs pe) tenvE) :=
      Aux.PD_ok_bvl 0 (bs pe) tenvE (by rw [Nat.zero_add]; exact hp) hok
    have := ih2 pe hpe hok' hv
    rw [num_tvs_bind_var_list] at this
    exact this
  · intro tenv tenvE n _ _ t1 _ _ _ ih1 ih2 hok hv
    have c1 := ih1 hok hv
    cases n with
    | none => exact ih2 hok hv
    | some n' => exact ih2 (Aux.PD_ok_bind_name0 c1 hok) hv
  · intro tenv tenvE funs _ _ bindings h1 _ _ ih hok hv
    have hf := Aux.PD_type_funs_fv funs bindings h1
    rw [num_tvs_bind_var_list] at hf
    have hok' : tenv_val_exp_ok (bind_var_list 0 bindings tenvE) :=
      Aux.PD_ok_bvl 0 bindings tenvE (by rw [Nat.zero_add]; exact hf) hok
    have := ih hok' hv
    rw [num_tvs_bind_var_list] at this
    exact this
  · intro _ _ _ _ _ _ _ ih hok hv; exact ih hok hv
  · intro _ _ _ _ _ _ ih hok hv; exact ih hok hv
  · intro tenv tenvE path opened _ _ h1 _ ih hok hv
    have hv' : tenv_val_ok (extend_dec_tenv opened tenv).v := by
      show nsAll _ (nsAppend opened.v tenv.v)
      exact Aux.PD_nsAll_nsAppend (Aux.PD_nsAll_nsOpen (fun _ _ _ h => h) path hv
        (Aux.PD_open_tenv_v h1)) hv
    have := ih (tenv_val_exp_ok_tveMask _ _ hok) hv'
    rw [Aux.PD_num_tvs_tveMask] at this
    exact this
  · intro _ _ _ _ _ _ _ ih hok hv; exact ih hok hv
  · intro _ _ _ _; trivial
  · intro _ _ _ _ _ _ _ _ ih1 ih2 hok hv; exact ⟨ih1 hok hv, ih2 hok hv⟩
  · intro _ _; trivial
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; trivial

theorem _root_.Aux.PD_tes_fv {tenv : type_env} {tenvE : tenv_val_exp} :
    ∀ {es : List exp} {ts : List t},
    type_es tenv tenvE es ts → tenv_val_exp_ok tenvE → tenv_val_ok tenv.v →
      EVERY (check_freevars (num_tvs tenvE) []) ts
  | [], _, h, _, _ => by cases h; trivial
  | _ :: _, _, h, hok, hv => by
    cases h with
    | cons h1 h2 => exact ⟨Aux.PD_te_fv h1 hok hv, Aux.PD_tes_fv h2 hok hv⟩

theorem _root_.Aux.PD_ALOOKUP_some_mem {α β : Type} :
    ∀ (l : List (α × β)) (k : α) (y : β), ALOOKUP l k = some y → y ∈ l.map Prod.snd
  | [], _, _, h => by cases h
  | (x, z) :: l, k, y, h => by
    simp only [ALOOKUP] at h
    by_cases hx : x = k
    · rw [if_pos hx] at h; cases h; simp
    · rw [if_neg hx] at h; exact List.mem_cons_of_mem _ (Aux.PD_ALOOKUP_some_mem l k y h)

/- HOL4: Theorem type_e_freevars:
 (!tenv tenvE e t.
   type_e tenv tenvE e t ⇒
   tenv_val_exp_ok tenvE ∧ tenv_val_ok tenv.v ⇒
   check_freevars (num_tvs tenvE) [] t) ∧
 (!tenv tenvE es ts.
   type_es tenv tenvE es ts ⇒
   tenv_val_exp_ok tenvE ∧ tenv_val_ok tenv.v ⇒
   EVERY (check_freevars (num_tvs tenvE) []) ts) ∧
 (!tenv tenvE funs env.
   type_funs tenv tenvE funs env ⇒
   tenv_val_exp_ok tenvE ∧ tenv_val_ok tenv.v ⇒
   EVERY (check_freevars (num_tvs tenvE) []) (MAP SND env)) -/
theorem type_e_freevars :
    (∀ (tenv : type_env) (tenvE : tenv_val_exp) (e : exp) (ty : t),
      type_e tenv tenvE e ty →
      tenv_val_exp_ok tenvE ∧ tenv_val_ok tenv.v →
      check_freevars (num_tvs tenvE) [] ty) ∧
    (∀ (tenv : type_env) (tenvE : tenv_val_exp) (es : List exp) (ts : List t),
      type_es tenv tenvE es ts →
      tenv_val_exp_ok tenvE ∧ tenv_val_ok tenv.v →
      EVERY (check_freevars (num_tvs tenvE) []) ts) ∧
    (∀ (tenv : type_env) (tenvE : tenv_val_exp) (funs : List (varN × varN × exp)) (env : List (varN × t)),
      type_funs tenv tenvE funs env →
      tenv_val_exp_ok tenvE ∧ tenv_val_ok tenv.v →
      EVERY (check_freevars (num_tvs tenvE) []) (MAP Prod.snd env)) := by
  refine ⟨fun _ _ _ _ h ⟨h1, h2⟩ => Aux.PD_te_fv h h1 h2,
    fun _ _ _ _ h ⟨h1, h2⟩ => Aux.PD_tes_fv h h1 h2, ?_⟩
  intro tenv tenvE funs env h _
  exact Aux.PD_type_funs_fv funs env h

/- HOL4: Theorem tveMask_db_merge:
  ∀tenvE1 tenvE2.
    tveMask hidden (db_merge tenvE1 tenvE2) =
    db_merge (tveMask hidden tenvE1) (tveMask hidden tenvE2)
  (free `hidden` quantified first) -/
theorem tveMask_db_merge :
    ∀ (hidden : varN → Prop), ∀ (tenvE1 tenvE2 : tenv_val_exp),
      tveMask hidden (db_merge tenvE1 tenvE2) = db_merge (tveMask hidden tenvE1) (tveMask hidden tenvE2) := by
  intro hidden tenvE1 tenvE2
  induction tenvE1 with
  | Empty => rfl
  | Bind_tvar k e ih => simp only [tveMask, db_merge, ih]
  | Bind_name n k ty e ih =>
    simp only [tveMask, db_merge]
    by_cases hn : hidden n
    · rw [if_pos hn, if_pos hn, ih]
    · rw [if_neg hn, if_neg hn, ih]; rfl

/- HOL4: Theorem tveMask_deBruijn_subst_tenvE:
  ∀tenvE.
    tveMask hidden (deBruijn_subst_tenvE targs tenvE) =
    deBruijn_subst_tenvE targs (tveMask hidden tenvE)
  (free `hidden targs` quantified first) -/
theorem tveMask_deBruijn_subst_tenvE :
    ∀ (hidden : varN → Prop) (targs : List t), ∀ (tenvE : tenv_val_exp),
      tveMask hidden (deBruijn_subst_tenvE targs tenvE) =
        deBruijn_subst_tenvE targs (tveMask hidden tenvE) := by
  intro hidden targs tenvE
  induction tenvE with
  | Empty => rfl
  | Bind_tvar k e ih => simp only [tveMask, deBruijn_subst_tenvE, ih]
  | Bind_name n k ty e ih =>
    simp only [tveMask, deBruijn_subst_tenvE]
    by_cases hn : hidden n
    · rw [if_pos hn, if_pos hn, ih]
    · rw [if_neg hn, if_neg hn, ih]
      simp only [deBruijn_subst_tenvE, Aux.PD_num_tvs_tveMask]

/- HOL4: Theorem extend_dec_tenv_ok:
   !tenv tenv'. tenv_ok tenv ∧ tenv_ok tenv' ⇒ tenv_ok (extend_dec_tenv tenv tenv') -/
theorem extend_dec_tenv_ok :
    ∀ (tenv tenv' : type_env), tenv_ok tenv ∧ tenv_ok tenv' → tenv_ok (extend_dec_tenv tenv tenv') := by
  intro tenv tenv' ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩
  exact ⟨Aux.PD_nsAll_nsAppend a1 a2, Aux.PD_nsAll_nsAppend b1 b2, Aux.PD_nsAll_nsAppend c1 c2⟩

/- HOL4: Theorem tenv_ok_open_tenv:
   !tenv path opened.
    tenv_ok tenv ∧ open_tenv path tenv = SOME opened ⇒
    tenv_ok opened -/
theorem tenv_ok_open_tenv :
    ∀ (tenv : type_env) (path : List mlstring) (opened : type_env),
      tenv_ok tenv ∧ open_tenv path tenv = some opened → tenv_ok opened := by
  intro tenv path opened ⟨⟨a, b, c⟩, h⟩
  unfold open_tenv at h
  cases hv : nsOpen path tenv.v with
  | none => rw [hv] at h; cases h
  | some ev =>
    rw [hv] at h
    cases hc : nsOpen path tenv.c with
    | none => rw [hc] at h; cases h
    | some ec =>
      rw [hc] at h
      cases ht : nsOpen path tenv.t with
      | none => rw [ht] at h; cases h
      | some et =>
        rw [ht] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨Aux.PD_nsAll_nsOpen (fun _ _ _ h => h) path a hv,
          Aux.PD_nsAll_nsOpen (fun _ _ _ h => h) path b hc,
          Aux.PD_nsAll_nsOpen (fun _ _ _ h => h) path c ht⟩

/- HOL4: Theorem deBruijn_subst_t_of:
  deBruijn_subst skip targs (t_of ty) = t_of ty
  (free `skip targs ty` quantified) -/
theorem deBruijn_subst_t_of :
    ∀ (skip : Nat) (targs : List t) (ty : prim_type), deBruijn_subst skip targs (t_of ty) = t_of ty := by
  intro skip targs ty
  cases ty <;> (try (rename_i w; cases w)) <;>
    simp [t_of, deBruijn_subst, Tbool, Tint, Tchar, Tstring, Tword8, Tword64, Tdouble]

/- HOL4: Theorem type_op_subst:
  type_op op ts t ⇒
  type_op op (MAP (deBruijn_subst skip targs) ts)
    (deBruijn_subst skip targs t)
  (free `op ts t skip targs` quantified; `op` is written `o`) -/
theorem type_op_subst :
    ∀ (o : op) (ts : List t) (ty : t) (skip : Nat) (targs : List t),
      type_op o ts ty →
      type_op o (MAP (deBruijn_subst skip targs) ts) (deBruijn_subst skip targs ty) := by
  intro o ts ty skip targs h
  unfold type_op at h
  split at h
  all_goals first
    | exact h.elim
    | (obtain ⟨h1, rfl, h3⟩ := h
       refine ⟨?_, deBruijn_subst_t_of _ _ _, by simpa using h3⟩
       rw [Aux.PD_EVERY_iff] at h1 ⊢
       intro y hy
       obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
       rw [h1 z hz, deBruijn_subst_t_of]
       done)
    | (revert h
       try simp only [and_imp, forall_exists_index]
       intros
       subst_vars
       simp_all [type_op, MAP, Tfn, Tbool, Tint, Tref, Ttup, Tword8, Tword8array, Tstring, Tchar,
         Tlist, Tvector, Tarray, deBruijn_subst, deBruijn_subst_t_of]
       done)

mutual
theorem _root_.Aux.PD_tsh_subst {n : Nat} {tenv : type_env} (inc tvs : Nat) (targs : List t)
    (hab : tenv_abbrev_ok tenv.t) (hc : tenv_ctor_ok tenv.c) (hn : n = inc + LENGTH targs)
    (he : EVERY (check_freevars tvs []) targs) :
    ∀ (sa : shape_assert) (ty : t), type_shape n tenv sa ty →
      type_shape (inc + tvs) tenv sa (deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs) ty)
  | AnyA, _, _ => by rw [type_shape]; trivial
  | PrimA pty, ty, h => by
    rw [type_shape] at h ⊢
    subst h
    exact deBruijn_subst_t_of _ _ _
  | ConsA cn, ty, h => by
    rw [type_shape] at h ⊢
    obtain ⟨k, bs, hp⟩ := h
    exact ⟨k, _, Aux.PD_tp_subst inc tvs targs hab hc hn he hp⟩
  | TupleA sas, ty, h => by
    rw [type_shape] at h ⊢
    obtain ⟨ts, rfl, hs⟩ := h
    exact ⟨_, by rw [Ttup, deBruijn_subst]; rfl,
      Aux.PD_tshs_subst inc tvs targs hab hc hn he sas ts hs⟩
  | ListA sa, ty, h => by
    rw [type_shape] at h ⊢
    obtain ⟨t1, rfl, hs⟩ := h
    exact ⟨_, by rw [Tlist, deBruijn_subst]; rfl,
      Aux.PD_tsh_subst inc tvs targs hab hc hn he sa t1 hs⟩
theorem _root_.Aux.PD_tshs_subst {n : Nat} {tenv : type_env} (inc tvs : Nat) (targs : List t)
    (hab : tenv_abbrev_ok tenv.t) (hc : tenv_ctor_ok tenv.c) (hn : n = inc + LENGTH targs)
    (he : EVERY (check_freevars tvs []) targs) :
    ∀ (sas : List shape_assert) (ts : List t), type_shapes n tenv sas ts →
      type_shapes (inc + tvs) tenv sas (MAP (deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs)) ts)
  | [], [], _ => by simp only [MAP, List.map_nil, type_shapes]
  | sa :: sas, ty :: ts, h => by
    rw [type_shapes] at h
    simp only [MAP, List.map_cons]
    rw [type_shapes]
    exact ⟨Aux.PD_tsh_subst inc tvs targs hab hc hn he sa ty h.1,
      Aux.PD_tshs_subst inc tvs targs hab hc hn he sas ts h.2⟩
  | [], _ :: _, h => by simp [type_shapes] at h
  | _ :: _, [], h => by simp [type_shapes] at h
end

/- HOL4: Theorem type_shape_subst:
  (∀n tenv sa t. type_shape n tenv sa t ⇒
     ∀inc tvs targs.
       tenv_abbrev_ok tenv.t ∧ tenv_ctor_ok tenv.c ∧
       n = inc + LENGTH targs ∧ EVERY (check_freevars tvs []) targs ⇒
       type_shape (inc + tvs) tenv sa
         (deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs) t)) ∧
  (∀n tenv sas ts. type_shapes n tenv sas ts ⇒
     ∀inc tvs targs.
       tenv_abbrev_ok tenv.t ∧ tenv_ctor_ok tenv.c ∧
       n = inc + LENGTH targs ∧ EVERY (check_freevars tvs []) targs ⇒
       type_shapes (inc + tvs) tenv sas
         (MAP (deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs)) ts)) -/
theorem type_shape_subst :
    (∀ (n : Nat) (tenv : type_env) (sa : shape_assert) (ty : t),
      type_shape n tenv sa ty →
      ∀ (inc tvs : Nat) (targs : List t),
        tenv_abbrev_ok tenv.t ∧ tenv_ctor_ok tenv.c ∧
        n = inc + LENGTH targs ∧ EVERY (check_freevars tvs []) targs →
        type_shape (inc + tvs) tenv sa
          (deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs) ty)) ∧
    (∀ (n : Nat) (tenv : type_env) (sas : List shape_assert) (ts : List t),
      type_shapes n tenv sas ts →
      ∀ (inc tvs : Nat) (targs : List t),
        tenv_abbrev_ok tenv.t ∧ tenv_ctor_ok tenv.c ∧
        n = inc + LENGTH targs ∧ EVERY (check_freevars tvs []) targs →
        type_shapes (inc + tvs) tenv sas
          (MAP (deBruijn_subst inc (MAP (deBruijn_inc 0 inc) targs)) ts)) := by
  refine ⟨fun n tenv sa ty h inc tvs targs ⟨hab, hc, hn, he⟩ =>
      Aux.PD_tsh_subst inc tvs targs hab hc hn he sa ty h,
    fun n tenv sas ts h inc tvs targs ⟨hab, hc, hn, he⟩ =>
      Aux.PD_tshs_subst inc tvs targs hab hc hn he sas ts h⟩

theorem _root_.Aux.PD_ntM {E2 : tenv_val_exp} (h0 : num_tvs E2 = 0) (E1 : tenv_val_exp) (k : Nat) :
    num_tvs (db_merge E1 (bind_tvar k E2)) = num_tvs E1 + k := by
  rw [num_tvs_db_merge, (bind_tvar_rewrites (α := Unit) (β := Unit)).2.1, h0, Nat.add_zero]

theorem _root_.Aux.PD_ntE {E2 : tenv_val_exp} (h0 : num_tvs E2 = 0) (targs : List t)
    (E1 : tenv_val_exp) (k : Nat) :
    num_tvs (db_merge (deBruijn_subst_tenvE targs E1) (bind_tvar k E2)) = num_tvs E1 + k := by
  rw [Aux.PD_ntM h0, num_tvs_deBruijn_subst_tenvE]

theorem _root_.Aux.PD_cfS {E1 E2 : tenv_val_exp} {targs : List t} {tvs : Nat}
    (h0 : num_tvs E2 = 0) (he : EVERY (check_freevars tvs []) targs) {ty : t}
    (h : check_freevars (num_tvs (db_merge E1 (bind_tvar (LENGTH targs) E2))) [] ty) :
    check_freevars (num_tvs (db_merge (deBruijn_subst_tenvE targs E1) (bind_tvar tvs E2))) []
      (deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) ty) := by
  rw [Aux.PD_ntE h0]
  rw [Aux.PD_ntM h0] at h
  exact check_freevars_lem _ [] ty h targs (num_tvs E1) tvs ⟨rfl, he⟩

theorem _root_.Aux.PD_cfS_every {E1 E2 : tenv_val_exp} {targs : List t} {tvs : Nat}
    (h0 : num_tvs E2 = 0) (he : EVERY (check_freevars tvs []) targs) {ts : List t}
    (h : EVERY (check_freevars (num_tvs (db_merge E1 (bind_tvar (LENGTH targs) E2))) []) ts) :
    EVERY (check_freevars (num_tvs (db_merge (deBruijn_subst_tenvE targs E1) (bind_tvar tvs E2))) [])
      (MAP (deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs)) ts) := by
  rw [Aux.PD_EVERY_iff] at h ⊢
  intro y hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  exact Aux.PD_cfS h0 he (h z hz)

theorem _root_.Aux.PD_S_nil (sk : Nat) (targs : List t) (tn : type_ident) :
    deBruijn_subst sk targs (Tapp [] tn) = Tapp [] tn := by
  simp only [deBruijn_subst, MAP, List.map_nil]

theorem _root_.Aux.PD_dst_bn (targs : List t) (n : varN) (t1 : t) (E1 X : tenv_val_exp) :
    db_merge (deBruijn_subst_tenvE targs (Bind_name n 0 t1 E1)) X =
      Bind_name n 0 (deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) t1)
        (db_merge (deBruijn_subst_tenvE targs E1) X) := by
  simp only [deBruijn_subst_tenvE, db_merge, Nat.zero_add]

theorem _root_.Aux.PD_dst_bvl (targs : List t) (bs : List (varN × t)) (E1 X : tenv_val_exp) :
    db_merge (deBruijn_subst_tenvE targs (bind_var_list 0 bs E1)) X =
      bind_var_list 0
        (MAP (fun (x, ty) => (x, deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) ty)) bs)
        (db_merge (deBruijn_subst_tenvE targs E1) X) := by
  simp only [deBruijn_subst_E_bvl, db_merge_bvl, Nat.zero_add]

theorem _root_.Aux.PD_tveMask_bind_tvar (P : varN → Prop) (k : Nat) (e : tenv_val_exp) :
    tveMask P (bind_tvar k e) = bind_tvar k (tveMask P e) := by
  unfold bind_tvar
  by_cases hk : k = 0
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk]; rfl

theorem _root_.Aux.PD_tvl_closed (x : mlstring) :
    ∀ (e : tenv_val_exp), tenv_val_exp_ok e → num_tvs e = 0 →
      ∀ (inc k : Nat) (ty : t), tveLookup x inc e = some (k, ty) →
        check_freevars k [] ty ∧ ∀ inc', tveLookup x inc' e = some (k, ty) := by
  intro e
  induction e with
  | Empty => intro _ _ _ _ _ h; cases h
  | Bind_tvar j e ih =>
    intro hok h0 inc k ty h
    simp only [tenv_val_exp_ok] at hok
    simp only [num_tvs] at h0
    simp only [tveLookup] at h ⊢
    have h0' : num_tvs e = 0 := by omega
    obtain ⟨a, b⟩ := ih hok h0' _ k ty h
    exact ⟨a, fun inc' => b _⟩
  | Bind_name n' j ty' e ih =>
    intro hok h0 inc k ty h
    simp only [tenv_val_exp_ok] at hok
    simp only [num_tvs] at h0
    simp only [tveLookup] at h ⊢
    by_cases hn : n' = x
    · rw [if_pos hn] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hcf : check_freevars j [] ty' := by
        have := hok.1; rw [h0, Nat.add_zero] at this; exact this
      have ei : ∀ i, deBruijn_inc j i ty' = ty' := fun i => nil_deBruijn_inc j i ty' (Or.inl hcf)
      refine ⟨by rw [ei]; exact hcf, fun inc' => ?_⟩
      simp only [if_pos hn, ei]
    · rw [if_neg hn] at h
      obtain ⟨a, b⟩ := ih hok.2 h0 _ k ty h
      exact ⟨a, fun inc' => by rw [if_neg hn]; exact b _⟩

theorem _root_.Aux.PD_tvl_inc_none (x : mlstring) :
    ∀ (e : tenv_val_exp) (inc inc' : Nat), tveLookup x inc e = none → tveLookup x inc' e = none := by
  intro e
  induction e with
  | Empty => intro _ _ _; rfl
  | Bind_tvar j e ih =>
    intro inc inc' h
    simp only [tveLookup] at h ⊢
    exact ih _ _ h
  | Bind_name n' j ty' e ih =>
    intro inc inc' h
    simp only [tveLookup] at h ⊢
    by_cases hn : n' = x
    · rw [if_pos hn] at h; cases h
    · rw [if_neg hn] at h ⊢; exact ih _ _ h

theorem _root_.Aux.PD_tvl_dst_none (x : mlstring) (targs : List t) :
    ∀ (e : tenv_val_exp) (inc : Nat), tveLookup x inc e = none →
      tveLookup x inc (deBruijn_subst_tenvE targs e) = none := by
  intro e
  induction e with
  | Empty => intro _ _; rfl
  | Bind_tvar j e ih =>
    intro inc h
    simp only [tveLookup, deBruijn_subst_tenvE] at h ⊢
    exact ih _ h
  | Bind_name n' j ty' e ih =>
    intro inc h
    simp only [tveLookup, deBruijn_subst_tenvE] at h ⊢
    by_cases hn : n' = x
    · rw [if_pos hn] at h; cases h
    · rw [if_neg hn] at h ⊢; exact ih _ h

theorem _root_.Aux.PD_tvl_merge_none (x : mlstring) (e1 e2 : tenv_val_exp) (inc : Nat)
    (h : tveLookup x inc (db_merge e1 e2) = none) :
    tveLookup x inc e1 = none ∧ tveLookup x (num_tvs e1 + inc) e2 = none := by
  have a : tveLookup x inc e1 = none := by
    cases h1 : tveLookup x inc e1 with
    | none => rfl
    | some r =>
      obtain ⟨k, ty⟩ := r
      rw [(tveLookup_db_merge_some x inc e1 e2 k ty).2 (Or.inl h1)] at h
      cases h
  refine ⟨a, ?_⟩
  cases h2 : tveLookup x (num_tvs e1 + inc) e2 with
  | none => rfl
  | some r =>
    obtain ⟨k, ty⟩ := r
    rw [(tveLookup_db_merge_some x inc e1 e2 k ty).2 (Or.inr ⟨a, h2⟩)] at h
    cases h

theorem _root_.Aux.PD_ALOOKUP_map_none {α β : Type} (g : β → β) :
    ∀ (l : List (α × β)) (k : α), ALOOKUP l k = none →
      ALOOKUP (MAP (fun (x, y) => (x, g y)) l) k = none
  | [], _, _ => rfl
  | (x, y) :: l, k, h => by
    simp only [ALOOKUP] at h
    by_cases hx : x = k
    · rw [if_pos hx] at h; cases h
    · rw [if_neg hx] at h
      show (if x = k then some (g y) else ALOOKUP (MAP _ l) k) = none
      rw [if_neg hx]
      exact Aux.PD_ALOOKUP_map_none g l k h

theorem _root_.Aux.PD_te_subst {tenv : type_env} {tenvE : tenv_val_exp} {e : exp} {ty : t}
    (h : type_e tenv tenvE e ty) :
    ∀ (E1 E2 : tenv_val_exp) (targs : List t) (tvs : Nat),
      num_tvs E2 = 0 → tenv_abbrev_ok tenv.t → tenv_ctor_ok tenv.c → tenv_val_ok tenv.v →
      tenv_val_exp_ok tenvE → EVERY (check_freevars tvs []) targs →
      tenvE = db_merge E1 (bind_tvar (LENGTH targs) E2) →
      type_e tenv (db_merge (deBruijn_subst_tenvE targs E1) (bind_tvar tvs E2)) e
        (deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) ty) := by
  refine @type_e.rec
    (fun tenv tenvE e ty _ => ∀ (E1 E2 : tenv_val_exp) (targs : List t) (tvs : Nat),
      num_tvs E2 = 0 → tenv_abbrev_ok tenv.t → tenv_ctor_ok tenv.c → tenv_val_ok tenv.v →
      tenv_val_exp_ok tenvE → EVERY (check_freevars tvs []) targs →
      tenvE = db_merge E1 (bind_tvar (LENGTH targs) E2) →
      type_e tenv (db_merge (deBruijn_subst_tenvE targs E1) (bind_tvar tvs E2)) e
        (deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) ty))
    (fun tenv tenvE es ts _ => ∀ (E1 E2 : tenv_val_exp) (targs : List t) (tvs : Nat),
      num_tvs E2 = 0 → tenv_abbrev_ok tenv.t → tenv_ctor_ok tenv.c → tenv_val_ok tenv.v →
      tenv_val_exp_ok tenvE → EVERY (check_freevars tvs []) targs →
      tenvE = db_merge E1 (bind_tvar (LENGTH targs) E2) →
      type_es tenv (db_merge (deBruijn_subst_tenvE targs E1) (bind_tvar tvs E2)) es
        (MAP (deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs)) ts))
    (fun tenv tenvE funs env _ => ∀ (E1 E2 : tenv_val_exp) (targs : List t) (tvs : Nat),
      num_tvs E2 = 0 → tenv_abbrev_ok tenv.t → tenv_ctor_ok tenv.c → tenv_val_ok tenv.v →
      tenv_val_exp_ok tenvE → EVERY (check_freevars tvs []) targs →
      tenvE = db_merge E1 (bind_tvar (LENGTH targs) E2) →
      type_funs tenv (db_merge (deBruijn_subst_tenvE targs E1) (bind_tvar tvs E2)) funs
        (MAP (fun (x, ty) =>
          (x, deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) ty)) env))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    tenv tenvE e ty h
  -- literals
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; rw [Tint, Aux.PD_S_nil]; exact type_e.lit_int
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; rw [Tchar, Aux.PD_S_nil]; exact type_e.lit_char
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; rw [Tstring, Aux.PD_S_nil]; exact type_e.lit_str
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; rw [Tword8, Aux.PD_S_nil]; exact type_e.lit_word8
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; rw [Tword64, Aux.PD_S_nil]; exact type_e.lit_word64
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; rw [Tdouble, Aux.PD_S_nil]; exact type_e.lit_float64
  -- raise
  · intro tenv tenvE e ty h1 _ ih E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    have i := ih E1 E2 targs tvs h0 hab hc hv hok he rfl
    rw [Texn, Aux.PD_S_nil] at i
    exact type_e.raise (Aux.PD_cfS h0 he h1) i
  -- handle
  · intro tenv tenvE e pes ty bs _ hne h2 _ ih ih2 E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    refine type_e.handle
      (fun pe => MAP (fun (x, ty) =>
        (x, deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) ty)) (bs pe))
      (ih E1 E2 targs tvs h0 hab hc hv hok he rfl) hne ?_ ?_
    · intro pe hpe
      refine ⟨(h2 pe hpe).1, ?_⟩
      have := Aux.PD_tp_subst (num_tvs E1) tvs targs hab hc (Aux.PD_ntM h0 _ _) he (h2 pe hpe).2
      rw [Texn, Aux.PD_S_nil] at this
      rw [Aux.PD_ntE h0]
      exact this
    · intro pe hpe
      have hp := (Aux.PD_tp_fv (h2 pe hpe).2).2
      have hok' := Aux.PD_ok_bvl 0 (bs pe) _ (by rw [Nat.zero_add]; exact hp) hok
      have := ih2 pe hpe (bind_var_list 0 (bs pe) E1) E2 targs tvs h0 hab hc hv hok' he
        (db_merge_bvl _ _ _ _).symm
      rw [Aux.PD_dst_bvl, num_tvs_bind_var_list] at this
      exact this
  -- con_some
  · intro tenv tenvE cn es tvs' tn ts' ts h1 h2 _ h4 ih E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    rw [deBruijn_subst]
    refine type_e.con_some (tvs := tvs') (ts := ts) (Aux.PD_cfS_every h0 he h1)
      (by simp only [MAP, LENGTH, List.length_map]; exact h2) ?_ h4
    have hts : EVERY (check_freevars 0 tvs') ts := hc cn (tvs', ts, tn) h4
    have e := type_subst_deBruijn_subst_list (α := Unit) (β := Unit) () tvs' () ts'
      (MAP (deBruijn_inc 0 (num_tvs E1)) targs) ts (num_tvs E1) ⟨h2, hts⟩
    rw [← e]
    exact ih E1 E2 targs tvs h0 hab hc hv hok he rfl
  -- con_none
  · intro tenv tenvE es ts _ ih E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    rw [Ttup, deBruijn_subst]
    exact type_e.con_none (ih E1 E2 targs tvs h0 hab hc hv hok he rfl)
  -- var
  · intro tenv tenvE n ty targs0 tvs0 h1 h2 h3 E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    subst h1
    have hev := Aux.PD_cfS_every h0 he h2
    have hlen : LENGTH targs0 =
        LENGTH (MAP (deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs)) targs0) := by
      simp
    unfold lookup_var at h3
    cases hE : lookup_varE n (db_merge E1 (bind_tvar (LENGTH targs) E2)) with
    | some p =>
      rw [hE] at h3
      simp only [Option.some.injEq] at h3
      subst h3
      cases n with
      | Long _ _ => simp [lookup_varE] at hE
      | Short x =>
        simp only [lookup_varE] at hE
        rcases (tveLookup_db_merge_some x 0 _ _ _ _).1 hE with hA | ⟨hN, hB⟩
        · have hl := tveLookup_subst_some x E1 targs _ ty 0 hA
          rw [Nat.add_zero] at hl
          rw [(type_e_subst_lem7 (α := Unit) (β := Unit) (γ := Unit) (δ := Unit)).1 ty (num_tvs E1)
            targs0 targs () ()]
          refine type_e.var hlen hev ?_
          simp only [lookup_var, lookup_varE,
            (tveLookup_db_merge_some x 0 (deBruijn_subst_tenvE targs E1) (bind_tvar tvs E2) _ _).2
              (Or.inl hl)]
        · rw [(bind_tvar_rewrites (α := Unit) (β := Unit)).2.2.2.2.2.1] at hB
          have hok2 : tenv_val_exp_ok E2 :=
            ((bind_tvar_rewrites (α := Unit) (β := Unit)).2.2.2.2.2.2.1 _ _).1
              (tenv_val_exp_ok_db_merge _ _ hok)
          obtain ⟨hcf, hall⟩ := Aux.PD_tvl_closed x E2 hok2 h0 _ _ _ hB
          rw [(deBruijn_subst2 (α := Unit) (β := Unit)).1 ty (num_tvs E1) targs0 targs () hcf]
          refine type_e.var hlen hev ?_
          have hl : tveLookup x (num_tvs (deBruijn_subst_tenvE targs E1) + 0) (bind_tvar tvs E2) =
              some (LENGTH targs0, ty) := by
            rw [(bind_tvar_rewrites (α := Unit) (β := Unit)).2.2.2.2.2.1]; exact hall _
          simp only [lookup_var, lookup_varE,
            (tveLookup_db_merge_some x 0 (deBruijn_subst_tenvE targs E1) (bind_tvar tvs E2) _ _).2
              (Or.inr ⟨Aux.PD_tvl_dst_none x targs E1 0 hN, hl⟩)]
    | none =>
      rw [hE] at h3
      have hcf : check_freevars (LENGTH targs0) [] ty := hv n _ h3
      rw [(deBruijn_subst2 (α := Unit) (β := Unit)).1 ty (num_tvs E1) targs0 targs () hcf]
      refine type_e.var hlen hev ?_
      have hE' : lookup_varE n (db_merge (deBruijn_subst_tenvE targs E1) (bind_tvar tvs E2)) = none := by
        cases n with
        | Long _ _ => rfl
        | Short x =>
          simp only [lookup_varE] at hE ⊢
          obtain ⟨a, b⟩ := Aux.PD_tvl_merge_none x _ _ 0 hE
          rw [(bind_tvar_rewrites (α := Unit) (β := Unit)).2.2.2.2.2.1] at b
          cases hm : tveLookup x 0 (db_merge (deBruijn_subst_tenvE targs E1) (bind_tvar tvs E2)) with
          | none => rfl
          | some r =>
            obtain ⟨k, ty'⟩ := r
            rcases (tveLookup_db_merge_some x 0 _ _ k ty').1 hm with hh | ⟨_, hh⟩
            · rw [Aux.PD_tvl_dst_none x targs E1 0 a] at hh; cases hh
            · rw [(bind_tvar_rewrites (α := Unit) (β := Unit)).2.2.2.2.2.1,
                Aux.PD_tvl_inc_none x E2 _ _ b] at hh
              cases hh
      unfold lookup_var
      rw [hE']
      exact h3
  -- fn
  · intro tenv tenvE n e t1 t2 h1 _ ih E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    rw [Tfn, deBruijn_subst]
    have i := ih (Bind_name n 0 t1 E1) E2 targs tvs h0 hab hc hv (Aux.PD_ok_bind_name0 h1 hok) he rfl
    rw [Aux.PD_dst_bn] at i
    exact type_e.fn (Aux.PD_cfS h0 he h1) i
  -- app
  · intro tenv tenvE o es ts ty _ h2 h3 ih E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    exact type_e.app (ih E1 E2 targs tvs h0 hab hc hv hok he rfl) (type_op_subst _ _ _ _ _ h2)
      (Aux.PD_cfS h0 he h3)
  -- log
  · intro tenv tenvE l e1 e2 _ _ ih1 ih2 E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    have i1 := ih1 E1 E2 targs tvs h0 hab hc hv hok he rfl
    have i2 := ih2 E1 E2 targs tvs h0 hab hc hv hok he rfl
    rw [Tbool, Aux.PD_S_nil] at i1 i2 ⊢
    exact type_e.log i1 i2
  -- if
  · intro tenv tenvE e1 e2 e3 ty _ _ _ ih1 ih2 ih3 E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    have i1 := ih1 E1 E2 targs tvs h0 hab hc hv hok he rfl
    rw [Tbool, Aux.PD_S_nil] at i1
    exact type_e.«if» i1 (ih2 E1 E2 targs tvs h0 hab hc hv hok he rfl)
      (ih3 E1 E2 targs tvs h0 hab hc hv hok he rfl)
  -- mat
  · intro tenv tenvE e pes t1 t2 bs _ hne h2 _ ih ih2 E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    refine type_e.mat
      (fun pe => MAP (fun (x, ty) =>
        (x, deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) ty)) (bs pe))
      (ih E1 E2 targs tvs h0 hab hc hv hok he rfl) hne ?_ ?_
    · intro pe hpe
      refine ⟨(h2 pe hpe).1, ?_⟩
      have := Aux.PD_tp_subst (num_tvs E1) tvs targs hab hc (Aux.PD_ntM h0 _ _) he (h2 pe hpe).2
      rw [Aux.PD_ntE h0]
      exact this
    · intro pe hpe
      have hp := (Aux.PD_tp_fv (h2 pe hpe).2).2
      have hok' := Aux.PD_ok_bvl 0 (bs pe) _ (by rw [Nat.zero_add]; exact hp) hok
      have := ih2 pe hpe (bind_var_list 0 (bs pe) E1) E2 targs tvs h0 hab hc hv hok' he
        (db_merge_bvl _ _ _ _).symm
      rw [Aux.PD_dst_bvl, num_tvs_bind_var_list] at this
      exact this
  -- let
  · intro tenv tenvE n e1 e2 t1 t2 h1 _ ih1 ih2 E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    have i1 := ih1 E1 E2 targs tvs h0 hab hc hv hok he rfl
    cases n with
    | none => exact type_e.«let» (n := none) i1 (ih2 E1 E2 targs tvs h0 hab hc hv hok he rfl)
    | some n' =>
      have c1 := Aux.PD_te_fv h1 hok hv
      have i2 := ih2 (Bind_name n' 0 t1 E1) E2 targs tvs h0 hab hc hv
        (Aux.PD_ok_bind_name0 c1 hok) he rfl
      rw [Aux.PD_dst_bn] at i2
      exact type_e.«let» (n := some n') i1 i2
  -- letrec
  · intro tenv tenvE funs e ty bindings h1 _ ih3 ih E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    have hf := Aux.PD_type_funs_fv funs bindings h1
    rw [num_tvs_bind_var_list] at hf
    have hok' := Aux.PD_ok_bvl 0 bindings _ (by rw [Nat.zero_add]; exact hf) hok
    have i3 := ih3 (bind_var_list 0 bindings E1) E2 targs tvs h0 hab hc hv hok' he
      (db_merge_bvl _ _ _ _).symm
    have i := ih (bind_var_list 0 bindings E1) E2 targs tvs h0 hab hc hv hok' he
      (db_merge_bvl _ _ _ _).symm
    rw [Aux.PD_dst_bvl, num_tvs_bind_var_list] at i3 i
    exact type_e.letrec i3 i
  -- tannot
  · intro tenv tenvE e ty h1 h2 _ ih E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    have hcf : check_freevars (num_tvs E1) [] (type_name_subst tenv.t ty) :=
      check_freevars_type_name_subst [] ty _ tenv.t ⟨hab, h2, h1⟩
    have e0 := nil_deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) _ hcf
    have i := ih E1 E2 targs tvs h0 hab hc hv hok he rfl
    rw [e0] at i ⊢
    exact type_e.tannot h1 h2 i
  -- lannot
  · intro tenv tenvE e l ty _ ih E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    exact type_e.lannot (ih E1 E2 targs tvs h0 hab hc hv hok he rfl)
  -- open
  · intro tenv tenvE path opened e ty h1 _ ih E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    have ho := tenv_ok_open_tenv tenv path opened ⟨⟨hv, hc, hab⟩, h1⟩
    have hx := extend_dec_tenv_ok opened tenv ⟨ho, ⟨hv, hc, hab⟩⟩
    have i := ih (tveMask (fun n => IS_SOME (nsLookup opened.v (Short n))) E1)
      (tveMask (fun n => IS_SOME (nsLookup opened.v (Short n))) E2) targs tvs
      (by rw [Aux.PD_num_tvs_tveMask]; exact h0) hx.2.2 hx.2.1 hx.1
      (tenv_val_exp_ok_tveMask _ _ hok) he
      (by rw [tveMask_db_merge, Aux.PD_tveMask_bind_tvar])
    rw [Aux.PD_num_tvs_tveMask, ← tveMask_deBruijn_subst_tenvE, ← Aux.PD_tveMask_bind_tvar,
      ← tveMask_db_merge] at i
    exact type_e.«open» h1 i
  -- assert
  · intro tenv tenvE e sa ty _ h2 ih E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    refine type_e.assert (ih E1 E2 targs tvs h0 hab hc hv hok he rfl) ?_
    rw [Aux.PD_ntE h0]
    exact Aux.PD_tsh_subst (num_tvs E1) tvs targs hab hc (Aux.PD_ntM h0 _ _) he sa ty h2
  -- type_es nil
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact type_es.nil
  -- type_es cons
  · intro tenv tenvE e es ty ts _ _ ih1 ih2 E1 E2 targs tvs h0 hab hc hv hok he heq
    exact type_es.cons (ih1 E1 E2 targs tvs h0 hab hc hv hok he heq)
      (ih2 E1 E2 targs tvs h0 hab hc hv hok he heq)
  -- type_funs nil
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact type_funs.nil
  -- type_funs cons
  · intro tenv tenvE fn n e funs bindings t1 t2 h1 _ _ h4 ih1 ih2 E1 E2 targs tvs h0 hab hc hv hok he heq
    subst heq
    have hc1 : check_freevars (num_tvs (db_merge E1 (bind_tvar (LENGTH targs) E2))) [] t1 := by
      have := h1
      rw [Tfn, Aux.PD_cf_tapp] at this
      exact this.1
    have i1 := ih1 (Bind_name n 0 t1 E1) E2 targs tvs h0 hab hc hv (Aux.PD_ok_bind_name0 hc1 hok) he rfl
    rw [Aux.PD_dst_bn] at i1
    have i2 := ih2 E1 E2 targs tvs h0 hab hc hv hok he rfl
    have eT : deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) (Tfn t1 t2) =
        Tfn (deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) t1)
          (deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) t2) := by
      rw [Tfn, deBruijn_subst]; rfl
    have hcT := Aux.PD_cfS h0 he h1
    rw [eT] at hcT
    show type_funs tenv _ ((fn, n, e) :: funs)
      ((fn, deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) (Tfn t1 t2)) ::
        MAP (fun (x, ty) =>
          (x, deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) ty)) bindings)
    rw [eT]
    exact type_funs.cons hcT i1 i2 (Aux.PD_ALOOKUP_map_none _ _ _ h4)

theorem _root_.Aux.PD_tes_subst {tenv : type_env} {tenvE : tenv_val_exp}
    (E1 E2 : tenv_val_exp) (targs : List t) (tvs : Nat)
    (h0 : num_tvs E2 = 0) (hab : tenv_abbrev_ok tenv.t) (hc : tenv_ctor_ok tenv.c)
    (hv : tenv_val_ok tenv.v) (hok : tenv_val_exp_ok tenvE) (he : EVERY (check_freevars tvs []) targs)
    (heq : tenvE = db_merge E1 (bind_tvar (LENGTH targs) E2)) :
    ∀ {es : List exp} {ts : List t}, type_es tenv tenvE es ts →
      type_es tenv (db_merge (deBruijn_subst_tenvE targs E1) (bind_tvar tvs E2)) es
        (MAP (deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs)) ts)
  | [], _, h => by cases h; exact type_es.nil
  | _ :: _, _, h => by
    cases h with
    | cons h1 h2 =>
      exact type_es.cons (Aux.PD_te_subst h1 E1 E2 targs tvs h0 hab hc hv hok he heq)
        (Aux.PD_tes_subst E1 E2 targs tvs h0 hab hc hv hok he heq h2)

theorem _root_.Aux.PD_tfuns_subst {tenv : type_env} {tenvE : tenv_val_exp}
    (E1 E2 : tenv_val_exp) (targs : List t) (tvs : Nat)
    (h0 : num_tvs E2 = 0) (hab : tenv_abbrev_ok tenv.t) (hc : tenv_ctor_ok tenv.c)
    (hv : tenv_val_ok tenv.v) (hok : tenv_val_exp_ok tenvE) (he : EVERY (check_freevars tvs []) targs)
    (heq : tenvE = db_merge E1 (bind_tvar (LENGTH targs) E2)) :
    ∀ {funs : List (varN × varN × exp)} {env : List (varN × t)}, type_funs tenv tenvE funs env →
      type_funs tenv (db_merge (deBruijn_subst_tenvE targs E1) (bind_tvar tvs E2)) funs
        (MAP (fun (x, ty) =>
          (x, deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) ty)) env)
  | [], _, h => by cases h; exact type_funs.nil
  | (fn, n, e) :: funs, _, h => by
    cases h with
    | @cons _ _ _ _ _ _ bindings t1 t2 h1 h2 h3 h4 =>
      subst heq
      have hc1 : check_freevars (num_tvs (db_merge E1 (bind_tvar (LENGTH targs) E2))) [] t1 := by
        have := h1
        rw [Tfn, Aux.PD_cf_tapp] at this
        exact this.1
      have i1 := Aux.PD_te_subst h2 (Bind_name n 0 t1 E1) E2 targs tvs h0 hab hc hv
        (Aux.PD_ok_bind_name0 hc1 hok) he rfl
      rw [Aux.PD_dst_bn] at i1
      have i2 := Aux.PD_tfuns_subst E1 E2 targs tvs h0 hab hc hv hok he rfl h3
      have eT : deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) (Tfn t1 t2) =
          Tfn (deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) t1)
            (deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) t2) := by
        rw [Tfn, deBruijn_subst]; rfl
      have hcT := Aux.PD_cfS h0 he h1
      rw [eT] at hcT
      show type_funs tenv _ ((fn, n, e) :: funs)
        ((fn, deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) (Tfn t1 t2)) ::
          MAP (fun (x, ty) =>
            (x, deBruijn_subst (num_tvs E1) (MAP (deBruijn_inc 0 (num_tvs E1)) targs) ty)) bindings)
      rw [eT]
      exact type_funs.cons hcT i1 i2 (Aux.PD_ALOOKUP_map_none _ _ _ h4)

/- HOL4: Theorem type_e_subst:
 (!tenv tenvE e t. type_e tenv tenvE e t ⇒
    !tenvE1 targs tvs targs' tenvE2.
      num_tvs tenvE2 = 0 ∧
      tenv_abbrev_ok tenv.t ∧
      tenv_ctor_ok tenv.c ∧
      tenv_val_ok tenv.v ∧
      tenv_val_exp_ok tenvE ∧
      EVERY (check_freevars tvs []) targs ∧
      tenvE = db_merge tenvE1 (bind_tvar (LENGTH targs) tenvE2) ∧
      targs' = MAP (deBruijn_inc 0 (num_tvs tenvE1)) targs
      ⇒
      type_e tenv (db_merge (deBruijn_subst_tenvE targs tenvE1) (bind_tvar tvs tenvE2))
                   e
                   (deBruijn_subst (num_tvs tenvE1) targs' t)) ∧
 (!tenv tenvE es ts. type_es tenv tenvE es ts ⇒
    !tenvE1 targs tvs targs' tenvE2.
      num_tvs tenvE2 = 0 ∧
      tenv_abbrev_ok tenv.t ∧
      tenv_ctor_ok tenv.c ∧
      tenv_val_ok tenv.v ∧
      tenv_val_exp_ok tenvE ∧
      EVERY (check_freevars tvs []) targs ∧
      tenvE = db_merge tenvE1 (bind_tvar (LENGTH targs) tenvE2) ∧
      targs' = MAP (deBruijn_inc 0 (num_tvs tenvE1)) targs
      ⇒
      type_es tenv (db_merge (deBruijn_subst_tenvE targs tenvE1) (bind_tvar tvs tenvE2))
                  es
                  (MAP (deBruijn_subst (num_tvs tenvE1) targs') ts)) ∧
 (!tenv tenvE funs env. type_funs tenv tenvE funs env ⇒
    !tenvE1 targs tvs targs' tenvE2.
      num_tvs tenvE2 = 0 ∧
      tenv_abbrev_ok tenv.t ∧
      tenv_ctor_ok tenv.c ∧
      tenv_val_ok tenv.v ∧
      tenv_val_exp_ok tenvE ∧
      EVERY (check_freevars tvs []) targs ∧
      tenvE = db_merge tenvE1 (bind_tvar (LENGTH targs) tenvE2) ∧
      targs' = MAP (deBruijn_inc 0 (num_tvs tenvE1)) targs
      ⇒
      type_funs tenv (db_merge (deBruijn_subst_tenvE targs tenvE1) (bind_tvar tvs tenvE2))
                      funs
                      (MAP (\(x,t). (x, deBruijn_subst (num_tvs tenvE1) targs' t)) env)) -/
theorem type_e_subst :
    (∀ (tenv : type_env) (tenvE : tenv_val_exp) (e : exp) (ty : t),
      type_e tenv tenvE e ty →
      ∀ (tenvE1 : tenv_val_exp) (targs : List t) (tvs : Nat) (targs' : List t) (tenvE2 : tenv_val_exp),
        num_tvs tenvE2 = 0 ∧
        tenv_abbrev_ok tenv.t ∧
        tenv_ctor_ok tenv.c ∧
        tenv_val_ok tenv.v ∧
        tenv_val_exp_ok tenvE ∧
        EVERY (check_freevars tvs []) targs ∧
        tenvE = db_merge tenvE1 (bind_tvar (LENGTH targs) tenvE2) ∧
        targs' = MAP (deBruijn_inc 0 (num_tvs tenvE1)) targs →
        type_e tenv (db_merge (deBruijn_subst_tenvE targs tenvE1) (bind_tvar tvs tenvE2))
          e (deBruijn_subst (num_tvs tenvE1) targs' ty)) ∧
    (∀ (tenv : type_env) (tenvE : tenv_val_exp) (es : List exp) (ts : List t),
      type_es tenv tenvE es ts →
      ∀ (tenvE1 : tenv_val_exp) (targs : List t) (tvs : Nat) (targs' : List t) (tenvE2 : tenv_val_exp),
        num_tvs tenvE2 = 0 ∧
        tenv_abbrev_ok tenv.t ∧
        tenv_ctor_ok tenv.c ∧
        tenv_val_ok tenv.v ∧
        tenv_val_exp_ok tenvE ∧
        EVERY (check_freevars tvs []) targs ∧
        tenvE = db_merge tenvE1 (bind_tvar (LENGTH targs) tenvE2) ∧
        targs' = MAP (deBruijn_inc 0 (num_tvs tenvE1)) targs →
        type_es tenv (db_merge (deBruijn_subst_tenvE targs tenvE1) (bind_tvar tvs tenvE2))
          es (MAP (deBruijn_subst (num_tvs tenvE1) targs') ts)) ∧
    (∀ (tenv : type_env) (tenvE : tenv_val_exp) (funs : List (varN × varN × exp)) (env : List (varN × t)),
      type_funs tenv tenvE funs env →
      ∀ (tenvE1 : tenv_val_exp) (targs : List t) (tvs : Nat) (targs' : List t) (tenvE2 : tenv_val_exp),
        num_tvs tenvE2 = 0 ∧
        tenv_abbrev_ok tenv.t ∧
        tenv_ctor_ok tenv.c ∧
        tenv_val_ok tenv.v ∧
        tenv_val_exp_ok tenvE ∧
        EVERY (check_freevars tvs []) targs ∧
        tenvE = db_merge tenvE1 (bind_tvar (LENGTH targs) tenvE2) ∧
        targs' = MAP (deBruijn_inc 0 (num_tvs tenvE1)) targs →
        type_funs tenv (db_merge (deBruijn_subst_tenvE targs tenvE1) (bind_tvar tvs tenvE2))
          funs (MAP (fun (x, ty) => (x, deBruijn_subst (num_tvs tenvE1) targs' ty)) env)) := by
  refine ⟨fun tenv tenvE e ty h E1 targs tvs targs' E2 ⟨h0, hab, hc, hv, hok, he, heq, ht⟩ => ?_,
    fun tenv tenvE es ts h E1 targs tvs targs' E2 ⟨h0, hab, hc, hv, hok, he, heq, ht⟩ => ?_,
    fun tenv tenvE funs env h E1 targs tvs targs' E2 ⟨h0, hab, hc, hv, hok, he, heq, ht⟩ => ?_⟩
  · subst ht; exact Aux.PD_te_subst h E1 E2 targs tvs h0 hab hc hv hok he heq
  · subst ht; exact Aux.PD_tes_subst E1 E2 targs tvs h0 hab hc hv hok he heq h
  · subst ht; exact Aux.PD_tfuns_subst E1 E2 targs tvs h0 hab hc hv hok he heq h

/- HOL4: Theorem type_funs_Tfn:
   ∀tenv tenvE funs bindings tvs t n.
    type_funs tenv tenvE funs bindings ∧
    ALOOKUP bindings n = SOME t
    ⇒
    ∃t1 t2. (t = Tfn t1 t2) ∧ check_freevars (num_tvs tenvE) [] (Tfn t1 t2)
  (the bound `tvs` is unused; export: type_vars 'a) -/
theorem type_funs_Tfn {α : Type} :
    ∀ (tenv : type_env) (tenvE : tenv_val_exp) (funs : List (varN × varN × exp))
      (bindings : List (varN × t)) (tvs : α) (ty : t) (n : varN),
      type_funs tenv tenvE funs bindings ∧
      ALOOKUP bindings n = some ty →
      ∃ t1 t2, ty = Tfn t1 t2 ∧ check_freevars (num_tvs tenvE) [] (Tfn t1 t2) := by
  intro tenv tenvE funs
  induction funs with
  | nil => intro bindings _ ty n ⟨h, hl⟩; cases h; cases hl
  | cons f funs ih =>
    intro bindings tvs ty n ⟨h, hl⟩
    cases h with
    | @cons _ _ fn _ _ _ bs t1 t2 hc _ h3 _ =>
      simp only [ALOOKUP] at hl
      by_cases hf : fn = n
      · rw [if_pos hf] at hl; cases hl; exact ⟨t1, t2, rfl, hc⟩
      · rw [if_neg hf] at hl; exact ih bs tvs ty n ⟨h3, hl⟩

/- HOL4: Theorem type_funs_lookup:
 ∀fn tenvE funs bindings n e tenv.
  MEM (fn,n,e) funs ∧
  type_funs tenv tenvE funs bindings
  ⇒
  (∃t. ALOOKUP bindings fn = SOME t) -/
theorem type_funs_lookup :
    ∀ (fn : varN) (tenvE : tenv_val_exp) (funs : List (varN × varN × exp)) (bindings : List (varN × t))
      (n : varN) (e : exp) (tenv : type_env),
      MEM (fn, n, e) funs ∧
      type_funs tenv tenvE funs bindings →
      ∃ ty, ALOOKUP bindings fn = some ty := by
  intro fn tenvE funs
  induction funs with
  | nil => intro bindings n e tenv ⟨hm, _⟩; cases hm
  | cons f funs ih =>
    intro bindings n e tenv ⟨hm, h⟩
    cases h with
    | @cons _ _ fn' n' e' _ bs t1 t2 _ _ h3 _ =>
      simp only [ALOOKUP]
      by_cases hf : fn' = fn
      · rw [if_pos hf]; exact ⟨_, rfl⟩
      · rw [if_neg hf]
        simp only [MEM, List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, _, _⟩ | hm
        · exact absurd rfl hf
        · exact ih bs n e tenv ⟨hm, h3⟩

/- HOL4: Theorem type_funs_find_recfun:
 ∀fn env funs bindings e tenv tenvE t.
  ALOOKUP bindings fn = SOME t ∧
  type_funs tenv tenvE funs bindings
  ⇒
  (∃n e. find_recfun fn funs = SOME (n,e))
  (the bound `env` and the outer `e` are unused; export: type_vars 'a 'b) -/
theorem type_funs_find_recfun {α β : Type} :
    ∀ (fn : varN) (env : α) (funs : List (varN × varN × exp)) (bindings : List (varN × t)) (e : β)
      (tenv : type_env) (tenvE : tenv_val_exp) (ty : t),
      ALOOKUP bindings fn = some ty ∧
      type_funs tenv tenvE funs bindings →
      ∃ n e, find_recfun fn funs = some (n, e) := by
  intro fn env funs
  induction funs with
  | nil => intro bindings e tenv tenvE ty ⟨hl, h⟩; cases h; cases hl
  | cons f funs ih =>
    intro bindings e tenv tenvE ty ⟨hl, h⟩
    cases h with
    | @cons _ _ fn' n' e' _ bs t1 t2 _ _ h3 _ =>
      simp only [ALOOKUP] at hl
      simp only [find_recfun]
      by_cases hf : fn' = fn
      · rw [if_pos hf]; exact ⟨_, _, rfl⟩
      · rw [if_neg hf] at hl ⊢; exact ih bs e tenv tenvE ty ⟨hl, h3⟩

/- HOL4: Theorem type_recfun_lookup:
   ∀fn funs n e tenv tenvE bindings tvs t1 t2.
    find_recfun fn funs = SOME (n,e) ∧
    type_funs tenv tenvE funs bindings ∧
    ALOOKUP bindings fn = SOME (Tfn t1 t2)
    ⇒
    type_e tenv (Bind_name n 0 t1 tenvE) e t2 ∧
    check_freevars (num_tvs tenvE) [] (Tfn t1 t2)
  (the bound `tvs` is unused; export: type_vars 'a) -/
theorem type_recfun_lookup {α : Type} :
    ∀ (fn : varN) (funs : List (varN × varN × exp)) (n : varN) (e : exp) (tenv : type_env)
      (tenvE : tenv_val_exp) (bindings : List (varN × t)) (tvs : α) (t1 t2 : t),
      find_recfun fn funs = some (n, e) ∧
      type_funs tenv tenvE funs bindings ∧
      ALOOKUP bindings fn = some (Tfn t1 t2) →
      type_e tenv (Bind_name n 0 t1 tenvE) e t2 ∧
      check_freevars (num_tvs tenvE) [] (Tfn t1 t2) := by
  intro fn funs
  induction funs with
  | nil => intro n e tenv tenvE bindings _ t1 t2 ⟨hf, _, _⟩; cases hf
  | cons f funs ih =>
    intro n e tenv tenvE bindings tvs t1 t2 ⟨hf, h, hl⟩
    cases h with
    | @cons _ _ fn' n' e' _ bs a b hc he h3 _ =>
      simp only [ALOOKUP] at hl
      simp only [find_recfun] at hf
      by_cases hfn : fn' = fn
      · rw [if_pos hfn] at hl hf
        simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        simp only [Option.some.injEq, Tfn, t.Tapp.injEq, List.cons.injEq, and_true] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact ⟨he, hc⟩
      · rw [if_neg hfn] at hl hf; exact ih n e tenv tenvE bs tvs t1 t2 ⟨hf, h3, hl⟩

/- HOL4: Theorem type_funs_distinct:
 ∀tenv tenvE funs bindings .
  type_funs tenv tenvE funs bindings
  ⇒
  ALL_DISTINCT (MAP (λ(x,y,z). x) funs) -/
theorem type_funs_distinct :
    ∀ (tenv : type_env) (tenvE : tenv_val_exp) (funs : List (varN × varN × exp)) (bindings : List (varN × t)),
      type_funs tenv tenvE funs bindings →
      ALL_DISTINCT (MAP (fun (x, y, z) => x) funs) := by
  intro tenv tenvE funs
  induction funs with
  | nil => intro bindings _; trivial
  | cons f funs ih =>
    intro bindings h
    cases h with
    | @cons _ _ fn' n' e' _ bs a b _ _ h3 hn =>
      have hm := type_funs_MAP_FST funs tenv tenvE bs h3
      simp only [MAP] at hm
      have e1 : List.map (fun ((x, y, z) : varN × varN × exp) => x) funs = List.map Prod.fst funs :=
        Aux.PD_map_congr (fun p _ => rfl)
      simp only [MAP, List.map_cons, ALL_DISTINCT]
      refine ⟨?_, ih bs h3⟩
      rw [e1, hm]
      exact Aux.PD_ALOOKUP_none bs fn' hn

/- HOL4: Theorem type_funs_tenv_exp_ok:
   !funs env tenv tenvE tvs bindings.
    num_tvs tenvE = 0 ∧
    type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs env
    ⇒
    tenv_val_exp_ok (bind_var_list tvs env Empty) -/
theorem type_funs_tenv_exp_ok :
    ∀ (funs : List (varN × varN × exp)) (env : List (varN × t)) (tenv : type_env) (tenvE : tenv_val_exp)
      (tvs : Nat) (bindings : List (varN × t)),
      num_tvs tenvE = 0 ∧
      type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs env →
      tenv_val_exp_ok (bind_var_list tvs env tenv_val_exp.Empty) := by
  intro funs env tenv tenvE tvs bindings ⟨h0, h1⟩
  have := Aux.PD_type_funs_fv funs env h1
  rw [num_tvs_bind_var_list, (bind_tvar_rewrites (α := Unit) (β := Unit)).2.1, h0] at this
  exact Aux.PD_ok_bvl tvs env tenv_val_exp.Empty this trivial

/- HOL4: Theorem type_e_subst_lem[local]:
  ∀tenv tenvE e t targs tvs targs'.
  type_e tenv (Bind_name x 0 t1 (bind_tvar (LENGTH targs) tenvE)) e t ∧
  num_tvs tenvE = 0 ∧
  tenv_abbrev_ok tenv.t ∧
  tenv_ctor_ok tenv.c ∧
  tenv_val_ok tenv.v ∧
  tenv_val_exp_ok (bind_tvar (LENGTH targs) tenvE) ∧
  EVERY (check_freevars tvs []) targs ∧
  check_freevars (LENGTH targs) [] t1
  ⇒
  type_e tenv (Bind_name x 0 (deBruijn_subst 0 targs t1) (bind_tvar tvs tenvE)) e (deBruijn_subst 0 targs t)
  (free `x t1` quantified first; the bound `targs'` is unused, its type is a type variable) -/
theorem type_e_subst_lem {α : Type} :
    ∀ (x : varN) (t1 : t),
    ∀ (tenv : type_env) (tenvE : tenv_val_exp) (e : exp) (ty : t) (targs : List t) (tvs : Nat) (targs' : α),
      type_e tenv (Bind_name x 0 t1 (bind_tvar (LENGTH targs) tenvE)) e ty ∧
      num_tvs tenvE = 0 ∧
      tenv_abbrev_ok tenv.t ∧
      tenv_ctor_ok tenv.c ∧
      tenv_val_ok tenv.v ∧
      tenv_val_exp_ok (bind_tvar (LENGTH targs) tenvE) ∧
      EVERY (check_freevars tvs []) targs ∧
      check_freevars (LENGTH targs) [] t1 →
      type_e tenv (Bind_name x 0 (deBruijn_subst 0 targs t1) (bind_tvar tvs tenvE)) e
        (deBruijn_subst 0 targs ty) := by
  intro x t1 tenv tenvE e ty targs tvs _ ⟨h, h0, hab, hc, hv, hok, he, hcf⟩
  have hok' : tenv_val_exp_ok (Bind_name x 0 t1 (bind_tvar (LENGTH targs) tenvE)) :=
    Aux.PD_ok_bind_name0
      (by rw [(bind_tvar_rewrites (α := Unit) (β := Unit)).2.1, h0, Nat.add_zero]; exact hcf) hok
  have i := Aux.PD_te_subst h (Bind_name x 0 t1 .Empty) tenvE targs tvs h0 hab hc hv hok' he rfl
  rw [Aux.PD_dst_bn] at i
  have e0 : num_tvs tenv_val_exp.Empty = 0 := rfl
  have e0' : num_tvs (Bind_name x 0 t1 tenv_val_exp.Empty) = 0 := rfl
  have e1 : MAP (deBruijn_inc 0 0) targs = targs := deBruijn_inc0.2 targs 0
  rw [e0', e0, e1] at i
  exact i

/- HOL4: Definition type_def_to_ctMap_def:
  (type_def_to_ctMap tenvT next_stamp [] [] = []) ∧
  (type_def_to_ctMap tenvT next_stamp ((tvs,tn,ctors)::tds) (id::ids) =
    type_def_to_ctMap tenvT (next_stamp + 1) tds ids ++
    REVERSE
      (MAPi (\pos (cn,ts).
        (TypeStamp cn next_stamp pos, (tvs, MAP (type_name_subst tenvT) ts, id)))
        ctors))
  (unspecified when the two lists have different lengths: an opaque value that depends on all
  arguments) -/
opaque type_def_to_ctMap_unspec {α β γ : Type} :
    «namespace» mlstring mlstring (List mlstring × t) → Nat →
    List (α × β × List (conN × List ast_t)) → List γ → List (stamp × (α × List t × γ))

def type_def_to_ctMap {α β γ : Type} (tenvT : «namespace» mlstring mlstring (List mlstring × t)) :
    Nat → List (α × β × List (conN × List ast_t)) → List γ → List (stamp × (α × List t × γ))
  | next_stamp, [], [] => []
  | next_stamp, (tvs, tn, ctors) :: tds, i :: ids =>
    type_def_to_ctMap tenvT (next_stamp + 1) tds ids ++
    REVERSE (MAPi (fun pos (cn, ts) =>
      (TypeStamp cn next_stamp pos, (tvs, MAP (type_name_subst tenvT) ts, i))) ctors)
  | next_stamp, tds, ids => type_def_to_ctMap_unspec tenvT next_stamp tds ids

theorem _root_.Aux.PD_mem_MAPi {α β : Type} :
    ∀ (l : List α) (f : Nat → α → β) (y : β), y ∈ MAPi f l → ∃ n a, a ∈ l ∧ y = f n a
  | [], _, _, h => by simp [MAPi] at h
  | a :: l, f, y, h => by
    rw [MAPi] at h
    rcases List.mem_cons.1 h with h | h
    · exact ⟨0, a, by simp, h⟩
    · obtain ⟨n, b, hb, rfl⟩ := Aux.PD_mem_MAPi l _ y h
      exact ⟨n + 1, b, List.mem_cons_of_mem _ hb, rfl⟩

theorem _root_.Aux.PD_tdc_mem {α β γ : Type} (tenvT : «namespace» mlstring mlstring (List mlstring × t)) :
    ∀ (next : Nat) (tds : List (α × β × List (conN × List ast_t))) (ids : List γ)
      (p : stamp × (α × List t × γ)),
      p ∈ type_def_to_ctMap tenvT next tds ids → tds.length = ids.length →
      ∃ k, ∃ (hk : k < tds.length) (hk' : k < ids.length), ∃ cn ts pos,
        (cn, ts) ∈ (tds[k]).2.2 ∧
        p = (TypeStamp cn (next + k) pos, ((tds[k]).1, MAP (type_name_subst tenvT) ts, ids[k]))
  | _, [], [], p, h, _ => by simp [type_def_to_ctMap] at h
  | next, (tvs, tn, ctors) :: tds, i :: ids, p, h, hl => by
    simp only [type_def_to_ctMap] at h
    rcases List.mem_append.1 h with h | h
    · have hl' : tds.length = ids.length := by simpa using hl
      obtain ⟨k, hk, hk', cn, ts, pos, hm, rfl⟩ := Aux.PD_tdc_mem tenvT (next + 1) tds ids p h hl'
      refine ⟨k + 1, by simp; omega, by simp; omega, cn, ts, pos, by simpa using hm, ?_⟩
      simp only [List.getElem_cons_succ]
      rw [show next + 1 + k = next + (k + 1) by omega]
    · simp only [REVERSE, List.mem_reverse] at h
      obtain ⟨pos, ⟨cn, ts⟩, hm, rfl⟩ := Aux.PD_mem_MAPi _ _ _ h
      exact ⟨0, by simp, by simp, cn, ts, pos, hm, rfl⟩
  | _, [], _ :: _, _, _, hl => by simp at hl
  | _, _ :: _, [], _, _, hl => by simp at hl

/- HOL4: Theorem mem_type_def_to_ctMap:
   !tenvT next tds ids stamp x.
    MEM (stamp,x) (type_def_to_ctMap tenvT next tds ids) ∧
    LENGTH tds = LENGTH ids
    ⇒
    ?cn i pos. stamp = TypeStamp cn i pos ∧ next ≤ i ∧ i < next + LENGTH tds
  (Lean: the bound `stamp` is written `st`) -/
theorem mem_type_def_to_ctMap {α β γ : Type} :
    ∀ (tenvT : «namespace» mlstring mlstring (List mlstring × t)) (next : Nat)
      (tds : List (α × β × List (conN × List ast_t))) (ids : List γ) (st : stamp) (x : α × List t × γ),
      MEM (st, x) (type_def_to_ctMap tenvT next tds ids) ∧
      LENGTH tds = LENGTH ids →
      ∃ cn i pos, st = TypeStamp cn i pos ∧ next ≤ i ∧ i < next + LENGTH tds := by
  intro tenvT next tds ids st x ⟨h, hl⟩
  obtain ⟨k, hk, _, cn, _, pos, _, he⟩ := Aux.PD_tdc_mem tenvT next tds ids (st, x) h hl
  simp only [Prod.mk.injEq] at he
  exact ⟨cn, next + k, pos, he.1, Nat.le_add_right _ _, by simp only [LENGTH]; omega⟩

/- HOL4: Theorem o_f_FRANGE2[local]:
  (?x. y = f x ∧ x ∈ FRANGE g) ⇒ y ∈ FRANGE (f o_f g)
  (free `y f g` quantified; `Nonempty` is needed by `FRANGE`) -/
theorem o_f_FRANGE2 {α β γ : Type} [Nonempty β] [Nonempty γ] :
    ∀ (y : γ) (f : β → γ) (g : fmap α β),
      (∃ x, y = f x ∧ IN x (FRANGE g)) → IN y (FRANGE (o_f f g)) := by
  rintro y f g ⟨x, rfl, k, hk, hx⟩
  refine ⟨k, ?_, ?_⟩
  · unfold FDOM at hk ⊢
    show ((g.look k).map f).isSome = true
    cases h : g.look k with
    | none => rw [h] at hk; cases hk
    | some z => rfl
  · unfold FAPPLY at hx ⊢
    show (match (g.look k).map f with | some y => y | none => _) = f x
    cases h : g.look k with
    | none => unfold FDOM at hk; rw [h] at hk; cases hk
    | some z => rw [h] at hx; simp only at hx; subst hx; rfl

theorem _root_.Aux.PD_FEVERY_iff {α β : Type} [Nonempty β] (P : α × β → Prop) (f : fmap α β) :
    FEVERY P f ↔ ∀ k v, FLOOKUP f k = some v → P (k, v) := by
  unfold FEVERY FAPPLY FLOOKUP
  constructor
  · intro h k v hk
    have := h k (by show (f.look k).isSome = true; rw [hk]; rfl)
    simp only [hk] at this
    exact this
  · intro h k _
    cases hl : f.look k with
    | none =>
      have hk : FDOM f k := by assumption
      have : (f.look k).isSome = true := hk
      rw [hl] at this; cases this
    | some v => simp only; exact h k v hl

theorem _root_.Aux.PD_FUNION_cases {α β : Type} {f g : fmap α β} {k : α} {v : β}
    (h : FLOOKUP (FUNION f g) k = some v) :
    FLOOKUP f k = some v ∨ (FLOOKUP f k = none ∧ FLOOKUP g k = some v) := by
  rw [Aux.PD_FUNION_FLOOKUP] at h
  cases hf : FLOOKUP f k with
  | none => simp only [hf] at h; exact Or.inr ⟨rfl, h⟩
  | some y => simp only [hf, Option.some.injEq] at h; subst h; exact Or.inl rfl

theorem _root_.Aux.PD_FRANGE_of_lookup {α β : Type} [Nonempty β] {g : fmap α β} {k : α} {x : β}
    (h : FLOOKUP g k = some x) : IN x (FRANGE g) := by
  unfold FLOOKUP at h
  refine ⟨k, ?_, ?_⟩
  · show (g.look k).isSome = true
    rw [h]; rfl
  · unfold FAPPLY; rw [h]

/- HOL4: Theorem ctMap_ok_merge_imp:
   !ctMap1 ctMap2.
    DISJOINT (FRANGE ((SND o SND) o_f ctMap1)) (FRANGE ((SND o SND) o_f ctMap2)) ∧
    ctMap_ok ctMap1 ∧ ctMap_ok ctMap2 ⇒
    ctMap_ok (FUNION ctMap1 ctMap2) -/
theorem ctMap_ok_merge_imp :
    ∀ (ctMap1 ctMap2 : ctMap),
      DISJOINT (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap1)) (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap2)) ∧
      ctMap_ok ctMap1 ∧ ctMap_ok ctMap2 →
      ctMap_ok (FUNION ctMap1 ctMap2) := by
  intro cm1 cm2 ⟨hd, ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩⟩
  have in1 : ∀ {k tvs ts ti}, FLOOKUP cm1 k = some (tvs, ts, ti) →
      IN ti (FRANGE (o_f (Prod.snd ∘ Prod.snd) cm1)) := fun hk =>
    o_f_FRANGE2 _ (Prod.snd ∘ Prod.snd) cm1 ⟨_, rfl, Aux.PD_FRANGE_of_lookup hk⟩
  have in2 : ∀ {k tvs ts ti}, FLOOKUP cm2 k = some (tvs, ts, ti) →
      IN ti (FRANGE (o_f (Prod.snd ∘ Prod.snd) cm2)) := fun hk =>
    o_f_FRANGE2 _ (Prod.snd ∘ Prod.snd) cm2 ⟨_, rfl, Aux.PD_FRANGE_of_lookup hk⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Aux.PD_FEVERY_iff] at a1 a2 ⊢
    rintro k ⟨tvs, ts, ti⟩ hk
    rcases Aux.PD_FUNION_cases hk with hk | ⟨_, hk⟩
    · exact a1 k _ hk
    · exact a2 k _ hk
  · intro ex tvs ts ti hk
    rcases Aux.PD_FUNION_cases hk with hk | ⟨_, hk⟩
    · exact b1 _ _ _ _ hk
    · exact b2 _ _ _ _ hk
  · intro cn x pos tvs ts ti hk
    rcases Aux.PD_FUNION_cases hk with hk | ⟨_, hk⟩
    · exact c1 _ _ _ _ _ _ hk
    · exact c2 _ _ _ _ _ _ hk
  · intro s1 tvs1 ts1 ti s2 tvs2 ts2 ⟨hk1, hk2⟩
    rcases Aux.PD_FUNION_cases hk1 with hk1 | ⟨_, hk1⟩ <;>
      rcases Aux.PD_FUNION_cases hk2 with hk2 | ⟨_, hk2⟩
    · exact d1 _ _ _ _ _ _ _ ⟨hk1, hk2⟩
    · exact ((Aux.PD_DISJOINT_iff _ _).1 hd ti (in1 hk1) (in2 hk2)).elim
    · exact ((Aux.PD_DISJOINT_iff _ _).1 hd ti (in1 hk2) (in2 hk1)).elim
    · exact d2 _ _ _ _ _ _ _ ⟨hk1, hk2⟩

/- HOL4: Theorem ctMap_ok_lookup:
 !ctMap cn tvs ts ti tn.
  ctMap_ok ctMap ∧ (FLOOKUP ctMap tn = SOME (tvs,ts,ti))
  ⇒
  EVERY (check_freevars 0 tvs) ts
  (the bound `cn` is unused; export: type_vars 'a; the bound `ctMap` is written `cm`) -/
theorem ctMap_ok_lookup {α : Type} :
    ∀ (cm : ctMap) (cn : α) (tvs : List tvarN) (ts : List t) (ti : type_ident) (tn : stamp),
      ctMap_ok cm ∧ FLOOKUP cm tn = some (tvs, ts, ti) →
      EVERY (check_freevars 0 tvs) ts := by
  intro cm cn tvs ts ti tn ⟨hok, hl⟩
  have hd : FDOM cm tn := by
    show (cm.look tn).isSome = true
    unfold FLOOKUP at hl; rw [hl]; rfl
  have := hok.1 tn hd
  have he : FAPPLY cm tn = (tvs, ts, ti) := by
    unfold FAPPLY; unfold FLOOKUP at hl; rw [hl]
  rw [he] at this
  exact this

/- HOL4: Theorem type_def_to_ctMap_mem:
   !tenvT next tds tids.
    ALOOKUP (type_def_to_ctMap tenvT next tds tids) k = SOME x ∧
    LENGTH tds = LENGTH tids
    ⇒
    MEM (SND (SND x)) tids
  (free `k x` quantified first) -/
theorem type_def_to_ctMap_mem {α β γ : Type} :
    ∀ (k : stamp) (x : α × List t × γ),
    ∀ (tenvT : «namespace» mlstring mlstring (List mlstring × t)) (next : Nat)
      (tds : List (α × β × List (conN × List ast_t))) (tids : List γ),
      ALOOKUP (type_def_to_ctMap tenvT next tds tids) k = some x ∧
      LENGTH tds = LENGTH tids →
      MEM x.2.2 tids := by
  intro k x tenvT next tds tids ⟨h, hl⟩
  have hm := Aux.PD_ALOOKUP_some_mem _ k x h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
  obtain ⟨j, _, hj', _, _, _, _, rfl⟩ := Aux.PD_tdc_mem tenvT next tds tids p hp hl
  exact List.getElem_mem hj'

theorem _root_.Aux.PD_FLOOKUP_rev {α β : Type} (l : List (α × β)) (k : α) :
    FLOOKUP (FUPDATE_LIST FEMPTY (REVERSE l)) k = ALOOKUP l k := by
  unfold FUPDATE_LIST
  simp only [REVERSE, List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    show FLOOKUP (FUPDATE (l.foldr (fun x y => FUPDATE y x) FEMPTY) (a, b)) k = _
    rw [Aux.PD_FUPDATE_FLOOKUP, ih]
    simp only [ALOOKUP]
    by_cases h : k = a
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]

theorem _root_.Aux.PD_ALOOKUP_mem_pair {α β : Type} :
    ∀ (l : List (α × β)) (k : α) (v : β), ALOOKUP l k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (x, z) :: l, k, v, h => by
    simp only [ALOOKUP] at h
    by_cases hx : x = k
    · rw [if_pos hx] at h; cases h; subst hx; simp
    · rw [if_neg hx] at h; exact List.mem_cons_of_mem _ (Aux.PD_ALOOKUP_mem_pair l k v h)

theorem _root_.Aux.PD_nodup_getElem_inj {α : Type} :
    ∀ (l : List α) (i j : Nat) (hi : i < l.length) (hj : j < l.length),
      ALL_DISTINCT l → l[i] = l[j] → i = j
  | [], _, _, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | a :: l, 0, j + 1, _, hj, hd, h => by
    have hd' : ¬ a ∈ l ∧ ALL_DISTINCT l := hd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
    have hj2 : j < l.length := by simp only [List.length_cons] at hj; omega
    have : l[j] ∈ l := List.getElem_mem hj2
    rw [← h] at this
    exact absurd this hd'.1
  | a :: l, i + 1, 0, hi, _, hd, h => by
    have hd' : ¬ a ∈ l ∧ ALL_DISTINCT l := hd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
    have hi2 : i < l.length := by simp only [List.length_cons] at hi; omega
    have : l[i] ∈ l := List.getElem_mem hi2
    rw [h] at this
    exact absurd this hd'.1
  | a :: l, i + 1, j + 1, hi, hj, hd, h => by
    have hd' : ¬ a ∈ l ∧ ALL_DISTINCT l := hd
    simp only [List.getElem_cons_succ] at h
    rw [Aux.PD_nodup_getElem_inj l i j _ _ hd'.2 h]

theorem _root_.Aux.PD_cct_ctor (tenvT : «namespace» mlstring mlstring (List mlstring × t)) :
    ∀ (tds : List (List tvarN × mlstring × List (conN × List ast_t))) (tvs : List tvarN)
      (tn : mlstring) (ctors : List (conN × List ast_t)),
      check_ctor_tenv tenvT tds → (tvs, tn, ctors) ∈ tds →
      EVERY (fun (_cn, ts) => EVERY (check_freevars_ast tvs) ts ∧
        EVERY (check_type_names tenvT) ts) ctors
  | [], _, _, _, _, hm => by simp at hm
  | (a, b, c) :: tds, tvs, tn, ctors, hc, hm => by
    rw [check_ctor_tenv] at hc
    rcases List.mem_cons.1 hm with h | h
    · cases h; exact hc.2.2.1
    · exact Aux.PD_cct_ctor tenvT tds tvs tn ctors hc.2.2.2.2 h

/- HOL4: Theorem type_def_to_ctMap_preserves:
  LENGTH tds = LENGTH tids /\
  ctMap SUBMAP
    (FUNION (FEMPTY |++ REVERSE (type_def_to_ctMap tenvT next tds tids)) ctMap)
  ==>
  preserves_datatype_signatures (set tids) ctMap
    (FUNION (FEMPTY |++ REVERSE (type_def_to_ctMap tenvT next tds tids)) ctMap)
  (free `tds tids ctMap tenvT next` quantified; `ctMap` is written `cm`; export: type_vars 'a) -/
theorem type_def_to_ctMap_preserves {α : Type} :
    ∀ (tds : List (List tvarN × α × List (conN × List ast_t))) (tids : List type_ident) (cm : ctMap)
      (tenvT : «namespace» mlstring mlstring (List mlstring × t)) (next : Nat),
      LENGTH tds = LENGTH tids ∧
      SUBMAP cm (FUNION (FUPDATE_LIST FEMPTY (REVERSE (type_def_to_ctMap tenvT next tds tids))) cm) →
      preserves_datatype_signatures (LIST_TO_SET tids) cm
        (FUNION (FUPDATE_LIST FEMPTY (REVERSE (type_def_to_ctMap tenvT next tds tids))) cm) := by
  intro tds tids cm tenvT next ⟨hl, hsub⟩ ti hti
  apply Aux.PD_sig_ext
  intro cn n pos tvs ts
  constructor
  · intro h
    rcases Aux.PD_FUNION_cases h with h | ⟨_, h⟩
    · rw [Aux.PD_FLOOKUP_rev] at h
      exact absurd (type_def_to_ctMap_mem _ (tvs, ts, ti) tenvT next tds tids ⟨h, hl⟩) hti
    · exact h
  · intro h
    exact Aux.PD_SUBMAP_FLOOKUP hsub h

/- HOL4: Theorem type_def_to_ctMap_new_signature:
  DISJOINT (set tids) (FRANGE ((SND o SND) o_f ctMap)) /\
  MEM ti tids ==>
  datatype_signature
    (FUNION (FEMPTY |++ REVERSE (type_def_to_ctMap tenvT next tds tids)) ctMap)
    ti =
  datatype_signature (FEMPTY |++ REVERSE (type_def_to_ctMap tenvT next tds tids)) ti
  (free `tids ctMap ti tenvT next tds` quantified; `ctMap` is written `cm`; export: type_vars 'a) -/
theorem type_def_to_ctMap_new_signature {α : Type} :
    ∀ (tids : List type_ident) (cm : ctMap) (ti : type_ident)
      (tenvT : «namespace» mlstring mlstring (List mlstring × t)) (next : Nat)
      (tds : List (List tvarN × α × List (conN × List ast_t))),
      DISJOINT (LIST_TO_SET tids) (FRANGE (o_f (Prod.snd ∘ Prod.snd) cm)) ∧
      MEM ti tids →
      datatype_signature
          (FUNION (FUPDATE_LIST FEMPTY (REVERSE (type_def_to_ctMap tenvT next tds tids))) cm) ti =
        datatype_signature (FUPDATE_LIST FEMPTY (REVERSE (type_def_to_ctMap tenvT next tds tids))) ti := by
  intro tids cm ti tenvT next tds ⟨hd, hm⟩
  apply Aux.PD_sig_ext
  intro cn n pos tvs ts
  constructor
  · intro h
    rcases Aux.PD_FUNION_cases h with h | ⟨_, h⟩
    · exact h
    · exact ((Aux.PD_DISJOINT_iff _ _).1 hd ti hm
        (o_f_FRANGE2 _ (Prod.snd ∘ Prod.snd) cm ⟨_, rfl, Aux.PD_FRANGE_of_lookup h⟩)).elim
  · intro h
    rw [Aux.PD_FUNION_FLOOKUP, h]

/- HOL4: Theorem fupdate2_union[local]:
  !m a1 a2. m |++ a1 |++ a2 = FEMPTY |++ a2 ⊌ (m |++ a1) -/
theorem fupdate2_union {α β : Type} :
    ∀ (m : fmap α β) (a1 a2 : List (α × β)),
      FUPDATE_LIST (FUPDATE_LIST m a1) a2 = FUNION (FUPDATE_LIST FEMPTY a2) (FUPDATE_LIST m a1) := by
  intro m a1 a2
  apply Aux.PD_fmap_ext
  intro k
  rw [Aux.PD_FUPDATE_LIST_FLOOKUP a2 (FUPDATE_LIST m a1) k, Aux.PD_FUNION_FLOOKUP]
  cases FLOOKUP (FUPDATE_LIST FEMPTY a2) k <;> rfl

/- HOL4: Theorem ctMap_ok_type_defs:
   !tenvT next tds tids.
    ALL_DISTINCT tids ∧
    DISJOINT (set tids) (set prim_type_nums) ∧
    LENGTH tds = LENGTH tids ∧
    check_ctor_tenv tenvT tds ∧
    tenv_abbrev_ok tenvT
    ⇒
    ctMap_ok
      (FEMPTY |++
        REVERSE (type_def_to_ctMap tenvT next tds tids)) -/
theorem ctMap_ok_type_defs :
    ∀ (tenvT : «namespace» mlstring mlstring (List mlstring × t)) (next : Nat)
      (tds : List (List tvarN × mlstring × List (conN × List ast_t))) (tids : List type_ident),
      ALL_DISTINCT tids ∧
      DISJOINT (LIST_TO_SET tids) (LIST_TO_SET prim_type_nums) ∧
      LENGTH tds = LENGTH tids ∧
      check_ctor_tenv tenvT tds ∧
      tenv_abbrev_ok tenvT →
      ctMap_ok (FUPDATE_LIST FEMPTY (REVERSE (type_def_to_ctMap tenvT next tds tids))) := by
  intro tenvT next tds tids ⟨hdist, hdisj, hl, hc, hab⟩
  have key : ∀ k v,
      FLOOKUP (FUPDATE_LIST FEMPTY (REVERSE (type_def_to_ctMap tenvT next tds tids))) k = some v →
      ∃ j, ∃ (hj : j < tds.length) (hj' : j < tids.length), ∃ cn ts pos,
        (cn, ts) ∈ (tds[j]).2.2 ∧
        (k, v) = (TypeStamp cn (next + j) pos, ((tds[j]).1, MAP (type_name_subst tenvT) ts, tids[j])) := by
    intro k v h
    rw [Aux.PD_FLOOKUP_rev] at h
    exact Aux.PD_tdc_mem tenvT next tds tids (k, v) (Aux.PD_ALOOKUP_mem_pair _ _ _ h) hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Aux.PD_FEVERY_iff]
    rintro k ⟨tvs, ts, ti⟩ h
    obtain ⟨j, hj, _, cn, ts0, pos, hm, he⟩ := key _ _ h
    cases he
    have hmem : tds[j] ∈ tds := List.getElem_mem hj
    generalize tds[j] = td at hm hmem ⊢
    obtain ⟨tvs0, tn0, ctors0⟩ := td
    have hj1 := Aux.PD_cct_ctor tenvT tds tvs0 tn0 ctors0 hc hmem
    obtain ⟨c1, c2⟩ := (Aux.PD_EVERY_iff _ _).1 hj1 _ hm
    show EVERY (check_freevars 0 tvs0) (MAP (type_name_subst tenvT) ts0)
    rw [Aux.PD_EVERY_iff]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact check_freevars_type_name_subst tvs0 z 0 tenvT
      ⟨hab, (Aux.PD_EVERY_iff _ _).1 c2 z hz, (Aux.PD_EVERY_iff _ _).1 c1 z hz⟩
  · intro ex tvs ts ti h
    obtain ⟨_, _, _, _, _, _, _, he⟩ := key _ _ h
    cases he
  · intro cn x pos tvs ts ti h hmem
    obtain ⟨j, _, hj', _, _, _, _, he⟩ := key _ _ h
    have b : ti = tids[j] := congrArg (fun p => p.2.2.2) he
    subst b
    exact (Aux.PD_DISJOINT_iff _ _).1 hdisj _ (List.getElem_mem hj') hmem
  · intro s1 tvs1 ts1 ti s2 tvs2 ts2 ⟨h1, h2⟩
    obtain ⟨j1, _, hj1, c1, _, p1, _, he1⟩ := key _ _ h1
    obtain ⟨j2, _, hj2, c2, _, p2, _, he2⟩ := key _ _ h2
    have a1 : s1 = TypeStamp c1 (next + j1) p1 := congrArg Prod.fst he1
    have a2 : s2 = TypeStamp c2 (next + j2) p2 := congrArg Prod.fst he2
    have b1 : ti = tids[j1] := congrArg (fun p => p.2.2.2) he1
    have b2 : ti = tids[j2] := congrArg (fun p => p.2.2.2) he2
    have hjj : j1 = j2 := Aux.PD_nodup_getElem_inj tids j1 j2 hj1 hj2 hdist (b1.symm.trans b2)
    subst a1 a2
    show next + j1 = next + j2
    rw [hjj]

/- HOL4: Theorem all_distinct_map_fst_lemma[local]:
  !l v. ALL_DISTINCT (MAP (\(x,y). x) l) ⇒ ALL_DISTINCT (MAP (\(x,y). (x, v)) l) -/
theorem all_distinct_map_fst_lemma {α β γ : Type} :
    ∀ (l : List (α × β)) (v : γ),
      ALL_DISTINCT (MAP (fun (x, y) => x) l) → ALL_DISTINCT (MAP (fun (x, y) => (x, v)) l) := by
  intro l v h
  have e : MAP (fun ((x, y) : α × β) => (x, v)) l =
      (MAP (fun ((x, y) : α × β) => x) l).map (fun x => (x, v)) := by
    simp only [MAP, List.map_map]
    exact Aux.PD_map_congr (fun p _ => rfl)
  rw [e, Aux.PD_ALL_DISTINCT_MAP_inj _ (fun a b hab => by
    simp only [Prod.mk.injEq] at hab; exact hab.1)]
  exact h

/- HOL4: Theorem check_ctor_tenv_change_tenvT:
   ∀tenvT1 env tenvT2.
   EVERY (λ(cn,ts). EVERY (check_type_names tenvT1) ts ⇒
                    EVERY (check_type_names tenvT2) ts)
         (FLAT (MAP (SND o SND) env)) ∧
   check_ctor_tenv tenvT1 env ⇒
   check_ctor_tenv tenvT2 env -/
theorem check_ctor_tenv_change_tenvT :
    ∀ (tenvT1 : «namespace» mlstring mlstring (List mlstring × t))
      (env : List (List tvarN × mlstring × List (conN × List ast_t)))
      (tenvT2 : «namespace» mlstring mlstring (List mlstring × t)),
      EVERY (fun (cn, ts) => EVERY (check_type_names tenvT1) ts → EVERY (check_type_names tenvT2) ts)
          (FLAT (MAP (Prod.snd ∘ Prod.snd) env)) ∧
        check_ctor_tenv tenvT1 env →
      check_ctor_tenv tenvT2 env := by
  intro tenvT1 env tenvT2
  induction env with
  | nil => intro _; trivial
  | cons td env ih =>
    obtain ⟨tvs, tn, ctors⟩ := td
    rintro ⟨hE, hc⟩
    have e : FLAT (MAP (Prod.snd ∘ Prod.snd) ((tvs, tn, ctors) :: env)) =
        ctors ++ FLAT (MAP (Prod.snd ∘ Prod.snd) env) := rfl
    rw [e, Aux.PD_EVERY_append] at hE
    rw [check_ctor_tenv] at hc ⊢
    obtain ⟨c1, c2, c3, c4, c5⟩ := hc
    refine ⟨c1, c2, ?_, c4, ih ⟨hE.2, c5⟩⟩
    rw [Aux.PD_EVERY_iff] at c3 ⊢
    have hE1 := (Aux.PD_EVERY_iff _ _).1 hE.1
    intro p hp
    obtain ⟨cn, ts⟩ := p
    exact ⟨(c3 _ hp).1, hE1 _ hp (c3 _ hp).2⟩

/- HOL4: Theorem check_ctor_tenv_EVERY:
   ∀tenvT tds.
     check_ctor_tenv tenvT tds ⇔
     EVERY check_dup_ctors tds ∧
     EVERY (ALL_DISTINCT o FST) tds ∧
     EVERY (λ(tvs,tn,ctors).
       EVERY (λ(cn,ts). EVERY (check_freevars_ast tvs) ts ∧
                        EVERY (check_type_names tenvT) ts) ctors) tds ∧
    ALL_DISTINCT (MAP (FST o SND) tds) -/
theorem check_ctor_tenv_EVERY :
    ∀ (tenvT : «namespace» mlstring mlstring (List mlstring × t))
      (tds : List (List tvarN × mlstring × List (conN × List ast_t))),
      check_ctor_tenv tenvT tds ↔
        EVERY check_dup_ctors tds ∧
        EVERY (ALL_DISTINCT ∘ Prod.fst) tds ∧
        EVERY (fun (tvs, tn, ctors) =>
          EVERY (fun (cn, ts) => EVERY (check_freevars_ast tvs) ts ∧
                                 EVERY (check_type_names tenvT) ts) ctors) tds ∧
        ALL_DISTINCT (MAP (Prod.fst ∘ Prod.snd) tds) := by
  intro tenvT tds
  induction tds with
  | nil => exact ⟨fun _ => ⟨trivial, trivial, trivial, trivial⟩, fun _ => trivial⟩
  | cons td tds ih =>
    obtain ⟨tvs, tn, ctors⟩ := td
    have hm : MAP (fun p => match p with | (_, tn, _) => tn) tds =
        MAP (Prod.fst ∘ Prod.snd) tds :=
      Aux.PD_map_congr (fun p _ => by obtain ⟨a, b, c⟩ := p; rfl)
    rw [check_ctor_tenv, ih, hm]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨⟨h1, h5⟩, ⟨h2, h6⟩, ⟨h3, h7⟩, h4, h8⟩
    · rintro ⟨⟨h1, h5⟩, ⟨h2, h6⟩, ⟨h3, h7⟩, h4, h8⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/- HOL4: Theorem nsLookup_add_tenvE1:
   !tenvE tenvV n tvs t tvs2.
    check_freevars tvs2 [] t ∧
    tveLookup n tvs tenvE = SOME (tvs2,t) ⇒
    nsLookup (add_tenvE tenvE tenvV) (Short n) = SOME (tvs2,t) -/
theorem nsLookup_add_tenvE1 {α : Type} :
    ∀ (tenvE : tenv_val_exp) (tenvV : «namespace» α mlstring (Nat × t)) (n : mlstring) (tvs : Nat) (ty : t)
      (tvs2 : Nat),
      check_freevars tvs2 [] ty ∧
      tveLookup n tvs tenvE = some (tvs2, ty) →
      nsLookup (add_tenvE tenvE tenvV) (Short n) = some (tvs2, ty) := by
  intro tenvE tenvV n tvs ty tvs2
  induction tenvE generalizing tvs with
  | Empty => rintro ⟨_, h⟩; cases h
  | Bind_tvar k e ih =>
    rintro ⟨hc, hl⟩
    simp only [tveLookup, add_tenvE] at hl ⊢
    exact ih _ ⟨hc, hl⟩
  | Bind_name x k ty' e ih =>
    rintro ⟨hc, hl⟩
    simp only [tveLookup, add_tenvE] at hl ⊢
    rw [Aux.PD_nsLookup_nsBind_short]
    by_cases hx : x = n
    · rw [if_pos hx] at hl ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      rw [nil_deBruijn_inc k tvs ty' (Or.inr hc)]
    · rw [if_neg hx] at hl ⊢
      exact ih _ ⟨hc, hl⟩

/- HOL4: Theorem nsLookup_add_tenvE2:
   !tenvE tenvV n tvs t tvs2.
    tveLookup n tvs tenvE = NONE ∧
    nsLookup tenvV (Short n) = SOME (tvs2,t) ⇒
    nsLookup (add_tenvE tenvE tenvV) (Short n) = SOME (tvs2,t) -/
theorem nsLookup_add_tenvE2 {α : Type} :
    ∀ (tenvE : tenv_val_exp) (tenvV : «namespace» α mlstring (Nat × t)) (n : mlstring) (tvs : Nat) (ty : t)
      (tvs2 : Nat),
      tveLookup n tvs tenvE = none ∧
      nsLookup tenvV (Short n) = some (tvs2, ty) →
      nsLookup (add_tenvE tenvE tenvV) (Short n) = some (tvs2, ty) := by
  intro tenvE tenvV n tvs ty tvs2
  induction tenvE generalizing tvs with
  | Empty => rintro ⟨_, h⟩; exact h
  | Bind_tvar k e ih =>
    rintro ⟨hc, hl⟩
    simp only [tveLookup, add_tenvE] at hc ⊢
    exact ih _ ⟨hc, hl⟩
  | Bind_name x k ty' e ih =>
    rintro ⟨hc, hl⟩
    simp only [tveLookup, add_tenvE] at hc ⊢
    rw [Aux.PD_nsLookup_nsBind_short]
    by_cases hx : x = n
    · rw [if_pos hx] at hc; cases hc
    · rw [if_neg hx] at hc ⊢
      exact ih _ ⟨hc, hl⟩

/- HOL4: Theorem nsLookup_add_tenvE3:
   !tenvE tenvV n t tvs2 mn.
    nsLookup tenvV (Long mn n) = SOME (tvs2,t) ⇒
    nsLookup (add_tenvE tenvE tenvV) (Long mn n) = SOME (tvs2,t) -/
theorem nsLookup_add_tenvE3 {α : Type} :
    ∀ (tenvE : tenv_val_exp) (tenvV : «namespace» α mlstring (Nat × t)) (n : id α mlstring) (ty : t)
      (tvs2 : Nat) (mn : α),
      nsLookup tenvV (Long mn n) = some (tvs2, ty) →
      nsLookup (add_tenvE tenvE tenvV) (Long mn n) = some (tvs2, ty) := by
  intro tenvE tenvV n ty tvs2 mn h
  induction tenvE with
  | Empty => exact h
  | Bind_tvar k e ih => simp only [add_tenvE]; exact ih
  | Bind_name x k ty' e ih => simp only [add_tenvE]; rw [Aux.PD_nsLookup_nsBind_long]; exact ih

/- HOL4: Theorem tenv_val_ok_add_tenvE:
   !tenvE tenvV.
    num_tvs tenvE = 0 ∧
    tenv_val_exp_ok tenvE ∧
    tenv_val_ok tenvV
    ⇒
    tenv_val_ok (add_tenvE tenvE tenvV) -/
theorem tenv_val_ok_add_tenvE {α : Type} :
    ∀ (tenvE : tenv_val_exp) (tenvV : «namespace» α mlstring (Nat × t)),
      num_tvs tenvE = 0 ∧
      tenv_val_exp_ok tenvE ∧
      tenv_val_ok tenvV →
      tenv_val_ok (add_tenvE tenvE tenvV) := by
  intro tenvE tenvV
  induction tenvE with
  | Empty => rintro ⟨_, _, h⟩; exact h
  | Bind_tvar k e ih =>
    rintro ⟨hn, hok, hv⟩
    simp only [num_tvs, tenv_val_exp_ok, add_tenvE] at hn hok ⊢
    exact ih ⟨by omega, hok, hv⟩
  | Bind_name x k ty e ih =>
    rintro ⟨hn, hok, hv⟩
    simp only [num_tvs, tenv_val_exp_ok, add_tenvE] at hn hok ⊢
    have hrest := ih ⟨hn, hok.2, hv⟩
    intro i p hp
    cases i with
    | Short n =>
      rw [Aux.PD_nsLookup_nsBind_short] at hp
      by_cases hx : x = n
      · rw [if_pos hx] at hp
        cases hp
        rw [hn, Nat.add_zero] at hok
        exact hok.1
      · rw [if_neg hx] at hp; exact hrest _ _ hp
    | Long mn i' => rw [Aux.PD_nsLookup_nsBind_long] at hp; exact hrest _ _ hp

/- HOL4: Theorem add_tenvE_nsAppend:
   !tenvE tenvV. nsAppend (add_tenvE tenvE nsEmpty) tenvV = add_tenvE tenvE tenvV -/
theorem add_tenvE_nsAppend {α : Type} :
    ∀ (tenvE : tenv_val_exp) (tenvV : «namespace» α mlstring (Nat × t)),
      nsAppend (add_tenvE tenvE nsEmpty) tenvV = add_tenvE tenvE tenvV := by
  intro tenvE tenvV
  induction tenvE with
  | Empty => cases tenvV; rfl
  | Bind_tvar k e ih => simp only [add_tenvE]; exact ih
  | Bind_name x k ty e ih =>
    simp only [add_tenvE]
    rw [← ih]
    generalize add_tenvE e nsEmpty = A
    cases A; cases tenvV; rfl

/- HOL4: Theorem add_tenvE_bvl:
   !n bindings tenvE tenvV.
    add_tenvE (bind_var_list n bindings tenvE) tenvV =
    nsBindList (MAP (\(x,t). (x, (n, t))) bindings) (add_tenvE tenvE tenvV) -/
theorem add_tenvE_bvl {α : Type} :
    ∀ (n : Nat) (bindings : List (mlstring × t)) (tenvE : tenv_val_exp)
      (tenvV : «namespace» α mlstring (Nat × t)),
      add_tenvE (bind_var_list n bindings tenvE) tenvV =
        nsBindList (MAP (fun (x, ty) => (x, (n, ty))) bindings) (add_tenvE tenvE tenvV) := by
  intro n bindings tenvE tenvV
  induction bindings with
  | nil => rfl
  | cons p bs ih =>
    obtain ⟨x, ty⟩ := p
    simp only [bind_var_list, add_tenvE, ih]
    rfl

/- HOL4: Theorem type_v_freevars:
 !tvs tenvC tenvS v t. type_v tvs tenvC tenvS v t ⇒ check_freevars tvs [] t
  (Lean: the bound `v` is written `x`) -/
theorem type_v_freevars :
    ∀ (tvs : Nat) (tenvC : ctMap) (tenvS : tenv_store) (x : v) (ty : t),
      type_v tvs tenvC tenvS x ty → check_freevars tvs [] ty := by
  intro tvs tenvC tenvS x ty h
  induction h with
  | lit_int => rw [Tint, Aux.PD_cf_tapp]; trivial
  | lit_char => rw [Tchar, Aux.PD_cf_tapp]; trivial
  | lit_str => rw [Tstring, Aux.PD_cf_tapp]; trivial
  | lit_word8 => rw [Tword8, Aux.PD_cf_tapp]; trivial
  | lit_word64 => rw [Tword64, Aux.PD_cf_tapp]; trivial
  | lit_float64 => rw [Tdouble, Aux.PD_cf_tapp]; trivial
  | conv_some h1 _ _ _ _ _ => rw [Aux.PD_cf_tapp]; exact h1
  | @conv_none tvs _ _ vs ts hlen _ ih =>
    rw [Ttup, Aux.PD_cf_tapp, Aux.PD_EVERY_iff]
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hi' : i < LENGTH vs := by simp only [LENGTH] at hlen ⊢; omega
    have := ih i hi'
    rw [Aux.PD_EL_eq i ts hi] at this
    exact this
  | @closure tvs _ _ _ tenv tenvE n _ t1 t2 htok hok h0 _ _ _ h7 h8 _ =>
    rw [Tfn, Aux.PD_cf_tapp]
    have hok' : tenv_val_exp_ok (Bind_name n 0 t1 (bind_tvar tvs tenvE)) := by
      apply Aux.PD_ok_bind_name0
      · rw [(bind_tvar_rewrites (α := Unit) (β := Unit)).2.1, h0, Nat.add_zero]; exact h7
      · exact ((bind_tvar_rewrites (α := Unit) (β := Unit)).2.2.2.2.2.2.1 tvs tenvE).2 hok
    have := Aux.PD_te_fv h8 hok' htok.1
    rw [(bind_tvar_rewrites (α := Unit) (β := Unit)).2.2.2.1,
      (bind_tvar_rewrites (α := Unit) (β := Unit)).2.1, h0, Nat.add_zero] at this
    exact ⟨h7, this, trivial⟩
  | @recclosure tvs _ _ _ funs n ty _ tenvE bindings _ _ h0 _ _ _ h7 h8 _ _ _ =>
    have hf := Aux.PD_type_funs_fv funs bindings h7
    rw [num_tvs_bind_var_list, (bind_tvar_rewrites (α := Unit) (β := Unit)).2.1, h0,
      Nat.add_zero, Aux.PD_EVERY_iff] at hf
    exact hf ty (Aux.PD_ALOOKUP_some_mem bindings n ty h8)
  | loc_ref h1 _ =>
    rw [Tref, Aux.PD_cf_tapp]
    exact ⟨check_freevars_add 0 [] _ h1 _ (Nat.zero_le _), trivial⟩
  | loc_w8array _ => rw [Tword8array, Aux.PD_cf_tapp]; trivial
  | loc_varray h1 _ =>
    rw [Tarray, Aux.PD_cf_tapp]
    exact ⟨check_freevars_add 0 [] _ h1 _ (Nat.zero_le _), trivial⟩
  | vectorv h1 _ _ =>
    rw [Tvector, Aux.PD_cf_tapp]
    exact ⟨check_freevars_add 0 [] _ h1 _ (Nat.zero_le _), trivial⟩

/- HOL4: Theorem remove_lambda_prod[local]:
  (\(x,y). P x y) = (\xy. P (FST xy) (SND xy))
  (free `P` quantified) -/
theorem remove_lambda_prod {α β γ : Type} :
    ∀ (P : α → β → γ), (fun ((x, y) : α × β) => P x y) = (fun xy => P xy.1 xy.2) := by
  intro P; funext xy; obtain ⟨x, y⟩ := xy; rfl

theorem _root_.Aux.PD_fupd_rev_alist {α β : Type} (l : List (α × β)) :
    FUPDATE_LIST FEMPTY (REVERSE l) = alist_to_fmap l := by
  apply Aux.PD_fmap_ext
  intro k
  rw [Aux.PD_FLOOKUP_rev]
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    show _ = FLOOKUP (FUPDATE (alist_to_fmap l) (a, b)) k
    rw [Aux.PD_FUPDATE_FLOOKUP, ← ih]
    simp only [ALOOKUP]
    by_cases h : k = a
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]

theorem _root_.Aux.PD_ALOOKUP_map_some {α β : Type} (g : β → β) :
    ∀ (l : List (α × β)) (k : α) (y : β), ALOOKUP l k = some y →
      ALOOKUP (MAP (fun (x, z) => (x, g z)) l) k = some (g y)
  | [], _, _, h => by cases h
  | (x, z) :: l, k, y, h => by
    simp only [ALOOKUP] at h
    show (if x = k then some (g z) else ALOOKUP (MAP _ l) k) = some (g y)
    by_cases hx : x = k
    · rw [if_pos hx] at h ⊢; cases h; rfl
    · rw [if_neg hx] at h ⊢; exact Aux.PD_ALOOKUP_map_some g l k y h

/- HOL4: Theorem type_subst:
   !tvs ctMap tenvS v t.
     type_v tvs ctMap tenvS v t ⇒
     tvs = LENGTH targs ∧
     ctMap_ok ctMap ∧
     EVERY (check_freevars tvs' []) targs ∧
     check_freevars (LENGTH targs) [] t
     ⇒
     type_v tvs' ctMap tenvS v (deBruijn_subst 0 targs t)
  (free `targs tvs'` quantified first; `ctMap` is written `cm`, `v` is written `x`) -/
theorem type_subst :
    ∀ (targs : List t) (tvs' : Nat),
    ∀ (tvs : Nat) (cm : ctMap) (tenvS : tenv_store) (x : v) (ty : t),
      type_v tvs cm tenvS x ty →
      tvs = LENGTH targs ∧
      ctMap_ok cm ∧
      EVERY (check_freevars tvs' []) targs ∧
      check_freevars (LENGTH targs) [] ty →
      type_v tvs' cm tenvS x (deBruijn_subst 0 targs ty) := by
  intro targs tvs' tvs cm tenvS x ty h
  induction h with
  | lit_int => intro _; rw [Tint, Aux.PD_S_nil]; exact type_v.lit_int
  | lit_char => intro _; rw [Tchar, Aux.PD_S_nil]; exact type_v.lit_char
  | lit_str => intro _; rw [Tstring, Aux.PD_S_nil]; exact type_v.lit_str
  | lit_word8 => intro _; rw [Tword8, Aux.PD_S_nil]; exact type_v.lit_word8
  | lit_word64 => intro _; rw [Tword64, Aux.PD_S_nil]; exact type_v.lit_word64
  | lit_float64 => intro _; rw [Tdouble, Aux.PD_S_nil]; exact type_v.lit_float64
  | @conv_some tvs _ _ vs tvsC st ts' ts ti h1 h2 h3 _ h5 ih =>
    intro ⟨hL, hcm, he, _⟩
    subst hL
    rw [deBruijn_subst]
    have hts : EVERY (check_freevars 0 tvsC) ts :=
      ctMap_ok_lookup (α := Unit) _ () tvsC ts ti st ⟨hcm, h5⟩
    have hsub : ∀ y, y ∈ ts →
        deBruijn_subst 0 targs (typeSystem.type_subst (FUPDATE_LIST FEMPTY (REVERSE (ZIP (tvsC, ts')))) y) =
          typeSystem.type_subst
            (FUPDATE_LIST FEMPTY (REVERSE (ZIP (tvsC, MAP (deBruijn_subst 0 targs) ts')))) y := by
      intro y hy
      rw [Aux.PD_fupd_rev_alist, Aux.PD_fupd_rev_alist]
      exact type_subst_deBruijn_subst_single (α := Unit) _ y tvsC () ts' targs 0
        ⟨h2, (Aux.PD_EVERY_iff _ _).1 hts y hy, rfl⟩
    refine type_v.conv_some (tvs' := tvsC) (ts := ts) ?_
      (by simp only [LENGTH, MAP, List.length_map]; exact h2) (by simpa using h3) ?_ h5
    · rw [Aux.PD_EVERY_iff]
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact deBruijn_subst_freevars 0 targs z tvs' ⟨rfl, he, (Aux.PD_EVERY_iff _ _).1 h1 z hz⟩
    · intro i hi
      have hlen : i < ts.length := by
        simp only [LENGTH, MAP, List.length_map] at h3 hi; omega
      have hcfi : check_freevars (LENGTH targs) []
          (EL i (MAP (typeSystem.type_subst (FUPDATE_LIST FEMPTY (REVERSE (ZIP (tvsC, ts'))))) ts)) := by
        simp only [MAP]
        rw [Aux.PD_EL_map _ hlen, Aux.PD_fupd_rev_alist]
        exact check_freevars_subst_single (LENGTH targs) tvsC (EL i ts) [] ts'
          ⟨h2, check_freevars_add 0 tvsC _ ((Aux.PD_EVERY_iff _ _).1 hts _ (Aux.PD_EL_mem hlen)) _
            (Nat.zero_le _), h1⟩
      have := ih i hi ⟨rfl, hcm, he, hcfi⟩
      simp only [MAP] at this ⊢
      rw [Aux.PD_EL_map _ hlen] at this ⊢
      rw [hsub _ (Aux.PD_EL_mem hlen)] at this
      exact this
  | @conv_none tvs _ _ vs ts hlen _ ih =>
    intro ⟨hL, hcm, he, hcf⟩
    rw [Ttup, deBruijn_subst]
    rw [Ttup, Aux.PD_cf_tapp, Aux.PD_EVERY_iff] at hcf
    refine type_v.conv_none (by simp only [LENGTH, MAP, List.length_map] at hlen ⊢; exact hlen) ?_
    intro i hi
    have hlt : i < ts.length := by simp only [LENGTH] at hlen hi; omega
    have := ih i hi ⟨hL, hcm, he, hcf _ (Aux.PD_EL_mem hlt)⟩
    simp only [MAP]
    rw [Aux.PD_EL_map _ hlt]
    exact this
  | @closure tvs _ _ _ tenv tenvE n e t1 t2 htok hok h0 hnc hnv hall ht1 hte _ =>
    intro ⟨hL, _, he, _⟩
    subst hL
    rw [Tfn, deBruijn_subst]
    have hok' := ((bind_tvar_rewrites (α := Unit) (β := Unit)).2.2.2.2.2.2.1 (LENGTH targs) tenvE).2 hok
    have := type_e_subst_lem (α := Unit) n t1 tenv tenvE e t2 targs tvs' ()
      ⟨hte, h0, htok.2.2, htok.2.1, htok.1, hok', he, ht1⟩
    exact type_v.closure htok hok h0 hnc hnv hall
      (deBruijn_subst_freevars 0 targs t1 tvs' ⟨rfl, he, ht1⟩) this
  | @recclosure tvs _ _ _ funs n ty tenv tenvE bindings htok hok h0 hnc hnv hall htf hal hdist hmem _ =>
    intro ⟨hL, _, he, _⟩
    subst hL
    have hok2 : tenv_val_exp_ok (bind_tvar (LENGTH targs) tenvE) :=
      ((bind_tvar_rewrites (α := Unit) (β := Unit)).2.2.2.2.2.2.1 _ _).2 hok
    have hf := Aux.PD_type_funs_fv funs bindings htf
    rw [num_tvs_bind_var_list] at hf
    have hokb := Aux.PD_ok_bvl 0 bindings _ (by rw [Nat.zero_add]; exact hf) hok2
    have i := Aux.PD_tfuns_subst (bind_var_list 0 bindings .Empty) tenvE targs tvs' h0 htok.2.2
      htok.2.1 htok.1 hokb he (db_merge_bvl bindings .Empty (bind_tvar (LENGTH targs) tenvE) 0).symm htf
    rw [Aux.PD_dst_bvl, num_tvs_bind_var_list] at i
    have e0 : num_tvs tenv_val_exp.Empty = 0 := rfl
    have e1 : MAP (deBruijn_inc 0 0) targs = targs := deBruijn_inc0.2 targs 0
    rw [e0, e1] at i
    exact type_v.recclosure (bindings := MAP (fun (x, ty) => (x, deBruijn_subst 0 targs ty)) bindings)
      htok hok h0 hnc hnv hall i (Aux.PD_ALOOKUP_map_some _ _ _ _ hal) hdist hmem
  | loc_ref h1 h2 =>
    intro _
    have e := nil_deBruijn_subst 0 targs _ h1
    rw [Tref, deBruijn_subst]
    show type_v _ _ _ _ (Tapp [deBruijn_subst 0 targs _] Tref_num)
    rw [e]
    exact type_v.loc_ref h1 h2
  | loc_w8array h1 =>
    intro _
    rw [Tword8array, Aux.PD_S_nil]
    exact type_v.loc_w8array h1
  | loc_varray h1 h2 =>
    intro _
    have e := nil_deBruijn_subst 0 targs _ h1
    rw [Tarray, deBruijn_subst]
    show type_v _ _ _ _ (Tapp [deBruijn_subst 0 targs _] Tarray_num)
    rw [e]
    exact type_v.loc_varray h1 h2
  | vectorv h1 _ ih =>
    intro ⟨hL, hcm, he, _⟩
    have e := nil_deBruijn_subst 0 targs _ h1
    rw [Tvector, deBruijn_subst]
    show type_v _ _ _ _ (Tapp [deBruijn_subst 0 targs _] Tvector_num)
    rw [e]
    refine type_v.vectorv h1 (fun y hy => ?_)
    have := ih y hy ⟨hL, hcm, he, check_freevars_add 0 [] _ h1 _ (Nat.zero_le _)⟩
    rw [e] at this
    exact this

theorem _root_.Aux.PD_nsAll_alist {m n w : Type} {P : id m n → w → Prop} (l : List (n × w))
    (H : ∀ k x, ALOOKUP l k = some x → P (Short k) x) :
    nsAll P (alist_to_ns l : «namespace» m n w) := by
  intro i x hx
  cases i with
  | Short k => exact H k x hx
  | Long mn i' => simp [alist_to_ns, nsLookup, ALOOKUP] at hx

theorem _root_.Aux.PD_nsAll_empty {m n w : Type} {P : id m n → w → Prop} :
    nsAll P (nsEmpty : «namespace» m n w) := by
  intro i x hx
  rw [Aux.PD_nsLookup_nsEmpty] at hx
  cases hx

theorem _root_.Aux.PD_nsAll_lift {m n w : Type} {P : id m n → w → Prop}
    (hP : ∀ i i' x, P i x → P i' x) (mn : m) {e : «namespace» m n w} (h : nsAll P e) :
    nsAll P (nsLift mn e) := by
  intro i x hx
  cases i with
  | Short k => simp [nsLift, nsLookup, ALOOKUP] at hx
  | Long mn' i' =>
    by_cases hm : mn = mn'
    · subst hm
      have : nsLookup (nsLift mn e) (Long mn i') = nsLookup e i' := by
        simp [nsLift, nsLookup, ALOOKUP]
      rw [this] at hx
      exact hP _ _ _ (h i' x hx)
    · have : nsLookup (nsLift mn e) (Long mn' i') = none := by
        simp [nsLift, nsLookup, ALOOKUP, hm]
      rw [this] at hx
      cases hx

theorem _root_.Aux.PD_mem_MAP2 {α β γ : Type} (f : α → β → γ) :
    ∀ (l1 : List α) (l2 : List β) (y : γ), y ∈ MAP2 f l1 l2 → ∃ a, a ∈ l1 ∧ ∃ b, y = f a b
  | a :: l1, b :: l2, y, h => by
    rw [MAP2] at h
    rcases List.mem_cons.1 h with h | h
    · exact ⟨a, by simp, b, h⟩
    · obtain ⟨a', ha, b', hb⟩ := Aux.PD_mem_MAP2 f l1 l2 y h
      exact ⟨a', List.mem_cons_of_mem _ ha, b', hb⟩
  | [], _, y, h => by simp [MAP2] at h
  | _ :: _, [], y, h => by simp [MAP2] at h

/- HOL4: Theorem check_ctor_tenv_ok:
 !tenvT tds tis.
 LENGTH tds = LENGTH tis ∧
 check_ctor_tenv tenvT tds ∧
 tenv_abbrev_ok tenvT
 ⇒
 tenv_ctor_ok (build_ctor_tenv tenvT tds tis)
  (HOL4 export: type_vars 'a 'b, the element type of `tis` (here `ι`) and the module-name type
  of the built namespace (here `μ`)) -/
theorem check_ctor_tenv_ok {ι μ : Type} :
    ∀ (tenvT : «namespace» mlstring mlstring (List mlstring × t))
      (tds : List (List tvarN × mlstring × List (conN × List ast_t))) (tis : List ι),
      LENGTH tds = LENGTH tis ∧
      check_ctor_tenv tenvT tds ∧
      tenv_abbrev_ok tenvT →
      tenv_ctor_ok (build_ctor_tenv tenvT tds tis : «namespace» μ conN (List tvarN × List t × ι)) := by
  intro tenvT tds tis ⟨hl, hc, hab⟩
  induction tds generalizing tis with
  | nil =>
    cases tis with
    | nil =>
      simp only [build_ctor_tenv]
      exact Aux.PD_nsAll_alist [] (fun _ _ h => by cases h)
    | cons _ _ => simp at hl
  | cons td tds ih =>
    obtain ⟨tvs, tn, ctors⟩ := td
    cases tis with
    | nil => simp at hl
    | cons i tis =>
      simp only [build_ctor_tenv]
      rw [check_ctor_tenv] at hc
      refine Aux.PD_nsAll_nsAppend (ih tis (by simpa using hl) hc.2.2.2.2) ?_
      apply Aux.PD_nsAll_alist
      intro k x h
      have hm := List.mem_reverse.1 (Aux.PD_ALOOKUP_mem_pair _ _ _ h)
      obtain ⟨⟨cn, ts⟩, hct, he⟩ := List.mem_map.1 hm
      have he' : (cn, (tvs, MAP (type_name_subst tenvT) ts, i)) = (k, x) := he
      cases he'
      obtain ⟨c1, c2⟩ := (Aux.PD_EVERY_iff _ _).1 hc.2.2.1 _ hct
      show EVERY (check_freevars 0 tvs) (MAP (type_name_subst tenvT) ts)
      rw [Aux.PD_EVERY_iff]
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact check_freevars_type_name_subst tvs z 0 tenvT
        ⟨hab, (Aux.PD_EVERY_iff _ _).1 c2 z hz, (Aux.PD_EVERY_iff _ _).1 c1 z hz⟩

theorem _root_.Aux.PD_nsMap_nsAppend {m n v w : Type} (f : v → w) (a b : «namespace» m n v) :
    nsMap f (nsAppend a b) = nsAppend (nsMap f a) (nsMap f b) := by
  cases a; cases b; simp [nsAppend, nsMap]

theorem _root_.Aux.PD_nsMap_alist {m n v w : Type} (f : v → w) (l : List (n × v)) :
    nsMap f (alist_to_ns l : «namespace» m n v) = alist_to_ns (l.map (fun p => (p.1, f p.2))) := by
  simp [alist_to_ns, nsMap]

/- HOL4: Theorem nsMap_build_ctor_tenv:
   ∀ga g h tenvT tds ids.
  LENGTH tds = LENGTH ids
  ∧ (∀x. MEM x (MAP SND (FLAT (MAP (SND o SND) tds))) ⇒
         MAP (type_name_subst tenvT) (ga x) = (g (MAP (type_name_subst tenvT) x)))
  ⇒
  nsMap (λ(tvs,ts,tid). (tvs, g ts, h tid)) (build_ctor_tenv tenvT tds ids) =
  build_ctor_tenv tenvT (MAP (I ## I ## MAP (I ## ga)) tds) (MAP h ids)
  (HOL4 export: type_vars 'a .. 'f; in Lean: α type name, β tvs, γ constructor name, δ identity,
  ε result of h, μ module name of the built namespace) -/
theorem nsMap_build_ctor_tenv {α β γ δ ε μ : Type} :
    ∀ (ga : List ast_t → List ast_t) (g : List t → List t) (h : δ → ε)
      (tenvT : «namespace» mlstring mlstring (List mlstring × t))
      (tds : List (β × α × List (γ × List ast_t))) (ids : List δ),
      LENGTH tds = LENGTH ids ∧
      (∀ x, MEM x (MAP Prod.snd (FLAT (MAP (Prod.snd ∘ Prod.snd) tds))) →
        MAP (type_name_subst tenvT) (ga x) = g (MAP (type_name_subst tenvT) x)) →
      nsMap (fun (tvs, ts, tid) => (tvs, g ts, h tid)) (build_ctor_tenv tenvT tds ids : «namespace» μ _ _) =
        build_ctor_tenv tenvT (MAP (PAIR_MAP I (PAIR_MAP I (MAP (PAIR_MAP I ga)))) tds) (MAP h ids) := by
  intro ga g h tenvT tds
  induction tds with
  | nil =>
    intro ids ⟨hl, _⟩
    cases ids with
    | nil =>
      simp only [build_ctor_tenv, MAP, List.map_nil]
      rw [Aux.PD_nsMap_alist]
      rfl
    | cons _ _ => simp at hl
  | cons td tds ih =>
    intro ids ⟨hl, hx⟩
    obtain ⟨tvs, tn, ctors⟩ := td
    cases ids with
    | nil => simp at hl
    | cons i ids =>
      have eF : FLAT (MAP (Prod.snd ∘ Prod.snd) ((tvs, tn, ctors) :: tds)) =
          ctors ++ FLAT (MAP (Prod.snd ∘ Prod.snd) tds) := rfl
      have hx' : ∀ x, MEM x (MAP Prod.snd (FLAT (MAP (Prod.snd ∘ Prod.snd) tds))) →
          MAP (type_name_subst tenvT) (ga x) = g (MAP (type_name_subst tenvT) x) := by
        intro x hm
        apply hx x
        rw [eF]
        simp only [MAP, List.map_append, List.mem_append]
        exact Or.inr hm
      have hxc : ∀ cn ts, (cn, ts) ∈ ctors →
          MAP (type_name_subst tenvT) (ga ts) = g (MAP (type_name_subst tenvT) ts) := by
        intro cn ts hm
        apply hx ts
        rw [eF]
        simp only [MAP, List.map_append, List.mem_append]
        exact Or.inl (List.mem_map.2 ⟨(cn, ts), hm, rfl⟩)
      have eR : MAP (PAIR_MAP I (PAIR_MAP I (MAP (PAIR_MAP I ga)))) ((tvs, tn, ctors) :: tds) =
          (tvs, tn, MAP (PAIR_MAP I ga) ctors) ::
            MAP (PAIR_MAP I (PAIR_MAP I (MAP (PAIR_MAP I ga)))) tds := rfl
      have eI : MAP h (i :: ids) = h i :: MAP h ids := rfl
      rw [eR, eI, build_ctor_tenv, build_ctor_tenv, Aux.PD_nsMap_nsAppend,
        ih ids ⟨by simpa using hl, hx'⟩, Aux.PD_nsMap_alist]
      congr 2
      simp only [REVERSE, MAP, List.map_reverse, List.map_map]
      congr 1
      apply Aux.PD_map_congr
      intro p hp
      obtain ⟨cn, ts⟩ := p
      simp only [Function.comp, PAIR_MAP, I]
      have e := hxc cn ts hp
      simp only [MAP] at e
      rw [e]

theorem _root_.Aux.PD_check_uniq_d {check : Prop} {tenv : type_env} {d : dec}
    {tdecs : set type_ident} {new_tenv : type_env}
    (h : type_d check tenv d tdecs new_tenv) : type_d False tenv d tdecs new_tenv := by
  refine @type_d.rec check
    (fun tenv d decls nt _ => type_d False tenv d decls nt)
    (fun tenv ds decls nt _ => type_ds False tenv ds decls nt)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ tenv d tdecs new_tenv h
  · intro _ _ _ _ _ _ _ a b c d' _
    exact type_d.dlet_poly a b c d' (fun h => h.elim)
  · intro _ _ _ _ _ _ _ b c d'
    exact type_d.dlet_mono (fun h => h.elim) b c d'
  · intro _ _ _ _ _ a _
    exact type_d.dletrec a (fun h => h.elim)
  · intro _ _ _ _ _ a b c d' e
    exact type_d.dtype a b c d' e
  · intro _ _ _ _ _ a b c
    exact type_d.dtabbrev a b c
  · intro _ _ _ _ a b
    exact type_d.dexn a b
  · intro _ _ _ _ a
    exact type_d.dopen a
  · intro _ _ _ _ _ _ ih
    exact type_d.dmod ih
  · intro _ _ _ _ _ _ _ _ _ c ih1 ih2
    exact type_d.dlocal ih1 ih2 c
  · intro _
    exact type_ds.nil
  · intro _ _ _ _ _ _ _ _ _ c ih1 ih2
    exact type_ds.cons ih1 ih2 c

/- HOL4: Theorem type_d_check_uniq:
 (!check tenv d tdecs new_tenv.
  type_d check tenv d tdecs new_tenv
  ⇒
  type_d F tenv d tdecs new_tenv) ∧
 (!check tenv d tdecs new_tenv.
  type_ds check tenv d tdecs new_tenv
  ⇒
  type_ds F tenv d tdecs new_tenv) -/
theorem type_d_check_uniq :
    (∀ (check : Prop) (tenv : type_env) (d : dec) (tdecs : set type_ident) (new_tenv : type_env),
      type_d check tenv d tdecs new_tenv → type_d False tenv d tdecs new_tenv) ∧
    (∀ (check : Prop) (tenv : type_env) (d : List dec) (tdecs : set type_ident) (new_tenv : type_env),
      type_ds check tenv d tdecs new_tenv → type_ds False tenv d tdecs new_tenv) := by
  refine ⟨fun _ _ _ _ _ h => Aux.PD_check_uniq_d h, ?_⟩
  intro check tenv d
  induction d generalizing tenv with
  | nil => intro tdecs new_tenv h; cases h; exact type_ds.nil
  | cons d ds ih =>
    intro tdecs new_tenv h
    cases h with
    | cons h1 h2 h3 => exact type_ds.cons (Aux.PD_check_uniq_d h1) (ih _ _ _ h2) h3

theorem _root_.Aux.PD_tvok_add_tvs (tvs : Nat) (bindings : List (mlstring × t))
    (h : EVERY (check_freevars tvs []) (MAP Prod.snd bindings)) :
    tenv_val_ok (alist_to_ns (tenv_add_tvs tvs bindings) : «namespace» mlstring mlstring (Nat × t)) := by
  apply Aux.PD_nsAll_alist
  intro k x hk
  have hm := Aux.PD_ALOOKUP_mem_pair _ _ _ hk
  unfold tenv_add_tvs at hm
  obtain ⟨⟨n, ty⟩, hb, he⟩ := List.mem_map.1 hm
  have he' : (n, (tvs, ty)) = (k, x) := he
  cases he'
  show check_freevars tvs [] ty
  exact (Aux.PD_EVERY_iff _ _).1 h ty (List.mem_map.2 ⟨_, hb, rfl⟩)

theorem _root_.Aux.PD_tenv_ok_d {check : Prop} {tenv : type_env} {d : dec}
    {tdecs : set type_ident} {tenv' : type_env} (h : type_d check tenv d tdecs tenv') :
    tenv_ok tenv → tenv_ok tenv' := by
  refine @type_d.rec check
    (fun tenv _ _ tenv' _ => tenv_ok tenv → tenv_ok tenv')
    (fun tenv _ _ tenv' _ => tenv_ok tenv → tenv_ok tenv')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ tenv d tdecs tenv' h
  · intro tvs _ _ _ _ bindings _ _ _ hp _ _ _
    exact ⟨Aux.PD_tvok_add_tvs tvs bindings (Aux.PD_tp_fv hp).2, Aux.PD_nsAll_empty,
      Aux.PD_nsAll_empty⟩
  · intro _ _ _ _ bindings _ _ _ hp _ _
    exact ⟨Aux.PD_tvok_add_tvs 0 bindings (Aux.PD_tp_fv hp).2, Aux.PD_nsAll_empty,
      Aux.PD_nsAll_empty⟩
  · intro _ funs bindings tvs _ hf _ _
    have hf' := Aux.PD_type_funs_fv funs bindings hf
    have e0 : num_tvs tenv_val_exp.Empty = 0 := rfl
    rw [num_tvs_bind_var_list, (bind_tvar_rewrites (α := Unit) (β := Unit)).2.1, e0,
      Nat.add_zero] at hf'
    exact ⟨Aux.PD_tvok_add_tvs tvs bindings hf', Aux.PD_nsAll_empty, Aux.PD_nsAll_empty⟩
  · intro tenv tdefs ids tenvT _ _ _ hc hl hT htok
    have habT : tenv_abbrev_ok tenvT := by
      subst hT
      apply Aux.PD_nsAll_alist
      intro k x hk
      have hm := Aux.PD_ALOOKUP_mem_pair _ _ _ hk
      obtain ⟨⟨tvs, tn, ctors⟩, _, b, he⟩ := Aux.PD_mem_MAP2 _ _ _ _ hm
      have he' : (k, x) = (tn, (tvs, Tapp (MAP Tvar tvs) b)) := he
      cases he'
      show check_freevars 0 tvs (Tapp (MAP Tvar tvs) b)
      rw [Aux.PD_cf_tapp, Aux.PD_EVERY_iff]
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      rw [check_freevars]
      exact hz
    have hab' : tenv_abbrev_ok (nsAppend tenvT tenv.t) :=
      Aux.PD_nsAll_nsAppend habT htok.2.2
    exact ⟨Aux.PD_nsAll_empty, check_ctor_tenv_ok _ _ _ ⟨hl.symm, hc, hab'⟩, habT⟩
  · intro tenv tvs tn ty _ h1 h2 _ htok
    refine ⟨Aux.PD_nsAll_empty, Aux.PD_nsAll_empty, ?_⟩
    refine Aux.PD_nsAll_alist [(tn, (tvs, type_name_subst tenv.t ty))] ?_
    intro k x hk
    have hm := Aux.PD_ALOOKUP_mem_pair _ _ _ hk
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact check_freevars_type_name_subst tvs ty 0 tenv.t ⟨htok.2.2, h2, h1⟩
  · intro tenv cn ts _ h1 h2 htok
    refine ⟨Aux.PD_nsAll_empty, ?_, Aux.PD_nsAll_empty⟩
    refine Aux.PD_nsAll_alist [(cn, ([], MAP (type_name_subst tenv.t) ts, Texn_num))] ?_
    intro k x hk
    have hm := Aux.PD_ALOOKUP_mem_pair _ _ _ hk
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    show EVERY (check_freevars 0 []) (MAP (type_name_subst tenv.t) ts)
    rw [Aux.PD_EVERY_iff]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact check_freevars_type_name_subst [] z 0 tenv.t
      ⟨htok.2.2, (Aux.PD_EVERY_iff _ _).1 h2 z hz, (Aux.PD_EVERY_iff _ _).1 h1 z hz⟩
  · intro tenv _ path opened h1 htok
    exact tenv_ok_open_tenv tenv path opened ⟨htok, h1⟩
  · intro _ mn _ _ _ _ ih htok
    obtain ⟨a, b, c⟩ := ih htok
    exact ⟨Aux.PD_nsAll_lift (fun _ _ _ h => h) mn a, Aux.PD_nsAll_lift (fun _ _ _ h => h) mn b,
      Aux.PD_nsAll_lift (fun _ _ _ h => h) mn c⟩
  · intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 htok
    exact ih2 (extend_dec_tenv_ok _ _ ⟨ih1 htok, htok⟩)
  · intro _ _
    exact ⟨Aux.PD_nsAll_empty, Aux.PD_nsAll_empty, Aux.PD_nsAll_empty⟩
  · intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 htok
    have o1 := ih1 htok
    exact extend_dec_tenv_ok _ _ ⟨ih2 (extend_dec_tenv_ok _ _ ⟨o1, htok⟩), o1⟩

/- HOL4: Theorem type_d_tenv_ok_helper:
  (∀check tenv d tdecs tenv'.
   type_d check tenv d tdecs tenv' ⇒
   tenv_ok tenv
   ⇒
   tenv_ok tenv') ∧
  (∀check tenv d tdecs tenv'.
   type_ds check tenv d tdecs tenv' ⇒
   tenv_ok tenv
   ⇒
   tenv_ok tenv') -/
theorem type_d_tenv_ok_helper :
    (∀ (check : Prop) (tenv : type_env) (d : dec) (tdecs : set type_ident) (tenv' : type_env),
      type_d check tenv d tdecs tenv' → tenv_ok tenv → tenv_ok tenv') ∧
    (∀ (check : Prop) (tenv : type_env) (d : List dec) (tdecs : set type_ident) (tenv' : type_env),
      type_ds check tenv d tdecs tenv' → tenv_ok tenv → tenv_ok tenv') := by
  refine ⟨fun _ _ _ _ _ h => Aux.PD_tenv_ok_d h, ?_⟩
  intro check tenv d
  induction d generalizing tenv with
  | nil =>
    intro tdecs tenv' h _
    cases h
    exact ⟨Aux.PD_nsAll_empty, Aux.PD_nsAll_empty, Aux.PD_nsAll_empty⟩
  | cons d ds ih =>
    intro tdecs tenv' h hok
    cases h with
    | cons h1 h2 _ =>
      have o1 := Aux.PD_tenv_ok_d h1 hok
      exact extend_dec_tenv_ok _ _ ⟨ih _ _ _ h2 (extend_dec_tenv_ok _ _ ⟨o1, hok⟩), o1⟩

/- HOL4: Theorem type_d_tenv_ok:
  ∀check tenv d tdecs tenv'.
   type_d check tenv d tdecs tenv' ∧
   tenv_ok tenv
   ⇒
   tenv_ok (extend_dec_tenv tenv' tenv) -/
theorem type_d_tenv_ok :
    ∀ (check : Prop) (tenv : type_env) (d : dec) (tdecs : set type_ident) (tenv' : type_env),
      type_d check tenv d tdecs tenv' ∧
      tenv_ok tenv →
      tenv_ok (extend_dec_tenv tenv' tenv) := by
  intro check tenv d tdecs tenv' ⟨h, hok⟩
  exact extend_dec_tenv_ok _ _ ⟨Aux.PD_tenv_ok_d h hok, hok⟩

/- HOL4: Theorem type_ds_empty[simp]:
  !check tenv decls r.
  type_ds check tenv [] decls r ⇔
  decls = {} ∧ r = <| v := nsEmpty; c:= nsEmpty; t := nsEmpty |> -/
theorem type_ds_empty :
    ∀ (check : Prop) (tenv : type_env) (decls : set type_ident) (r : type_env),
      type_ds check tenv [] decls r ↔
        decls = EMPTY ∧ r = { v := nsEmpty, c := nsEmpty, t := nsEmpty } := by
  intro check tenv decls r
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact type_ds.nil

theorem _root_.Aux.PD_nsAppend_nsEmpty {m n w : Type} (x : «namespace» m n w) :
    nsAppend nsEmpty x = x := by
  cases x; simp [nsAppend, nsEmpty]

theorem _root_.Aux.PD_extend_empty (tenv : type_env) :
    extend_dec_tenv { v := nsEmpty, c := nsEmpty, t := nsEmpty } tenv = tenv := by
  simp only [extend_dec_tenv, Aux.PD_nsAppend_nsEmpty]

theorem _root_.Aux.PD_UNION_EMPTY {α : Type} (s : set α) : UNION s EMPTY = s := by
  funext x; apply propext; simp [UNION, EMPTY]

/- HOL4: Theorem type_ds_sing[simp]:
  !check tenv d decls r.
  type_ds check tenv [d] decls r ⇔ type_d check tenv d decls r -/
theorem type_ds_sing :
    ∀ (check : Prop) (tenv : type_env) (d : dec) (decls : set type_ident) (r : type_env),
      type_ds check tenv [d] decls r ↔ type_d check tenv d decls r := by
  intro check tenv d decls r
  constructor
  · intro h
    cases h with
    | cons h1 h2 _ =>
      cases h2
      rw [Aux.PD_UNION_EMPTY, Aux.PD_extend_empty]
      exact h1
  · intro h
    have := type_ds.cons h type_ds.nil (by
      show INTER decls EMPTY = EMPTY
      funext x; apply propext; simp [INTER, EMPTY])
    rw [Aux.PD_UNION_EMPTY, Aux.PD_extend_empty] at this
    exact this

/- HOL4: Overload tmenv_dom =
  ``λmenv. {Long m x | (m,x) | ∃e.  FLOOKUP menv m = SOME e ∧ MEM x (MAP FST e)}`` -/
abbrev tmenv_dom {α β γ : Type} (menv : fmap α (List («namespace».id α β × γ))) :
    set («namespace».id α β) :=
  fun y => ∃ m x, y = Long m x ∧ ∃ e, FLOOKUP menv m = some e ∧ MEM x (MAP Prod.fst e)

/- HOL4: Definition tenv_names_def[simp]:
  (tenv_names Empty = {}) ∧
  (tenv_names (Bind_tvar _ e) = tenv_names e) ∧
  (tenv_names (Bind_name n _ _ e) = n INSERT tenv_names e) -/
def tenv_names : tenv_val_exp → set varN
  | .Empty => EMPTY
  | Bind_tvar _ e => tenv_names e
  | Bind_name n _ _ e => INSERT n (tenv_names e)

end typeSysProps

end
