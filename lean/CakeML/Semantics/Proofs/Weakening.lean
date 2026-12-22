/-
  Translation of CakeML `semantics/proofs/weakeningScript.sml` (milestone 1).
  Everything of HOL4 theory `weakening` is in namespace `weakening`.
  Ancestors: option rich_list alist ast typeSystem typeSysProps namespaceProps semanticPrimitives
  typeSoundInvariants (option, rich_list, alist: Prelude).
  `weakCT_only_other_mods` and `weak_decls_other_mods` are inside a comment in the source and
  are not translated. `weakS` and `weakCT` use `SUBMAP`, whose Lean version needs a nonempty
  range type (`[Nonempty β]`).
-/
import CakeML.Semantics.Ast
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.Proofs.TypeSysProps
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.TypeSoundInvariants
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace weakening
open HOL mlstring ast «namespace» typeSystem typeSysProps

/- HOL4: Definition weak_tenvE_def:
weak_tenvE tenv tenv' =
  (num_tvs tenv ≥ num_tvs tenv' ∧
   ∀n inc tvs t.
    (tveLookup n inc tenv' = SOME (tvs,t)) ⇔
    (tveLookup n inc tenv = SOME (tvs,t))) -/
def weak_tenvE (tenv tenv' : tenv_val_exp) : Prop :=
  num_tvs tenv ≥ num_tvs tenv' ∧
  ∀ n inc tvs ty, tveLookup n inc tenv' = some (tvs, ty) ↔ tveLookup n inc tenv = some (tvs, ty)

/- HOL4: Definition weakS_def:
weakS tenvS tenvS' ⇔ tenvS' SUBMAP tenvS -/
def weakS {α β : Type} [Nonempty β] (tenvS tenvS' : fmap α β) : Prop := SUBMAP tenvS' tenvS

/- HOL4: Theorem weak_tenvE_refl:
   !tenvE. weak_tenvE tenvE tenvE -/
theorem weak_tenvE_refl : ∀ (tenvE : tenv_val_exp), weak_tenvE tenvE tenvE := by
  intro tenvE
  exact ⟨Nat.le_refl _, fun _ _ _ _ => Iff.rfl⟩

/-! Auxiliary lemmas (part C). -/

theorem Aux.EVERY_iff {α : Type} {P : α → Prop} : ∀ {l : List α}, EVERY P l ↔ ∀ x ∈ l, P x
  | [] => by simp [EVERY]
  | h :: t => by simp [EVERY, Aux.EVERY_iff]

theorem Aux.t_ind {P : t → Prop} (h1 : ∀ v, P (Tvar v)) (h2 : ∀ n, P (Tvar_db n))
    (h3 : ∀ ts tn, (∀ x ∈ ts, P x) → P (Tapp ts tn)) : ∀ ty, P ty
  | Tvar v => h1 v
  | Tvar_db n => h2 n
  | Tapp ts tn => h3 ts tn (fun x _ => Aux.t_ind h1 h2 h3 x)
termination_by ty => sizeOf ty
decreasing_by hol_decr

theorem Aux.cf_mono {n m : Nat} {l : List mlstring} (hm : n ≤ m) :
    ∀ ty, check_freevars n l ty → check_freevars m l ty := by
  intro ty
  induction ty using Aux.t_ind with
  | h1 v => simp only [check_freevars]; exact fun h => h
  | h2 k => simp only [check_freevars]; omega
  | h3 ts tn ih =>
    simp only [check_freevars, Aux.EVERY_iff]
    exact fun h x hx => ih x hx (h x hx)

theorem Aux.EVERY_cf_mono {n m : Nat} {l : List mlstring} {ts : List t} (hm : n ≤ m)
    (h : EVERY (check_freevars n l) ts) : EVERY (check_freevars m l) ts :=
  Aux.EVERY_iff.mpr fun x hx => Aux.cf_mono hm x (Aux.EVERY_iff.mp h x hx)

theorem Aux.EL_eq {α : Type} [Nonempty α] : ∀ (n : Nat) (l : List α) (h : n < l.length), EL n l = l[n]
  | 0, x :: _, _ => by simp [EL, HD]
  | n + 1, x :: xs, h => by
    rw [EL, TL, Aux.EL_eq n xs (by simp at h; omega)]
    simp

theorem Aux.subst_id (k : Nat) : ∀ ty, check_freevars k [] ty →
    deBruijn_subst 0 ((List.range k).map Tvar_db) ty = ty := by
  intro ty
  induction ty using Aux.t_ind with
  | h1 v => intro _; simp only [deBruijn_subst]
  | h2 n =>
    intro h
    simp only [check_freevars] at h
    simp only [deBruijn_subst]
    rw [if_pos (by simp [LENGTH]; omega), Aux.EL_eq _ _ (by simp; omega)]
    simp
  | h3 ts tn ih =>
    intro h
    simp only [check_freevars, Aux.EVERY_iff] at h
    simp only [deBruijn_subst, MAP]
    congr 1
    exact (List.map_congr_left (g := fun x => x) (fun x hx => ih x hx (h x hx))).trans (List.map_id' ts)

theorem Aux.tscheme_inst_refl (tvs : Nat) (ty : t) (h : check_freevars tvs [] ty) :
    tscheme_inst (tvs, ty) (tvs, ty) := by
  refine ⟨(List.range tvs).map Tvar_db, by simp [LENGTH], h, ?_, Aux.subst_id tvs ty h⟩
  rw [Aux.EVERY_iff]
  intro x hx
  simp at hx
  obtain ⟨a, ha, rfl⟩ := hx
  simp only [check_freevars]
  exact ha

theorem Aux.SUBMAP_iff {α β : Type} [Nonempty β] (f g : fmap α β) :
    SUBMAP f g ↔ ∀ x y, FLOOKUP f x = some y → FLOOKUP g x = some y := by
  constructor
  · intro h x y hx
    simp only [FLOOKUP] at hx ⊢
    have hd : FDOM f x := by simp [FDOM, hx]
    obtain ⟨h1, h2⟩ := h x hd
    simp only [FDOM, FAPPLY] at h1 h2
    rw [hx] at h2
    cases hg : g.look x with
    | none => rw [hg] at h1; simp at h1
    | some z => rw [hg] at h2; simp only at h2; rw [h2]
  · intro h x hd
    simp only [FDOM] at hd
    cases hf : f.look x with
    | none => rw [hf] at hd; simp at hd
    | some y =>
      have := h x y hf
      simp only [FLOOKUP] at this
      simp only [FDOM, FAPPLY]
      rw [hf, this]
      simp

theorem Aux.ex_some_iff {α β : Type} {a : Option α} {b : Option β} (h : a = none ↔ b = none) :
    (∃ x, a = some x) ↔ (∃ y, b = some y) := by
  cases a <;> cases b <;> simp_all

/- HOL4: Theorem weak_tenv_refl:
   !tenv. tenv_val_ok tenv.v ⇒ weak_tenv tenv tenv -/
theorem weak_tenv_refl :
    ∀ (tenv : type_env), typeSoundInvariants.tenv_val_ok tenv.v → weak_tenv tenv tenv := by
  intro tenv h
  refine ⟨namespaceProps.nsSub_refl _ _ (fun n x hx => ?_) _ h,
    namespaceProps.nsSub_refl (fun _ _ => True) _ (fun _ _ _ => rfl) _ (fun _ _ _ => trivial)⟩
  obtain ⟨a, b⟩ := x
  exact Aux.tscheme_inst_refl a b hx

/- HOL4: Theorem weakS_refl:
   !tenvS. weakS tenvS tenvS -/
theorem weakS_refl {α β : Type} [Nonempty β] : ∀ (tenvS : fmap α β), weakS tenvS tenvS := by
  intro tenvS x h
  exact ⟨h, rfl⟩

/- HOL4: Theorem weakS_bind:
 !l t tenvS. FLOOKUP tenvS l = NONE ⇒ weakS (tenvS |+ (l,t)) tenvS -/
theorem weakS_bind {α β : Type} [Nonempty β] :
    ∀ (l : α) (t : β) (tenvS : fmap α β), FLOOKUP tenvS l = none → weakS (FUPDATE tenvS (l, t)) tenvS := by
  intro l t tenvS hl
  rw [weakS, Aux.SUBMAP_iff]
  intro x y hx
  simp only [FLOOKUP, FUPDATE] at hx hl ⊢
  have : x ≠ l := by intro e; subst e; rw [hl] at hx; cases hx
  rw [if_neg this]
  exact hx

/- HOL4: Theorem weak_tenvE_freevars[local]:
  !tenv tenv' tvs t.
  weak_tenvE tenv' tenv ∧
  check_freevars (num_tvs tenv) tvs t ⇒
  check_freevars (num_tvs tenv') tvs t -/
theorem weak_tenvE_freevars :
    ∀ (tenv tenv' : tenv_val_exp) (tvs : List tvarN) (ty : t),
      weak_tenvE tenv' tenv ∧ check_freevars (num_tvs tenv) tvs ty →
        check_freevars (num_tvs tenv') tvs ty := by
  rintro tenv tenv' tvs ty ⟨⟨h1, _⟩, h2⟩
  exact Aux.cf_mono h1 ty h2

/- HOL4: Theorem weak_tenvE_bind[local]:
  !tenv tenv' n tvs t.
  weak_tenvE tenv' tenv ⇒
  weak_tenvE (Bind_name n tvs t tenv') (Bind_name n tvs t tenv) -/
theorem weak_tenvE_bind :
    ∀ (tenv tenv' : tenv_val_exp) (n : varN) (tvs : Nat) (ty : t),
      weak_tenvE tenv' tenv → weak_tenvE (Bind_name n tvs ty tenv') (Bind_name n tvs ty tenv) := by
  rintro tenv tenv' n tvs ty ⟨h1, h2⟩
  refine ⟨by simpa [num_tvs] using h1, fun m inc a b => ?_⟩
  simp only [tveLookup]
  by_cases hc : n = m
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc]; exact h2 m inc a b

/- HOL4: Theorem weak_tenvE_opt_bind[local]:
  !tenv tenv' n tvs t.
  weak_tenvE tenv' tenv ⇒
  weak_tenvE (opt_bind_name n tvs t tenv') (opt_bind_name n tvs t tenv) -/
theorem weak_tenvE_opt_bind :
    ∀ (tenv tenv' : tenv_val_exp) (n : Option mlstring) (tvs : Nat) (ty : t),
      weak_tenvE tenv' tenv → weak_tenvE (opt_bind_name n tvs ty tenv') (opt_bind_name n tvs ty tenv) := by
  intro tenv tenv' n tvs ty h
  cases n with
  | none => exact h
  | some x => exact weak_tenvE_bind _ _ _ _ _ h

/- HOL4: Theorem weak_tenvE_bind_tvar[local]:
  !tenv tenv' tvs.
  weak_tenvE tenv' tenv ⇒
  weak_tenvE (bind_tvar tvs tenv') (bind_tvar tvs tenv) -/
theorem weak_tenvE_bind_tvar :
    ∀ (tenv tenv' : tenv_val_exp) (tvs : Nat),
      weak_tenvE tenv' tenv → weak_tenvE (bind_tvar tvs tenv') (bind_tvar tvs tenv) := by
  rintro tenv tenv' tvs ⟨h1, h2⟩
  simp only [bind_tvar]
  by_cases hc : tvs = 0
  · rw [if_pos hc, if_pos hc]; exact ⟨h1, h2⟩
  · rw [if_neg hc, if_neg hc]
    refine ⟨by simp only [num_tvs]; omega, fun m inc a b => ?_⟩
    simp only [tveLookup]
    exact h2 _ _ _ _

theorem Aux.inc_id {k : Nat} {l : List mlstring} (i : Nat) :
    ∀ ty, check_freevars k l ty → deBruijn_inc k i ty = ty := by
  intro ty
  induction ty using Aux.t_ind with
  | h1 v => intro _; simp only [deBruijn_inc]
  | h2 n => intro h; simp only [check_freevars] at h; simp only [deBruijn_inc]; rw [if_pos h]
  | h3 ts tn ih =>
    intro h
    simp only [check_freevars, Aux.EVERY_iff] at h
    simp only [deBruijn_inc, MAP]
    congr 1
    exact (List.map_congr_left (g := fun x => x) (fun x hx => ih x hx (h x hx))).trans (List.map_id' ts)

theorem Aux.tveLookup_no_tvs (n : mlstring) : ∀ (e : tenv_val_exp) (inc : Nat),
    typeSoundInvariants.tenv_val_exp_ok e → num_tvs e = 0 → tveLookup n inc e = tveLookup n 0 e := by
  intro e
  induction e with
  | Empty => intro _ _ _; rfl
  | Bind_tvar k e ih =>
    intro inc hok h0
    simp only [num_tvs] at h0
    simp only [typeSoundInvariants.tenv_val_exp_ok] at hok
    simp only [tveLookup]
    rw [ih (inc + k) hok (by omega), ih (0 + k) hok (by omega)]
  | Bind_name x k ty e ih =>
    intro inc hok h0
    simp only [num_tvs] at h0
    simp only [typeSoundInvariants.tenv_val_exp_ok] at hok
    simp only [tveLookup]
    rw [h0, Nat.add_zero] at hok
    rw [Aux.inc_id _ _ hok.1, Aux.inc_id _ _ hok.1, ih _ hok.2 h0]

/- HOL4: Theorem weak_tenvE_bind_tvar2[local]:
  !tenv tenv' n tvs t.
  tenv_val_exp_ok tenv ∧
  num_tvs tenv = 0 ∧
  weak_tenvE tenv' tenv ⇒
  weak_tenvE (bind_tvar tvs tenv') (bind_tvar 0 tenv)
  (n and t do not occur in the body; HOL4 gives them type variables, kept as type variables here.) -/
theorem weak_tenvE_bind_tvar2 {α β : Type} :
    ∀ (tenv tenv' : tenv_val_exp) (n : α) (tvs : Nat) (t : β),
      typeSoundInvariants.tenv_val_exp_ok tenv ∧ num_tvs tenv = 0 ∧ weak_tenvE tenv' tenv →
        weak_tenvE (bind_tvar tvs tenv') (bind_tvar 0 tenv) := by
  rintro tenv tenv' n tvs t ⟨hok, h0, h1, h2⟩
  have e0 : bind_tvar 0 tenv = tenv := by simp [bind_tvar]
  rw [e0]
  refine ⟨by omega, fun m inc a b => ?_⟩
  simp only [bind_tvar]
  by_cases hc : tvs = 0
  · rw [if_pos hc]; exact h2 _ _ _ _
  · rw [if_neg hc]
    simp only [tveLookup]
    rw [Aux.tveLookup_no_tvs _ _ inc hok h0, ← Aux.tveLookup_no_tvs _ _ (inc + tvs) hok h0, h2]

/- HOL4: Theorem weak_tenvE_bind_var_list[local]:
  !bindings tenvE tenvE' n tvs t .
  weak_tenvE tenvE' tenvE ⇒
  weak_tenvE (bind_var_list tvs bindings tenvE') (bind_var_list tvs bindings tenvE)
  (n and t do not occur in the body; HOL4 gives them type variables, kept as type variables here.) -/
theorem weak_tenvE_bind_var_list {α β : Type} :
    ∀ (bindings : List (mlstring × t)) (tenvE tenvE' : tenv_val_exp) (n : α) (tvs : Nat) (t : β),
      weak_tenvE tenvE' tenvE →
        weak_tenvE (bind_var_list tvs bindings tenvE') (bind_var_list tvs bindings tenvE) := by
  intro bindings tenvE tenvE' n tvs t h
  induction bindings with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    simp only [bind_var_list]
    exact weak_tenvE_bind _ _ _ _ _ ih

/- HOL4: Theorem eLookupC_weak[local]:
  ∀cn tenv tenv' tvs ts tn.
    weak_tenv tenv' tenv ∧
    nsLookup tenv.c cn = SOME (tvs,ts,tn)
    ⇒
    nsLookup tenv'.c cn = SOME (tvs,ts,tn) -/
theorem eLookupC_weak :
    ∀ (cn : «namespace».id modN conN) (tenv tenv' : type_env) (tvs : List tvarN) (ts : List t)
      (tn : type_ident),
      weak_tenv tenv' tenv ∧ nsLookup tenv.c cn = some (tvs, ts, tn) →
        nsLookup tenv'.c cn = some (tvs, ts, tn) := by
  rintro cn tenv tenv' tvs ts tn ⟨⟨_, ⟨hc, _⟩⟩, hl⟩
  obtain ⟨x2, hx2, he⟩ := hc _ _ hl
  exact hx2.trans (congrArg some he.symm)

/- HOL4: Theorem eLookupV_weak[local]:
  ∀n tenv tenv' tvs t.
    weak_tenv tenv' tenv ∧
    nsLookup tenv.v n = SOME (tvs,t)
    ⇒
    ∃tvs' t'. nsLookup tenv'.v n = SOME (tvs',t') ∧ tscheme_inst (tvs,t) (tvs',t') -/
theorem eLookupV_weak :
    ∀ (n : «namespace».id modN varN) (tenv tenv' : type_env) (tvs : Nat) (ty : t),
      weak_tenv tenv' tenv ∧ nsLookup tenv.v n = some (tvs, ty) →
        ∃ (tvs' : Nat) (ty' : t), nsLookup tenv'.v n = some (tvs', ty') ∧ tscheme_inst (tvs, ty) (tvs', ty') := by
  rintro n tenv tenv' tvs ty ⟨⟨⟨hv, _⟩, _⟩, hl⟩
  obtain ⟨⟨a, b⟩, hx2, he⟩ := hv _ _ hl
  exact ⟨a, b, hx2, he⟩

/- HOL4: Definition weak_ns_mods_def:
  weak_ns_mods impl spec ⇔
    (∀path. nsLookupMod impl path = NONE ⇔ nsLookupMod spec path = NONE) ∧
    (∀mn id. nsLookup impl (Long mn id) = NONE ⇔
             nsLookup spec (Long mn id) = NONE) -/
def weak_ns_mods {α β γ δ : Type} (impl : «namespace» α β γ) (spec : «namespace» α β δ) : Prop :=
  (∀ path, nsLookupMod impl path = none ↔ nsLookupMod spec path = none) ∧
  (∀ mn i, nsLookup impl (Long mn i) = none ↔ nsLookup spec (Long mn i) = none)

/- HOL4: Theorem weak_ns_mods_refl[local,simp]:
  weak_ns_mods env env -/
theorem weak_ns_mods_refl {α β γ : Type} (env : «namespace» α β γ) : weak_ns_mods env env := by
  exact ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/- HOL4: Theorem weak_ns_mods_nsAppend[local]:
  weak_ns_mods impl1 spec1 ∧ weak_ns_mods impl2 spec2 ⇒
  weak_ns_mods (nsAppend impl1 impl2) (nsAppend spec1 spec2) -/
theorem weak_ns_mods_nsAppend {α β γ δ : Type} (impl1 impl2 : «namespace» α β γ)
    (spec1 spec2 : «namespace» α β δ) :
    weak_ns_mods impl1 spec1 ∧ weak_ns_mods impl2 spec2 →
      weak_ns_mods (nsAppend impl1 impl2) (nsAppend spec1 spec2) := by
  rintro ⟨⟨hm1, hl1⟩, ⟨hm2, hl2⟩⟩
  have hx : ∀ p1, (∃ e3, nsLookupMod impl1 p1 = some e3) ↔ (∃ e3, nsLookupMod spec1 p1 = some e3) :=
    fun p1 => Aux.ex_some_iff (hm1 p1)
  constructor
  · intro path
    rw [namespaceProps.nsLookupMod_nsAppend_none, namespaceProps.nsLookupMod_nsAppend_none]
    constructor
    · rintro ⟨h1, h2 | ⟨p1, p2, e3, hp, he, hs⟩⟩
      · exact ⟨(hm1 _).mp h1, Or.inl ((hm2 _).mp h2)⟩
      · obtain ⟨e4, h4⟩ := (hx p1).mp ⟨e3, hs⟩
        exact ⟨(hm1 _).mp h1, Or.inr ⟨p1, p2, e4, hp, he, h4⟩⟩
    · rintro ⟨h1, h2 | ⟨p1, p2, e3, hp, he, hs⟩⟩
      · exact ⟨(hm1 _).mpr h1, Or.inl ((hm2 _).mpr h2)⟩
      · obtain ⟨e4, h4⟩ := (hx p1).mpr ⟨e3, hs⟩
        exact ⟨(hm1 _).mpr h1, Or.inr ⟨p1, p2, e4, hp, he, h4⟩⟩
  · intro mn i
    rw [namespaceProps.nsLookup_nsAppend_none, namespaceProps.nsLookup_nsAppend_none]
    constructor
    · rintro ⟨h1, h2 | ⟨p1, p2, e3, hp, he, hs⟩⟩
      · exact ⟨(hl1 _ _).mp h1, Or.inl ((hl2 _ _).mp h2)⟩
      · obtain ⟨e4, h4⟩ := (hx p1).mp ⟨e3, hs⟩
        exact ⟨(hl1 _ _).mp h1, Or.inr ⟨p1, p2, e4, hp, he, h4⟩⟩
    · rintro ⟨h1, h2 | ⟨p1, p2, e3, hp, he, hs⟩⟩
      · exact ⟨(hl1 _ _).mpr h1, Or.inl ((hl2 _ _).mpr h2)⟩
      · obtain ⟨e4, h4⟩ := (hx p1).mpr ⟨e3, hs⟩
        exact ⟨(hl1 _ _).mpr h1, Or.inr ⟨p1, p2, e4, hp, he, h4⟩⟩

/- HOL4: Theorem weak_ns_mods_open[local]:
  weak_ns_mods impl spec ∧
  nsOpen path impl = SOME opened_impl ∧
  nsOpen path spec = SOME opened_spec ⇒
  weak_ns_mods opened_impl opened_spec ∧
  (∀id. nsLookup opened_impl id = NONE ⇔ nsLookup opened_spec id = NONE) -/
theorem weak_ns_mods_open {α β γ δ : Type} (impl opened_impl : «namespace» α β γ)
    (spec opened_spec : «namespace» α β δ) (path : List α) :
    weak_ns_mods impl spec ∧ nsOpen path impl = some opened_impl ∧
        nsOpen path spec = some opened_spec →
      weak_ns_mods opened_impl opened_spec ∧
        (∀ id, nsLookup opened_impl id = none ↔ nsLookup opened_spec id = none) := by
  rintro ⟨⟨hm, hl⟩, ho1, ho2⟩
  rw [namespaceProps.nsOpen_eq_some] at ho1 ho2
  obtain ⟨hp, h1⟩ := ho1
  obtain ⟨_, h2⟩ := ho2
  have hmod : ∀ p, nsLookupMod opened_impl p = none ↔ nsLookupMod opened_spec p = none := by
    intro p
    rw [namespaceProps.nsLookupMod_after_nsLookupMod _ _ _ _ h1,
      namespaceProps.nsLookupMod_after_nsLookupMod _ _ _ _ h2]
    exact hm _
  have hid : ∀ i, nsLookup opened_impl i = none ↔ nsLookup opened_spec i = none := by
    intro i
    rw [← namespaceProps.nsLookup_after_nsLookupMod _ _ _ _ h1,
      ← namespaceProps.nsLookup_after_nsLookupMod _ _ _ _ h2]
    cases path with
    | nil => exact absurd rfl hp
    | cons a rest =>
      simp only [List.cons_append, mk_id]
      exact hl _ _
  exact ⟨⟨hmod, fun mn i => hid _⟩, hid⟩

/- HOL4: Theorem nsSub_nsAppend_same_domain[local]:
  nsSub R spec1 impl1 ∧ nsSub R spec2 impl2 ∧
  weak_ns_mods impl1 spec1 ∧
  (∀id. nsLookup impl1 id = NONE ⇔ nsLookup spec1 id = NONE) ⇒
  nsSub R (nsAppend spec1 spec2) (nsAppend impl1 impl2) -/
theorem nsSub_nsAppend_same_domain {α β γ δ : Type} (R : «namespace».id α β → γ → δ → Prop)
    (spec1 spec2 : «namespace» α β γ) (impl1 impl2 : «namespace» α β δ) :
    nsSub R spec1 impl1 ∧ nsSub R spec2 impl2 ∧ weak_ns_mods impl1 spec1 ∧
        (∀ id, nsLookup impl1 id = none ↔ nsLookup spec1 id = none) →
      nsSub R (nsAppend spec1 spec2) (nsAppend impl1 impl2) := by
  rintro ⟨⟨hs1, hs1m⟩, ⟨hs2, hs2m⟩, ⟨hm, _⟩, hd⟩
  constructor
  · intro id x hx
    rcases (namespaceProps.nsLookup_nsAppend_some _ _ _ _).mp hx with h1 | ⟨hn, h2, hp⟩
    · obtain ⟨y, hy, hr⟩ := hs1 _ _ h1
      exact ⟨y, (namespaceProps.nsLookup_nsAppend_some _ _ _ _).mpr (Or.inl hy), hr⟩
    · obtain ⟨y, hy, hr⟩ := hs2 _ _ h2
      refine ⟨y, (namespaceProps.nsLookup_nsAppend_some _ _ _ _).mpr (Or.inr ⟨(hd _).mpr hn, hy, ?_⟩), hr⟩
      intro p1 p2 hpp
      exact (hm _).mpr (hp p1 p2 hpp)
  · intro path hpath
    rw [namespaceProps.nsLookupMod_nsAppend_none] at hpath ⊢
    obtain ⟨h1, h2 | ⟨p1, p2, e3, hp, he, hs⟩⟩ := hpath
    · exact ⟨(hm _).mp h1, Or.inl (hs2m _ h2)⟩
    · obtain ⟨e4, h4⟩ := (Aux.ex_some_iff (hm p1)).mp ⟨e3, hs⟩
      exact ⟨(hm _).mp h1, Or.inr ⟨p1, p2, e4, hp, he, h4⟩⟩

/- HOL4: Definition weak_def:
weak tenv' tenv ⇔
  tenv'.t = tenv.t ∧ weak_tenv tenv' tenv ∧
  weak_ns_mods tenv'.v tenv.v ∧ weak_ns_mods tenv'.c tenv.c -/
def weak (tenv' tenv : type_env) : Prop :=
  tenv'.t = tenv.t ∧ weak_tenv tenv' tenv ∧
  weak_ns_mods tenv'.v tenv.v ∧ weak_ns_mods tenv'.c tenv.c

/- HOL4: Theorem weak_extend_same_domain[local]:
  weak impl1 spec1 ∧ weak impl2 spec2 ∧
  (∀id. nsLookup impl1.v id = NONE ⇔ nsLookup spec1.v id = NONE) ∧
  (∀id. nsLookup impl1.c id = NONE ⇔ nsLookup spec1.c id = NONE) ⇒
  weak (extend_dec_tenv impl1 impl2) (extend_dec_tenv spec1 spec2) -/
theorem weak_extend_same_domain (impl1 spec1 impl2 spec2 : type_env) :
    weak impl1 spec1 ∧ weak impl2 spec2 ∧
        (∀ id, nsLookup impl1.v id = none ↔ nsLookup spec1.v id = none) ∧
        (∀ id, nsLookup impl1.c id = none ↔ nsLookup spec1.c id = none) →
      weak (extend_dec_tenv impl1 impl2) (extend_dec_tenv spec1 spec2) := by
  rintro ⟨⟨t1, ⟨w1v, w1c⟩, m1v, m1c⟩, ⟨t2, ⟨w2v, w2c⟩, m2v, m2c⟩, dv, dc⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [extend_dec_tenv]; rw [t1, t2]
  · exact nsSub_nsAppend_same_domain _ _ _ _ _ ⟨w1v, w2v, m1v, dv⟩
  · exact nsSub_nsAppend_same_domain _ _ _ _ _ ⟨w1c, w2c, m1c, dc⟩
  · exact weak_ns_mods_nsAppend _ _ _ _ ⟨m1v, m2v⟩
  · exact weak_ns_mods_nsAppend _ _ _ _ ⟨m1c, m2c⟩

theorem Aux.open_tenv_some (path : List mlstring) (tenv o : type_env) :
    open_tenv path tenv = some o ↔
      nsOpen path tenv.v = some o.v ∧ nsOpen path tenv.c = some o.c ∧ nsOpen path tenv.t = some o.t := by
  obtain ⟨ov, oc, ot⟩ := o
  simp only [open_tenv]
  cases h1 : nsOpen path tenv.v with
  | none => simp
  | some a =>
    cases h2 : nsOpen path tenv.c with
    | none => simp
    | some b =>
      cases h3 : nsOpen path tenv.t with
      | none => simp
      | some c => simp

/- HOL4: Theorem weak_open_tenv[local]:
  weak impl spec ∧
  open_tenv path impl = SOME opened_impl ∧
  open_tenv path spec = SOME opened_spec ⇒
  weak opened_impl opened_spec ∧
  (∀id. nsLookup opened_impl.v id = NONE ⇔
        nsLookup opened_spec.v id = NONE) ∧
  (∀id. nsLookup opened_impl.c id = NONE ⇔
        nsLookup opened_spec.c id = NONE) -/
theorem weak_open_tenv (impl spec opened_impl opened_spec : type_env) (path : List mlstring) :
    weak impl spec ∧ open_tenv path impl = some opened_impl ∧ open_tenv path spec = some opened_spec →
      weak opened_impl opened_spec ∧
        (∀ id, nsLookup opened_impl.v id = none ↔ nsLookup opened_spec.v id = none) ∧
        (∀ id, nsLookup opened_impl.c id = none ↔ nsLookup opened_spec.c id = none) := by
  rintro ⟨⟨ht, ⟨wv, wc⟩, mv, mc⟩, hi, hs⟩
  rw [Aux.open_tenv_some] at hi hs
  obtain ⟨iv, ic, it⟩ := hi
  obtain ⟨sv, sc, st⟩ := hs
  have ov := weak_ns_mods_open _ _ _ _ _ ⟨mv, iv, sv⟩
  have oc := weak_ns_mods_open _ _ _ _ _ ⟨mc, ic, sc⟩
  rw [namespaceProps.nsOpen_eq_some] at iv ic it sv sc st
  refine ⟨⟨?_, ⟨?_, ?_⟩, ov.1, oc.1⟩, ov.2, oc.2⟩
  · rw [ht] at it; rw [it.2] at st; exact Option.some.inj st.2
  · exact namespaceProps.Aux.nsSub_after_mod _ _ _ _ _ _ wv sv.2 iv.2
  · exact namespaceProps.Aux.nsSub_after_mod _ _ _ _ _ _ wc sc.2 ic.2

/- HOL4: Theorem weak_open_tenv_exists[local]:
  weak impl spec ∧ open_tenv path spec = SOME opened_spec ⇒
  ∃opened_impl. open_tenv path impl = SOME opened_impl -/
theorem weak_open_tenv_exists (impl spec opened_spec : type_env) (path : List mlstring) :
    weak impl spec ∧ open_tenv path spec = some opened_spec →
      ∃ opened_impl, open_tenv path impl = some opened_impl := by
  rintro ⟨⟨ht, _, mv, mc⟩, hs⟩
  rw [Aux.open_tenv_some] at hs
  obtain ⟨sv, sc, st⟩ := hs
  obtain ⟨a, ha⟩ := namespaceProps.nsOpen_some_from_same_mod_domain _ _ _ impl.v
    ⟨sv, fun p => (mv.1 p).symm⟩
  obtain ⟨b, hb⟩ := namespaceProps.nsOpen_some_from_same_mod_domain _ _ _ impl.c
    ⟨sc, fun p => (mc.1 p).symm⟩
  refine ⟨⟨a, b, opened_spec.t⟩, (Aux.open_tenv_some _ _ _).mpr ⟨ha, hb, ?_⟩⟩
  rw [ht]; exact st

theorem Aux.num_tvs_tveMask (hidden : varN → Prop) :
    ∀ (e : tenv_val_exp), num_tvs (tveMask hidden e) = num_tvs e := by
  intro e
  induction e with
  | Empty => rfl
  | Bind_tvar k e ih => simp only [tveMask, num_tvs, ih]
  | Bind_name x k ty e ih =>
    simp only [tveMask]
    by_cases h : hidden x
    · rw [if_pos h, ih]; rfl
    · rw [if_neg h]; simp only [num_tvs, ih]

theorem Aux.tveLookup_tveMask (hidden : varN → Prop) :
    ∀ (e : tenv_val_exp) (n : mlstring) (inc : Nat),
      tveLookup n inc (tveMask hidden e) = if hidden n then none else tveLookup n inc e := by
  intro e
  induction e with
  | Empty => intro n inc; simp [tveMask, tveLookup]
  | Bind_tvar k e ih => intro n inc; simp only [tveMask, tveLookup]; exact ih _ _
  | Bind_name x k ty e ih =>
    intro n inc
    simp only [tveMask]
    by_cases h : hidden x
    · rw [if_pos h, ih]
      simp only [tveLookup]
      by_cases hx : x = n
      · subst hx; rw [if_pos h, if_pos h]
      · rw [if_neg hx]
    · rw [if_neg h]
      simp only [tveLookup]
      by_cases hx : x = n
      · subst hx; rw [if_neg h, if_pos rfl, if_pos rfl]
      · rw [if_neg hx, if_neg hx, ih]

/- HOL4: Theorem weak_tenvE_mask[local]:
  weak_tenvE impl spec ∧ (∀n. hidden_impl n ⇔ hidden_spec n) ⇒
  weak_tenvE (tveMask hidden_impl impl) (tveMask hidden_spec spec) -/
theorem weak_tenvE_mask (impl spec : tenv_val_exp) (hidden_impl hidden_spec : varN → Prop) :
    weak_tenvE impl spec ∧ (∀ n, hidden_impl n ↔ hidden_spec n) →
      weak_tenvE (tveMask hidden_impl impl) (tveMask hidden_spec spec) := by
  rintro ⟨⟨h1, h2⟩, hh⟩
  refine ⟨by rw [Aux.num_tvs_tveMask, Aux.num_tvs_tveMask]; exact h1, fun n inc a b => ?_⟩
  rw [Aux.tveLookup_tveMask, Aux.tveLookup_tveMask]
  by_cases hc : hidden_spec n
  · rw [if_pos hc, if_pos ((hh n).mpr hc)]
  · rw [if_neg hc, if_neg (fun h => hc ((hh n).mp h))]; exact h2 _ _ _ _

mutual
theorem Aux.tp_weak : ∀ (tvs : Nat) (tenv : type_env) (p : pat) (ty : t) (bindings : List (varN × t)),
    type_p tvs tenv p ty bindings → ∀ (tenv' : type_env) (tvs' : Nat),
      tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv → type_p tvs' tenv' p ty bindings
  | _, _, _, _, _, .pany hc, _, _, ⟨h1, _, _⟩ => .pany (Aux.cf_mono h1 _ hc)
  | _, _, _, _, _, .pvar hc, _, _, ⟨h1, _, _⟩ => .pvar (Aux.cf_mono h1 _ hc)
  | _, _, _, _, _, .plit_int, _, _, _ => .plit_int
  | _, _, _, _, _, .plit_char, _, _, _ => .plit_char
  | _, _, _, _, _, .plit_str, _, _, _ => .plit_str
  | _, _, _, _, _, .plit_word8, _, _, _ => .plit_word8
  | _, _, _, _, _, .plit_word64, _, _, _ => .plit_word64
  | _, _, _, _, _, .pcon_some hc hl hps hlook, tenv', tvs', ⟨h1, h2, h3⟩ =>
    .pcon_some (Aux.EVERY_cf_mono h1 hc) hl (Aux.tps_weak _ _ _ _ _ hps tenv' tvs' ⟨h1, h2, h3⟩)
      (eLookupC_weak _ _ _ _ _ _ ⟨h3, hlook⟩)
  | _, _, _, _, _, .pcon_none hps, tenv', tvs', hw =>
    .pcon_none (Aux.tps_weak _ _ _ _ _ hps tenv' tvs' hw)
  | _, _, _, _, _, .pref hp, tenv', tvs', hw => .pref (Aux.tp_weak _ _ _ _ _ hp tenv' tvs' hw)
  | _, _, _, _, _, .pas hp, tenv', tvs', hw => .pas (Aux.tp_weak _ _ _ _ _ hp tenv' tvs' hw)
  | _, _, _, _, _, .ptannot hc hn hp, tenv', tvs', ⟨h1, h2, h3⟩ => by
    have := type_p.ptannot (tvs := tvs') (tenv := tenv') hc (h2 ▸ hn)
      (h2 ▸ Aux.tp_weak _ _ _ _ _ hp tenv' tvs' ⟨h1, h2, h3⟩)
    rw [h2] at this
    exact this
theorem Aux.tps_weak : ∀ (tvs : Nat) (tenv : type_env) (ps : List pat) (ts : List t)
    (bindings : List (varN × t)),
    type_ps tvs tenv ps ts bindings → ∀ (tenv' : type_env) (tvs' : Nat),
      tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv → type_ps tvs' tenv' ps ts bindings
  | _, _, _, _, _, .nil, _, _, _ => .nil
  | _, _, _, _, _, .cons hp hps, tenv', tvs', hw =>
    .cons (Aux.tp_weak _ _ _ _ _ hp tenv' tvs' hw) (Aux.tps_weak _ _ _ _ _ hps tenv' tvs' hw)
end

/- HOL4: Theorem type_p_weakening:
 (!tvs tenv p t bindings. type_p tvs tenv p t bindings ⇒
    !tenv' tvs'.
      tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv ⇒
      type_p tvs' tenv' p t bindings) ∧
 (!tvs tenv ps ts bindings. type_ps tvs tenv ps ts bindings ⇒
    !tenv' tvs'.
      tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv ⇒
      type_ps tvs' tenv' ps ts bindings) -/
theorem type_p_weakening :
    (∀ (tvs : Nat) (tenv : type_env) (p : pat) (ty : t) (bindings : List (varN × t)),
      type_p tvs tenv p ty bindings →
        ∀ (tenv' : type_env) (tvs' : Nat),
          tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv → type_p tvs' tenv' p ty bindings) ∧
    (∀ (tvs : Nat) (tenv : type_env) (ps : List pat) (ts : List t) (bindings : List (varN × t)),
      type_ps tvs tenv ps ts bindings →
        ∀ (tenv' : type_env) (tvs' : Nat),
          tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv → type_ps tvs' tenv' ps ts bindings) := by
  exact ⟨Aux.tp_weak, Aux.tps_weak⟩

mutual
theorem Aux.ts_weak : ∀ (sa : shape_assert) (tvs : Nat) (tenv : type_env) (ty : t),
    type_shape tvs tenv sa ty → ∀ (tenv' : type_env) (tvs' : Nat),
      tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv → type_shape tvs' tenv' sa ty
  | AnyA, _, _, _, _, _, _, _ => by simp [type_shape]
  | PrimA pt, _, _, _, h, _, _, _ => by simp only [type_shape] at h ⊢; exact h
  | ConsA cn, _, _, _, h, tenv', tvs', hw => by
    simp only [type_shape] at h ⊢
    obtain ⟨n, b, hp⟩ := h
    exact ⟨n, b, Aux.tp_weak _ _ _ _ _ hp tenv' tvs' hw⟩
  | TupleA sas, _, _, _, h, tenv', tvs', hw => by
    simp only [type_shape] at h ⊢
    obtain ⟨ts, he, hs⟩ := h
    exact ⟨ts, he, Aux.tss_weak sas _ _ _ hs tenv' tvs' hw⟩
  | ListA sa, _, _, _, h, tenv', tvs', hw => by
    simp only [type_shape] at h ⊢
    obtain ⟨t1, he, hs⟩ := h
    exact ⟨t1, he, Aux.ts_weak sa _ _ _ hs tenv' tvs' hw⟩
theorem Aux.tss_weak : ∀ (sas : List shape_assert) (tvs : Nat) (tenv : type_env) (ts : List t),
    type_shapes tvs tenv sas ts → ∀ (tenv' : type_env) (tvs' : Nat),
      tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv → type_shapes tvs' tenv' sas ts
  | [], _, _, [], _, _, _, _ => by simp [type_shapes]
  | [], _, _, _ :: _, h, _, _, _ => by simp [type_shapes] at h
  | _ :: _, _, _, [], h, _, _, _ => by simp [type_shapes] at h
  | sa :: sas, _, _, _ :: _, h, tenv', tvs', hw => by
    simp only [type_shapes] at h ⊢
    exact ⟨Aux.ts_weak sa _ _ _ h.1 tenv' tvs' hw, Aux.tss_weak sas _ _ _ h.2 tenv' tvs' hw⟩
end

/- HOL4: Theorem type_shape_weakening:
  (∀tvs tenv sa t. type_shape tvs tenv sa t ⇒
     ∀tenv' tvs'.
       tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv ⇒
       type_shape tvs' tenv' sa t) ∧
  (∀tvs tenv sas ts. type_shapes tvs tenv sas ts ⇒
     ∀tenv' tvs'.
       tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv ⇒
       type_shapes tvs' tenv' sas ts) -/
theorem type_shape_weakening :
    (∀ (tvs : Nat) (tenv : type_env) (sa : shape_assert) (ty : t),
      type_shape tvs tenv sa ty →
        ∀ (tenv' : type_env) (tvs' : Nat),
          tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv → type_shape tvs' tenv' sa ty) ∧
    (∀ (tvs : Nat) (tenv : type_env) (sas : List shape_assert) (ts : List t),
      type_shapes tvs tenv sas ts →
        ∀ (tenv' : type_env) (tvs' : Nat),
          tvs' ≥ tvs ∧ tenv'.t = tenv.t ∧ weak_tenv tenv' tenv → type_shapes tvs' tenv' sas ts) := by
  exact ⟨fun tvs tenv sa ty h => Aux.ts_weak sa tvs tenv ty h,
    fun tvs tenv sas ts h => Aux.tss_weak sas tvs tenv ts h⟩

theorem Aux.subst_cf {k : Nat} {l : List mlstring} (targs : List t)
    (htargs : EVERY (check_freevars k l) targs) :
    ∀ x, check_freevars (LENGTH targs) l x → check_freevars k l (deBruijn_subst 0 targs x) := by
  intro x
  induction x using Aux.t_ind with
  | h1 v => intro h; simp only [deBruijn_subst]; simp only [check_freevars] at h ⊢; exact h
  | h2 n =>
    intro h
    simp only [check_freevars, LENGTH] at h
    simp only [deBruijn_subst]
    rw [if_pos (by simp [LENGTH]; omega), Aux.EL_eq _ _ (by omega)]
    exact Aux.EVERY_iff.mp htargs _ (List.getElem_mem _)
  | h3 ts tn ih =>
    intro h
    simp only [check_freevars, Aux.EVERY_iff] at h
    simp only [deBruijn_subst, MAP, check_freevars, Aux.EVERY_iff]
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ih z hz (h z hz)

theorem Aux.subst_subst {l : List mlstring} (targs s : List t) :
    ∀ ty, check_freevars (LENGTH s) l ty →
      deBruijn_subst 0 targs (deBruijn_subst 0 s ty) =
        deBruijn_subst 0 (MAP (deBruijn_subst 0 targs) s) ty := by
  intro ty
  induction ty using Aux.t_ind with
  | h1 v => intro _; simp only [deBruijn_subst]
  | h2 n =>
    intro h
    simp only [check_freevars, LENGTH] at h
    simp only [deBruijn_subst]
    rw [if_pos (by simp [LENGTH]; omega), if_pos (by simp [LENGTH, MAP]; omega),
      Aux.EL_eq _ _ (by omega), Aux.EL_eq _ _ (by simp [MAP]; omega)]
    simp [MAP]
  | h3 ts tn ih =>
    intro h
    simp only [check_freevars, Aux.EVERY_iff] at h
    simp only [deBruijn_subst, MAP, List.map_map]
    congr 1
    exact List.map_congr_left (fun x hx => ih x hx (h x hx))

theorem Aux.is_some_iff {α β : Type} {a : Option α} {b : Option β} (h : a = none ↔ b = none) :
    IS_SOME a ↔ IS_SOME b := by
  cases a <;> cases b <;> simp_all [IS_SOME]

theorem Aux.var_weak {tenv tenv' : type_env} {tenvE tenvE' : tenv_val_exp}
    {n : «namespace».id modN varN} {ty : t} {targs : List t} {tvs : Nat}
    (hw : weak tenv' tenv ∧ weak_tenvE tenvE' tenvE) (hl : tvs = LENGTH targs)
    (hc : EVERY (check_freevars (num_tvs tenvE) []) targs)
    (hlook : lookup_var n tenvE tenv = some (tvs, ty)) :
    type_e tenv' tenvE' (Ident n) (deBruijn_subst 0 targs ty) := by
  obtain ⟨⟨_, hwt, _, _⟩, ⟨hn, hE⟩⟩ := hw
  simp only [lookup_var] at hlook
  cases hv : lookup_varE n tenvE with
  | some x =>
    rw [hv] at hlook
    simp only [Option.some.injEq] at hlook
    subst hlook
    refine type_e.var hl (Aux.EVERY_cf_mono hn hc) ?_
    cases n with
    | Short s =>
      simp only [lookup_varE] at hv
      simp only [lookup_var, lookup_varE, (hE _ _ _ _).mp hv]
    | Long m i => simp [lookup_varE] at hv
  | none =>
    rw [hv] at hlook
    simp only at hlook
    obtain ⟨tvs', ty', h1, ⟨s, hs1, hs2, hs3, hs4⟩⟩ := eLookupV_weak _ _ _ _ _ ⟨hwt, hlook⟩
    have hv' : lookup_varE n tenvE' = none := by
      cases n with
      | Short x =>
        simp only [lookup_varE] at hv ⊢
        cases h' : tveLookup x 0 tenvE' with
        | none => rfl
        | some p =>
          obtain ⟨a, b⟩ := p
          rw [← hE] at h'
          rw [hv] at h'; cases h'
      | Long m i => rfl
    have e1 : deBruijn_subst 0 targs ty = deBruijn_subst 0 (MAP (deBruijn_subst 0 targs) s) ty' := by
      rw [← hs4]
      exact Aux.subst_subst targs s ty' (by rw [hs1]; exact hs2)
    rw [e1]
    refine type_e.var (tvs := tvs') (ty := ty') (by simp [LENGTH, MAP, hs1]) ?_ ?_
    · rw [Aux.EVERY_iff]
      intro y hy
      simp only [MAP, List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      refine Aux.cf_mono hn _ (Aux.subst_cf targs hc z ?_)
      rw [← hl]
      exact Aux.EVERY_iff.mp hs3 z hz
    · simp only [lookup_var, hv', h1]

mutual
theorem Aux.te_weak : ∀ (tenv : type_env) (tenvE : tenv_val_exp) (e : exp) (ty : t),
    type_e tenv tenvE e ty → ∀ (tenv' : type_env) (tenvE' : tenv_val_exp),
      weak tenv' tenv ∧ weak_tenvE tenvE' tenvE → type_e tenv' tenvE' e ty
  | _, _, _, _, .lit_int, _, _, _ => .lit_int
  | _, _, _, _, .lit_char, _, _, _ => .lit_char
  | _, _, _, _, .lit_str, _, _, _ => .lit_str
  | _, _, _, _, .lit_word8, _, _, _ => .lit_word8
  | _, _, _, _, .lit_word64, _, _, _ => .lit_word64
  | _, _, _, _, .lit_float64, _, _, _ => .lit_float64
  | _, _, _, _, .raise hc he, tenv', tenvE', hw =>
    .raise (Aux.cf_mono hw.2.1 _ hc) (Aux.te_weak _ _ _ _ he tenv' tenvE' hw)
  | _, _, _, _, .handle bs he hne hp hb, tenv', tenvE', hw =>
    .handle bs (Aux.te_weak _ _ _ _ he tenv' tenvE' hw) hne
      (fun pe hpe => ⟨(hp pe hpe).1,
        Aux.tp_weak _ _ _ _ _ (hp pe hpe).2 tenv' _ ⟨hw.2.1, hw.1.1, hw.1.2.1⟩⟩)
      (fun pe hpe => Aux.te_weak _ _ _ _ (hb pe hpe) tenv' _
        ⟨hw.1, weak_tenvE_bind_var_list _ _ _ () 0 () hw.2⟩)
  | _, _, _, _, .con_some hc hl hes hlook, tenv', tenvE', hw =>
    .con_some (Aux.EVERY_cf_mono hw.2.1 hc) hl (Aux.tes_weak _ _ _ _ hes tenv' tenvE' hw)
      (eLookupC_weak _ _ _ _ _ _ ⟨hw.1.2.1, hlook⟩)
  | _, _, _, _, .con_none hes, tenv', tenvE', hw =>
    .con_none (Aux.tes_weak _ _ _ _ hes tenv' tenvE' hw)
  | _, _, _, _, .var hl hc hlook, _, _, hw => Aux.var_weak hw hl hc hlook
  | _, _, _, _, .fn hc he, tenv', _, hw =>
    .fn (Aux.cf_mono hw.2.1 _ hc) (Aux.te_weak _ _ _ _ he tenv' _ ⟨hw.1, weak_tenvE_bind _ _ _ _ _ hw.2⟩)
  | _, _, _, _, .app hes hop hc, tenv', tenvE', hw =>
    .app (Aux.tes_weak _ _ _ _ hes tenv' tenvE' hw) hop (Aux.cf_mono hw.2.1 _ hc)
  | _, _, _, _, .log h1 h2, tenv', tenvE', hw =>
    .log (Aux.te_weak _ _ _ _ h1 tenv' tenvE' hw) (Aux.te_weak _ _ _ _ h2 tenv' tenvE' hw)
  | _, _, _, _, .if h1 h2 h3, tenv', tenvE', hw =>
    .if (Aux.te_weak _ _ _ _ h1 tenv' tenvE' hw) (Aux.te_weak _ _ _ _ h2 tenv' tenvE' hw)
      (Aux.te_weak _ _ _ _ h3 tenv' tenvE' hw)
  | _, _, _, _, .mat bs he hne hp hb, tenv', tenvE', hw =>
    .mat bs (Aux.te_weak _ _ _ _ he tenv' tenvE' hw) hne
      (fun pe hpe => ⟨(hp pe hpe).1,
        Aux.tp_weak _ _ _ _ _ (hp pe hpe).2 tenv' _ ⟨hw.2.1, hw.1.1, hw.1.2.1⟩⟩)
      (fun pe hpe => Aux.te_weak _ _ _ _ (hb pe hpe) tenv' _
        ⟨hw.1, weak_tenvE_bind_var_list _ _ _ () 0 () hw.2⟩)
  | _, _, _, _, .let h1 h2, tenv', tenvE', hw =>
    .let (Aux.te_weak _ _ _ _ h1 tenv' tenvE' hw)
      (Aux.te_weak _ _ _ _ h2 tenv' _ ⟨hw.1, weak_tenvE_opt_bind _ _ _ _ _ hw.2⟩)
  | _, _, _, _, .letrec hf he, tenv', _, hw =>
    .letrec (Aux.tfuns_weak _ _ _ _ hf tenv' _ ⟨hw.1, weak_tenvE_bind_var_list _ _ _ () 0 () hw.2⟩)
      (Aux.te_weak _ _ _ _ he tenv' _ ⟨hw.1, weak_tenvE_bind_var_list _ _ _ () 0 () hw.2⟩)
  | _, _, _, _, .tannot hc hn he, tenv', tenvE', hw => by
    have h2 := hw.1.1
    have := type_e.tannot (tenv := tenv') (tenvE := tenvE') hc (h2 ▸ hn)
      (h2 ▸ Aux.te_weak _ _ _ _ he tenv' tenvE' hw)
    rw [h2] at this
    exact this
  | _, _, _, _, .lannot he, tenv', tenvE', hw => .lannot (Aux.te_weak _ _ _ _ he tenv' tenvE' hw)
  | _, _, _, _, .open ho he, tenv', tenvE', hw => by
    obtain ⟨oi, hoi⟩ := weak_open_tenv_exists _ _ _ _ ⟨hw.1, ho⟩
    obtain ⟨hwo, hdv, hdc⟩ := weak_open_tenv _ _ _ _ _ ⟨hw.1, hoi, ho⟩
    exact .open hoi (Aux.te_weak _ _ _ _ he _ _
      ⟨weak_extend_same_domain _ _ _ _ ⟨hwo, hw.1, hdv, hdc⟩,
       weak_tenvE_mask _ _ _ _ ⟨hw.2, fun n => Aux.is_some_iff (hdv _)⟩⟩)
  | _, _, _, _, .assert he hs, tenv', tenvE', hw =>
    .assert (Aux.te_weak _ _ _ _ he tenv' tenvE' hw)
      (Aux.ts_weak _ _ _ _ hs tenv' _ ⟨hw.2.1, hw.1.1, hw.1.2.1⟩)
theorem Aux.tes_weak : ∀ (tenv : type_env) (tenvE : tenv_val_exp) (es : List exp) (ts : List t),
    type_es tenv tenvE es ts → ∀ (tenv' : type_env) (tenvE' : tenv_val_exp),
      weak tenv' tenv ∧ weak_tenvE tenvE' tenvE → type_es tenv' tenvE' es ts
  | _, _, _, _, .nil, _, _, _ => .nil
  | _, _, _, _, .cons he hes, tenv', tenvE', hw =>
    .cons (Aux.te_weak _ _ _ _ he tenv' tenvE' hw) (Aux.tes_weak _ _ _ _ hes tenv' tenvE' hw)
theorem Aux.tfuns_weak : ∀ (tenv : type_env) (tenvE : tenv_val_exp) (funs : List (varN × varN × exp))
    (bindings : List (varN × t)),
    type_funs tenv tenvE funs bindings → ∀ (tenv' : type_env) (tenvE' : tenv_val_exp),
      weak tenv' tenv ∧ weak_tenvE tenvE' tenvE → type_funs tenv' tenvE' funs bindings
  | _, _, _, _, .nil, _, _, _ => .nil
  | _, _, _, _, .cons hc he hf hal, tenv', tenvE', hw =>
    .cons (Aux.cf_mono hw.2.1 _ hc) (Aux.te_weak _ _ _ _ he tenv' _ ⟨hw.1, weak_tenvE_bind _ _ _ _ _ hw.2⟩)
      (Aux.tfuns_weak _ _ _ _ hf tenv' tenvE' hw) hal
end

/- HOL4: Theorem type_e_weakening_lem[local]:
  (!tenv tenvE e t. type_e tenv tenvE e t ⇒
    ∀tenv' tenvE'. weak tenv' tenv ∧ weak_tenvE tenvE' tenvE ⇒ type_e tenv' tenvE' e t) ∧
 (!tenv tenvE es ts. type_es tenv tenvE es ts ⇒
    ∀tenv' tenvE'. weak tenv' tenv ∧ weak_tenvE tenvE' tenvE ⇒ type_es tenv' tenvE' es ts) ∧
 (!tenv tenvE funs bindings. type_funs tenv tenvE funs bindings ⇒
    ∀tenv' tenvE'. weak tenv' tenv ∧ weak_tenvE tenvE' tenvE ⇒ type_funs tenv' tenvE' funs bindings) -/
theorem type_e_weakening_lem :
    (∀ (tenv : type_env) (tenvE : tenv_val_exp) (e : exp) (ty : t),
      type_e tenv tenvE e ty →
        ∀ (tenv' : type_env) (tenvE' : tenv_val_exp),
          weak tenv' tenv ∧ weak_tenvE tenvE' tenvE → type_e tenv' tenvE' e ty) ∧
    (∀ (tenv : type_env) (tenvE : tenv_val_exp) (es : List exp) (ts : List t),
      type_es tenv tenvE es ts →
        ∀ (tenv' : type_env) (tenvE' : tenv_val_exp),
          weak tenv' tenv ∧ weak_tenvE tenvE' tenvE → type_es tenv' tenvE' es ts) ∧
    (∀ (tenv : type_env) (tenvE : tenv_val_exp) (funs : List (varN × varN × exp))
      (bindings : List (varN × t)),
      type_funs tenv tenvE funs bindings →
        ∀ (tenv' : type_env) (tenvE' : tenv_val_exp),
          weak tenv' tenv ∧ weak_tenvE tenvE' tenvE → type_funs tenv' tenvE' funs bindings) := by
  exact ⟨Aux.te_weak, Aux.tes_weak, Aux.tfuns_weak⟩

/- HOL4: Theorem type_e_weakening:
 (!tenv tenvE e t tenv' tenvE'.
   type_e tenv tenvE e t ∧ weak tenv' tenv ∧ weak_tenvE tenvE' tenvE ⇒ type_e tenv' tenvE' e t) ∧
 (!tenv tenvE es ts tenv' tenvE'.
   type_es tenv tenvE es ts ∧ weak tenv' tenv ∧ weak_tenvE tenvE' tenvE ⇒ type_es tenv' tenvE' es ts) ∧
 (!tenv tenvE funs bindings tenv' tenvE'.
   type_funs tenv tenvE funs bindings ∧ weak tenv' tenv ∧ weak_tenvE tenvE' tenvE ⇒ type_funs tenv' tenvE' funs bindings) -/
theorem type_e_weakening :
    (∀ (tenv : type_env) (tenvE : tenv_val_exp) (e : exp) (ty : t) (tenv' : type_env)
      (tenvE' : tenv_val_exp),
      type_e tenv tenvE e ty ∧ weak tenv' tenv ∧ weak_tenvE tenvE' tenvE → type_e tenv' tenvE' e ty) ∧
    (∀ (tenv : type_env) (tenvE : tenv_val_exp) (es : List exp) (ts : List t) (tenv' : type_env)
      (tenvE' : tenv_val_exp),
      type_es tenv tenvE es ts ∧ weak tenv' tenv ∧ weak_tenvE tenvE' tenvE → type_es tenv' tenvE' es ts) ∧
    (∀ (tenv : type_env) (tenvE : tenv_val_exp) (funs : List (varN × varN × exp))
      (bindings : List (varN × t)) (tenv' : type_env) (tenvE' : tenv_val_exp),
      type_funs tenv tenvE funs bindings ∧ weak tenv' tenv ∧ weak_tenvE tenvE' tenvE →
        type_funs tenv' tenvE' funs bindings) := by
  refine ⟨fun tenv tenvE e ty tenv' tenvE' h => ?_, fun tenv tenvE es ts tenv' tenvE' h => ?_,
    fun tenv tenvE funs bindings tenv' tenvE' h => ?_⟩
  · exact type_e_weakening_lem.1 _ _ _ _ h.1 _ _ h.2
  · exact type_e_weakening_lem.2.1 _ _ _ _ h.1 _ _ h.2
  · exact type_e_weakening_lem.2.2 _ _ _ _ h.1 _ _ h.2

/- HOL4: Theorem gt_0[local]:
  !x:num.x ≥ 0 -/
theorem gt_0 : ∀ (x : Nat), x ≥ 0 := by
  intro x; exact Nat.zero_le x

/- HOL4: Definition weakCT_def:
weakCT cenv_impl cenv_spec ⇔ cenv_spec SUBMAP cenv_impl -/
def weakCT {α β : Type} [Nonempty β] (cenv_impl cenv_spec : fmap α β) : Prop :=
  SUBMAP cenv_spec cenv_impl

/- HOL4: Theorem weak_ctMap_lookup[local]:
  ∀ctMap ctMap' tvs ts stamp.
  weakCT ctMap' ctMap ∧
  FLOOKUP ctMap stamp = SOME (tvs,ts)
  ⇒
  FLOOKUP ctMap' stamp = SOME (tvs,ts)
  (weakCT is polymorphic; the map types are type variables, as HOL4 infers them.) -/
theorem weak_ctMap_lookup {α β γ : Type} [Nonempty (β × γ)] :
    ∀ (ctMap ctMap' : fmap α (β × γ)) (tvs : β) (ts : γ) (stamp : α),
      weakCT ctMap' ctMap ∧ FLOOKUP ctMap stamp = some (tvs, ts) →
        FLOOKUP ctMap' stamp = some (tvs, ts) := by
  rintro ctMap ctMap' tvs ts stamp ⟨h1, h2⟩
  exact (Aux.SUBMAP_iff _ _).mp h1 _ _ h2

/- HOL4: Theorem weakCT_refl:
 !ctMap. weakCT ctMap ctMap -/
theorem weakCT_refl {α β : Type} [Nonempty β] : ∀ (ctMap : fmap α β), weakCT ctMap ctMap := by
  intro ctMap x h
  exact ⟨h, rfl⟩

/- HOL4: Theorem weakCT_trans:
 weakCT C1 C2 ∧ weakCT C2 C3 ⇒ weakCT C1 C3 -/
theorem weakCT_trans {α β : Type} [Nonempty β] (C1 C2 C3 : fmap α β) :
    weakCT C1 C2 ∧ weakCT C2 C3 → weakCT C1 C3 := by
  rintro ⟨h1, h2⟩
  rw [weakCT, Aux.SUBMAP_iff] at *
  exact fun x y h => h1 _ _ (h2 _ _ h)

/- HOL4: Theorem disjoint_env_weakCT:
 !ctMap ctMap'.
  DISJOINT (FDOM ctMap') (FDOM ctMap) ⇒
  weakCT (FUNION ctMap' ctMap) ctMap -/
theorem disjoint_env_weakCT {α β : Type} [Nonempty β] :
    ∀ (ctMap ctMap' : fmap α β),
      DISJOINT (FDOM ctMap') (FDOM ctMap) → weakCT (FUNION ctMap' ctMap) ctMap := by
  intro ctMap ctMap' h
  rw [weakCT, Aux.SUBMAP_iff]
  intro x y hx
  have hd := congrFun h x
  simp only [INTER, EMPTY, FDOM, FLOOKUP] at hd hx
  simp only [FLOOKUP, FUNION]
  cases h' : ctMap'.look x with
  | none => exact hx
  | some z => rw [h', hx] at hd; simp at hd

/- HOL4: Theorem weakCT2:
 !ctMap ctMap'. weakCT (FUNION ctMap' ctMap) ctMap' -/
theorem weakCT2 {α β : Type} [Nonempty β] :
    ∀ (ctMap ctMap' : fmap α β), weakCT (FUNION ctMap' ctMap) ctMap' := by
  intro ctMap ctMap'
  rw [weakCT, Aux.SUBMAP_iff]
  intro x y hx
  simp only [FLOOKUP, FUNION] at hx ⊢
  rw [hx]

/- HOL4: Theorem type_tenv_ctor_weakening:
 !ctMap tenvC envC ctMap'.
  weakCT ctMap' ctMap ∧
  nsAll2 (type_ctor ctMap) envC tenvC
  ⇒
  nsAll2 (type_ctor ctMap') envC tenvC
  Lean: HOL4 export type_vars 'a .. 'f; in Lean α β are the namespace types, κ stamp, τ tvs,
  σ type list element, ι identity. `[Nonempty τ] [Nonempty ι]` are needed by `weakCT` (SUBMAP)
  on the range type `τ × List σ × ι` (HOL4 types are nonempty). -/
theorem type_tenv_ctor_weakening {α β κ τ σ ι : Type} [Nonempty τ] [Nonempty ι] :
    ∀ (ctMap : fmap κ (τ × List σ × ι))
      (tenvC : «namespace» α β (τ × List σ × ι))
      (envC : «namespace» α β (Nat × κ)) (ctMap' : fmap κ (τ × List σ × ι)),
      weakCT ctMap' ctMap ∧ nsAll2 (typeSoundInvariants.type_ctor ctMap) envC tenvC →
        nsAll2 (typeSoundInvariants.type_ctor ctMap') envC tenvC := by
  rintro ctMap tenvC envC ctMap' ⟨hw, h⟩
  refine namespaceProps.nsAll2_mono _ _ _ _ (fun i y z hr => ?_) h
  obtain ⟨n, st⟩ := y
  obtain ⟨tvs, ts, ti⟩ := z
  exact ⟨(Aux.SUBMAP_iff _ _).mp hw _ _ hr.1, hr.2⟩

/- HOL4: Theorem type_tenv_val_weakening_lemma[local]:
  !ctMap tenvS tenvV envV ctMap' tenvS'.
  weakCT ctMap' ctMap ∧
  weakS tenvS' tenvS ∧
  nsAll2 (λi v (tvs,t).
          ∀tvs' ctMap' tenvS'.
            (tvs = 0 ∨ tvs = tvs') ∧
            weakCT ctMap' ctMap ∧
            weakS tenvS' tenvS
            ⇒
            type_v tvs' ctMap' tenvS' v t)
         envV tenvV
  ⇒
  nsAll2 (λi v (tvs,t). type_v tvs ctMap' tenvS' v t) envV tenvV
  (the inner ∀ctMap' tenvS' shadow the outer ones, as in HOL4) -/
theorem type_tenv_val_weakening_lemma {α β : Type} :
    ∀ (ctMap : typeSoundInvariants.ctMap) (tenvS : typeSoundInvariants.tenv_store)
      (tenvV : «namespace» α β (Nat × t)) (envV : «namespace» α β semanticPrimitives.v)
      (ctMap' : typeSoundInvariants.ctMap) (tenvS' : typeSoundInvariants.tenv_store),
      weakCT ctMap' ctMap ∧ weakS tenvS' tenvS ∧
          nsAll2 (fun i x (tvs, ty) =>
            ∀ (tvs' : Nat) (ctMap' : typeSoundInvariants.ctMap) (tenvS' : typeSoundInvariants.tenv_store),
              (tvs = 0 ∨ tvs = tvs') ∧ weakCT ctMap' ctMap ∧ weakS tenvS' tenvS →
                typeSoundInvariants.type_v tvs' ctMap' tenvS' x ty)
            envV tenvV →
        nsAll2 (fun i x (tvs, ty) => typeSoundInvariants.type_v tvs ctMap' tenvS' x ty) envV tenvV := by
  rintro ctMap tenvS tenvV envV ctMap' tenvS' ⟨hct, hs, h⟩
  refine namespaceProps.nsAll2_mono _ _ _ _ (fun i x y hh => ?_) h
  obtain ⟨a, b⟩ := y
  exact hh a ctMap' tenvS' ⟨Or.inr rfl, hct, hs⟩

/- HOL4: Theorem remove_lambda_prod[local]:
  (\(x,y). P x y) = (\xy. P (FST xy) (SND xy)) -/
theorem remove_lambda_prod {α β γ : Type} (P : α → β → γ) :
    (fun ((x, y) : α × β) => P x y) = (fun xy => P xy.1 xy.2) := by
  funext xy
  obtain ⟨x, y⟩ := xy
  rfl

theorem Aux.weak_refl (tenv : type_env) (h : typeSoundInvariants.tenv_ok tenv) : weak tenv tenv :=
  ⟨rfl, weak_tenv_refl tenv h.1, weak_ns_mods_refl _, weak_ns_mods_refl _⟩

theorem Aux.tv_weak : ∀ (tvs : Nat) (ctMap : typeSoundInvariants.ctMap)
    (tenvS : typeSoundInvariants.tenv_store) (x : semanticPrimitives.v) (ty : t),
    typeSoundInvariants.type_v tvs ctMap tenvS x ty →
      ∀ (tvs' : Nat) (ctMap' : typeSoundInvariants.ctMap) (tenvS' : typeSoundInvariants.tenv_store),
        (tvs = 0 ∨ tvs = tvs') ∧ weakCT ctMap' ctMap ∧ weakS tenvS' tenvS →
          typeSoundInvariants.type_v tvs' ctMap' tenvS' x ty
  | _, _, _, _, _, .lit_int, _, _, _, _ => .lit_int
  | _, _, _, _, _, .lit_char, _, _, _, _ => .lit_char
  | _, _, _, _, _, .lit_str, _, _, _, _ => .lit_str
  | _, _, _, _, _, .lit_word8, _, _, _, _ => .lit_word8
  | _, _, _, _, _, .lit_word64, _, _, _, _ => .lit_word64
  | _, _, _, _, _, .lit_float64, _, _, _, _ => .lit_float64
  | tvs, _, _, _, _, .conv_some hc hl hlen hall hlook, tvs', cm', tenvS', ⟨hor, hct, hs⟩ => by
    have hle : tvs ≤ tvs' := by rcases hor with h | h <;> omega
    exact .conv_some (Aux.EVERY_cf_mono hle hc) hl hlen
      (fun i hi => Aux.tv_weak _ _ _ _ _ (hall i hi) tvs' cm' tenvS' ⟨hor, hct, hs⟩)
      ((Aux.SUBMAP_iff _ _).mp hct _ _ hlook)
  | _, _, _, _, _, .conv_none hlen hall, tvs', cm', tenvS', hw =>
    .conv_none hlen (fun i hi => Aux.tv_weak _ _ _ _ _ (hall i hi) tvs' cm' tenvS' hw)
  | tvs, _, _, _, _, .closure htok hEok h0 hctor hdom hall hc he, tvs', cm', tenvS', ⟨hor, hct, hs⟩ => by
    have hle : tvs ≤ tvs' := by rcases hor with h | h <;> omega
    refine .closure htok hEok h0 (type_tenv_ctor_weakening _ _ _ _ ⟨hct, hctor⟩) hdom
      (fun i x y h1 h2 => Aux.tv_weak _ _ _ _ _ (hall i x y h1 h2) y.1 cm' tenvS' ⟨Or.inr rfl, hct, hs⟩)
      (Aux.cf_mono hle _ hc) ?_
    rcases hor with h | h
    · subst h
      exact type_e_weakening.1 _ _ _ _ _ _ ⟨he, Aux.weak_refl _ htok,
        weak_tenvE_bind _ _ _ _ _ (weak_tenvE_bind_tvar2 _ _ () tvs' () ⟨hEok, h0, weak_tenvE_refl _⟩)⟩
    · subst h; exact he
  | tvs, _, _, _, _, .recclosure htok hEok h0 hctor hdom hall hf hal hd hm, tvs', cm', tenvS',
      ⟨hor, hct, hs⟩ => by
    refine .recclosure htok hEok h0 (type_tenv_ctor_weakening _ _ _ _ ⟨hct, hctor⟩) hdom
      (fun i x y h1 h2 => Aux.tv_weak _ _ _ _ _ (hall i x y h1 h2) y.1 cm' tenvS' ⟨Or.inr rfl, hct, hs⟩)
      ?_ hal hd hm
    rcases hor with h | h
    · subst h
      exact type_e_weakening.2.2 _ _ _ _ _ _ ⟨hf, Aux.weak_refl _ htok,
        weak_tenvE_bind_var_list _ _ _ () 0 ()
          (weak_tenvE_bind_tvar2 _ _ () tvs' () ⟨hEok, h0, weak_tenvE_refl _⟩)⟩
    · subst h; exact hf
  | _, _, _, _, _, .loc_ref hc hl, _, _, _, ⟨_, _, hs⟩ => .loc_ref hc ((Aux.SUBMAP_iff _ _).mp hs _ _ hl)
  | _, _, _, _, _, .loc_w8array hl, _, _, _, ⟨_, _, hs⟩ => .loc_w8array ((Aux.SUBMAP_iff _ _).mp hs _ _ hl)
  | _, _, _, _, _, .loc_varray hc hl, _, _, _, ⟨_, _, hs⟩ =>
    .loc_varray hc ((Aux.SUBMAP_iff _ _).mp hs _ _ hl)
  | _, _, _, _, _, .vectorv hc hall, tvs', cm', tenvS', hw =>
    .vectorv hc (fun x hx => Aux.tv_weak _ _ _ _ _ (hall x hx) tvs' cm' tenvS' hw)

/- HOL4: Theorem type_v_weakening:
 (!tvs ctMap tenvS v t. type_v tvs ctMap tenvS v t ⇒
    !tvs' ctMap' tenvS'.
      ((tvs = 0) ∨ (tvs = tvs')) ∧ weakCT ctMap' ctMap ∧ weakS tenvS' tenvS ⇒
      type_v tvs' ctMap' tenvS' v t) -/
theorem type_v_weakening :
    ∀ (tvs : Nat) (ctMap : typeSoundInvariants.ctMap) (tenvS : typeSoundInvariants.tenv_store)
      (x : semanticPrimitives.v) (ty : t),
      typeSoundInvariants.type_v tvs ctMap tenvS x ty →
        ∀ (tvs' : Nat) (ctMap' : typeSoundInvariants.ctMap) (tenvS' : typeSoundInvariants.tenv_store),
          (tvs = 0 ∨ tvs = tvs') ∧ weakCT ctMap' ctMap ∧ weakS tenvS' tenvS →
            typeSoundInvariants.type_v tvs' ctMap' tenvS' x ty := by
  exact Aux.tv_weak

/- HOL4: Theorem type_all_env_weakening:
 !ctMap tenvS tenv env ctMap' tenvS'.
  weakCT ctMap' ctMap ∧
  weakS tenvS' tenvS ∧
  type_all_env ctMap tenvS env tenv
  ⇒
  type_all_env ctMap' tenvS' env tenv -/
theorem type_all_env_weakening :
    ∀ (ctMap : typeSoundInvariants.ctMap) (tenvS : typeSoundInvariants.tenv_store) (tenv : type_env)
      (env : semanticPrimitives.sem_env semanticPrimitives.v) (ctMap' : typeSoundInvariants.ctMap)
      (tenvS' : typeSoundInvariants.tenv_store),
      weakCT ctMap' ctMap ∧ weakS tenvS' tenvS ∧ typeSoundInvariants.type_all_env ctMap tenvS env tenv →
        typeSoundInvariants.type_all_env ctMap' tenvS' env tenv := by
  rintro cm tenvS tenv env cm' tenvS' ⟨hct, hs, hc, hv⟩
  refine ⟨type_tenv_ctor_weakening _ _ _ _ ⟨hct, hc⟩,
    namespaceProps.nsAll2_mono _ _ _ _ (fun i x y h => ?_) hv⟩
  obtain ⟨a, b⟩ := y
  exact type_v_weakening _ _ _ _ _ h a cm' tenvS' ⟨Or.inr rfl, hct, hs⟩

/- HOL4: Theorem type_sv_weakening:
 !ctMap tenvS st sv ctMap' tenvS'.
  type_sv ctMap tenvS sv st ∧
  weakCT ctMap' ctMap ∧
  weakS tenvS' tenvS
  ⇒
  type_sv ctMap' tenvS' sv st -/
theorem type_sv_weakening :
    ∀ (ctMap : typeSoundInvariants.ctMap) (tenvS : typeSoundInvariants.tenv_store)
      (st : typeSoundInvariants.store_t) (sv : semanticPrimitives.store_v semanticPrimitives.v)
      (ctMap' : typeSoundInvariants.ctMap) (tenvS' : typeSoundInvariants.tenv_store),
      typeSoundInvariants.type_sv ctMap tenvS sv st ∧ weakCT ctMap' ctMap ∧ weakS tenvS' tenvS →
        typeSoundInvariants.type_sv ctMap' tenvS' sv st := by
  rintro cm tenvS st sv cm' tenvS' ⟨h, hct, hs⟩
  cases sv <;> cases st <;> simp only [typeSoundInvariants.type_sv] at h ⊢
  all_goals first
    | exact type_v_weakening _ _ _ _ _ h 0 cm' tenvS' ⟨Or.inl rfl, hct, hs⟩
    | (rw [Aux.EVERY_iff] at h ⊢
       exact fun x hx => type_v_weakening _ _ _ _ _ (h x hx) 0 cm' tenvS' ⟨Or.inl rfl, hct, hs⟩)
    | trivial

/- HOL4: Theorem type_s_weakening:
 !ctMap tenvS st ctMap'.
  type_s ctMap tenvS st ∧
  weakCT ctMap' ctMap
  ⇒
  type_s ctMap' tenvS st
  (positionally, tenvS is the store and st the store typing: type_s ctMap envS tenvS) -/
theorem type_s_weakening :
    ∀ (ctMap : typeSoundInvariants.ctMap)
      (tenvS : List (semanticPrimitives.store_v semanticPrimitives.v))
      (st : typeSoundInvariants.tenv_store) (ctMap' : typeSoundInvariants.ctMap),
      typeSoundInvariants.type_s ctMap tenvS st ∧ weakCT ctMap' ctMap →
        typeSoundInvariants.type_s ctMap' tenvS st := by
  rintro cm envS st cm' ⟨h, hct⟩ l
  exact ⟨(h l).1, fun st' sv hh =>
    type_sv_weakening _ _ _ _ _ _ ⟨(h l).2 st' sv hh, hct, weakS_refl _⟩⟩

/- HOL4: Theorem weak_tenv_extend_dec_tenv:
   !tenv1 tenv2 tenv3.
    tenv_val_ok tenv1.v ∧
    weak_tenv tenv2 tenv3 ⇒
    weak_tenv (extend_dec_tenv tenv1 tenv2) (extend_dec_tenv tenv1 tenv3) -/
theorem weak_tenv_extend_dec_tenv :
    ∀ (tenv1 tenv2 tenv3 : type_env),
      typeSoundInvariants.tenv_val_ok tenv1.v ∧ weak_tenv tenv2 tenv3 →
        weak_tenv (extend_dec_tenv tenv1 tenv2) (extend_dec_tenv tenv1 tenv3) := by
  rintro tenv1 tenv2 tenv3 ⟨hok, hv, hc⟩
  exact ⟨namespaceProps.nsSub_nsAppend2 _ _ _ _ ⟨(weak_tenv_refl tenv1 hok).1, hv⟩,
    namespaceProps.nsSub_nsAppend2 _ _ _ _ ⟨(weak_tenv_refl tenv1 hok).2, hc⟩⟩

/- HOL4: Theorem weak_extend_dec_tenv:
   tenv_ok tenv1 /\ weak tenv2 tenv3
    ==> weak (extend_dec_tenv tenv1 tenv2) (extend_dec_tenv tenv1 tenv3) -/
theorem weak_extend_dec_tenv (tenv1 tenv2 tenv3 : type_env) :
    typeSoundInvariants.tenv_ok tenv1 ∧ weak tenv2 tenv3 →
      weak (extend_dec_tenv tenv1 tenv2) (extend_dec_tenv tenv1 tenv3) := by
  rintro ⟨hok, ht, hw, hmv, hmc⟩
  refine ⟨?_, weak_tenv_extend_dec_tenv _ _ _ ⟨hok.1, hw⟩,
    weak_ns_mods_nsAppend _ _ _ _ ⟨weak_ns_mods_refl _, hmv⟩,
    weak_ns_mods_nsAppend _ _ _ _ ⟨weak_ns_mods_refl _, hmc⟩⟩
  simp only [extend_dec_tenv]; rw [ht]

mutual
theorem Aux.tp_ok : ∀ (tvs : Nat) (tenv : type_env) (p : pat) (ty : t) (bindings : List (varN × t)),
    type_p tvs tenv p ty bindings → check_freevars tvs [] ty ∧ ∀ b ∈ bindings, check_freevars tvs [] b.2
  | _, _, _, _, _, .pany hc => ⟨hc, by simp⟩
  | _, _, _, _, _, .pvar hc => ⟨hc, fun b hb => by simp at hb; subst hb; exact hc⟩
  | _, _, _, _, _, .plit_int => ⟨by simp [Tint, check_freevars, EVERY], by simp⟩
  | _, _, _, _, _, .plit_char => ⟨by simp [Tchar, check_freevars, EVERY], by simp⟩
  | _, _, _, _, _, .plit_str => ⟨by simp [Tstring, check_freevars, EVERY], by simp⟩
  | _, _, _, _, _, .plit_word8 => ⟨by simp [Tword8, check_freevars, EVERY], by simp⟩
  | _, _, _, _, _, .plit_word64 => ⟨by simp [Tword64, check_freevars, EVERY], by simp⟩
  | _, _, _, _, _, .pcon_some hc _ hps _ => ⟨by simp only [check_freevars]; exact hc,
      (Aux.tps_ok _ _ _ _ _ hps).2⟩
  | _, _, _, _, _, .pcon_none hps => ⟨by simp only [Ttup, check_freevars]; exact (Aux.tps_ok _ _ _ _ _ hps).1,
      (Aux.tps_ok _ _ _ _ _ hps).2⟩
  | _, _, _, _, _, .pref hp => ⟨by simp only [Tref, check_freevars, EVERY]; exact ⟨(Aux.tp_ok _ _ _ _ _ hp).1, trivial⟩,
      (Aux.tp_ok _ _ _ _ _ hp).2⟩
  | _, _, _, _, _, .pas hp => ⟨(Aux.tp_ok _ _ _ _ _ hp).1, fun b hb => by
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | hb
      · exact (Aux.tp_ok _ _ _ _ _ hp).2 b hb
      · subst hb; exact (Aux.tp_ok _ _ _ _ _ hp).1⟩
  | _, _, _, _, _, .ptannot _ _ hp => Aux.tp_ok _ _ _ _ _ hp
theorem Aux.tps_ok : ∀ (tvs : Nat) (tenv : type_env) (ps : List pat) (ts : List t)
    (bindings : List (varN × t)),
    type_ps tvs tenv ps ts bindings →
      EVERY (check_freevars tvs []) ts ∧ ∀ b ∈ bindings, check_freevars tvs [] b.2
  | _, _, _, _, _, .nil => ⟨trivial, by simp⟩
  | _, _, _, _, _, .cons hp hps => ⟨⟨(Aux.tp_ok _ _ _ _ _ hp).1, (Aux.tps_ok _ _ _ _ _ hps).1⟩,
      fun b hb => by
        simp only [List.mem_append] at hb
        rcases hb with hb | hb
        · exact (Aux.tps_ok _ _ _ _ _ hps).2 b hb
        · exact (Aux.tp_ok _ _ _ _ _ hp).2 b hb⟩
end

theorem Aux.tfuns_ok : ∀ (tenv : type_env) (tenvE : tenv_val_exp) (funs : List (varN × varN × exp))
    (bindings : List (varN × t)),
    type_funs tenv tenvE funs bindings → ∀ b ∈ bindings, check_freevars (num_tvs tenvE) [] b.2
  | _, _, _, _, .nil => by simp
  | _, _, _, _, .cons hc _ hf _ => fun b hb => by
    simp only [List.mem_cons] at hb
    rcases hb with hb | hb
    · subst hb; exact hc
    · exact Aux.tfuns_ok _ _ _ _ hf b hb

theorem Aux.num_tvs_bvl (tvs : Nat) : ∀ (l : List (mlstring × t)) (e : tenv_val_exp),
    num_tvs (bind_var_list tvs l e) = num_tvs e
  | [], _ => rfl
  | (_, _) :: l, e => by simp only [bind_var_list, num_tvs]; exact Aux.num_tvs_bvl tvs l e

theorem Aux.num_tvs_bind_tvar (tvs : Nat) : num_tvs (bind_tvar tvs .Empty) = tvs := by
  simp only [bind_tvar]
  by_cases h : tvs = 0
  · rw [if_pos h, h]; rfl
  · rw [if_neg h]; simp [num_tvs]

theorem Aux.alist_tvs_ok (tvs : Nat) (bindings : List (mlstring × t))
    (h : ∀ b ∈ bindings, check_freevars tvs [] b.2) :
    typeSoundInvariants.tenv_val_ok
      (alist_to_ns (tenv_add_tvs tvs bindings) : «namespace» modN varN (Nat × t)) := by
  apply namespaceProps.nsAll_alist_to_ns
  rw [Aux.EVERY_iff]
  intro x hx
  simp only [tenv_add_tvs, MAP, List.mem_map] at hx
  obtain ⟨⟨a, b⟩, hb, rfl⟩ := hx
  exact h _ hb

mutual
theorem Aux.tdv_ok : ∀ (check : Prop) (tenv : type_env) (d : dec) (decls : set type_ident)
    (tenv' : type_env), type_d check tenv d decls tenv' → dopen_free_dec d →
      typeSoundInvariants.tenv_val_ok tenv'.v
  | _, _, _, _, _, .dlet_poly _ _ hp _ _, _ => Aux.alist_tvs_ok _ _ (Aux.tp_ok _ _ _ _ _ hp).2
  | _, _, _, _, _, .dlet_mono _ _ hp _, _ => Aux.alist_tvs_ok _ _ (Aux.tp_ok _ _ _ _ _ hp).2
  | _, _, _, _, _, .dletrec hf _, _ => Aux.alist_tvs_ok _ _ (by
      have := Aux.tfuns_ok _ _ _ _ hf
      rw [Aux.num_tvs_bvl, Aux.num_tvs_bind_tvar] at this
      exact this)
  | _, _, _, _, _, .dtype _ _ _ _ _, _ => namespaceProps.nsAll_nsEmpty _
  | _, _, _, _, _, .dtabbrev _ _ _, _ => namespaceProps.nsAll_nsEmpty _
  | _, _, _, _, _, .dexn _ _, _ => namespaceProps.nsAll_nsEmpty _
  | _, _, _, _, _, .dopen _, hf => by simp [dopen_free_dec] at hf
  | _, _, _, _, _, .dmod hds, hf => by
    simp only [dopen_free_dec] at hf
    exact (namespaceProps.nsAll_nsLift _ _ _).mpr (Aux.tdsv_ok _ _ _ _ _ hds hf)
  | _, _, _, _, _, .dlocal _ h2 _, hf => by
    simp only [dopen_free_dec] at hf
    exact Aux.tdsv_ok _ _ _ _ _ h2 hf.2
theorem Aux.tdsv_ok : ∀ (check : Prop) (tenv : type_env) (ds : List dec) (decls : set type_ident)
    (tenv' : type_env), type_ds check tenv ds decls tenv' → EVERY dopen_free_dec ds →
      typeSoundInvariants.tenv_val_ok tenv'.v
  | _, _, _, _, _, .nil, _ => namespaceProps.nsAll_nsEmpty _
  | _, _, _, _, _, .cons h1 h2 _, hf => by
    simp only [EVERY] at hf
    exact namespaceProps.nsAll_nsAppend _ _ _
      ⟨Aux.tdsv_ok _ _ _ _ _ h2 hf.2, Aux.tdv_ok _ _ _ _ _ h1 hf.1⟩
end

theorem Aux.weak_ext (tenv1 tenv'' tenv : type_env) (hv : typeSoundInvariants.tenv_val_ok tenv1.v)
    (hw : weak tenv'' tenv) : weak (extend_dec_tenv tenv1 tenv'') (extend_dec_tenv tenv1 tenv) :=
  ⟨by simp only [extend_dec_tenv]; rw [hw.1], weak_tenv_extend_dec_tenv _ _ _ ⟨hv, hw.2.1⟩,
    weak_ns_mods_nsAppend _ _ _ _ ⟨weak_ns_mods_refl _, hw.2.2.1⟩,
    weak_ns_mods_nsAppend _ _ _ _ ⟨weak_ns_mods_refl _, hw.2.2.2⟩⟩

mutual
theorem Aux.td_weak : ∀ (check : Prop) (tenv : type_env) (d : dec) (decls : set type_ident)
    (tenv' : type_env), type_d check tenv d decls tenv' → dopen_free_dec d → (check ↔ False) →
      ∀ (tenv'' : type_env), weak tenv'' tenv → type_d check tenv'' d decls tenv'
  | _, _, _, _, _, .dlet_poly hv hd hp he _, _, hc, tenv'', hw =>
    .dlet_poly hv hd (Aux.tp_weak _ _ _ _ _ hp tenv'' _ ⟨Nat.le_refl _, hw.1, hw.2.1⟩)
      (Aux.te_weak _ _ _ _ he tenv'' _ ⟨hw, weak_tenvE_refl _⟩) (fun h => (hc.mp h).elim)
  | _, _, _, _, _, .dlet_mono _ hd hp he, _, hc, tenv'', hw =>
    .dlet_mono (fun h => (hc.mp h).elim) hd (Aux.tp_weak _ _ _ _ _ hp tenv'' _ ⟨Nat.le_refl _, hw.1, hw.2.1⟩)
      (Aux.te_weak _ _ _ _ he tenv'' _ ⟨hw, weak_tenvE_refl _⟩)
  | _, _, _, _, _, .dletrec hf _, _, hc, tenv'', hw =>
    .dletrec (Aux.tfuns_weak _ _ _ _ hf tenv'' _ ⟨hw, weak_tenvE_refl _⟩) (fun h => (hc.mp h).elim)
  | _, _, _, _, _, .dtype h1 h2 h3 h4 h5, _, _, tenv'', hw => by
    have ht := hw.1
    rw [← ht]
    exact type_d.dtype h1 h2 (by rw [ht]; exact h3) h4 h5
  | _, _, _, _, _, .dtabbrev h1 h2 h3, _, _, tenv'', hw => by
    have ht := hw.1
    rw [← ht]
    exact type_d.dtabbrev h1 (by rw [ht]; exact h2) h3
  | _, _, _, _, _, .dexn h1 h2, _, _, tenv'', hw => by
    have ht := hw.1
    rw [← ht]
    exact type_d.dexn h1 (by rw [ht]; exact h2)
  | _, _, _, _, _, .dopen _, hf, _, _, _ => by simp [dopen_free_dec] at hf
  | _, _, _, _, _, .dmod hds, hf, hc, tenv'', hw => by
    simp only [dopen_free_dec] at hf
    exact .dmod (Aux.tds_weak _ _ _ _ _ hds hf hc tenv'' hw)
  | _, _, _, _, _, .dlocal h1 h2 hdis, hf, hc, tenv'', hw => by
    simp only [dopen_free_dec] at hf
    exact .dlocal (Aux.tds_weak _ _ _ _ _ h1 hf.1 hc tenv'' hw)
      (Aux.tds_weak _ _ _ _ _ h2 hf.2 hc _ (Aux.weak_ext _ _ _ (Aux.tdsv_ok _ _ _ _ _ h1 hf.1) hw)) hdis
theorem Aux.tds_weak : ∀ (check : Prop) (tenv : type_env) (ds : List dec) (decls : set type_ident)
    (tenv' : type_env), type_ds check tenv ds decls tenv' → EVERY dopen_free_dec ds → (check ↔ False) →
      ∀ (tenv'' : type_env), weak tenv'' tenv → type_ds check tenv'' ds decls tenv'
  | _, _, _, _, _, .nil, _, _, _, _ => .nil
  | _, _, _, _, _, .cons h1 h2 hdis, hf, hc, tenv'', hw => by
    simp only [EVERY] at hf
    exact .cons (Aux.td_weak _ _ _ _ _ h1 hf.1 hc tenv'' hw)
      (Aux.tds_weak _ _ _ _ _ h2 hf.2 hc _ (Aux.weak_ext _ _ _ (Aux.tdv_ok _ _ _ _ _ h1 hf.1) hw)) hdis
end

/- HOL4: Theorem type_d_weakening:
 (!check tenv d decls tenv'.
  type_d check tenv d decls tenv' ⇒
  dopen_free_dec d ⇒
  !tenv''.
  check = F ∧
  tenv_ok tenv'' ∧
  weak tenv'' tenv
  ⇒
  type_d check tenv'' d decls tenv') ∧
 (!check tenv d decls tenv'.
  type_ds check tenv d decls tenv' ⇒
  EVERY dopen_free_dec d ⇒
  !tenv''.
  check = F ∧
  tenv_ok tenv'' ∧
  weak tenv'' tenv
  ⇒
  type_ds check tenv'' d decls tenv')
  (check : bool is a Prop in Lean; check = F is written check ↔ False) -/
theorem type_d_weakening :
    (∀ (check : Prop) (tenv : type_env) (d : dec) (decls : set type_ident) (tenv' : type_env),
      type_d check tenv d decls tenv' →
        dopen_free_dec d →
          ∀ (tenv'' : type_env),
            (check ↔ False) ∧ typeSoundInvariants.tenv_ok tenv'' ∧ weak tenv'' tenv →
              type_d check tenv'' d decls tenv') ∧
    (∀ (check : Prop) (tenv : type_env) (d : List dec) (decls : set type_ident) (tenv' : type_env),
      type_ds check tenv d decls tenv' →
        EVERY dopen_free_dec d →
          ∀ (tenv'' : type_env),
            (check ↔ False) ∧ typeSoundInvariants.tenv_ok tenv'' ∧ weak tenv'' tenv →
              type_ds check tenv'' d decls tenv') := by
  refine ⟨fun check tenv d decls tenv' h hf tenv'' hh => ?_,
    fun check tenv d decls tenv' h hf tenv'' hh => ?_⟩
  · exact Aux.td_weak _ _ _ _ _ h hf hh.1 tenv'' hh.2.2
  · exact Aux.tds_weak _ _ _ _ _ h hf hh.1 tenv'' hh.2.2

end weakening

end
