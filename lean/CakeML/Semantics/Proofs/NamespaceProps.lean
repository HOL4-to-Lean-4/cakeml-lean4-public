/-
  Translation of CakeML `semantics/proofs/namespacePropsScript.sml` (milestone 1).
  Everything of HOL4 theory `namespaceProps` is in namespace `namespaceProps`.
  Ancestors: ast namespace.
-/
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace namespaceProps
open HOL «namespace»

namespace Aux

theorem ALOOKUP_cons {α β : Type} (a : α) (b : β) (t : List (α × β)) (k : α) :
    ALOOKUP ((a, b) :: t) k = if a = k then some b else ALOOKUP t k := by
  simp [ALOOKUP]

theorem ALOOKUP_append_some {α β : Type} (l1 l2 : List (α × β)) (k : α) (v : β) :
    ALOOKUP l1 k = some v → ALOOKUP (l1 ++ l2) k = some v := by
  induction l1 with
  | nil => simp [ALOOKUP]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = k <;> simp [ALOOKUP, h] <;> exact ih

theorem ALOOKUP_append_none {α β : Type} (l1 l2 : List (α × β)) (k : α) :
    ALOOKUP l1 k = none → ALOOKUP (l1 ++ l2) k = ALOOKUP l2 k := by
  induction l1 with
  | nil => simp [ALOOKUP]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = k <;> simp [ALOOKUP, h] <;> exact ih

theorem ALOOKUP_append {α β : Type} (l1 l2 : List (α × β)) (k : α) :
    ALOOKUP (l1 ++ l2) k = (match ALOOKUP l1 k with | none => ALOOKUP l2 k | some v => some v) := by
  cases h : ALOOKUP l1 k with
  | none => exact ALOOKUP_append_none _ _ _ h
  | some v => exact ALOOKUP_append_some _ _ _ _ h

theorem ALOOKUP_mem {α β : Type} (l : List (α × β)) (k : α) (v : β) :
    ALOOKUP l k = some v → (k, v) ∈ l := by
  induction l with
  | nil => simp [ALOOKUP]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = k
    · subst h; simp [ALOOKUP]; intro h; exact Or.inl h.symm
    · simp [ALOOKUP, h]; intro h'; exact Or.inr (ih h')

theorem ALOOKUP_none_iff {α β : Type} (l : List (α × β)) (k : α) :
    ALOOKUP l k = none ↔ k ∉ l.map Prod.fst := by
  induction l with
  | nil => simp [ALOOKUP]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = k
    · subst h; simp [ALOOKUP]
    · simp [ALOOKUP, h, ih]; intro h'; exact fun e => h e.symm

theorem ALOOKUP_some_iff {α β : Type} (l : List (α × β)) (k : α) :
    (∃ v, ALOOKUP l k = some v) ↔ k ∈ l.map Prod.fst := by
  have := ALOOKUP_none_iff l k
  constructor
  · rintro ⟨v, hv⟩; apply Classical.byContradiction; intro hc
    rw [← this] at hc; rw [hc] at hv; cases hv
  · intro hk; cases h : ALOOKUP l k with
    | none => exact absurd hk (this.mp h)
    | some v => exact ⟨v, rfl⟩

theorem ALOOKUP_map {α β γ : Type} (f : β → γ) (l : List (α × β)) (k : α) :
    ALOOKUP (l.map (fun p => (p.1, f p.2))) k = OPTION_MAP f (ALOOKUP l k) := by
  induction l with
  | nil => simp [ALOOKUP, OPTION_MAP]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = k <;> simp [ALOOKUP, h, OPTION_MAP, ih]

theorem nsLookup_Short {α β γ : Type} (v : List (β × γ)) (m : List (α × «namespace» α β γ)) (n : β) :
    nsLookup (Bind v m) (Short n) = ALOOKUP v n := by
  simp [nsLookup]

theorem nsLookup_Long {α β γ : Type} (v : List (β × γ)) (m : List (α × «namespace» α β γ)) (mn : α)
    (i : «namespace».id α β) :
    nsLookup (Bind v m) (Long mn i) =
      (match ALOOKUP m mn with | none => none | some env => nsLookup env i) := by
  rw [nsLookup]; cases ALOOKUP m mn <;> rfl

theorem nsLookupMod_nil {α β γ : Type} (e : «namespace» α β γ) : nsLookupMod e [] = some e := by
  cases e; simp [nsLookupMod]

theorem nsLookupMod_cons {α β γ : Type} (v : List (β × γ)) (m : List (α × «namespace» α β γ)) (mn : α)
    (p : List α) :
    nsLookupMod (Bind v m) (mn :: p) =
      (match ALOOKUP m mn with | none => none | some env => nsLookupMod env p) := by
  rw [nsLookupMod]; cases ALOOKUP m mn <;> rfl

end Aux

/- HOL4: Theorem mk_id_11[simp]:
   !a b c d. mk_id a b = mk_id c d ⇔ (a = c) ∧ (b = d) -/
theorem mk_id_11 {α β : Type} :
    ∀ (a : List α) (b : β) (c : List α) (d : β), mk_id a b = mk_id c d ↔ (a = c ∧ b = d) := by
  intro a b c d
  induction a generalizing c with
  | nil => cases c <;> simp [mk_id]
  | cons x xs ih => cases c <;> simp [mk_id, ih, and_assoc]

/- HOL4: Theorem id_to_mods_mk_id[simp]:
   !mn x. id_to_mods (mk_id mn x) = mn -/
theorem id_to_mods_mk_id {α β : Type} :
    ∀ (mn : List α) (x : β), id_to_mods (mk_id mn x) = mn := by
  intro mn x
  induction mn with
  | nil => simp [mk_id, id_to_mods]
  | cons a t ih => simp [mk_id, id_to_mods, ih]

/- HOL4: Theorem id_to_namemods_mk_id[simp]:
   !mn x. id_to_n (mk_id mn x) = x -/
theorem id_to_namemods_mk_id {α β : Type} :
    ∀ (mn : List α) (x : β), id_to_n (mk_id mn x) = x := by
  intro mn x
  induction mn with
  | nil => simp [mk_id, id_to_n]
  | cons a t ih => simp [mk_id, id_to_n, ih]

/- HOL4: Theorem mk_id_surj:
   !id. ?p n. id = mk_id p n -/
theorem mk_id_surj {α β : Type} :
    ∀ (id : «namespace».id α β), ∃ (p : List α) (n : β), id = mk_id p n := by
  intro id
  induction id with
  | Short n => exact ⟨[], n, rfl⟩
  | Long mn i ih =>
    obtain ⟨p, n, h⟩ := ih
    exact ⟨mn :: p, n, by simp [mk_id, h]⟩

/- HOL4: Theorem mk_id_thm:
   !id. mk_id (id_to_mods id) (id_to_n id) = id -/
theorem mk_id_thm {α β : Type} :
    ∀ (id : «namespace».id α β), mk_id (id_to_mods id) (id_to_n id) = id := by
  intro id
  induction id with
  | Short n => simp [mk_id, id_to_mods, id_to_n]
  | Long mn i ih => simp [mk_id, id_to_mods, id_to_n, ih]

/- HOL4: Theorem nsAll_mono[mono]:
   (!id x. P id x ⇒ Q id x) ⇒ nsAll P e ⇒ nsAll Q e -/
theorem nsAll_mono {α β γ : Type} (P Q : «namespace».id α β → γ → Prop) (e : «namespace» α β γ) :
    (∀ id x, P id x → Q id x) → nsAll P e → nsAll Q e := by
  intro h1 h2 id x hx
  exact h1 _ _ (h2 _ _ hx)

/- HOL4: Theorem nsSub_mono[mono]:
   (!x y z. R1 x y z ⇒ R2 x y z) ⇒ (nsSub R1 e1 e2 ⇒ nsSub R2 e1 e2) -/
theorem nsSub_mono {α β γ δ : Type} (R1 R2 : «namespace».id α β → γ → δ → Prop)
    (e1 : «namespace» α β γ) (e2 : «namespace» α β δ) :
    (∀ x y z, R1 x y z → R2 x y z) → (nsSub R1 e1 e2 → nsSub R2 e1 e2) := by
  rintro h ⟨h1, h2⟩
  refine ⟨fun id x hx => ?_, h2⟩
  obtain ⟨x2, h3, h4⟩ := h1 id x hx
  exact ⟨x2, h3, h _ _ _ h4⟩

/- HOL4: Theorem nsSub_mono2:
   (!x y z. nsLookup e1 x = SOME y ∧ nsLookup e2 x = SOME z ∧ R1 x y z ⇒ R2 x y z) ⇒
   (nsSub R1 e1 e2 ⇒ nsSub R2 e1 e2) -/
theorem nsSub_mono2 {α β γ δ : Type} (R1 R2 : «namespace».id α β → γ → δ → Prop)
    (e1 : «namespace» α β γ) (e2 : «namespace» α β δ) :
    (∀ x y z, nsLookup e1 x = some y ∧ nsLookup e2 x = some z ∧ R1 x y z → R2 x y z) →
      (nsSub R1 e1 e2 → nsSub R2 e1 e2) := by
  rintro h ⟨h1, h2⟩
  refine ⟨fun id x hx => ?_, h2⟩
  obtain ⟨x2, h3, h4⟩ := h1 id x hx
  exact ⟨x2, h3, h _ _ _ ⟨hx, h3, h4⟩⟩

/- HOL4: Theorem nsAll2_mono[mono]:
   (!x y z. R1 x y z ⇒ R2 x y z) ⇒ nsAll2 R1 e1 e2 ⇒ nsAll2 R2 e1 e2 -/
theorem nsAll2_mono {α β γ δ : Type} (R1 R2 : «namespace».id α β → γ → δ → Prop)
    (e1 : «namespace» α β γ) (e2 : «namespace» α β δ) :
    (∀ x y z, R1 x y z → R2 x y z) → nsAll2 R1 e1 e2 → nsAll2 R2 e1 e2 := by
  rintro h ⟨h1, h2⟩
  exact ⟨nsSub_mono _ _ _ _ h h1, nsSub_mono _ _ _ _ (fun x y z => h x z y) h2⟩

/- HOL4: Theorem nsLookup_nsEmpty[simp]:
   !id. nsLookup nsEmpty id = NONE -/
theorem nsLookup_nsEmpty {α β γ : Type} :
    ∀ (id : «namespace».id α β), nsLookup (nsEmpty : «namespace» α β γ) id = none := by
  intro id
  cases id <;> simp [nsEmpty, nsLookup, ALOOKUP]

/- HOL4: Theorem nsLookupMod_nsEmpty[simp]:
   !x y. nsLookupMod nsEmpty (x::y) = NONE -/
theorem nsLookupMod_nsEmpty {α β γ : Type} :
    ∀ (x : α) (y : List α), nsLookupMod (nsEmpty : «namespace» α β γ) (x :: y) = none := by
  intro x y
  simp [nsEmpty, nsLookupMod, ALOOKUP]

/- HOL4: Theorem nsOpen_nil[simp]:
   nsOpen [] env = NONE -/
theorem nsOpen_nil {α β γ : Type} (env : «namespace» α β γ) : nsOpen [] env = none := by
  simp [nsOpen, NULL]

/- HOL4: Theorem nsOpen_cons[simp]:
   nsOpen (mn::path) env = nsLookupMod env (mn::path) -/
theorem nsOpen_cons {α β γ : Type} (mn : α) (path : List α) (env : «namespace» α β γ) :
    nsOpen (mn :: path) env = nsLookupMod env (mn :: path) := by
  simp [nsOpen, NULL]

/- HOL4: Theorem nsOpen_eq_some:
   nsOpen path env = SOME opened ⇔
   path ≠ [] ∧ nsLookupMod env path = SOME opened -/
theorem nsOpen_eq_some {α β γ : Type} (path : List α) (env opened : «namespace» α β γ) :
    nsOpen path env = some opened ↔ (path ≠ [] ∧ nsLookupMod env path = some opened) := by
  cases path <;> simp [nsOpen, NULL]

/- HOL4: Theorem nsLookupMod_append:
   nsLookupMod env (path ++ suffix) =
   case nsLookupMod env path of
   | NONE => NONE
   | SOME opened => nsLookupMod opened suffix -/
theorem nsLookupMod_append {α β γ : Type} (env : «namespace» α β γ) (path suffix : List α) :
    nsLookupMod env (path ++ suffix) =
      (match nsLookupMod env path with
       | none => none
       | some opened => nsLookupMod opened suffix) := by
  induction path generalizing env with
  | nil => simp [Aux.nsLookupMod_nil]
  | cons a t ih =>
    obtain ⟨v, m⟩ := env
    simp only [List.cons_append, Aux.nsLookupMod_cons]
    cases h : ALOOKUP m a with
    | none => simp
    | some e => simp [ih]

/- HOL4: Theorem nsLookup_after_nsLookupMod:
   ∀env path opened id.
   nsLookupMod env path = SOME opened ⇒
   nsLookup env (mk_id (path ++ id_to_mods id) (id_to_n id)) =
     nsLookup opened id -/
theorem nsLookup_after_nsLookupMod {α β γ : Type} :
    ∀ (env : «namespace» α β γ) (path : List α) (opened : «namespace» α β γ)
      (id : «namespace».id α β),
      nsLookupMod env path = some opened →
        nsLookup env (mk_id (path ++ id_to_mods id) (id_to_n id)) = nsLookup opened id := by
  intro env path opened id
  induction path generalizing env with
  | nil =>
    intro h
    rw [Aux.nsLookupMod_nil] at h
    cases h
    simp [mk_id_thm]
  | cons a t ih =>
    intro h
    obtain ⟨v, m⟩ := env
    rw [Aux.nsLookupMod_cons] at h
    simp only [List.cons_append, mk_id, Aux.nsLookup_Long]
    cases h' : ALOOKUP m a with
    | none => rw [h'] at h; cases h
    | some e => rw [h'] at h; exact ih e h

/- HOL4: Theorem nsLookupMod_after_nsLookupMod:
   nsLookupMod env path = SOME opened ⇒
   nsLookupMod opened suffix = nsLookupMod env (path ++ suffix) -/
theorem nsLookupMod_after_nsLookupMod {α β γ : Type} (env opened : «namespace» α β γ)
    (path suffix : List α) :
    nsLookupMod env path = some opened →
      nsLookupMod opened suffix = nsLookupMod env (path ++ suffix) := by
  intro h
  rw [nsLookupMod_append, h]

/- HOL4: Theorem nsAll_after_nsLookupMod:
   nsLookupMod env path = SOME opened ∧ nsAll P env ⇒
   nsAll
     (λid v. P (mk_id (path ++ id_to_mods id) (id_to_n id)) v)
     opened -/
theorem nsAll_after_nsLookupMod {α β γ : Type} (env opened : «namespace» α β γ) (path : List α)
    (P : «namespace».id α β → γ → Prop) :
    nsLookupMod env path = some opened ∧ nsAll P env →
      nsAll (fun id v => P (mk_id (path ++ id_to_mods id) (id_to_n id)) v) opened := by
  rintro ⟨h1, h2⟩ id v hv
  apply h2
  rw [nsLookup_after_nsLookupMod _ _ _ _ h1]
  exact hv

/- HOL4: Theorem nsLookup_after_nsOpen:
   nsOpen path env = SOME opened ⇒
   nsLookup opened id =
     nsLookup env (mk_id (path ++ id_to_mods id) (id_to_n id)) -/
theorem nsLookup_after_nsOpen {α β γ : Type} (path : List α) (env opened : «namespace» α β γ)
    (id : «namespace».id α β) :
    nsOpen path env = some opened →
      nsLookup opened id = nsLookup env (mk_id (path ++ id_to_mods id) (id_to_n id)) := by
  intro h
  rw [nsOpen_eq_some] at h
  exact (nsLookup_after_nsLookupMod _ _ _ _ h.2).symm

/- HOL4: Theorem nsLookupMod_after_nsOpen:
   nsOpen path env = SOME opened ⇒
   nsLookupMod opened suffix = nsLookupMod env (path ++ suffix) -/
theorem nsLookupMod_after_nsOpen {α β γ : Type} (path suffix : List α)
    (env opened : «namespace» α β γ) :
    nsOpen path env = some opened →
      nsLookupMod opened suffix = nsLookupMod env (path ++ suffix) := by
  intro h
  rw [nsOpen_eq_some] at h
  exact nsLookupMod_after_nsLookupMod _ _ _ _ h.2

/- HOL4: Theorem nsAll_after_nsOpen:
   nsOpen path env = SOME opened ∧ nsAll P env ⇒
   nsAll
     (λid v. P (mk_id (path ++ id_to_mods id) (id_to_n id)) v)
     opened -/
theorem nsAll_after_nsOpen {α β γ : Type} (path : List α) (env opened : «namespace» α β γ)
    (P : «namespace».id α β → γ → Prop) :
    nsOpen path env = some opened ∧ nsAll P env →
      nsAll (fun id v => P (mk_id (path ++ id_to_mods id) (id_to_n id)) v) opened := by
  rintro ⟨h1, h2⟩
  rw [nsOpen_eq_some] at h1
  exact nsAll_after_nsLookupMod _ _ _ _ ⟨h1.2, h2⟩

/- HOL4: Theorem nsOpen_some_from_same_mod_domain:
   nsOpen path env1 = SOME opened1 ∧
   (∀p. nsLookupMod env1 p = NONE ⇔ nsLookupMod env2 p = NONE) ⇒
   ∃opened2. nsOpen path env2 = SOME opened2 -/
theorem nsOpen_some_from_same_mod_domain {α β γ δ ε : Type} (path : List α)
    (env1 opened1 : «namespace» α β γ) (env2 : «namespace» α δ ε) :
    nsOpen path env1 = some opened1 ∧
      (∀ p, nsLookupMod env1 p = none ↔ nsLookupMod env2 p = none) →
      ∃ opened2, nsOpen path env2 = some opened2 := by
  rintro ⟨h1, h2⟩
  rw [nsOpen_eq_some] at h1
  cases h : nsLookupMod env2 path with
  | none => rw [← h2] at h; rw [h] at h1; cases h1.2
  | some o2 => exact ⟨o2, (nsOpen_eq_some _ _ _).mpr ⟨h1.1, h⟩⟩

theorem Aux.nsSub_after_mod {α β γ δ : Type} (R : «namespace».id α β → γ → δ → Prop)
    (env1 o1 : «namespace» α β γ) (env2 o2 : «namespace» α β δ) (path : List α) :
    nsSub R env1 env2 → nsLookupMod env1 path = some o1 → nsLookupMod env2 path = some o2 →
      nsSub (fun id => R (mk_id (path ++ id_to_mods id) (id_to_n id))) o1 o2 := by
  rintro ⟨h1, h2⟩ ho1 ho2
  constructor
  · intro id x hx
    rw [← nsLookup_after_nsLookupMod _ _ _ _ ho1] at hx
    obtain ⟨x2, hx2, hr⟩ := h1 _ _ hx
    refine ⟨x2, ?_, hr⟩
    rw [← nsLookup_after_nsLookupMod _ _ _ _ ho2]; exact hx2
  · intro p hp
    rw [nsLookupMod_after_nsLookupMod _ _ _ _ ho2] at hp
    rw [nsLookupMod_after_nsLookupMod _ _ _ _ ho1]
    exact h2 _ hp

/- HOL4: Theorem nsAll2_after_nsOpen:
   nsAll2 R env1 env2 ∧ nsOpen path env1 = SOME opened1 ⇒
   ∃opened2.
     nsOpen path env2 = SOME opened2 ∧
     nsAll2
       (λid. R (mk_id (path ++ id_to_mods id) (id_to_n id)))
       opened1 opened2 -/
theorem nsAll2_after_nsOpen {α β γ δ : Type} (R : «namespace».id α β → γ → δ → Prop)
    (env1 opened1 : «namespace» α β γ) (env2 : «namespace» α β δ) (path : List α) :
    nsAll2 R env1 env2 ∧ nsOpen path env1 = some opened1 →
      ∃ opened2, nsOpen path env2 = some opened2 ∧
        nsAll2 (fun id => R (mk_id (path ++ id_to_mods id) (id_to_n id))) opened1 opened2 := by
  rintro ⟨⟨hs1, hs2⟩, h3⟩
  rw [nsOpen_eq_some] at h3
  cases h : nsLookupMod env2 path with
  | none => rw [hs1.2 _ h] at h3; cases h3.2
  | some o2 =>
    refine ⟨o2, (nsOpen_eq_some _ _ _).mpr ⟨h3.1, h⟩, ?_, ?_⟩
    · exact Aux.nsSub_after_mod _ _ _ _ _ _ hs1 h3.2 h
    · exact Aux.nsSub_after_mod _ _ _ _ _ _ hs2 h h3.2

/- HOL4: Theorem nsAll2_flip:
   nsAll2 R env1 env2 ⇒ nsAll2 (λid y x. R id x y) env2 env1 -/
theorem nsAll2_flip {α β γ δ : Type} (R : «namespace».id α β → γ → δ → Prop)
    (env1 : «namespace» α β γ) (env2 : «namespace» α β δ) :
    nsAll2 R env1 env2 → nsAll2 (fun id y x => R id x y) env2 env1 := by
  intro h
  exact ⟨h.2, h.1⟩

/- HOL4: Theorem nsAll2_before_nsOpen:
   nsAll2 R env1 env2 ∧ nsOpen path env2 = SOME opened2 ⇒
   ∃opened1.
     nsOpen path env1 = SOME opened1 ∧
     nsAll2
       (λid. R (mk_id (path ++ id_to_mods id) (id_to_n id)))
       opened1 opened2 -/
theorem nsAll2_before_nsOpen {α β γ δ : Type} (R : «namespace».id α β → γ → δ → Prop)
    (env1 : «namespace» α β γ) (env2 opened2 : «namespace» α β δ) (path : List α) :
    nsAll2 R env1 env2 ∧ nsOpen path env2 = some opened2 →
      ∃ opened1, nsOpen path env1 = some opened1 ∧
        nsAll2 (fun id => R (mk_id (path ++ id_to_mods id) (id_to_n id))) opened1 opened2 := by
  rintro ⟨h1, h2⟩
  obtain ⟨o1, ho1, ha⟩ := nsAll2_after_nsOpen _ _ _ _ _ ⟨nsAll2_flip _ _ _ h1, h2⟩
  exact ⟨o1, ho1, nsAll2_flip _ _ _ ha⟩

/- HOL4: Theorem nsAppend_nsEmpty[simp]:
   !env. nsAppend env nsEmpty = env ∧ nsAppend nsEmpty env = env -/
theorem nsAppend_nsEmpty {α β γ : Type} :
    ∀ (env : «namespace» α β γ), nsAppend env nsEmpty = env ∧ nsAppend nsEmpty env = env := by
  intro env
  cases env; simp [nsAppend, nsEmpty]

/- HOL4: Theorem alist_to_ns_nil[simp]:
   alist_to_ns [] = nsEmpty -/
theorem alist_to_ns_nil {α β γ : Type} :
    (alist_to_ns [] : «namespace» α β γ) = nsEmpty := by
  rfl

/- HOL4: Theorem nsSub_nsEmpty[simp]:
   !r env. nsSub r nsEmpty env -/
theorem nsSub_nsEmpty {α β γ δ : Type} :
    ∀ (r : «namespace».id α β → γ → δ → Prop) (env : «namespace» α β δ), nsSub r nsEmpty env := by
  intro r env
  constructor
  · intro id x hx; rw [nsLookup_nsEmpty] at hx; cases hx
  · intro path hp
    cases path with
    | nil => rw [Aux.nsLookupMod_nil] at hp; cases hp
    | cons a t => exact nsLookupMod_nsEmpty _ _

/- HOL4: Theorem nsAll_nsEmpty[simp]:
   !f. nsAll f nsEmpty -/
theorem nsAll_nsEmpty {α β γ : Type} :
    ∀ (f : «namespace».id α β → γ → Prop), nsAll f nsEmpty := by
  intro f id x hx; rw [nsLookup_nsEmpty] at hx; cases hx

/- HOL4: Theorem nsAll2_nsEmpty[simp]:
   !f. nsAll2 f nsEmpty nsEmpty -/
theorem nsAll2_nsEmpty {α β γ δ : Type} :
    ∀ (f : «namespace».id α β → γ → δ → Prop), nsAll2 f nsEmpty nsEmpty := by
  intro f
  exact ⟨nsSub_nsEmpty _ _, nsSub_nsEmpty _ _⟩

/- HOL4: Theorem nsDom_nsEmpty[simp]:
   nsDom nsEmpty = {} -/
theorem nsDom_nsEmpty {α β γ : Type} :
    nsDom (nsEmpty : «namespace» α β γ) = EMPTY := by
  funext x
  simp [nsDom, EMPTY, nsLookup_nsEmpty]

/- HOL4: Theorem nsDomMod_nsEmpty[simp]:
   nsDomMod nsEmpty = {[]} -/
theorem nsDomMod_nsEmpty {α β γ : Type} :
    nsDomMod (nsEmpty : «namespace» α β γ) = INSERT [] EMPTY := by
  funext x
  cases x <;> simp [nsDomMod, INSERT, EMPTY, Aux.nsLookupMod_nil, nsLookupMod_nsEmpty]

/- HOL4: Theorem nsMap_nsEmpty[simp]:
   !f. nsMap f nsEmpty = nsEmpty -/
theorem nsMap_nsEmpty {α β γ δ : Type} :
    ∀ (f : γ → δ), nsMap f (nsEmpty : «namespace» α β γ) = nsEmpty := by
  intro f
  simp [nsMap, nsEmpty]

/- HOL4: Theorem nsBind_nsEmpty[simp]:
   !x y env. nsBind x y env ≠ nsEmpty -/
theorem nsBind_nsEmpty {α β γ : Type} :
    ∀ (x : β) (y : γ) (env : «namespace» α β γ), nsBind x y env ≠ nsEmpty := by
  intro x y env
  cases env; simp [nsBind, nsEmpty]

/- HOL4: Theorem nsLookup_Bind_v_some:
   nsLookup (Bind v []) k = SOME x ⇔
   ∃y. k = Short y ∧ ALOOKUP v y = SOME x -/
theorem nsLookup_Bind_v_some {α β γ : Type} (v : List (β × γ)) (k : «namespace».id α β) (x : γ) :
    nsLookup (Bind v [] : «namespace» α β γ) k = some x ↔ ∃ y, k = Short y ∧ ALOOKUP v y = some x := by
  cases k <;> simp [Aux.nsLookup_Short, Aux.nsLookup_Long, ALOOKUP]

/- HOL4: Theorem alist_to_ns_cons[simp]:
   !k v l. alist_to_ns ((k,v)::l) = nsBind k v (alist_to_ns l) -/
theorem alist_to_ns_cons {α β γ : Type} :
    ∀ (k : β) (v : γ) (l : List (β × γ)),
      (alist_to_ns ((k, v) :: l) : «namespace» α β γ) = nsBind k v (alist_to_ns l) := by
  intro k v l
  simp [alist_to_ns, nsBind]

/- HOL4: Theorem nsAppend_nsBind[simp]:
   !k v e1 e2. nsAppend (nsBind k v e1) e2 = nsBind k v (nsAppend e1 e2) -/
theorem nsAppend_nsBind {α β γ : Type} :
    ∀ (k : β) (v : γ) (e1 e2 : «namespace» α β γ),
      nsAppend (nsBind k v e1) e2 = nsBind k v (nsAppend e1 e2) := by
  intro k v e1 e2
  cases e1; cases e2; simp [nsAppend, nsBind]

/- HOL4: Theorem nsAppend_alist_to_ns[simp]:
   !al1 al2. nsAppend (alist_to_ns al1) (alist_to_ns al2) = alist_to_ns (al1 ++ al2) -/
theorem nsAppend_alist_to_ns {α β γ : Type} :
    ∀ (al1 al2 : List (β × γ)),
      nsAppend (alist_to_ns al1 : «namespace» α β γ) (alist_to_ns al2) = alist_to_ns (al1 ++ al2) := by
  intro al1 al2
  simp [alist_to_ns, nsAppend]

/- HOL4: Theorem nsAppend_assoc[simp]:
   !e1 e2 e3. nsAppend e1 (nsAppend e2 e3) = nsAppend (nsAppend e1 e2) e3 -/
theorem nsAppend_assoc {α β γ : Type} :
    ∀ (e1 e2 e3 : «namespace» α β γ),
      nsAppend e1 (nsAppend e2 e3) = nsAppend (nsAppend e1 e2) e3 := by
  intro e1 e2 e3
  cases e1; cases e2; cases e3; simp [nsAppend]

/- HOL4: Theorem nsLookup_nsBind[simp]:
   (!n v e. nsLookup (nsBind n v e) (Short n) = SOME v) ∧
   (!n n' v e. n ≠ Short n' ⇒ nsLookup (nsBind n' v e) n = nsLookup e n) -/
theorem nsLookup_nsBind {α β γ δ ε ζ : Type} :
    (∀ (n : β) (v : γ) (e : «namespace» α β γ), nsLookup (nsBind n v e) (Short n) = some v) ∧
    (∀ (n : «namespace».id δ ε) (n' : ε) (v : ζ) (e : «namespace» δ ε ζ),
      n ≠ Short n' → nsLookup (nsBind n' v e) n = nsLookup e n) := by
  constructor
  · intro n v e
    cases e; simp [nsBind, Aux.nsLookup_Short, ALOOKUP]
  · intro n n' v e h
    obtain ⟨vs, ms⟩ := e
    cases n with
    | Short a =>
      have : n' ≠ a := fun h' => h (h' ▸ rfl)
      simp [nsBind, Aux.nsLookup_Short, ALOOKUP, this]
    | Long a i => simp [nsBind, Aux.nsLookup_Long]

theorem Aux.nsLookup_nsBind_eq {α β γ : Type} (k : β) (x : γ) (e : «namespace» α β γ)
    (id : «namespace».id α β) :
    nsLookup (nsBind k x e) id = if id = Short k then some x else nsLookup e id := by
  by_cases h : id = Short k
  · subst h; rw [if_pos rfl]; exact (nsLookup_nsBind (δ := α) (ε := β) (ζ := γ)).1 k x e
  · rw [if_neg h]; exact (nsLookup_nsBind (α := α) (β := β) (γ := γ)).2 id k x e h

theorem Aux.nsLookupMod_nsBind {α β γ : Type} (k : β) (x : γ) (e : «namespace» α β γ)
    (p : List α) : nsLookupMod (nsBind k x e) p = (if p = [] then some (nsBind k x e) else nsLookupMod e p) := by
  obtain ⟨vs, ms⟩ := e
  cases p with
  | nil => simp [Aux.nsLookupMod_nil]
  | cons a t => simp [nsBind, Aux.nsLookupMod_cons]

/- HOL4: Theorem nsAppend_nsSing[simp]:
   !n x e. nsAppend (nsSing n x) e = nsBind n x e -/
theorem nsAppend_nsSing {α β γ : Type} :
    ∀ (n : β) (x : γ) (e : «namespace» α β γ), nsAppend (nsSing n x) e = nsBind n x e := by
  intro n x e
  cases e; simp [nsAppend, nsSing, nsBind]

/- HOL4: Theorem nsLookup_nsSing[simp]:
   !n v id. nsLookup (nsSing n v) id = if id = Short n then SOME v else NONE -/
theorem nsLookup_nsSing {α β γ : Type} :
    ∀ (n : β) (v : γ) (id : «namespace».id α β),
      nsLookup (nsSing n v) id = if id = Short n then some v else none := by
  intro n v id
  have : (nsSing n v : «namespace» α β γ) = nsBind n v nsEmpty := rfl
  rw [this, Aux.nsLookup_nsBind_eq, nsLookup_nsEmpty]

/- HOL4: Theorem nsAll_nsSing[simp]:
   !R n v. nsAll R (nsSing n v) ⇔ R (Short n) v -/
theorem nsAll_nsSing {α β γ : Type} :
    ∀ (R : «namespace».id α β → γ → Prop) (n : β) (v : γ), nsAll R (nsSing n v) ↔ R (Short n) v := by
  intro R n v
  constructor
  · intro h; exact h _ _ (by rw [nsLookup_nsSing]; simp)
  · intro h id x hx
    rw [nsLookup_nsSing] at hx
    by_cases hi : id = Short n
    · subst hi; simp at hx; subst hx; exact h
    · simp [hi] at hx

/- HOL4: Theorem nsAll2_nsSing[simp]:
   !R n1 v1 n2 v2. nsAll2 R (nsSing n1 v1) (nsSing n2 v2) ⇔ n1 = n2 ∧ R (Short n1) v1 v2 -/
theorem nsAll2_nsSing {α β γ δ : Type} :
    ∀ (R : «namespace».id α β → γ → δ → Prop) (n1 : β) (v1 : γ) (n2 : β) (v2 : δ),
      nsAll2 R (nsSing n1 v1) (nsSing n2 v2) ↔ (n1 = n2 ∧ R (Short n1) v1 v2) := by
  intro R n1 v1 n2 v2
  constructor
  · rintro ⟨⟨h1, _⟩, _⟩
    obtain ⟨x2, hx2, hr⟩ := h1 (Short n1) v1 (by rw [nsLookup_nsSing]; simp)
    rw [nsLookup_nsSing] at hx2
    by_cases h : n1 = n2
    · subst h; simp at hx2; subst hx2; exact ⟨rfl, hr⟩
    · simp [h] at hx2
  · rintro ⟨rfl, hr⟩
    have hm : ∀ {X Y : Type} (path : List α) (w : X) (w' : Y),
        nsLookupMod (nsSing n1 w : «namespace» α β X) path = none →
          nsLookupMod (nsSing n1 w' : «namespace» α β Y) path = none := by
      intro X Y path w w' h
      cases path with
      | nil => rw [Aux.nsLookupMod_nil] at h; cases h
      | cons a t => simp [nsSing, Aux.nsLookupMod_cons, ALOOKUP]
    refine ⟨⟨?_, fun p h => hm p v2 v1 h⟩, ⟨?_, fun p h => hm p v1 v2 h⟩⟩
    · intro id x hx
      rw [nsLookup_nsSing] at hx
      by_cases hi : id = Short n1
      · subst hi; simp at hx; subst hx; exact ⟨v2, by rw [nsLookup_nsSing]; simp, hr⟩
      · simp [hi] at hx
    · intro id x hx
      rw [nsLookup_nsSing] at hx
      by_cases hi : id = Short n1
      · subst hi; simp at hx; subst hx; exact ⟨v1, by rw [nsLookup_nsSing]; simp, hr⟩
      · simp [hi] at hx

/- HOL4: Theorem nsMap_nsSing[simp]:
   !f x v. nsMap f (nsSing x v) = nsSing x (f v) -/
theorem nsMap_nsSing {α β γ δ : Type} :
    ∀ (f : γ → δ) (x : β) (v : γ),
      nsMap f (nsSing x v : «namespace» α β γ) = nsSing x (f v) := by
  intro f x v
  simp [nsMap, nsSing]

/- HOL4: Theorem nsLookupMod_nsSing[simp]:
   !n1 n2 v. nsLookupMod (nsSing n2 v) n1 = if n1 = [] then SOME (nsSing n2 v) else NONE -/
theorem nsLookupMod_nsSing {α β γ : Type} :
    ∀ (n1 : List α) (n2 : β) (v : γ),
      nsLookupMod (nsSing n2 v) n1 = if n1 = [] then some (nsSing n2 v) else none := by
  intro n1 n2 v
  cases n1 with
  | nil => simp [Aux.nsLookupMod_nil]
  | cons a t => simp [nsSing, Aux.nsLookupMod_cons, ALOOKUP]

/- HOL4: Theorem nsBind_11[simp]:
   !x y n x' y' n'. nsBind x y n = nsBind x' y' n' ⇔ x = x' ∧ y = y' ∧ n = n' -/
theorem nsBind_11 {α β γ : Type} :
    ∀ (x : β) (y : γ) (n : «namespace» α β γ) (x' : β) (y' : γ) (n' : «namespace» α β γ),
      nsBind x y n = nsBind x' y' n' ↔ (x = x' ∧ y = y' ∧ n = n') := by
  intro x y n x' y' n'
  cases n; cases n'; simp [nsBind, and_assoc]

/- HOL4: Theorem nsDom_nsBind[simp]:
   !x y n. nsDom (nsBind x y n) = Short x INSERT nsDom n -/
theorem nsDom_nsBind {α β γ : Type} :
    ∀ (x : β) (y : γ) (n : «namespace» α β γ), nsDom (nsBind x y n) = INSERT (Short x) (nsDom n) := by
  intro x y n
  funext id
  apply propext
  simp only [nsDom, INSERT, Aux.nsLookup_nsBind_eq]
  by_cases h : id = Short x <;> simp [h]

/- HOL4: Theorem nsDom_nsSing[simp]:
   !x y. nsDom (nsSing x y) = {Short x} -/
theorem nsDom_nsSing {α β γ : Type} :
    ∀ (x : β) (y : γ), nsDom (nsSing x y : «namespace» α β γ) = INSERT (Short x) EMPTY := by
  intro x y
  have : (nsSing x y : «namespace» α β γ) = nsBind x y nsEmpty := rfl
  rw [this, nsDom_nsBind, nsDom_nsEmpty]

/- HOL4: Theorem nsDomMod_nsBind[simp]:
   !x y n. nsDomMod (nsBind x y n) = nsDomMod n -/
theorem nsDomMod_nsBind {α β γ : Type} :
    ∀ (x : β) (y : γ) (n : «namespace» α β γ), nsDomMod (nsBind x y n) = nsDomMod n := by
  intro x y n
  funext p
  apply propext
  simp only [nsDomMod, Aux.nsLookupMod_nsBind]
  cases p with
  | nil => simp [Aux.nsLookupMod_nil]
  | cons a t => simp

/- HOL4: Theorem nsDomMod_nsSing[simp]:
   !x y. nsDomMod (nsSing x y) = {[]} -/
theorem nsDomMod_nsSing {α β γ : Type} :
    ∀ (x : β) (y : γ), nsDomMod (nsSing x y : «namespace» α β γ) = INSERT [] EMPTY := by
  intro x y
  have : (nsSing x y : «namespace» α β γ) = nsBind x y nsEmpty := rfl
  rw [this, nsDomMod_nsBind, nsDomMod_nsEmpty]

/- HOL4: Theorem nsLookupMod_alist_to_ns[simp]:
   !l x y. nsLookupMod (alist_to_ns l) (x::y) = NONE -/
theorem nsLookupMod_alist_to_ns {α β γ : Type} :
    ∀ (l : List (β × γ)) (x : α) (y : List α),
      nsLookupMod (alist_to_ns l : «namespace» α β γ) (x :: y) = none := by
  intro l x y
  simp [alist_to_ns, Aux.nsLookupMod_cons, ALOOKUP]

/- HOL4: Theorem alist_to_ns_11[simp]:
   !l1 l2. alist_to_ns l1 = alist_to_ns l2 ⇔ l1 = l2 -/
theorem alist_to_ns_11 {α β γ : Type} :
    ∀ (l1 l2 : List (β × γ)),
      (alist_to_ns l1 : «namespace» α β γ) = alist_to_ns l2 ↔ l1 = l2 := by
  intro l1 l2
  simp [alist_to_ns]

/- HOL4: Theorem nsLookup_to_nsLookupMod:
   !n v t.
    nsLookup n v = SOME t
    ⇒
    ?m. nsLookupMod n (id_to_mods v) = SOME m ∧ nsLookup m (Short (id_to_n v)) = SOME t -/
theorem nsLookup_to_nsLookupMod {α β γ : Type} :
    ∀ (n : «namespace» α β γ) (v : «namespace».id α β) (t : γ),
      nsLookup n v = some t →
        ∃ m, nsLookupMod n (id_to_mods v) = some m ∧ nsLookup m (Short (id_to_n v)) = some t := by
  intro n v t
  induction v generalizing n with
  | Short a => intro h; exact ⟨n, Aux.nsLookupMod_nil _, h⟩
  | Long mn i ih =>
    intro h
    obtain ⟨vs, ms⟩ := n
    rw [Aux.nsLookup_Long] at h
    simp only [id_to_mods, id_to_n, Aux.nsLookupMod_cons]
    cases h' : ALOOKUP ms mn with
    | none => rw [h'] at h; cases h
    | some e => rw [h'] at h; exact ih e h

/- HOL4: Theorem nsLookup_alist_to_ns_some:
   !l id v. nsLookup (alist_to_ns l) id = SOME v ⇔ ?x'. id = Short x' ∧ ALOOKUP l x' = SOME v -/
theorem nsLookup_alist_to_ns_some {α β γ : Type} :
    ∀ (l : List (β × γ)) (id : «namespace».id α β) (v : γ),
      nsLookup (alist_to_ns l) id = some v ↔ ∃ x', id = Short x' ∧ ALOOKUP l x' = some v := by
  intro l id v
  exact nsLookup_Bind_v_some l id v

/- HOL4: Theorem nsLookup_alist_to_ns_none:
   !l id. nsLookup (alist_to_ns l) id = NONE ⇔ !x'. id = Short x' ⇒ ALOOKUP l x' = NONE -/
theorem nsLookup_alist_to_ns_none {α β γ : Type} :
    ∀ (l : List (β × γ)) (id : «namespace».id α β),
      nsLookup (alist_to_ns l) id = none ↔ ∀ x', id = Short x' → ALOOKUP l x' = none := by
  intro l id
  cases id <;> simp [alist_to_ns, Aux.nsLookup_Short, Aux.nsLookup_Long, ALOOKUP]

/- HOL4: Theorem nsDom_alist_to_ns[simp]:
   !l. nsDom (alist_to_ns l) = set (MAP (Short o FST) l) -/
theorem nsDom_alist_to_ns {α β γ : Type} :
    ∀ (l : List (β × γ)),
      nsDom (alist_to_ns l : «namespace» α β γ) = LIST_TO_SET (MAP (Short ∘ Prod.fst) l) := by
  intro l
  funext id
  apply propext
  cases id with
  | Short a =>
    simp only [nsDom, alist_to_ns, Aux.nsLookup_Short, Aux.ALOOKUP_some_iff, LIST_TO_SET, MAP]
    simp
  | Long a i =>
    simp [nsDom, alist_to_ns, Aux.nsLookup_Long, ALOOKUP, LIST_TO_SET]

/- HOL4: Theorem nsLookup_nsLift:
   !mn e id.
    nsLookup (nsLift mn e) id =
    case id of
    | Long mn' id' =>
      if mn = mn' then
        nsLookup e id'
      else
        NONE
    | Short _ => NONE -/
theorem nsLookup_nsLift {α β γ : Type} :
    ∀ (mn : α) (e : «namespace» α β γ) (id : «namespace».id α β),
      nsLookup (nsLift mn e) id =
        (match id with
         | Long mn' id' => if mn = mn' then nsLookup e id' else none
         | Short _ => none) := by
  intro mn e id
  cases id with
  | Short a => simp [nsLift, Aux.nsLookup_Short, ALOOKUP]
  | Long a i =>
    simp only [nsLift, Aux.nsLookup_Long, ALOOKUP]
    by_cases h : mn = a <;> simp [h]

/- HOL4: Theorem nsLookupMod_nsLift:
   !mn e path.
    nsLookupMod (nsLift mn e) path =
    case path of
    | [] => SOME (nsLift mn e)
    | (mn'::path') =>
      if mn = mn' then
        nsLookupMod e path'
      else
        NONE -/
theorem nsLookupMod_nsLift {α β γ : Type} :
    ∀ (mn : α) (e : «namespace» α β γ) (path : List α),
      nsLookupMod (nsLift mn e) path =
        (match path with
         | [] => some (nsLift mn e)
         | mn' :: path' => if mn = mn' then nsLookupMod e path' else none) := by
  intro mn e path
  cases path with
  | nil => simp [Aux.nsLookupMod_nil]
  | cons a t =>
    simp only [nsLift, Aux.nsLookupMod_cons, ALOOKUP]
    by_cases h : mn = a <;> simp [h]

/- HOL4: Theorem nsLookup_nsLift_append[simp]:
   !m ns ns' m' id n.
   nsLookup (nsAppend (nsLift m ns) ns') (Short n) = nsLookup ns' (Short n) ∧
   nsLookup (nsAppend (nsLift m ns) ns') (Long m' id) =
     if m = m' then nsLookup ns id else nsLookup ns' (Long m' id) -/
theorem nsLookup_nsLift_append {α β γ : Type} :
    ∀ (m : α) (ns ns' : «namespace» α β γ) (m' : α) (id : «namespace».id α β) (n : β),
      nsLookup (nsAppend (nsLift m ns) ns') (Short n) = nsLookup ns' (Short n) ∧
      nsLookup (nsAppend (nsLift m ns) ns') (Long m' id) =
        (if m = m' then nsLookup ns id else nsLookup ns' (Long m' id)) := by
  intro m ns ns' m' id n
  obtain ⟨v2, m2⟩ := ns'
  constructor
  · simp [nsLift, nsAppend, Aux.nsLookup_Short]
  · simp only [nsLift, nsAppend, Aux.nsLookup_Long, List.nil_append, List.singleton_append,
      Aux.ALOOKUP_cons]
    by_cases h : m = m' <;> simp [h]

theorem Aux.no_prefix_mod' {α β γ : Type} (v1 : List (β × γ)) (m1 : List (α × «namespace» α β γ))
    (mn : α) (rest : List α) (h : ALOOKUP m1 mn = none) :
    ∀ (p1 p2 : List α), p1 ≠ [] ∧ mn :: rest = p1 ++ p2 → nsLookupMod (Bind v1 m1) p1 = none := by
  rintro p1 p2 ⟨hp1, heq⟩
  cases p1 with
  | nil => exact absurd rfl hp1
  | cons a t =>
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, _⟩ := heq
    rw [Aux.nsLookupMod_cons, h]

theorem Aux.no_prefix_mod {α β γ : Type} (v1 : List (β × γ)) (m1 : List (α × «namespace» α β γ))
    (mn : α) (rest : List α) (h : ALOOKUP m1 mn = none) :
    ¬ ∃ (p1 p2 : List α) (e3 : «namespace» α β γ),
      p1 ≠ [] ∧ mn :: rest = p1 ++ p2 ∧ nsLookupMod (Bind v1 m1) p1 = some e3 := by
  rintro ⟨p1, p2, e3, hp1, heq, hl⟩
  rw [Aux.no_prefix_mod' v1 m1 mn rest h p1 p2 ⟨hp1, heq⟩] at hl
  cases hl

/- HOL4: Theorem nsLookup_nsAppend_none:
   ∀e1 id e2.
    nsLookup (nsAppend e1 e2) id = NONE
    ⇔
    (nsLookup e1 id = NONE ∧
     (nsLookup e2 id = NONE ∨
      ?p1 p2 e3. p1 ≠ [] ∧ id_to_mods id = p1++p2 ∧ nsLookupMod e1 p1 = SOME e3)) -/
theorem nsLookup_nsAppend_none {α β γ : Type} :
    ∀ (e1 : «namespace» α β γ) (id : «namespace».id α β) (e2 : «namespace» α β γ),
      nsLookup (nsAppend e1 e2) id = none ↔
        (nsLookup e1 id = none ∧
          (nsLookup e2 id = none ∨
            ∃ (p1 p2 : List α) (e3 : «namespace» α β γ),
              p1 ≠ [] ∧ id_to_mods id = p1 ++ p2 ∧ nsLookupMod e1 p1 = some e3)) := by
  intro e1 id e2
  obtain ⟨v1, m1⟩ := e1
  obtain ⟨v2, m2⟩ := e2
  cases id with
  | Short n =>
    simp only [nsAppend, Aux.nsLookup_Short, id_to_mods]
    rw [Aux.ALOOKUP_append]
    cases h : ALOOKUP v1 n with
    | none => simp; intro x h1 h2; exact absurd h2 h1
    | some x => simp
  | Long mn i =>
    have hne := Aux.no_prefix_mod v1 m1 mn (id_to_mods i)
    simp only [nsAppend, Aux.nsLookup_Long, id_to_mods]
    rw [Aux.ALOOKUP_append]
    cases h : ALOOKUP m1 mn with
    | none =>
      have := hne h
      simp only [true_and]
      constructor
      · intro h1; exact Or.inl h1
      · rintro (h1 | h1)
        · exact h1
        · exact absurd h1 this
    | some e =>
      simp only
      constructor
      · intro h1; exact ⟨h1, Or.inr ⟨[mn], id_to_mods i, e, by simp, rfl,
          by rw [Aux.nsLookupMod_cons, h]; simp [Aux.nsLookupMod_nil]⟩⟩
      · intro h1; exact h1.1

/- HOL4: Theorem nsLookup_nsAppend_some:
   ∀e1 id e2 v.
    nsLookup (nsAppend e1 e2) id = SOME v
    ⇔
    nsLookup e1 id = SOME v ∨
    (nsLookup e1 id = NONE ∧ nsLookup e2 id = SOME v ∧
     !p1 p2. p1 ≠ [] ∧ id_to_mods id = p1++p2 ⇒ nsLookupMod e1 p1 = NONE) -/
theorem nsLookup_nsAppend_some {α β γ : Type} :
    ∀ (e1 : «namespace» α β γ) (id : «namespace».id α β) (e2 : «namespace» α β γ) (v : γ),
      nsLookup (nsAppend e1 e2) id = some v ↔
        (nsLookup e1 id = some v ∨
          (nsLookup e1 id = none ∧ nsLookup e2 id = some v ∧
            ∀ (p1 p2 : List α), p1 ≠ [] ∧ id_to_mods id = p1 ++ p2 → nsLookupMod e1 p1 = none)) := by
  intro e1 id e2 v
  obtain ⟨v1, m1⟩ := e1
  obtain ⟨v2, m2⟩ := e2
  cases id with
  | Short n =>
    simp only [nsAppend, Aux.nsLookup_Short, id_to_mods]
    rw [Aux.ALOOKUP_append]
    have hv : ∀ (p1 p2 : List α), p1 ≠ [] ∧ [] = p1 ++ p2 → nsLookupMod (Bind v1 m1) p1 = none := by
      rintro p1 p2 ⟨hp, he⟩
      cases p1 with
      | nil => exact absurd rfl hp
      | cons a t => simp at he
    cases h : ALOOKUP v1 n with
    | none => simp; intro _ p1 p2 h1 h2; exact absurd h2 h1
    | some x => simp
  | Long mn i =>
    have hne := Aux.no_prefix_mod' v1 m1 mn (id_to_mods i)
    simp only [nsAppend, Aux.nsLookup_Long, id_to_mods]
    rw [Aux.ALOOKUP_append]
    cases h : ALOOKUP m1 mn with
    | none =>
      have := hne h
      simp only [true_and]
      constructor
      · intro h1; exact Or.inr ⟨h1, this⟩
      · rintro (h1 | h1)
        · cases h1
        · exact h1.1
    | some e =>
      simp only
      constructor
      · intro h1; exact Or.inl h1
      · rintro (h1 | ⟨_, _, h3⟩)
        · exact h1
        · have := h3 [mn] (id_to_mods i) ⟨by simp, rfl⟩
          rw [Aux.nsLookupMod_cons, h] at this
          simp [Aux.nsLookupMod_nil] at this

/- HOL4: Theorem nsAppend_to_nsBindList:
   !l. nsAppend (alist_to_ns l) e = nsBindList l e -/
theorem nsAppend_to_nsBindList {α β γ : Type} (e : «namespace» α β γ) :
    ∀ (l : List (β × γ)), nsAppend (alist_to_ns l) e = nsBindList l e := by
  intro l
  induction l with
  | nil => cases e; simp [alist_to_ns, nsAppend, nsBindList]
  | cons p t ih =>
    simp only [nsBindList, FOLDR, List.foldr_cons] at ih ⊢
    rw [← ih]
    obtain ⟨v, m⟩ := e
    simp [alist_to_ns, nsAppend, nsBind]

/- HOL4: Theorem nsLookupMod_nsAppend_none:
   !e1 e2 path.
    nsLookupMod (nsAppend e1 e2) path = NONE
    ⇔
    (nsLookupMod e1 path = NONE ∧
     (nsLookupMod e2 path = NONE ∨
      ?p1 p2 e3. p1 ≠ [] ∧ path = p1++p2 ∧ nsLookupMod e1 p1 = SOME e3)) -/
theorem nsLookupMod_nsAppend_none {α β γ : Type} :
    ∀ (e1 e2 : «namespace» α β γ) (path : List α),
      nsLookupMod (nsAppend e1 e2) path = none ↔
        (nsLookupMod e1 path = none ∧
          (nsLookupMod e2 path = none ∨
            ∃ (p1 p2 : List α) (e3 : «namespace» α β γ),
              p1 ≠ [] ∧ path = p1 ++ p2 ∧ nsLookupMod e1 p1 = some e3)) := by
  intro e1 e2 path
  obtain ⟨v1, m1⟩ := e1
  obtain ⟨v2, m2⟩ := e2
  cases path with
  | nil => simp [Aux.nsLookupMod_nil]
  | cons mn p =>
    have hne := Aux.no_prefix_mod v1 m1 mn p
    simp only [nsAppend, Aux.nsLookupMod_cons]
    rw [Aux.ALOOKUP_append]
    cases h : ALOOKUP m1 mn with
    | none =>
      have := hne h
      simp only [true_and]
      constructor
      · intro h1; exact Or.inl h1
      · rintro (h1 | h1)
        · exact h1
        · exact absurd h1 this
    | some e =>
      simp only
      constructor
      · intro h1; exact ⟨h1, Or.inr ⟨[mn], p, e, by simp, rfl,
          by rw [Aux.nsLookupMod_cons, h]; simp [Aux.nsLookupMod_nil]⟩⟩
      · intro h1; exact h1.1

/- HOL4: Theorem nsLookupMod_nsAppend_some:
   !e1 e2 path.
    (nsLookupMod (nsAppend e1 e2) path = SOME x
     ⇔
     if path = [] then x = nsAppend e1 e2 else
     nsLookupMod e1 path = SOME x ∨
      (nsLookupMod e2 path = SOME x ∧
      !p1 p2. p1 ≠ [] ∧ path = p1++p2 ⇒ nsLookupMod e1 p1 = NONE)) -/
theorem nsLookupMod_nsAppend_some {α β γ : Type} (x : «namespace» α β γ) :
    ∀ (e1 e2 : «namespace» α β γ) (path : List α),
      (nsLookupMod (nsAppend e1 e2) path = some x ↔
        if path = [] then x = nsAppend e1 e2 else
          (nsLookupMod e1 path = some x ∨
            (nsLookupMod e2 path = some x ∧
              ∀ (p1 p2 : List α), p1 ≠ [] ∧ path = p1 ++ p2 → nsLookupMod e1 p1 = none))) := by
  intro e1 e2 path
  cases path with
  | nil => simp [Aux.nsLookupMod_nil, eq_comm]
  | cons mn p =>
    obtain ⟨v1, m1⟩ := e1
    obtain ⟨v2, m2⟩ := e2
    have hne := Aux.no_prefix_mod' v1 m1 mn p
    simp only [nsAppend, Aux.nsLookupMod_cons, reduceCtorEq, if_false]
    rw [Aux.ALOOKUP_append]
    cases h : ALOOKUP m1 mn with
    | none =>
      have := hne h
      constructor
      · intro h1; exact Or.inr ⟨h1, this⟩
      · rintro (h1 | h1)
        · cases h1
        · exact h1.1
    | some e =>
      simp only
      constructor
      · intro h1; exact Or.inl h1
      · rintro (h1 | ⟨_, h3⟩)
        · exact h1
        · have := h3 [mn] p ⟨by simp, rfl⟩
          rw [Aux.nsLookupMod_cons, h] at this
          simp [Aux.nsLookupMod_nil] at this

/- HOL4: Theorem nsDom_nsAppend_alist[simp]:
   !x y. nsDom (nsAppend (alist_to_ns x) y) = set (MAP (Short o FST) x) ∪ nsDom y -/
theorem nsDom_nsAppend_alist {α β γ : Type} :
    ∀ (x : List (β × γ)) (y : «namespace» α β γ),
      nsDom (nsAppend (alist_to_ns x) y) = UNION (LIST_TO_SET (MAP (Short ∘ Prod.fst) x)) (nsDom y) := by
  intro x y
  funext id
  apply propext
  obtain ⟨v, m⟩ := y
  cases id with
  | Short a =>
    simp only [nsDom, UNION, alist_to_ns, nsAppend, Aux.nsLookup_Short, LIST_TO_SET, MAP]
    rw [Aux.ALOOKUP_append]
    cases h : ALOOKUP x a with
    | none =>
      have := (Aux.ALOOKUP_none_iff x a).mp h
      have h' : ¬ ((Short a : «namespace».id α β) ∈ List.map (Short ∘ Prod.fst) x) := by
        intro hm; apply this
        obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨p, hp, by simpa using hpe⟩
      simp only [h', false_or]
    | some b =>
      have := Aux.ALOOKUP_mem _ _ _ h
      simp
      exact Or.inl ⟨b, this⟩
  | Long a i =>
    simp [nsDom, UNION, alist_to_ns, nsAppend, Aux.nsLookup_Long, LIST_TO_SET]

/- HOL4: Theorem eALL_T[simp]:
   !e. nsAll (\n x. T) e -/
theorem eALL_T {α β γ : Type} :
    ∀ (e : «namespace» α β γ), nsAll (fun n x => True) e := by
  intro e id x _
  trivial

/- HOL4: Theorem nsLookup_nsAll:
   !env x P v. nsAll P env ∧ nsLookup env x = SOME v ⇒ P x v -/
theorem nsLookup_nsAll {α β γ : Type} :
    ∀ (env : «namespace» α β γ) (x : «namespace».id α β) (P : «namespace».id α β → γ → Prop) (v : γ),
      nsAll P env ∧ nsLookup env x = some v → P x v := by
  rintro env x P v ⟨h1, h2⟩
  exact h1 _ _ h2

/- HOL4: Theorem nsAll_nsAppend:
   !f e1 e2. nsAll f e1 ∧ nsAll f e2 ⇒ nsAll f (nsAppend e1 e2) -/
theorem nsAll_nsAppend {α β γ : Type} :
    ∀ (f : «namespace».id α β → γ → Prop) (e1 e2 : «namespace» α β γ),
      nsAll f e1 ∧ nsAll f e2 → nsAll f (nsAppend e1 e2) := by
  rintro f e1 e2 ⟨h1, h2⟩ id x hx
  rcases (nsLookup_nsAppend_some _ _ _ _).mp hx with h | ⟨_, h, _⟩
  · exact h1 _ _ h
  · exact h2 _ _ h

/- HOL4: Theorem nsAll_nsBind:
   !P x v e. P (Short x) v ∧ nsAll P e ⇒ nsAll P (nsBind x v e) -/
theorem nsAll_nsBind {α β γ : Type} :
    ∀ (P : «namespace».id α β → γ → Prop) (x : β) (v : γ) (e : «namespace» α β γ),
      P (Short x) v ∧ nsAll P e → nsAll P (nsBind x v e) := by
  rintro P x v e ⟨h1, h2⟩ id y hy
  rw [Aux.nsLookup_nsBind_eq] at hy
  by_cases h : id = Short x
  · subst h; simp at hy; subst hy; exact h1
  · rw [if_neg h] at hy; exact h2 _ _ hy

/- HOL4: Theorem nsAll_nsOptBind:
   !P x v e. (x = NONE ∨ ?n. x = SOME n ∧ P (Short n) v) ∧ nsAll P e ⇒ nsAll P (nsOptBind x v e) -/
theorem nsAll_nsOptBind {α β γ : Type} :
    ∀ (P : «namespace».id α β → γ → Prop) (x : Option β) (v : γ) (e : «namespace» α β γ),
      (x = none ∨ ∃ n, x = some n ∧ P (Short n) v) ∧ nsAll P e → nsAll P (nsOptBind x v e) := by
  rintro P x v e ⟨h1 | ⟨n, rfl, h1⟩, h2⟩
  · subst h1; exact h2
  · exact nsAll_nsBind _ _ _ _ ⟨h1, h2⟩

/- HOL4: Theorem nsAll_alist_to_ns:
   !R l. EVERY (λ(n,v). R (Short n) v) l ⇒ nsAll R (alist_to_ns l) -/
theorem nsAll_alist_to_ns {α β γ : Type} :
    ∀ (R : «namespace».id α β → γ → Prop) (l : List (β × γ)),
      EVERY (fun (n, v) => R (Short n) v) l → nsAll R (alist_to_ns l) := by
  intro R l
  induction l with
  | nil => intro _; exact nsAll_nsEmpty _
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    rintro ⟨h1, h2⟩
    rw [alist_to_ns_cons]
    exact nsAll_nsBind _ _ _ _ ⟨h1, ih h2⟩

/- HOL4: Theorem nsAll_nsLift[simp]:
   !R mn e. nsAll R (nsLift mn e) ⇔ nsAll (\id. R (Long mn id)) e -/
theorem nsAll_nsLift {α β γ : Type} :
    ∀ (R : «namespace».id α β → γ → Prop) (mn : α) (e : «namespace» α β γ),
      nsAll R (nsLift mn e) ↔ nsAll (fun id => R (Long mn id)) e := by
  intro R mn e
  constructor
  · intro h id x hx
    apply h
    rw [nsLookup_nsLift]; simp [hx]
  · intro h id x hx
    rw [nsLookup_nsLift] at hx
    cases id with
    | Short a => cases hx
    | Long a i =>
      simp only at hx
      by_cases hm : mn = a
      · subst hm; simp at hx; exact h _ _ hx
      · simp [hm] at hx

/- HOL4: Theorem nsAll_nsAppend_left:
   !P n1 n2. nsAll P (nsAppend n1 n2) ⇒ nsAll P n1 -/
theorem nsAll_nsAppend_left {α β γ : Type} :
    ∀ (P : «namespace».id α β → γ → Prop) (n1 n2 : «namespace» α β γ),
      nsAll P (nsAppend n1 n2) → nsAll P n1 := by
  intro P n1 n2 h id x hx
  exact h _ _ ((nsLookup_nsAppend_some _ _ _ _).mpr (Or.inl hx))

/- HOL4: Theorem nsSub_conj:
   !P Q e1 e2. nsSub (\id x y. P id x y ∧ Q id x y) e1 e2 ⇔ nsSub P e1 e2 ∧
  nsSub Q e1 e2 -/
theorem nsSub_conj {α β γ δ : Type} :
    ∀ (P Q : «namespace».id α β → γ → δ → Prop) (e1 : «namespace» α β γ) (e2 : «namespace» α β δ),
      nsSub (fun id x y => P id x y ∧ Q id x y) e1 e2 ↔ (nsSub P e1 e2 ∧ nsSub Q e1 e2) := by
  intro P Q e1 e2
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun id x hx => ?_, h2⟩, ⟨fun id x hx => ?_, h2⟩⟩
    · obtain ⟨y, hy, hp, _⟩ := h1 id x hx; exact ⟨y, hy, hp⟩
    · obtain ⟨y, hy, _, hq⟩ := h1 id x hx; exact ⟨y, hy, hq⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩
    refine ⟨fun id x hx => ?_, h2⟩
    obtain ⟨y, hy, hp⟩ := h1 id x hx
    obtain ⟨y', hy', hq⟩ := h3 id x hx
    rw [hy] at hy'; cases hy'
    exact ⟨y, hy, hp, hq⟩

/- HOL4: Theorem nsSub_refl:
   !P R. (!n x. P n x ⇒ R n x x) ⇒ !e. nsAll P e ⇒ nsSub R e e -/
theorem nsSub_refl {α β γ : Type} :
    ∀ (P : «namespace».id α β → γ → Prop) (R : «namespace».id α β → γ → γ → Prop),
      (∀ n x, P n x → R n x x) → ∀ (e : «namespace» α β γ), nsAll P e → nsSub R e e := by
  intro P R h e he
  exact ⟨fun id x hx => ⟨x, hx, h _ _ (he _ _ hx)⟩, fun _ hp => hp⟩

/- HOL4: Theorem nsSub_nsBind:
   !R x v1 v2 e1 e2.
     R (Short x) v1 v2 ∧ nsSub R e1 e2 ⇒ nsSub R (nsBind x v1 e1) (nsBind x v2 e2) -/
theorem nsSub_nsBind {α β γ δ : Type} :
    ∀ (R : «namespace».id α β → γ → δ → Prop) (x : β) (v1 : γ) (v2 : δ)
      (e1 : «namespace» α β γ) (e2 : «namespace» α β δ),
      R (Short x) v1 v2 ∧ nsSub R e1 e2 → nsSub R (nsBind x v1 e1) (nsBind x v2 e2) := by
  rintro R x v1 v2 e1 e2 ⟨hr, h1, h2⟩
  constructor
  · intro id y hy
    rw [Aux.nsLookup_nsBind_eq] at hy
    rw [Aux.nsLookup_nsBind_eq]
    by_cases h : id = Short x
    · subst h; simp at hy; subst hy; simp; exact hr
    · rw [if_neg h] at hy; rw [if_neg h]; exact h1 _ _ hy
  · intro p hp
    rw [Aux.nsLookupMod_nsBind] at hp ⊢
    by_cases h : p = []
    · rw [if_pos h] at hp; cases hp
    · rw [if_neg h] at hp ⊢; exact h2 _ hp

/- HOL4: Theorem nsSub_nsAppend2:
   !R e1 e2 e2'. nsSub R e1 e1 ∧ nsSub R e2 e2' ⇒ nsSub R (nsAppend e1 e2) (nsAppend e1 e2') -/
theorem nsSub_nsAppend2 {α β γ : Type} :
    ∀ (R : «namespace».id α β → γ → γ → Prop) (e1 e2 e2' : «namespace» α β γ),
      nsSub R e1 e1 ∧ nsSub R e2 e2' → nsSub R (nsAppend e1 e2) (nsAppend e1 e2') := by
  rintro R e1 e2 e2' ⟨⟨h1, _⟩, ⟨h3, h4⟩⟩
  constructor
  · intro id x hx
    rcases (nsLookup_nsAppend_some _ _ _ _).mp hx with hx1 | ⟨hn, hx2, hp⟩
    · obtain ⟨y, hy, hr⟩ := h1 _ _ hx1
      exact ⟨y, (nsLookup_nsAppend_some _ _ _ _).mpr (Or.inl hy), hr⟩
    · obtain ⟨y, hy, hr⟩ := h3 _ _ hx2
      exact ⟨y, (nsLookup_nsAppend_some _ _ _ _).mpr (Or.inr ⟨hn, hy, hp⟩), hr⟩
  · intro p hp
    rw [nsLookupMod_nsAppend_none] at hp ⊢
    obtain ⟨hp1, hp2 | hp2⟩ := hp
    · exact ⟨hp1, Or.inl (h4 _ hp2)⟩
    · exact ⟨hp1, Or.inr hp2⟩

theorem Aux.nsLookupMod_lift_append {α β γ : Type} (mn : α) (e1 e2 : «namespace» α β γ) (p : List α) :
    nsLookupMod (nsAppend (nsLift mn e1) e2) p =
      (match p with
       | [] => some (nsAppend (nsLift mn e1) e2)
       | m' :: p' => if mn = m' then nsLookupMod e1 p' else nsLookupMod e2 (m' :: p')) := by
  obtain ⟨v2, m2⟩ := e2
  cases p with
  | nil => simp [Aux.nsLookupMod_nil]
  | cons m' p' =>
    simp only [nsLift, nsAppend, Aux.nsLookupMod_cons, List.nil_append, List.singleton_append,
      Aux.ALOOKUP_cons]
    by_cases h : mn = m' <;> simp [h]

/- HOL4: Theorem nsSub_nsAppend_lift:
   !R mn e1 e1' e2 e2'.
    nsSub (\id. R (Long mn id)) e1 e1' ∧
    nsSub R e2 e2'
    ⇒
    nsSub R (nsAppend (nsLift mn e1) e2) (nsAppend (nsLift mn e1') e2') -/
theorem nsSub_nsAppend_lift {α β γ δ : Type} :
    ∀ (R : «namespace».id α β → γ → δ → Prop) (mn : α) (e1 : «namespace» α β γ)
      (e1' : «namespace» α β δ) (e2 : «namespace» α β γ) (e2' : «namespace» α β δ),
      nsSub (fun id => R (Long mn id)) e1 e1' ∧ nsSub R e2 e2' →
        nsSub R (nsAppend (nsLift mn e1) e2) (nsAppend (nsLift mn e1') e2') := by
  rintro R mn e1 e1' e2 e2' ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  constructor
  · intro id x hx
    cases id with
    | Short n =>
      rw [(nsLookup_nsLift_append mn e1 e2 mn (Short n) n).1] at hx
      rw [(nsLookup_nsLift_append mn e1' e2' mn (Short n) n).1]
      exact h3 _ _ hx
    | Long m' i =>
      rw [(nsLookup_nsLift_append mn e1 e2 m' i (id_to_n i)).2] at hx
      rw [(nsLookup_nsLift_append mn e1' e2' m' i (id_to_n i)).2]
      by_cases hm : mn = m'
      · subst hm; rw [if_pos rfl] at hx ⊢; exact h1 _ _ hx
      · rw [if_neg hm] at hx ⊢; exact h3 _ _ hx
  · intro p hp
    rw [Aux.nsLookupMod_lift_append] at hp ⊢
    cases p with
    | nil => cases hp
    | cons m' p' =>
      simp only at hp ⊢
      by_cases hm : mn = m'
      · rw [if_pos hm] at hp ⊢; exact h2 _ hp
      · rw [if_neg hm] at hp ⊢; exact h4 _ hp

/- HOL4: Definition alist_rel_restr_def:
  (alist_rel_restr R l1 l2 [] ⇔ T) ∧
  (alist_rel_restr R l1 l2 (k1::keys) ⇔
    case ALOOKUP l1 k1 of
    | NONE => F
    | SOME v1 =>
      case ALOOKUP l2 k1 of
      | NONE => F
      | SOME v2 => R k1 v1 v2 ∧ alist_rel_restr R l1 l2 keys) -/
def alist_rel_restr {α β γ : Type} (R : α → β → γ → Prop) (l1 : List (α × β)) (l2 : List (α × γ)) :
    List α → Prop
  | [] => True
  | k1 :: keys =>
    match ALOOKUP l1 k1 with
    | none => False
    | some v1 =>
      match ALOOKUP l2 k1 with
      | none => False
      | some v2 => R k1 v1 v2 ∧ alist_rel_restr R l1 l2 keys

/- HOL4: Theorem alist_rel_restr_thm:
   !R e1 e2 keys.
    alist_rel_restr R e1 e2 keys ⇔
      !k. MEM k keys ⇒ ?v1 v2. ALOOKUP e1 k = SOME v1 ∧ ALOOKUP e2 k = SOME v2 ∧ R k v1 v2 -/
theorem alist_rel_restr_thm {α β γ : Type} :
    ∀ (R : α → β → γ → Prop) (e1 : List (α × β)) (e2 : List (α × γ)) (keys : List α),
      alist_rel_restr R e1 e2 keys ↔
        ∀ k, MEM k keys → ∃ v1 v2, ALOOKUP e1 k = some v1 ∧ ALOOKUP e2 k = some v2 ∧ R k v1 v2 := by
  intro R e1 e2 keys
  induction keys with
  | nil => simp [alist_rel_restr]
  | cons k ks ih =>
    simp only [alist_rel_restr, MEM, List.mem_cons]
    cases h1 : ALOOKUP e1 k with
    | none =>
      simp only [false_iff]
      intro h; obtain ⟨v1, v2, h3, _⟩ := h k (Or.inl rfl); rw [h1] at h3; cases h3
    | some v1 =>
      cases h2 : ALOOKUP e2 k with
      | none =>
        simp only [false_iff]
        intro h; obtain ⟨v1, v2, _, h3, _⟩ := h k (Or.inl rfl); rw [h2] at h3; cases h3
      | some v2 =>
        simp only
        rw [ih]
        constructor
        · rintro ⟨hr, h⟩ k' (rfl | hk')
          · exact ⟨v1, v2, h1, h2, hr⟩
          · exact h k' hk'
        · intro h
          refine ⟨?_, fun k' hk' => h k' (Or.inr hk')⟩
          obtain ⟨w1, w2, h3, h4, hr⟩ := h k (Or.inl rfl)
          rw [h1] at h3; rw [h2] at h4; cases h3; cases h4; exact hr

/- HOL4: Definition alistSub_def:
  alistSub R e1 e2 ⇔ alist_rel_restr R e1 e2 (MAP FST e1) -/
def alistSub {α β γ : Type} (R : α → β → γ → Prop) (e1 : List (α × β)) (e2 : List (α × γ)) : Prop :=
  alist_rel_restr R e1 e2 (MAP Prod.fst e1)

/- HOL4: Theorem alistSub_cong:
   !l1 l2 l1' l2' R R'.
    l1 = l1' ∧ l2 = l2' ∧ (!n x y. ALOOKUP l1' n = SOME x ∧ ALOOKUP l2' n = SOME y ⇒ R n x y = R' n x y) ⇒
    (alistSub R l1 l2 ⇔ alistSub R' l1' l2') -/
theorem alistSub_cong {α β γ : Type} :
    ∀ (l1 : List (α × β)) (l2 : List (α × γ)) (l1' : List (α × β)) (l2' : List (α × γ))
      (R R' : α → β → γ → Prop),
      l1 = l1' ∧ l2 = l2' ∧
          (∀ n x y, ALOOKUP l1' n = some x ∧ ALOOKUP l2' n = some y → (R n x y ↔ R' n x y)) →
        (alistSub R l1 l2 ↔ alistSub R' l1' l2') := by
  rintro l1 l2 l1' l2' R R' ⟨rfl, rfl, h⟩
  simp only [alistSub, alist_rel_restr_thm]
  constructor
  · intro H k hk
    obtain ⟨v1, v2, h1, h2, hr⟩ := H k hk
    exact ⟨v1, v2, h1, h2, (h _ _ _ ⟨h1, h2⟩).mp hr⟩
  · intro H k hk
    obtain ⟨v1, v2, h1, h2, hr⟩ := H k hk
    exact ⟨v1, v2, h1, h2, (h _ _ _ ⟨h1, h2⟩).mpr hr⟩

/- HOL4: Definition nsSub_compute_def:
  nsSub_compute path R (Bind e1V e1M) (Bind e2V e2M) ⇔
    alistSub (\k v1 v2. R (mk_id (REVERSE path) k) v1 v2) e1V e2V ∧
    alistSub (\k v1 v2. nsSub_compute (k::path) R v1 v2) e1M e2M
  Lean: HOL4 accepts this recursion with a congruence rule for alistSub (R is only applied to
  values found by ALOOKUP in e1M). Lean needs that information for termination, so the inner
  relation is guarded by `(k, v1) ∈ e1M`; the guard is always true where alistSub uses the
  relation, so the defining equation of HOL4 holds. -/
def nsSub_compute {m n v1 v2 : Type} (path : List m) (R : id m n → v1 → v2 → Prop) :
    «namespace» m n v1 → «namespace» m n v2 → Prop
  | .Bind e1V e1M, .Bind e2V e2M =>
    alistSub (fun k x1 x2 => R (mk_id (REVERSE path) k) x1 x2) e1V e2V ∧
    alistSub (fun k x1 x2 => if h : (k, x1) ∈ e1M then nsSub_compute (k :: path) R x1 x2 else False)
      e1M e2M
termination_by e1 => sizeOf e1
decreasing_by
  have := List.sizeOf_lt_of_mem h
  simp at this ⊢
  omega

/- HOL4: Theorem nsLookup_FOLDR_nsLift:
   !e p k. nsLookup (FOLDR nsLift e p) (mk_id p k) = nsLookup e (Short k) -/
theorem nsLookup_FOLDR_nsLift {α β γ : Type} :
    ∀ (e : «namespace» α β γ) (p : List α) (k : β),
      nsLookup (FOLDR nsLift e p) (mk_id p k) = nsLookup e (Short k) := by
  intro e p k
  induction p with
  | nil => rfl
  | cons a t ih =>
    simp only [FOLDR, List.foldr_cons, mk_id] at ih ⊢
    rw [nsLookup_nsLift]
    simp [ih]

/- HOL4: Theorem nsLookup_FOLDR_nsLift_some:
   !e p id v.
    nsLookup (FOLDR nsLift e p) id = SOME v ⇔
    (p = [] ∧ nsLookup e id = SOME v) ∨
    (p ≠ [] ∧ ?p2 n. id = mk_id (p++p2) n ∧ nsLookup e (mk_id p2 n) = SOME v) -/
theorem nsLookup_FOLDR_nsLift_some {α β γ : Type} :
    ∀ (e : «namespace» α β γ) (p : List α) (id : «namespace».id α β) (v : γ),
      nsLookup (FOLDR nsLift e p) id = some v ↔
        ((p = [] ∧ nsLookup e id = some v) ∨
          (p ≠ [] ∧ ∃ (p2 : List α) (n : β), id = mk_id (p ++ p2) n ∧ nsLookup e (mk_id p2 n) = some v)) := by
  intro e p
  induction p with
  | nil => intro id v; simp
  | cons a t ih =>
    intro id v
    simp only [FOLDR, List.foldr_cons] at ih ⊢
    rw [nsLookup_nsLift]
    cases id with
    | Short n =>
      simp only [reduceCtorEq, false_iff, List.cons_ne_nil, false_and, ne_eq, not_false_eq_true,
        true_and, false_or, List.cons_append, mk_id]
      rintro ⟨p2, n', h⟩; exact h
    | Long a' i =>
      have rhs : ((a :: t = [] ∧ nsLookup e (Long a' i) = some v) ∨
          (a :: t ≠ [] ∧ ∃ (p2 : List α) (n : β), Long a' i = mk_id (a :: t ++ p2) n ∧
            nsLookup e (mk_id p2 n) = some v)) ↔
          (a = a' ∧ ∃ (p2 : List α) (n : β), i = mk_id (t ++ p2) n ∧ nsLookup e (mk_id p2 n) = some v) := by
        simp only [List.cons_append, mk_id]
        constructor
        · rintro (⟨h, _⟩ | ⟨_, p2, n, h, h'⟩)
          · cases h
          · cases h; exact ⟨rfl, p2, n, rfl, h'⟩
        · rintro ⟨rfl, p2, n, rfl, h'⟩
          exact Or.inr ⟨List.cons_ne_nil _ _, p2, n, rfl, h'⟩
      rw [rhs]
      simp only
      by_cases ha : a = a'
      · subst ha
        rw [if_pos rfl, ih]
        by_cases ht : t = []
        · subst ht
          simp only [true_and, List.nil_append, ne_eq, not_true_eq_false, false_and, or_false]
          constructor
          · intro h
            obtain ⟨p2, n', hi⟩ := mk_id_surj i
            subst hi; exact ⟨p2, n', rfl, h⟩
          · rintro ⟨p2, n', rfl, h⟩; exact h
        · simp [ht]
      · rw [if_neg ha]
        simp [ha]

/- HOL4: Theorem nsLookupMod_FOLDR_nsLift_none:
   !e p1 p2. nsLookupMod (FOLDR nsLift e p1) p2 = NONE ⇔
    (IS_PREFIX p1 p2 ∨ IS_PREFIX p2 p1) ⇒
    ?p3. p2 = p1++p3 ∧ nsLookupMod e p3 = NONE
   (HOL4 parses ⇔ more loosely than ⇒: the right-hand side of ⇔ is the implication.) -/
theorem nsLookupMod_FOLDR_nsLift_none {α β γ : Type} :
    ∀ (e : «namespace» α β γ) (p1 p2 : List α),
      nsLookupMod (FOLDR nsLift e p1) p2 = none ↔
        ((IS_PREFIX p1 p2 ∨ IS_PREFIX p2 p1) →
          ∃ p3, p2 = p1 ++ p3 ∧ nsLookupMod e p3 = none) := by
  intro e p1
  induction p1 with
  | nil =>
    intro p2
    simp only [FOLDR, List.foldr_nil, IS_PREFIX, List.nil_append]
    constructor
    · intro h _; exact ⟨p2, rfl, h⟩
    · intro h
      obtain ⟨p3, rfl, h⟩ := h (Or.inr (by simp [isPREFIX]))
      exact h
  | cons a t ih =>
    intro p2
    simp only [FOLDR, List.foldr_cons] at ih ⊢
    rw [nsLookupMod_nsLift]
    cases p2 with
    | nil =>
      simp only [reduceCtorEq, false_iff, IS_PREFIX, List.cons_append]
      intro h
      obtain ⟨p3, h1, _⟩ := h (Or.inl (by simp [isPREFIX]))
      cases h1
    | cons b p2' =>
      simp only [IS_PREFIX, List.cons_append, isPREFIX, List.cons.injEq] at ih ⊢
      by_cases hab : a = b
      · subst hab
        simp only [if_true, true_and]
        rw [ih]
      · rw [if_neg hab]
        simp only [true_iff]
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact absurd h.symm hab
        · exact absurd h hab

/- HOL4: Theorem nsAll2_conj:
   !P Q e1 e2. nsAll2 (\id x y. P id x y ∧ Q id x y) e1 e2 ⇔ nsAll2 P e1 e2 ∧ nsAll2 Q e1 e2 -/
theorem nsAll2_conj {α β γ δ : Type} :
    ∀ (P Q : «namespace».id α β → γ → δ → Prop) (e1 : «namespace» α β γ) (e2 : «namespace» α β δ),
      nsAll2 (fun id x y => P id x y ∧ Q id x y) e1 e2 ↔ (nsAll2 P e1 e2 ∧ nsAll2 Q e1 e2) := by
  intro P Q e1 e2
  unfold nsAll2
  rw [nsSub_conj, nsSub_conj (fun x y z => P x z y) (fun x y z => Q x z y)]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; exact ⟨⟨a, c⟩, ⟨b, d⟩⟩
  · rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩; exact ⟨⟨a, b⟩, ⟨c, d⟩⟩

/- HOL4: Theorem nsAll2_nsLookup1:
   !R e1 e2 n v1.
    nsLookup e1 n = SOME v1 ∧
    nsAll2 R e1 e2
    ⇒
    ?v2. nsLookup e2 n = SOME v2 ∧ R n v1 v2 -/
theorem nsAll2_nsLookup1 {α β γ δ : Type} :
    ∀ (R : «namespace».id α β → γ → δ → Prop) (e1 : «namespace» α β γ) (e2 : «namespace» α β δ)
      (n : «namespace».id α β) (v1 : γ),
      nsLookup e1 n = some v1 ∧ nsAll2 R e1 e2 → ∃ v2, nsLookup e2 n = some v2 ∧ R n v1 v2 := by
  rintro R e1 e2 n v1 ⟨h1, h2⟩
  exact h2.1.1 _ _ h1

/- HOL4: Theorem nsAll2_nsLookup2:
   !R e1 e2 n v2.
    nsLookup e2 n = SOME v2 ∧
    nsAll2 R e1 e2
    ⇒
    ?v1. nsLookup e1 n = SOME v1 ∧ R n v1 v2 -/
theorem nsAll2_nsLookup2 {α β γ δ : Type} :
    ∀ (R : «namespace».id α β → γ → δ → Prop) (e1 : «namespace» α β γ) (e2 : «namespace» α β δ)
      (n : «namespace».id α β) (v2 : δ),
      nsLookup e2 n = some v2 ∧ nsAll2 R e1 e2 → ∃ v1, nsLookup e1 n = some v1 ∧ R n v1 v2 := by
  rintro R e1 e2 n v2 ⟨h1, h2⟩
  exact h2.2.1 _ _ h1

/- HOL4: Theorem nsAll2_nsLookup_none:
   !R e1 e2 n.
    nsAll2 R e1 e2
    ⇒
    (nsLookup e1 n = NONE ⇔ nsLookup e2 n = NONE) -/
theorem nsAll2_nsLookup_none {α β γ δ : Type} :
    ∀ (R : «namespace».id α β → γ → δ → Prop) (e1 : «namespace» α β γ) (e2 : «namespace» α β δ)
      (n : «namespace».id α β),
      nsAll2 R e1 e2 → (nsLookup e1 n = none ↔ nsLookup e2 n = none) := by
  intro R e1 e2 n h
  constructor
  · intro h1
    cases h2 : nsLookup e2 n with
    | none => rfl
    | some v2 =>
      obtain ⟨v1, h3, _⟩ := h.2.1 _ _ h2
      rw [h1] at h3; cases h3
  · intro h1
    cases h2 : nsLookup e1 n with
    | none => rfl
    | some v1 =>
      obtain ⟨v2, h3, _⟩ := h.1.1 _ _ h2
      rw [h1] at h3; cases h3

/- HOL4: Theorem nsAll2_nsBind:
   !R x v1 v2 e1 e2.
     R (Short x) v1 v2 ∧ nsAll2 R e1 e2 ⇒ nsAll2 R (nsBind x v1 e1) (nsBind x v2 e2) -/
theorem nsAll2_nsBind {α β γ δ : Type} :
    ∀ (R : «namespace».id α β → γ → δ → Prop) (x : β) (v1 : γ) (v2 : δ)
      (e1 : «namespace» α β γ) (e2 : «namespace» α β δ),
      R (Short x) v1 v2 ∧ nsAll2 R e1 e2 → nsAll2 R (nsBind x v1 e1) (nsBind x v2 e2) := by
  rintro R x v1 v2 e1 e2 ⟨hr, h1, h2⟩
  exact ⟨nsSub_nsBind _ _ _ _ _ _ ⟨hr, h1⟩, nsSub_nsBind _ _ _ _ _ _ ⟨hr, h2⟩⟩

/- HOL4: Theorem nsAll2_nsBindList:
   !R l1 l2 e1 e2.
     LIST_REL (\(x,y) (x',y'). x = x' ∧ R (Short x) y y') l1 l2 ∧ nsAll2 R e1 e2
     ⇒
     nsAll2 R (nsBindList l1 e1) (nsBindList l2 e2) -/
theorem nsAll2_nsBindList {α β γ δ : Type} :
    ∀ (R : «namespace».id α β → γ → δ → Prop) (l1 : List (β × γ)) (l2 : List (β × δ))
      (e1 : «namespace» α β γ) (e2 : «namespace» α β δ),
      LIST_REL (fun (x, y) (x', y') => x = x' ∧ R (Short x) y y') l1 l2 ∧ nsAll2 R e1 e2 →
        nsAll2 R (nsBindList l1 e1) (nsBindList l2 e2) := by
  intro R l1
  induction l1 with
  | nil =>
    intro l2 e1 e2
    cases l2 with
    | nil => rintro ⟨_, h⟩; exact h
    | cons _ _ => rintro ⟨h, _⟩; cases h
  | cons p t ih =>
    intro l2 e1 e2
    cases l2 with
    | nil => rintro ⟨h, _⟩; cases h
    | cons q t' =>
      obtain ⟨a, b⟩ := p
      obtain ⟨c, d⟩ := q
      rintro ⟨⟨⟨rfl, hr⟩, hl⟩, h⟩
      have := ih t' e1 e2 ⟨hl, h⟩
      simp only [nsBindList, FOLDR, List.foldr_cons] at this ⊢
      exact nsAll2_nsBind _ _ _ _ _ _ ⟨hr, this⟩

theorem Aux.nsSub_nsAppend_all2 {α β γ δ : Type} (R : «namespace».id α β → γ → δ → Prop)
    (e1 e1' : «namespace» α β γ) (e2 e2' : «namespace» α β δ) :
    nsAll2 R e1 e2 → nsAll2 R e1' e2' → nsSub R (nsAppend e1 e1') (nsAppend e2 e2') := by
  intro h1 h2
  constructor
  · intro id x hx
    rcases (nsLookup_nsAppend_some _ _ _ _).mp hx with hx1 | ⟨hn, hx2, hp⟩
    · obtain ⟨y, hy, hr⟩ := h1.1.1 _ _ hx1
      exact ⟨y, (nsLookup_nsAppend_some _ _ _ _).mpr (Or.inl hy), hr⟩
    · obtain ⟨y, hy, hr⟩ := h2.1.1 _ _ hx2
      refine ⟨y, (nsLookup_nsAppend_some _ _ _ _).mpr (Or.inr ⟨?_, hy, ?_⟩), hr⟩
      · exact (nsAll2_nsLookup_none _ _ _ _ h1).mp hn
      · intro p1 p2 hp'
        exact h1.2.2 _ (hp p1 p2 hp')
  · intro p hp
    rw [nsLookupMod_nsAppend_none] at hp ⊢
    obtain ⟨hp1, hp2 | ⟨p1, p2, e3, hne, heq, hl⟩⟩ := hp
    · exact ⟨h1.1.2 _ hp1, Or.inl (h2.1.2 _ hp2)⟩
    · refine ⟨h1.1.2 _ hp1, Or.inr ?_⟩
      cases h : nsLookupMod e1 p1 with
      | none => rw [h1.2.2 _ h] at hl; cases hl
      | some e4 => exact ⟨p1, p2, e4, hne, heq, h⟩

/- HOL4: Theorem nsAll2_nsAppend:
   !R e1 e1' e2 e2'.
    nsAll2 R e1 e2 ∧ nsAll2 R e1' e2' ⇒ nsAll2 R (nsAppend e1 e1') (nsAppend e2 e2') -/
theorem nsAll2_nsAppend {α β γ δ : Type} :
    ∀ (R : «namespace».id α β → γ → δ → Prop) (e1 e1' : «namespace» α β γ)
      (e2 e2' : «namespace» α β δ),
      nsAll2 R e1 e2 ∧ nsAll2 R e1' e2' → nsAll2 R (nsAppend e1 e1') (nsAppend e2 e2') := by
  rintro R e1 e1' e2 e2' ⟨h1, h2⟩
  exact ⟨Aux.nsSub_nsAppend_all2 _ _ _ _ _ h1 h2,
    Aux.nsSub_nsAppend_all2 _ _ _ _ _ (nsAll2_flip _ _ _ h1) (nsAll2_flip _ _ _ h2)⟩

/- HOL4: Theorem nsAll2_alist_to_ns:
   !R l1 l2. LIST_REL (\(x,y) (x',y'). x = x' ∧ R (Short x) y y') l1 l2 ⇒ nsAll2 R (alist_to_ns l1) (alist_to_ns l2) -/
theorem nsAll2_alist_to_ns {α β γ δ : Type} :
    ∀ (R : «namespace».id α β → γ → δ → Prop) (l1 : List (β × γ)) (l2 : List (β × δ)),
      LIST_REL (fun (x, y) (x', y') => x = x' ∧ R (Short x) y y') l1 l2 →
        nsAll2 R (alist_to_ns l1) (alist_to_ns l2) := by
  intro R l1 l2 h
  have e1 : (alist_to_ns l1 : «namespace» α β γ) = nsBindList l1 nsEmpty := by
    rw [← nsAppend_to_nsBindList]; exact ((nsAppend_nsEmpty _).1).symm
  have e2 : (alist_to_ns l2 : «namespace» α β δ) = nsBindList l2 nsEmpty := by
    rw [← nsAppend_to_nsBindList]; exact ((nsAppend_nsEmpty _).1).symm
  rw [e1, e2]
  exact nsAll2_nsBindList _ _ _ _ _ ⟨h, nsAll2_nsEmpty _⟩

theorem Aux.nsSub_nsLift_iff {α β γ δ : Type} (R : «namespace».id α β → γ → δ → Prop) (mn : α)
    (e1 : «namespace» α β γ) (e2 : «namespace» α β δ) :
    nsSub R (nsLift mn e1) (nsLift mn e2) ↔ nsSub (fun id => R (Long mn id)) e1 e2 := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro id x hx
      have := h1 (Long mn id) x (by rw [nsLookup_nsLift]; simp [hx])
      rw [nsLookup_nsLift] at this
      simpa using this
    · intro p hp
      have := h2 (mn :: p) (by rw [nsLookupMod_nsLift]; simp [hp])
      rw [nsLookupMod_nsLift] at this
      simpa using this
  · rintro ⟨h1, h2⟩
    constructor
    · intro id x hx
      rw [nsLookup_nsLift] at hx
      cases id with
      | Short a => cases hx
      | Long a i =>
        simp only at hx
        by_cases hm : mn = a
        · subst hm
          rw [if_pos rfl] at hx
          obtain ⟨y, hy, hr⟩ := h1 _ _ hx
          exact ⟨y, by rw [nsLookup_nsLift]; simp [hy], hr⟩
        · rw [if_neg hm] at hx; cases hx
    · intro p hp
      rw [nsLookupMod_nsLift] at hp ⊢
      cases p with
      | nil => cases hp
      | cons a p' =>
        simp only at hp ⊢
        by_cases hm : mn = a
        · rw [if_pos hm] at hp ⊢; exact h2 _ hp
        · rw [if_neg hm]

/- HOL4: Theorem nsAll2_nsLift[simp]:
   !R mn e1 e2. nsAll2 R (nsLift mn e1) (nsLift mn e2) ⇔ nsAll2 (\id. R (Long mn id)) e1 e2 -/
theorem nsAll2_nsLift {α β γ δ : Type} :
    ∀ (R : «namespace».id α β → γ → δ → Prop) (mn : α) (e1 : «namespace» α β γ)
      (e2 : «namespace» α β δ),
      nsAll2 R (nsLift mn e1) (nsLift mn e2) ↔ nsAll2 (fun id => R (Long mn id)) e1 e2 := by
  intro R mn e1 e2
  unfold nsAll2
  rw [Aux.nsSub_nsLift_iff, Aux.nsSub_nsLift_iff]

/- HOL4: Theorem nsMap_alist_to_ns[simp]:
   !f l. nsMap f (alist_to_ns l) = alist_to_ns (MAP (\(k,v). (k, f v)) l) -/
theorem nsMap_alist_to_ns {α β γ δ : Type} :
    ∀ (f : γ → δ) (l : List (β × γ)),
      nsMap f (alist_to_ns l : «namespace» α β γ) = alist_to_ns (MAP (fun (k, v) => (k, f v)) l) := by
  intro f l
  simp [alist_to_ns, nsMap, MAP]

theorem Aux.ns_induction {α β γ : Type} {P : «namespace» α β γ → Prop}
    (h : ∀ vs ms, (∀ p ∈ ms, P p.2) → P (Bind vs ms)) : ∀ e, P e
  | .Bind vs ms => h vs ms (fun p hp => Aux.ns_induction h p.2)
termination_by e => sizeOf e
decreasing_by hol_decr

/- HOL4: Theorem nsMap_compose:
   ∀g e f. nsMap f (nsMap g e) = nsMap (f o g) e -/
theorem nsMap_compose {α β γ δ ε : Type} :
    ∀ (g : γ → δ) (e : «namespace» α β γ) (f : δ → ε), nsMap f (nsMap g e) = nsMap (f ∘ g) e := by
  intro g e f
  induction e using Aux.ns_induction with
  | h vs ms ih =>
  simp only [nsMap, List.map_map, «namespace».Bind.injEq]
  refine ⟨?_, ?_⟩
  · apply List.map_congr_left; intro p _; rfl
  · apply List.map_congr_left; intro p hp; simp only [Function.comp_apply]; rw [ih p hp]

/- HOL4: Theorem nsMap_I[simp]:
   ∀ns. nsMap I ns = ns -/
theorem nsMap_I {α β γ : Type} :
    ∀ (ns : «namespace» α β γ), nsMap HOL.I ns = ns := by
  intro ns
  induction ns using Aux.ns_induction with
  | h vs ms ih =>
  simp only [nsMap, «namespace».Bind.injEq]
  refine ⟨?_, ?_⟩
  · exact (List.map_congr_left (g := _root_.id) (fun p _ => rfl)).trans (List.map_id vs)
  · exact (List.map_congr_left (g := _root_.id) (fun p hp => by simp only [ih p hp]; rfl)).trans
      (List.map_id ms)

/- HOL4: Theorem nsMap_nsAppend:
   !n1 n2 f. nsMap f (nsAppend n1 n2) = nsAppend (nsMap f n1) (nsMap f n2) -/
theorem nsMap_nsAppend {α β γ δ : Type} :
    ∀ (n1 n2 : «namespace» α β γ) (f : γ → δ),
      nsMap f (nsAppend n1 n2) = nsAppend (nsMap f n1) (nsMap f n2) := by
  intro n1 n2 f
  cases n1; cases n2; simp [nsMap, nsAppend]

/- HOL4: Theorem nsLookupMod_nsMap:
   !n x f. nsLookupMod (nsMap f n) x = OPTION_MAP (nsMap f) (nsLookupMod n x) -/
theorem nsLookupMod_nsMap {α β γ δ : Type} :
    ∀ (n : «namespace» α β γ) (x : List α) (f : γ → δ),
      nsLookupMod (nsMap f n) x = OPTION_MAP (nsMap f) (nsLookupMod n x) := by
  intro n x f
  induction x generalizing n with
  | nil => simp [Aux.nsLookupMod_nil, OPTION_MAP]
  | cons a t ih =>
    obtain ⟨vs, ms⟩ := n
    simp only [nsMap, Aux.nsLookupMod_cons]
    rw [Aux.ALOOKUP_map (nsMap f)]
    cases ALOOKUP ms a with
    | none => rfl
    | some e => simp only [OPTION_MAP]; exact ih e

/- HOL4: Theorem nsOpen_nsMap:
   nsOpen path (nsMap f env) = OPTION_MAP (nsMap f) (nsOpen path env) -/
theorem nsOpen_nsMap {α β γ δ : Type} (path : List α) (f : γ → δ) (env : «namespace» α β γ) :
    nsOpen path (nsMap f env) = OPTION_MAP (nsMap f) (nsOpen path env) := by
  cases path with
  | nil => simp [nsOpen_nil, OPTION_MAP]
  | cons a t => rw [nsOpen_cons, nsOpen_cons, nsLookupMod_nsMap]

/- HOL4: Theorem nsLookup_nsMap:
   !n x f. nsLookup (nsMap f n) x = OPTION_MAP f (nsLookup n x) -/
theorem nsLookup_nsMap {α β γ δ : Type} :
    ∀ (n : «namespace» α β γ) (x : «namespace».id α β) (f : γ → δ),
      nsLookup (nsMap f n) x = OPTION_MAP f (nsLookup n x) := by
  intro n x f
  induction x generalizing n with
  | Short a =>
    obtain ⟨vs, ms⟩ := n
    simp only [nsMap, Aux.nsLookup_Short]
    exact Aux.ALOOKUP_map f vs a
  | Long a i ih =>
    obtain ⟨vs, ms⟩ := n
    simp only [nsMap, Aux.nsLookup_Long]
    rw [Aux.ALOOKUP_map (nsMap f)]
    cases ALOOKUP ms a with
    | none => rfl
    | some e => simp only [OPTION_MAP]; exact ih e

/- HOL4: Theorem nsAll_nsMap:
   !f n P. nsAll P (nsMap f n) ⇔ nsAll (\x y. P x (f y)) n -/
theorem nsAll_nsMap {α β γ δ : Type} :
    ∀ (f : γ → δ) (n : «namespace» α β γ) (P : «namespace».id α β → δ → Prop),
      nsAll P (nsMap f n) ↔ nsAll (fun x y => P x (f y)) n := by
  intro f n P
  constructor
  · intro h id x hx
    apply h
    rw [nsLookup_nsMap, hx]; rfl
  · intro h id y hy
    rw [nsLookup_nsMap] at hy
    cases hx : nsLookup n id with
    | none => rw [hx] at hy; cases hy
    | some x => rw [hx] at hy; cases hy; exact h _ _ hx

/- HOL4: Theorem nsLift_nsMap:
   !f n mn. nsLift mn (nsMap f n) = nsMap f (nsLift mn n) -/
theorem nsLift_nsMap {α β γ δ : Type} :
    ∀ (f : γ → δ) (n : «namespace» α β γ) (mn : α), nsLift mn (nsMap f n) = nsMap f (nsLift mn n) := by
  intro f n mn
  simp [nsLift, nsMap]

/- HOL4: Theorem nsSub_nsMap:
   !R f n1 n2.
    nsSub R (nsMap f n1) (nsMap f n2) ⇔ nsSub (\id x y. R id (f x) (f y)) n1 n2 -/
theorem nsSub_nsMap {α β γ δ : Type} :
    ∀ (R : «namespace».id α β → δ → δ → Prop) (f : γ → δ) (n1 n2 : «namespace» α β γ),
      nsSub R (nsMap f n1) (nsMap f n2) ↔ nsSub (fun id x y => R id (f x) (f y)) n1 n2 := by
  intro R f n1 n2
  have hm : ∀ (n : «namespace» α β γ) p, nsLookupMod (nsMap f n) p = none ↔ nsLookupMod n p = none := by
    intro n p
    rw [nsLookupMod_nsMap]
    cases nsLookupMod n p <;> simp [OPTION_MAP]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun id x hx => ?_, fun p hp => (hm _ _).mp (h2 p ((hm _ _).mpr hp))⟩
    obtain ⟨y, hy, hr⟩ := h1 id (f x) (by rw [nsLookup_nsMap, hx]; rfl)
    rw [nsLookup_nsMap] at hy
    cases hz : nsLookup n2 id with
    | none => rw [hz] at hy; cases hy
    | some z => rw [hz] at hy; cases hy; exact ⟨z, rfl, hr⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun id x hx => ?_, fun p hp => (hm _ _).mpr (h2 p ((hm _ _).mp hp))⟩
    rw [nsLookup_nsMap] at hx
    cases hz : nsLookup n1 id with
    | none => rw [hz] at hx; cases hx
    | some z =>
      rw [hz] at hx; cases hx
      obtain ⟨y, hy, hr⟩ := h1 id z hz
      exact ⟨f y, by rw [nsLookup_nsMap, hy]; rfl, hr⟩

/- HOL4: Theorem nsLookup_nsDom:
   !x n. x ∈ nsDom n ⇔ ?v. nsLookup n x = SOME v -/
theorem nsLookup_nsDom {α β γ : Type} :
    ∀ (x : «namespace».id α β) (n : «namespace» α β γ), x ∈ nsDom n ↔ ∃ v, nsLookup n x = some v := by
  intro x n
  exact Iff.rfl

/- HOL4: Theorem nsDomMod_alist_to_ns[simp]:
   !l. nsDomMod (alist_to_ns l) = {[]} -/
theorem nsDomMod_alist_to_ns {α β γ : Type} :
    ∀ (l : List (β × γ)), nsDomMod (alist_to_ns l : «namespace» α β γ) = INSERT [] EMPTY := by
  intro l
  funext p
  cases p <;> simp [nsDomMod, INSERT, EMPTY, Aux.nsLookupMod_nil, nsLookupMod_alist_to_ns]

/- HOL4: Theorem lemma[local]:
  (?x. y = SOME x) ⇔ y ≠ NONE -/
theorem lemma {α : Type} (y : Option α) : (∃ x, y = some x) ↔ y ≠ none := by
  cases y <;> simp

theorem Aux.nsDom_nsAppend_char {α β γ : Type} (n1 n2 : «namespace» α β γ) (x : «namespace».id α β) :
    nsDom (nsAppend n1 n2) x ↔
      (nsDom n1 x ∨ (nsDom n2 x ∧
        ∀ (p1 p2 : List α), p1 ≠ [] ∧ id_to_mods x = p1 ++ p2 → ¬ nsDomMod n1 p1)) := by
  simp only [nsDom, nsDomMod]
  constructor
  · rintro ⟨y, hy⟩
    rcases (nsLookup_nsAppend_some _ _ _ _).mp hy with h | ⟨_, h, H⟩
    · exact Or.inl ⟨y, h⟩
    · refine Or.inr ⟨⟨y, h⟩, fun p1 p2 hp ⟨z, hz⟩ => ?_⟩
      rw [H p1 p2 hp] at hz; cases hz
  · rintro (⟨y, h⟩ | ⟨⟨y, h⟩, H⟩)
    · exact ⟨y, (nsLookup_nsAppend_some _ _ _ _).mpr (Or.inl h)⟩
    · cases h1 : nsLookup n1 x with
      | some z => exact ⟨z, (nsLookup_nsAppend_some _ _ _ _).mpr (Or.inl h1)⟩
      | none =>
        refine ⟨y, (nsLookup_nsAppend_some _ _ _ _).mpr (Or.inr ⟨h1, h, fun p1 p2 hp => ?_⟩)⟩
        cases h2 : nsLookupMod n1 p1 with
        | none => rfl
        | some z => exact absurd ⟨z, h2⟩ (H p1 p2 hp)

theorem Aux.nsDomMod_nsAppend_char {α β γ : Type} (n1 n2 : «namespace» α β γ) (p : List α) :
    nsDomMod (nsAppend n1 n2) p ↔
      (p = [] ∨ nsDomMod n1 p ∨ (nsDomMod n2 p ∧
        ∀ (p1 p2 : List α), p1 ≠ [] ∧ p = p1 ++ p2 → ¬ nsDomMod n1 p1)) := by
  simp only [nsDomMod]
  by_cases hp : p = []
  · subst hp; simp [Aux.nsLookupMod_nil]
  · simp only [hp, false_or]
    constructor
    · rintro ⟨y, hy⟩
      rw [nsLookupMod_nsAppend_some, if_neg hp] at hy
      rcases hy with h | ⟨h, H⟩
      · exact Or.inl ⟨y, h⟩
      · refine Or.inr ⟨⟨y, h⟩, fun p1 p2 hp' ⟨z, hz⟩ => ?_⟩
        rw [H p1 p2 hp'] at hz; cases hz
    · rintro (⟨y, h⟩ | ⟨⟨y, h⟩, H⟩)
      · exact ⟨y, by rw [nsLookupMod_nsAppend_some, if_neg hp]; exact Or.inl h⟩
      · refine ⟨y, ?_⟩
        rw [nsLookupMod_nsAppend_some, if_neg hp]
        refine Or.inr ⟨h, fun p1 p2 hp' => ?_⟩
        cases h2 : nsLookupMod n1 p1 with
        | none => rfl
        | some z => exact absurd ⟨z, h2⟩ (H p1 p2 hp')

/- HOL4: Theorem nsDom_nsAppend_equal:
   !n1 n2 n3 n4.
    nsDom n1 = nsDom n3 ∧
    nsDom n2 = nsDom n4 ∧
    nsDomMod n1 = nsDomMod n3 ∧
    nsDomMod n2 = nsDomMod n4
    ⇒
    nsDom (nsAppend n1 n2) = nsDom (nsAppend n3 n4) ∧
    nsDomMod (nsAppend n1 n2) = nsDomMod (nsAppend n3 n4) -/
theorem nsDom_nsAppend_equal {α β γ δ : Type} :
    ∀ (n1 n2 : «namespace» α β γ) (n3 n4 : «namespace» α β δ),
      nsDom n1 = nsDom n3 ∧ nsDom n2 = nsDom n4 ∧ nsDomMod n1 = nsDomMod n3 ∧
          nsDomMod n2 = nsDomMod n4 →
        nsDom (nsAppend n1 n2) = nsDom (nsAppend n3 n4) ∧
          nsDomMod (nsAppend n1 n2) = nsDomMod (nsAppend n3 n4) := by
  rintro n1 n2 n3 n4 ⟨h1, h2, h3, h4⟩
  constructor
  · funext x
    apply propext
    rw [Aux.nsDom_nsAppend_char, Aux.nsDom_nsAppend_char, h1, h2, h3]
  · funext p
    apply propext
    rw [Aux.nsDomMod_nsAppend_char, Aux.nsDomMod_nsAppend_char, h3, h4]

/- HOL4: Theorem nsDom_nsLift:
   !mn n. nsDom (nsLift mn n) = IMAGE (Long mn) (nsDom n) -/
theorem nsDom_nsLift {α β γ : Type} :
    ∀ (mn : α) (n : «namespace» α β γ), nsDom (nsLift mn n) = IMAGE (Long mn) (nsDom n) := by
  intro mn n
  funext id
  apply propext
  simp only [nsDom, IMAGE]
  rw [show (∃ y, nsLookup (nsLift mn n) id = some y) ↔ _ from
    exists_congr (fun y => by rw [nsLookup_nsLift])]
  cases id with
  | Short a => simp
  | Long a i =>
    simp only
    by_cases h : mn = a
    · subst h; simp
    · rw [if_neg h]
      constructor
      · rintro ⟨y, hy⟩; cases hy
      · rintro ⟨x, hx, _⟩; cases hx; exact (h rfl).elim

/- HOL4: Theorem nsDomMod_nsLift:
   !mn n. nsDomMod (nsLift mn n) = [] INSERT IMAGE (CONS mn) (nsDomMod n) -/
theorem nsDomMod_nsLift {α β γ : Type} :
    ∀ (mn : α) (n : «namespace» α β γ),
      nsDomMod (nsLift mn n) = INSERT [] (IMAGE (List.cons mn) (nsDomMod n)) := by
  intro mn n
  funext p
  apply propext
  simp only [nsDomMod, IMAGE, INSERT]
  rw [show (∃ y, nsLookupMod (nsLift mn n) p = some y) ↔ _ from
    exists_congr (fun y => by rw [nsLookupMod_nsLift])]
  cases p with
  | nil => simp
  | cons a t =>
    simp only
    by_cases h : mn = a
    · subst h; simp
    · rw [if_neg h]
      constructor
      · rintro ⟨y, hy⟩; cases hy
      · rintro (hx | ⟨x, hx, _⟩)
        · cases hx
        · cases hx; exact (h rfl).elim

/- HOL4: Theorem nsDom_nsAppend_flat:
   !n1 n2.nsDomMod n1 = {[]} ⇒ nsDom (nsAppend n1 n2) = nsDom n1 ∪ nsDom n2 -/
theorem nsDom_nsAppend_flat {α β γ : Type} :
    ∀ (n1 n2 : «namespace» α β γ),
      nsDomMod n1 = INSERT [] EMPTY → nsDom (nsAppend n1 n2) = UNION (nsDom n1) (nsDom n2) := by
  intro n1 n2 h
  funext x
  apply propext
  rw [Aux.nsDom_nsAppend_char, h]
  simp only [UNION, INSERT, EMPTY, or_false]
  constructor
  · rintro (h1 | ⟨h1, _⟩)
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (h1 | h1)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, fun p1 p2 hp => hp.1⟩

/- HOL4: Theorem nsDomMod_nsAppend_flat:
   !n1 n2.nsDomMod n1 = {[]} ⇒ nsDomMod (nsAppend n1 n2) = nsDomMod n2 -/
theorem nsDomMod_nsAppend_flat {α β γ : Type} :
    ∀ (n1 n2 : «namespace» α β γ),
      nsDomMod n1 = INSERT [] EMPTY → nsDomMod (nsAppend n1 n2) = nsDomMod n2 := by
  intro n1 n2 h
  funext p
  apply propext
  rw [Aux.nsDomMod_nsAppend_char, h]
  simp only [INSERT, EMPTY, or_false]
  constructor
  · rintro (h1 | h1 | ⟨h1, _⟩)
    · subst h1; exact ⟨n2, Aux.nsLookupMod_nil _⟩
    · subst h1; exact ⟨n2, Aux.nsLookupMod_nil _⟩
    · exact h1
  · intro h1
    exact Or.inr (Or.inr ⟨h1, fun p1 p2 hp => hp.1⟩)

/- HOL4: Theorem nsBindList_clauses:
  nsBindList [] env = env ∧
  nsBindList ((name,value)::bindings) env = nsBind name value (nsBindList bindings env) -/
theorem nsBindList_clauses {α β γ : Type} (env : «namespace» α β γ) (name : β) (value : γ)
    (bindings : List (β × γ)) :
    nsBindList [] env = env ∧
      nsBindList ((name, value) :: bindings) env = nsBind name value (nsBindList bindings env) := by
  simp [nsBindList]

/- HOL4: Theorem nsBindList_append:
  nsBindList (bindings ++ locals) env =
  nsBindList bindings (nsBindList locals env) -/
theorem nsBindList_append {α β γ : Type} (bindings locals : List (β × γ)) (env : «namespace» α β γ) :
    nsBindList (bindings ++ locals) env = nsBindList bindings (nsBindList locals env) := by
  simp [nsBindList, List.foldr_append]

/- HOL4: Theorem nsBindList_short_lookup:
  ∀bindings name env.
    nsLookup (nsBindList bindings env) (Short name) =
    case ALOOKUP bindings name of NONE => nsLookup env (Short name)
                               | SOME v => SOME v -/
theorem nsBindList_short_lookup {α β γ : Type} :
    ∀ (bindings : List (β × γ)) (name : β) (env : «namespace» α β γ),
      nsLookup (nsBindList bindings env) (Short name) =
        (match ALOOKUP bindings name with
         | none => nsLookup env (Short name)
         | some v => some v) := by
  intro bindings name env
  induction bindings with
  | nil => simp [nsBindList, ALOOKUP]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    rw [(nsBindList_clauses env a b t).2, Aux.nsLookup_nsBind_eq, Aux.ALOOKUP_cons]
    by_cases h : a = name
    · subst h; simp
    · have : (Short name : «namespace».id α β) ≠ Short a := fun h' => h (by cases h'; rfl)
      rw [if_neg this, if_neg h, ih]

/- HOL4: Theorem nsBindList_long_lookup:
  ∀bindings env m name.
    nsLookup (nsBindList bindings env) (Long m name) =
    nsLookup env (Long m name) -/
theorem nsBindList_long_lookup {α β γ : Type} :
    ∀ (bindings : List (β × γ)) (env : «namespace» α β γ) (m : α) (name : «namespace».id α β),
      nsLookup (nsBindList bindings env) (Long m name) = nsLookup env (Long m name) := by
  intro bindings env m name
  induction bindings with
  | nil => simp [nsBindList]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    rw [(nsBindList_clauses env a b t).2, Aux.nsLookup_nsBind_eq, if_neg (by simp), ih]

/- HOL4: Theorem nsBindList_global_bind_commute_lookup:
  ALOOKUP locals fresh = NONE ⇒
  nsLookup (nsBindList locals (nsBind fresh value globals)) id =
    nsLookup (nsBind fresh value (nsBindList locals globals)) id -/
theorem nsBindList_global_bind_commute_lookup {α β γ : Type} (locals : List (β × γ)) (fresh : β)
    (value : γ) (globals : «namespace» α β γ) (id : «namespace».id α β) :
    ALOOKUP locals fresh = none →
      nsLookup (nsBindList locals (nsBind fresh value globals)) id =
        nsLookup (nsBind fresh value (nsBindList locals globals)) id := by
  intro h
  cases id with
  | Short n =>
    rw [nsBindList_short_lookup, Aux.nsLookup_nsBind_eq, Aux.nsLookup_nsBind_eq,
      nsBindList_short_lookup]
    by_cases hn : n = fresh
    · subst hn; simp [h]
    · have : (Short n : «namespace».id α β) ≠ Short fresh := fun h' => hn (by cases h'; rfl)
      rw [if_neg this, if_neg this]
  | Long m i =>
    rw [nsBindList_long_lookup, Aux.nsLookup_nsBind_eq, Aux.nsLookup_nsBind_eq,
      nsBindList_long_lookup]

/- HOL4: Theorem nsBindList_LIST_REL_lookup:
  ∀bindings bindings' env env' id.
    LIST_REL (λ(x,v) (y,w). x = y ∧ R v w) bindings bindings' ∧
    OPTREL R (nsLookup env id) (nsLookup env' id) ⇒
    OPTREL R (nsLookup (nsBindList bindings env) id)
             (nsLookup (nsBindList bindings' env') id) -/
theorem nsBindList_LIST_REL_lookup {α β γ δ : Type} (R : γ → δ → Prop) :
    ∀ (bindings : List (β × γ)) (bindings' : List (β × δ)) (env : «namespace» α β γ)
      (env' : «namespace» α β δ) (id : «namespace».id α β),
      LIST_REL (fun (x, v) (y, w) => x = y ∧ R v w) bindings bindings' ∧
          OPTREL R (nsLookup env id) (nsLookup env' id) →
        OPTREL R (nsLookup (nsBindList bindings env) id) (nsLookup (nsBindList bindings' env') id) := by
  intro bindings
  induction bindings with
  | nil =>
    intro bindings' env env' id
    cases bindings' with
    | nil => rintro ⟨_, h⟩; exact h
    | cons _ _ => rintro ⟨h, _⟩; cases h
  | cons p t ih =>
    intro bindings' env env' id
    cases bindings' with
    | nil => rintro ⟨h, _⟩; cases h
    | cons q t' =>
      obtain ⟨a, b⟩ := p
      obtain ⟨c, d⟩ := q
      rintro ⟨⟨⟨rfl, hr⟩, hl⟩, h⟩
      rw [(nsBindList_clauses env a b t).2, (nsBindList_clauses env' a d t').2,
        Aux.nsLookup_nsBind_eq, Aux.nsLookup_nsBind_eq]
      by_cases hi : id = Short a
      · rw [if_pos hi, if_pos hi]; exact hr
      · rw [if_neg hi, if_neg hi]; exact ih t' env env' id ⟨hl, h⟩

/- HOL4: Theorem ALOOKUP_LIST_REL_OPTREL:
  LIST_REL (λ(x,v) (y,w). x = y ∧ R v w) bindings bindings' ⇒
  OPTREL R (ALOOKUP bindings name) (ALOOKUP bindings' name) -/
theorem ALOOKUP_LIST_REL_OPTREL {α β γ : Type} (R : β → γ → Prop) (bindings : List (α × β))
    (bindings' : List (α × γ)) (name : α) :
    LIST_REL (fun (x, v) (y, w) => x = y ∧ R v w) bindings bindings' →
      OPTREL R (ALOOKUP bindings name) (ALOOKUP bindings' name) := by
  induction bindings generalizing bindings' with
  | nil =>
    cases bindings' with
    | nil => intro _; simp [ALOOKUP, OPTREL]
    | cons _ _ => intro h; cases h
  | cons p t ih =>
    cases bindings' with
    | nil => intro h; cases h
    | cons q t' =>
      obtain ⟨a, b⟩ := p
      obtain ⟨c, d⟩ := q
      rintro ⟨⟨rfl, hr⟩, hl⟩
      rw [Aux.ALOOKUP_cons, Aux.ALOOKUP_cons]
      by_cases h : a = name
      · rw [if_pos h, if_pos h]; exact hr
      · rw [if_neg h, if_neg h]; exact ih t' hl

/- HOL4: Theorem namespace_lookup_self_rel:
  EVERY (λentry. R (SND entry) (SND entry)) bindings ∧
  EVERY (λentry. ∀id.
    OPTREL R (nsLookup (SND entry) id) (nsLookup (SND entry) id)) modules ⇒
  ∀id. OPTREL R (nsLookup (Bind bindings modules) id)
    (nsLookup (Bind bindings modules) id) -/
theorem namespace_lookup_self_rel {α β γ : Type} (R : γ → γ → Prop) (bindings : List (β × γ))
    (modules : List (α × «namespace» α β γ)) :
    EVERY (fun entry => R entry.2 entry.2) bindings ∧
        EVERY (fun entry => ∀ (id : «namespace».id α β),
          OPTREL R (nsLookup entry.2 id) (nsLookup entry.2 id)) modules →
      ∀ (id : «namespace».id α β),
        OPTREL R (nsLookup (Bind bindings modules) id) (nsLookup (Bind bindings modules) id) := by
  rintro ⟨h1, h2⟩ id
  have hev : ∀ {X : Type} (P : X → Prop) (l : List X), EVERY P l → ∀ x ∈ l, P x := by
    intro X P l
    induction l with
    | nil => intro _ x hx; cases hx
    | cons y t ih =>
      rintro ⟨hy, ht⟩ x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hy
      · exact ih ht x hx
  cases id with
  | Short n =>
    rw [Aux.nsLookup_Short]
    cases h : ALOOKUP bindings n with
    | none => simp [OPTREL]
    | some v => exact hev _ _ h1 _ (Aux.ALOOKUP_mem _ _ _ h)
  | Long mn i =>
    rw [Aux.nsLookup_Long]
    cases h : ALOOKUP modules mn with
    | none => simp [OPTREL]
    | some e => exact hev _ _ h2 _ (Aux.ALOOKUP_mem _ _ _ h) i

/- HOL4: Theorem nsLookup_namespaceSET3:
  ∀ns id v. nsLookup ns id = SOME v ⇒ v ∈ namespaceSET3 ns -/
theorem nsLookup_namespaceSET3 {α β γ : Type} :
    ∀ (ns : «namespace» α β γ) (id : «namespace».id α β) (v : γ),
      nsLookup ns id = some v → v ∈ namespaceSET3 ns := by
  intro ns id v
  induction id generalizing ns with
  | Short n =>
    obtain ⟨vs, ms⟩ := ns
    intro h
    rw [Aux.nsLookup_Short] at h
    have hm := Aux.ALOOKUP_mem _ _ _ h
    show namespaceSET3 (Bind vs ms) v
    rw [namespaceSET3]
    exact Or.inl ⟨setSND (n, v), ⟨(n, v), rfl, hm⟩, Or.inl rfl⟩
  | Long mn i ih =>
    obtain ⟨vs, ms⟩ := ns
    intro h
    rw [Aux.nsLookup_Long] at h
    cases h' : ALOOKUP ms mn with
    | none => rw [h'] at h; cases h
    | some e =>
      rw [h'] at h
      have hm := Aux.ALOOKUP_mem _ _ _ h'
      show namespaceSET3 (Bind vs ms) v
      rw [namespaceSET3]
      exact Or.inr ⟨(mn, e), hm, ih e h⟩

end namespaceProps

end
