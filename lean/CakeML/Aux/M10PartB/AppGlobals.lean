import CakeML.Aux.M10PartB.EvalSteps

/-! What `do_app` does to the globals, and that it keeps values free of `SetGlobal`. -/

open Classical
noncomputable section
namespace Aux.M10PartB
open HOL closLang closSem closProps backend_common
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open misc (lookup_vars shift_seq)
set_option maxHeartbeats 4000000

variable {κ κ' φ : Type}

theorem fmap_ext {α β : Type} {f g : fmap α β} (h : ∀ n, FLOOKUP f n = FLOOKUP g n) : f = g := by
  rcases f with ⟨f, hf⟩
  rcases g with ⟨g, hg⟩
  have he : f = g := funext h
  subst he
  rfl

theorem app_globals {op : closLang.op} {vs : List v} {s t : state κ φ} {x : v}
    (h : do_app op vs s = Rval (x, t)) :
    t.compile_oracle = s.compile_oracle ∧ t.code = s.code ∧
    (t.globals = s.globals ∨
     (∃ n y, op = GlobOp (SetGlobal n) ∧ vs = [y] ∧ get_global n s.globals = some none ∧
       t.globals = LUPDATE (some y) n s.globals) ∨
     (op = GlobOp AllocGlobal ∧ ∃ i, t.globals = s.globals ++ REPLICATE i none)) := by
  unfold do_app at h
  dsimp only at h
  split at h
  all_goals
    repeat' first
      | contradiction
      | (cases h; exact ⟨rfl, rfl, Or.inl rfl⟩)
      | (cases h; exact ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, _, rfl⟩)⟩)
      | (cases h; exact ⟨rfl, rfl, Or.inr (Or.inl ⟨_, _, rfl, rfl, by assumption, rfl⟩)⟩)
      | split at h

theorem global_get {α : Type} [Nonempty α] (k : Nat) (g : List α) : get_global k g = g[k]? := by
  unfold get_global
  split
  · rename_i h
    rw [_root_.Aux.EL_eq _ _ h, List.getElem?_eq_getElem h]
  · rename_i h
    exact (List.getElem?_eq_none (Nat.le_of_not_lt h)).symm

theorem global_set {α : Type} {k n : Nat} {x y : α} {g : List (Option α)}
    (h : get_global k (LUPDATE (some x) n g) = some (some y)) :
    (k = n ∧ y = x) ∨ (k ≠ n ∧ get_global k g = some (some y)) := by
  rw [global_get, _root_.Aux.LUPDATE_eq, List.getElem?_set] at h
  split at h
  · rename_i he
    split at h
    · cases h; exact Or.inl ⟨he.symm, rfl⟩
    · cases h
  · rename_i he
    exact Or.inr ⟨fun hh => he hh.symm, by rw [global_get]; exact h⟩

theorem global_alloc {α : Type} {k i : Nat} {y : α} {g : List (Option α)}
    (h : get_global k (g ++ REPLICATE i none) = some (some y)) : get_global k g = some (some y) := by
  rw [global_get, _root_.Aux.REPLICATE_eq, List.getElem?_append] at h
  rw [global_get]
  split at h
  · exact h
  · rw [List.getElem?_replicate] at h
    split at h <;> cases h

/-- Equal and free of `SetGlobal`, as a value relation. -/
def eqFree (x y : v) : Prop := x = y ∧ vsgc_free x

theorem eqFree_list (xs ys : List v) : LIST_REL eqFree xs ys ↔ xs = ys ∧ EVERY vsgc_free xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [LIST_REL, EVERY]
  | cons x xs ih =>
    cases ys with
    | nil => simp [LIST_REL]
    | cons y ys =>
      simp only [LIST_REL, ih, eqFree, EVERY, List.cons.injEq]
      constructor
      · rintro ⟨⟨rfl, h1⟩, rfl, h2⟩; exact ⟨⟨rfl, rfl⟩, h1, h2⟩
      · rintro ⟨⟨rfl, rfl⟩, h1, h2⟩; exact ⟨⟨rfl, h1⟩, rfl, h2⟩

theorem eqFree_simple : simple_val_rel eqFree := by
  have d := vsgc_free_def
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x n; exact ⟨fun h => h.1, by rintro rfl; exact ⟨rfl, d.2.2.2.1 _⟩⟩
  · intro x p n
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨p, rfl, (eqFree_list _ _).mpr ⟨rfl, (d.2.2.1 n p).mp h⟩⟩
    · rintro ⟨xs, rfl, h⟩
      obtain ⟨rfl, h2⟩ := (eqFree_list _ _).mp h
      exact ⟨rfl, (d.2.2.1 n xs).mpr h2⟩
  · intro x n; exact ⟨fun h => h.1, by rintro rfl; exact ⟨rfl, d.2.2.2.2.1 _⟩⟩
  · intro x n; exact ⟨fun h => h.1, by rintro rfl; exact ⟨rfl, d.2.2.2.2.2.1 _⟩⟩
  · intro x p b; exact ⟨fun h => h.1, by rintro rfl; exact ⟨rfl, d.2.2.2.2.2.2 _ _⟩⟩
  · intro _ _ _ _ _ x h; rw [h.1]; trivial
  · intro _ _ _ _ _ x h; rw [h.1]; trivial

def eqState (s t : state κ φ) : Prop := s = t ∧ ssgc_free s

theorem eqFree_globals (xs ys : List (Option v)) :
    LIST_REL (OPTREL eqFree) xs ys ↔ xs = ys ∧ ∀ x, some x ∈ xs → vsgc_free x := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => simp [LIST_REL]
    | cons y ys =>
      simp only [LIST_REL, ih, List.cons.injEq, List.mem_cons]
      cases x <;> cases y <;> simp [OPTREL, eqFree, or_imp, forall_and, and_assoc, and_left_comm]

theorem eqFree_ref (x y : ref v) : closProps.ref_rel eqFree x y ↔
    x = y ∧ (∀ vl, x = .ValueArray vl → EVERY vsgc_free vl) ∧ ∀ m w, x = .Thunk m w → vsgc_free w := by
  cases x <;> cases y <;> simp [closProps.ref_rel, eqFree_list, eqFree, and_assoc]

theorem eqState_simple : simple_state_rel eqFree (eqState (κ := κ) (φ := φ)) := by
  apply simple_state_from_fields
  · rintro s t ⟨rfl, hs⟩
    apply (related_fmap_iff _ _ _).mpr
    intro n
    cases h : FLOOKUP s.refs n with
    | none => trivial
    | some r =>
      apply (eqFree_ref r r).mpr
      refine ⟨rfl, ?_, ?_⟩
      · rintro vl rfl; exact hs.2.1 n vl h
      · rintro m w rfl; exact hs.2.2.1 n m w h
  · rintro s t ⟨rfl, hs⟩; rfl
  · rintro s t ⟨rfl, hs⟩; exact (eqFree_globals _ _).mpr ⟨rfl, hs.2.2.2.1⟩
  · rintro f s t ⟨rfl, hs⟩; exact ⟨rfl, hs⟩
  · rintro s t rs rt ⟨rfl, hs⟩ hr
    have hr := (related_fmap_iff _ _ _).mp hr
    have he : rs = rt := by
      apply fmap_ext
      intro n
      have hn := hr n
      cases h1 : FLOOKUP rs n <;> cases h2 : FLOOKUP rt n <;> rw [h1, h2] at hn
      · exact False.elim hn
      · exact False.elim hn
      · rw [((eqFree_ref _ _).mp hn).1]
    subst he
    refine ⟨rfl, hs.1, ?_, ?_, hs.2.2.2.1, hs.2.2.2.2⟩
    · intro n vl h
      have hn := hr n
      rw [h] at hn
      exact ((eqFree_ref (.ValueArray vl) (.ValueArray vl)).mp hn).2.1 vl rfl
    · intro n m w h
      have hn := hr n
      rw [h] at hn
      exact ((eqFree_ref (.Thunk m w) (.Thunk m w)).mp hn).2.2 m w rfl
  · rintro s t xs ys ⟨rfl, hs⟩ hr
    obtain ⟨rfl, hx⟩ := (eqFree_globals _ _).mp hr
    exact ⟨rfl, hs.1, hs.2.1, hs.2.2.1, hx, hs.2.2.2.2⟩
  · rintro s t ⟨rfl, hs⟩; rfl
  · rintro s t pe ⟨rfl, hs⟩; exact ⟨rfl, hs⟩

theorem app_sgc_free {op : closLang.op} {vs : List v} {s t : state κ φ} {x : v}
    (h : do_app op vs s = Rval (x, t)) (hv : EVERY vsgc_free vs) (hs : ssgc_free s) :
    vsgc_free x ∧ ssgc_free t := by
  have hh := simple_val_rel_do_app (opp := op) (s := s) (t := s) (xs := vs) (ys := vs)
    ⟨eqFree_simple, eqState_simple⟩ ⟨⟨rfl, hs⟩, (eqFree_list _ _).mpr ⟨rfl, hv⟩⟩
  rw [h] at hh
  obtain ⟨y, t1, h1, h2, _⟩ := hh
  exact ⟨h1.2, h2.2⟩

theorem app_no_raise {op : closLang.op} {vs : List v} {s : state κ φ} {x : v} :
    do_app op vs s ≠ Rerr (Rraise x) := by
  intro h
  have ht := _root_.Aux.M9PartB.appFacts op vs s
  rw [h] at ht
  rcases ht with h | ⟨_, _, h, _⟩ <;> cases h

/-! ### Values that are free of `SetGlobal` in closures and environments -/

theorem closEnv_every {P : v → Prop} {w : Option (List Nat)} {env e : List v}
    (h : closEnv w env = some e) (hp : EVERY P env) : EVERY P e := by
  cases w with
  | none => cases h; exact hp
  | some vs =>
    simp only [closEnv] at h
    induction vs generalizing e with
    | nil => cases h; trivial
    | cons i vs ih =>
      simp only [lookup_vars] at h
      split at h
      · rename_i hi
        split at h
        · cases h
          rename_i ws hw
          refine ⟨?_, ih hw⟩
          apply (_root_.Aux.EVERY_iff _ _).mp hp
          rw [_root_.Aux.EL_eq _ _ hi]
          exact List.getElem_mem hi
        · cases h
      · cases h

theorem every_append_iff {α : Type} (P : α → Prop) (xs ys : List α) :
    EVERY P (xs ++ ys) ↔ EVERY P xs ∧ EVERY P ys := by
  simp only [_root_.Aux.EVERY_iff, List.mem_append, or_imp, forall_and]

theorem every_reverse {α : Type} (P : α → Prop) (xs : List α) : EVERY P (REVERSE xs) ↔ EVERY P xs := by
  simp only [_root_.Aux.EVERY_iff, REVERSE, List.mem_reverse]

theorem every_last {α : Type} [Nonempty α] {P : α → Prop} {xs : List α} (h : EVERY P xs) (hn : xs ≠ []) :
    P (LAST xs) := by
  rw [_root_.Aux.LAST_eq _ hn]
  exact (_root_.Aux.EVERY_iff _ _).mp h _ (List.getLast_mem hn)

theorem every_head {P : v → Prop} {x : exp} {env : List v} {s t : state κ φ} {vs : List v}
    (he : evaluate ([x], env, s) = (Rval vs, t)) (h : EVERY P vs) : P (HD vs) := by
  obtain ⟨w, rfl⟩ := ev_single he
  exact h.1

theorem partial_sgc_free {m : Nat} {l : Option Nat} {f c : v} {args : List v}
    (hd : dest_closure m l f args = some (Partial_app c)) (hf : vsgc_free f) (ha : EVERY vsgc_free args) :
    vsgc_free c := by
  cases f <;> simp only [dest_closure] at hd <;> try (simp at hd; done)
  · rename_i p xs es ar e
    obtain ⟨he, hx, hs⟩ := (vsgc_free_def.1 ar p e es xs).mp hf
    split at hd <;> try (simp at hd; done)
    split at hd <;> try (simp at hd; done)
    simp only [Option.some.injEq, app_kind.Partial_app.injEq] at hd
    rw [← hd]
    exact (vsgc_free_def.1 ar p e es _).mpr ⟨he, (every_append_iff _ _ _).mpr ⟨ha, hx⟩, hs⟩
  · rename_i p xs es fs i
    obtain ⟨he, hx, hs⟩ := (vsgc_free_def.2.1 i p fs es xs).mp hf
    split at hd <;> try (simp at hd; done)
    split at hd <;> try (simp at hd; done)
    simp only [Option.some.injEq, app_kind.Partial_app.injEq] at hd
    rw [← hd]
    exact (vsgc_free_def.2.1 i p fs es _).mpr ⟨he, (every_append_iff _ _ _).mpr ⟨ha, hx⟩, hs⟩

theorem thunk_shape {vs : List v} {refs : fmap Nat (ref v)} {m : ast.thunk_mode} {w : v}
    (h : dest_thunk vs refs = IsThunk m w) :
    ∃ b p, vs = [RefPtr b p] ∧ FLOOKUP refs p = some (.Thunk m w) := by
  unfold dest_thunk at h
  split at h
  · rename_i b p
    split at h
    · cases h
    · rename_i hf
      split at h <;> cases h
      exact ⟨b, p, rfl, hf⟩
    · rename_i hf
      split at h <;> cases h
      exact ⟨b, p, rfl, hf⟩
    · cases h
  · cases h

theorem find_code_shape {d : Nat} {vs args : List v} {code : fmap Nat (Nat × exp × metadata)} {e : exp}
    (h : find_code d vs code = some (args, e)) : args = vs ∧ ∃ n md, FLOOKUP code d = some (n, e, md) := by
  unfold find_code at h
  split at h
  · cases h
  · rename_i hf
    split at h <;> cases h
    exact ⟨rfl, _, _, hf⟩

end Aux.M10PartB
