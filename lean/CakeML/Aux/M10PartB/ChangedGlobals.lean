import CakeML.Aux.M10PartB.AppGlobals
import CakeML.Prelude.BagExtra

/-! Evaluation changes only the globals that the program and the installed programs assign. -/

open Classical
noncomputable section
namespace Aux.M10PartB
open HOL closLang closSem closProps backend_common
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open misc (lookup_vars shift_seq)
set_option maxHeartbeats 4000000

variable {κ φ : Type}

def gmapped {α : Type} (g : List (Option α)) : set Nat := fun i => ∃ x, get_global i g = some (some x)

def gext {α : Type} (x : List (Option α)) (ms : set Nat) (y : List (Option α)) : Prop :=
  SUBSET (gmapped y) (UNION (gmapped x) ms) ∧
  ∀ k a, get_global k y = some (some a) ∧ k ∉ ms → get_global k x = some (some a)

def firstExps {α β γ : Type} (co : Nat → α × β × γ) (n : Nat) := GENLIST (fun i => (co i).2.1) n

def progSet {α β : Type} (co : Nat → α × List exp × β) (n : Nat) : set Nat :=
  SET_OF_BAG (elist_globals (FLAT (firstExps co n)))

theorem progSet_iff {α β : Type} (co : Nat → α × List exp × β) (n i : Nat) :
    progSet co n i ↔ ∃ k, k < n ∧ 1 ≤ elist_globals (co k).2.1 i := by
  change 1 ≤ elist_globals (FLAT (firstExps co n)) i ↔ _
  rw [_root_.Aux.FLAT_eq]
  induction n with
  | zero => simp [firstExps, GENLIST, elist_globals, EMPTY_BAG]
  | succ n ih =>
    simp only [firstExps, GENLIST, _root_.Aux.SNOC_eq, List.flatten_append, elist_globals_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, BAG_UNION] at ih ⊢
    constructor
    · intro h
      by_cases hn : 1 ≤ elist_globals (co n).2.1 i
      · exact ⟨n, by omega, hn⟩
      · obtain ⟨k, hk, he⟩ := ih.mp (by omega)
        exact ⟨k, by omega, he⟩
    · rintro ⟨k, hk, he⟩
      by_cases hn : k = n
      · subst hn; omega
      · have := ih.mpr ⟨k, by omega, he⟩
        omega

theorem gext_refl {α : Type} (g : List (Option α)) (A : set Nat) : gext g A g :=
  ⟨fun _ h => Or.inl h, fun _ _ h => h.1⟩

theorem gext_trans {α : Type} {x y z : List (Option α)} {A B C : set Nat}
    (h1 : gext x A y) (h2 : gext y B z) (ha : ∀ i, A i → C i) (hb : ∀ i, B i → C i) : gext x C z := by
  constructor
  · intro k hk
    rcases h2.1 k hk with h | h
    · rcases h1.1 k h with h | h
      · exact Or.inl h
      · exact Or.inr (ha k h)
    · exact Or.inr (hb k h)
  · intro k a ⟨hk, hn⟩
    exact h1.2 k a ⟨h2.2 k a ⟨hk, fun h => hn (hb k h)⟩, fun h => hn (ha k h)⟩

theorem app_gext {op : closLang.op} {vs : List v} {s t : state κ φ} {x : v}
    (h : do_app op vs s = Rval (x, t)) :
    gext s.globals (SET_OF_BAG (op_gbag op)) t.globals := by
  obtain ⟨_, _, h | ⟨n, y, rfl, rfl, hg, h⟩ | ⟨rfl, i, h⟩⟩ := app_globals h
  · rw [h]; exact gext_refl _ _
  · have hn : SET_OF_BAG (op_gbag (GlobOp (SetGlobal n))) n := by
      change 1 ≤ BAG_INSERT n EMPTY_BAG n
      simp [BAG_INSERT, EMPTY_BAG]
    rw [h]
    constructor
    · rintro k ⟨a, ha⟩
      rcases global_set ha with ⟨rfl, _⟩ | ⟨_, h⟩
      · exact Or.inr hn
      · exact Or.inl ⟨a, h⟩
    · rintro k a ⟨ha, hk⟩
      rcases global_set ha with ⟨rfl, _⟩ | ⟨_, h⟩
      · exact False.elim (hk hn)
      · exact h
  · rw [h]
    constructor
    · rintro k ⟨a, ha⟩; exact Or.inl ⟨a, global_alloc ha⟩
    · rintro k a ⟨ha, _⟩; exact global_alloc ha

def goodR (A : set Nat) (s : state κ φ) (p : Out κ φ) : Prop :=
  ssgc_free p.2 ∧ rsgc_free p.1 ∧ ∃ n, p.2.compile_oracle = shift_seq n s.compile_oracle ∧
    gext s.globals (UNION A (progSet s.compile_oracle n)) p.2.globals

theorem goodR_same {A : set Nat} {s t : state κ φ} {r : result (List v) v} (hs : ssgc_free t)
    (hr : rsgc_free r) (ho : t.compile_oracle = s.compile_oracle) (hg : gext s.globals A t.globals) :
    goodR A s (r, t) :=
  ⟨hs, hr, 0, ho, gext_trans hg (gext_refl _ A) (fun _ h => Or.inl h) (fun _ h => Or.inl h)⟩

theorem goodR_fail {A : set Nat} {s : state κ φ} (hs : ssgc_free s) : goodR A s (failR s) :=
  goodR_same hs True.intro rfl (gext_refl _ _)

theorem goodR_trans {A : set Nat} {s s1 : state κ φ} {r : result (List v) v} {q : Out κ φ}
    (h1 : goodR A s (r, s1)) (h2 : goodR A s1 q) : goodR A s q := by
  obtain ⟨_, _, n, hn, hg⟩ := h1
  obtain ⟨hs, hr, m, hm, hh⟩ := h2
  dsimp only at hn hg
  refine ⟨hs, hr, n+m, ?_, gext_trans hg hh ?_ ?_⟩
  · rw [hm, hn]
    funext i
    simp only [shift_seq]
    congr 1
    omega
  · rintro i (h | h)
    · exact Or.inl h
    · obtain ⟨k, hk, h⟩ := (progSet_iff _ _ _).mp h
      exact Or.inr ((progSet_iff _ _ _).mpr ⟨k, by omega, h⟩)
  · rintro i (h | h)
    · exact Or.inl h
    · obtain ⟨k, hk, h⟩ := (progSet_iff _ _ _).mp h
      rw [hn] at h
      exact Or.inr ((progSet_iff _ _ _).mpr ⟨k+n, by omega, h⟩)

theorem goodR_bind {A : set Nat} {s : state κ φ} {p : Out κ φ} {f : List v → state κ φ → Out κ φ}
    (h : goodR A s p)
    (hk : ∀ vs s1, p = (Rval vs, s1) → ssgc_free s1 → EVERY vsgc_free vs → goodR A s1 (f vs s1)) :
    goodR A s (bindR p f) := by
  rcases p with ⟨vs | e, s1⟩
  · exact goodR_trans h (hk vs s1 rfl h.1 h.2.1)
  · exact h

theorem goodR_bindE {A : set Nat} {s : state κ φ} {p : Out κ φ} {f : v → state κ φ → Out κ φ}
    (h : goodR A s p)
    (hk : ∀ x s1, p = (Rerr (Rraise x), s1) → ssgc_free s1 → vsgc_free x → goodR A s1 (f x s1)) :
    goodR A s (bindE p f) := by
  rcases p with ⟨vs | (x | a), s1⟩
  · exact h
  · exact goodR_trans h (hk x s1 rfl h.1 h.2.1)
  · exact h

theorem goodR_install {A B : set Nat} {s t : state κ φ} {q : Out κ φ}
    (ho : t.compile_oracle = shift_seq 1 s.compile_oracle) (hg : t.globals = s.globals)
    (hb : ∀ i, B i → A i ∨ 1 ≤ elist_globals (s.compile_oracle 0).2.1 i)
    (h : goodR B t q) : goodR A s q := by
  obtain ⟨hs, hr, m, hm, hh⟩ := h
  refine ⟨hs, hr, m+1, ?_, ?_⟩
  · rw [hm, ho]
    funext i
    simp only [shift_seq]
    congr 1
  · rw [hg] at hh
    refine gext_trans hh (gext_refl _ EMPTY) ?_ (fun _ h => False.elim h)
    rintro i (h | h)
    · rcases hb i h with h | h
      · exact Or.inl h
      · exact Or.inr ((progSet_iff _ _ _).mpr ⟨0, by omega, h⟩)
    · obtain ⟨k, hk, h⟩ := (progSet_iff _ _ _).mp h
      rw [ho] at h
      exact Or.inr ((progSet_iff _ _ _).mpr ⟨k+1, by omega, h⟩)

theorem goodR_app {A : set Nat} {op : closLang.op} {vs : List v} {s : state κ φ}
    (ha : ∀ i, 1 ≤ op_gbag op i → A i) (hs : ssgc_free s) (hv : EVERY vsgc_free vs) :
    goodR A s (appStep op vs s) := by
  unfold appStep
  cases h : do_app op (REVERSE vs) s with
  | Rval p =>
    rcases p with ⟨x, t⟩
    have hh := app_sgc_free h ((every_reverse _ _).mpr hv) hs
    exact goodR_same hh.2 ⟨hh.1, True.intro⟩ (app_globals h).1
      (gext_trans (app_gext h) (gext_refl _ EMPTY) ha (fun _ h => False.elim h))
  | Rerr e =>
    cases e with
    | Rraise x => exact False.elim (app_no_raise h)
    | Rabort a => exact goodR_same hs True.intro rfl (gext_refl _ _)

theorem changed_globals
    (hfull : ∀ max_app loc_opt f arg0 args fbody env rest_args,
      dest_closure max_app loc_opt f (arg0::args) = some (Full_app fbody env rest_args) ∧
        vsgc_free f ∧ vsgc_free arg0 ∧ EVERY vsgc_free args →
      set_globals fbody = EMPTY_BAG ∧ EVERY vsgc_free env ∧ EVERY vsgc_free rest_args)
    (hthunk : ∀ (s : state κ φ) vs v ptr refs,
      ssgc_free s ∧ EVERY vsgc_free vs ∧ update_thunk [RefPtr v ptr] s.refs vs = some refs →
      ssgc_free { s with refs := refs })
    (hinst : ∀ (s : state κ φ), ssgc_free s →
      ssgc_free { s with
        compile_oracle := shift_seq 1 s.compile_oracle
        code := FUPDATE_LIST s.code (s.compile_oracle 0).2.2
        ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle }) :
    (∀ (es : List exp) (env : List v) (s : state κ φ), ∀ A : set Nat,
      (∀ i, 1 ≤ elist_globals es i → A i) → ssgc_free s → EVERY esgc_free es → EVERY vsgc_free env →
      goodR A s (evaluate (es, env, s))) ∧
    (∀ (l : Option Nat) (f : v) (args : List v) (s : state κ φ), ∀ A : set Nat,
      ssgc_free s → vsgc_free f → EVERY vsgc_free args → goodR A s (evaluate_app l f args s)) := by
  have de := esgc_free_def
  have empty {e : exp} (h : set_globals e = EMPTY_BAG) (A : set Nat) :
      ∀ i, 1 ≤ elist_globals [e] i → A i := by
    intro i hi
    simp only [elist_globals, h, BAG_UNION, EMPTY_BAG] at hi
    omega
  apply ev_ind
  case nil => intro env s A hA hs he hv; rw [ev_nil]; exact goodR_same hs True.intro rfl (gext_refl _ _)
  case cons =>
    intro x y xs env s ih1 ih2 A hA hs he hv
    rw [ev_cons]
    simp only [elist_globals, BAG_UNION, EMPTY_BAG] at hA ih1 ih2
    apply goodR_bind (ih1 A (fun i hi => hA i (by omega)) hs ⟨he.1, True.intro⟩ hv)
    intro vs s1 h1 hs1 hv1
    apply goodR_bind (ih2 vs s1 h1 A (fun i hi => hA i (by omega)) hs1 he.2 hv)
    intro vs2 s2 h2 hs2 hv2
    exact goodR_same hs2 ⟨every_head h1 hv1, hv2⟩ rfl (gext_refl _ _)
  case var =>
    intro t n env s A hA hs he hv
    rw [ev_var]
    split
    · rename_i hn
      refine goodR_same hs ⟨?_, True.intro⟩ rfl (gext_refl _ _)
      rw [_root_.Aux.EL_eq _ _ hn]
      exact (_root_.Aux.EVERY_iff _ _).mp hv _ (List.getElem_mem hn)
    · exact goodR_fail hs
  case ite =>
    intro t x y z env s ih1 ih2 ih3 A hA hs he hv
    rw [ev_if]
    have he := (de.2.1 _ _ _ _).mp he.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hA ih1 ih2 ih3
    apply goodR_bind (ih1 A (fun i hi => hA i (by omega)) hs ⟨he.1, True.intro⟩ hv)
    intro vs s1 h1 hs1 hv1
    by_cases hb : Boolv True = HD vs
    · rw [if_pos hb]
      exact ih2 vs s1 h1 hb A (fun i hi => hA i (by omega)) hs1 ⟨he.2.1, True.intro⟩ hv
    · by_cases hc : Boolv False = HD vs
      · rw [if_neg hb, if_pos hc]
        exact ih3 vs s1 h1 hb hc A (fun i hi => hA i (by omega)) hs1 ⟨he.2.2, True.intro⟩ hv
      · rw [if_neg hb, if_neg hc]; exact goodR_fail hs1
  case lets =>
    intro t xs x env s ih1 ih2 A hA hs he hv
    rw [ev_let]
    have he := (de.2.2.1 _ _ _).mp he.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hA ih2
    apply goodR_bind (ih1 A (fun i hi => hA i (by omega)) hs he.1 hv)
    intro vs s1 h1 hs1 hv1
    exact ih2 vs s1 h1 A (fun i hi => hA i (by omega)) hs1 ⟨he.2, True.intro⟩
      ((every_append_iff _ _ _).mpr ⟨hv1, hv⟩)
  case raise =>
    intro t x env s ih1 A hA hs he hv
    rw [ev_raise]
    have he := (de.2.2.2.1 _ _).mp he.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hA ih1
    apply goodR_bind (ih1 A hA hs ⟨he, True.intro⟩ hv)
    intro vs s1 h1 hs1 hv1
    exact goodR_same hs1 (every_head h1 hv1) rfl (gext_refl _ _)
  case handle =>
    intro t x y env s ih1 ih2 A hA hs he hv
    rw [ev_handle]
    have he := (de.2.2.2.2.1 _ _ _).mp he.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hA ih1 ih2
    apply goodR_bindE (ih1 A (fun i hi => hA i (by omega)) hs ⟨he.1, True.intro⟩ hv)
    intro w s1 h1 hs1 hw
    exact ih2 w s1 h1 A (fun i hi => hA i (by omega)) hs1 ⟨he.2, True.intro⟩ ⟨hw, hv⟩
  case op =>
    intro t o xs env s ih1 ih2 ih3 A hA hs he hv
    rw [ev_op]
    have he := (de.2.2.2.2.2.2.2.2.2.2 _ _ _).mp he.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hA
    apply goodR_bind (ih1 A (fun i hi => hA i (by omega)) hs he hv)
    intro vs s1 h1 hs1 hv1
    unfold opStep
    split
    · rename_i ho
      unfold installStep
      cases hx : do_install (REVERSE vs) s1 with
      | mk r s2 =>
        rcases install_inv hx with ⟨rfl, rfl⟩ | ⟨hr, hne, _, _, _, ht⟩
        · exact goodR_fail hs1
        · have hs2 : ssgc_free s2 := by rw [ht]; exact hinst s1 hs1
          have ho2 : s2.compile_oracle = shift_seq 1 s1.compile_oracle := by rw [ht]
          have hg2 : s2.globals = s1.globals := by rw [ht]
          rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact goodR_install ho2 hg2 (fun i hi => Or.inl hi)
              (goodR_same hs2 True.intro rfl (gext_refl _ _))
          · have hes := (hs1.2.2.2.2 0 _ _ rfl).1
            apply goodR_install (B := UNION A (SET_OF_BAG (elist_globals (s1.compile_oracle 0).2.1))) ho2 hg2
              (fun i hi => hi)
            apply goodR_bind (ih2 vs s1 _ s2 h1 ho hx _ (fun i hi => Or.inr hi) hs2 hes True.intro)
            intro vs3 s3 h3 hs3 hv3
            refine goodR_same hs3 ⟨every_last hv3 ?_, True.intro⟩ rfl (gext_refl _ _)
            rintro rfl
            exact hne (List.length_eq_zero_iff.mp (evaluate_IMP_LENGTH h3))
    · split
      · rename_i _ ho
        unfold forceStep
        cases hd : dest_thunk vs s1.refs with
        | BadRef => exact goodR_fail hs1
        | NotThunk => exact goodR_fail hs1
        | IsThunk m w =>
          obtain ⟨b, p, rfl, hf⟩ := thunk_shape hd
          have hw := hs1.2.2.1 p m w hf
          cases m with
          | Evaluated => exact goodR_same hs1 ⟨hw, True.intro⟩ rfl (gext_refl _ _)
          | NotEvaluated =>
            have hz : set_globals (AppUnit (closLang.Var .None 0)) = EMPTY_BAG := by
              funext i
              simp [AppUnit, set_globals, elist_globals, BAG_UNION, EMPTY_BAG, op_gbag]
            apply goodR_bind (ih3 _ s1 w h1 ho hd A (empty hz A) hs1
              ⟨set_globals_empty_esgc_free hz, True.intro⟩ ⟨hw, True.intro⟩)
            intro vs2 s2 h2 hs2 hv2
            cases hu : update_thunk [RefPtr b p] s2.refs vs2 with
            | none => exact goodR_fail hs2
            | some rs => exact goodR_same (hthunk s2 vs2 b p rs ⟨hs2, hv2, hu⟩) hv2 rfl (gext_refl _ _)
      · exact goodR_app (fun i hi => hA i (by omega)) hs1 hv1
  case fn =>
    intro t l w n x env s A hA hs he hv
    rw [ev_fn]
    have he := (de.2.2.2.2.2.2.2.2.1 _ _ _ _ _).mp he.1
    split
    · cases hw : closEnv w env with
      | none => exact goodR_fail hs
      | some e =>
        exact goodR_same hs ⟨(vsgc_free_def.1 _ _ _ _ _).mpr ⟨he, True.intro, closEnv_every hw hv⟩,
          True.intro⟩ rfl (gext_refl _ _)
    · exact goodR_fail hs
  case letrec =>
    intro t l w fs x env s ih A hA hs he hv
    rw [ev_letrec]
    have he := (de.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _).mp he.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hA ih
    split
    · rename_i hok
      cases hw : closEnv w env with
      | none => exact goodR_fail hs
      | some e =>
        apply ih e hok hw A (fun i hi => hA i (by omega)) hs ⟨he.2, True.intro⟩
        refine (every_append_iff _ _ _).mpr ⟨?_, hv⟩
        rw [_root_.Aux.EVERY_iff, _root_.Aux.GENLIST_eq]
        intro z hz
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
        exact (vsgc_free_def.2.1 _ _ _ _ _).mpr ⟨he.1, True.intro, closEnv_every hw hv⟩
    · exact goodR_fail hs
  case app =>
    intro t l x xs env s ih1 ih2 ih3 A hA hs he hv
    rw [ev_app]
    have he := (de.2.2.2.2.2.2.2.1 _ _ _ _).mp he.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hA ih2
    split
    · rename_i hl
      apply goodR_bind (ih1 hl A (fun i hi => hA i (by omega)) hs he.2 hv)
      intro vs s1 h1 hs1 hv1
      apply goodR_bind (ih2 vs s1 hl h1 A (fun i hi => hA i (by omega)) hs1 ⟨he.1, True.intro⟩ hv)
      intro y s2 h2 hs2 hv2
      exact ih3 vs s1 y s2 hl h1 h2 A hs2 (every_head h2 hv2) hv1
    · exact goodR_fail hs
  case tick =>
    intro t x env s ih A hA hs he hv
    rw [ev_tick]
    have he := (de.2.2.2.2.2.1 _ _).mp he.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hA ih
    split
    · exact goodR_same hs True.intro rfl (gext_refl _ _)
    · rename_i hc
      exact ih hc A hA hs ⟨he, True.intro⟩ hv
  case call =>
    intro t k d xs env s ih1 ih2 A hA hs he hv
    rw [ev_call]
    have he := (de.2.2.2.2.2.2.1 _ _ _ _).mp he.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hA
    apply goodR_bind (ih1 A (fun i hi => hA i (by omega)) hs he hv)
    intro vs s1 h1 hs1 hv1
    cases hf : find_code d vs s1.code with
    | none => exact goodR_fail hs1
    | some p =>
      rcases p with ⟨args, e⟩
      obtain ⟨rfl, n, md, hc⟩ := find_code_shape hf
      have hz := hs1.1 d n e md hc
      dsimp only
      split
      · exact goodR_same hs1 True.intro rfl (gext_refl _ _)
      · rename_i hk
        exact ih2 _ s1 _ e h1 hf hk A (empty hz A) hs1 ⟨set_globals_empty_esgc_free hz, True.intro⟩ hv1
  case app_nil =>
    intro l f s A hs hf ha
    rw [ev_app_nil]
    exact goodR_same hs ⟨hf, True.intro⟩ rfl (gext_refl _ _)
  case app_cons =>
    intro l f a as s ih1 ih2 A hs hf ha
    rw [ev_app_cons]
    cases hd : dest_closure s.max_app l f (a::as) with
    | none => exact goodR_fail hs
    | some k =>
      cases k with
      | Partial_app c =>
        dsimp only
        split
        · exact goodR_same hs True.intro rfl (gext_refl _ _)
        · exact goodR_same hs ⟨partial_sgc_free hd hf ha, True.intro⟩ rfl (gext_refl _ _)
      | Full_app e env rest =>
        obtain ⟨hz, henv, hrest⟩ := hfull _ _ _ _ _ _ _ _ ⟨hd, hf, ha.1, ha.2⟩
        dsimp only
        split
        · exact goodR_same hs True.intro rfl (gext_refl _ _)
        · rename_i hc
          apply goodR_bind (ih1 e env rest hd hc A (empty hz A) hs
            ⟨set_globals_empty_esgc_free hz, True.intro⟩ henv)
          intro vs s1 h1 hs1 hv1
          exact ih2 e env rest vs s1 hd hc h1 A hs1 (every_head h1 hv1) hrest

end Aux.M10PartB
