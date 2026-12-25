import CakeML.Aux.M10PartB.ChangedGlobals
import CakeML.Aux.M10PartB.KnownStruct

/-! The approximations computed by `clos_known.known` describe the values of evaluation.
Stated for an arbitrary relation `R` between approximations and values. -/

open Classical
noncomputable section
namespace Aux.M10PartB
open HOL closLang closSem closProps clos_known backend_common
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open misc (lookup_vars shift_seq)
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {κ φ : Type}

/-! ### Lists -/

theorem rel_append {α β : Type} {R : α → β → Prop} {xs xs' : List α} {ys ys' : List β}
    (h : LIST_REL R xs ys) (h' : LIST_REL R xs' ys') : LIST_REL R (xs ++ xs') (ys ++ ys') := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact h'
    | cons _ _ => exact False.elim h
  | cons x xs ih => cases ys with
    | nil => exact False.elim h
    | cons y ys => exact ⟨h.1, ih h.2⟩

theorem rel_reverse {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : LIST_REL R xs ys) : LIST_REL R xs.reverse ys.reverse := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => trivial
    | cons _ _ => exact False.elim h
  | cons x xs ih => cases ys with
    | nil => exact False.elim h
    | cons y ys =>
      rw [List.reverse_cons, List.reverse_cons]
      exact rel_append (ih h.2) ⟨h.1, True.intro⟩

theorem rel_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : LIST_REL R xs ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons _ _ => exact False.elim h
  | cons x xs ih => cases ys with
    | nil => exact False.elim h
    | cons y ys => simp only [List.length_cons, ih h.2]

theorem rel_other {β : Type} {R : val_approx → β → Prop} (h : ∀ v, R Other v) (ys : List β) :
    LIST_REL R (List.replicate ys.length Other) ys := by
  induction ys with
  | nil => trivial
  | cons y ys ih => exact ⟨h y, ih⟩

theorem rel_any_el {R : val_approx → v → Prop} (h : ∀ v, R Other v) {vs : List val_approx} {env : List v}
    (hr : LIST_REL R vs env) (extra : List v) (n : Nat) (w : v) (hw : (env ++ extra)[n]? = some w) :
    R (misc.any_el n vs Other) w := by
  induction vs generalizing env n with
  | nil => simp only [misc.any_el]; exact h w
  | cons a vs ih => cases env with
    | nil => exact False.elim hr
    | cons x env =>
      simp only [misc.any_el]
      cases n with
      | zero => simp at hw; subst hw; exact hr.1
      | succ n => simpa using ih hr.2 n (by simpa using hw)

theorem rel_noinline {R : val_approx → v → Prop} (p : Nat) (f : Nat → v) (fs : List (Nat × exp)) (k : Nat)
    (h : ∀ i, i < fs.length → R (ClosNoInline (p+2*(k+i)) (EL i fs).1) (f (k+i))) :
    LIST_REL R (clos_gen_noinline p k fs) ((List.range fs.length).map fun i => f (k+i)) := by
  induction fs generalizing k with
  | nil => trivial
  | cons x fs ih =>
    rcases x with ⟨n, x⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨h 0 (by simp), ?_⟩
    have hh := ih (k+1) (fun i hi => by
      have := h (i+1) (by simpa using hi)
      simpa only [EL, TL, Nat.add_assoc, Nat.add_comm 1 i] using this)
    simpa only [Function.comp_def, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1] using hh

/-- Variables that evaluate to a given list. -/
def varList (k : Nat) : Nat → List exp
  | 0 => []
  | n+1 => closLang.Var .None k :: varList (k+1) n

theorem eval_varList (pre ws : List v) (s : state κ φ) :
    evaluate (varList pre.length ws.length, pre ++ ws, s) = (Rval ws, s) := by
  induction ws generalizing pre with
  | nil => exact ev_nil _ _
  | cons w ws ih =>
    have hh := ih (pre ++ [w])
    rw [List.append_assoc, List.length_append] at hh
    have h1 : evaluate ([closLang.Var .None pre.length], pre ++ w :: ws, s) = (Rval [w], s) := by
      have hl : pre.length < (pre ++ w :: ws).length := by simp
      rw [ev_var, if_pos hl, _root_.Aux.EL_eq _ _ hl]
      simp
    cases ws with
    | nil => exact h1
    | cons w' ws =>
      simp only [List.length_cons, varList]
      rw [ev_cons, h1]
      have hh' : evaluate (closLang.Var .None (pre.length+1) :: varList (pre.length+1+1) ws.length,
        pre ++ w :: w' :: ws, s) = (Rval (w'::ws), s) := hh
      simp only [bindR, hh']
      rfl

theorem varList_free (k n : Nat) : EVERY esgc_free (varList k n) ∧ elist_globals (varList k n) = EMPTY_BAG := by
  induction n generalizing k with
  | zero => exact ⟨True.intro, by simp only [varList, elist_globals]⟩
  | succ n ih =>
    refine ⟨⟨esgc_free_def.1 _ _, (ih _).1⟩, ?_⟩
    simp only [varList, elist_globals, set_globals, (ih _).2]
    rfl

/-! ### The invariant -/

def approxOn (R : val_approx → v → Prop) (s : state κ φ) (g : KG) : Prop :=
  ∀ k x a, get_global k s.globals = some (some x) ∧ sptree.lookup k g = some a → R a x

/-- `B` counts the globals that the rest of the program assigns. -/
structure St (R : val_approx → v → Prop) (A : val_approx → Prop) (s : state κ φ) (g : KG) (B : Nat → Nat) :
    Prop where
  u1 : ∀ i, B i ≤ 1
  u2 : ∀ i k, 1 ≤ B i → elist_globals (s.compile_oracle k).2.1 i = 0
  app : approxOn R s g
  mgl : ∀ i, gmapped s.globals i → B i = 0
  orc : ∀ i a k, sptree.lookup i g = some a → elist_globals (s.compile_oracle k).2.1 i = 0
  sgc : ssgc_free s
  gsg : Gok A g

variable {R : val_approx → v → Prop} {A : val_approx → Prop}

theorem St.next {s s' : state κ φ} {g g' : KG} {B D : Nat → Nat} (h : St R A s g B) (C : Nat → Nat)
    (hcd : ∀ i, C i + D i ≤ B i) {r : result (List v) v} {X : set Nat} (hx : ∀ i, X i → 1 ≤ C i)
    (hs : goodR X s (r, s')) (hap : approxOn R s' g') (hg : Gok A g')
    (hl : ∀ i a, sptree.lookup i g' = some a → sptree.lookup i g = some a ∨ 1 ≤ C i) : St R A s' g' D := by
  obtain ⟨hs', _, n, hn, hm⟩ := hs
  dsimp only at hs' hn hm
  constructor
  · intro i; have := hcd i; have := h.u1 i; omega
  · intro i k hi
    rw [hn]
    exact h.u2 i (k+n) (by have := hcd i; omega)
  · exact hap
  · intro i hi
    have hc := hcd i
    have h1 := h.u1 i
    rcases hm.1 i hi with hi | hi | hi
    · have := h.mgl i hi; omega
    · have := hx i hi; omega
    · obtain ⟨k, _, hk⟩ := (progSet_iff _ _ _).mp hi
      by_cases hb : 1 ≤ B i
      · have := h.u2 i k hb; omega
      · omega
  · intro i a k hi
    rw [hn]
    rcases hl i a hi with hi | hi
    · exact h.orc i a (k+n) hi
    · exact h.u2 i (k+n) (by have := hcd i; omega)
  · exact hs'
  · exact hg

theorem goodR_refl {s : state κ φ} (hs : ssgc_free s) : goodR EMPTY s (failR s) := goodR_fail hs

theorem St.skip {s : state κ φ} {g g' : KG} {B D : Nat → Nat} (h : St R A s g B) (C : Nat → Nat)
    (hcd : ∀ i, C i + D i ≤ B i) (hg : Gok A g')
    (hl : ∀ i a, sptree.lookup i g' = some a → sptree.lookup i g = some a ∨ 1 ≤ C i) : St R A s g' D := by
  apply h.next C hcd (X := EMPTY) (fun _ h => False.elim h) (goodR_refl h.sgc) _ hg hl
  rintro k x a ⟨hk, ha⟩
  rcases hl k a ha with ha | ha
  · exact h.app k x a ⟨hk, ha⟩
  · have := h.mgl k ⟨x, hk⟩
    have := hcd k
    omega

theorem St.mono {s : state κ φ} {g : KG} {B D : Nat → Nat} (h : St R A s g B) (hd : ∀ i, D i ≤ B i) :
    St R A s g D :=
  h.skip (fun _ => 0) (fun i => by simpa using hd i) h.gsg (fun _ _ h => Or.inl h)

theorem St.quiet {s s' : state κ φ} {g : KG} {B : Nat → Nat} (h : St R A s g B) {r : result (List v) v}
    (hs : goodR EMPTY s (r, s')) : St R A s' g B := by
  apply h.next (fun _ => 0) (fun i => by simp) (X := EMPTY) (fun _ h => False.elim h) hs _ h.gsg
    (fun _ _ h => Or.inl h)
  rintro k x a ⟨hk, ha⟩
  obtain ⟨_, _, n, _, hm⟩ := hs
  apply h.app k x a ⟨hm.2 k x ⟨hk, ?_⟩, ha⟩
  rintro (hi | hi)
  · exact hi
  · obtain ⟨j, _, hj⟩ := (progSet_iff _ _ _).mp hi
    have := h.orc k a j ha
    omega

theorem St.clock {s : state κ φ} {g : KG} {B : Nat → Nat} (h : St R A s g B) (k : Nat) :
    St R A (dec_clock k s) g B := ⟨h.u1, h.u2, h.app, h.mgl, h.orc, h.sgc, h.gsg⟩

/-- What the proof needs about `R`, evaluation and `known_op`. -/
structure Facts (R : val_approx → v → Prop) (A : val_approx → Prop) (κ φ : Type) : Prop where
  ok : ApproxOk (fun e => set_globals e = EMPTY_BAG) A
  other : ∀ v, R Other v
  left : ∀ a b v, R a v → R (merge a b) v
  right : ∀ a b v, R b v → R (merge a b) v
  fn : ∀ m p n x env, R (clos_approx m p n x) (Closure (some p) [] env n x)
  rc : ∀ p env (fs : List (Nat × exp)) i, i < fs.length →
    R (ClosNoInline (p+2*i) (EL i fs).1) (Recclosure (some p) [] env fs i)
  inv : ∀ m n b z w, R (Clos m n b z) w → ∃ env, w = Closure (some m) [] env n b
  kop : ∀ o args g vs (s : state κ φ) w t, do_app o vs s = Rval (w, t) → LIST_REL R args vs →
    approxOn R s g → approxOn R t (known_op o args g).2 ∧ R (known_op o args g).1 w
  eval : ∀ es env (s : state κ φ), ssgc_free s → EVERY esgc_free es → EVERY vsgc_free env →
    goodR (SET_OF_BAG (elist_globals es)) s (evaluate (es, env, s))
  appl : ∀ l f args (s : state κ φ), ssgc_free s → vsgc_free f → EVERY vsgc_free args →
    goodR EMPTY s (evaluate_app l f args s)
  look1 : ∀ c rb e vs g k, k ∉ SET_OF_BAG (set_globals e) →
    sptree.lookup k (clos_known.Aux.one c rb e vs g).2 = sptree.lookup k g
  lookm : ∀ c rb es vs g k, k ∉ SET_OF_BAG (elist_globals es) →
    sptree.lookup k (clos_known.Aux.many c rb es vs g).2 = sptree.lookup k g
  lookop : ∀ o args g k, k ∉ SET_OF_BAG (op_gbag o) →
    sptree.lookup k (known_op o args g).2 = sptree.lookup k g

theorem look_cases {g g' : KG} {B : bag Nat} (h : ∀ k, k ∉ SET_OF_BAG B → sptree.lookup k g' = sptree.lookup k g) :
    ∀ i a, sptree.lookup i g' = some a → sptree.lookup i g = some a ∨ 1 ≤ B i := by
  intro i a hi
  by_cases hb : 1 ≤ B i
  · exact Or.inr hb
  · exact Or.inl ((h i hb).symm.trans hi)

/-- A step of evaluation on values that is an expression over variables. -/
theorem quiet_step (F : Facts R A κ φ) (f : List exp → exp) (h1 : ∀ xs, esgc_free (f xs) ↔ EVERY esgc_free xs)
    (h2 : ∀ xs, set_globals (f xs) = elist_globals xs) (vs : List v) {s : state κ φ} (hs : ssgc_free s)
    (hv : EVERY vsgc_free vs) : goodR EMPTY s (evaluate ([f (varList 0 vs.length)], vs, s)) := by
  have hf := varList_free 0 vs.length
  have h := F.eval [f (varList 0 vs.length)] vs s hs ⟨(h1 _).mpr hf.1, True.intro⟩ hv
  have he : SET_OF_BAG (elist_globals [f (varList 0 vs.length)]) = EMPTY := by
    funext i
    apply propext
    change 1 ≤ elist_globals [f (varList 0 vs.length)] i ↔ False
    simp [elist_globals, h2, hf.2, BAG_UNION, EMPTY_BAG]
  rw [he] at h
  exact h

theorem op_ok (F : Facts R A κ φ) (o : closLang.op) {apx : List val_approx} {vs : List v} {s s' : state κ φ}
    {g : KG} {B D : Nat → Nat} (hst : St R A s g B) (hb : ∀ i, op_gbag o i + D i ≤ B i)
    (hR : LIST_REL R apx vs) (hA : EVERY A apx) (hv : EVERY vsgc_free vs) {r : result (List v) v}
    (he : opStep o vs s = (r, s')) :
    St R A s' (known_op o apx.reverse g).2 D ∧ rsgc_free r ∧
      ∀ w, r = Rval [w] → R (known_op o apx.reverse g).1 w := by
  by_cases hi : o = Install ∨ o = ThunkOp ast.ForceThunk
  · have hk : known_op o apx.reverse g = (Other, g) := by rcases hi with rfl | rfl <;> simp [known_op]
    have hz : op_gbag o = EMPTY_BAG := by rcases hi with rfl | rfl <;> rfl
    have hq := quiet_step F (Op .None o) (fun xs => esgc_free_def.2.2.2.2.2.2.2.2.2.2 _ _ _)
      (fun xs => by simp only [set_globals, hz]; funext i; simp [BAG_UNION, EMPTY_BAG]) vs hst.sgc hv
    have hev := eval_varList [] vs s
    simp only [List.length_nil, List.nil_append] at hev
    rw [ev_op, hev] at hq
    simp only [bindR, he] at hq
    rw [hk]
    exact ⟨(hst.quiet hq).mono (fun i => by have := hb i; (try dsimp only); omega), hq.2.1, fun w _ => F.other w⟩
  · have hi := not_or.mp hi
    unfold opStep at he
    rw [if_neg hi.1, if_neg hi.2] at he
    have hq := goodR_app (A := SET_OF_BAG (op_gbag o)) (op := o) (vs := vs) (s := s) (fun i h => h) hst.sgc hv
    rw [he] at hq
    have hg := (F.ok.kop o apx.reverse g (ks_reverse hA) hst.gsg).2
    have hl := look_cases (fun k hk => F.lookop o apx.reverse g k hk)
    unfold appStep at he
    cases ha : do_app o (REVERSE vs) s with
    | Rval p =>
      rcases p with ⟨x, t⟩
      rw [ha] at he
      cases he
      obtain ⟨h1, h2⟩ := F.kop o apx.reverse g _ s x _ ha (rel_reverse hR) hst.app
      exact ⟨hst.next _ hb (fun i h => h) hq h1 hg hl, hq.2.1, fun w hw => by cases hw; exact h2⟩
    | Rerr e =>
      rw [ha] at he
      cases he
      exact ⟨hst.skip _ hb hg hl, hq.2.1, fun w hw => by cases hw⟩

theorem inline_none {α : Type} {c : config} {a : val_approx} {l : Option α} {n : Nat} {b : exp}
    (h : decide_inline c a l n = inlD_LetInline b) : l = none := by
  cases a <;> simp [decide_inline] at h
  all_goals split at h <;> simp_all

theorem full_closure (mx n : Nat) (p : Option Nat) (env ws : List v) (b : exp) (hn : ws.length = n) (h0 : 0 < n) :
    dest_closure mx none (Closure p [] env n b) ws = if n ≤ mx then some (Full_app b (ws ++ env) []) else none := by
  subst hn
  simp only [dest_closure, check_loc, LENGTH, List.length_nil, Nat.sub_zero, Nat.add_zero, h0, and_true,
    Nat.lt_irrefl, not_false_eq_true, if_true, REVERSE, List.append_nil]
  have h1 : (TAKE ws.length ws.reverse).reverse = ws := by
    rw [show TAKE ws.length ws.reverse = ws.reverse from List.take_of_length_le (by simp), List.reverse_reverse]
  have h2 : (DROP ws.length ws.reverse).reverse = [] := by
    rw [show DROP ws.length ws.reverse = [] from List.drop_eq_nil_of_le (by simp)]; rfl
  rw [h1, h2]

section main
variable (F : Facts R A κ φ) (c : config) (rb : clos_known.Aux.Inline)
  (hr : ∀ b vs g, set_globals b = EMPTY_BAG → EVERY A vs → Gok A g →
    set_globals (rb b vs g).1 = EMPTY_BAG ∧ A (rb b vs g).2)
  (hrv : ∀ b vs env extra g (s : state κ φ) w s', set_globals b = EMPTY_BAG → LIST_REL R vs env → EVERY A vs →
    EVERY vsgc_free (env ++ extra) → St R A s g (fun _ => 0) →
    evaluate ([b], env ++ extra, s) = (Rval [w], s') → R (rb b vs g).2 w)
include F hr hrv

theorem skip_one (e : exp) (vs : List val_approx) {g : KG} {s : state κ φ} {B D : Nat → Nat}
    (ha : EVERY A vs) (hs : esgc_free e) (hst : St R A s g B) (hb : ∀ i, set_globals e i + D i ≤ B i) :
    St R A s (clos_known.Aux.one c rb e vs g).2 D :=
  hst.skip _ hb (free_one F.ok c rb hr e vs g hs ha hst.gsg).2.2.2 (look_cases (F.look1 c rb e vs g))

theorem skip_many (es : List exp) (vs : List val_approx) {g : KG} {s : state κ φ} {B D : Nat → Nat}
    (ha : EVERY A vs) (hs : EVERY esgc_free es) (hst : St R A s g B)
    (hb : ∀ i, elist_globals es i + D i ≤ B i) :
    St R A s (clos_known.Aux.many c rb es vs g).2 D :=
  hst.skip _ hb (free_many F.ok c rb hr es vs g hs ha hst.gsg).2.2.2 (look_cases (F.lookm c rb es vs g))

mutual
theorem ap_one (e : exp) (vs : List val_approx) (env extra : List v) (g : KG) (s : state κ φ)
    (r : result (List v) v) (s' : state κ φ) (B D : Nat → Nat)
    (hl : LIST_REL R vs env) (ha : EVERY A vs) (hv : EVERY vsgc_free (env ++ extra)) (hs : esgc_free e)
    (hst : St R A s g B) (hb : ∀ i, set_globals e i + D i ≤ B i)
    (hev : evaluate ([e], env ++ extra, s) = (r, s')) :
    St R A s' (clos_known.Aux.one c rb e vs g).2 D ∧ rsgc_free r ∧
      ∀ w, r = Rval [w] → R (clos_known.Aux.one c rb e vs g).1.2 w := by
  have de := esgc_free_def
  cases e
  case Var t n =>
    rw [ev_var] at hev
    simp only [clos_known.Aux.one]
    have h0 : St R A s g D := hst.mono fun i => by have := hb i; (try dsimp only); omega
    split at hev
    · rename_i hn
      cases hev
      have hg : (env ++ extra)[n]? = some (EL n (env ++ extra)) := by
        rw [_root_.Aux.EL_eq _ _ hn]; exact List.getElem?_eq_getElem hn
      refine ⟨h0, ⟨?_, True.intro⟩, fun w hw => ?_⟩
      · exact (_root_.Aux.EVERY_iff _ _).mp hv _ (List.mem_of_getElem? hg)
      · cases hw; exact rel_any_el F.other hl extra n _ hg
    · cases hev; exact ⟨h0, True.intro, fun w hw => by cases hw⟩
  case If t x y z =>
    rw [ev_if] at hev
    simp only [clos_known.Aux.one]
    have hs := (de.2.1 _ _ _ _).mp hs
    simp only [set_globals, BAG_UNION] at hb
    rcases h1 : evaluate ([x], env ++ extra, s) with ⟨r1, s1⟩
    rw [h1] at hev
    have hx := ap_one x vs env extra g s r1 s1 B (fun i => set_globals y i + (set_globals z i + D i))
      hl ha hv hs.1 hst (fun i => by have := hb i; (try dsimp only); omega) h1
    have hy0 := skip_one F c rb hr hrv y vs ha hs.2.1 hx.1 (fun i => Nat.le_refl _)
    have hz0 := skip_one F c rb hr hrv z vs ha hs.2.2 hy0 (fun i => Nat.le_refl _)
    cases r1 with
    | Rerr e => cases hev; exact ⟨hz0, hx.2.1, fun w hw => by cases hw⟩
    | Rval ws =>
      simp only [bindR] at hev
      split at hev
      · have hy := ap_one y vs env extra _ s1 r s' _ _ hl ha hv hs.2.1 hx.1 (fun i => Nat.le_refl _) hev
        exact ⟨skip_one F c rb hr hrv z vs ha hs.2.2 hy.1 (fun i => Nat.le_refl _), hy.2.1,
          fun w hw => F.left _ _ _ (hy.2.2 w hw)⟩
      · split at hev
        · have hz := ap_one z vs env extra _ s1 r s' _ D hl ha hv hs.2.2 hy0 (fun i => Nat.le_refl _) hev
          exact ⟨hz.1, hz.2.1, fun w hw => F.right _ _ _ (hz.2.2 w hw)⟩
        · cases hev; exact ⟨hz0, True.intro, fun w hw => by cases hw⟩
  case Let t xs x =>
    rw [ev_let] at hev
    simp only [clos_known.Aux.one]
    have hs := (de.2.2.1 _ _ _).mp hs
    simp only [set_globals, BAG_UNION] at hb
    rcases h1 : evaluate (xs, env ++ extra, s) with ⟨r1, s1⟩
    rw [h1] at hev
    have hx := ap_many xs vs env extra g s r1 s1 B (fun i => set_globals x i + D i)
      hl ha hv hs.1 hst (fun i => by have := hb i; (try dsimp only); omega) h1
    have ha' := ks_append (free_many F.ok c rb hr xs vs g hs.1 ha hst.gsg).2.2.1 ha
    cases r1 with
    | Rerr e =>
      cases hev
      exact ⟨skip_one F c rb hr hrv x _ ha' hs.2 hx.1 (fun i => Nat.le_refl _), hx.2.1, fun w hw => by cases hw⟩
    | Rval ws =>
      simp only [bindR] at hev
      rw [← List.append_assoc] at hev
      exact ap_one x _ (ws ++ env) extra _ s1 r s' _ D (rel_append (hx.2.2 ws rfl) hl) ha'
        (by rw [List.append_assoc]; exact ks_append hx.2.1 hv) hs.2 hx.1 (fun i => Nat.le_refl _) hev
  case Raise t x =>
    rw [ev_raise] at hev
    simp only [clos_known.Aux.one]
    have hs := (de.2.2.2.1 _ _).mp hs
    simp only [set_globals] at hb
    rcases h1 : evaluate ([x], env ++ extra, s) with ⟨r1, s1⟩
    rw [h1] at hev
    have hx := ap_one x vs env extra g s r1 s1 B D hl ha hv hs hst hb h1
    cases r1 with
    | Rerr e => cases hev; exact ⟨hx.1, hx.2.1, fun w hw => by cases hw⟩
    | Rval ws => cases hev; exact ⟨hx.1, every_head h1 hx.2.1, fun w hw => by cases hw⟩
  case Tick t x =>
    rw [ev_tick] at hev
    simp only [clos_known.Aux.one]
    have hs := (de.2.2.2.2.2.1 _ _).mp hs
    simp only [set_globals] at hb
    split at hev
    · cases hev
      exact ⟨skip_one F c rb hr hrv x vs ha hs hst hb, True.intro, fun w hw => by cases hw⟩
    · exact ap_one x vs env extra g _ r s' B D hl ha hv hs (hst.clock 1) hb hev
  case Handle t x y =>
    rw [ev_handle] at hev
    simp only [clos_known.Aux.one]
    have hs := (de.2.2.2.2.1 _ _ _).mp hs
    simp only [set_globals, BAG_UNION] at hb
    rcases h1 : evaluate ([x], env ++ extra, s) with ⟨r1, s1⟩
    rw [h1] at hev
    have hx := ap_one x vs env extra g s r1 s1 B (fun i => set_globals y i + D i)
      hl ha hv hs.1 hst (fun i => by have := hb i; (try dsimp only); omega) h1
    have ha' : EVERY A (Other :: vs) := ⟨F.ok.other, ha⟩
    have hy0 := skip_one F c rb hr hrv y _ ha' hs.2 hx.1 (fun i => Nat.le_refl _)
    rcases r1 with ws | (x1 | a)
    · cases hev; exact ⟨hy0, hx.2.1, fun w hw => F.left _ _ _ (hx.2.2 w hw)⟩
    · have hy := ap_one y (Other :: vs) (x1 :: env) extra _ s1 r s' _ D ⟨F.other _, hl⟩ ha'
        ⟨hx.2.1, hv⟩ hs.2 hx.1 (fun i => Nat.le_refl _) hev
      exact ⟨hy.1, hy.2.1, fun w hw => F.right _ _ _ (hy.2.2 w hw)⟩
    · cases hev; exact ⟨hy0, True.intro, fun w hw => by cases hw⟩
  case Call t k d xs =>
    rw [ev_call] at hev
    simp only [clos_known.Aux.one]
    have hs := (de.2.2.2.2.2.2.1 _ _ _ _).mp hs
    simp only [set_globals] at hb
    rcases h1 : evaluate (xs, env ++ extra, s) with ⟨r1, s1⟩
    rw [h1] at hev
    have hx := ap_many xs vs env extra g s r1 s1 B D hl ha hv hs hst hb h1
    cases r1 with
    | Rerr e => cases hev; exact ⟨hx.1, hx.2.1, fun w hw => by cases hw⟩
    | Rval ws =>
      have hq := quiet_step F (Call .None k d) (fun xs => de.2.2.2.2.2.2.1 _ _ _ _)
        (fun xs => by simp only [set_globals]) ws hx.1.sgc hx.2.1
      have hev' := eval_varList [] ws s1
      simp only [List.length_nil, List.nil_append] at hev'
      rw [ev_call, hev'] at hq
      simp only [bindR] at hq hev
      rw [hev] at hq
      exact ⟨hx.1.quiet hq, hq.2.1, fun w _ => F.other w⟩
  case Fn t l ws n x =>
    rw [ev_fn] at hev
    simp only [clos_known.Aux.one]
    have hs := (de.2.2.2.2.2.2.2.2.1 _ _ _ _ _).mp hs
    simp only [set_globals] at hb
    have h0 := skip_one F c rb hr hrv x _ (ks_other F.ok n ha) (set_globals_empty_esgc_free hs) hst hb
    split at hev
    · split at hev
      · cases hev; exact ⟨h0, True.intro, fun w hw => by cases hw⟩
      · rename_i env' he
        cases hev
        refine ⟨h0, ⟨(vsgc_free_def.1 _ _ _ _ _).mpr ⟨hs, True.intro, closEnv_every he hv⟩, True.intro⟩, ?_⟩
        intro w hw
        cases hw
        cases l with
        | none => exact F.other _
        | some l => exact F.fn _ _ _ _ _
    · cases hev; exact ⟨h0, True.intro, fun w hw => by cases hw⟩
  case Letrec t l ws fs x =>
    rw [ev_letrec] at hev
    simp only [clos_known.Aux.one]
    have hs := (de.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _).mp hs
    simp only [set_globals, BAG_UNION] at hb
    have ha' := ks_env F.ok l fs ha
    have h0 := skip_one F c rb hr hrv x _ ha' hs.2 hst (D := D) (fun i => by have := hb i; (try dsimp only); omega)
    split at hev
    · split at hev
      · cases hev; exact ⟨h0, True.intro, fun w hw => by cases hw⟩
      · rename_i env' he
        rw [← List.append_assoc] at hev
        refine ap_one x _ _ extra g s r s' B D (rel_append ?_ hl) ha' ?_ hs.2 hst
          (fun i => by have := hb i; (try dsimp only); omega) hev
        · rw [_root_.Aux.GENLIST_eq]
          cases l with
          | none =>
            have := rel_other F.other ((List.range fs.length).map (Recclosure none [] env' fs))
            simpa only [List.length_map, List.length_range] using this
          | some p =>
            have := rel_noinline (R := R) p (Recclosure (some p) [] env' fs) fs 0
              (fun i hi => by simpa only [Nat.zero_add] using F.rc p env' fs i hi)
            simpa only [Nat.zero_add] using this
        · rw [List.append_assoc]
          refine ks_append ?_ hv
          rw [_root_.Aux.EVERY_iff, _root_.Aux.GENLIST_eq]
          intro z hz
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
          exact (vsgc_free_def.2.1 _ _ _ _ _).mpr ⟨hs.1, True.intro, closEnv_every he hv⟩
    · cases hev; exact ⟨h0, True.intro, fun w hw => by cases hw⟩
  case Op t o xs =>
    rw [ev_op] at hev
    simp only [clos_known.Aux.one]
    have hs := (de.2.2.2.2.2.2.2.2.2.2 _ _ _).mp hs
    simp only [set_globals, BAG_UNION] at hb
    rcases h1 : evaluate (xs, env ++ extra, s) with ⟨r1, s1⟩
    rw [h1] at hev
    have hx := ap_many xs vs env extra g s r1 s1 B (fun i => op_gbag o i + D i)
      hl ha hv hs hst (fun i => by have := hb i; (try dsimp only); omega) h1
    have hA := (free_many F.ok c rb hr xs vs g hs ha hst.gsg).2.2.1
    cases r1 with
    | Rerr e =>
      cases hev
      exact ⟨hx.1.skip _ (fun i => Nat.le_refl _) (F.ok.kop o _ _ (ks_reverse hA) hx.1.gsg).2
        (look_cases (F.lookop o _ _)), hx.2.1, fun w hw => by cases hw⟩
    | Rval ws => exact op_ok F o hx.1 (fun i => Nat.le_refl _) (hx.2.2 ws rfl) hA hx.2.1 hev
  case App t l x xs =>
    rw [ev_app] at hev
    have hs := (de.2.2.2.2.2.2.2.1 _ _ _ _).mp hs
    simp only [set_globals, BAG_UNION] at hb
    have hg : (clos_known.Aux.one c rb (closLang.App t l x xs) vs g).2 =
        (clos_known.Aux.one c rb x vs (clos_known.Aux.many c rb xs vs g).2).2 := by
      simp only [clos_known.Aux.one]
      split <;> rfl
    rw [hg]
    split at hev
    · rename_i hlen
      rcases h1 : evaluate (xs, env ++ extra, s) with ⟨r1, s1⟩
      rw [h1] at hev
      have hx := ap_many xs vs env extra g s r1 s1 B (fun i => set_globals x i + D i)
        hl ha hv hs.2 hst (fun i => by have := hb i; (try dsimp only); omega) h1
      cases r1 with
      | Rerr e =>
        cases hev
        exact ⟨skip_one F c rb hr hrv x vs ha hs.1 hx.1 (fun i => Nat.le_refl _), hx.2.1,
          fun w hw => by cases hw⟩
      | Rval ws =>
        simp only [bindR] at hev
        rcases h2 : evaluate ([x], env ++ extra, s1) with ⟨r2, s2⟩
        rw [h2] at hev
        have hf := ap_one x vs env extra _ s1 r2 s2 _ D hl ha hv hs.1 hx.1 (fun i => Nat.le_refl _) h2
        cases r2 with
        | Rerr e => cases hev; exact ⟨hf.1, hf.2.1, fun w hw => by cases hw⟩
        | Rval us =>
          obtain ⟨u, rfl⟩ := ev_single h2
          simp only [HD] at hev
          have hq := F.appl l u ws s2 hf.1.sgc hf.2.1.1 hx.2.1
          rw [hev] at hq
          refine ⟨hf.1.quiet hq, hq.2.1, ?_⟩
          intro w hw
          subst hw
          simp only [clos_known.Aux.one]
          split
          · exact F.other _
          · exact F.other _
          · rename_i b hd
            have hA := (free_many F.ok c rb hr xs vs g hs.2 ha hst.gsg).2.2.1
            have hln := inline_none hd
            subst hln
            obtain ⟨m, z, hm⟩ := inline_clos hd
            have hR := hf.2.2 u rfl
            obtain ⟨env', rfl⟩ := F.inv m xs.length b z u (hm ▸ hR)
            have hub := (vsgc_free_def.1 _ _ _ _ _).mp hf.2.1.1
            have hwl : ws.length = xs.length := (evaluate_IMP_LENGTH h1).symm
            cases ws with
            | nil => simp only [List.length_nil, LENGTH] at hwl hlen; omega
            | cons a as =>
              rw [ev_app_cons, full_closure _ _ _ _ _ _ hwl hlen] at hev
              split at hev
              · cases hev
              · rename_i he
                split at he <;> cases he
              · rename_i e1 env1 rest he
                split at he
                · cases he
                  split at hev
                  · cases hev
                  · rcases h3 : evaluate ([b], (a :: as) ++ env',
                      dec_clock (LENGTH (a :: as) - LENGTH ([] : List v)) s2) with ⟨r3, s3⟩
                    rw [h3] at hev
                    cases r3 with
                    | Rerr e => cases hev
                    | Rval qs =>
                      obtain ⟨q, rfl⟩ := ev_single h3
                      simp only [bindR, HD, ev_app_nil] at hev
                      cases hev
                      exact hrv b _ (a :: as) env' _ _ w _ hub.1 (hx.2.2 _ rfl) hA
                        (ks_append hx.2.1 hub.2.2) ((hf.1.mono fun i => Nat.zero_le _).clock _) h3
                · cases he
    · cases hev
      exact ⟨skip_one F c rb hr hrv x vs ha hs.1
        (skip_many F c rb hr hrv xs vs ha hs.2 hst (D := fun i => set_globals x i + D i)
          (fun i => by have := hb i; (try dsimp only); omega)) (fun i => Nat.le_refl _), True.intro, fun w hw => by cases hw⟩
termination_by sizeOf e

theorem ap_many (es : List exp) (vs : List val_approx) (env extra : List v) (g : KG) (s : state κ φ)
    (r : result (List v) v) (s' : state κ φ) (B D : Nat → Nat)
    (hl : LIST_REL R vs env) (ha : EVERY A vs) (hv : EVERY vsgc_free (env ++ extra)) (hs : EVERY esgc_free es)
    (hst : St R A s g B) (hb : ∀ i, elist_globals es i + D i ≤ B i)
    (hev : evaluate (es, env ++ extra, s) = (r, s')) :
    St R A s' (clos_known.Aux.many c rb es vs g).2 D ∧ rsgc_free r ∧
      ∀ ws, r = Rval ws → LIST_REL R ((clos_known.Aux.many c rb es vs g).1.map Prod.snd) ws := by
  cases es with
  | nil =>
    rw [ev_nil] at hev
    cases hev
    exact ⟨hst.mono fun i => by have := hb i; (try dsimp only); omega, True.intro, fun w hw => by cases hw; trivial⟩
  | cons x xs =>
    simp only [elist_globals, BAG_UNION] at hb
    simp only [clos_known.Aux.many]
    rcases h1 : evaluate ([x], env ++ extra, s) with ⟨r1, s1⟩
    have hx := ap_one x vs env extra g s r1 s1 B (fun i => elist_globals xs i + D i)
      hl ha hv hs.1 hst (fun i => by have := hb i; (try dsimp only); omega) h1
    cases xs with
    | nil =>
      rw [h1] at hev
      cases hev
      refine ⟨hx.1.mono fun i => Nat.le_add_left _ _, hx.2.1, fun ws hw => ?_⟩
      subst hw
      obtain ⟨u, rfl⟩ := ev_single h1
      exact ⟨hx.2.2 u rfl, True.intro⟩
    | cons y ys =>
      rw [ev_cons, h1] at hev
      cases r1 with
      | Rerr e =>
        cases hev
        exact ⟨skip_many F c rb hr hrv (y::ys) vs ha hs.2 hx.1 (fun i => Nat.le_refl _), hx.2.1,
          fun w hw => by cases hw⟩
      | Rval us =>
        simp only [bindR] at hev
        rcases h2 : evaluate (y::ys, env ++ extra, s1) with ⟨r2, s2⟩
        rw [h2] at hev
        have hy := ap_many (y::ys) vs env extra _ s1 r2 s2 _ D hl ha hv hs.2 hx.1 (fun i => Nat.le_refl _) h2
        obtain ⟨u, rfl⟩ := ev_single h1
        cases r2 with
        | Rerr e => cases hev; exact ⟨hy.1, hy.2.1, fun w hw => by cases hw⟩
        | Rval ws =>
          cases hev
          exact ⟨hy.1, ⟨hx.2.1.1, hy.2.1⟩, fun w hw => by cases hw; exact ⟨hx.2.2 u rfl, hy.2.2 ws rfl⟩⟩
termination_by sizeOf es
end
end main

theorem known_ap (F : Facts R A κ φ) :
    ∀ k (c : config) es vs env extra g (s : state κ φ) r s' B D, c.inline_factor = k →
      LIST_REL R vs env → EVERY A vs → EVERY vsgc_free (env ++ extra) → EVERY esgc_free es →
      St R A s g B → (∀ i, elist_globals es i + D i ≤ B i) →
      evaluate (es, env ++ extra, s) = (r, s') →
      St R A s' (known c es vs g).2 D ∧ rsgc_free r ∧
        ∀ ws, r = Rval ws → LIST_REL R ((known c es vs g).1.map Prod.snd) ws := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro c es vs env extra g s r s' B D hc hl ha hv hs hst hb hev
    unfold known
    refine ap_many F c _ ?_ ?_ es vs env extra g s r s' B D hl ha hv hs hst hb hev
    · intro b vs g hb hv hg
      split
      · exact ⟨hb, F.ok.other⟩
      · have hh := known_free F.ok _ (dec_inline_factor c) [b] vs g rfl
          ⟨set_globals_empty_esgc_free hb, True.intro⟩ hv hg
        obtain ⟨e', apx, g', he⟩ := known_sing (dec_inline_factor c) b vs g
        rw [he] at hh ⊢
        refine ⟨bag_zero fun i => ?_, hh.2.2.1.1⟩
        have := hh.1 i
        simp only [List.map_cons, List.map_nil, elist_globals, BAG_UNION, EMPTY_BAG, hb] at this
        change set_globals e' i = 0
        omega
    · intro b vs env extra g s w s' hb hl ha hv hst hev
      split
      · exact F.other w
      · have hh := ih _ (by simp only [dec_inline_factor]; omega) (dec_inline_factor c) [b] vs env extra g s _ s'
          (fun _ => 0) (fun _ => 0) rfl hl ha hv ⟨set_globals_empty_esgc_free hb, True.intro⟩ hst
          (fun i => by simp [elist_globals, hb, BAG_UNION, EMPTY_BAG]) hev
        obtain ⟨e', apx, g', he⟩ := known_sing (dec_inline_factor c) b vs g
        rw [he] at hh ⊢
        exact (hh.2.2 _ rfl).1

end Aux.M10PartB
