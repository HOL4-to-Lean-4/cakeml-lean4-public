import CakeML.Compiler.Backend.ClosKnown

open Classical
noncomputable section
namespace clos_knownProps
end clos_knownProps
namespace Aux.M10PartC
open HOL clos_known
theorem approxInd {P : val_approx → Prop}
    (h : ∀ a, (∀ t xs, a = Tuple t xs → ∀ x ∈ xs, P x) → P a) (a : val_approx) : P a := by
  induction a using (_root_.measure (fun x : val_approx => sizeOf x)).wf.induction with
  | h a ih =>
    apply h
    rintro t xs rfl x hx
    apply ih
    change sizeOf x < sizeOf (Tuple t xs)
    have := List.sizeOf_lt_of_mem hx
    simp; omega

theorem mergesLen (xs ys : List val_approx) (e : xs.length = ys.length) :
    (clos_known.Aux.merges xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [clos_known.Aux.merges]
  | cons x xs ih => cases ys <;> simp_all [clos_known.Aux.merges]

end Aux.M10PartC
namespace clos_knownProps
open Aux.M10PartC
open HOL clos_known
set_option maxHeartbeats 4000000

/- HOL4: Definition subapprox_def:
  subapprox a1 a2 ⇔ merge a1 a2 = a2 -/
def subapprox (x y : val_approx) := merge x y = y
/- HOL4: Overload "◁" = subapprox -/
scoped infix:50 " ◁ " => subapprox
/- HOL4: Definition better_definedg_def:
  better_definedg g1 g2 ⇔
    ∀k. k ∈ domain g1 ⇒ k ∈ domain g2 ∧ THE (lookup k g1) ◁ THE (lookup k g2) -/
def better_definedg (g h : spt val_approx) :=
  ∀ k, k ∈ sptree.domain g → k ∈ sptree.domain h ∧ subapprox (THE (sptree.lookup k g)) (THE (sptree.lookup k h))

open scoped backend_common
open closLang (Tick)

/- HOL4: merge Other a = Other ∧ merge a Other = Other -/
theorem merge_Other :
    ∀ a, merge Other a = Other ∧ merge a Other = Other := by
  intro a; cases a <;> simp [clos_known.merge]

/- HOL4: merge a Impossible = a -/
theorem merge_Impossible :
    ∀ a, merge a Impossible = a := by
  intro a; cases a <;> simp [clos_known.merge]

/- HOL4: ∀a1 a2. merge a1 a2 = merge a2 a1 -/
theorem merge_comm :
    ∀ a1 a2, clos_known.merge a1 a2 = clos_known.merge a2 a1 := by
  intro a
  induction a using approxInd with
  | h a ih =>
    intro b
    cases a <;> cases b <;> simp [clos_known.merge] <;> try (split <;> split <;> grind)
    rename_i t xs u ys
    specialize ih t xs rfl
    split <;> split <;> try grind
    have : t = u := by grind
    subst u
    congr 1
    rename_i h1 h2
    clear h1 h2
    induction xs generalizing ys with
    | nil => cases ys <;> rfl
    | cons x xs hi =>
      cases ys with
      | nil => rfl
      | cons y ys => rw [Aux.merges, Aux.merges, ih x (by simp) y, hi ys (fun z hz => ih z (by simp [hz]))]

/- HOL4: ∀a1 a2 a3. merge a1 (merge a2 a3) = merge (merge a1 a2) a3 -/
theorem merge_assoc :
    ∀ a1 a2 a3, merge a1 (merge a2 a3) = merge (merge a1 a2) a3 := by
  have left (x y : val_approx) : x ≠ Impossible → y ≠ Impossible →
      (∀ t xs, x ≠ Tuple t xs) → clos_known.merge x y = if x = y then x else Other := by
    intro hx hy hn
    cases x <;> cases y <;> first | contradiction | (exact False.elim (hn _ _ rfl)) | rfl
  have test (x y z : val_approx) (hx : x ≠ Impossible) (hy : y ≠ Impossible)
      (hz : z ≠ Impossible) (ho : z ≠ Other) (hn : ∀ t xs, z ≠ Tuple t xs) :
      clos_known.merge x y ≠ Impossible ∧ (clos_known.merge x y = z ↔ x = z ∧ y = z) := by
    cases x <;> cases y <;> try contradiction
    all_goals rw [clos_known.merge] <;> (try split) <;> grind
  have atom (x y z : val_approx) (hx : x ≠ Impossible) (hy : y ≠ Impossible)
      (hz : z ≠ Impossible) (ho : x ≠ Other) (hn : ∀ t xs, x ≠ Tuple t xs) :
      clos_known.merge x (clos_known.merge y z) = clos_known.merge (clos_known.merge x y) z := by
    obtain ⟨h,k⟩ := test y z x hy hz hx ho hn
    rw [left x _ hx h hn, left x y hx hy hn]
    split <;> split <;> first | grind | rw [left x z hx hz hn]; split <;> grind | rw [(merge_Other z).1]
  intro a
  induction a using approxInd with
  | h a ih =>
    intro b c
    by_cases ha : a = Impossible
    · subst a; simp [clos_known.merge]
    by_cases hb : b = Impossible
    · subst b; rw [merge_Impossible,clos_known.merge]
    by_cases hc : c = Impossible
    · subst c; rw [merge_Impossible,merge_Impossible]
    by_cases ao : a = Other
    · subst a; simp [(merge_Other _).1]
    by_cases co : c = Other
    · subst c; simp [(merge_Other _).2]
    by_cases bo : b = Other
    · subst b; simp [(merge_Other _).1,(merge_Other _).2]
    by_cases h : ∀ t xs, a ≠ Tuple t xs
    · exact atom a b c ha hb hc ao h
    by_cases k : ∀ t xs, c ≠ Tuple t xs
    · rw [merge_comm b c,merge_comm a _,merge_comm _ c, merge_comm a b]
      exact (atom c b a hc hb ha co k).symm
    simp only [ne_eq,not_forall,not_not] at h k
    obtain ⟨t,xs,rfl⟩ := h
    obtain ⟨v,zs,rfl⟩ := k
    by_cases h : ∀ t xs, b ≠ Tuple t xs
    · rw [merge_comm (Tuple t xs) b, left b _ hb hc h, left b _ hb ha h,
        if_neg (h v zs), if_neg (h t xs), (merge_Other _).1, (merge_Other _).2]
    simp only [ne_eq,not_forall,not_not] at h
    obtain ⟨u,ys,rfl⟩ := h
    specialize ih t xs rfl
    have assoc (xs ys zs : List val_approx)
        (h : ∀ x ∈ xs, ∀ b c, clos_known.merge x (clos_known.merge b c) =
          clos_known.merge (clos_known.merge x b) c) :
        Aux.merges xs (Aux.merges ys zs) = Aux.merges (Aux.merges xs ys) zs := by
      induction xs generalizing ys zs with
      | nil => simp [Aux.merges]
      | cons x xs hi =>
        cases ys <;> cases zs <;> simp [Aux.merges, h x (by simp),
          hi _ _ (fun z hz => h z (by simp [hz]))]
    have a := mergesLen xs ys
    have b := mergesLen ys zs
    have d := assoc xs ys zs ih
    conv => lhs; arg 2; rw [clos_known.merge]
    conv => rhs; arg 1; rw [clos_known.merge]
    (repeat' split) <;> simp only [clos_known.merge] <;> (repeat' split) <;> grind
  

/- HOL4: merge a a = a -/
theorem merge_idem :
    ∀ a, merge a a = a := by
  intro a
  induction a using approxInd with
  | h a ih =>
    cases a <;> simp [clos_known.merge]
    rename_i t xs
    specialize ih t xs rfl
    induction xs with
    | nil => rfl
    | cons x xs hi =>
      rw [Aux.merges, ih x (by simp), hi (fun z hz => ih z (by simp [hz]))]

/- HOL4: a ◁ a -/
theorem subapprox_refl :
    ∀ a, a ◁ a := by
  exact merge_idem

/- HOL4: a1 ◁ a2 ∧ a2 ◁ a3 ⇒ a1 ◁ a3 -/
theorem subapprox_trans :
    ∀ a1 a2 a3, a1 ◁ a2 ∧ a2 ◁ a3 → a1 ◁ a3 := by
  rintro a b c ⟨h,k⟩
  unfold subapprox at *
  rw [← k, merge_assoc, h]

/- HOL4: a1 ◁ a2 ∧ a2 ◁ a1 ⇒ a1 = a2 -/
theorem subapprox_antisym :
    ∀ a1 a2, a1 ◁ a2 ∧ a2 ◁ a1 → a1 = a2 := by
  rintro a b ⟨h,k⟩
  exact k.symm.trans ((merge_comm b a).trans h)

/- HOL4: a ◁ merge a b ∧ a ◁ merge b a -/
theorem subapprox_merge :
    ∀ a b, a ◁ merge a b ∧ a ◁ merge b a := by
  intro a b
  unfold subapprox
  rw [merge_comm b a, merge_assoc, merge_idem]
  exact ⟨rfl,rfl⟩

/- HOL4: (Other ◁ a ⇔ (a = Other)) ∧ a ◁ Other -/
theorem subapprox_Other :
    ∀ a, (Other ◁ a ↔ a = Other) ∧ a ◁ Other := by
  intro a
  simp [subapprox, (merge_Other a).1,(merge_Other a).2,eq_comm]

/- HOL4: (a ◁ Int i ⇔ a = Int i ∨ a = Impossible) ∧
   (Int i ◁ a ⇔ a = Int i ∨ a = Other) -/
theorem subapprox_Int :
    ∀ a i, (a ◁ val_approx.Int i ↔ a = val_approx.Int i ∨ a = Impossible) ∧ (val_approx.Int i ◁ a ↔ a = val_approx.Int i ∨ a = Other) := by
  intro a i
  cases a <;> simp [subapprox,clos_known.merge] <;> split <;> grind

/- HOL4: (a ◁ ClosNoInline m n ⇔ a = ClosNoInline m n ∨ a = Impossible) ∧
   (ClosNoInline m n ◁ a ⇔ a = ClosNoInline m n ∨ a = Other) -/
theorem subapprox_ClosNoInline :
    ∀ a m n, (a ◁ ClosNoInline m n ↔ a = ClosNoInline m n ∨ a = Impossible) ∧
      (ClosNoInline m n ◁ a ↔ a = ClosNoInline m n ∨ a = Other) := by
  intro a m n
  cases a <;> simp [subapprox,clos_known.merge] <;> split <;> grind

/- HOL4: (a ◁ Clos m n e s ⇔ a = Clos m n e s ∨ a = Impossible) ∧
   (Clos m n e s ◁ a ⇔ a = Clos m n e s ∨ a = Other) -/
theorem subapprox_Clos :
    ∀ a m n e s, (a ◁ Clos m n e s ↔ a = Clos m n e s ∨ a = Impossible) ∧ (Clos m n e s ◁ a ↔ a = Clos m n e s ∨ a = Other) := by
  intro a m n e s
  cases a <;> simp [subapprox,clos_known.merge] <;> split <;> grind

/- HOL4: (a ◁ Impossible ⇔ a = Impossible) ∧ Impossible ◁ a -/
theorem subapprox_Impossible :
    ∀ a, (a ◁ Impossible ↔ a = Impossible) ∧ Impossible ◁ a := by
  intro a; cases a <;> simp [subapprox, clos_known.merge]

/- HOL4: Tuple tg1 as1 ◁ Tuple tg2 as2 ⇔ tg1 = tg2 ∧ LIST_REL subapprox as1 as2 -/
theorem subapprox_Tuple :
    ∀ tg1 as1 tg2 as2, Tuple tg1 as1 ◁ Tuple tg2 as2 ↔ tg1 = tg2 ∧ LIST_REL subapprox as1 as2 := by
  intro t xs u ys
  have eq (xs ys : List val_approx) :
      LIST_REL subapprox xs ys ↔ xs.length = ys.length ∧ Aux.merges xs ys = ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp [LIST_REL, Aux.merges]
    | cons x xs ih =>
      cases ys <;> simp [LIST_REL,ih,Aux.merges,subapprox] <;> grind
  rw [eq,subapprox,clos_known.merge]
  split <;> simp_all <;> grind

/- HOL4: better_definedg g g -/
theorem better_definedg_refl :
    ∀ g, better_definedg g g := by
  exact fun _ _ h => ⟨h,subapprox_refl _⟩

/- HOL4: better_definedg g1 g2 ∧ better_definedg g2 g3 ⇒ better_definedg g1 g3 -/
theorem better_definedg_trans :
    ∀ g1 g2 g3, better_definedg g1 g2 ∧ better_definedg g2 g3 → better_definedg g1 g3 := by
  rintro a b c ⟨hab,hbc⟩ k hk
  obtain ⟨hb,x⟩ := hab k hk
  obtain ⟨hc,y⟩ := hbc k hb
  exact ⟨hc,subapprox_trans _ _ _ ⟨x,y⟩⟩

/- HOL4: known_op opn apxs g0 = (a,g) ⇒ better_definedg g0 g -/
theorem known_op_better_definedg :
    ∀ opn apxs g0 a g, known_op opn apxs g0 = (a,g) → better_definedg g0 g := by
  intro op args g a f h
  unfold known_op at h
  split at h <;> try (cases h; exact better_definedg_refl _)
  · cases h
    intro k hk
    obtain ⟨v,hv⟩ := (Aux.mem_domain _ _).mp hk
    rw [Aux.mem_domain, Aux.lookup_insert, hv]
    split
    · subst_vars
      simp [hv,THE, (subapprox_merge _ _).1]
    · simp [subapprox_refl]
  · split at h <;> cases h <;> exact better_definedg_refl _

/- HOL4: ∀c es apxs g0 alist g.
     known c es apxs g0 = (alist, g) ⇒ better_definedg g0 g -/
theorem known_better_definedg :
    ∀ c es apxs g0 alist g, known c es apxs g0 = (alist,g) → better_definedg g0 g := by
  intro c es vs g al f h
  rw [known] at h
  have tr {g h k} (a : better_definedg g h) (b : better_definedg h k) :=
    better_definedg_trans _ _ _ ⟨a,b⟩
  have many (r : Aux.Inline) (xs : List closLang.exp) (v : Aux.V) (s : Aux.G) :
      better_definedg s (Aux.many c r xs v s).2 := by
    apply Aux.many.induct c r
      (motive_1 := fun x v s => better_definedg s (Aux.one c r x v s).2)
      (motive_3 := fun xs v s => better_definedg s (Aux.many c r xs v s).2)
      (motive_2 := fun _ _ _ => True)
    all_goals intros
    all_goals try trivial
    all_goals try simp_all only [Aux.one, Aux.many]
    all_goals try first | assumption | apply better_definedg_refl |
      (apply tr (by assumption) (by assumption))
    case case2 => rename_i a b d; exact tr (tr a b) d
    case case8 => rename_i e a; exact tr a (known_op_better_definedg _ _ _ _ _ e)
  rw [← show (Aux.many c _ es vs g).2 = f from congrArg Prod.snd h]
  apply many

/- HOL4: (!t tc e. mk_Ticks t tc 0 e = e) /\
   (!t tc n e. mk_Ticks t tc (SUC n) e = mk_Ticks t (tc + 1) n (Tick (t§tc) e)) -/
theorem mk_Ticks_alt :
    (∀ t tc e, mk_Ticks t tc 0 e = e) ∧ ∀ t tc n e, mk_Ticks t tc (Nat.succ n) e = mk_Ticks t (tc + 1) n (Tick (t § tc) e) := by
  constructor <;> intros <;> rfl

end clos_knownProps
