import CakeML.Candle.Overloading.Syntax.HolSyntaxRenaming
import CakeML.Candle.Overloading.Syntax.HolSyntaxExtra
import CakeML.Prelude.Toto
import CakeML.Characteristic.CfDiv

/- Helper lemmas for HolSyntaxRenamingTyvar. -/

noncomputable section
open Classical
namespace Aux.M15PartD
open HOL mlstring holSyntaxRenaming overloading_holSyntax
open holSyntaxLib overloading_holSyntaxExtra
open _root_.Aux _root_.Aux.M5PartC _root_.Aux.M6PartB

/-! ### Lists -/

theorem mem_FILTER {α : Type} {P : α → Prop} {l : List α} {x : α} :
    x ∈ FILTER P l ↔ x ∈ l ∧ P x := by
  rw [FILTER_eq]; simp

theorem set_mem {α : Type} {a b : List α} (h : LIST_TO_SET a = LIST_TO_SET b) (x : α) :
    x ∈ a ↔ x ∈ b := Iff.of_eq (congrFun h x)

theorem mem_inter {α : Type} {xs ys : List α} {x : α} :
    x ∈ misc.list_inter xs ys ↔ x ∈ xs ∧ x ∈ ys := by
  unfold misc.list_inter; rw [mem_FILTER]; exact And.comm

theorem mem_compl {α : Type} {a b : List α} {x : α} :
    x ∈ list_complement a b ↔ x ∈ a ∧ x ∉ b := by
  unfold list_complement; rw [mem_FILTER]

theorem mem_INSERT {α : Type} {x y : α} {l : List α} :
    x ∈ LIST_INSERT y l ↔ x = y ∨ x ∈ l := by
  unfold LIST_INSERT
  split
  · rename_i h
    constructor
    · exact Or.inr
    · rintro (rfl | h')
      · exact h
      · exact h'
  · simp

theorem mem_UNION {α : Type} {x : α} {a b : List α} :
    x ∈ LIST_UNION a b ↔ x ∈ a ∨ x ∈ b := by
  induction a with
  | nil => simp [LIST_UNION, FOLDR]
  | cons y a ih =>
    have e : LIST_UNION (y :: a) b = LIST_INSERT y (LIST_UNION a b) := rfl
    rw [e, mem_INSERT, ih, List.mem_cons, or_assoc]

theorem mem_nub {α : Type} {x : α} {l : List α} : x ∈ nub l ↔ x ∈ l := by
  induction l with
  | nil => simp [nub]
  | cons y l ih =>
    unfold nub
    split
    · rename_i h
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · exact h
        · exact h'
    · rw [List.mem_cons, List.mem_cons, ih]

theorem nodup_nub {α : Type} (l : List α) : (nub l).Nodup := by
  induction l with
  | nil => simp [nub]
  | cons y l ih =>
    unfold nub
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun m => h (mem_nub.mp m), ih⟩

theorem length_nub_le {α : Type} (l : List α) : (nub l).length ≤ l.length := by
  induction l with
  | nil => simp [nub]
  | cons y l ih =>
    unfold nub
    split <;> simp <;> omega

theorem nodup_of_length_nub {α : Type} (l : List α) (h : (nub l).length = l.length) :
    l.Nodup := by
  induction l with
  | nil => simp
  | cons y l ih =>
    unfold nub at h
    have := length_nub_le l
    split at h
    · simp at h; omega
    · rename_i hn
      simp at h
      exact List.nodup_cons.mpr ⟨hn, ih h⟩

theorem pair_unique {α β γ : Type} (f : α × β → γ) {l : List (α × β)} (h : (l.map f).Nodup)
    {x y : α × β} (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx1 <;> rcases List.mem_cons.mp hy with rfl | hy1
    · rfl
    · exact absurd (List.mem_map.mpr ⟨y, hy1, e.symm⟩) h.1
    · exact absurd (List.mem_map.mpr ⟨x, hx1, e⟩) h.1
    · exact ih h.2 hx1 hy1

theorem nodup_map_inj {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun m => ?_, ih h.2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp m
    exact h.1 (hf _ _ e ▸ hb)

theorem mem_swap {α β : Type} {a : α} {b : β} {s : List (α × β)} :
    (b, a) ∈ s.map SWAP ↔ (a, b) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨c, d⟩, hm, e⟩ := List.mem_map.mp h
    simp only [SWAP, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact hm
  · intro h; exact List.mem_map.mpr ⟨_, h, rfl⟩

theorem fst_swap {α β : Type} (s : List (α × β)) : (s.map SWAP).map Prod.fst = s.map Prod.snd := by
  simp [SWAP]

theorem snd_swap {α β : Type} (s : List (α × β)) : (s.map SWAP).map Prod.snd = s.map Prod.fst := by
  simp [SWAP]

theorem mem_fst {α β : Type} {a : α} {s : List (α × β)} :
    a ∈ s.map Prod.fst ↔ ∃ b, (a, b) ∈ s := by
  simp

theorem mem_snd {α β : Type} {b : β} {s : List (α × β)} :
    b ∈ s.map Prod.snd ↔ ∃ a, (a, b) ∈ s := by
  simp

/-- `ALOOKUP` with distinct keys is membership. -/
theorem lookup_iff {α β : Type} {s : List (α × β)} (h : (s.map Prod.fst).Nodup) (x : α) (v : β) :
    ALOOKUP s x = some v ↔ (x, v) ∈ s := by
  constructor
  · exact ALOOKUP_some_mem s x v
  · intro m
    cases e : ALOOKUP s x with
    | none => exact absurd (mem_fst.mpr ⟨v, m⟩) ((ALOOKUP_none_iff s x).mp e)
    | some w =>
      have := pair_unique Prod.fst h (ALOOKUP_some_mem s x w e) m rfl
      simp only [Prod.mk.injEq, true_and] at this
      rw [this]

theorem even_iff (n : Nat) : EVEN n ↔ n % 2 = 0 := by
  induction n with
  | zero => simp [EVEN]
  | succ n ih => simp only [EVEN, ih]; omega

theorem swap_even {α : Type} : ∀ (n : Nat) (s : List (α × α)), s.length = n → s.Nodup →
    (∀ p ∈ s, p.1 ≠ p.2) → (∀ a b, (a, b) ∈ s → (b, a) ∈ s) → n % 2 = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hl nd ne cl
    cases s with
    | nil => simp at hl; omega
    | cons p t =>
      obtain ⟨a, b⟩ := p
      have hab : a ≠ b := ne (a, b) (by simp)
      have hm : (b, a) ∈ t := by
        have := cl a b (by simp)
        rcases List.mem_cons.mp this with e | h
        · simp only [Prod.mk.injEq] at e; exact absurd e.2 hab
        · exact h
      obtain ⟨l, r, rfl⟩ := List.append_of_mem hm
      simp only [List.nodup_cons, List.mem_append, List.mem_cons, not_or, List.nodup_append] at nd
      simp only [List.length_cons, List.length_append] at hl
      have := ih (n - 2) (by omega) (l ++ r) (by simp; omega)
        (by
          rw [List.nodup_append]
          exact ⟨nd.2.1, nd.2.2.1.2, fun x hx y hy => nd.2.2.2 x hx y (Or.inr hy)⟩)
        (fun p hp => ne p (by
          rcases List.mem_append.mp hp with h | h <;> simp [h]))
        (by
          intro c d hcd
          have h1 : (c, d) ∈ (a, b) :: (l ++ (b, a) :: r) := by
            rcases List.mem_append.mp hcd with h | h <;> simp [h]
          have h2 := cl c d h1
          have n1 : (d, c) ≠ (a, b) := by
            intro e
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            rcases List.mem_append.mp hcd with h | h
            · exact nd.2.2.2 _ h _ (Or.inl rfl) rfl
            · exact nd.2.2.1.1 h
          have n2 : (d, c) ≠ (b, a) := by
            intro e
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            rcases List.mem_append.mp hcd with h | h
            · exact nd.1.1 h
            · exact nd.1.2.2 h
          rcases List.mem_cons.mp h2 with e | h2
          · exact absurd e n1
          · rcases List.mem_append.mp h2 with h | h
            · exact List.mem_append.mpr (Or.inl h)
            · rcases List.mem_cons.mp h with e | h
              · exact absurd e n2
              · exact List.mem_append.mpr (Or.inr h))
      omega

/-! ### `REV_ASSOCD` -/

theorem ra_mem {α β : Type} {s : List (α × β)} (h : (s.map Prod.snd).Nodup) {a : α} {b : β}
    (m : (a, b) ∈ s) (d : α) : REV_ASSOCD b s d = a := by
  induction s with
  | nil => cases m
  | cons p s ih =>
    rw [List.map_cons, List.nodup_cons] at h
    unfold REV_ASSOCD
    split
    · rename_i e
      rcases List.mem_cons.mp m with rfl | m
      · rfl
      · exact absurd (e ▸ mem_snd.mpr ⟨a, m⟩) h.1
    · rename_i e
      rcases List.mem_cons.mp m with rfl | m
      · exact absurd rfl e
      · exact ih h.2 m

theorem ra_not {α β : Type} {s : List (α × β)} {b : β} (h : b ∉ s.map Prod.snd) (d : α) :
    REV_ASSOCD b s d = d := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    unfold REV_ASSOCD
    rw [if_neg (Ne.symm h.1)]
    exact ih h.2

theorem ra_append {α β : Type} (s t : List (α × β)) (b : β) (d : α) :
    REV_ASSOCD b (s ++ t) d = if b ∈ s.map Prod.snd then REV_ASSOCD b s d else REV_ASSOCD b t d := by
  induction s with
  | nil => simp
  | cons p s ih =>
    simp only [List.cons_append, REV_ASSOCD, ih, List.map_cons, List.mem_cons]
    by_cases e : p.2 = b
    · simp [e]
    · simp [e, Ne.symm e]

theorem ra_filter {α β : Type} (P : β → Prop) (s : List (α × β)) (b : β) (d : α) (h : P b) :
    REV_ASSOCD b (FILTER (fun x => P x.2) s) d = REV_ASSOCD b s d := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    unfold FILTER
    split
    · simp only [REV_ASSOCD, ih]
    · rename_i hn
      have e : p.2 ≠ b := fun e => hn (e ▸ h)
      simp only [REV_ASSOCD, if_neg e, ih]

/-! ### Type substitution -/

theorem ts_var (s : Subst) (x : mlstring) :
    TYPE_SUBST s (Tyvar x) = REV_ASSOCD (Tyvar x) s (Tyvar x) := by
  rw [TYPE_SUBST]

theorem ts_app (s : Subst) (n : mlstring) (ts : List type) :
    TYPE_SUBST s (Tyapp n ts) = Tyapp n (ts.map (TYPE_SUBST s)) := by
  rw [TYPE_SUBST]

/-- Two substitutions that are inverse on variables are inverse on types. -/
theorem ts_inverse (s t : Subst)
    (h : ∀ x, TYPE_SUBST t (TYPE_SUBST s (Tyvar x)) = Tyvar x) (ty : type) :
    TYPE_SUBST t (TYPE_SUBST s ty) = ty := by
  induction ty using M14PartA.tyInd with
  | var a => exact h a
  | app n ts ih =>
    rw [ts_app, ts_app, List.map_map]
    congr 1
    conv => rhs; rw [← List.map_id ts]
    exact List.map_congr_left ih

theorem ts_congr (s t : Subst) (ty : type)
    (h : ∀ x, x ∈ tyvars ty → TYPE_SUBST s (Tyvar x) = TYPE_SUBST t (Tyvar x)) :
    TYPE_SUBST s ty = TYPE_SUBST t ty := by
  apply (TYPE_SUBST_tyvars ..).mpr
  intro x hx
  rw [← ts_var, ← ts_var]
  exact (h x hx).symm

theorem ts_id (s : Subst) (ty : type)
    (h : ∀ x, x ∈ tyvars ty → TYPE_SUBST s (Tyvar x) = Tyvar x) : TYPE_SUBST s ty = ty :=
  (TYPE_SUBST_eq_id ty s).mpr h

theorem tyvars_var (x : mlstring) : tyvars (Tyvar x) = [x] := by rw [tyvars]

theorem mem_tyvars_ts (s : Subst) (hs : ∀ x, ∃ a, TYPE_SUBST s (Tyvar x) = Tyvar a) (ty : type)
    (v : mlstring) :
    v ∈ tyvars (TYPE_SUBST s ty) ↔ ∃ x, x ∈ tyvars ty ∧ TYPE_SUBST s (Tyvar x) = Tyvar v := by
  have h := Iff.of_eq (congrFun (tyvars_TYPE_SUBST ty s) v)
  refine Iff.trans h ?_
  constructor
  · rintro ⟨x, hx, hv⟩
    refine ⟨x, hx, ?_⟩
    obtain ⟨a, ha⟩ := hs x
    rw [← ts_var, ha, tyvars_var] at hv
    simp at hv
    rw [ha, hv]
  · rintro ⟨x, hx, hv⟩
    refine ⟨x, hx, ?_⟩
    rw [← ts_var, hv, tyvars_var]
    simp

theorem lr_inl (s : Subst) (ty : type) :
    LR_TYPE_SUBST s (Sum.inl ty) = Sum.inl (TYPE_SUBST s ty) := rfl

theorem lr_const (s : Subst) (n : mlstring) (ty : type) :
    LR_TYPE_SUBST s (Sum.inr (term.Const n ty)) = Sum.inr (term.Const n (TYPE_SUBST s ty)) := by
  simp [LR_TYPE_SUBST, SUM_MAP, INST, INST_CORE, RESULT]

/-- The nodes accepted by `is_const_or_type`, with their type. -/
theorem node_cases {P : type ⊕ term → Prop} (p : type ⊕ term) (h : is_const_or_type p)
    (h1 : ∀ ty, P (Sum.inl ty)) (h2 : ∀ n ty, P (Sum.inr (term.Const n ty))) : P p := by
  rcases p with ty | t
  · exact h1 ty
  · cases t with
    | Const n ty => exact h2 n ty
    | _ => exact absurd h (by simp [is_const_or_type])

theorem fv_inl (ty : type) : FV (Sum.inl ty) = tyvars ty := rfl
theorem fv_const (n : mlstring) (ty : type) : FV (Sum.inr (term.Const n ty)) = tyvars ty := rfl

/-! ### `rename_apart_by` -/

theorem strlen_mem {x : mlstring} {l : List mlstring} (h : x ∈ l) :
    strlen x ≤ MAX_LIST (l.map strlen) :=
  MAX_LIST_MEM_local _ _ (List.mem_map_of_mem h)

theorem snd_rab (chr : HOL.char) (r c : List mlstring) :
    (rename_apart_by chr r c).map Prod.snd = nub (misc.list_inter c r) := by
  unfold rename_apart_by
  simp only [ZIP_eq, COUNT_LIST_eq]
  exact List.map_snd_zip (by simp)

theorem fst_rab (chr : HOL.char) (r c : List mlstring) :
    (rename_apart_by chr r c).map Prod.fst =
      (List.range (nub (misc.list_inter c r)).length).map (fun n => implode (REPLICATE
        ((MAX_LIST (c.map strlen ++ r.map strlen)).succ + n) chr)) := by
  unfold rename_apart_by
  simp only [ZIP_eq, COUNT_LIST_eq]
  exact List.map_fst_zip (by simp)

theorem strlen_rep (n : Nat) (chr : HOL.char) : strlen (implode (REPLICATE n chr)) = n := by
  simp [strlen, REPLICATE_eq]

theorem nodup_fst_rab (chr : HOL.char) (r c : List mlstring) :
    ((rename_apart_by chr r c).map Prod.fst).Nodup := by
  rw [fst_rab]
  apply nodup_map_inj _ _ List.nodup_range
  intro x y h
  have := congrArg strlen h
  rw [strlen_rep, strlen_rep] at this
  omega

theorem nodup_snd_rab (chr : HOL.char) (r c : List mlstring) :
    ((rename_apart_by chr r c).map Prod.snd).Nodup := by
  rw [snd_rab]; exact nodup_nub _

theorem mem_snd_rab {chr : HOL.char} {r c : List mlstring} {x : mlstring} :
    x ∈ (rename_apart_by chr r c).map Prod.snd ↔ x ∈ c ∧ x ∈ r := by
  rw [snd_rab, mem_nub, mem_inter]

theorem strlen_fst_rab {chr : HOL.char} {r c : List mlstring} {x : mlstring}
    (h : x ∈ (rename_apart_by chr r c).map Prod.fst) :
    MAX_LIST ((r ++ c).map strlen) < strlen x := by
  rw [fst_rab] at h
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp h
  rw [strlen_rep, List.map_append, misc.MAX_LIST_APPEND, misc.MAX_LIST_APPEND]
  simp only [MAX_eq]
  omega

theorem fresh_rab {chr : HOL.char} {r c : List mlstring} {x : mlstring}
    (h : x ∈ (rename_apart_by chr r c).map Prod.fst) : x ∉ r ∧ x ∉ c := by
  have g := strlen_fst_rab h
  constructor
  · intro m
    have := strlen_mem (List.mem_append_left c m)
    omega
  · intro m
    have := strlen_mem (List.mem_append_right r m)
    omega

/-! ### Lazy lists -/

theorem ll_none {α : Type} {f : α → Option α} {x : α} (h : f x = none) :
    LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) x = LNIL := by
  rw [unfoldStep]; simp [h, OPTION_MAP]

theorem ll_some {α : Type} {f : α → Option α} {x y : α} (h : f x = some y) :
    LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) x =
      LCONS y (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) y) := by
  conv => lhs; rw [unfoldStep]
  simp [h, OPTION_MAP]

theorem nth_nil {α : Type} (n : Nat) : LNTH n (LNIL : llist α) = none := by
  rw [nthRep, nilRep]

theorem ll_zero {α : Type} (f : α → Option α) (x : α) :
    LNTH 0 (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) x) = f x := by
  cases h : f x with
  | none => rw [ll_none h, nth_nil]
  | some y => rw [ll_some h, nthHead]

theorem nth_mono {α : Type} (ll : llist α) (m n : Nat) (h : m ≤ n) (e : LNTH m ll = none) :
    LNTH n ll = none := by
  rw [nthRep] at e ⊢
  induction h with
  | refl => exact e
  | step _ ih => exact ll.ok _ ih

theorem isSome_iff {α : Type} (o : Option α) : IS_SOME o ↔ ∃ x, o = some x := by
  cases o <;> simp [IS_SOME]

theorem isSome_ne {α : Type} (o : Option α) : IS_SOME o ↔ o ≠ none := by
  cases o <;> simp [IS_SOME]

theorem ll_succ {α : Type} (f : α → Option α) (n : Nat) : ∀ (x y : α),
    LNTH n (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) x) = some y →
    LNTH (n+1) (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) x) = f y := by
  induction n with
  | zero =>
    intro x y h
    rw [ll_zero] at h
    rw [ll_some h, nthCons, ll_zero]
  | succ n ih =>
    intro x y h
    cases e : f x with
    | none => rw [ll_none e, nth_nil] at h; cases h
    | some z =>
      rw [ll_some e, nthCons] at h ⊢
      exact ih z y h

theorem rel_exists {α : Type} {ll : llist α} (h : LFINITE ll) : ∃ n, llength_rel ll n := by
  induction h with
  | nil => exact ⟨0, .nil⟩
  | cons a t _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, .cons a _ _ hn⟩

theorem rel_nth {α : Type} {ll : llist α} {n : Nat} (h : llength_rel ll n) (i : Nat) :
    LNTH i ll = none ↔ n ≤ i := by
  induction h generalizing i with
  | nil => simp [nth_nil]
  | cons a n t _ ih =>
    cases i with
    | zero => simp [nthHead]
    | succ i => rw [nthCons, ih]; omega

theorem len_spec {α : Type} {ll : llist α} (h : LFINITE ll) :
    ∃ n, LLENGTH ll = some n ∧ ∀ i, LNTH i ll = none ↔ n ≤ i := by
  refine ⟨_, by rw [LLENGTH, if_pos h], ?_⟩
  exact rel_nth (Classical.epsilon_spec (rel_exists h))

theorem finite_of_none {α : Type} (n : Nat) : ∀ (ll : llist α), LNTH n ll = none → LFINITE ll := by
  induction n with
  | zero =>
    intro ll h
    rcases splitLL ll with rfl | ⟨a, t, rfl⟩
    · exact .nil
    · rw [nthHead] at h; cases h
  | succ n ih =>
    intro ll h
    rcases splitLL ll with rfl | ⟨a, t, rfl⟩
    · exact .nil
    · rw [nthCons] at h
      exact .cons a _ (ih t h)

theorem lookup_inj {α β : Type} {s : List (α × β)} (h : (s.map Prod.snd).Nodup) {x y : α} {v : β}
    (hx : ALOOKUP s x = some v) (hy : ALOOKUP s y = some v) : x = y := by
  have := pair_unique Prod.snd h (ALOOKUP_some_mem _ _ _ hx) (ALOOKUP_some_mem _ _ _ hy) rfl
  exact congrArg Prod.fst this

/-- If an injective chain repeats, it goes back to its start. -/
theorem ll_cycle {α : Type} (f : α → Option α) (x : α)
    (inj : ∀ a b v, f a = some v → f b = some v → a = b) (k : Nat) :
    ∀ n v, LNTH (n + (k+1)) (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) x) = some v →
      LNTH n (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) x) = some v →
      LNTH k (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) x) = some x := by
  intro n
  induction n with
  | zero =>
    intro v h1 h2
    rw [ll_zero] at h2
    rw [Nat.zero_add] at h1
    cases e : LNTH k (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) x) with
    | none => rw [nth_mono _ k (k+1) (by omega) e] at h1; cases h1
    | some z =>
      rw [ll_succ f k x z e] at h1
      rw [inj z x v h1 h2]
  | succ n ih =>
    intro v h1 h2
    cases e2 : LNTH n (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) x) with
    | none => rw [nth_mono _ n (n+1) (by omega) e2] at h2; cases h2
    | some z =>
      cases e1 : LNTH (n+(k+1)) (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) x) with
      | none => rw [nth_mono _ (n+(k+1)) (n+1+(k+1)) (by omega) e1] at h1; cases h1
      | some w =>
        rw [ll_succ f n x z e2] at h2
        have : n + 1 + (k+1) = n + (k+1) + 1 := by omega
        rw [this, ll_succ f _ x w e1] at h1
        have e := inj w z v h1 h2
        subst e
        exact ih w e1 e2

theorem chain_mem {α : Type} (s : List (α × α)) (x : α) (n : Nat) (v : α)
    (h : LNTH n (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s) x) = some v) :
    v ∈ s.map Prod.snd := by
  cases n with
  | zero => rw [ll_zero] at h; exact mem_snd.mpr ⟨x, ALOOKUP_some_mem _ _ _ h⟩
  | succ n =>
    cases e : LNTH n (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s) x) with
    | none => rw [nth_mono _ n (n+1) (by omega) e] at h; cases h
    | some z =>
      rw [ll_succ _ n x z e] at h
      exact mem_snd.mpr ⟨z, ALOOKUP_some_mem _ _ _ h⟩

theorem chain_finite {α : Type} [Nonempty α] (s : List (α × α)) (x : α)
    (nd : (s.map Prod.snd).Nodup) (hx : x ∉ s.map Prod.snd) :
    LFINITE (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s) x) := by
  apply Classical.byContradiction
  intro inf
  have some_all : ∀ n, ∃ v, LNTH n (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s) x) = some v := by
    intro n
    cases e : LNTH n (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s) x) with
    | none => exact absurd (finite_of_none n _ e) inf
    | some v => exact ⟨v, rfl⟩
  let g := fun n => Classical.choose (some_all n)
  have hg : ∀ n, LNTH n (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s) x) = some (g n) :=
    fun n => Classical.choose_spec (some_all n)
  have lt_ne : ∀ m n, m < n → g m ≠ g n := by
    intro m n hmn e
    have h1 := hg n
    have : n = m + ((n - m - 1) + 1) := by omega
    rw [this] at h1
    rw [← this, ← e] at h1
    have h1' : LNTH (m + ((n-m-1)+1)) (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s) x)
        = some (g m) := by rw [← this]; exact h1
    have := ll_cycle (ALOOKUP s) x (fun a b v => lookup_inj nd) (n-m-1) m (g m) h1' (hg m)
    exact hx (chain_mem s x _ x this)
  have inj : ∀ m n, g m = g n → m = n := by
    intro m n e
    rcases Nat.lt_trichotomy m n with h | h | h
    · exact absurd e (lt_ne m n h)
    · exact h
    · exact absurd e.symm (lt_ne n m h)
  have := length_le_of_nodup_subset
    (nodup_map_inj g inj (List.nodup_range (n := (s.map Prod.snd).length + 1)))
    (l2 := s.map Prod.snd)
    (by
      intro y hy
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hy
      exact chain_mem s x n _ (hg n))
  simp only [List.length_map, List.length_range] at this
  omega

theorem take_nth {α : Type} [Nonempty α] (k : Nat) : ∀ (ll : llist α) (l : List α),
    LTAKE k ll = some l → ∀ x ∈ l, ∃ i, LNTH i ll = some x := by
  induction k with
  | zero =>
    intro ll l h x hx
    simp only [LTAKE, Option.some.injEq] at h
    subst h
    cases hx
  | succ k ih =>
    intro ll l h x hx
    rcases splitLL ll with rfl | ⟨a, t, rfl⟩
    · have e : LHD (LNIL : llist α) = none := nth_nil 0
      simp [LTAKE, e] at h
    · have e : LHD (LCONS a t) = some a := nthHead a t
      simp only [LTAKE, e, tlCons, THE] at h
      cases g : LTAKE k t with
      | none => simp [g] at h
      | some tl =>
        simp only [g, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨0, nthHead _ _⟩
        · obtain ⟨i, hi⟩ := ih t tl g x hx
          exact ⟨i+1, by rw [nthCons, hi]⟩

/-! ### More list facts -/

theorem ev {α : Type} {P : α → Prop} {l : List α} : EVERY P l ↔ ∀ x ∈ l, P x := EVERY_iff P l
theorem ad {α : Type} {l : List α} : ALL_DISTINCT l ↔ l.Nodup := ALL_DISTINCT_iff l
theorem ni {α : Type} {xs ys : List α} :
    NULL (misc.list_inter xs ys) ↔ ∀ x ∈ xs, x ∉ ys := M14PartA.null_inter_iff

theorem setExt {α : Type} {a b : List α} (h : ∀ x, x ∈ a ↔ x ∈ b) :
    LIST_TO_SET a = LIST_TO_SET b := funext fun x => propext (h x)

theorem swap_swap {α β : Type} (s : List (α × β)) : MAP SWAP (MAP SWAP s) = s := by
  induction s with
  | nil => rfl
  | cons p s ih => exact congrArg (List.cons p) ih

theorem ra_tyvar (s : Subst) (h : ∀ p ∈ s, ∃ a, p.1 = Tyvar a) (x : mlstring) :
    ∃ b, REV_ASSOCD (Tyvar x) s (Tyvar x) = Tyvar b := by
  suffices ∀ d, ∃ b, REV_ASSOCD (Tyvar x) s (Tyvar d) = Tyvar b from this x
  intro d
  induction s with
  | nil => exact ⟨d, rfl⟩
  | cons p s ih =>
    unfold REV_ASSOCD
    split
    · exact h p (by simp)
    · exact ih (fun q hq => h q (by simp [hq]))

theorem filter_length {α : Type} {s : List α} {y : α} (d : s.Nodup) (m : y ∈ s) :
    (FILTER (fun x => x ≠ y) s).length = s.length - 1 := by
  induction s with
  | nil => cases m
  | cons a s ih =>
    rw [List.nodup_cons] at d
    unfold FILTER
    split
    · rename_i h
      have m' : y ∈ s := by
        rcases List.mem_cons.mp m with rfl | m'
        · exact absurd rfl h
        · exact m'
      have := List.length_pos_of_mem m'
      rw [List.length_cons, ih d.2 m', List.length_cons]
      omega
    · rename_i h
      have e : a = y := Classical.not_not.mp h
      subst e
      rw [FILTER_eq, List.filter_eq_self.mpr]
      · simp
      · intro b hb
        simp only [decide_eq_true_eq]
        rintro rfl
        exact d.1 hb

theorem split_first {α : Type} {x : α} {l : List α} (h : x ∈ l) :
    ∃ p s, l = p ++ [x] ++ s ∧ x ∉ p := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases e : a = x
    · subst e; exact ⟨[], l, by simp, by simp⟩
    · have m : x ∈ l := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      obtain ⟨p, s, rfl, hn⟩ := ih m
      exact ⟨a :: p, s, by simp, by simp [hn, Ne.symm e]⟩

theorem lookup_swap_split {α β : Type} (p s : List (α × β)) (a : α) (b : β)
    (h : b ∉ p.map Prod.snd) : ALOOKUP ((p ++ [(a, b)] ++ s).map SWAP) b = some a := by
  induction p with
  | nil => simp [ALOOKUP, SWAP]
  | cons q p ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.cons_append, List.map_cons]
    rw [show SWAP q = (q.2, q.1) from rfl, ALOOKUP, if_neg (Ne.symm h.1)]
    exact ih h.2

theorem mem_pm {α β γ : Type} {f : α → γ} {r : List (α × β)} {y : γ} :
    y ∈ MAP Prod.fst (MAP (PAIR_MAP f I) r) ↔ ∃ a b, (a, b) ∈ r ∧ f a = y := by
  simp [PAIR_MAP]

theorem snd_pm {α β γ : Type} (f : α → γ) (r : List (α × β)) :
    MAP Prod.snd (MAP (PAIR_MAP f I) r) = MAP Prod.snd r := by
  simp [PAIR_MAP, I]

theorem mem_pmf_fst {α β : Type} {f : α → β} {r : List (α × β)} {y : β} :
    y ∈ MAP Prod.fst (FILTER (fun p => p.1 ≠ p.2) (MAP (PAIR_MAP f I) r)) ↔
      ∃ a b, (a, b) ∈ r ∧ f a = y ∧ y ≠ b := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    obtain ⟨hp, hn⟩ := mem_FILTER.mp hp
    obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp hp
    exact ⟨a, b, hm, rfl, hn⟩
  · rintro ⟨a, b, hm, rfl, hn⟩
    exact List.mem_map.mpr ⟨(f a, b), mem_FILTER.mpr ⟨List.mem_map.mpr ⟨_, hm, rfl⟩, hn⟩, rfl⟩

theorem mem_pmf_snd {α β : Type} {f : α → β} {r : List (α × β)} {y : β} :
    y ∈ MAP Prod.snd (FILTER (fun p => p.1 ≠ p.2) (MAP (PAIR_MAP f I) r)) ↔
      ∃ a, (a, y) ∈ r ∧ f a ≠ y := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    obtain ⟨hp, hn⟩ := mem_FILTER.mp hp
    obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp hp
    exact ⟨a, hm, hn⟩
  · rintro ⟨a, hm, hn⟩
    exact List.mem_map.mpr ⟨(f a, y), mem_FILTER.mpr ⟨List.mem_map.mpr ⟨_, hm, rfl⟩, hn⟩, rfl⟩

theorem compl_map {α β : Type} (f : α → β) (a b : List α)
    (h : ∀ x y, (x ∈ a ∨ x ∈ b) ∧ (y ∈ a ∨ y ∈ b) → f x = f y → x = y) (z : β) :
    z ∈ (list_complement a b).map f ↔ z ∈ list_complement (a.map f) (b.map f) := by
  rw [mem_compl]
  constructor
  · intro m
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
    obtain ⟨h1, h2⟩ := mem_compl.mp hx
    refine ⟨List.mem_map_of_mem h1, fun k => ?_⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp k
    exact h2 (h y x ⟨Or.inr hy, Or.inl h1⟩ e ▸ hy)
  · rintro ⟨h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h1
    exact List.mem_map_of_mem (mem_compl.mpr ⟨hx, fun k => h2 (List.mem_map_of_mem k)⟩)

theorem compl_map_inj {α β : Type} (f : α → β) (h : ∀ x y, f x = f y → x = y) (a b : List α) :
    MAP f (list_complement a b) = list_complement (MAP f a) (MAP f b) := by
  unfold list_complement
  induction a with
  | nil => rfl
  | cons x a ih =>
    have e : f x ∈ MAP f b ↔ x ∈ b := by
      constructor
      · intro m
        obtain ⟨y, hy, g⟩ := List.mem_map.mp m
        exact h _ _ g ▸ hy
      · exact List.mem_map_of_mem
    by_cases m : x ∈ b
    · simp only [FILTER, List.map_cons, e, m, not_true_eq_false, if_false]; exact ih
    · simp only [FILTER, List.map_cons, e, m, not_false_eq_true, if_true]
      exact congrArg (List.cons (f x)) ih

/-! ### The substitutions `ren` and `renn`, unfolded -/

theorem tyvar_inj {a b : mlstring} (h : Tyvar a = Tyvar b) : a = b := by cases h; rfl

def rn (r c : List mlstring) : Subst := (rename_apart_by (CHR 65) r c).map (Prod.map Tyvar Tyvar)
def rnn (r c : List mlstring) : Subst := rn r c ++ (rn r c).map SWAP

theorem rn_snd {r c : List mlstring} {u : type} :
    u ∈ (rn r c).map Prod.snd ↔ ∃ x, u = Tyvar x ∧ x ∈ c ∧ x ∈ r := by
  have e : (rn r c).map Prod.snd = ((rename_apart_by (CHR 65) r c).map Prod.snd).map Tyvar := by
    simp [rn]
  rw [e]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact ⟨x, rfl, mem_snd_rab.mp hx⟩
  · rintro ⟨x, rfl, hx⟩
    exact List.mem_map_of_mem (mem_snd_rab.mpr hx)

theorem rn_fst_len {r c : List mlstring} {u : type} (h : u ∈ (rn r c).map Prod.fst) :
    ∃ x, u = Tyvar x ∧ MAX_LIST ((r ++ c).map strlen) < strlen x ∧ x ∉ r ∧ x ∉ c := by
  have e : (rn r c).map Prod.fst = ((rename_apart_by (CHR 65) r c).map Prod.fst).map Tyvar := by
    simp [rn]
  rw [e] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨x, rfl, strlen_fst_rab hx, fresh_rab hx⟩

theorem rn_fst {r c : List mlstring} {x : mlstring} (h : Tyvar x ∈ (rn r c).map Prod.fst) :
    x ∉ r ∧ x ∉ c := by
  obtain ⟨y, e, _, h⟩ := rn_fst_len h
  exact tyvar_inj e ▸ h

theorem rn_nd_snd (r c : List mlstring) : ((rn r c).map Prod.snd).Nodup := by
  have e : (rn r c).map Prod.snd = ((rename_apart_by (CHR 65) r c).map Prod.snd).map Tyvar := by
    simp [rn]
  rw [e]; exact nodup_map_inj _ (fun _ _ => tyvar_inj) (nodup_snd_rab _ _ _)

theorem rn_nd_fst (r c : List mlstring) : ((rn r c).map Prod.fst).Nodup := by
  have e : (rn r c).map Prod.fst = ((rename_apart_by (CHR 65) r c).map Prod.fst).map Tyvar := by
    simp [rn]
  rw [e]; exact nodup_map_inj _ (fun _ _ => tyvar_inj) (nodup_fst_rab _ _ _)

theorem rn_tyvars {r c : List mlstring} {p : type × type} (h : p ∈ rn r c) :
    ∃ a b, p = (Tyvar a, Tyvar b) := by
  obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp h
  exact ⟨a, b, rfl⟩

theorem rn_disj {r c : List mlstring} {u : type} (h : u ∈ (rn r c).map Prod.fst) :
    u ∉ (rn r c).map Prod.snd := by
  intro k
  obtain ⟨x, rfl, hx⟩ := rn_snd.mp k
  exact (rn_fst h).1 hx.2

theorem rn_diff {r c : List mlstring} {p : type × type} (h : p ∈ rn r c) : p.1 ≠ p.2 := by
  intro e
  exact rn_disj (List.mem_map_of_mem h) (e ▸ List.mem_map_of_mem h)

theorem rn_in {r c : List mlstring} {x : mlstring} (hc : x ∈ c) (hr : x ∈ r) :
    ∃ a, TYPE_SUBST (rn r c) (Tyvar x) = Tyvar a ∧ (Tyvar a, Tyvar x) ∈ rn r c ∧
      a ∉ r ∧ a ∉ c := by
  obtain ⟨t, ht⟩ := mem_snd.mp (rn_snd.mpr ⟨x, rfl, hc, hr⟩)
  obtain ⟨a, b, e⟩ := rn_tyvars ht
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, _⟩ := e
  exact ⟨a, by rw [ts_var, ra_mem (rn_nd_snd r c) ht], ht, rn_fst (mem_fst.mpr ⟨_, ht⟩)⟩

theorem rn_out {r c : List mlstring} {x : mlstring} (h : ¬ (x ∈ c ∧ x ∈ r)) :
    TYPE_SUBST (rn r c) (Tyvar x) = Tyvar x := by
  rw [ts_var, ra_not]
  intro k
  obtain ⟨y, e, hy⟩ := rn_snd.mp k
  exact h (tyvar_inj e ▸ hy)

theorem rn_inj {r c : List mlstring} {x y : mlstring} (hx : x ∈ r ∨ x ∈ c) (hy : y ∈ r ∨ y ∈ c)
    (h : TYPE_SUBST (rn r c) (Tyvar x) = TYPE_SUBST (rn r c) (Tyvar y)) : x = y := by
  by_cases kx : x ∈ c ∧ x ∈ r <;> by_cases ky : y ∈ c ∧ y ∈ r
  · obtain ⟨a, ea, ma, _⟩ := rn_in kx.1 kx.2
    obtain ⟨b, eb, mb, _⟩ := rn_in ky.1 ky.2
    rw [ea, eb] at h
    rw [h] at ma
    have := pair_unique Prod.fst (rn_nd_fst r c) ma mb rfl
    simp only [Prod.mk.injEq, true_and] at this
    exact tyvar_inj this
  · obtain ⟨a, ea, _, n1, n2⟩ := rn_in kx.1 kx.2
    rw [ea, rn_out ky] at h
    cases h
    exact absurd hy (by simp [n1, n2])
  · obtain ⟨a, ea, _, n1, n2⟩ := rn_in ky.1 ky.2
    rw [ea, rn_out kx] at h
    cases h
    exact absurd hx (by simp [n1, n2])
  · rw [rn_out kx, rn_out ky] at h
    exact tyvar_inj h

theorem rn_ts_tyvar (r c : List mlstring) (x : mlstring) :
    ∃ a, TYPE_SUBST (rn r c) (Tyvar x) = Tyvar a := by
  rw [ts_var]
  apply ra_tyvar
  intro p hp
  obtain ⟨a, b, rfl⟩ := rn_tyvars hp
  exact ⟨a, rfl⟩

theorem rnn_snd {r c : List mlstring} {u : type} :
    u ∈ (rnn r c).map Prod.snd ↔ u ∈ (rn r c).map Prod.snd ∨ u ∈ (rn r c).map Prod.fst := by
  unfold rnn
  rw [List.map_append, List.mem_append, snd_swap]

theorem rnn_fst {r c : List mlstring} {u : type} :
    u ∈ (rnn r c).map Prod.fst ↔ u ∈ (rn r c).map Prod.fst ∨ u ∈ (rn r c).map Prod.snd := by
  unfold rnn
  rw [List.map_append, List.mem_append, fst_swap]

theorem rnn_nd_snd (r c : List mlstring) : ((rnn r c).map Prod.snd).Nodup := by
  unfold rnn
  rw [List.map_append, snd_swap, List.nodup_append]
  exact ⟨rn_nd_snd r c, rn_nd_fst r c, fun a ha b hb e => rn_disj hb (e ▸ ha)⟩

theorem rnn_nd_fst (r c : List mlstring) : ((rnn r c).map Prod.fst).Nodup := by
  unfold rnn
  rw [List.map_append, fst_swap, List.nodup_append]
  exact ⟨rn_nd_fst r c, rn_nd_snd r c, fun a ha b hb e => rn_disj ha (e ▸ hb)⟩

theorem rnn_sym {r c : List mlstring} {a b : type} : (a, b) ∈ rnn r c ↔ (b, a) ∈ rnn r c := by
  unfold rnn
  rw [List.mem_append, List.mem_append, mem_swap, mem_swap]
  exact Or.comm

theorem rnn_swap {r c : List mlstring} {p : type × type} :
    p ∈ (rnn r c).map SWAP ↔ p ∈ rnn r c := by
  obtain ⟨a, b⟩ := p
  rw [mem_swap]; exact rnn_sym

theorem rnn_tyvars {r c : List mlstring} {p : type × type} (h : p ∈ rnn r c) :
    ∃ a b, p = (Tyvar a, Tyvar b) := by
  obtain ⟨u, v⟩ := p
  rcases List.mem_append.mp h with h | h
  · exact rn_tyvars h
  · obtain ⟨a, b, e⟩ := rn_tyvars (mem_swap.mp h)
    simp only [Prod.mk.injEq] at e
    exact ⟨b, a, by rw [e.1, e.2]⟩

theorem rnn_diff {r c : List mlstring} {p : type × type} (h : p ∈ rnn r c) : p.1 ≠ p.2 := by
  obtain ⟨u, v⟩ := p
  rcases List.mem_append.mp h with h | h
  · exact rn_diff h
  · exact Ne.symm (rn_diff (mem_swap.mp h))

theorem rnn_in {r c : List mlstring} {x : mlstring} (hc : x ∈ c) (hr : x ∈ r) :
    ∃ a, TYPE_SUBST (rnn r c) (Tyvar x) = Tyvar a ∧ a ∉ r ∧ a ∉ c := by
  obtain ⟨a, _, m, h⟩ := rn_in hc hr
  exact ⟨a, by rw [ts_var, ra_mem (rnn_nd_snd r c) (List.mem_append.mpr (Or.inl m))], h⟩

theorem rnn_not_snd {r c : List mlstring} {x : mlstring} (hx : x ∈ r ∨ x ∈ c)
    (h : ¬ (x ∈ c ∧ x ∈ r)) : Tyvar x ∉ (rnn r c).map Prod.snd := by
  intro k
  rcases rnn_snd.mp k with k | k
  · obtain ⟨y, e, hy⟩ := rn_snd.mp k
    exact h (tyvar_inj e ▸ hy)
  · have := rn_fst k
    exact absurd hx (by simp [this])

theorem rnn_out {r c : List mlstring} {x : mlstring} (hx : x ∈ r ∨ x ∈ c)
    (h : ¬ (x ∈ c ∧ x ∈ r)) : TYPE_SUBST (rnn r c) (Tyvar x) = Tyvar x := by
  rw [ts_var, ra_not (rnn_not_snd hx h)]

/-- On the elements of `s` the substitution of `renn (r \ s) (s ∪ c)` is the identity. -/
theorem rnn_id_s {r s c : List mlstring} {x : mlstring} (h : x ∈ s) :
    TYPE_SUBST (rnn (list_complement r s) (LIST_UNION s c)) (Tyvar x) = Tyvar x :=
  rnn_out (Or.inr (mem_UNION.mpr (Or.inl h))) (fun k => (mem_compl.mp k.2).2 h)

theorem fv_ts_iff (s : Subst) (hs : ∀ x, ∃ a, TYPE_SUBST s (Tyvar x) = Tyvar a)
    (p : type ⊕ term) (h : is_const_or_type p) (v : mlstring) :
    v ∈ FV (LR_TYPE_SUBST s p) ↔ ∃ x, x ∈ FV p ∧ TYPE_SUBST s (Tyvar x) = Tyvar v := by
  refine node_cases (P := fun p => v ∈ FV (LR_TYPE_SUBST s p) ↔
    ∃ x, x ∈ FV p ∧ TYPE_SUBST s (Tyvar x) = Tyvar v) p h ?_ ?_
  · intro ty; rw [lr_inl, fv_inl, fv_inl]; exact mem_tyvars_ts s hs ty v
  · intro n ty; rw [lr_const, fv_const, fv_const]; exact mem_tyvars_ts s hs ty v

theorem lr_congr (s t : Subst) (p : type ⊕ term) (h : is_const_or_type p)
    (g : ∀ x, x ∈ FV p → TYPE_SUBST s (Tyvar x) = TYPE_SUBST t (Tyvar x)) :
    LR_TYPE_SUBST s p = LR_TYPE_SUBST t p := by
  revert g
  refine node_cases (P := fun p => (∀ x, x ∈ FV p → TYPE_SUBST s (Tyvar x) = TYPE_SUBST t (Tyvar x))
    → LR_TYPE_SUBST s p = LR_TYPE_SUBST t p) p h ?_ ?_
  · intro ty g; rw [lr_inl, lr_inl, ts_congr s t ty g]
  · intro n ty g; rw [lr_const, lr_const, ts_congr s t ty g]

theorem lr_id (s : Subst) (p : type ⊕ term) (h : is_const_or_type p)
    (g : ∀ x, x ∈ FV p → TYPE_SUBST s (Tyvar x) = Tyvar x) : LR_TYPE_SUBST s p = p := by
  revert g
  refine node_cases (P := fun p => (∀ x, x ∈ FV p → TYPE_SUBST s (Tyvar x) = Tyvar x)
    → LR_TYPE_SUBST s p = p) p h ?_ ?_
  · intro ty g; rw [lr_inl, ts_id s ty g]
  · intro n ty g; rw [lr_const, ts_id s ty g]

end Aux.M15PartD
