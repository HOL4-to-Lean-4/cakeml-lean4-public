import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Compiler.Backend.Proofs.ClosOpProof
import CakeML.Prelude.BagExtra
import CakeML.Prelude.BagImage

/-! Structural properties of `clos_known.known`, for arbitrary predicates on approximations. -/

open Classical
noncomputable section
namespace Aux.M10PartB
open HOL closLang closProps clos_known backend_common
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

abbrev KG := spt val_approx

def Gok (A : val_approx → Prop) (g : KG) : Prop := ∀ i a, sptree.lookup i g = some a → A a

structure ApproxOk (B : exp → Prop) (A : val_approx → Prop) : Prop where
  other : A Other
  imp : A Impossible
  noinl : ∀ m n, A (ClosNoInline m n)
  clos : ∀ m n e s, A (Clos m n e s) ↔ B e
  merge : ∀ a b, A a → A b → A (merge a b)
  kop : ∀ o xs g, EVERY A xs → Gok A g → A (known_op o xs g).1 ∧ Gok A (known_op o xs g).2

theorem inline_clos {α : Type} {c : config} {a : val_approx} {l : Option α} {n : Nat} {b : exp}
    (h : decide_inline c a l n = inlD_LetInline b) : ∃ m s, a = Clos m n b s := by
  cases a <;> simp [decide_inline] at h
  all_goals split at h <;> simp_all
  all_goals split at h <;> simp_all

theorem ks_any_el {α : Type} {P : α → Prop} {vs : List α} {d : α}
    (hv : EVERY P vs) (hd : P d) (n : Nat) : P (misc.any_el n vs d) := by
  induction vs generalizing n with
  | nil => exact hd
  | cons v vs ih =>
    simp only [misc.any_el]
    split
    · exact hv.1
    · exact ih hv.2 _

theorem ks_reverse {α : Type} {P : α → Prop} {xs : List α} (h : EVERY P xs) : EVERY P xs.reverse := by
  rw [_root_.Aux.EVERY_iff] at h ⊢
  intro x hx
  exact h x (List.mem_reverse.mp hx)

theorem ks_append {α : Type} {P : α → Prop} {xs ys : List α} (hx : EVERY P xs) (hy : EVERY P ys) :
    EVERY P (xs ++ ys) := by
  rw [_root_.Aux.EVERY_iff] at hx hy ⊢
  intro x h
  rcases List.mem_append.mp h with h | h
  · exact hx x h
  · exact hy x h

theorem ks_other {B : exp → Prop} {A : val_approx → Prop} (ha : ApproxOk B A) (n : Nat) {vs : List val_approx}
    (h : EVERY A vs) : EVERY A (List.replicate n Other ++ vs) := by
  apply ks_append _ h
  rw [_root_.Aux.EVERY_iff]
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  exact ha.other

theorem ks_noinl {B : exp → Prop} {A : val_approx → Prop} (ha : ApproxOk B A) (l n : Nat) (fs : List (Nat × exp)) :
    EVERY A (clos_gen_noinline l n fs) := by
  induction fs generalizing n with
  | nil => trivial
  | cons f fs ih => exact ⟨ha.noinl _ _, ih _⟩

theorem ks_env {B : exp → Prop} {A : val_approx → Prop} (ha : ApproxOk B A) (l : Option Nat)
    (fs : List (Nat × exp)) {vs : List val_approx} (h : EVERY A vs) :
    EVERY A ((l.map fun p => clos_gen_noinline p 0 fs).getD (List.replicate fs.length Other) ++ vs) := by
  cases l with
  | none => exact ks_other ha _ h
  | some l => exact ks_append (ks_noinl ha l 0 fs) h

theorem ks_fn_approx {B : exp → Prop} {A : val_approx → Prop} (ha : ApproxOk B A) (l : Option Nat)
    (m n : Nat) {x : exp} (h : B x) : A ((l.map fun p => clos_approx m p n x).getD Other) := by
  cases l with
  | none => exact ha.other
  | some l =>
    simp only [Option.map_some, Option.getD_some, clos_approx]
    split
    · exact ha.noinl _ _
    · exact (ha.clos _ _ _ _).mpr h

theorem ks_many_length (c : config) (recBody : clos_known.Aux.Inline) (es : List exp)
    (vs : List val_approx) (g : KG) : (clos_known.Aux.many c recBody es vs g).1.length = es.length := by
  induction es generalizing g with
  | nil => rfl
  | cons e es ih => simp only [clos_known.Aux.many, List.length_cons, ih]

theorem ks_funs_length (c : config) (recBody : clos_known.Aux.Inline) (fs : List (Nat × exp))
    (vs : List val_approx) (g : KG) : (clos_known.Aux.funs c recBody fs vs g).length = fs.length := by
  induction fs with
  | nil => rfl
  | cons p fs ih => cases p; simp only [clos_known.Aux.funs, List.length_cons, ih]

/-! ### Predicates kept by the pass -/

structure Kept (P : exp → Prop) : Prop where
  var : ∀ t v, P (.Var t v)
  ite : ∀ t x y z, P (.If t x y z) ↔ P x ∧ P y ∧ P z
  lets : ∀ t xs x, P (.Let t xs x) ↔ P x ∧ EVERY P xs
  raise : ∀ t x, P (.Raise t x) ↔ P x
  tick : ∀ t x, P (.Tick t x) ↔ P x
  handle : ∀ t x y, P (.Handle t x y) ↔ P x ∧ P y
  call : ∀ t k l xs, P (.Call t k l xs) ↔ EVERY P xs
  op : ∀ t o xs, P (.Op t o xs) ↔ EVERY P xs
  smart : ∀ t o xs, EVERY P xs → P (clos_op.SmartOp t o xs)
  app : ∀ t l x xs, P (.App t l x xs) ↔ P x ∧ EVERY P xs
  fn1 : ∀ t l w n x, P (.Fn t l w n x) → P x
  fn2 : ∀ t l w n x y, P (.Fn t l w n x) → P y → P (.Fn t l none n y)
  let1 : ∀ t l w fs x, P (.Letrec t l w fs x) → EVERY P (fs.map Prod.snd) ∧ P x
  let2 : ∀ t l w fs x gs y, P (.Letrec t l w fs x) → EVERY P (gs.map Prod.snd) → P y → P (.Letrec t l none gs y)

theorem Kept.ticks {P : exp → Prop} (hp : Kept P) (t : tra) (tc n : Nat) (e : exp) (h : P e) :
    P (mk_Ticks t tc n e) := by
  induction n generalizing tc e with
  | zero => exact h
  | succ n ih => exact ih (tc+1) _ ((hp.tick _ _).mpr h)

section kept
variable {P : exp → Prop} {A : val_approx → Prop} (hp : Kept P) (ha : ApproxOk P A)
  (c : config) (recBody : clos_known.Aux.Inline)
  (hr : ∀ b vs g, P b → EVERY A vs → Gok A g → P (recBody b vs g).1 ∧ A (recBody b vs g).2)
include hp ha hr

mutual
theorem kept_one (e : exp) (vs : List val_approx) (g : KG) (h : P e) (hv : EVERY A vs) (hg : Gok A g) :
    P (clos_known.Aux.one c recBody e vs g).1.1 ∧ A (clos_known.Aux.one c recBody e vs g).1.2 ∧
      Gok A (clos_known.Aux.one c recBody e vs g).2 := by
  cases e <;> simp only [clos_known.Aux.one]
  case Var t v => exact ⟨hp.var _ _, ks_any_el hv ha.other v, hg⟩
  case If t x y z =>
    have h := (hp.ite _ _ _ _).mp h
    have hx := kept_one x vs g h.1 hv hg
    have hy := kept_one y vs _ h.2.1 hv hx.2.2
    have hz := kept_one z vs _ h.2.2 hv hy.2.2
    exact ⟨(hp.ite _ _ _ _).mpr ⟨hx.1, hy.1, hz.1⟩, ha.merge _ _ hy.2.1 hz.2.1, hz.2.2⟩
  case Let t xs x =>
    have h := (hp.lets _ _ _).mp h
    have hx := kept_many xs vs g h.2 hv hg
    have he := kept_one x _ _ h.1 (ks_append hx.2.1 hv) hx.2.2
    exact ⟨(hp.lets _ _ _).mpr ⟨he.1, hx.1⟩, he.2⟩
  case Raise t x =>
    have hx := kept_one x vs g ((hp.raise _ _).mp h) hv hg
    exact ⟨(hp.raise _ _).mpr hx.1, ha.imp, hx.2.2⟩
  case Tick t x =>
    have hx := kept_one x vs g ((hp.tick _ _).mp h) hv hg
    exact ⟨(hp.tick _ _).mpr hx.1, hx.2⟩
  case Handle t x y =>
    have h := (hp.handle _ _ _).mp h
    have hx := kept_one x vs g h.1 hv hg
    have hy := kept_one y (Other::vs) _ h.2 ⟨ha.other, hv⟩ hx.2.2
    exact ⟨(hp.handle _ _ _).mpr ⟨hx.1, hy.1⟩, ha.merge _ _ hx.2.1 hy.2.1, hy.2.2⟩
  case Call t k l xs =>
    have hx := kept_many xs vs g ((hp.call _ _ _ _).mp h) hv hg
    exact ⟨(hp.call _ _ _ _).mpr hx.1, ha.other, hx.2.2⟩
  case Fn t l ws k x =>
    have h1 := hp.fn1 _ _ _ _ _ h
    have hx := kept_one x _ g h1 (ks_other ha k hv) hg
    exact ⟨hp.fn2 _ _ _ _ _ _ h hx.1, ks_fn_approx ha l _ _ h1, hx.2.2⟩
  case Letrec t l ws fs x =>
    have h1 := hp.let1 _ _ _ _ _ h
    have hcs := ks_env ha l fs hv
    have hf := kept_funs fs _ g hcs hg h1.1
    have hx := kept_one x _ g h1.2 hcs hg
    exact ⟨hp.let2 _ _ _ _ _ _ _ h hf hx.1, hx.2⟩
  case Op t o xs =>
    have hx := kept_many xs vs g ((hp.op _ _ _).mp h) hv hg
    refine ⟨?_, ha.kop _ _ _ (ks_reverse hx.2.1) hx.2.2⟩
    split
    · exact hp.smart _ _ _ hx.1
    · exact (hp.op _ _ _).mpr hx.1
    · exact (hp.op _ _ _).mpr hx.1
  case App t l x xs =>
    have h := (hp.app _ _ _ _).mp h
    have hx := kept_many xs vs g h.2 hv hg
    have he := kept_one x vs _ h.1 hv hx.2.2
    split
    · exact ⟨(hp.app _ _ _ _).mpr ⟨he.1, hx.1⟩, ha.other, he.2.2⟩
    · exact ⟨(hp.app _ _ _ _).mpr ⟨he.1, hx.1⟩, ha.other, he.2.2⟩
    · rename_i b hb
      obtain ⟨m, s, hm⟩ := inline_clos hb
      have hb' := hr b _ _ ((ha.clos m _ b s).mp (hm ▸ he.2.1)) hx.2.1 he.2.2
      refine ⟨(hp.lets _ _ _).mpr ⟨hp.ticks _ _ _ _ hb'.1, ?_⟩, hb'.2, he.2.2⟩
      split
      · exact hx.1
      · exact ks_append hx.1 ⟨he.1, True.intro⟩
termination_by sizeOf e

theorem kept_many (es : List exp) (vs : List val_approx) (g : KG) (h : EVERY P es) (hv : EVERY A vs)
    (hg : Gok A g) :
    EVERY P ((clos_known.Aux.many c recBody es vs g).1.map Prod.fst) ∧
      EVERY A ((clos_known.Aux.many c recBody es vs g).1.map Prod.snd) ∧
      Gok A (clos_known.Aux.many c recBody es vs g).2 := by
  cases es with
  | nil => exact ⟨True.intro, True.intro, hg⟩
  | cons x xs =>
    have hx := kept_one x vs g h.1 hv hg
    have hs := kept_many xs vs _ h.2 hv hx.2.2
    simp only [clos_known.Aux.many, List.map_cons, EVERY]
    exact ⟨⟨hx.1, hs.1⟩, ⟨hx.2.1, hs.2.1⟩, hs.2.2⟩
termination_by sizeOf es

theorem kept_funs (fs : List (Nat × exp)) (vs : List val_approx) (g : KG)
    (hv : EVERY A vs) (hg : Gok A g) : EVERY P (fs.map Prod.snd) →
    EVERY P ((clos_known.Aux.funs c recBody fs vs g).map Prod.snd) := by
  cases fs with
  | nil => intro _; trivial
  | cons p fs =>
    rcases p with ⟨k, x⟩
    intro h
    simp only [clos_known.Aux.funs, List.map_cons, EVERY] at h ⊢
    exact ⟨(kept_one x _ g h.1 (ks_other ha k hv) hg).1, kept_funs fs vs g hv hg h.2⟩
termination_by sizeOf fs
end
end kept

theorem known_kept {P : exp → Prop} {A : val_approx → Prop} (hp : Kept P) (ha : ApproxOk P A) :
    ∀ k (c : config) es vs g, c.inline_factor = k → EVERY P es → EVERY A vs → Gok A g →
      EVERY P ((known c es vs g).1.map Prod.fst) ∧ EVERY A ((known c es vs g).1.map Prod.snd) ∧
        Gok A (known c es vs g).2 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro c es vs g hc h hv hg
    unfold known
    apply kept_many hp ha c _ ?_ es vs g h hv hg
    intro b vs g hb hv hg
    split
    · exact ⟨hb, ha.other⟩
    · have hh := ih _ (by simp only [dec_inline_factor]; omega) (dec_inline_factor c) [b] vs g rfl
        ⟨hb, True.intro⟩ hv hg
      obtain ⟨e', apx, g', he⟩ := known_sing (dec_inline_factor c) b vs g
      rw [he] at hh ⊢
      exact ⟨hh.1.1, hh.2.1.1⟩

theorem kept_some : Kept (fun e => every_Fn_SOME [e]) := by
  constructor
  case smart =>
    intro t o xs h
    apply (clos_opProof.every_Fn_SOME_SmartOp t o xs).mpr
    simp only [every_Fn_SOME]
    exact (every_Fn_SOME_EVERY xs).mpr h
  case fn2 =>
    intro t l w n x y h1 h2
    simp only [every_Fn_SOME] at h1 h2 ⊢
    exact ⟨h1.1, h2⟩
  case let2 =>
    intro t l w fs x gs y h1 h2 h3
    simp only [every_Fn_SOME, ← every_Fn_SOME_EVERY] at h1 h2 h3 ⊢
    exact ⟨h1.1, h2, h3⟩
  all_goals intros
  all_goals simp only [every_Fn_SOME, ← every_Fn_SOME_EVERY] at *
  all_goals first
    | trivial
    | (rename_i h; exact h.2)

theorem kept_none : Kept (fun e => every_Fn_vs_NONE [e]) := by
  constructor
  case smart =>
    intro t o xs h
    exact clos_opProof.every_Fn_vs_NONE_SmartOp t o xs ((every_Fn_vs_NONE_EVERY xs).mpr h)
  case fn2 =>
    intro t l w n x y h1 h2
    simp only [every_Fn_vs_NONE] at h1 h2 ⊢
    exact ⟨by simp [IS_NONE], h2⟩
  case let2 =>
    intro t l w fs x gs y h1 h2 h3
    simp only [every_Fn_vs_NONE, ← every_Fn_vs_NONE_EVERY] at h1 h2 h3 ⊢
    exact ⟨by simp [IS_NONE], h2, h3⟩
  all_goals intros
  all_goals simp only [every_Fn_vs_NONE, ← every_Fn_vs_NONE_EVERY] at *
  all_goals first
    | trivial
    | (rename_i h; exact h.2)

/-! ### Globals -/

theorem elist_map_snoc (xs : List exp) (e : exp) (i : Nat) :
    elist_globals (xs ++ [e]) i = elist_globals xs i + set_globals e i := by
  rw [elist_globals_append]
  simp only [elist_globals, BAG_UNION, EMPTY_BAG, Nat.add_zero]

theorem ticks_globals (t : tra) (tc n : Nat) (e : exp) : set_globals (mk_Ticks t tc n e) = set_globals e := by
  induction n generalizing tc e with
  | zero => rfl
  | succ n ih => rw [mk_Ticks, ih, set_globals]

theorem ticks_free (t : tra) (tc n : Nat) (e : exp) : esgc_free (mk_Ticks t tc n e) ↔ esgc_free e := by
  induction n generalizing tc e with
  | zero => rfl
  | succ n ih => rw [mk_Ticks, ih, esgc_free]

theorem bag_zero {b : bag Nat} (h : ∀ i, b i = 0) : b = EMPTY_BAG := funext h

section free
variable {A : val_approx → Prop} (ha : ApproxOk (fun e => set_globals e = EMPTY_BAG) A)
  (c : config) (recBody : clos_known.Aux.Inline)
  (hr : ∀ b vs g, set_globals b = EMPTY_BAG → EVERY A vs → Gok A g →
    set_globals (recBody b vs g).1 = EMPTY_BAG ∧ A (recBody b vs g).2)
include ha hr

mutual
theorem free_one (e : exp) (vs : List val_approx) (g : KG) (h : esgc_free e) (hv : EVERY A vs) (hg : Gok A g) :
    (∀ i, set_globals (clos_known.Aux.one c recBody e vs g).1.1 i ≤ set_globals e i) ∧
      esgc_free (clos_known.Aux.one c recBody e vs g).1.1 ∧
      A (clos_known.Aux.one c recBody e vs g).1.2 ∧ Gok A (clos_known.Aux.one c recBody e vs g).2 := by
  have de := esgc_free_def
  cases e <;> simp only [clos_known.Aux.one]
  case Var t v => exact ⟨fun i => Nat.le_refl _, h, ks_any_el hv ha.other v, hg⟩
  case If t x y z =>
    have h := (de.2.1 _ _ _ _).mp h
    have hx := free_one x vs g h.1 hv hg
    have hy := free_one y vs _ h.2.1 hv hx.2.2.2
    have hz := free_one z vs _ h.2.2 hv hy.2.2.2
    refine ⟨fun i => ?_, (de.2.1 _ _ _ _).mpr ⟨hx.2.1, hy.2.1, hz.2.1⟩, ha.merge _ _ hy.2.2.1 hz.2.2.1, hz.2.2.2⟩
    simp only [set_globals, BAG_UNION]
    exact Nat.add_le_add (Nat.add_le_add (hx.1 i) (hy.1 i)) (hz.1 i)
  case Let t xs x =>
    have h := (de.2.2.1 _ _ _).mp h
    have hx := free_many xs vs g h.1 hv hg
    have he := free_one x _ _ h.2 (ks_append hx.2.2.1 hv) hx.2.2.2
    refine ⟨fun i => ?_, (de.2.2.1 _ _ _).mpr ⟨hx.2.1, he.2.1⟩, he.2.2⟩
    simp only [set_globals, BAG_UNION]
    exact Nat.add_le_add (he.1 i) (hx.1 i)
  case Raise t x =>
    have hx := free_one x vs g ((de.2.2.2.1 _ _).mp h) hv hg
    refine ⟨fun i => ?_, (de.2.2.2.1 _ _).mpr hx.2.1, ha.imp, hx.2.2.2⟩
    simpa only [set_globals] using hx.1 i
  case Tick t x =>
    have hx := free_one x vs g ((de.2.2.2.2.2.1 _ _).mp h) hv hg
    refine ⟨fun i => ?_, (de.2.2.2.2.2.1 _ _).mpr hx.2.1, hx.2.2⟩
    simpa only [set_globals] using hx.1 i
  case Handle t x y =>
    have h := (de.2.2.2.2.1 _ _ _).mp h
    have hx := free_one x vs g h.1 hv hg
    have hy := free_one y (Other::vs) _ h.2 ⟨ha.other, hv⟩ hx.2.2.2
    refine ⟨fun i => ?_, (de.2.2.2.2.1 _ _ _).mpr ⟨hx.2.1, hy.2.1⟩, ha.merge _ _ hx.2.2.1 hy.2.2.1, hy.2.2.2⟩
    simp only [set_globals, BAG_UNION]
    exact Nat.add_le_add (hx.1 i) (hy.1 i)
  case Call t k l xs =>
    have hx := free_many xs vs g ((de.2.2.2.2.2.2.1 _ _ _ _).mp h) hv hg
    refine ⟨fun i => ?_, (de.2.2.2.2.2.2.1 _ _ _ _).mpr hx.2.1, ha.other, hx.2.2.2⟩
    simpa only [set_globals] using hx.1 i
  case Fn t l ws k x =>
    have h1 := (de.2.2.2.2.2.2.2.2.1 _ _ _ _ _).mp h
    have hx := free_one x _ g (set_globals_empty_esgc_free h1) (ks_other ha k hv) hg
    refine ⟨fun i => ?_, (de.2.2.2.2.2.2.2.2.1 _ _ _ _ _).mpr (bag_zero fun i => ?_),
      ks_fn_approx ha l _ _ h1, hx.2.2.2⟩
    · simpa only [set_globals] using hx.1 i
    · have := hx.1 i
      rw [h1] at this
      exact Nat.le_zero.mp this
  case Letrec t l ws fs x =>
    have h1 := (de.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _).mp h
    have hcs := ks_env ha l fs hv
    have hf := free_funs fs _ g hcs hg h1.1
    have hx := free_one x _ g h1.2 hcs hg
    refine ⟨fun i => ?_, (de.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _).mpr ⟨hf, hx.2.1⟩, hx.2.2⟩
    simp only [set_globals, BAG_UNION, hf]
    exact Nat.le_trans (hx.1 i) (Nat.le_add_right _ _)
  case Op t o xs =>
    have hx := free_many xs vs g ((de.2.2.2.2.2.2.2.2.2.2 _ _ _).mp h) hv hg
    have hs := clos_opProof.SmartOp_simp t o ((clos_known.Aux.many c recBody xs vs g).1.map Prod.fst)
    have hf (o') : esgc_free (.Op t o' ((clos_known.Aux.many c recBody xs vs g).1.map Prod.fst)) :=
      (de.2.2.2.2.2.2.2.2.2.2 _ _ _).mpr hx.2.1
    refine ⟨?_, ?_, ha.kop _ _ _ (ks_reverse hx.2.2.1) hx.2.2.2⟩
    · intro i
      have := hx.1 i
      split
      · rw [hs.2.1]; simp only [set_globals, BAG_UNION]; omega
      · simp only [set_globals, BAG_UNION, op_gbag, EMPTY_BAG]; omega
      · simp only [set_globals, BAG_UNION, op_gbag, EMPTY_BAG]; omega
    · split
      · exact hs.2.2.mpr (hf _)
      · exact hf _
      · exact hf _
  case App t l x xs =>
    have h := (de.2.2.2.2.2.2.2.1 _ _ _ _).mp h
    have hx := free_many xs vs g h.2 hv hg
    have he := free_one x vs _ h.1 hv hx.2.2.2
    split
    · refine ⟨fun i => ?_, (de.2.2.2.2.2.2.2.1 _ _ _ _).mpr ⟨he.2.1, hx.2.1⟩, ha.other, he.2.2.2⟩
      simp only [set_globals, BAG_UNION]
      exact Nat.add_le_add (he.1 i) (hx.1 i)
    · refine ⟨fun i => ?_, (de.2.2.2.2.2.2.2.1 _ _ _ _).mpr ⟨he.2.1, hx.2.1⟩, ha.other, he.2.2.2⟩
      simp only [set_globals, BAG_UNION]
      exact Nat.add_le_add (he.1 i) (hx.1 i)
    · rename_i b hb
      obtain ⟨m, s, hm⟩ := inline_clos hb
      have hb' := hr b _ _ ((ha.clos m _ b s).mp (hm ▸ he.2.2.1)) hx.2.2.1 he.2.2.2
      refine ⟨fun i => ?_, (de.2.2.1 _ _ _).mpr ⟨?_, ?_⟩, hb'.2, he.2.2.2⟩
      · have := hx.1 i; have := he.1 i
        simp only [set_globals, BAG_UNION, ticks_globals, hb'.1, EMPTY_BAG]
        split
        · omega
        · rw [elist_map_snoc, Nat.zero_add, Nat.add_comm]
          exact Nat.add_le_add (he.1 i) (hx.1 i)
      · split
        · exact hx.2.1
        · exact ks_append hx.2.1 ⟨he.2.1, True.intro⟩
      · exact (ticks_free _ _ _ _).mpr (set_globals_empty_esgc_free hb'.1)
termination_by sizeOf e

theorem free_many (es : List exp) (vs : List val_approx) (g : KG) (h : EVERY esgc_free es) (hv : EVERY A vs)
    (hg : Gok A g) :
    (∀ i, elist_globals ((clos_known.Aux.many c recBody es vs g).1.map Prod.fst) i ≤ elist_globals es i) ∧
      EVERY esgc_free ((clos_known.Aux.many c recBody es vs g).1.map Prod.fst) ∧
      EVERY A ((clos_known.Aux.many c recBody es vs g).1.map Prod.snd) ∧
      Gok A (clos_known.Aux.many c recBody es vs g).2 := by
  cases es with
  | nil => exact ⟨fun i => Nat.le_refl _, True.intro, True.intro, hg⟩
  | cons x xs =>
    have hx := free_one x vs g h.1 hv hg
    have hs := free_many xs vs _ h.2 hv hx.2.2.2
    simp only [clos_known.Aux.many, List.map_cons, EVERY]
    refine ⟨fun i => ?_, ⟨hx.2.1, hs.2.1⟩, ⟨hx.2.2.1, hs.2.2.1⟩, hs.2.2.2⟩
    have := hx.1 i; have := hs.1 i
    simp only [elist_globals, BAG_UNION]; omega
termination_by sizeOf es

theorem free_funs (fs : List (Nat × exp)) (vs : List val_approx) (g : KG)
    (hv : EVERY A vs) (hg : Gok A g) : elist_globals (fs.map Prod.snd) = EMPTY_BAG →
    elist_globals ((clos_known.Aux.funs c recBody fs vs g).map Prod.snd) = EMPTY_BAG := by
  cases fs with
  | nil => intro _; simp only [clos_known.Aux.funs, List.map_nil, elist_globals]
  | cons p fs =>
    rcases p with ⟨k, x⟩
    intro h
    simp only [clos_known.Aux.funs, List.map_cons, elist_globals] at h ⊢
    have hz (i) : set_globals x i = 0 ∧ elist_globals (fs.map Prod.snd) i = 0 := by
      have := congrFun h i
      simp only [BAG_UNION, EMPTY_BAG] at this
      omega
    have hx := free_one x _ g (set_globals_empty_esgc_free (bag_zero fun i => (hz i).1)) (ks_other ha k hv) hg
    have hs := free_funs fs vs g hv hg (bag_zero fun i => (hz i).2)
    rw [hs]
    apply bag_zero
    intro i
    have := hx.1 i
    rw [(hz i).1] at this
    simp only [BAG_UNION, EMPTY_BAG]
    omega
termination_by sizeOf fs
end
end free

theorem known_free {A : val_approx → Prop} (ha : ApproxOk (fun e => set_globals e = EMPTY_BAG) A) :
    ∀ k (c : config) es vs g, c.inline_factor = k → EVERY esgc_free es → EVERY A vs → Gok A g →
      (∀ i, elist_globals ((known c es vs g).1.map Prod.fst) i ≤ elist_globals es i) ∧
      EVERY esgc_free ((known c es vs g).1.map Prod.fst) ∧
      EVERY A ((known c es vs g).1.map Prod.snd) ∧ Gok A (known c es vs g).2 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro c es vs g hc h hv hg
    unfold known
    apply free_many ha c _ ?_ es vs g h hv hg
    intro b vs g hb hv hg
    split
    · exact ⟨hb, ha.other⟩
    · have hh := ih _ (by simp only [dec_inline_factor]; omega) (dec_inline_factor c) [b] vs g rfl
        ⟨set_globals_empty_esgc_free hb, True.intro⟩ hv hg
      obtain ⟨e', apx, g', he⟩ := known_sing (dec_inline_factor c) b vs g
      rw [he] at hh ⊢
      refine ⟨bag_zero fun i => ?_, hh.2.2.1.1⟩
      have := hh.1 i
      simp only [List.map_cons, List.map_nil, elist_globals, BAG_UNION, EMPTY_BAG, hb] at this
      change set_globals e' i = 0
      omega

/-! ### Code locations -/

theorem locs_append (xs ys : List Nat) (i : Nat) :
    LIST_TO_BAG (xs ++ ys) i = LIST_TO_BAG xs i + LIST_TO_BAG ys i := by
  induction xs with
  | nil => simp [LIST_TO_BAG, EMPTY_BAG]
  | cons x xs ih =>
    simp only [List.cons_append, LIST_TO_BAG, BAG_INSERT]
    split
    · rename_i h; subst h; omega
    · exact ih

abbrev locs (es : List exp) (i : Nat) : Nat := LIST_TO_BAG (code_locs es) i

theorem locs_cons (x : exp) (xs : List exp) (i : Nat) : locs (x::xs) i = locs [x] i + locs xs i := by
  simp only [locs]
  rw [code_locs_cons, locs_append]

theorem locs_app (xs ys : List exp) (i : Nat) : locs (xs ++ ys) i = locs xs i + locs ys i := by
  induction xs with
  | nil => simp [locs, code_locs, LIST_TO_BAG, EMPTY_BAG]
  | cons x xs ih => rw [List.cons_append, locs_cons, ih, locs_cons x xs, Nat.add_assoc]

theorem ticks_locs (t : tra) (tc n : Nat) (e : exp) : code_locs [mk_Ticks t tc n e] = code_locs [e] := by
  induction n generalizing tc e with
  | zero => rfl
  | succ n ih => rw [mk_Ticks, ih, code_locs]

section locs
variable (hinl : ∀ (c : config) (a : val_approx) (l : Option Nat) n b,
    decide_inline c a l n = inlD_LetInline b → code_locs [b] = [])
  (c : config) (recBody : clos_known.Aux.Inline)
  (hr : ∀ b vs g, code_locs [b] = [] → ∀ i, locs [(recBody b vs g).1] i = 0)
include hinl hr

mutual
theorem locs_one (e : exp) (vs : List val_approx) (g : KG) (i : Nat) :
    locs [(clos_known.Aux.one c recBody e vs g).1.1] i ≤ locs [e] i := by
  cases e <;> simp only [clos_known.Aux.one]
  case Var t v => exact Nat.le_refl _
  case If t x y z =>
    simp only [locs, code_locs, locs_append]
    exact Nat.add_le_add (Nat.add_le_add (locs_one x _ _ i) (locs_one y _ _ i)) (locs_one z _ _ i)
  case Let t xs x =>
    simp only [locs, code_locs, locs_append]
    exact Nat.add_le_add (locs_many xs _ _ i) (locs_one x _ _ i)
  case Raise t x => simp only [locs, code_locs]; exact locs_one x _ _ i
  case Tick t x => simp only [locs, code_locs]; exact locs_one x _ _ i
  case Handle t x y =>
    simp only [locs, code_locs, locs_append]
    exact Nat.add_le_add (locs_one x _ _ i) (locs_one y _ _ i)
  case Call t k l xs => simp only [locs, code_locs]; exact locs_many xs _ _ i
  case Fn t l ws k x =>
    cases l <;> simp only [locs, code_locs, locs_append]
    all_goals exact Nat.add_le_add (locs_one x _ _ i) (Nat.le_refl _)
  case Letrec t l ws fs x =>
    cases l <;> simp only [locs, code_locs, locs_append, LENGTH, ks_funs_length]
    all_goals exact Nat.add_le_add (Nat.add_le_add (locs_funs fs _ _ i) (Nat.le_refl _)) (locs_one x _ _ i)
  case Op t o xs =>
    have hx := locs_many xs vs g i
    split
    · simp only [locs]
      rw [clos_opProof.code_locs_SmartOp]
      simp only [code_locs]
      exact hx
    · simp only [locs, code_locs]; exact hx
    · simp only [locs, code_locs]; exact hx
  case App t l x xs =>
    have hx := locs_many xs vs g i
    have he := locs_one x vs (clos_known.Aux.many c recBody xs vs g).2 i
    split
    · simp only [locs, code_locs, locs_append]; exact Nat.add_le_add he hx
    · simp only [locs, code_locs, locs_append]; exact Nat.add_le_add he hx
    · rename_i b hb
      have hz := hr b ((clos_known.Aux.many c recBody xs vs g).1.map Prod.snd)
        (clos_known.Aux.one c recBody x vs (clos_known.Aux.many c recBody xs vs g).2).2 (hinl _ _ _ _ _ hb) i
      simp only [locs] at hx he hz
      simp only [locs, code_locs, locs_append, ticks_locs, hz]
      split
      · omega
      · rw [Nat.add_zero]
        refine Nat.le_trans (Nat.le_of_eq (locs_app _ _ i)) ?_
        rw [Nat.add_comm]
        exact Nat.add_le_add he hx
termination_by sizeOf e

theorem locs_many (es : List exp) (vs : List val_approx) (g : KG) (i : Nat) :
    locs ((clos_known.Aux.many c recBody es vs g).1.map Prod.fst) i ≤ locs es i := by
  cases es with
  | nil => exact Nat.le_refl _
  | cons x xs =>
    simp only [clos_known.Aux.many, List.map_cons]
    rw [locs_cons, locs_cons x xs]
    exact Nat.add_le_add (locs_one x _ _ i) (locs_many xs _ _ i)
termination_by sizeOf es

theorem locs_funs (fs : List (Nat × exp)) (vs : List val_approx) (g : KG) (i : Nat) :
    locs ((clos_known.Aux.funs c recBody fs vs g).map Prod.snd) i ≤ locs (fs.map Prod.snd) i := by
  cases fs with
  | nil => exact Nat.le_refl _
  | cons p fs =>
    rcases p with ⟨k, x⟩
    simp only [clos_known.Aux.funs, List.map_cons]
    rw [locs_cons, locs_cons x (fs.map Prod.snd)]
    exact Nat.add_le_add (locs_one x _ _ i) (locs_funs fs _ _ i)
termination_by sizeOf fs
end
end locs

theorem known_locs (hinl : ∀ (c : config) (a : val_approx) (l : Option Nat) n b,
    decide_inline c a l n = inlD_LetInline b → code_locs [b] = []) :
    ∀ k (c : config) es vs g i, c.inline_factor = k →
      locs ((known c es vs g).1.map Prod.fst) i ≤ locs es i := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro c es vs g i hc
    unfold known
    apply locs_many hinl c _ ?_ es vs g i
    intro b vs g hb i
    split
    · simp only [locs, hb]; rfl
    · have hh := ih _ (by simp only [dec_inline_factor]; omega) (dec_inline_factor c) [b] vs g i rfl
      obtain ⟨e', apx, g', he⟩ := known_sing (dec_inline_factor c) b vs g
      rw [he] at hh ⊢
      simp only [locs, hb] at hh
      exact Nat.le_zero.mp hh

end Aux.M10PartB
