import CakeML.Compiler.Backend.Semantics.BviSem

open Classical
noncomputable section
namespace Aux.M11PartD
open HOL bviSem
set_option maxHeartbeats 4000000

/-- `do_app_aux` only depends on refs, global, arch_width and the domain of the code. -/
theorem auxSwap {α β φ ψ : Type} (op : closLang.op) (vs : List bvlSem.v)
    (s : state α φ) (t : state β ψ)
    (hr : t.refs = s.refs) (hg : t.global = s.global) (ha : t.arch_width = s.arch_width) :
    (SUBSET (sptree.domain s.code) (sptree.domain t.code) → ∀ x s',
      do_app_aux op vs s = some (some (x,s')) →
      do_app_aux op vs t = some (some (x,{t with refs := s'.refs, global := s'.global}))) ∧
    (do_app_aux op vs s = some none → do_app_aux op vs t = some none) ∧
    (do_app_aux op vs s = none → SUBSET (sptree.domain t.code) (sptree.domain s.code) →
      do_app_aux op vs t = none) := by
  obtain ⟨tr,tc,ta,tg,tcc,tco,tcode,tf,tp⟩ := t
  simp only at hr hg ha
  subst hr hg ha
  refine ⟨?_,?_,?_⟩
  · intro hsub x s' h
    unfold do_app_aux at h ⊢
    dsimp +zetaHave only at h ⊢
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rfl)
      | (rw [Option.map_eq_some_iff] at h
         obtain ⟨_,h1,h2⟩ := h
         cases h2
         simp only [*,Option.map_some,ite_true]
         done)
      | (cases h; rename_i hh; rw [if_pos ⟨hh.1,hsub _ hh.2⟩]; done)
      | (cases h; simp_all; done)
  · intro h
    unfold do_app_aux at h ⊢
    dsimp +zetaHave only at h ⊢
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rfl)
      | (rw [Option.map_eq_some_iff] at h
         obtain ⟨_,h1,h2⟩ := h
         cases h2
         done)
      | (simp_all; done)
  · intro h hsub
    unfold do_app_aux at h ⊢
    dsimp +zetaHave only at h ⊢
    repeat' split at h
    all_goals first
      | (cases h; done)
      | rfl
      | (rename_i hh; rw [if_neg (fun a => hh ⟨a.1,hsub _ a.2⟩)]; done)
      | (rw [Option.map_eq_none_iff] at h
         simp only [*,Option.map_none,ite_true]
         done)
      | (simp_all; done)

/-- What `do_app_aux` can change. -/
theorem auxFrame {κ φ : Type} (op : closLang.op) (vs : List bvlSem.v) (s s' : state κ φ) (x)
    (h : do_app_aux op vs s = some (some (x,s'))) :
    s' = {s with refs := s'.refs, global := s'.global} ∧
    (IS_SOME s.global → IS_SOME s'.global) := by
  unfold do_app_aux at h
  dsimp +zetaHave only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨rfl,fun a => a⟩)
    | (cases h; exact ⟨rfl,fun _ => by simp [IS_SOME]⟩)
    | (rw [Option.map_eq_some_iff] at h
       obtain ⟨_,h1,h2⟩ := h
       cases h2
       exact ⟨rfl,fun a => a⟩)

/-- The operations that fall through to BVL are neither labels nor global accesses. -/
theorem auxFallthrough {κ φ : Type} (op : closLang.op) (vs : List bvlSem.v) (s : state κ φ)
    (h : do_app_aux op vs s = some none) :
    (∀ n, op ≠ .Label n) ∧ (∀ g, op ≠ .GlobOp g) := by
  constructor
  · rintro n rfl
    unfold do_app_aux at h
    dsimp only at h
    split at h <;> cases h
  · rintro g rfl
    unfold do_app_aux at h
    dsimp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (rw [Option.map_eq_some_iff] at h
         obtain ⟨_,_,h2⟩ := h
         cases h2)
      | (cases g <;> simp_all)

end Aux.M11PartD
