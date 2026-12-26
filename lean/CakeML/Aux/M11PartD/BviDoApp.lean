import CakeML.Aux.M11PartD.BviApp
import CakeML.Aux.M11PartD.BviAppAux

open Classical
noncomputable section
namespace Aux.M11PartD
open HOL bviSem
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxHeartbeats 1000000

/-- `do_app` (not Install) only depends on refs, global, ffi, arch_width, the pointer-equality
oracle and the domain of the code. -/
theorem bviSwap {α β φ : Type} (op : closLang.op) (args : List bvlSem.v)
    (s : state α φ) (t : state β φ) (hI : op ≠ .Install)
    (hr : t.refs = s.refs) (hg : t.global = s.global) (ha : t.arch_width = s.arch_width)
    (hf : t.ffi = s.ffi) (hp : t.ptr_eq_oracle = s.ptr_eq_oracle) :
    (SUBSET (sptree.domain s.code) (sptree.domain t.code) → ∀ x s',
      do_app op args s = Rval (x,s') → do_app op args t =
        Rval (x,{t with refs := s'.refs, global := s'.global, ffi := s'.ffi,
                        ptr_eq_oracle := s'.ptr_eq_oracle})) ∧
    (∀ e, do_app op args s = Rerr e →
      (SUBSET (sptree.domain t.code) (sptree.domain s.code) ∨ e ≠ Rabort Rtype_error) →
      do_app op args t = Rerr e) := by
  obtain ⟨a1,a2,a3⟩ := auxSwap op args s t hr hg ha
  have cl {κ : Type} (u : state κ φ) (v : bvlSem.v) (w : bvlSem.state κ φ)
      (h : bvlSem.do_app op args (bvi_to_bvl u) = Rval (v,w)) : w.clock = u.clock :=
    (bvlSem.do_app_const _ _ _ _ _ h).1
  constructor
  · intro hsub x s' h
    unfold do_app at h ⊢
    rw [if_neg hI] at h ⊢
    split at h
    · cases h
    · rename_i v u he
      cases h
      rw [a1 hsub _ _ he]
      obtain ⟨hfr,_⟩ := auxFrame _ _ _ _ _ he
      dsimp only
      rw [hfr]
      dsimp only
      rw [← hf,← hp]
    · rename_i he
      rw [a2 he]
      dsimp only
      obtain ⟨hL,hG⟩ := auxFallthrough _ _ _ he
      obtain ⟨b1,b2⟩ := bvlSwap op args (bvi_to_bvl s) (bvi_to_bvl t) hI hL hG hr hf hp
      split at h
      · rename_i v u hu
        cases h
        have hb := b1 _ _ hu
        rw [hb]
        simp only [bvl_to_bvi]
        rw [← hg]
        rfl
      · cases h
      · cases h
  · intro e h he'
    unfold do_app at h ⊢
    rw [if_neg hI] at h ⊢
    split at h
    · rename_i he
      cases h
      rcases he' with hs | hs
      · rw [a3 he hs]
      · exact absurd rfl hs
    · cases h
    · rename_i he
      rw [a2 he]
      dsimp only
      obtain ⟨hL,hG⟩ := auxFallthrough _ _ _ he
      obtain ⟨b1,b2⟩ := bvlSwap op args (bvi_to_bvl s) (bvi_to_bvl t) hI hL hG hr hf hp
      split at h
      · cases h
      · rename_i a hu
        cases h
        rw [b2 _ hu]
      · rename_i v hu
        cases h
        rw [b2 _ hu]

/-- The parts of the state that `do_app` (not Install) leaves alone. -/
theorem bviFrame {κ φ : Type} (op : closLang.op) (args : List bvlSem.v)
    (s s' : state κ φ) (x) (hI : op ≠ .Install) (h : do_app op args s = Rval (x,s')) :
    s' = {s with refs := s'.refs, global := s'.global, ffi := s'.ffi,
                 ptr_eq_oracle := s'.ptr_eq_oracle} ∧
    (IS_SOME s.global → IS_SOME s'.global) := by
  have hc := do_app_const h
  unfold do_app at h
  rw [if_neg hI] at h
  split at h
  · cases h
  · rename_i v u he
    cases h
    obtain ⟨hfr,hg⟩ := auxFrame _ _ _ _ _ he
    refine ⟨?_,hg⟩
    rw [hfr]
  · split at h
    · rename_i v u hu
      cases h
      refine ⟨?_,fun a => a⟩
      simp only [bvl_to_bvi] at hc ⊢
      rw [hc]
    · cases h
    · cases h

/-- Install: what a successful run does to the state. -/
theorem installFrame {α κ φ : Type} (args : List bvlSem.v) (s s' : state κ φ) (x)
    (h : do_install (α := α) args s = Rval (x,s')) :
    s' = {s with
      code := sptree.union s.code (sptree.fromAList (s.compile_oracle 0).2)
      compile_oracle := fun n => s.compile_oracle (n+1)
      ptr_eq_oracle := fun n => s.ptr_eq_oracle (n+1)} := by
  unfold do_install at h
  dsimp +zetaHave only at h
  repeat' split at h
  all_goals cases h
  rfl

theorem installErr {α κ φ : Type} (args : List bvlSem.v) (s : state κ φ)
    (e : semanticPrimitives.error_result α)
    (h : do_install args s = Rerr e) : e = Rabort Rtype_error := by
  unfold do_install at h
  dsimp +zetaHave only at h
  repeat' split at h
  all_goals cases h
  all_goals rfl

/-- Install does not look at the clock. -/
theorem installClock {α κ φ : Type} (args : List bvlSem.v) (s : state κ φ) (k : Nat) :
    (∀ x s', do_install (α := α) args s = Rval (x,s') →
      do_install (α := α) args {s with clock := k} = Rval (x,{s' with clock := k})) ∧
    (∀ e, do_install (α := α) args s = Rerr e →
      do_install (α := α) args {s with clock := k} = Rerr e) := by
  have key : do_install (α := α) args {s with clock := k} =
      match do_install (α := α) args s with
      | .Rval (x,s') => Rval (x,{s' with clock := k})
      | .Rerr e => Rerr e := by
    obtain ⟨srefs,sclock,saw,sglob,scomp,sorc,scode,sffi,spe⟩ := s
    rcases args with _ | ⟨v1,_ | ⟨v2,_ | ⟨vl2,_ | ⟨w,l⟩⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · unfold do_install
      dsimp only
      rcases bvlSem.v_to_mlstring srefs v1 with _ | bytes
      · rfl
      rcases bvlSem.v_to_words v2 with _ | data
      · rfl
      dsimp only
      by_cases h1 : vl2 ≠ .Number (Int.ofNat data.length)
      · rw [if_pos h1,if_pos h1]
      rw [if_neg h1,if_neg h1]
      rcases sorc 0 with ⟨cfg,progs⟩
      by_cases h2 : (∀ p ∈ progs, ¬sptree.domain scode p.1) ∧ (progs.map Prod.fst).Nodup
      · rw [if_pos h2,if_pos h2]
        rcases scomp cfg progs with _ | ⟨bytes',data',cfg'⟩
        · rfl
        rcases progs with _ | ⟨⟨n,q⟩,ps⟩
        · rfl
        dsimp only
        by_cases h3 : bytes = bytes' ∧ data = data' ∧ (sorc (0+1)).1 = cfg'
        · rw [if_pos h3,if_pos h3]
        · rw [if_neg h3,if_neg h3]
      · rw [if_neg h2,if_neg h2]
    · rfl
  constructor
  · intro x s' h
    rw [key,h]
  · intro e h
    rw [key,h]

theorem doAppInstall {κ φ : Type} (args : List bvlSem.v) (s : state κ φ) :
    do_app .Install args s = do_install (α := exn_or_ret) args s := by
  unfold do_app
  rw [if_pos rfl]

/-- `do_app` does not look at the clock. -/
theorem appClock {κ φ : Type} (op : closLang.op) (args : List bvlSem.v) (s : state κ φ) (k : Nat) :
    (∀ x s', do_app op args s = Rval (x,s') →
      do_app op args {s with clock := k} = Rval (x,{s' with clock := k})) ∧
    (∀ e, do_app op args s = Rerr e → do_app op args {s with clock := k} = Rerr e) := by
  by_cases hI : op = .Install
  · subst hI
    simp only [doAppInstall]
    exact installClock args s k
  · obtain ⟨h1,h2⟩ := bviSwap op args s {s with clock := k} hI rfl rfl rfl rfl rfl
    constructor
    · intro x s' h
      rw [h1 (fun _ a => a) _ _ h]
      rw [(bviFrame _ _ _ _ _ hI h).1]
    · intro e h
      exact h2 e h (Or.inl (fun _ a => a))

theorem appErr {κ φ : Type} (op : closLang.op) (args : List bvlSem.v) (s : state κ φ) (e)
    (h : do_app op args s = Rerr e) :
    e = Rabort Rtype_error ∨ ∃ i x, op = .FFI i ∧ e = Rabort (Rffi_error x) := by
  unfold do_app at h
  split at h
  · exact Or.inl (installErr _ _ _ h)
  · split at h
    · cases h
      exact Or.inl rfl
    · cases h
    · split at h
      · cases h
      · rename_i a hu
        cases h
        rcases Aux.M10PartC.appError _ _ _ _ hu with k | ⟨i,x,ho,k⟩
        · cases k
          exact Or.inl rfl
        · cases k
          exact Or.inr ⟨i,x,ho,rfl⟩
      · rename_i v hu
        rcases Aux.M10PartC.appError _ _ _ _ hu with k | ⟨i,x,ho,k⟩ <;> cases k

theorem appIO {κ φ : Type} (op : closLang.op) (args : List bvlSem.v) (s s' : state κ φ) (x)
    (h : do_app op args s = Rval (x,s')) : isPREFIX s.ffi.io_events s'.ffi.io_events := by
  have re : isPREFIX s.ffi.io_events s.ffi.io_events :=
    (_root_.Aux.PD_isPREFIX_iff _ _).mpr (List.prefix_refl _)
  unfold do_app at h
  split at h
  · rw [installFrame _ _ _ _ h]
    exact re
  · split at h
    · cases h
    · rename_i v u he
      cases h
      rw [(auxFrame _ _ _ _ _ he).1]
      exact re
    · split at h
      · rename_i v u hu
        cases h
        exact bvlProps.do_app_io_events_mono _ _ _ _ _ hu
      · cases h
      · cases h

end Aux.M11PartD
