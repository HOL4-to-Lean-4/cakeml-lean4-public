import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Compiler.Backend.WordCopy
import CakeML.Aux.M13PartH.Spt

open Classical
noncomputable section

namespace word_copyProof
open HOL word_copy wordSem reg_alloc
open stackLang (store_name)

/- HOL4: CPstate_inv cs =
   (∀v c. lookup v cs.to_eq = SOME c ⇒ c < cs.next) ∧
   (∀c. c ∈ domain cs.from_eq ⇒ c < cs.next) ∧
   (∀s c. ALOOKUP cs.store_to_eq s = SOME c ⇒ c < cs.next) ∧
   (∀c v. lookup c cs.from_eq = SOME v ⇒ lookup v cs.to_eq = SOME c) -/
def CPstate_inv (cs : copy_state) : Prop :=
  (∀ v c, sptree.lookup v cs.to_eq = some c → c < cs.next) ∧
  (∀ c, sptree.domain cs.from_eq c → c < cs.next) ∧
  (∀ s c, HOL.ALOOKUP cs.store_to_eq s = some c → c < cs.next) ∧
  (∀ c v, sptree.lookup c cs.from_eq = some v → sptree.lookup v cs.to_eq = some c)

/- HOL4: both_alloc_vars (t,s) ⇔ is_alloc_var t ∧ is_alloc_var s -/
def both_alloc_vars (p : Nat × Nat) : Prop :=
  is_alloc_var p.1 ∧ is_alloc_var p.2

/- HOL4: CPstate_models cs S ⇔
   (∀v c vrep. lookup v cs.to_eq = SOME c ⇒ lookup c cs.from_eq = SOME vrep ⇒
      lookup v S.locals = lookup vrep S.locals) ∧
   ∀s c vrep. ALOOKUP cs.store_to_eq s = SOME c ⇒ lookup c cs.from_eq = SOME vrep ⇒
      FLOOKUP S.store s = lookup vrep S.locals -/
def CPstate_models {α C F : Type} (cs : copy_state) (S : wordSem.state α C F) : Prop :=
  (∀ v c vrep,
    sptree.lookup v cs.to_eq = some c →
    sptree.lookup c cs.from_eq = some vrep →
    sptree.lookup v S.locals = sptree.lookup vrep S.locals) ∧
  (∀ s c vrep,
    HOL.ALOOKUP cs.store_to_eq s = some c →
    sptree.lookup c cs.from_eq = some vrep →
    HOL.FLOOKUP S.store s = sptree.lookup vrep S.locals)

end word_copyProof

namespace Aux.M13PartH
open HOL word_copy word_copyProof wordSem reg_alloc

/-- the three shapes of `set_eq` -/
theorem set_eq_cases (cs : copy_state) (t s : Nat) :
    (¬ (is_alloc_var t ∧ is_alloc_var s) ∧ set_eq cs t s = cs) ∨
    ((is_alloc_var t ∧ is_alloc_var s) ∧
      (∀ c, sptree.lookup s cs.to_eq = some c → sptree.lookup c cs.from_eq = none) ∧
      set_eq cs t s = ⟨sptree.insert t cs.next (sptree.insert s cs.next cs.to_eq),
        sptree.insert cs.next t cs.from_eq, cs.store_to_eq, cs.next + 1⟩) ∨
    ((is_alloc_var t ∧ is_alloc_var s) ∧
      ∃ c rep, sptree.lookup s cs.to_eq = some c ∧ sptree.lookup c cs.from_eq = some rep ∧
      set_eq cs t s = ⟨sptree.insert t c cs.to_eq, sptree.insert c t cs.from_eq,
        cs.store_to_eq, cs.next⟩) := by
  by_cases h : is_alloc_var t ∧ is_alloc_var s
  · right
    cases hs : sptree.lookup s cs.to_eq with
    | none => left; simp [set_eq, h, hs]
    | some c =>
        cases hc : sptree.lookup c cs.from_eq with
        | none => left; simp [set_eq, h, hs, hc]
        | some rep => right; simp [set_eq, h, hs, hc]
  · left; exact ⟨h, by simp only [set_eq, h, if_false]⟩

/-- the three shapes of `set_store_eq` -/
theorem set_store_eq_cases (cs : copy_state) (name : stackLang.store_name) (y : Nat) :
    set_store_eq cs name y = empty_eq ∨
    ((∀ c, sptree.lookup y cs.to_eq = some c → sptree.lookup c cs.from_eq = none) ∧
      set_store_eq cs name y = ⟨sptree.insert y cs.next cs.to_eq,
        sptree.insert cs.next y cs.from_eq, (name,cs.next) :: cs.store_to_eq, cs.next + 1⟩) ∨
    (∃ c rep, sptree.lookup y cs.to_eq = some c ∧ sptree.lookup c cs.from_eq = some rep ∧
      set_store_eq cs name y = ⟨cs.to_eq, cs.from_eq, (name,c) :: cs.store_to_eq, cs.next⟩) := by
  by_cases h : is_alloc_var y
  · right
    cases hs : sptree.lookup y cs.to_eq with
    | none => left; simp [set_store_eq, h, hs]
    | some c =>
        cases hc : sptree.lookup c cs.from_eq with
        | none => left; simp [set_store_eq, h, hs, hc]
        | some rep => right; simp [set_store_eq, h, hs, hc]
  · left; simp only [set_store_eq, h, if_false]

/-- `remove_eqs` forgets everything, or none of the variables had an equation -/
theorem remove_eqs_cases (vs : List Nat) (cs : copy_state) :
    remove_eqs cs vs = empty_eq ∨
    (remove_eqs cs vs = cs ∧ ∀ v ∈ vs, sptree.lookup v cs.to_eq = none) := by
  induction vs generalizing cs with
  | nil => right; simp [remove_eqs]
  | cons v vs ih =>
      cases hv : sptree.lookup v cs.to_eq with
      | none =>
          have he : remove_eq cs v = cs := by simp [remove_eq, hv]
          rcases ih cs with h | ⟨h, h'⟩
          · left; simp [remove_eqs, he, h]
          · right; simp [remove_eqs, he, h, hv]; exact h'
      | some c =>
          have he : remove_eq cs v = empty_eq := by simp [remove_eq, hv]
          left
          rcases ih empty_eq with h | ⟨h, _⟩ <;> simp [remove_eqs, he, h]

theorem empty_models {α C F : Type} (st : wordSem.state α C F) : CPstate_models empty_eq st := by
  constructor
  · intro v c vr hv hc
    simp [empty_eq, _root_.Aux.lookup_LN] at hv
  · intro s c vr hs hc
    simp [empty_eq, HOL.ALOOKUP] at hs

/-- general form of the `remove_eq` model lemmas: the new state may differ at the removed variables -/
theorem remove_eqs_model {α C F : Type} (cs : copy_state) (vs : List Nat)
    (st st' : wordSem.state α C F) (hi : CPstate_inv cs) (hm : CPstate_models cs st)
    (hs : st'.store = st.store)
    (hl : ∀ v, v ∉ vs → sptree.lookup v st'.locals = sptree.lookup v st.locals) :
    CPstate_models (remove_eqs cs vs) st' := by
  rcases remove_eqs_cases vs cs with h | ⟨h, hn⟩
  · rw [h]; exact empty_models st'
  · rw [h]
    have key : ∀ v c, sptree.lookup v cs.to_eq = some c →
        sptree.lookup v st'.locals = sptree.lookup v st.locals := by
      intro v c hv
      apply hl
      intro hmem
      rw [hn v hmem] at hv
      cases hv
    constructor
    · intro v c vr hv hc
      rw [key v c hv, key vr c (hi.2.2.2 c vr hc)]
      exact hm.1 v c vr hv hc
    · intro s c vr hv hc
      rw [hs, key vr c (hi.2.2.2 c vr hc)]
      exact hm.2 s c vr hv hc

theorem set_eq_model {α C F : Type} (cs : copy_state) (t s : Nat) (st : wordSem.state α C F)
    (hi : CPstate_inv cs) (ht : sptree.lookup t cs.to_eq = none) (hm : CPstate_models cs st)
    (hts : sptree.lookup s st.locals = sptree.lookup t st.locals) :
    CPstate_models (set_eq cs t s) st := by
  obtain ⟨i1, i2, i3, i4⟩ := hi
  obtain ⟨m1, m2⟩ := hm
  rcases set_eq_cases cs t s with ⟨_, h⟩ | ⟨_, hn, h⟩ | ⟨_, c0, rep, hs, hc, h⟩
  · rw [h]; exact ⟨m1, m2⟩
  · rw [h]
    constructor
    · intro v c vr
      simp only [_root_.Aux.lookup_insert]
      have := i1 v c
      have := m1 v c vr
      grind
    · intro n c vr
      simp only [_root_.Aux.lookup_insert]
      have := i3 n c
      have := m2 n c vr
      grind
  · rw [h]
    have h0 := m1 s c0 rep hs hc
    constructor
    · intro v c vr
      simp only [_root_.Aux.lookup_insert]
      have := m1 v c vr
      have := m1 v c0 rep
      grind
    · intro n c vr
      simp only [_root_.Aux.lookup_insert]
      have := m2 n c vr
      have := m2 n c0 rep
      grind

theorem set_store_eq_model {α C F : Type} (cs : copy_state) (n : stackLang.store_name) (y : Nat)
    (st : wordSem.state α C F) (hi : CPstate_inv cs)
    (m1 : ∀ v c vrep, sptree.lookup v cs.to_eq = some c → sptree.lookup c cs.from_eq = some vrep →
      sptree.lookup v st.locals = sptree.lookup vrep st.locals)
    (m2 : ∀ s c vrep, s ≠ n → HOL.ALOOKUP cs.store_to_eq s = some c →
      sptree.lookup c cs.from_eq = some vrep →
      HOL.FLOOKUP st.store s = sptree.lookup vrep st.locals)
    (hy : HOL.FLOOKUP st.store n = sptree.lookup y st.locals) :
    CPstate_models (set_store_eq cs n y) st := by
  obtain ⟨i1, i2, i3, i4⟩ := hi
  rcases set_store_eq_cases cs n y with h | ⟨hn, h⟩ | ⟨c0, rep, hs, hc, h⟩
  · rw [h]; exact empty_models st
  · rw [h]
    constructor
    · intro v c vr
      simp only [_root_.Aux.lookup_insert]
      have := i1 v c
      have := m1 v c vr
      grind
    · intro s c vr
      simp only [_root_.Aux.lookup_insert, HOL.ALOOKUP]
      have := i3 s c
      have := m2 s c vr
      grind
  · rw [h]
    have h0 := m1 y c0 rep hs hc
    constructor
    · exact m1
    · intro s c vr
      simp only [HOL.ALOOKUP]
      have := m2 s c vr
      grind

/-- a successful shared-memory instruction changes at most the given variable, and not the store -/
theorem share_inst_frame {α C F : Type} (op : asm.memop) (v : Nat) (ad : HOL.word α)
    (st st' : wordSem.state α C F)
    (h : share_inst op v ad st = ((none : Option (wordSem.result α)), st')) :
    st'.store = st.store ∧
      ∀ x, x ≠ v → sptree.lookup x st'.locals = sptree.lookup x st.locals := by
  cases op <;>
    simp only [share_inst, sh_mem_set_var, sh_mem_store, sh_mem_store_byte, sh_mem_store16,
      sh_mem_store32] at h <;>
    (repeat' split at h) <;> cases h <;> refine ⟨rfl, ?_⟩ <;> intro x hx <;>
    simp [set_var, _root_.Aux.lookup_insert, hx]

end Aux.M13PartH

namespace word_copyProof
open HOL word_copy wordSem reg_alloc
open stackLang (store_name)

/- HOL4: CPstate_inv cs ⇒ c ∈ domain cs.from_eq ∧ c' ∈ domain cs.from_eq ∧ c ≠ c' ⇒ lookup c cs.from_eq ≠ lookup c' cs.from_eq -/
theorem unique_rep : CPstate_inv cs → sptree.domain cs.from_eq c → sptree.domain cs.from_eq c' → c ≠ c' → sptree.lookup c cs.from_eq ≠ sptree.lookup c' cs.from_eq := by
  intro hi hc hc' hcc' heq
  obtain ⟨v, hv⟩ := (Aux.domain_iff cs.from_eq c).mp hc
  obtain ⟨v', hv'⟩ := (Aux.domain_iff cs.from_eq c').mp hc'
  have hto : sptree.lookup v cs.to_eq = some c := hi.2.2.2 c v hv
  have hto' : sptree.lookup v' cs.to_eq = some c' := hi.2.2.2 c' v' hv'
  have hvvv : v = v' := Option.some.inj (hv.symm.trans (heq.trans hv'))
  subst v'
  exact hcc' (Option.some.inj (hto.symm.trans hto'))
/- HOL4: CPstate_inv empty_eq -/
theorem empty_eq_inv : CPstate_inv empty_eq := by
  unfold CPstate_inv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v c h
    have h' : sptree.lookup v (HOL.LN : HOL.num_map Nat) = some c := by simpa [empty_eq] using h
    rw [Aux.lookup_LN] at h'
    cases h'
  · intro c h
    rcases (Aux.domain_iff (HOL.LN : HOL.num_map Nat) c).mp (by simpa [empty_eq] using h) with ⟨v, hv⟩
    rw [Aux.lookup_LN] at hv
    cases hv
  · intro s c h
    have h' : HOL.ALOOKUP ([] : List (stackLang.store_name × Nat)) s = some c := by simpa [empty_eq] using h
    simp [HOL.ALOOKUP] at h'
  · intro c v h
    have h' : sptree.lookup c (HOL.LN : HOL.num_map Nat) = some v := by simpa [empty_eq] using h
    rw [Aux.lookup_LN] at h'
    cases h'
/- HOL4: ∀cs v. CPstate_inv cs ⇒ CPstate_inv (remove_eq cs v) -/
theorem remove_eq_inv : ∀ cs v, CPstate_inv cs → CPstate_inv (remove_eq cs v) := by
  intro cs v h
  cases hv : sptree.lookup v cs.to_eq with
  | none => simpa [remove_eq, hv] using h
  | some c =>
      have he : remove_eq cs v = empty_eq := by simp [remove_eq, hv]
      rw [he]
      exact empty_eq_inv
/- HOL4: ∀vv cs. CPstate_inv cs ⇒ CPstate_inv (remove_eqs cs vv) -/
theorem remove_eqs_inv : ∀ vv cs, CPstate_inv cs → CPstate_inv (remove_eqs cs vv) := by
  intro vv
  induction vv with
  | nil => intro cs h; simpa [remove_eqs] using h
  | cons v vv ih =>
      intro cs h
      apply ih
      exact remove_eq_inv cs v h
/- HOL4: n < n + 1 ∧ (x < y ∧ y < z ⇒ x < z) -/
theorem n_lt_n1 {n x y z : Nat} : n < n + 1 ∧ (x < y ∧ y < z → x < z) := by omega
/- HOL4: CPstate_inv cs ∧ lookup t cs.to_eq = NONE ⇒ CPstate_inv (set_eq cs t s) -/
theorem set_eq_inv : CPstate_inv cs ∧ sptree.lookup t cs.to_eq = none → CPstate_inv (set_eq cs t s) := by
  rintro ⟨⟨i1, i2, i3, i4⟩, ht⟩
  rcases Aux.M13PartH.set_eq_cases cs t s with ⟨_, h⟩ | ⟨_, hn, h⟩ | ⟨_, c0, rep, hs, hc, h⟩
  · rw [h]; exact ⟨i1, i2, i3, i4⟩
  · rw [h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v c
      simp only [Aux.lookup_insert]
      have := i1 v c
      grind
    · intro c hd
      obtain ⟨v, hv⟩ := (Aux.domain_iff _ c).mp hd
      simp only [Aux.lookup_insert] at hv
      have := i2 c
      rw [Aux.domain_iff] at this
      grind
    · intro n c hc
      exact Nat.lt_succ_of_lt (i3 n c hc)
    · intro c v
      simp only [Aux.lookup_insert]
      have := i4 c v
      have := i1 v c
      grind
  · rw [h]
    have hlt := i1 s c0 hs
    refine ⟨?_, ?_, i3, ?_⟩
    · intro v c
      simp only [Aux.lookup_insert]
      have := i1 v c
      grind
    · intro c hd
      obtain ⟨v, hv⟩ := (Aux.domain_iff _ c).mp hd
      simp only [Aux.lookup_insert] at hv
      have := i2 c
      rw [Aux.domain_iff] at this
      grind
    · intro c v
      simp only [Aux.lookup_insert]
      have := i4 c v
      grind
/- HOL4: CPstate_inv cs1 ∧ CPstate_inv cs2 ⇒ CPstate_inv (merge_eqs cs1 cs2) -/
theorem merge_eqs_inv : CPstate_inv cs1 ∧ CPstate_inv cs2 → CPstate_inv (merge_eqs cs1 cs2) := by
  rintro ⟨⟨i1, i2, i3, i4⟩, ⟨j1, j2, j3, j4⟩⟩
  have hmax : ∀ c, c < cs1.next → c < (merge_eqs cs1 cs2).next := by
    intro c hc
    simp only [merge_eqs, HOL.MAX]
    split <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v c h
    exact hmax c (i1 v c (Aux.M13PartH.lookup_inter_eq_some h).1)
  · intro c hd
    obtain ⟨v, hv⟩ := (Aux.domain_iff _ c).mp hd
    exact hmax c (i2 c ((Aux.domain_iff _ c).mpr ⟨v, (Aux.M13PartH.lookup_inter_eq_some hv).1⟩))
  · intro s c h
    exact hmax c (i3 s c (Aux.M13PartH.ALOOKUP_FILTER_some _ _ _ _ h).1)
  · intro c v h
    have h' := Aux.M13PartH.lookup_inter_eq_some h
    exact Aux.M13PartH.lookup_inter_eq_intro (i4 c v h'.1) (j4 c v h'.2)
/- HOL4: CPstate_inv cs ⇒ CPstate_inv (set_store_eq cs name e) -/
theorem set_store_eq_inv : CPstate_inv cs → CPstate_inv (set_store_eq cs name e) := by
  intro hi
  obtain ⟨i1, i2, i3, i4⟩ := hi
  rcases Aux.M13PartH.set_store_eq_cases cs name e with h | ⟨hn, h⟩ | ⟨c0, rep, hs, hc, h⟩
  · rw [h]; exact empty_eq_inv
  · rw [h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v c
      simp only [Aux.lookup_insert]
      have := i1 v c
      grind
    · intro c hd
      obtain ⟨v, hv⟩ := (Aux.domain_iff _ c).mp hd
      simp only [Aux.lookup_insert] at hv
      have := i2 c
      rw [Aux.domain_iff] at this
      grind
    · intro n c
      simp only [HOL.ALOOKUP]
      have := i3 n c
      grind
    · intro c v
      simp only [Aux.lookup_insert]
      have := i4 c v
      have := i1 v c
      grind
  · rw [h]
    refine ⟨i1, i2, ?_, i4⟩
    intro n c
    simp only [HOL.ALOOKUP]
    have := i3 n c
    have := i1 e c0 hs
    grind
/- HOL4: CPstate_inv cs ∧ lookup_eq cs x = lookup_eq cs y ⇒ x = y ∨ x ≠ y ∧ ∃c rep. lookup x cs.to_eq = SOME c ∧ lookup y cs.to_eq = SOME c ∧ lookup c cs.from_eq = SOME rep -/
theorem same_classD : CPstate_inv cs → lookup_eq cs x = lookup_eq cs y → x = y ∨ (x ≠ y ∧ ∃ c rep, sptree.lookup x cs.to_eq = some c ∧ sptree.lookup y cs.to_eq = some c ∧ sptree.lookup c cs.from_eq = some rep) := by
  intro hi hxy
  by_cases hne : x = y
  · exact Or.inl hne
  · right
    refine ⟨hne, ?_⟩
    cases hx : sptree.lookup x cs.to_eq with
    | none =>
        cases hy : sptree.lookup y cs.to_eq with
        | none => exact False.elim (hne (by simpa [lookup_eq, hx, hy] using hxy))
        | some c =>
            cases hc : sptree.lookup c cs.from_eq with
            | none => exact False.elim (hne (by simpa [lookup_eq, hx, hy, hc] using hxy))
            | some rep =>
                have hrep : sptree.lookup rep cs.to_eq = some c := hi.2.2.2 c rep hc
                have hxr : x = rep := by simpa [lookup_eq, hx, hy, hc] using hxy
                have hbad : sptree.lookup x cs.to_eq = some c := by simpa [hxr] using hrep
                rw [hx] at hbad
                cases hbad
    | some c =>
        cases hc : sptree.lookup c cs.from_eq with
        | none =>
            cases hy : sptree.lookup y cs.to_eq with
            | none => exact False.elim (hne (by simpa [lookup_eq, hx, hy, hc] using hxy))
            | some c' =>
                cases hc' : sptree.lookup c' cs.from_eq with
                | none => exact False.elim (hne (by simpa [lookup_eq, hx, hy, hc, hc'] using hxy))
                | some rep =>
                    have hrep : sptree.lookup rep cs.to_eq = some c' := hi.2.2.2 c' rep hc'
                    have hxr : x = rep := by simpa [lookup_eq, hx, hc, hy, hc'] using hxy
                    have hto : sptree.lookup x cs.to_eq = some c' := by simpa [hxr] using hrep
                    have hcc : c = c' := Option.some.inj (hx.symm.trans hto)
                    subst c'
                    rw [hc] at hc'
                    cases hc'
        | some rep =>
            cases hy : sptree.lookup y cs.to_eq with
            | none =>
                have hrep : sptree.lookup rep cs.to_eq = some c := hi.2.2.2 c rep hc
                have hyr : y = rep := by simpa [lookup_eq, hx, hc, hy] using hxy.symm
                have hbad : sptree.lookup y cs.to_eq = some c := by simpa [hyr] using hrep
                rw [hy] at hbad
                cases hbad
            | some c' =>
                cases hc' : sptree.lookup c' cs.from_eq with
                | none =>
                    have hyr : y = rep := by simpa [lookup_eq, hx, hc, hy, hc'] using hxy.symm
                    have hto : sptree.lookup y cs.to_eq = some c := by
                      simpa [hyr] using (hi.2.2.2 c rep hc)
                    have hcc : c = c' := Option.some.inj (hto.symm.trans hy)
                    subst c'
                    rw [hc'] at hc
                    cases hc
                | some rep' =>
                    have hrep : rep = rep' := by simpa [lookup_eq, hx, hc, hy, hc'] using hxy
                    have hto : sptree.lookup rep cs.to_eq = some c := hi.2.2.2 c rep hc
                    have hto' : sptree.lookup rep' cs.to_eq = some c' := hi.2.2.2 c' rep' hc'
                    have hcc : c = c' := by
                      subst rep'
                      exact Option.some.inj (hto.symm.trans hto')
                    subst c'
                    refine ⟨c, rep, ?_, ?_, hc⟩
                    · rfl
                    · rfl
/- HOL4: CPstate_inv cs ∧ lookup_store_eq cs x = SOME (lookup_eq cs y) ⇒ ∃c rep. ALOOKUP cs.store_to_eq x = SOME c ∧ lookup y cs.to_eq = SOME c ∧ lookup c cs.from_eq = SOME rep -/
theorem same_classD' : CPstate_inv cs → lookup_store_eq cs x = some (lookup_eq cs y) → ∃ c rep, HOL.ALOOKUP cs.store_to_eq x = some c ∧ sptree.lookup y cs.to_eq = some c ∧ sptree.lookup c cs.from_eq = some rep := by
  intro hi h
  unfold lookup_store_eq at h
  cases ha : HOL.ALOOKUP cs.store_to_eq x with
  | none => simp [ha] at h
  | some c =>
      cases hc : sptree.lookup c cs.from_eq with
      | none => simp [ha, hc] at h
      | some rep =>
          have heq : rep = lookup_eq cs y := by simpa [ha, hc] using h
          cases hy : sptree.lookup y cs.to_eq with
          | none =>
              have hto : sptree.lookup rep cs.to_eq = some c := hi.2.2.2 c rep hc
              have hty : lookup_eq cs y = y := by simp [lookup_eq, hy]
              have hyc : sptree.lookup y cs.to_eq = some c := by simpa [heq, hty] using hto
              rw [hy] at hyc
              cases hyc
          | some c' =>
              cases hc' : sptree.lookup c' cs.from_eq with
              | none =>
                  have hty : lookup_eq cs y = y := by simp [lookup_eq, hy, hc']
                  have hto : sptree.lookup rep cs.to_eq = some c := hi.2.2.2 c rep hc
                  have hyc : sptree.lookup y cs.to_eq = some c := by simpa [heq, hty] using hto
                  have hcc : c = c' := Option.some.inj (hyc.symm.trans hy)
                  subst c'
                  rw [hc] at hc'
                  cases hc'
              | some rep' =>
                  have hrr : rep = rep' := by simpa [lookup_eq, hy, hc'] using heq
                  have hcc : c = c' := by
                    by_cases hcc : c = c'
                    · exact hcc
                    · exfalso
                      apply hcc
                      apply False.elim
                      apply (unique_rep hi
                        ((Aux.domain_iff _ _).mpr ⟨rep, hc⟩)
                        ((Aux.domain_iff _ _).mpr ⟨rep', hc'⟩) hcc)
                      exact hc.trans ((congrArg some hrr).trans hc'.symm)
                  subst c'
                  subst rep'
                  refine ⟨c, rep, ?_, ?_, hc⟩
                  · rfl
                  · rfl
/- HOL4: ∀cs r v. (r=v ∧ lookup v cs.to_eq = NONE ∨ (∃c. lookup v cs.to_eq = SOME c ∧ lookup c cs.from_eq = SOME r)) ⇒ lookup_eq cs v = r -/
theorem lookup_eqI : ∀ cs r v, (r = v ∧ sptree.lookup v cs.to_eq = none ∨ (∃ c, sptree.lookup v cs.to_eq = some c ∧ sptree.lookup c cs.from_eq = some r)) → lookup_eq cs v = r := by
  intro cs r v h
  cases hv : sptree.lookup v cs.to_eq with
  | none =>
      simp [lookup_eq, hv]
      exact h.elim (fun h => h.1.symm) (fun h => by simp [hv] at h)
  | some c =>
      cases hc : sptree.lookup c cs.from_eq with
      | none =>
          exfalso
          rcases h with h | ⟨c', hv', hc'⟩
          · simp [hv] at h
          · have : c' = c := by simpa [hv] using hv'.symm
            subst c'
            simp [hc] at hc'
      | some rep =>
          rcases h with h | ⟨c', hv', hc'⟩
          · simp [hv] at h
          · have he : c' = c := by simpa [hv] using hv'.symm
            subst c'
            have hr : r = rep := by simpa [hc] using hc'.symm
            simp [lookup_eq, hv, hc, hr]
/- HOL4: ¬both_alloc_vars (t,s) ⇒ lookup_eq (set_eq cs t s) v = lookup_eq cs v -/
theorem lookup_eq_set_eq_not_alloc_var : ¬ both_alloc_vars (t,s) → lookup_eq (set_eq cs t s) v = lookup_eq cs v := by
  intro h
  have hc : ¬ (is_alloc_var t ∧ is_alloc_var s) := by simpa [both_alloc_vars] using h
  simp [set_eq, hc]
/- HOL4: CPstate_inv cs ∧ both_alloc_vars (t,s) ⇒ lookup t cs.to_eq = NONE ⇒ lookup_eq cs s = lookup_eq cs v ⇒ lookup_eq (set_eq cs t s) v = t -/
theorem lookup_eq_set_eq_is_alloc_var1 : CPstate_inv cs ∧ both_alloc_vars (t,s) → sptree.lookup t cs.to_eq = none → lookup_eq cs s = lookup_eq cs v → lookup_eq (set_eq cs t s) v = t := by
  rintro ⟨hi, hb⟩ ht heq
  rcases Aux.M13PartH.set_eq_cases cs t s with ⟨h, _⟩ | ⟨_, hn, h⟩ | ⟨_, c0, rep, hs, hc, h⟩
  · exact absurd hb h
  · rw [h]
    rcases same_classD hi heq with rfl | ⟨_, c, r, h1, h2, h3⟩
    · simp [lookup_eq, Aux.lookup_insert]
    · rw [hn c h1] at h3; cases h3
  · rw [h]
    rcases same_classD hi heq with rfl | ⟨_, c, r, h1, h2, h3⟩
    · simp [lookup_eq, Aux.lookup_insert, hs]
    · have hcc : c = c0 := Option.some.inj (h1.symm.trans hs)
      subst hcc
      simp [lookup_eq, Aux.lookup_insert, h2]
/- HOL4: CPstate_inv cs ∧ both_alloc_vars (t,s) ⇒ lookup t cs.to_eq = NONE ⇒ v ≠ t ⇒ lookup_eq cs s ≠ lookup_eq cs v ⇒ lookup_eq (set_eq cs t s) v = lookup_eq cs v -/
theorem lookup_eq_set_eq_is_alloc_var2 : CPstate_inv cs ∧ both_alloc_vars (t,s) → sptree.lookup t cs.to_eq = none → v ≠ t → lookup_eq cs s ≠ lookup_eq cs v → lookup_eq (set_eq cs t s) v = lookup_eq cs v := by
  rintro ⟨hi, hb⟩ ht hvt hne
  have hvs : v ≠ s := by rintro rfl; exact hne rfl
  rcases Aux.M13PartH.set_eq_cases cs t s with ⟨h, _⟩ | ⟨_, hn, h⟩ | ⟨_, c0, rep, hs, hc, h⟩
  · exact absurd hb h
  · rw [h]
    cases hv : sptree.lookup v cs.to_eq with
    | none => simp [lookup_eq, Aux.lookup_insert, hvt, hvs, hv]
    | some c =>
        have hlt : c ≠ cs.next := Nat.ne_of_lt (hi.1 v c hv)
        simp [lookup_eq, Aux.lookup_insert, hvt, hvs, hv, hlt]
  · rw [h]
    cases hv : sptree.lookup v cs.to_eq with
    | none => simp [lookup_eq, Aux.lookup_insert, hvt, hv]
    | some c =>
        have hlt : c ≠ c0 := by
          rintro rfl
          exact hne (by simp [lookup_eq, hs, hv, hc])
        simp [lookup_eq, Aux.lookup_insert, hvt, hv, hlt]
/- HOL4: CPstate_inv cs ∧ both_alloc_vars (t,s) ⇒ lookup_eq (set_eq cs t s) t = t -/
theorem lookup_eq_set_eq_t : CPstate_inv cs ∧ both_alloc_vars (t,s) → lookup_eq (set_eq cs t s) t = t := by
  rintro ⟨_, ⟨ht, hs⟩⟩
  cases hq : sptree.lookup s cs.to_eq with
  | none => simp [set_eq, ht, hs, hq, lookup_eq, Aux.lookup_insert]
  | some c =>
      cases hc : sptree.lookup c cs.from_eq with
      | none => simp [set_eq, ht, hs, hq, hc, lookup_eq, Aux.lookup_insert]
      | some rep => simp [set_eq, ht, hs, hq, hc, lookup_eq, Aux.lookup_insert]
/- HOL4: CPstate_inv cs ∧ both_alloc_vars (t,s) ⇒ lookup t cs.to_eq = NONE ⇒ lookup_eq (set_eq cs t s) s = t -/
theorem lookup_eq_set_eq_s : CPstate_inv cs ∧ both_alloc_vars (t,s) → sptree.lookup t cs.to_eq = none → lookup_eq (set_eq cs t s) s = t := by
  rintro ⟨_, ⟨ht, hs⟩⟩ htn
  cases hq : sptree.lookup s cs.to_eq with
  | none => simp [set_eq, ht, hs, htn, hq, lookup_eq, Aux.lookup_insert]
  | some c =>
      cases hc : sptree.lookup c cs.from_eq with
      | none => simp [set_eq, ht, hs, htn, hq, hc, lookup_eq, Aux.lookup_insert]
      | some rep => simp [set_eq, ht, hs, htn, hq, hc, lookup_eq, Aux.lookup_insert]
/- HOL4: CPstate_inv cs ⇒ lookup t cs.to_eq = NONE ⇒ lookup_eq (set_eq cs t s) v = r ⇒ (r=t ⇒ v=t ∨ lookup_eq cs v = lookup_eq cs s) ∧ (r≠t ⇒ r = lookup_eq cs v) -/
theorem lookup_eq_set_eqD : CPstate_inv cs → sptree.lookup t cs.to_eq = none → lookup_eq (set_eq cs t s) v = r → (r = t → v = t ∨ lookup_eq cs v = lookup_eq cs s) ∧ (r ≠ t → r = lookup_eq cs v) := by
  intro hi ht hr
  by_cases hb : both_alloc_vars (t,s)
  · by_cases hvt : v = t
    · subst hvt
      rw [lookup_eq_set_eq_t ⟨hi, hb⟩] at hr
      exact ⟨fun _ => Or.inl rfl, fun h => absurd hr.symm h⟩
    · by_cases hsv : lookup_eq cs s = lookup_eq cs v
      · rw [lookup_eq_set_eq_is_alloc_var1 ⟨hi, hb⟩ ht hsv] at hr
        exact ⟨fun _ => Or.inr hsv.symm, fun h => absurd hr.symm h⟩
      · rw [lookup_eq_set_eq_is_alloc_var2 ⟨hi, hb⟩ ht hvt hsv] at hr
        refine ⟨fun h => Or.inl ?_, fun _ => hr.symm⟩
        have he : remove_eq cs t = cs := by simp [remove_eq, ht]
        subst h
        cases hv : sptree.lookup v cs.to_eq with
        | none => simpa [lookup_eq, hv] using hr
        | some c =>
            cases hc : sptree.lookup c cs.from_eq with
            | none => simpa [lookup_eq, hv, hc] using hr
            | some rep =>
                have hrep : rep = r := by simpa [lookup_eq, hv, hc] using hr
                have hto := hi.2.2.2 c rep hc
                rw [hrep, ht] at hto
                cases hto
  · rw [lookup_eq_set_eq_not_alloc_var hb] at hr
    refine ⟨fun h => Or.inl ?_, fun _ => hr.symm⟩
    subst h
    cases hv : sptree.lookup v cs.to_eq with
    | none => simpa [lookup_eq, hv] using hr
    | some c =>
        cases hc : sptree.lookup c cs.from_eq with
        | none => simpa [lookup_eq, hv, hc] using hr
        | some rep =>
            have hrep : rep = r := by simpa [lookup_eq, hv, hc] using hr
            have hto := hi.2.2.2 c rep hc
            rw [hrep, ht] at hto
            cases hto
/- HOL4: CPstate_models cs (s with locals_size := ls) = CPstate_models cs s /\ ... -/
theorem CPstate_models_with_const {α C F : Type} (s : wordSem.state α C F) (g : wordSem.gc_fun_type α) (db : wordSem.buffer α α) (cb : wordSem.buffer α (Fin 8)) (co : Nat → C × List (Nat × Nat × wordLang.prog × backend_common.metadata)) (c : C → List (Nat × Nat × wordLang.prog × backend_common.metadata) → Option (List word8 × List (HOL.word α) × C)) (smd md : HOL.set (HOL.word α)) (m : HOL.word α → wordSem.word_loc α) (xs : List (wordSem.stack_frame α)) :
  (CPstate_models cs ({s with locals_size := ls}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with fp_regs := fp}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with stack := xs}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with stack_limit := sl}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with stack_max := sm}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with stack_size := ssize}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with memory := m}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with mdomain := md}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with sh_mdomain := smd}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with permute := p}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with compile := c}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with compile_oracle := co}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with code_buffer := cb}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with data_buffer := db}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with gc_fun := g}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with handler := hd}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with clock := clk}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with termdep := tdep}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with code := cd}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with be := b}) ↔ CPstate_models cs s) ∧
  (CPstate_models cs ({s with ffi := ffi}) ↔ CPstate_models cs s) := by
  simp [CPstate_models]
/- HOL4: CPstate_models cs st ⇒ lookup (lookup_eq cs v) st.locals = lookup v st.locals -/
theorem CPstate_model {α C F : Type} (st : wordSem.state α C F) : CPstate_models cs st → sptree.lookup (lookup_eq cs v) st.locals = sptree.lookup v st.locals := by
  intro hm
  unfold lookup_eq
  cases hv : sptree.lookup v cs.to_eq with
  | none => simp [hv]
  | some c =>
      cases hc : sptree.lookup c cs.from_eq with
      | none => simp [hv, hc]
      | some vr =>
          simpa [hv, hc] using (hm.1 v c vr hv hc).symm
/- HOL4: CPstate_inv cs ∧ (...) ⇒ CPstate_models cs st -/
theorem CPstate_modelsI {α C F : Type} (st : wordSem.state α C F) : CPstate_inv cs ∧ (∀ x y, lookup_eq cs x = lookup_eq cs y → sptree.lookup x st.locals = sptree.lookup y st.locals) ∧ (∀ x y, lookup_store_eq cs x = some (lookup_eq cs y) → HOL.FLOOKUP st.store x = sptree.lookup y st.locals) → CPstate_models cs st := by
  rintro ⟨hinv, hloc, hstore⟩
  constructor
  · intro v c vr hv hc
    have hv' := hinv.2.2.2 c vr hc
    apply hloc v vr
    simp [lookup_eq, hv, hc, hv']
  · intro s c vr hs hc
    apply hstore s vr
    unfold lookup_store_eq
    have hv := hinv.2.2.2 c vr hc
    simp [hs, hc, lookup_eq, hv]
/- HOL4: CPstate_inv cs ∧ CPstate_models cs st ⇒ (...) -/
theorem CPstate_modelsD {α C F : Type} (st : wordSem.state α C F) : CPstate_inv cs ∧ CPstate_models cs st → (∀ x y, lookup_eq cs x = lookup_eq cs y → sptree.lookup x st.locals = sptree.lookup y st.locals) ∧ (∀ x y, lookup_store_eq cs x = some (lookup_eq cs y) → HOL.FLOOKUP st.store x = sptree.lookup y st.locals) := by
  rintro ⟨hinv, hm⟩
  constructor
  · intro x y hxy
    calc
      sptree.lookup x st.locals = sptree.lookup (lookup_eq cs x) st.locals :=
        (CPstate_model (cs := cs) (v := x) st hm).symm
      _ = sptree.lookup (lookup_eq cs y) st.locals := congrArg (fun z => sptree.lookup z st.locals) hxy
      _ = sptree.lookup y st.locals := CPstate_model (cs := cs) (v := y) st hm
  · intro x y hxy
    unfold lookup_store_eq at hxy
    cases ha : HOL.ALOOKUP cs.store_to_eq x with
    | none => simp [ha] at hxy
    | some c =>
        cases hb : sptree.lookup c cs.from_eq with
        | none => simp [ha, hb] at hxy
        | some vr =>
            have hv : vr = lookup_eq cs y := by simpa [ha, hb] using hxy
            calc
              HOL.FLOOKUP st.store x = sptree.lookup (lookup_eq cs y) st.locals := by
                rw [← hv]
                exact hm.2 x c vr ha hb
              _ = sptree.lookup y st.locals := CPstate_model (cs := cs) (v := y) st hm
/- HOL4: CPstate_models cs st ⇒ CPstate_models (remove_eq cs t) st -/
theorem remove_eq_model {α C F : Type} (st : wordSem.state α C F) : CPstate_models cs st → CPstate_models (remove_eq cs t) st := by
  intro hm
  cases h : sptree.lookup t cs.to_eq with
  | none => simpa [remove_eq, h] using hm
  | some c =>
      have he : remove_eq cs t = empty_eq := by simp [remove_eq, h]
      rw [he]
      unfold CPstate_models
      constructor
      · intro v c vr hv hc
        have hv' : sptree.lookup v (HOL.LN : HOL.num_map Nat) = some c := by simpa [empty_eq] using hv
        rw [Aux.lookup_LN] at hv'
        cases hv'
      · intro s c vr hs hc
        have hs' : HOL.ALOOKUP ([] : List (stackLang.store_name × Nat)) s = some c := by simpa [empty_eq] using hs
        simp [HOL.ALOOKUP] at hs'
/- HOL4: CPstate_inv cs ∧ CPstate_models cs st ∧ st'.locals = insert t val st.locals ∧ st'.store = st.store ⇒ CPstate_models (remove_eq cs t) st' -/
theorem remove_eq_model_insert' {α C F : Type} (st st' : wordSem.state α C F) (val : wordSem.word_loc α) : CPstate_inv cs ∧ CPstate_models cs st ∧ st'.locals = sptree.insert t val st.locals ∧ st'.store = st.store → CPstate_models (remove_eq cs t) st' := by
  rintro ⟨hi, hm, hl, hs⟩
  cases ht : sptree.lookup t cs.to_eq with
  | some c =>
      have he : remove_eq cs t = empty_eq := by simp [remove_eq, ht]
      rw [he]
      unfold CPstate_models
      constructor
      · intro v c vr hv hc
        have hv' : sptree.lookup v (HOL.LN : HOL.num_map Nat) = some c := by
          simpa [empty_eq] using hv
        rw [Aux.lookup_LN] at hv'
        cases hv'
      · intro s c vr hs hc
        have hs' : HOL.ALOOKUP ([] : List (stackLang.store_name × Nat)) s = some c := by
          simpa [empty_eq] using hs
        simp [HOL.ALOOKUP] at hs'
  | none =>
      have he : remove_eq cs t = cs := by simp [remove_eq, ht]
      rw [he]
      have hvt : ∀ v c, sptree.lookup v cs.to_eq = some c → v ≠ t := by
        intro v c hv hEq
        subst v
        rw [ht] at hv
        cases hv
      have hrt : ∀ c vr, sptree.lookup c cs.from_eq = some vr → vr ≠ t := by
        intro c vr hc hEq
        subst vr
        have hto := hi.2.2.2 c t hc
        rw [ht] at hto
        cases hto
      unfold CPstate_models at *
      rw [hl, hs]
      constructor
      · intro v c vr hv hc
        have hv' := hm.1 v c vr hv hc
        simp [Aux.lookup_insert, hvt v c hv, hrt c vr hc] at hv' ⊢
        exact hv'
      · intro s c vr ha hc
        simpa [hs, Aux.lookup_insert, hrt c vr hc] using hm.2 s c vr ha hc
/- HOL4: CPstate_inv cs ⇒ CPstate_models cs st ⇒ CPstate_models (remove_eq cs t) (st with locals := insert t val st.locals) -/
theorem remove_eq_model_insert {α C F : Type} (st : wordSem.state α C F) (val : wordSem.word_loc α) : CPstate_inv cs → CPstate_models cs st → CPstate_models (remove_eq cs t) (set_var t val st) := by
  intro hi hm
  apply remove_eq_model_insert' st (set_var t val st) val
  exact ⟨hi, hm, rfl, rfl⟩
/- HOL4: CPstate_inv cs ∧ CPstate_models cs st ⇒ CPstate_models (remove_eq cs t) (set_var t val st) -/
theorem remove_eq_model_set_var {α C F : Type} (st : wordSem.state α C F) (val : wordSem.word_loc α) : CPstate_inv cs ∧ CPstate_models cs st → CPstate_models (remove_eq cs t) (set_var t val st) := by
  rintro ⟨hi, hm⟩
  exact remove_eq_model_insert st val hi hm
/- HOL4: CPstate_models cs st ∧ st'.locals = st.locals ∧ st'.store = st.store ⇒ CPstate_models cs st' -/
theorem CPstate_models_same {α C F D G : Type} (st : wordSem.state α C F) (st' : wordSem.state α D G) : CPstate_models cs st ∧ st'.locals = st.locals ∧ st'.store = st.store → CPstate_models cs st' := by
  rintro ⟨hm, hl, hs⟩
  unfold CPstate_models at *
  constructor
  · intro v c vr hv hc
    simpa [hl] using hm.1 v c vr hv hc
  · intro s c vr ha hc
    simpa [hs, hl] using hm.2 s c vr ha hc
/- HOL4: CPstate_models cs st ⇒ CPstate_models cs (set_fp_var t val st) -/
theorem set_fp_var_model {α C F : Type} (st : wordSem.state α C F) : CPstate_models cs st → CPstate_models cs (set_fp_var t val st) := by
  intro h
  simpa [set_fp_var] using h
/- HOL4: CPstate_models cs1 st ⇒ CPstate_models (merge_eqs cs1 cs2) st -/
theorem merge_eqs_model1 {α C F : Type} (st : wordSem.state α C F) : CPstate_models cs1 st → CPstate_models (merge_eqs cs1 cs2) st := by
  rintro ⟨m1, m2⟩
  constructor
  · intro v c vr hv hc
    exact m1 v c vr (Aux.M13PartH.lookup_inter_eq_some hv).1 (Aux.M13PartH.lookup_inter_eq_some hc).1
  · intro s c vr hs hc
    exact m2 s c vr (Aux.M13PartH.ALOOKUP_FILTER_some _ _ _ _ hs).1 (Aux.M13PartH.lookup_inter_eq_some hc).1
/- HOL4: CPstate_models cs2 st ⇒ CPstate_models (merge_eqs cs1 cs2) st -/
theorem merge_eqs_model2 {α C F : Type} (st : wordSem.state α C F) : CPstate_models cs2 st → CPstate_models (merge_eqs cs1 cs2) st := by
  rintro ⟨m1, m2⟩
  constructor
  · intro v c vr hv hc
    exact m1 v c vr (Aux.M13PartH.lookup_inter_eq_some hv).2 (Aux.M13PartH.lookup_inter_eq_some hc).2
  · intro s c vr hs hc
    exact m2 s c vr (Aux.M13PartH.ALOOKUP_FILTER_some _ _ _ _ hs).2 (Aux.M13PartH.lookup_inter_eq_some hc).2
/- HOL4: (set_eq cs t s).store_to_eq = cs.store_to_eq -/
theorem set_eq_store_to_eq : (set_eq cs t s).store_to_eq = cs.store_to_eq := by
  by_cases h : is_alloc_var t ∧ is_alloc_var s
  · simp only [set_eq, h, ↓reduceIte]
    cases hq : sptree.lookup s cs.to_eq with
    | none => simp [hq]
    | some c =>
      cases hf : sptree.lookup c cs.from_eq with
      | none => simp [hq, hf]
      | some v => simp [hq, hf]
  · simp [set_eq, h]
/- HOL4: CPstate_inv cs ∧ lookup_eq (remove_eq cs t) x = t ⇒ x = t -/
theorem lookup_eq_remove_eq_t : CPstate_inv cs → lookup_eq (remove_eq cs t) x = t → x = t := by
  intro hinv hres
  cases ht : sptree.lookup t cs.to_eq with
  | some c =>
      have he : remove_eq cs t = empty_eq := by simp [remove_eq, ht]
      rw [he] at hres
      simpa [lookup_eq, empty_eq, Aux.lookup_LN] using hres
  | none =>
      cases hx : sptree.lookup x cs.to_eq with
      | none =>
          have hxv : x = t := by simpa [lookup_eq, remove_eq, ht, hx] using hres
          exact hxv
      | some c =>
          cases hc : sptree.lookup c cs.from_eq with
          | none =>
              have hxv : x = t := by simpa [lookup_eq, remove_eq, ht, hx, hc] using hres
              subst x
              rw [hx] at ht
          | some v =>
              have hv : v = t := by simpa [lookup_eq, remove_eq, ht, hx, hc] using hres
              subst v
              have htv := hinv.2.2.2 c t hc
              rw [ht] at htv
              contradiction
/- HOL4: CPstate_inv cs ⇒ lookup t cs.to_eq = NONE ⇒ lookup_store_eq (set_eq cs t s) v = SOME r ⇒ ... -/
theorem lookup_store_eq_set_eqD : CPstate_inv cs → sptree.lookup t cs.to_eq = none → lookup_store_eq (set_eq cs t s) v = some r → (r = t → lookup_store_eq cs v = some (lookup_eq cs s)) ∧ (r ≠ t → lookup_store_eq cs v = some r) := by
  rintro ⟨i1, i2, i3, i4⟩ ht hr
  have hold : lookup_store_eq cs v = some r → r ≠ t := by
    rintro h rfl
    unfold lookup_store_eq at h
    cases ha : HOL.ALOOKUP cs.store_to_eq v with
    | none => simp [ha] at h
    | some c =>
        simp only [ha] at h
        rw [i4 c _ h] at ht
        cases ht
  rcases Aux.M13PartH.set_eq_cases cs t s with ⟨_, h⟩ | ⟨_, hn, h⟩ | ⟨_, c0, rep, hs, hc, h⟩
  · rw [h] at hr
    exact ⟨fun h => absurd h (hold hr), fun _ => hr⟩
  · rw [h] at hr
    have hr' : lookup_store_eq cs v = some r := by
      unfold lookup_store_eq at hr ⊢
      cases ha : HOL.ALOOKUP cs.store_to_eq v with
      | none => simp [ha] at hr
      | some c =>
          have hlt : c ≠ cs.next := Nat.ne_of_lt (i3 v c ha)
          simpa [ha, Aux.lookup_insert, hlt] using hr
    exact ⟨fun h => absurd h (hold hr'), fun _ => hr'⟩
  · rw [h] at hr
    cases ha : HOL.ALOOKUP cs.store_to_eq v with
    | none => simp [lookup_store_eq, ha] at hr
    | some c =>
        by_cases hcc : c = c0
        · subst hcc
          have hrt : t = r := by simpa [lookup_store_eq, ha, Aux.lookup_insert] using hr
          exact ⟨fun _ => by simp [lookup_store_eq, lookup_eq, ha, hs, hc], fun h => absurd hrt.symm h⟩
        · have hr' : lookup_store_eq cs v = some r := by
            simpa [lookup_store_eq, ha, Aux.lookup_insert, hcc] using hr
          exact ⟨fun h => absurd h (hold hr'), fun _ => hr'⟩
/- HOL4: CPstate_inv cs ∧ CPstate_models cs st ∧ both_alloc_vars (t,s) ∧ lookup s st.locals = SOME sval ⇒ ... -/
theorem copy_prop_move_model_aux {α C F : Type} (st : wordSem.state α C F) (sval : wordSem.word_loc α) : CPstate_inv cs ∧ CPstate_models cs st ∧ both_alloc_vars (t,s) ∧ sptree.lookup s st.locals = some sval → CPstate_models (set_eq (remove_eq cs t) t s) (set_var t sval st) := by
  rintro ⟨hi, hm, _, hs⟩
  apply Aux.M13PartH.set_eq_model _ _ _ _ (remove_eq_inv cs t hi)
  · cases ht : sptree.lookup t cs.to_eq with
    | none => simp [remove_eq, ht]
    | some c => simp [remove_eq, ht, empty_eq, Aux.lookup_LN]
  · exact remove_eq_model_insert st sval hi hm
  · simp only [set_var, Aux.lookup_insert, hs, if_true]
    split <;> rfl
/- HOL4: CPstate_inv cs ∧ CPstate_models cs st ∧ lookup s st.locals = SOME sval ⇒ ... -/
theorem set_eq_remove_eq_models {α C F : Type} (st : wordSem.state α C F) (sval : wordSem.word_loc α) : CPstate_inv cs ∧ CPstate_models cs st ∧ sptree.lookup s st.locals = some sval → CPstate_models (set_eq (remove_eq cs t) t s) (set_var t sval st) := by
  rintro ⟨hi, hm, hs⟩
  by_cases hb : both_alloc_vars (t,s)
  · exact copy_prop_move_model_aux st sval ⟨hi, hm, hb, hs⟩
  · have hb' : ¬ (is_alloc_var t ∧ is_alloc_var s) := by simpa [both_alloc_vars] using hb
    simpa [set_eq, hb'] using remove_eq_model_insert st sval hi hm
/- HOL4: CPstate_inv cs ⇒ lookup_eq cs (lookup_eq cs x) = lookup_eq cs x -/
theorem lookup_eq_idempotent : CPstate_inv cs → lookup_eq cs (lookup_eq cs x) = lookup_eq cs x := by
  intro hinv
  cases hx : sptree.lookup x cs.to_eq with
  | none => simp [lookup_eq, hx]
  | some c =>
      cases hc : sptree.lookup c cs.from_eq with
      | none => simp [lookup_eq, hx, hc]
      | some rep =>
          have hr := hinv.2.2.2 c rep hc
          simp [lookup_eq, hx, hc, hr]
/- HOL4: CPstate_inv cs ∧ CPstate_models cs st ⇒ get_var (lookup_eq cs x) st = get_var x st -/
theorem CPstate_modelsD_get_var {α C F : Type} (st : wordSem.state α C F) : CPstate_inv cs ∧ CPstate_models cs st → get_var (lookup_eq cs x) st = get_var x st := by
  rintro ⟨_, hm⟩
  exact CPstate_model st hm
/- HOL4: CPstate_inv cs ∧ CPstate_models cs st ⇒ get_vars (MAP (lookup_eq cs) xs) st = get_vars xs st -/
theorem CPstate_modelsD_get_vars {α C F : Type} (st : wordSem.state α C F) : CPstate_inv cs ∧ CPstate_models cs st → get_vars (xs.map (lookup_eq cs)) st = get_vars xs st := by
  intro h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, get_vars]
      rw [CPstate_modelsD_get_var st h, ih]
/- HOL4: CPstate_inv cs ∧ CPstate_models cs st ⇒ get_var_imm (lookup_eq_imm cs x) st = get_var_imm x st -/
theorem CPstate_modelsD_get_var_imm {α C F : Type} (st : wordSem.state α C F) : CPstate_inv cs ∧ CPstate_models cs st → get_var_imm (lookup_eq_imm cs x) st = get_var_imm x st := by
  intro h
  cases x <;> simp [lookup_eq_imm, get_var_imm, CPstate_modelsD_get_var st h]
/- HOL4: CPstate_inv cs ∧ CPstate_models cs st ⇒ word_exp st (Var (lookup_eq cs x)) = word_exp st (Var x) -/
theorem CPstate_modelsD_Var {α C F : Type} (st : wordSem.state α C F) : CPstate_inv cs ∧ CPstate_models cs st → word_exp st (.Var (lookup_eq cs x)) = word_exp st (.Var x) := by
  intro h
  simpa [word_exp] using CPstate_modelsD_get_var (cs := cs) (x := x) st h
/- HOL4: CPstate_inv cs ⇒ CPstate_models cs st ⇒ word_exp st (...) = word_exp st (...) -/
theorem CPstate_modelsD_lookup_eq_imm {α C F : Type} (st : wordSem.state α C F) : CPstate_inv cs → CPstate_models cs st → word_exp st (match lookup_eq_imm cs x with | .Reg r => .Var r | .Imm w => .Const w) = word_exp st (match x with | .Reg r => .Var r | .Imm w => .Const w) := by
  intro hi hm
  cases x <;> simp [lookup_eq_imm, word_exp, CPstate_modelsD_get_var (cs := cs) st ⟨hi, hm⟩]
/- HOL4: MAP (λx. get_var x st) xx = MAP (λx. get_var x st) yy ⇒ get_vars xx st = get_vars yy st -/
theorem MAP_get_var_eqD {α C F : Type} (st : wordSem.state α C F) : xx.map (get_var · st) = yy.map (get_var · st) → get_vars xx st = get_vars yy st := by
  induction xx generalizing yy with
  | nil =>
      cases yy <;> simp [get_vars]
  | cons x xs ih =>
      cases yy with
      | nil => simp
      | cons y ys =>
          intro h
          simp only [List.map_cons, List.cons.injEq] at h
          rcases h with ⟨hxy, htail⟩
          simp [get_vars, hxy, ih htail]
/- HOL4: CPstate_inv cs ⇒ CPstate_models cs st ⇒ ∀moves' cs'. copy_prop_move moves cs = (moves',cs') ⇒ ... -/
theorem copy_prop_move_eval_aux1 {α C F : Type} (st : wordSem.state α C F) : CPstate_inv cs → CPstate_models cs st → ∀ moves' cs', copy_prop_move moves cs = (moves',cs') → moves'.map (fun x => get_var x.2 st) = moves.map (fun x => get_var x.2 st) := by
  intro hi hm
  induction moves generalizing cs with
  | nil =>
      intro moves' cs' h
      simp [copy_prop_move] at h
      simpa [h]
  | cons p moves ih =>
      rcases p with ⟨x,y⟩
      intro moves' cs' h
      cases hr : copy_prop_move moves cs with
      | mk ms csx =>
          have h' : copy_prop_move ((x,y) :: moves) cs = ((x, lookup_eq cs y) :: ms, set_eq (remove_eq csx x) x y) := by
            simp [copy_prop_move, hr]
          rw [h'] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [List.map_cons]
          rw [CPstate_modelsD_get_var (cs := cs) (x := y) st ⟨hi, hm⟩]
          exact congrArg (List.cons (get_var y st)) (ih hi hm ms csx hr)
/- HOL4: CPstate_inv cs ⇒ CPstate_models cs st ⇒ copy_prop_move moves cs = ... ⇒ get_vars ... -/
theorem copy_prop_move_get_vars {α C F : Type} (st : wordSem.state α C F) : CPstate_inv cs → CPstate_models cs st → copy_prop_move moves cs = (moves',cs') → get_vars (moves'.map Prod.snd) st = get_vars (moves.map Prod.snd) st := by
  intro hi hm h
  apply MAP_get_var_eqD st
  simpa [List.map_map, Function.comp_def] using (copy_prop_move_eval_aux1 st hi hm moves' cs' h)
/- HOL4: MAP FST moves1 = MAP FST moves2 ⇒ get_vars ... ⇒ evaluate (Move pri moves1,st) = ... -/
theorem copy_prop_move_eval_aux2 {α C F : Type} (st : wordSem.state α C F) : moves1.map Prod.fst = moves2.map Prod.fst → get_vars (moves1.map Prod.snd) st = get_vars (moves2.map Prod.snd) st → evaluate (.Move pri moves1,st) = evaluate (.Move pri moves2,st) := by
  intro hfst hsnd
  simp [evaluate, hfst, hsnd]
/- HOL4: ∀moves' cs'. copy_prop_move moves cs = (moves',cs') ⇒ MAP FST moves' = MAP FST moves -/
theorem copy_prop_move_eval_aux3 : ∀ moves' cs', copy_prop_move moves cs = (moves',cs') → moves'.map Prod.fst = moves.map Prod.fst := by
  induction moves generalizing cs with
  | nil =>
      intro moves' cs' h
      simp [copy_prop_move] at h
      simpa [h]
  | cons p moves ih =>
      intro moves' cs' h
      rcases p with ⟨x,y⟩
      cases hr : copy_prop_move moves cs with
      | mk ms csx =>
          have h' : copy_prop_move ((x,y) :: moves) cs = ((x, lookup_eq cs y) :: ms, set_eq (remove_eq csx x) x y) := by
            simp [copy_prop_move, hr]
          rw [h'] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [List.map_cons, Prod.fst]
          rw [ih _ _ hr]
/- HOL4: CPstate_inv cs ⇒ CPstate_models cs st ⇒ copy_prop_move moves cs = (moves',cs') ⇒ evaluate ... -/
theorem copy_prop_move_eval {α C F : Type} (st st' : wordSem.state α C F) (err : Option (wordSem.result α)) : CPstate_inv cs → CPstate_models cs st → copy_prop_move moves cs = (moves',cs') → evaluate (.Move pri moves,st) = (err,st') → evaluate (.Move pri moves',st) = (err,st') := by
  intro hi hm hcp he
  calc
    evaluate (.Move pri moves', st) = evaluate (.Move pri moves, st) := by
      apply (copy_prop_move_eval_aux2 st)
      · exact copy_prop_move_eval_aux3 (moves := moves) (cs := cs) moves' cs' hcp
      · exact copy_prop_move_get_vars st hi hm hcp
    _ = (err, st') := he
/- HOL4: ¬MEM s tt ⇒ lookup s (alist_insert tt values locals) = lookup s locals -/
theorem lookup_alist_insert_same : ¬ List.Mem s tt → sptree.lookup s (sptree.alist_insert tt values locals) = sptree.lookup s locals := by
  induction tt generalizing values with
  | nil => simp [sptree.alist_insert]
  | cons t tt ih =>
      cases values with
      | nil => simp [sptree.alist_insert]
      | cons val values =>
          intro h
          have hne : s ≠ t := by
            intro he
            apply h
            rw [he]
            exact List.mem_cons_self
          have htail : ¬ List.Mem s tt := by
            intro hm
            apply h
            exact List.mem_cons_of_mem _ hm
          simp only [sptree.alist_insert, Aux.lookup_insert, if_neg hne]
          exact ih htail
/- HOL4: CPstate_inv cs ⇒ copy_prop_move moves cs = (moves',cs') ⇒ CPstate_inv cs' -/
theorem copy_prop_move_inv : CPstate_inv cs → copy_prop_move moves cs = (moves',cs') → CPstate_inv cs' := by
  intro hi h
  induction moves generalizing cs moves' cs' with
  | nil =>
      simp [copy_prop_move] at h
      simpa [h] using hi
  | cons p moves ih =>
      rcases p with ⟨x,y⟩
      cases hr : copy_prop_move moves cs with
      | mk ms csx =>
          have h' : copy_prop_move ((x,y) :: moves) cs = ((x, lookup_eq cs y) :: ms, set_eq (remove_eq csx x) x y) := by
            simp [copy_prop_move, hr]
          rw [h'] at h
          rcases h with ⟨rfl, rfl⟩
          apply set_eq_inv
          have hnone : sptree.lookup x (remove_eq csx x).to_eq = none := by
            cases hx : sptree.lookup x csx.to_eq with
            | none => simp [remove_eq, hx]
            | some c =>
                have he : remove_eq csx x = empty_eq := by simp [remove_eq, hx]
                rw [he]
                change sptree.lookup x (HOL.LN : HOL.num_map Nat) = none
                exact Aux.lookup_LN x
          exact ⟨remove_eq_inv csx x (ih hi hr), hnone⟩
/- HOL4: CPstate_inv cs ⇒ copy_prop_inst ins cs = (prog',cs') ⇒ CPstate_inv cs' -/
theorem copy_prop_inst_inv : CPstate_inv cs → copy_prop_inst ins cs = (prog',cs') → CPstate_inv cs' := by
  intro hi h
  have h2 : cs' = (copy_prop_inst ins cs).2 := by rw [h]
  rw [h2]
  clear h h2
  cases ins with
  | Skip => exact hi
  | Const r w => exact remove_eq_inv _ _ hi
  | Arith a => cases a <;> first | exact remove_eq_inv _ _ hi | exact remove_eqs_inv _ _ hi
  | Mem m r a => cases a; cases m <;> first | exact remove_eq_inv _ _ hi | exact hi
  | FP f => cases f <;> first | exact remove_eq_inv _ _ hi | exact remove_eqs_inv _ _ hi | exact hi
/- HOL4: CPstate_inv cs ∧ copy_prop_prog prog cs = (prog',cs') ⇒ CPstate_inv cs' -/
theorem copy_prop_prog_inv : CPstate_inv cs → copy_prop_prog prog cs = (prog',cs') → CPstate_inv cs' := by
  have key : ∀ (p : wordLang.prog) (cs : copy_state), CPstate_inv cs → CPstate_inv (copy_prop_prog p cs).2 := by
    intro p
    refine (_root_.measure (fun p : wordLang.prog => sizeOf p)).wf.induction
      (C := fun p => ∀ cs : copy_state, CPstate_inv cs → CPstate_inv (copy_prop_prog p cs).2) p ?_
    clear p
    intro p ih cs hi
    replace ih : ∀ q : wordLang.prog, sizeOf q < sizeOf p →
        ∀ cs : copy_state, CPstate_inv cs → CPstate_inv (copy_prop_prog q cs).2 := ih
    cases p with
    | Move pri ms =>
        simp only [copy_prop_prog]
        split
        · cases hr : copy_prop_move ms cs with
          | mk ms' cs1 => exact copy_prop_move_inv hi hr
        · exact empty_eq_inv
    | Inst i =>
        simp only [copy_prop_prog]
        cases hr : copy_prop_inst i cs with
        | mk p' cs1 => exact copy_prop_inst_inv hi hr
    | MustTerminate p =>
        simp only [copy_prop_prog]
        exact ih p (by simp) cs hi
    | Seq p q =>
        simp only [copy_prop_prog]
        exact ih q (by simp; omega) _ (ih p (by simp; omega) cs hi)
    | If c r ri p q =>
        simp only [copy_prop_prog]
        exact merge_eqs_inv ⟨ih p (by simp; omega) cs hi, ih q (by simp; omega) cs hi⟩
    | Set name e =>
        cases e with
        | Var n => simp only [copy_prop_prog]; exact set_store_eq_inv hi
        | _ => simp only [copy_prop_prog]; exact empty_eq_inv
    | Get n name =>
        simp only [copy_prop_prog]
        split
        · exact set_store_eq_inv (remove_eq_inv _ _ hi)
        · split
          · rename_i v _ _
            cases hr : copy_prop_move [(n,v)] cs with
            | mk ms' cs1 => exact copy_prop_move_inv hi hr
          · exact hi
    | _ =>
        simp only [copy_prop_prog]
        first
          | exact hi
          | exact empty_eq_inv
          | exact remove_eq_inv _ _ hi
          | exact remove_eqs_inv _ _ hi
  intro hi h
  have := key prog cs hi
  rw [h] at this
  exact this
/- HOL4: CPstate_models empty_eq st -/
theorem empty_eq_model {α C F : Type} (st : wordSem.state α C F) : CPstate_models empty_eq st := by
  constructor
  · intro v c vr hv hc
    have hv' : sptree.lookup v (HOL.LN : HOL.num_map Nat) = some c := by
      simpa [empty_eq] using hv
    rw [Aux.lookup_LN] at hv'
    cases hv'
  · intro s c vr hs hc
    have hs' : HOL.ALOOKUP ([] : List (stackLang.store_name × Nat)) s = some c := by
      simpa [empty_eq] using hs
    simp [HOL.ALOOKUP] at hs'
/- HOL4: CPstate_inv cs ⇒ CPstate_models cs st ⇒ set (MAP FST moves) ∩ set (MAP SND moves) = ∅ ⇒ copy_prop_move moves cs = (moves',cs') ⇒ get_vars (MAP SND moves) st = SOME values ⇒ CPstate_models cs' (set_vars (MAP FST moves) values st) -/
theorem copy_prop_move_model {α C F : Type} (st : wordSem.state α C F) (values : List (wordSem.word_loc α)) : CPstate_inv cs → CPstate_models cs st → HOL.INTER (HOL.LIST_TO_SET (moves.map Prod.fst)) (HOL.LIST_TO_SET (moves.map Prod.snd)) = HOL.EMPTY → copy_prop_move moves cs = (moves',cs') → get_vars (moves.map Prod.snd) st = some values → CPstate_models cs' (set_vars (moves.map Prod.fst) values st) := by
  intro hi hm hd h hv
  have hdis : ∀ x, x ∈ moves.map Prod.fst → x ∉ moves.map Prod.snd := by
    intro x h1 h2
    have := congrFun hd x
    simp only [HOL.INTER, HOL.EMPTY, HOL.LIST_TO_SET] at this
    exact this.mp ⟨h1, h2⟩
  clear hd
  induction moves generalizing moves' cs' values with
  | nil =>
      simp only [copy_prop_move, Prod.mk.injEq] at h
      rw [← h.2]
      have hve : values = [] := by simpa [get_vars] using hv.symm
      subst hve
      simpa [set_vars, sptree.alist_insert] using hm
  | cons p moves ih =>
      rcases p with ⟨x,y⟩
      cases hr : copy_prop_move moves cs with
      | mk ms csx =>
          simp only [copy_prop_move, hr, Prod.mk.injEq] at h
          rw [← h.2]
          simp only [List.map_cons, get_vars] at hv
          cases hy : get_var y st with
          | none => simp [hy] at hv
          | some w =>
              cases hvs : get_vars (moves.map Prod.snd) st with
              | none => simp [hy, hvs] at hv
              | some ws =>
                  have hval : values = w :: ws := by simpa [hy, hvs] using hv.symm
                  subst hval
                  have hmx : CPstate_models csx (set_vars (moves.map Prod.fst) ws st) := by
                    apply ih ws hr hvs
                    intro z h1 h2
                    exact hdis z (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ h1)
                      (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ h2)
                  have hys : ¬ List.Mem y (moves.map Prod.fst) := by
                    intro hmem
                    exact hdis y (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ hmem)
                      (by simp)
                  have hloc : sptree.lookup y (set_vars (moves.map Prod.fst) ws st).locals = some w := by
                    simp only [set_vars]
                    rw [lookup_alist_insert_same hys]
                    exact hy
                  have := set_eq_remove_eq_models (t := x) (s := y) _ w
                    ⟨copy_prop_move_inv hi hr, hmx, hloc⟩
                  simpa [set_vars, set_var, sptree.alist_insert] using this
/- HOL4: EVERY (λt. ¬MEM t ss) tt ⇒ set tt ∩ set ss = ∅ -/
theorem EVERY_NOT_MEM_D : HOL.EVERY (fun t => ¬ List.Mem t ss) tt → HOL.INTER (HOL.LIST_TO_SET tt) (HOL.LIST_TO_SET ss) = HOL.EMPTY := by
  intro h
  have hmem : ∀ z, List.Mem z tt → ¬ List.Mem z ss := by
    intro z hz
    induction tt with
    | nil => cases hz
    | cons a tt ih =>
        rcases h with ⟨ha, ht⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ha
        · exact ih ht hz
  funext x
  apply propext
  simp only [HOL.INTER, HOL.EMPTY, HOL.LIST_TO_SET, HOL.MEM]
  constructor
  · intro hx
    rcases hx with ⟨ht, hs⟩
    exact hmem x ht hs
  · intro hx
    cases hx
/- HOL4: CPstate_inv cs ∧ CPstate_models cs st ∧ copy_prop_prog (Move pri moves) cs = (prog',cs') ∧ evaluate (Move pri moves,st) = (err,st') ⇒ ... -/
theorem copy_prop_move_correct {α C F : Type} (st st' : wordSem.state α C F) (err : Option (wordSem.result α)) : CPstate_inv cs ∧ CPstate_models cs st ∧ copy_prop_prog (.Move pri moves) cs = (prog',cs') ∧ evaluate (.Move pri moves,st) = (err,st') → evaluate (prog',st) = (err,st') ∧ (err = none → CPstate_models cs' st') := by
  rintro ⟨hi, hm, hcp, heval⟩
  by_cases hall : HOL.EVERY (fun t => ¬ List.Mem t (moves.map Prod.snd)) (moves.map Prod.fst)
  · cases hmove : copy_prop_move moves cs with
    | mk moves' csx =>
        have hall' : HOL.EVERY (fun t => ¬ t ∈ moves.map Prod.snd) (moves.map Prod.fst) := hall
        have hcp' : copy_prop_prog (.Move pri moves) cs = (.Move pri moves', csx) := by
          simp only [copy_prop_prog, hall', ↓reduceIte, hmove]
        rw [hcp'] at hcp
        rcases hcp with ⟨rfl, rfl⟩
        constructor
        · exact copy_prop_move_eval st st' err hi hm hmove heval
        · intro herr
          cases hvars : get_vars (moves.map Prod.snd) st with
          | none => exfalso; simp [evaluate, hvars, herr] at heval
          | some values =>
              have hm' := copy_prop_move_model st values hi hm (EVERY_NOT_MEM_D hall) hmove hvars
              by_cases hd : HOL.ALL_DISTINCT (moves.map Prod.fst)
              · have hst : st' = set_vars (moves.map Prod.fst) values st := by
                  simpa [evaluate, hvars, hd] using (congrArg Prod.snd heval).symm
                simpa [hst] using hm'
              · exfalso; simp [evaluate, hvars, hd, herr] at heval
  · have hcp' : copy_prop_prog (.Move pri moves) cs = (.Move pri moves, empty_eq) := by
      have hall' : ¬ HOL.EVERY (fun t => ¬ t ∈ moves.map Prod.snd) (moves.map Prod.fst) := hall
      simp only [copy_prop_prog, hall', ↓reduceIte]
    rw [hcp'] at hcp
    rcases hcp with ⟨rfl, rfl⟩
    exact ⟨heval, fun _ => empty_eq_model st'⟩
/- HOL4: get_var x' st = get_var x st ⇒ word_exp st (Var x') = word_exp st (Var x) -/
theorem word_exp_cong_Var {α C F : Type} (st : wordSem.state α C F) : get_var x' st = get_var x st → word_exp st (.Var x') = word_exp st (.Var x) := by
  intro h
  simpa [word_exp] using h
/- HOL4: word_exp st addr' = word_exp st addr ⇒ word_exp st (Load addr') = word_exp st (Load addr) -/
theorem word_exp_cong_Load {α C F : Type} (st : wordSem.state α C F) : word_exp st addr' = word_exp st addr → word_exp st (.Load addr') = word_exp st (.Load addr) := by
  intro h
  simp [word_exp, h]
/- HOL4: MAP (word_exp st) aa' = MAP (word_exp st) aa ⇒ word_exp st (Op op aa') = word_exp st (Op op aa) -/
theorem word_exp_cong_Op {α C F : Type} (st : wordSem.state α C F) : aa'.map (word_exp st) = aa.map (word_exp st) → word_exp st (.Op op aa') = word_exp st (.Op op aa) := by
  intro h
  simp [word_exp, h]
/- HOL4: word_exp st e' = word_exp st e ⇒ word_exp st e2' = word_exp st e2 ⇒ word_exp st (Shift sh e' e2') = word_exp st (Shift sh e e2) -/
theorem word_exp_cong_Shift {α C F : Type} (st : wordSem.state α C F) : word_exp st e' = word_exp st e → word_exp st e2' = word_exp st e2 → word_exp st (.Shift sh e' e2') = word_exp st (.Shift sh e e2) := by
  intro h1 h2
  simp [word_exp, h1, h2]
/- HOL4: ∀ins cs st prog' cs'. CPstate_inv cs ⇒ CPstate_models cs st ⇒ (prog',cs') = copy_prop_inst ins cs ⇒ evaluate (prog',st) = evaluate (Inst ins,st) -/
theorem copy_prop_inst_eval {α C F : Type} : ∀ ins cs (st : wordSem.state α C F) prog' cs', CPstate_inv cs → CPstate_models cs st → (prog',cs') = copy_prop_inst ins cs → evaluate (prog',st) = evaluate (.Inst ins,st) := by
  intro ins cs st prog' cs' hi hm h
  have hp : prog' = (copy_prop_inst ins cs).1 := by rw [← h]
  rw [hp]
  clear hp h
  have hv : ∀ x, get_var (lookup_eq cs x) st = get_var x st :=
    fun x => CPstate_modelsD_get_var st ⟨hi, hm⟩
  have hif : ∀ r r1 : Nat, get_var (if lookup_eq cs r = r1 then r else lookup_eq cs r) st = get_var r st := by
    intro r r1
    split
    · rfl
    · exact hv r
  have hc : ∀ i i', inst i st = inst i' st →
      evaluate (.Inst i,st) = evaluate (.Inst i',st) := by
    intro i i' h
    simp only [evaluate, h]
  cases ins with
  | Skip => simp [copy_prop_inst, evaluate, inst]
  | Const r w => rfl
  | Arith a =>
      cases a with
      | Binop b r1 r2 ri =>
          refine hc (.Arith (.Binop b r1 (lookup_eq cs r2)
            (if lookup_eq_imm cs ri = .Reg r1 then ri else lookup_eq_imm cs ri))) _ ?_
          cases ri with
          | Imm w => simp [inst, assign, word_exp, lookup_eq_imm, hv]
          | Reg r =>
              by_cases he : lookup_eq cs r = r1 <;>
                simp [inst, assign, word_exp, lookup_eq_imm, hv, he]
      | Shift sh r1 r2 ri =>
          refine hc (.Arith (.Shift sh r1 (lookup_eq cs r2)
            (if lookup_eq_imm cs ri = .Reg r1 then ri else lookup_eq_imm cs ri))) _ ?_
          cases ri with
          | Imm w => simp [inst, assign, word_exp, lookup_eq_imm, hv]
          | Reg r =>
              by_cases he : lookup_eq cs r = r1 <;>
                simp [inst, assign, word_exp, lookup_eq_imm, hv, he]
      | Div r1 r2 r3 =>
          refine hc (.Arith (.Div r1 (lookup_eq cs r2) (lookup_eq cs r3))) _ ?_
          simp only [inst, get_vars, hv]
      | LongMul r1 r2 r3 r4 => rfl
      | LongDiv r1 r2 r3 r4 r5 =>
          refine hc (.Arith (.LongDiv r1 r2 (lookup_eq cs r3) (lookup_eq cs r4) (lookup_eq cs r5))) _ ?_
          simp only [inst, get_vars, hv]
      | AddCarry r1 r2 r3 r4 =>
          refine hc (.Arith (.AddCarry r1 (lookup_eq cs r2)
            (if lookup_eq cs r3 = r1 then r3 else lookup_eq cs r3) r4)) _ ?_
          simp only [inst, get_vars, hv, hif]
      | AddOverflow r1 r2 r3 r4 =>
          refine hc (.Arith (.AddOverflow r1 (lookup_eq cs r2)
            (if lookup_eq cs r3 = r1 then r3 else lookup_eq cs r3) r4)) _ ?_
          simp only [inst, get_vars, hv, hif]
      | SubOverflow r1 r2 r3 r4 =>
          refine hc (.Arith (.SubOverflow r1 (lookup_eq cs r2)
            (if lookup_eq cs r3 = r1 then r3 else lookup_eq cs r3) r4)) _ ?_
          simp only [inst, get_vars, hv, hif]
      | IMul r1 r2 r3 r4 =>
          refine hc (.Arith (.IMul r1 (lookup_eq cs r2)
            (if lookup_eq cs r3 = r1 then r3 else lookup_eq cs r3) r4)) _ ?_
          simp only [inst, get_vars, hv, hif]
      | IDiv r1 r2 r3 r4 =>
          refine hc (.Arith (.IDiv r1 r2 (lookup_eq cs r3)
            (if lookup_eq cs r4 = r2 then r4 else lookup_eq cs r4))) _ ?_
          simp only [inst, get_vars, hv, hif]
  | Mem m r a =>
      cases a with
      | Addr a w =>
          cases m with
          | Load =>
              refine hc (.Mem .Load r (.Addr (lookup_eq cs a) w)) _ ?_
              simp only [inst, word_exp, List.map, hv]
          | Load8 =>
              refine hc (.Mem .Load8 r (.Addr (lookup_eq cs a) w)) _ ?_
              simp only [inst, word_exp, List.map, hv]
          | Load16 =>
              refine hc (.Mem .Load16 r (.Addr (lookup_eq cs a) w)) _ ?_
              simp only [inst]
          | Load32 =>
              refine hc (.Mem .Load32 r (.Addr (lookup_eq cs a) w)) _ ?_
              simp only [inst, word_exp, List.map, hv]
          | Store =>
              refine hc (.Mem .Store (lookup_eq cs r) (.Addr (lookup_eq cs a) w)) _ ?_
              simp only [inst, word_exp, List.map, hv]
          | Store8 =>
              refine hc (.Mem .Store8 (lookup_eq cs r) (.Addr (lookup_eq cs a) w)) _ ?_
              simp only [inst, word_exp, List.map, hv]
          | Store16 =>
              refine hc (.Mem .Store16 (lookup_eq cs r) (.Addr (lookup_eq cs a) w)) _ ?_
              simp only [inst]
          | Store32 =>
              refine hc (.Mem .Store32 (lookup_eq cs r) (.Addr (lookup_eq cs a) w)) _ ?_
              simp only [inst, word_exp, List.map, hv]
  | FP f =>
      cases f with
      | FPMovFromReg d r1 r2 =>
          by_cases he : lookup_eq cs r1 = lookup_eq cs r2
          · refine hc (.FP (.FPMovFromReg d
              (if lookup_eq cs r1 = lookup_eq cs r2 then (r1,r2) else (lookup_eq cs r1,lookup_eq cs r2)).1
              (if lookup_eq cs r1 = lookup_eq cs r2 then (r1,r2) else (lookup_eq cs r1,lookup_eq cs r2)).2)) _ ?_
            simp only [he, if_true]
          · refine hc (.FP (.FPMovFromReg d
              (if lookup_eq cs r1 = lookup_eq cs r2 then (r1,r2) else (lookup_eq cs r1,lookup_eq cs r2)).1
              (if lookup_eq cs r1 = lookup_eq cs r2 then (r1,r2) else (lookup_eq cs r1,lookup_eq cs r2)).2)) _ ?_
            simp only [he, if_false, inst, hv]
      | _ => rfl
/- HOL4: remove_eq (remove_eq cs x) y = remove_eq (remove_eq cs y) x -/
theorem remove_eq_comm : remove_eq (remove_eq cs x) y = remove_eq (remove_eq cs y) x := by
  have hzero (n : Nat) : sptree.lookup n empty_eq.to_eq = none := by
    change sptree.lookup n (HOL.LN : HOL.num_map Nat) = none
    exact Aux.lookup_LN n
  cases hx : sptree.lookup x cs.to_eq <;> cases hy : sptree.lookup y cs.to_eq <;>
    simp [remove_eq, hx, hy, hzero]
/- HOL4: CPstate_inv cs ∧ CPstate_models cs st ∧ copy_prop_inst ins cs = (prog',cs') ∧ evaluate (Inst ins,st) = (err,st') ⇒ ... -/
theorem copy_prop_inst_correct {α C F : Type} (st st' : wordSem.state α C F) (err : Option (wordSem.result α)) : CPstate_inv cs ∧ CPstate_models cs st ∧ copy_prop_inst ins cs = (prog',cs') ∧ evaluate (.Inst ins,st) = (err,st') → evaluate (prog',st) = (err,st') ∧ (err = none → CPstate_models cs' st') := by
  rintro ⟨hi, hm, hcp, he⟩
  refine ⟨(copy_prop_inst_eval ins cs st prog' cs' hi hm hcp.symm).trans he, ?_⟩
  rintro rfl
  have hin : inst ins st = some st' := by
    rw [evaluate] at he
    split at he <;> simp_all
  have h2 : cs' = (copy_prop_inst ins cs).2 := by rw [hcp]
  rw [h2]
  clear h2 he hcp
  have rm : ∀ vs, (st'.store = st.store ∧
      ∀ v, v ∉ vs → sptree.lookup v st'.locals = sptree.lookup v st.locals) →
      CPstate_models (remove_eqs cs vs) st' :=
    fun vs h => Aux.M13PartH.remove_eqs_model cs vs st st' hi hm h.1 h.2
  cases ins with
  | Skip =>
      refine rm [] ?_
      cases hin
      exact ⟨rfl, fun _ _ => rfl⟩
  | Const r w =>
      refine rm [r] ?_
      simp only [inst, assign, Option.map_eq_some_iff] at hin
      obtain ⟨w, _, rfl⟩ := hin
      refine ⟨rfl, ?_⟩
      intro v hv
      simp_all [set_var, Aux.lookup_insert]
  | Arith a =>
      cases a <;> (first | refine rm [_] ?_ | refine rm [_,_] ?_) <;>
        simp only [inst, assign] at hin <;>
        (repeat' first
          | split at hin
          | (rw [Option.map_eq_some_iff] at hin; obtain ⟨_, _, hin⟩ := hin)) <;>
        cases hin <;> refine ⟨rfl, ?_⟩ <;> intro v hv <;>
        simp_all [set_var, Aux.lookup_insert]
  | Mem m r a =>
      cases a
      cases m <;> (first | refine rm [_] ?_ | refine rm [] ?_) <;>
        simp only [inst, mem_store] at hin <;>
        (repeat' first
          | split at hin
          | (rw [Option.map_eq_some_iff] at hin; obtain ⟨_, _, hin⟩ := hin)) <;>
        cases hin <;> refine ⟨rfl, ?_⟩ <;> intro v hv <;>
        simp_all [set_var, Aux.lookup_insert]
  | FP f =>
      cases f <;> (first | refine rm [_] ?_ | refine rm [_,_] ?_ | refine rm [] ?_) <;>
        simp only [inst] at hin <;>
        (repeat' first
          | split at hin
          | (rw [Option.map_eq_some_iff] at hin; obtain ⟨_, _, hin⟩ := hin)) <;>
        cases hin <;> refine ⟨rfl, ?_⟩ <;> intro v hv <;>
        simp_all [set_var, set_fp_var, Aux.lookup_insert]
/- HOL4: CPstate_inv cs ⇒ CPstate_models cs st ⇒ CPstate_models (remove_eq cs t) (unset_var t st) -/
theorem remove_eq_model_unset_var {α C F : Type} (st : wordSem.state α C F) : CPstate_inv cs → CPstate_models cs st → CPstate_models (remove_eq cs t) (unset_var t st) := by
  intro hi hm
  cases ht : sptree.lookup t cs.to_eq with
  | some c =>
      have he : remove_eq cs t = empty_eq := by simp [remove_eq, ht]
      rw [he]
      exact empty_eq_model (unset_var t st)
  | none =>
      have he : remove_eq cs t = cs := by simp [remove_eq, ht]
      rw [he]
      have hvt : ∀ v c, sptree.lookup v cs.to_eq = some c → v ≠ t := by
        intro v c hv hEq
        subst v
        rw [ht] at hv
        cases hv
      have hrt : ∀ c vr, sptree.lookup c cs.from_eq = some vr → vr ≠ t := by
        intro c vr hc hEq
        subst vr
        have hto := hi.2.2.2 c t hc
        rw [ht] at hto
        cases hto
      unfold CPstate_models at *
      constructor
      · intro v c vr hv hc
        have hmodel := hm.1 v c vr hv hc
        simpa [unset_var, Aux.lookup_delete, hvt v c hv, hrt c vr hc] using hmodel
      · intro s c vr hs hc
        have hdel : sptree.lookup vr (sptree.delete t st.locals) = sptree.lookup vr st.locals := by
          rw [Aux.lookup_delete]
          simp [hrt c vr hc]
        simpa [unset_var, hdel] using hm.2 s c vr hs hc
/- HOL4: CPstate_inv cs ⇒ CPstate_models cs st ⇒ word_exp st (copy_prop_share e cs) = word_exp st e -/
theorem CPstate_modelsD_copy_prop_share {α C F : Type} (st : wordSem.state α C F) : CPstate_inv cs → CPstate_models cs st → word_exp st (copy_prop_share e cs) = word_exp st e := by
  intro hi hm
  cases e with
  | Var r => exact CPstate_modelsD_Var (cs := cs) (x := r) st ⟨hi, hm⟩
  | Op op es =>
      cases op <;> cases es with
      | nil => rfl
      | cons e1 es =>
          cases es with
          | nil => simp [copy_prop_share]
          | cons e2 es =>
              cases es with
              | nil =>
                  cases e1 <;> cases e2 <;>
                    simp [copy_prop_share, word_exp, CPstate_modelsD_get_var (cs := cs) st ⟨hi, hm⟩]
              | cons e3 es => simp [copy_prop_share]
  | _ => rfl
/- HOL4: CPstate_models cs st ∧ lookup_store_eq cs s = SOME v ⇒ FLOOKUP st.store s = lookup v st.locals -/
theorem lookup_store_eq_SOME {α C F : Type} (st : wordSem.state α C F) : CPstate_models cs st → lookup_store_eq cs s = some v → HOL.FLOOKUP st.store s = sptree.lookup v st.locals := by
  intro hm h
  unfold lookup_store_eq at h
  cases ha : HOL.ALOOKUP cs.store_to_eq s with
  | none => simp [ha] at h
  | some c =>
      cases hb : sptree.lookup c cs.from_eq with
      | none => simp [ha, hb] at h
      | some vr =>
          have hv : vr = v := by simpa [ha, hb] using h
          subst vr
          exact hm.2 s c v ha hb
/- HOL4: lookup n (remove_eq cs n).to_eq = NONE -/
theorem lookup_remove_eq : sptree.lookup n (remove_eq cs n).to_eq = none := by
  cases h : sptree.lookup n cs.to_eq with
  | none => simp [remove_eq, h]
  | some c =>
      have he : remove_eq cs n = empty_eq := by simp [remove_eq, h]
      rw [he]
      exact Aux.lookup_LN n
/- HOL4: CPstate_inv cs ∧ is_alloc_var x ⇒ lookup_eq (set_store_eq cs s x) y = lookup_eq cs y -/
theorem lookup_eq_set_store_eq : CPstate_inv cs → is_alloc_var x → lookup_eq (set_store_eq cs s x) y = lookup_eq cs y := by
  intro hi ha
  cases hx : sptree.lookup x cs.to_eq with
  | none =>
      by_cases hy : y = x
      · subst y
        simp [set_store_eq, ha, hx, lookup_eq, Aux.lookup_insert]
      · cases hy' : sptree.lookup y cs.to_eq with
        | none => simp [set_store_eq, ha, hx, hy, hy', lookup_eq, Aux.lookup_insert]
        | some d =>
            have hd : d ≠ cs.next := by
              intro he
              subst d
              exact (Nat.lt_irrefl _ (hi.1 y _ hy'))
            cases hd' : sptree.lookup d cs.from_eq <;>
              simp [set_store_eq, ha, hx, hy, hy', hd, hd', lookup_eq, Aux.lookup_insert]
  | some c =>
      cases hc : sptree.lookup c cs.from_eq with
      | none =>
          by_cases hy : y = x
          · subst y
            simp [set_store_eq, ha, hx, hc, lookup_eq, Aux.lookup_insert]
          · cases hy' : sptree.lookup y cs.to_eq with
            | none => simp [set_store_eq, ha, hx, hc, hy, hy', lookup_eq, Aux.lookup_insert]
            | some d =>
                have hd : d ≠ cs.next := by
                  intro he
                  subst d
                  exact (Nat.lt_irrefl _ (hi.1 y _ hy'))
                cases hd' : sptree.lookup d cs.from_eq <;>
                  simp [set_store_eq, ha, hx, hc, hy, hy', hd, hd', lookup_eq, Aux.lookup_insert]
      | some rep =>
          simp [set_store_eq, ha, hx, hc, lookup_eq, Aux.lookup_insert]
/- HOL4: CPstate_inv cs ∧ is_alloc_var x ∧ lookup_store_eq (set_store_eq cs s x) s = SOME y ⇒ lookup_eq cs x = lookup_eq cs y -/
theorem lookup_store_eq_set_store_eq_1 : CPstate_inv cs → is_alloc_var x → lookup_store_eq (set_store_eq cs s x) s = some y → lookup_eq cs x = lookup_eq cs y := by
  intro hi ha h
  have hsx : lookup_store_eq (set_store_eq cs s x) s =
      some (lookup_eq (set_store_eq cs s x) x) := by
    cases hx : sptree.lookup x cs.to_eq with
    | none =>
        simp [lookup_store_eq, set_store_eq, ha, hx, HOL.ALOOKUP, lookup_eq, Aux.lookup_insert]
    | some c =>
        cases hc : sptree.lookup c cs.from_eq with
        | none =>
            simp [lookup_store_eq, set_store_eq, ha, hx, hc, HOL.ALOOKUP, lookup_eq, Aux.lookup_insert]
        | some rep =>
            simp [lookup_store_eq, set_store_eq, ha, hx, hc, HOL.ALOOKUP, lookup_eq, Aux.lookup_insert]
  have hxy : lookup_eq (set_store_eq cs s x) x = y := Option.some.inj (hsx.symm.trans h)
  have hxyold : lookup_eq cs x = y :=
    (lookup_eq_set_store_eq (cs := cs) (s := s) (x := x) (y := x) hi ha).symm.trans hxy
  calc
    lookup_eq cs x = lookup_eq cs (lookup_eq cs x) := (lookup_eq_idempotent hi).symm
    _ = lookup_eq cs y := congrArg (lookup_eq cs) hxyold
/- HOL4: CPstate_inv cs ∧ is_alloc_var x ∧ s ≠ t ∧ lookup_store_eq (set_store_eq cs s x) t = SOME y ⇒ lookup_store_eq cs t = SOME y -/
theorem lookup_store_eq_set_store_eq_2 : CPstate_inv cs → is_alloc_var x → s ≠ t → lookup_store_eq (set_store_eq cs s x) t = some y → lookup_store_eq cs t = some y := by
  intro hi ha hst h
  cases hx : sptree.lookup x cs.to_eq with
  | none =>
      cases ht : HOL.ALOOKUP cs.store_to_eq t with
      | none => simp [lookup_store_eq, set_store_eq, ha, hx, ht, HOL.ALOOKUP, hst] at h
      | some c =>
          have hcnext : c ≠ cs.next := by
            intro he
            subst c
            exact Nat.lt_irrefl _ (hi.2.2.1 t _ ht)
          cases hv : sptree.lookup c cs.from_eq <;>
            simp [lookup_store_eq, set_store_eq, ha, hx, ht, hv, hst, hcnext, HOL.ALOOKUP,
              Aux.lookup_insert] at h ⊢ <;> exact h
  | some c0 =>
      cases hc0 : sptree.lookup c0 cs.from_eq with
      | none =>
          cases ht : HOL.ALOOKUP cs.store_to_eq t with
          | none => simp [lookup_store_eq, set_store_eq, ha, hx, hc0, ht, HOL.ALOOKUP, hst] at h
          | some c =>
              have hcnext : c ≠ cs.next := by
                intro he
                subst c
                exact Nat.lt_irrefl _ (hi.2.2.1 t _ ht)
              cases hv : sptree.lookup c cs.from_eq <;>
                simp [lookup_store_eq, set_store_eq, ha, hx, hc0, ht, hv, hst, hcnext,
                  HOL.ALOOKUP, Aux.lookup_insert] at h ⊢ <;> exact h
      | some rep0 =>
          cases ht : HOL.ALOOKUP cs.store_to_eq t with
          | none => simp [lookup_store_eq, set_store_eq, ha, hx, hc0, ht, HOL.ALOOKUP, hst] at h
          | some c =>
              have hcnext : c ≠ cs.next := by
                intro he
                subst c
                exact Nat.lt_irrefl _ (hi.2.2.1 t _ ht)
              cases hv : sptree.lookup c cs.from_eq <;>
                simp [lookup_store_eq, set_store_eq, ha, hx, hc0, ht, hv, hst, hcnext,
                  HOL.ALOOKUP, Aux.lookup_insert] at h ⊢ <;> exact h
/- HOL4: CPstate_inv cs ∧ CPstate_models cs st ∧ get_var n st = SOME w ⇒ CPstate_models (set_store_eq cs s n) (set_store s w st) -/
theorem set_store_eq_model_set_store {α C F : Type} (st : wordSem.state α C F) (w : wordSem.word_loc α) : CPstate_inv cs → CPstate_models cs st → get_var n st = some w → CPstate_models (set_store_eq cs s n) (set_store s w st) := by
  rintro hi ⟨m1, m2⟩ hw
  apply Aux.M13PartH.set_store_eq_model _ _ _ _ hi
  · exact m1
  · intro s' c vr hne ha hc
    refine Eq.trans ?_ (m2 s' c vr ha hc)
    simp [set_store, HOL.FLOOKUP, HOL.FUPDATE, hne]
  · simp only [set_store, HOL.FLOOKUP, HOL.FUPDATE, if_true]
    exact hw.symm
/- HOL4: lookup_eq (remove_eq cs t) t = t -/
theorem lookup_eq_remove_t_same : lookup_eq (remove_eq cs t) t = t := by
  cases h : sptree.lookup t cs.to_eq with
  | none => simp [lookup_eq, remove_eq, h]
  | some c =>
      have he : remove_eq cs t = empty_eq := by simp [remove_eq, h]
      rw [he]
      simp [lookup_eq, empty_eq, Aux.lookup_LN]
/- HOL4: lookup x cs.to_eq = NONE ∧ is_alloc_var x ⇒ lookup_store_eq (set_store_eq cs s x) s = SOME x -/
theorem lookup_store_eq_set_store_eq_same : sptree.lookup x cs.to_eq = none → is_alloc_var x → lookup_store_eq (set_store_eq cs s x) s = some x := by
  intro hx ha
  simp [lookup_store_eq, set_store_eq, ha, hx, HOL.ALOOKUP, Aux.lookup_insert]
/- HOL4: CPstate_inv cs ∧ CPstate_models cs st ∧ lookup_store_eq cs s = NONE ∧ get_store s st = SOME w ⇒ CPstate_models (set_store_eq (remove_eq cs n) s n) (set_var n w st) -/
theorem set_store_eq_model_set_var {α C F : Type} (st : wordSem.state α C F) (w : wordSem.word_loc α) : CPstate_inv cs → CPstate_models cs st → lookup_store_eq cs s = none → get_store s st = some w → CPstate_models (set_store_eq (remove_eq cs n) s n) (set_var n w st) := by
  intro hi hm _ hw
  have hmr := remove_eq_model_insert (t := n) st w hi hm
  apply Aux.M13PartH.set_store_eq_model _ _ _ _ (remove_eq_inv cs n hi)
  · exact hmr.1
  · intro s' c vr _ ha hc
    exact hmr.2 s' c vr ha hc
  · simp only [set_var, Aux.lookup_insert, if_true]
    exact hw
/- HOL4: ∀s names c c' exit_names res s'. (...) ⇒ ... -/
theorem evaluate_Loop_body_cong_err {α C F : Type} : ∀ (s : wordSem.state α C F) names c c' exit_names res (s' : wordSem.state α C F), (∀ (v : wordSem.state α C F) res (s' : wordSem.state α C F), evaluate (c,v) = (res,s') ∧ res ≠ some .Error → evaluate (c',v) = (res,s')) → evaluate (.Loop names c exit_names,s) = (res,s') → res ≠ some .Error → evaluate (.Loop names c' exit_names,s) = (res,s') := by
  intro s names c c' exit_names res s' hcong
  induction hn : s.clock using Nat.strongRecOn generalizing s with
  | ind n ih =>
      intro h hres
      rw [evaluate] at h ⊢
      simp only [fix_clock_evaluate] at h ⊢
      cases hcut : cut_env (names,HOL.LN) s.locals with
      | none => rw [hcut] at h; exact h
      | some env =>
          simp only [hcut] at h ⊢
          cases he : evaluate (c,{s with locals := env}) with
          | mk r t =>
              have hr : r ≠ some .Error := by
                rintro rfl
                simp [he, cont_loop, exit_loop] at h
                exact hres h.1.symm
              have he' := hcong _ r t ⟨he, hr⟩
              have hclk := (evaluate_clock _ _ _ _ he).1
              rw [he] at h
              rw [he']
              simp only at h ⊢
              split
              · rename_i hcont
                rw [if_pos hcont] at h
                split
                · rename_i h0
                  rw [if_pos h0] at h
                  exact h
                · rename_i h0
                  rw [if_neg h0] at h
                  refine ih (dec_clock t).clock ?_ (dec_clock t) rfl h hres
                  simp only [dec_clock] at hclk ⊢
                  omega
              · rename_i hcont
                rw [if_neg hcont] at h
                exact h
/- HOL4: ∀prog cs st prog' cs' err st'. ... -/
theorem copy_prop_correct {α C F : Type} : ∀ prog cs (st : wordSem.state α C F) prog' cs' err (st' : wordSem.state α C F), CPstate_inv cs ∧ CPstate_models cs st ∧ copy_prop_prog prog cs = (prog',cs') ∧ err ≠ some .Error ∧ evaluate (prog,st) = (err,st') → evaluate (prog',st) = (err,st') ∧ (err = none → CPstate_models cs' st') := by
  intro p
  refine (_root_.measure (fun p : wordLang.prog => sizeOf p)).wf.induction
    (C := fun p => ∀ cs (st : wordSem.state α C F) prog' cs' err (st' : wordSem.state α C F),
      CPstate_inv cs ∧ CPstate_models cs st ∧ copy_prop_prog p cs = (prog',cs') ∧ err ≠ some .Error ∧
      evaluate (p,st) = (err,st') →
      evaluate (prog',st) = (err,st') ∧ (err = none → CPstate_models cs' st')) p ?_
  clear p
  intro p ih cs st prog' cs' err st'
  replace ih : ∀ q : wordLang.prog, sizeOf q < sizeOf p →
      ∀ cs (st : wordSem.state α C F) prog' cs' err (st' : wordSem.state α C F),
      CPstate_inv cs ∧ CPstate_models cs st ∧ copy_prop_prog q cs = (prog',cs') ∧ err ≠ some .Error ∧
      evaluate (q,st) = (err,st') →
      evaluate (prog',st) = (err,st') ∧ (err = none → CPstate_models cs' st') := ih
  rintro ⟨hi, hm, hcp, herr, he⟩
  have hv : ∀ x, get_var (lookup_eq cs x) st = get_var x st :=
    fun x => CPstate_modelsD_get_var st ⟨hi, hm⟩
  cases p with
  | Skip =>
      simp only [copy_prop_prog, Prod.mk.injEq] at hcp
      obtain ⟨rfl, rfl⟩ := hcp
      refine ⟨he, fun _ => ?_⟩
      simp only [evaluate, Prod.mk.injEq] at he
      exact he.2 ▸ hm
  | Move pri ms => exact copy_prop_move_correct st st' err ⟨hi, hm, hcp, he⟩
  | Inst i =>
      simp only [copy_prop_prog] at hcp
      exact copy_prop_inst_correct st st' err ⟨hi, hm, hcp, he⟩
  | MustTerminate p =>
      cases hq : copy_prop_prog p cs with
      | mk q cs1 =>
          simp only [copy_prop_prog, hq, Prod.mk.injEq] at hcp
          obtain ⟨rfl, rfl⟩ := hcp
          rw [evaluate] at he ⊢
          by_cases h0 : st.termdep = 0
          · simp only [h0, if_true, Prod.mk.injEq] at he
            exact absurd he.1.symm herr
          · simp only [h0, if_false] at he ⊢
            cases hr : evaluate (p,{st with clock := MustTerminate_limit α, termdep := st.termdep - 1}) with
            | mk r t =>
                simp only [hr] at he
                by_cases hto : r = some .TimeOut
                · simp only [hto, if_true, Prod.mk.injEq] at he
                  exact absurd he.1.symm herr
                · simp only [hto, if_false, Prod.mk.injEq] at he
                  obtain ⟨rfl, rfl⟩ := he
                  have hm' : CPstate_models cs
                      {st with clock := MustTerminate_limit α, termdep := st.termdep - 1} := hm
                  obtain ⟨h1, h2⟩ := ih p (by simp) cs _ q cs1 r t ⟨hi, hm', hq, herr, hr⟩
                  refine ⟨by simp only [h1, hto, if_false], fun hn => ?_⟩
                  exact CPstate_models_same t _ ⟨h2 hn, rfl, rfl⟩
  | Seq p q =>
      cases hp : copy_prop_prog p cs with
      | mk p' cs1 =>
          cases hq : copy_prop_prog q cs1 with
          | mk q' cs2 =>
              simp only [copy_prop_prog, hp, hq, Prod.mk.injEq] at hcp
              obtain ⟨rfl, rfl⟩ := hcp
              rw [evaluate] at he ⊢
              simp only [fix_clock_evaluate] at he ⊢
              cases hr : evaluate (p,st) with
              | mk r t =>
                  simp only [hr] at he
                  by_cases hn : r = none
                  · subst hn
                    simp only [if_true] at he
                    obtain ⟨h1, h2⟩ := ih p (by simp; omega) cs st p' cs1 none t
                      ⟨hi, hm, hp, by simp, hr⟩
                    simp only [h1, if_true]
                    exact ih q (by simp; omega) cs1 t q' cs2 err st'
                      ⟨copy_prop_prog_inv hi hp, h2 rfl, hq, herr, he⟩
                  · simp only [hn, if_false, Prod.mk.injEq] at he
                    obtain ⟨rfl, rfl⟩ := he
                    obtain ⟨h1, h2⟩ := ih p (by simp; omega) cs st p' cs1 r t
                      ⟨hi, hm, hp, herr, hr⟩
                    simp only [h1, hn, if_false]
                    exact ⟨trivial, fun h => h.elim⟩
  | If c r ri p q =>
      cases hp : copy_prop_prog p cs with
      | mk p' cs1 =>
          cases hq : copy_prop_prog q cs with
          | mk q' cs2 =>
              simp only [copy_prop_prog, hp, hq, Prod.mk.injEq] at hcp
              obtain ⟨rfl, rfl⟩ := hcp
              rw [evaluate] at he ⊢
              rw [hv, CPstate_modelsD_get_var_imm (cs := cs) (x := ri) st ⟨hi, hm⟩]
              cases ha : get_var r st with
              | none => simp only [ha, Prod.mk.injEq] at he; exact absurd he.1.symm herr
              | some a =>
                  cases hb : get_var_imm ri st with
                  | none => simp only [ha, hb, Prod.mk.injEq] at he; exact absurd he.1.symm herr
                  | some b =>
                      cases hw : word_cmp c a b with
                      | none =>
                          simp only [ha, hb, hw, Prod.mk.injEq] at he
                          exact absurd he.1.symm herr
                      | some w =>
                          simp only [ha, hb, hw] at he ⊢
                          by_cases hw' : w
                          · simp only [hw', if_true] at he ⊢
                            obtain ⟨h1, h2⟩ := ih p (by simp; omega) cs st p' cs1 err st'
                              ⟨hi, hm, hp, herr, he⟩
                            exact ⟨h1, fun h => merge_eqs_model1 _ (h2 h)⟩
                          · simp only [hw', if_false] at he ⊢
                            obtain ⟨h1, h2⟩ := ih q (by simp; omega) cs st q' cs2 err st'
                              ⟨hi, hm, hq, herr, he⟩
                            exact ⟨h1, fun h => merge_eqs_model2 _ (h2 h)⟩
  | Loop names body exits =>
      cases hp : copy_prop_prog body empty_eq with
      | mk body' cs1 =>
          simp only [copy_prop_prog, hp, Prod.mk.injEq] at hcp
          obtain ⟨rfl, rfl⟩ := hcp
          refine ⟨?_, fun _ => empty_eq_model _⟩
          apply evaluate_Loop_body_cong_err st names body body' exits err st' _ he herr
          rintro v r t ⟨h1, h2⟩
          exact (ih body (by simp; omega) empty_eq v body' cs1 r t
            ⟨empty_eq_inv, empty_eq_model v, hp, h2, h1⟩).1
  | Return n ms =>
      simp only [copy_prop_prog, Prod.mk.injEq] at hcp
      obtain ⟨rfl, rfl⟩ := hcp
      constructor
      · rw [evaluate] at he ⊢
        rw [hv, CPstate_modelsD_get_vars st ⟨hi, hm⟩]
        exact he
      · rintro rfl
        rw [evaluate] at he
        split at he <;> cases he
  | Raise n =>
      simp only [copy_prop_prog, Prod.mk.injEq] at hcp
      obtain ⟨rfl, rfl⟩ := hcp
      constructor
      · rw [evaluate] at he ⊢
        rw [hv]
        exact he
      · rintro rfl
        rw [evaluate] at he
        split at he
        · cases he
        · split at he <;> cases he
  | OpCurrHeap b dst src =>
      simp only [copy_prop_prog, Prod.mk.injEq] at hcp
      obtain ⟨rfl, rfl⟩ := hcp
      have hsrc : get_var (if lookup_eq cs src = dst then src else lookup_eq cs src) st = get_var src st := by
        split
        · rfl
        · exact hv src
      constructor
      · rw [evaluate] at he ⊢
        simp only [word_exp, List.map, hsrc] at he ⊢
        exact he
      · rintro rfl
        rw [evaluate] at he
        split at he
        · rename_i w _
          simp only [Prod.mk.injEq, true_and] at he
          subst he
          exact remove_eq_model_insert st w hi hm
        · cases he
  | Tick =>
      simp only [copy_prop_prog, Prod.mk.injEq] at hcp
      obtain ⟨rfl, rfl⟩ := hcp
      refine ⟨he, ?_⟩
      rintro rfl
      rw [evaluate] at he
      split at he
      · cases he
      · simp only [Prod.mk.injEq, true_and] at he
        subst he
        exact CPstate_models_same st _ ⟨hm, rfl, rfl⟩
  | Set name e =>
      cases e with
      | Var n =>
          simp only [copy_prop_prog, Prod.mk.injEq] at hcp
          obtain ⟨rfl, rfl⟩ := hcp
          constructor
          · rw [evaluate] at he ⊢
            simp only [word_exp, hv] at he ⊢
            exact he
          · rintro rfl
            rw [evaluate] at he
            split at he
            · cases he
            · split at he
              · rename_i w hw
                simp only [Prod.mk.injEq, true_and] at he
                subst he
                exact set_store_eq_model_set_store st w hi hm (by simpa [word_exp] using hw)
              · cases he
      | _ =>
          simp only [copy_prop_prog, Prod.mk.injEq] at hcp
          obtain ⟨rfl, rfl⟩ := hcp
          exact ⟨he, fun _ => empty_eq_model _⟩
  | Get n name =>
      cases hl : lookup_store_eq cs name with
      | none =>
          simp only [copy_prop_prog, hl, Prod.mk.injEq] at hcp
          obtain ⟨rfl, rfl⟩ := hcp
          refine ⟨he, ?_⟩
          rintro rfl
          rw [evaluate] at he
          split at he
          · rename_i w hw
            simp only [Prod.mk.injEq, true_and] at he
            subst he
            exact set_store_eq_model_set_var st w hi hm hl hw
          · cases he
      | some v =>
          have hsv := lookup_store_eq_SOME st hm hl
          rw [evaluate] at he
          cases hw : get_store name st with
          | none => simp only [hw, Prod.mk.injEq] at he; exact absurd he.1.symm herr
          | some w =>
              simp only [hw, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              have hvw : sptree.lookup v st.locals = some w := hsv.symm.trans hw
              by_cases hne : v = n
              · subst hne
                simp only [copy_prop_prog, hl, ne_eq, not_true_eq_false, if_false, Prod.mk.injEq] at hcp
                obtain ⟨rfl, rfl⟩ := hcp
                have hst : set_var v w st = st := by
                  simp only [set_var, Aux.M13PartH.insert_unchanged _ _ _ hvw]
                rw [hst]
                exact ⟨by rw [evaluate], fun _ => hm⟩
              · have hne' : ¬ n = v := fun h => hne h.symm
                have hcp' : copy_prop_prog (.Move 0 [(n,v)]) cs = (prog',cs') := by
                  rw [← hcp]
                  simp [copy_prop_prog, hl, hne, hne', HOL.EVERY]
                apply copy_prop_move_correct st _ none ⟨hi, hm, hcp', ?_⟩
                rw [evaluate]
                have hg : get_var v st = some w := hvw
                simp [get_vars, hg, HOL.ALL_DISTINCT, set_vars, set_var, sptree.alist_insert]
  | StoreConsts a b c d ws =>
      simp only [copy_prop_prog, Prod.mk.injEq] at hcp
      obtain ⟨rfl, rfl⟩ := hcp
      refine ⟨he, ?_⟩
      rintro rfl
      rw [evaluate] at he
      split at he
      · split at he
        · cases he
        · simp only [Prod.mk.injEq, true_and] at he
          subst he
          refine Aux.M13PartH.remove_eqs_model cs [a,b,c,d] st _ hi hm ?_ ?_
          · rfl
          intro v hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
          simp [set_var, unset_var, Aux.lookup_insert, Aux.lookup_delete, hmem]
      · cases he
  | LocValue r l =>
      simp only [copy_prop_prog, Prod.mk.injEq] at hcp
      obtain ⟨rfl, rfl⟩ := hcp
      refine ⟨he, ?_⟩
      rintro rfl
      rw [evaluate] at he
      split at he
      · simp only [Prod.mk.injEq, true_and] at he
        subst he
        exact remove_eq_model_insert st _ hi hm
      · cases he
  | DataBufferWrite r1 r2 =>
      simp only [copy_prop_prog, Prod.mk.injEq] at hcp
      obtain ⟨rfl, rfl⟩ := hcp
      constructor
      · rw [evaluate] at he ⊢
        rw [hv, hv]
        exact he
      · rintro rfl
        rw [evaluate] at he
        split at he
        · split at he
          · simp only [Prod.mk.injEq, true_and] at he
            subst he
            exact CPstate_models_same st _ ⟨hm, rfl, rfl⟩
          · cases he
        · cases he
  | ShareInst op v e =>
      simp only [copy_prop_prog, Prod.mk.injEq] at hcp
      obtain ⟨rfl, rfl⟩ := hcp
      constructor
      · rw [evaluate] at he ⊢
        rw [CPstate_modelsD_copy_prop_share st hi hm]
        exact he
      · rintro rfl
        rw [evaluate] at he
        split at he
        · obtain ⟨h1, h2⟩ := Aux.M13PartH.share_inst_frame op v _ st st' he
          refine Aux.M13PartH.remove_eqs_model cs [v] st st' hi hm h1 ?_
          intro x hx
          exact h2 x (by simpa using hx)
        · cases he
  | Break k =>
      simp only [copy_prop_prog, Prod.mk.injEq] at hcp
      obtain ⟨rfl, rfl⟩ := hcp
      refine ⟨he, ?_⟩
      rintro rfl
      rw [evaluate] at he
      cases he
  | Continue k =>
      simp only [copy_prop_prog, Prod.mk.injEq] at hcp
      obtain ⟨rfl, rfl⟩ := hcp
      refine ⟨he, ?_⟩
      rintro rfl
      rw [evaluate] at he
      cases he
  | _ =>
      simp only [copy_prop_prog, Prod.mk.injEq] at hcp
      obtain ⟨rfl, rfl⟩ := hcp
      exact ⟨he, fun _ => empty_eq_model _⟩
/- HOL4: FST (evaluate (e,s)) ≠ SOME Error ⇒ evaluate (copy_prop e,s) = evaluate (e,s) -/
theorem evaluate_copy_prop {α C F : Type} (e : wordLang.prog) (s : wordSem.state α C F) : (evaluate (e,s)).1 ≠ some .Error → evaluate (copy_prop e,s) = evaluate (e,s) := by
  intro herr
  cases heval : evaluate (e,s) with
  | mk err st' =>
      cases hcp : copy_prop_prog e empty_eq with
      | mk prog' cs' =>
          have hprog : copy_prop e = prog' := by simp [copy_prop, hcp]
          have herr' : err ≠ some .Error := by simpa [heval] using herr
          have hc := copy_prop_correct (prog := e) (cs := empty_eq) (st := s)
            (prog' := prog') (cs' := cs') (err := err) (st' := st')
            ⟨empty_eq_inv, empty_eq_model s, hcp, herr', heval⟩
          rw [hprog]
          exact hc.1

end word_copyProof
