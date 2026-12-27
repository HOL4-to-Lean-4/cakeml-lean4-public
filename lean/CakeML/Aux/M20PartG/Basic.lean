import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackRemove

noncomputable section
open Classical HOL set_sep
namespace Aux.M20PartG

theorem num_nat (n : Nat) : Num (n : Int) = n := by
  have h := Classical.epsilon_spec (p := fun m : Nat =>
    if 0 ≤ (n : Int) then (n : Int) = (m : Int) else (n : Int) = -(m : Int))
    (show ∃ m : Nat, if 0 ≤ (n : Int) then (n : Int) = (m : Int) else (n : Int) = -(m : Int)
      from ⟨n, by simp⟩)
  have he : (n : Int) = (Num (n : Int) : Int) := by
    simpa only [if_pos (Int.natCast_nonneg n)] using h
  exact (Int.ofNat.inj he).symm

theorem i2w_nat {α : Type} (n : Nat) : (i2w (n : Int) : word α) = n2w n := by
  have hn : ¬(n : Int) < 0 := by omega
  simp only [i2w, hn, if_false, num_nat]

theorem fmap_ext {α β : Type} {f g : fmap α β} (h : ∀ x, FLOOKUP f x = FLOOKUP g x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have : f = g := funext h
      cases this
      rfl

theorem split_iff {α : Type} (s u v : set α) :
    SPLIT s (u, v) ↔ (∀ x, s x ↔ u x ∨ v x) ∧ (∀ x, ¬(u x ∧ v x)) := by
  constructor
  · rintro ⟨he, hd⟩
    constructor
    · intro x
      exact (iff_of_eq (congrFun he x)).symm
    · intro x hx
      exact Eq.mp (congrFun hd x) hx
  · rintro ⟨he, hd⟩
    constructor
    · exact funext fun x => propext (he x).symm
    · exact funext fun x => propext ⟨hd x, False.elim⟩

theorem star_emp {α : Type} (p : set (set α)) : STAR p emp = p := by
  funext s
  apply propext
  constructor
  · rintro ⟨u, v, hs, hp, rfl⟩
    have hu : u = s := by
      funext x
      exact propext (by simpa [EMPTY] using ((split_iff s u EMPTY).mp hs).1 x |>.symm)
    simpa [hu] using hp
  · intro hp
    refine ⟨s, EMPTY, (split_iff _ _ _).mpr ?_, hp, rfl⟩
    simp [EMPTY]

theorem emp_star {α : Type} (p : set (set α)) : STAR emp p = p := by
  funext s
  apply propext
  constructor
  · rintro ⟨u, v, hs, rfl, hp⟩
    have hv : v = s := by
      funext x
      exact propext (by simpa [EMPTY] using ((split_iff s EMPTY v).mp hs).1 x |>.symm)
    simpa [hv] using hp
  · intro hp
    refine ⟨EMPTY, s, (split_iff _ _ _).mpr ?_, rfl, hp⟩
    simp [EMPTY]

theorem star_assoc {α : Type} (p q r : set (set α)) :
    STAR (STAR p q) r = STAR p (STAR q r) := by
  funext s
  apply propext
  constructor
  · rintro ⟨uv, w, hs, ⟨u, v, huv, hp, hq⟩, hr⟩
    have hs := (split_iff _ _ _).mp hs
    have huv := (split_iff _ _ _).mp huv
    refine ⟨u, UNION v w, (split_iff _ _ _).mpr ?_, hp,
      v, w, (split_iff _ _ _).mpr ?_, hq, hr⟩
    · constructor
      · intro x; have := hs.1 x; have := huv.1 x; simp only [UNION]; grind
      · intro x; have := hs.1 x; have := hs.2 x; have := huv.1 x; have := huv.2 x
        simp only [UNION]; grind
    · constructor
      · intro x; rfl
      · intro x; have := hs.2 x; have := huv.1 x; grind
  · rintro ⟨u, vw, hs, hp, ⟨v, w, hvw, hq, hr⟩⟩
    have hs := (split_iff _ _ _).mp hs
    have hvw := (split_iff _ _ _).mp hvw
    refine ⟨UNION u v, w, (split_iff _ _ _).mpr ?_,
      ⟨u, v, (split_iff _ _ _).mpr ?_, hp, hq⟩, hr⟩
    · constructor
      · intro x; have := hs.1 x; have := hvw.1 x; simp only [UNION]; grind
      · intro x; have := hs.2 x; have := hvw.1 x; have := hvw.2 x
        simp only [UNION]; grind
    · constructor
      · intro x; rfl
      · intro x; have := hs.2 x; have := hvw.1 x; grind

theorem star_exists {α β : Type} (p : set (set α)) (q : β → set (set α)) :
    STAR p (SEP_EXISTS q) = SEP_EXISTS (fun x => STAR p (q x)) := by
  funext s
  apply propext
  constructor
  · rintro ⟨u, v, hs, hp, x, hq⟩
    exact ⟨x, u, v, hs, hp, hq⟩
  · rintro ⟨x, u, v, hs, hp, hq⟩
    exact ⟨u, v, hs, hp, x, hq⟩

theorem exists_word_list {α β : Type} (a : word α) (n : Nat) (s : set (word α × β)) :
    misc.word_list_exists a n s ↔ ∃ xs : List β, xs.length = n ∧ misc.word_list a xs s := by
  unfold misc.word_list_exists SEP_EXISTS
  constructor
  · rintro ⟨xs, u, v, hs, hw, rfl, hn⟩
    have hu : u = s := by
      funext x
      exact propext (by simpa [EMPTY] using ((split_iff _ _ _).mp hs).1 x |>.symm)
    exact ⟨xs, hn, hu ▸ hw⟩
  · rintro ⟨xs, hn, hw⟩
    refine ⟨xs, s, EMPTY, (split_iff _ _ _).mpr ?_, hw, rfl, hn⟩
    simp [EMPTY]

theorem address_succ {α : Type} (a : word α) (n : Nat) :
    word_add (word_add a bytes_in_word) (word_mul bytes_in_word (n2w n)) =
      word_add a (word_mul bytes_in_word (n2w (n + 1))) := by
  simp only [n2w, word_add, word_mul, BitVec.ofNat_add, BitVec.mul_add,
    BitVec.mul_one, BitVec.add_assoc, BitVec.add_comm bytes_in_word]

theorem find_code_transfer {α β γ δ : Type}
    (f : γ → γ) (P : γ → Prop) (regs regs' : fmap β (wordSem.word_loc α))
    (code code' : num_map (γ × δ)) (dest : Nat ⊕ β)
    (hc : ∀ n x, sptree.lookup n code = some x →
      P x.1 ∧ sptree.lookup n code' = some (f x.1, x.2))
    (hr : ∀ i, dest = Sum.inr i → FLOOKUP regs' i = FLOOKUP regs i)
    (x : γ) (h : stackSem.find_code dest regs code = some x) :
    stackSem.find_code dest regs' code' = some (f x) ∧ P x := by
  have direct (n : Nat) (h : (sptree.lookup n code).map Prod.fst = some x) :
      (sptree.lookup n code').map Prod.fst = some (f x) ∧ P x := by
    cases he : sptree.lookup n code with
    | none => simp [he] at h
    | some p =>
      obtain ⟨p, md⟩ := p
      simp only [he, Option.map_some, Option.some.injEq] at h
      subst p
      obtain ⟨hp, he'⟩ := hc n (x, md) he
      exact ⟨by simp [he'], hp⟩
  cases dest with
  | inl n => exact direct n h
  | inr i =>
    simp only [stackSem.find_code, hr i rfl]
    simp only [stackSem.find_code] at h
    split at h <;> try { contradiction }
    exact direct _ h

theorem read_bytearray_transfer {α β : Type} (m m' : word α → Option β)
    (hm : ∀ a x, m a = some x → m' a = some x) (n : Nat) (a : word α)
    (xs : List β) (h : misc.read_bytearray a n m = some xs) :
    misc.read_bytearray a n m' = some xs := by
  induction n generalizing a xs with
  | zero => exact h
  | succ n ih =>
    simp only [misc.read_bytearray] at h ⊢
    cases he : m a with
    | none => simp [he] at h
    | some x =>
      rw [hm a x he]
      cases ht : misc.read_bytearray (a + 1) n m with
      | none => rw [he, ht] at h; contradiction
      | some ys =>
        rw [ih _ _ ht]
        simpa only [he, ht] using h

end Aux.M20PartG
