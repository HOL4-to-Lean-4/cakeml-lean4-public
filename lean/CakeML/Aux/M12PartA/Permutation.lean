import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Aux.PartA.Basic

noncomputable section
namespace Aux.M12PartA
open HOL Classical

theorem perm_indices {α : Type} [Nonempty α] {xs ys : List α} (h : xs.Perm ys) :
    ∃ f : Nat → Nat, BIJ f (count xs.length) (count xs.length) ∧
      ∀ i, i < ys.length → EL i ys = EL (f i) xs := by
  induction h with
  | nil =>
      exact ⟨id, ⟨⟨fun _ h => h, fun _ _ _ _ h => h⟩,
        ⟨fun _ h => h, fun i h => ⟨i,h,rfl⟩⟩⟩, fun _ _ => rfl⟩
  | @cons a xs ys hp ih =>
      obtain ⟨f,hf,he⟩ := ih
      let g : Nat → Nat := fun i => match i with | 0 => 0 | n+1 => f n + 1
      have hb : ∀ i, i < (a::xs).length → g i < (a::xs).length := by
        intro i hi
        cases i with
        | zero => simp [g]
        | succ i => have := hf.1.1 i (by simpa using hi); simpa [g] using this
      refine ⟨g,⟨⟨hb,?_⟩,⟨hb,?_⟩⟩,?_⟩
      · intro i j hi hj heq
        cases i with
        | zero => cases j <;> simp_all [g]
        | succ i =>
            cases j with
            | zero => simp [g] at heq
            | succ j =>
                have hh := hf.1.2 i j (by simpa [count] using hi) (by simpa [count] using hj)
                  (Nat.succ.inj heq)
                omega
      · intro i hi
        cases i with
        | zero => exact ⟨0,by simp [count],rfl⟩
        | succ i =>
            obtain ⟨j,hj,rfl⟩ := hf.2.2 i (by simpa [count] using hi)
            exact ⟨j+1,by simpa [count] using hj,rfl⟩
      · intro i hi
        cases i with
        | zero => rfl
        | succ i => simpa only [g,EL,TL] using he i (by simpa using hi)
  | swap a b xs =>
      let f : Nat → Nat := fun i => match i with | 0 => 1 | 1 => 0 | n+2 => n+2
      have hinv : ∀ i, f (f i) = i := by
        intro i
        match i with
        | 0 => rfl
        | 1 => rfl
        | n+2 => rfl
      have hb : ∀ i, i < (b::a::xs).length → f i < (b::a::xs).length := by
        intro i hi
        match i with
        | 0 => simp [f]
        | 1 => simp [f]
        | n+2 => exact hi
      refine ⟨f,⟨⟨hb,?_⟩,⟨hb,fun i hi => ⟨f i,hb i hi,hinv i⟩⟩⟩,?_⟩
      · intro i j _ _ he
        exact (hinv i).symm.trans ((congrArg f he).trans (hinv j))
      · intro i _
        match i with
        | 0 => rfl
        | 1 => rfl
        | n+2 => rfl
  | @trans xs ys zs hp hq ihp ihq =>
      obtain ⟨f,hf,he⟩ := ihp
      obtain ⟨g,hg,hz⟩ := ihq
      have hl := hp.length_eq
      rw [← hl] at hg
      refine ⟨fun i => f (g i),⟨⟨fun i hi => hf.1.1 _ (hg.1.1 i hi),?_⟩,
        ⟨fun i hi => hf.1.1 _ (hg.1.1 i hi),?_⟩⟩,?_⟩
      · intro i j hi hj hij
        exact hg.1.2 i j hi hj (hf.1.2 _ _ (hg.1.1 i hi) (hg.1.1 j hj) hij)
      · intro i hi
        obtain ⟨j,hj,hji⟩ := hf.2.2 i hi
        obtain ⟨k,hk,hkj⟩ := hg.2.2 j hj
        exact ⟨k,hk,by change f (g k) = i; rw [hkj,hji]⟩
      · intro i hi
        rw [hz i hi]
        apply he
        rw [← hl]
        exact hg.1.1 i (by simpa only [hp.length_eq,hq.length_eq] using hi)

theorem genlist_el {α : Type} [Nonempty α] (xs : List α) :
    GENLIST (fun i => EL i xs) xs.length = xs := by
  apply List.ext_getElem
  · simp [Aux.length_GENLIST]
  · intro i hi hj
    simp only [Aux.GENLIST_eq,List.getElem_map,List.getElem_range]
    exact Aux.EL_eq _ _ hj

theorem nodup_map_on {α β : Type} (f : α → β) (xs : List α) (hd : xs.Nodup)
    (hi : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
      apply List.nodup_cons.mpr
      constructor
      · intro hm
        obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
        exact hn (hi b (by simp [hb]) a (by simp) he ▸ hb)
      · exact ih ht (fun a ha b hb => hi a (by simp [ha]) b (by simp [hb]))

theorem rearrange_perm {α : Type} [Nonempty α] (f : Nat → Nat) (xs : List α) :
    (wordSem.list_rearrange f xs).Perm xs := by
  unfold wordSem.list_rearrange
  split
  next hf =>
    have hd := nodup_map_on f (List.range xs.length) List.nodup_range
      (fun a ha b hb => hf.1.2 a b (List.mem_range.mp ha) (List.mem_range.mp hb))
    have hp : ((List.range xs.length).map f).Perm (List.range xs.length) := by
      apply (List.perm_ext_iff_of_nodup hd List.nodup_range).mpr
      intro a
      constructor
      · intro hm
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
        exact List.mem_range.mpr (hf.1.1 i (List.mem_range.mp hi))
      · intro ha
        obtain ⟨i,hi,he⟩ := hf.2.2 a (List.mem_range.mp ha)
        exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,he⟩
    have hp' := hp.map (fun i => EL i xs)
    simp only [List.map_map] at hp'
    have he := genlist_el xs
    rw [Aux.GENLIST_eq] at he ⊢
    simpa only [he] using hp'
  next => exact List.Perm.refl xs

theorem nodup_of_map {α β : Type} (f : α → β) (xs : List α)
    (hd : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
      exact List.nodup_cons.mpr ⟨fun ha => hn (List.mem_map.mpr ⟨a,ha,rfl⟩),ih ht⟩

end Aux.M12PartA
