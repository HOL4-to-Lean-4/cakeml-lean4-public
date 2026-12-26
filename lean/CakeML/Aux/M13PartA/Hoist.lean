import CakeML.Compiler.Backend.WordSimp
import CakeML.Compiler.Backend.Semantics.WordConvs

open Classical
noncomputable section
namespace Aux.M13PartA
open HOL wordLang word_simp wordConvs

theorem dest_if_eq {p : prog} {c l r b1 b2} (h : dest_If p = some (c,l,r,b1,b2)) :
    p = .If c l r b1 b2 := by
  cases p <;> simp_all [dest_If]

/-- `try_if_hoist2` keeps every property that is compositional and kept by `const_fp`. -/
theorem hoist_gen (Q : prog → Prop) (bits : Nat)
    (hseq : ∀ p q, Q (.Seq p q) ↔ Q p ∧ Q q)
    (hif : ∀ c l r p q, Q (.If c l r p q) ↔ Q p ∧ Q q)
    (hc : ∀ p, Q p → Q (const_fp bits p)) :
    ∀ (N : Nat) (p1 interm dummy p2 p3 : prog),
      try_if_hoist2 bits N p1 interm dummy p2 = some p3 →
      Q p1 → Q interm → Q p2 → Q p3 := by
  intro N
  induction N with
  | zero => intro p1 interm dummy p2 p3 h; unfold try_if_hoist2 at h; simp at h
  | succ N ih =>
    intro p1 interm dummy p2 p3 h h1 hi h2
    unfold try_if_hoist2 at h
    rw [if_neg (Nat.succ_ne_zero N)] at h
    split at h
    · dsimp only at h
      rw [hif] at h1
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          apply hc
          rw [hif, hseq, hseq, hseq, hseq]
          exact ⟨⟨⟨h1.1, hi⟩, h2⟩, ⟨h1.2, hi⟩, h2⟩
    · rename_i p3' p4
      rw [hseq] at h1
      split at h
      · rename_i hd
        have h4 := h1.2
        rw [dest_if_eq hd, hif] at h4
        dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · cases h
            rw [hseq]
            refine ⟨h1.1, ?_⟩
            apply hc
            rw [hif, hseq, hseq, hseq, hseq]
            exact ⟨⟨⟨h4.1, hi⟩, h2⟩, ⟨h4.2, hi⟩, h2⟩
      · split at h
        · exact ih _ _ _ _ _ h h1.1 ((hseq _ _).2 ⟨h1.2, hi⟩) h2
        · cases h
    · cases h

/-- `simp_duplicate_if` keeps every such property that is also kept under the other constructors. -/
theorem dup_gen (Q : prog → Prop) (bits : Nat)
    (hskip : Q .Skip)
    (hseq : ∀ p q, Q (.Seq p q) ↔ Q p ∧ Q q)
    (hif : ∀ c l r p q, Q (.If c l r p q) ↔ Q p ∧ Q q)
    (hc : ∀ p, Q p → Q (const_fp bits p))
    (hassoc : ∀ p, Q p → Q (Seq_assoc .Skip p))
    (hmt : ∀ (f : prog → prog) p, (∀ q, Q q → Q (f q)) → Q (.MustTerminate p) → Q (.MustTerminate (f p)))
    (hloop : ∀ (f : prog → prog) n p e, (∀ q, Q q → Q (f q)) → Q (.Loop n p e) → Q (.Loop n (f p) e))
    (hcall : ∀ (f : prog → prog) ret d a h, (∀ q, Q q → Q (f q)) → Q (.Call ret d a h) →
      Q (.Call (ret.map (fun z => (z.1,z.2.1,f z.2.2.1,z.2.2.2.1,z.2.2.2.2))) d a
        (h.map (fun z => (z.1,f z.2.1,z.2.2.1,z.2.2.2))))) :
    ∀ p, Q p → Q (simp_duplicate_if bits p) := by
  have key : ∀ fuel p, Q p → Q (simp_duplicate_if_fuel fuel bits p) := by
    intro fuel
    induction fuel with
    | zero => intro p h; exact h
    | succ fuel ih =>
      intro p h
      cases p with
      | MustTerminate p => exact hmt _ p ih h
      | Loop n p e => exact hloop _ n p e ih h
      | Call r d a hd => exact hcall _ r d a hd ih h
      | If c l r p q =>
        rw [hif] at h
        exact (hif _ _ _ _ _).2 ⟨ih _ h.1, ih _ h.2⟩
      | Seq p q =>
        rw [hseq] at h
        have hp := ih _ h.1
        have hq := ih _ h.2
        simp only [simp_duplicate_if_fuel]
        split
        · exact (hseq _ _).2 ⟨hp, hq⟩
        · rename_i r hr
          apply hassoc
          unfold try_if_hoist1 at hr
          split at hr
          · cases hr
          · exact hoist_gen Q bits hseq hif hc _ _ _ _ _ _ hr hp hskip hq
      | _ => exact h
  intro p h
  exact key _ p h

theorem lr_perm {α : Type} {xs ys : List α} (h : xs.Perm ys) : labels_rel xs ys := by
  refine ⟨?_, fun x hx => h.mem_iff.2 hx⟩
  rw [Aux.M12PartF.distinct_iff, Aux.M12PartF.distinct_iff]
  exact h.nodup_iff.1

theorem lr_trans {α : Type} {xs ys zs : List α} (h : labels_rel xs ys) (h' : labels_rel ys zs) :
    labels_rel xs zs := labels_rel_TRANS xs ys zs ⟨h, h'⟩

theorem lr_app {α : Type} {xs xs1 ys ys1 : List α} (h : labels_rel xs xs1) (h' : labels_rel ys ys1) :
    labels_rel (xs ++ ys) (xs1 ++ ys1) := labels_rel_APPEND xs xs1 ys ys1 ⟨h, h'⟩

theorem lr_left {α : Type} (xs ys : List α) : labels_rel (xs ++ ys) xs := by
  refine ⟨?_, fun x hx => List.mem_append_left _ hx⟩
  rw [Aux.M12PartF.distinct_iff, Aux.M12PartF.distinct_iff]
  exact fun h => (List.nodup_append.1 h).1

theorem lr_right {α : Type} (xs ys : List α) : labels_rel (xs ++ ys) ys := by
  refine ⟨?_, fun x hx => List.mem_append_right _ hx⟩
  rw [Aux.M12PartF.distinct_iff, Aux.M12PartF.distinct_iff]
  exact fun h => (List.nodup_append.1 h).2.1

theorem cfp_if (bits : Nat) (c l r p q) : ∃ l' r', const_fp bits (.If c l r p q) =
    .If c l' r' (const_fp bits p) (const_fp bits q) := by
  refine ⟨(const_fp_if_args c l r HOL.LN).1, (const_fp_if_args c l r HOL.LN).2, ?_⟩
  simp [const_fp, const_fp_loop, sptree.lookup]

theorem pick (bits : Nat) (q : prog) (c l r) (n : Nat)
    (hn : dest_Raise_num (const_fp bits (dest_Seq (const_fp bits
      (.Seq q (.If c l r (.Raise 1) (.Raise 2))))).2) = n) (h0 : n ≠ 0) :
    (n = 1 ∧ ∀ b1 b2, const_fp_loop bits (.If c l r b1 b2) (const_fp_loop bits q HOL.LN).2 =
        const_fp_loop bits b1 (const_fp_loop bits q HOL.LN).2) ∨
    (n = 2 ∧ ∀ b1 b2, const_fp_loop bits (.If c l r b1 b2) (const_fp_loop bits q HOL.LN).2 =
        const_fp_loop bits b2 (const_fp_loop bits q HOL.LN).2) := by
  change dest_Raise_num (const_fp bits (const_fp_loop bits (.If c l r (.Raise 1) (.Raise 2))
    (const_fp_loop bits q HOL.LN).2).1) = n at hn
  generalize (const_fp_loop bits q HOL.LN).2 = cs at *
  cases hL : sptree.lookup l cs with
  | none =>
    exfalso; apply h0; rw [← hn]
    simp [const_fp_loop, hL, const_fp, sptree.lookup, dest_Raise_num]
  | some a =>
    cases hR : get_var_imm_cs r cs with
    | none =>
      exfalso; apply h0; rw [← hn]
      simp [const_fp_loop, hL, hR, const_fp, sptree.lookup, dest_Raise_num]
    | some b =>
      by_cases hi : int_cmp bits c a b
      · left
        constructor
        · rw [← hn]; simp [const_fp_loop, hL, hR, hi, const_fp, dest_Raise_num]
        · intro b1 b2; simp [const_fp_loop, hL, hR, hi]
      · right
        constructor
        · rw [← hn]; simp [const_fp_loop, hL, hR, hi, const_fp, dest_Raise_num]
        · intro b1 b2; simp [const_fp_loop, hL, hR, hi]

theorem hoist_core (bits : Nat)
    (hc : ∀ p cs, labels_rel (extract_labels p) (extract_labels (const_fp_loop bits p cs).1))
    (c' l' r' c l r) (br1 br2 i b1 b2 : prog) (hi : extract_labels i = [])
    (h1 : dest_Raise_num (const_fp bits (dest_Seq (const_fp bits
      (.Seq (.Seq br1 i) (.If c l r (.Raise 1) (.Raise 2))))).2) ≠ 0)
    (h2 : dest_Raise_num (const_fp bits (dest_Seq (const_fp bits
      (.Seq (.Seq br1 i) (.If c l r (.Raise 1) (.Raise 2))))).2) +
      dest_Raise_num (const_fp bits (dest_Seq (const_fp bits
      (.Seq (.Seq br2 i) (.If c l r (.Raise 1) (.Raise 2))))).2) = 3) :
    labels_rel ((extract_labels br1 ++ extract_labels br2) ++ (extract_labels b1 ++ extract_labels b2))
      (extract_labels (const_fp bits (.If c' l' r' (.Seq (.Seq br1 i) (.If c l r b1 b2))
        (.Seq (.Seq br2 i) (.If c l r b1 b2))))) := by
  obtain ⟨l2, r2, he⟩ := cfp_if bits c' l' r' (.Seq (.Seq br1 i) (.If c l r b1 b2))
        (.Seq (.Seq br2 i) (.If c l r b1 b2))
  rw [he]
  have hq : ∀ br : prog, labels_rel (extract_labels br)
      (extract_labels (const_fp_loop bits (.Seq br i) HOL.LN).1) := by
    intro br
    have := hc (.Seq br i) HOL.LN
    simpa only [extract_labels, hi, List.append_nil] using this
  have hs : ∀ br : prog, extract_labels (const_fp bits (.Seq (.Seq br i) (.If c l r b1 b2))) =
      extract_labels (const_fp_loop bits (.Seq br i) HOL.LN).1 ++
      extract_labels (const_fp_loop bits (.If c l r b1 b2)
        (const_fp_loop bits (.Seq br i) HOL.LN).2).1 := fun br => rfl
  rw [extract_labels, hs, hs]
  have comm : ∀ a b c d : List (Nat × Nat), ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
    intro a b c d
    rw [List.append_assoc, List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  rcases pick bits (.Seq br1 i) c l r _ rfl h1 with ⟨e1, k1⟩ | ⟨e1, k1⟩ <;>
    rcases pick bits (.Seq br2 i) c l r _ rfl (by omega) with ⟨e2, k2⟩ | ⟨e2, k2⟩ <;>
    try omega
  · rw [k1, k2]
    exact lr_trans (lr_perm (comm _ _ _ _)) (lr_app (lr_app (hq _) (hc _ _)) (lr_app (hq _) (hc _ _)))
  · rw [k1, k2]
    refine lr_trans (lr_perm ((List.Perm.append_left _ List.perm_append_comm).trans (comm _ _ _ _))) ?_
    exact lr_app (lr_app (hq _) (hc _ _)) (lr_app (hq _) (hc _ _))

theorem hoist_labels (bits : Nat)
    (hc : ∀ p cs, labels_rel (extract_labels p) (extract_labels (const_fp_loop bits p cs).1))
    (c l r) (b1 b2 : prog) :
    ∀ (N : Nat) (p1 i p3 : prog),
      try_if_hoist2 bits N p1 i (.If c l r (.Raise 1) (.Raise 2)) (.If c l r b1 b2) = some p3 →
      extract_labels i = [] →
      labels_rel (extract_labels p1 ++ extract_labels (.If c l r b1 b2)) (extract_labels p3) := by
  intro N
  induction N with
  | zero => intro p1 i p3 h; unfold try_if_hoist2 at h; simp at h
  | succ N ih =>
    intro p1 i p3 h hi
    unfold try_if_hoist2 at h
    rw [if_neg (Nat.succ_ne_zero N)] at h
    split at h
    · dsimp only at h
      split at h
      · cases h
      · rename_i h1
        split at h
        · cases h
        · rename_i h2
          cases h
          exact hoist_core bits hc _ _ _ _ _ _ _ _ _ _ _ hi h1 (Classical.not_not.1 h2)
    · rename_i p3' p4
      split at h
      · rename_i hd
        rw [dest_if_eq hd]
        dsimp only at h
        split at h
        · cases h
        · rename_i h1
          split at h
          · cases h
          · rename_i h2
            cases h
            rw [extract_labels, extract_labels, extract_labels, extract_labels, List.append_assoc]
            exact lr_app (labels_rel_refl _)
              (hoist_core bits hc _ _ _ _ _ _ _ _ _ _ _ hi h1 (Classical.not_not.1 h2))
      · split at h
        · rename_i hs
          have h4 : extract_labels p4 = [] := by
            cases p4 <;> simp_all [is_simple, extract_labels]
          have := ih _ _ _ h (by simp [extract_labels, h4, hi])
          simpa [extract_labels, h4] using this
        · cases h
    · cases h

theorem dup_labels (bits : Nat)
    (hc : ∀ p cs, labels_rel (extract_labels p) (extract_labels (const_fp_loop bits p cs).1))
    (hassoc : ∀ p, extract_labels (Seq_assoc .Skip p) = extract_labels p) (p : prog) :
    labels_rel (extract_labels p) (extract_labels (simp_duplicate_if bits p)) := by
  have key : ∀ fuel p, labels_rel (extract_labels p)
      (extract_labels (simp_duplicate_if_fuel fuel bits p)) := by
    intro fuel
    induction fuel with
    | zero => intro p; exact labels_rel_refl _
    | succ fuel ih =>
      intro p
      cases p with
      | MustTerminate p => exact ih p
      | Loop n p e => exact ih p
      | Call r d a hd =>
        rcases r with _ | ⟨v, cuts, p, l1, l2⟩
        · exact labels_rel_refl _
        · rcases hd with _ | ⟨v', q, l1', l2'⟩
          · exact lr_app (labels_rel_refl _) (ih p)
          · exact lr_app (lr_app (labels_rel_refl _) (ih p)) (ih q)
      | If c l r p q => exact lr_app (ih p) (ih q)
      | Seq p q =>
        simp only [simp_duplicate_if_fuel]
        split
        · exact lr_app (ih p) (ih q)
        · rename_i r hr
          rw [hassoc]
          refine lr_trans (lr_app (ih p) (ih q)) ?_
          unfold try_if_hoist1 at hr
          split at hr
          · cases hr
          · rename_i hd
            rw [dest_if_eq hd] at hr ⊢
            exact hoist_labels bits hc _ _ _ _ _ _ _ _ _ hr rfl
      | _ => exact labels_rel_refl _
  exact key _ p

theorem push_labels (p : prog) :
    labels_rel (extract_labels p) (extract_labels (push_out_if_aux p).1) := by
  fun_induction push_out_if_aux p <;>
    simp_all only [extract_labels, List.append_nil, List.nil_append]
  all_goals first
    | exact labels_rel_refl _
    | (apply lr_app <;> first | assumption | exact labels_rel_refl _)
    | (refine lr_trans (lr_perm List.perm_append_comm) ?_; apply lr_app <;> assumption)

end Aux.M13PartA
