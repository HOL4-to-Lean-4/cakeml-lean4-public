import CakeML.Aux.M11PartC.BvlHandleSyntax
import CakeML.Compiler.Backend.Proofs.BvlConstProof

open Classical
noncomputable section
namespace Aux.M11PartC
open HOL bvl bvlSem bvlProps bvl_handle db_vars
open semanticPrimitives (result error_result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
local notation "evaluate" => bvlSem.evaluate

variable {κ φ : Type}

theorem ALOOKUP_off_swap {α : Type} (n k : α) (hne : n ≠ k) (xs : List α) : ∀ off,
    ALOOKUP (MAPi (fun (i : Nat) (x : α) => (x,i + off)) (xs ++ [k])) n =
      ALOOKUP (MAPi (fun (i : Nat) (x : α) => (x,i + off)) xs) n := by
  induction xs with
  | nil => intro off; simp [MAPi, ALOOKUP, Ne.symm hne]
  | cons a xs ih =>
    intro off
    have e : (fun (i : Nat) (x : α) => (x, i + 1 + off)) = (fun (i : Nat) (x : α) => (x, i + (off + 1))) := by
      funext i x; congr 1; omega
    simp only [List.cons_append, MAPi, ALOOKUP, e, ih]

theorem ALOOKUP_off_append {α : Type} (k : α) (xs : List α) (h : k ∉ xs) : ∀ off,
    ALOOKUP (MAPi (fun (i : Nat) (x : α) => (x,i + off)) (xs ++ [k])) k = some (xs.length + off) := by
  induction xs with
  | nil => intro off; simp [MAPi, ALOOKUP]
  | cons a xs ih =>
    intro off
    have e : (fun (i : Nat) (x : α) => (x, i + 1 + off)) = (fun (i : Nat) (x : α) => (x, i + (off + 1))) := by
      funext i x; congr 1; omega
    simp only [List.mem_cons, not_or] at h
    simp only [List.cons_append, MAPi, ALOOKUP, e, ih h.2]
    rw [if_neg (fun h' => h.1 h'.symm)]
    simp; omega

theorem compile_exp_eval (l : Nat) (x : bvl.exp) (env : List bvlSem.v) (s1 s2 : bvlSem.state κ φ)
    (res : result (List bvlSem.v) bvlSem.v)
    (h : evaluate ([x], env, s1) = (res, s2)) (hne : res ≠ Rerr (Rabort Rtype_error)) :
    evaluate ([bvl_handle.compile_exp l env.length x], env, s1) = (res, s2) := by
  rw [compile_exp_eq']
  have h1 := bvl_constProof.evaluate_compile_exp _ _ _ _ _ ⟨h, hne⟩
  rw [← (simp_eval (handle_size (bvl_const.compile_exp x) + 1)).1 _ (by omega)] at h1
  rcases hc : compile_sing l env.length (handle_simp (bvl_const.compile_exp x)) with ⟨x', lv, sz, nr⟩
  have := ((compile_ok l).1 _ _ _ _ _ _ _ _ _ hc h1 hne).1 env [] (VR_refl _ _)
  simpa using this

theorem seqs_eval (l : Nat) (x : bvl.exp) (acc : Option bvl.exp) :
    ∀ (s1 s2 s3 : bvlSem.state κ φ) (res res3 : result (List bvlSem.v) bvlSem.v),
    evaluate ([x], [], s1) = (res,s2) →
      (∀ y r, acc = some y → res = .Rval r → res3 ≠ .Rerr (.Rabort .Rtype_error) ∧ evaluate ([y], [], s2) = (res3,s3)) →
      res ≠ .Rerr (.Rabort .Rtype_error) →
      evaluate ([compile_seqs l x acc], [], s1) =
        if acc = none then (res,s2) else match res with | .Rval _ => (res3,s3) | .Rerr _ => (res,s2) := by
  fun_induction compile_seqs l x acc with
  | case1 l e1 e2 acc ih2 ih1 =>
    intro s1 s2 s3 res res3 he hacc hne
    rw [ev_Let, ev_cons] at he
    rcases h1 : evaluate ([e1],[],s1) with ⟨vs1|er1,t1⟩
    · rw [h1] at he
      simp only at he
      rcases h2 : evaluate ([e2],[],t1) with ⟨vs2|er2,t2⟩
      · rw [h2] at he
        simp only [ev_Var] at he
        obtain ⟨v2, rfl⟩ := List.length_eq_one_iff.1 (ev_len h2)
        have he' : res = Rval [v2] ∧ s2 = t2 := by
          cases he; exact ⟨rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := he'
        have g2 := ih2 t1 s2 s3 _ res3 h2 hacc hne
        have g1 := ih1 s1 t1 (if acc = none then s2 else s3) _ (if acc = none then Rval [v2] else res3) h1
          (by
            intro y r hy _
            cases hy
            rw [g2]
            cases acc with
            | none => exact ⟨by simp, by simp⟩
            | some y => exact ⟨by simpa using (hacc y _ rfl rfl).1, by simp⟩) (by simp)
        rw [g1]
        cases acc <;> simp
      · rw [h2] at he
        cases he
        have g2 := ih2 t1 s2 s3 _ res3 h2 (by intro y r _ h; cases h) hne
        have g1 := ih1 s1 t1 s2 _ (Rerr er2) h1
          (by
            intro y r hy _
            cases hy
            rw [g2]
            exact ⟨hne, by simp⟩) (by simp)
        rw [g1]
        simp
    · rw [h1] at he
      cases he
      have g1 := ih1 s1 s2 s2 _ (Rerr er1) h1 (by intro y r _ h; cases h) hne
      rw [g1]
      simp
  | case2 l e _ new_e =>
    intro s1 s2 s3 res res3 he hacc hne
    simp only [if_true]
    exact compile_exp_eval l e [] s1 s2 res he hne
  | case3 l e _ new_e rest =>
    intro s1 s2 s3 res res3 he hacc hne
    have h1 : evaluate ([new_e],[],s1) = (res,s2) := compile_exp_eval l e [] s1 s2 res he hne
    rw [ev_Let, h1]
    cases res with
    | Rerr e => simp
    | Rval vs =>
      obtain ⟨h3, h4⟩ := hacc rest vs rfl rfl
      simp only [ev_LetNil]
      have := bvlProps.evaluate_expand_env [rest] [] s2 (vs ++ []) (by rw [h4]; exact h3)
      rw [List.nil_append] at this
      rw [this, h4]; simp

end Aux.M11PartC
