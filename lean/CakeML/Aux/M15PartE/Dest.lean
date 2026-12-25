/-
  Auxiliary (part M15E): the destructors for numerals and compute expressions are sound.
-/
import CakeML.Aux.M15PartE.Values

noncomputable section
open Classical
namespace Aux.M15PartE
open HOL mlstring holSyntax holSyntaxExtra compute_syntax compute_syntaxProof compute_eval ml_monadBase

variable {thy : holSyntax.thy}

theorem num2bit_even {k : Nat} (h : k ≠ 0) : num2bit (2*k) = _BIT0 (num2bit k) := by
  rw [num2bit, if_neg (by omega), if_pos (by omega), show 2*k/2 = k by omega]

theorem num2bit_odd (k : Nat) : num2bit (2*k+1) = _BIT1 (num2bit k) := by
  rw [num2bit, if_neg (by omega), if_neg (by omega), show (2*k+1)/2 = k by omega]

theorem dest_num_sound (h : numeral_thy_ok thy) :
    ∀ x y, dest_num x = some y → proves (thy,[]) (num2bit y === x) := by
  have ht := numeral_thy_ok_theory_ok thy h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,o0,_,b0,b1,_⟩ := numeral_thy_ok_terms_ok thy h
  intro x
  induction x with
  | Const n ty =>
    intro y he
    rw [dest_num] at he
    split at he
    · rename_i hc
      cases he
      rw [hc, num2bit_zero]
      exact eqv_refl ht o0
    · cases he
  | Comb f r _ ih =>
    intro y he
    cases f with
    | Const n ty =>
      rw [dest_num] at he
      cases hr : dest_num r with
      | none => rw [hr] at he; cases he
      | some k =>
        rw [hr] at he
        have e := ih k hr
        change (if holSyntax.Const n ty = _BIT0_TM then some (2*k)
          else if holSyntax.Const n ty = _BIT1_TM then some (2*k+1) else none) = some y at he
        split at he
        · rename_i hc
          cases he
          rw [hc]
          have e' := eqv_arg e (ok_comb b0 (num2bit_term_ok thy k h) .const (num2bit_has_type k))
          by_cases hk : k = 0
          · subst hk
            rw [num2bit_zero] at e' ⊢
            exact eqv_trans (eqv_sym (BIT0_0 thy h)) e'
          · rw [num2bit_even hk]
            exact e'
        · split at he
          · rename_i hc
            cases he
            rw [hc, num2bit_odd]
            exact eqv_arg e (ok_comb b1 (num2bit_term_ok thy k h) .const (num2bit_has_type k))
          · cases he
    | _ => cases he
  | _ => intro y he; cases he

theorem dest_numeral_opt_shape {x : term} {y : Nat} (h : dest_numeral_opt x = some y) :
    ∃ r, x = _NUMERAL r ∧ dest_num r = some y := by
  cases x with
  | Comb f r =>
    cases f with
    | Const n ty =>
      rw [dest_numeral_opt] at h
      split at h
      · rename_i hc; exact ⟨r,by rw [hc],h⟩
      · cases h
    | _ => cases h
  | _ => cases h

theorem dest_numeral_opt_sound (h : compute_thy_ok thy) {x : term} {y : Nat}
    (hd : dest_numeral_opt x = some y) : proves (thy,[]) (cexp2term (.Num y) === _CEXP_NUM x) := by
  obtain ⟨r,rfl,hr⟩ := dest_numeral_opt_shape hd
  have o := ok_numeral h.1 y
  rw [cexp2term]
  exact eqv_arg (eqv_arg (dest_num_sound h.1 r y hr) o) (ok_cexp_num h o (ty_numeral y))

theorem fold_args {sg : holSyntax.sig} {xs : List term} : ∀ {f}, term_ok sg (FOLDL Comb f xs) →
    ∀ x ∈ xs, term_ok sg x := by
  induction xs with
  | nil => intro f _ x hx; cases hx
  | cons a xs ih =>
    intro f h x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (fold_head (f := Comb f x) h).2.1
    · exact ih (f := Comb f a) h x hx

theorem mapOption_id {α : Type} : ∀ (xs : List (Option α)) (ys : List α),
    mapOption id xs = some ys → xs = ys.map some
  | [], ys, h => by cases h; rfl
  | none :: xs, ys, h => by cases h
  | some x :: xs, ys, h => by
    rw [mapOption] at h
    cases hm : mapOption id xs with
    | none => rw [hm] at h; cases h
    | some zs => rw [hm] at h; cases h; rw [mapOption_id xs zs hm]; rfl

/-- terms and the expressions they are translated to -/
theorem dest_args {args : List term} {cvs : List compute_exp}
    (h : args.map dest_cexp = cvs.map some)
    (sub : ∀ x ∈ args, ∀ cv, dest_cexp x = some cv → proves (thy,[]) (cexp2term cv === x)) :
    LIST_REL (fun a b => proves (thy,[]) (a === b)) args (cvs.map cexp2term) := by
  induction args generalizing cvs with
  | nil => cases cvs with
    | nil => trivial
    | cons => cases h
  | cons a args ih => cases cvs with
    | nil => cases h
    | cons c cvs =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact ⟨eqv_sym (sub a (by simp) c h.1),ih h.2 (fun x hx => sub x (by simp [hx]))⟩

theorem app_sound (ht : theory_ok thy) {n : mlstring} {ty : type} {args : List term} {cvs : List compute_exp}
    (h : args.map dest_cexp = cvs.map some)
    (sub : ∀ x ∈ args, ∀ cv, dest_cexp x = some cv → proves (thy,[]) (cexp2term cv === x))
    (ok : term_ok (sigof thy) (FOLDL Comb (.Const n ty) args)) (hty : ty = app_type cvs.length) :
    proves (thy,[]) (cexp2term (.App n cvs) === FOLDL Comb (.Const n ty) args) := by
  subst hty
  rw [cexp2term]
  exact eqv_sym (eqv_fold _ (dest_args h sub) (eqv_refl ht (fold_head ok)) ok)

theorem dest_cexp_sound (h : compute_thy_ok thy) : ∀ (k : Nat) (tm : term), sizeOf tm = k → ∀ cv,
    dest_cexp tm = some cv → term_ok (sigof thy) tm → proves (thy,[]) (cexp2term cv === tm) := by
  have ht := compute_thy_ok_theory_ok thy h
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro tm hk cv hd ok
    subst hk
    rw [dest_cexp] at hd
    split at hd
    · rename_i n t spine
      have e := list_dest_comb_fold _ spine
      split at hd
      · rename_i hc
        cases hd
        subst hc
        rw [← e] at ok ⊢
        rw [cexp2term]
        exact eqv_refl ht ok
      · cases hd
    · rename_i n ty args spine
      have e := list_dest_comb_fold _ spine
      have sub : ∀ x ∈ args, ∀ cv, dest_cexp x = some cv → proves (thy,[]) (cexp2term cv === x) := by
        intro x hx cv hcv
        exact ih _ (compute_eval.Aux.arg_lt spine hx) x rfl cv hcv (fold_args (e.symm ▸ ok) x hx)
      split at hd
      · rename_i hc
        split at hd
        · rename_i s t body arg hsp
          split at hd
          · rename_i hct
            subst hct
            cases hx : dest_cexp arg with
            | none => rw [hx] at hd; cases hd
            | some p =>
              cases hb : dest_cexp body with
              | none => rw [hx,hb] at hd; cases hd
              | some q =>
                rw [hx,hb] at hd
                cases hd
                rw [hc] at e
                rw [← e] at ok ⊢
                have hs := compute_eval.Aux.arg_lt hsp (x := .Abs (holSyntax.Var s Cexp) body) (by simp)
                simp only [term.Abs.sizeOf_spec] at hs
                have oa : term_ok (sigof thy) (.Abs (holSyntax.Var s Cexp) body) := ok.1.2.1
                have ob : term_ok (sigof thy) body := by
                  obtain ⟨_,_,_,_,o⟩ := (term_ok.eq_4 ..).mp oa; exact o
                have hty : type_ok (thy_tysof thy) Cexp :=
                  (compute_thy_ok_terms_ok thy h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                have eb := ih _ (by omega) body rfl q hb ob
                have eab := proves.ABS (x := s) (h := []) (fun hf => hf) hty (eqv_sym eb)
                rw [cexp2term]
                exact eqv_sym (eqv_two eab (eqv_sym (sub arg (by simp) p hx)) ok)
          · cases hd
        · cases hd
      · have hm : List.map (fun a : {x // x ∈ args} => dest_cexp a.val) args.attach = args.map dest_cexp :=
          List.attach_map_val
        rw [hm] at hd
        generalize hvs : args.map dest_cexp = vs at hd
        rw [← e] at ok ⊢
        split at hd
        · rename_i r
          obtain ⟨a,rfl,ha⟩ : ∃ a, args = [a] ∧ dest_cexp a = r := by
            rcases args with _ | ⟨a, _ | ⟨b,args⟩⟩ <;> simp at hvs
            exact ⟨a,rfl,hvs⟩
          split at hd
          · rename_i hc
            change (dest_numeral_opt a).bind (fun n => some (compute_syntax.Num n)) = some cv at hd
            cases hn : dest_numeral_opt a with
            | none => rw [hn] at hd; cases hd
            | some m =>
              rw [hn] at hd
              cases hd
              rw [hc]
              exact dest_numeral_opt_sound h hn
          · split at hd
            · rename_i hty
              cases r with
              | none => cases hd
              | some v =>
                have ea := eqv_sym (sub a (by simp) v ha)
                change (if Const n ty = _CEXP_FST_TM then some (Uop Fst v)
                  else if Const n ty = _CEXP_SND_TM then some (Uop Snd v)
                  else if Const n ty = _CEXP_ISPAIR_TM then some (Uop Ispair v) else some (App n [v])) = some cv at hd
                have en := eqv_sym (eqv_arg ea ok)
                split at hd
                · rename_i hc; cases hd; rw [hc] at en ⊢; rw [cexp2term]; exact en
                split at hd
                · rename_i hc; cases hd; rw [hc] at en ⊢; rw [cexp2term]; exact en
                split at hd
                · rename_i hc; cases hd; rw [hc] at en ⊢; rw [cexp2term]; exact en
                cases hd
                exact app_sound ht (cvs := [v]) (by simp [ha]) sub ok hty
            · cases hd
        · rename_i p q
          obtain ⟨a,b,rfl,ha,hb⟩ : ∃ a b, args = [a,b] ∧ dest_cexp a = some p ∧ dest_cexp b = some q := by
            rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c,args⟩⟩⟩ <;> simp at hvs
            exact ⟨a,b,rfl,hvs⟩
          have en := eqv_sym (eqv_two (eqv_sym (sub a (by simp) p ha)) (eqv_sym (sub b (by simp) q hb)) ok)
          iterate 8
            split at hd
            · rename_i hc; cases hd; rw [hc] at en ⊢; rw [cexp2term]; exact en
          split at hd
          · rename_i hty
            cases hd
            exact app_sound ht (cvs := [p,q]) (by simp [ha,hb]) sub ok hty
          · cases hd
        · rename_i p q r
          obtain ⟨a,b,c,rfl,ha,hb,hc⟩ : ∃ a b c, args = [a,b,c] ∧ dest_cexp a = some p ∧ dest_cexp b = some q ∧
              dest_cexp c = some r := by
            rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,args⟩⟩⟩⟩ <;> simp at hvs
            exact ⟨a,b,c,rfl,hvs⟩
          have en := eqv_sym (eqv_three (eqv_sym (sub a (by simp) p ha)) (eqv_sym (sub b (by simp) q hb))
            (eqv_sym (sub c (by simp) r hc)) ok)
          split at hd
          · rename_i hc; cases hd; rw [hc] at en ⊢; rw [cexp2term]; exact en
          split at hd
          · rename_i hty
            cases hd
            exact app_sound ht (cvs := [p,q,r]) (by simp [ha,hb,hc]) sub ok hty
          · cases hd
        · change (mapOption id vs).bind (fun cvs => if ty = app_type cvs.length then some (App n cvs) else none) =
            some cv at hd
          cases hw : mapOption id vs with
          | none => rw [hw] at hd; cases hd
          | some cvs =>
            rw [hw] at hd
            change (if ty = app_type cvs.length then some (App n cvs) else none) = some cv at hd
            split at hd
            · rename_i hty
              cases hd
              exact app_sound ht (hvs.trans (mapOption_id _ _ hw)) sub ok hty
            · cases hd
    · cases hd

end Aux.M15PartE
