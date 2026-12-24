import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Compiler.Backend.FlatToClos

namespace Aux.M9PartC
open HOL Classical

theorem quot_rem {x y : Int} :
    y ≠ 0 →
    int_quot x y =
      (if int_mod x y ≠ 0 ∧ (if x < 0 then 0 ≤ y else y < 0) then int_div x y + 1
       else int_div x y) ∧
    int_rem x y =
      (if int_mod x y ≠ 0 ∧ (if x < 0 then 0 ≤ y else y < 0) then int_mod x y - y
       else int_mod x y) := by
  intro hy
  simp only [int_quot,int_rem,int_div,int_mod,if_neg hy,Int.tdiv_eq_fdiv,Int.tmod_eq_fmod,
    ne_eq, ← Int.dvd_iff_fmod_eq_zero]
  have hs : y.sign = if y < 0 then -1 else 1 := by
    split
    · exact Int.sign_eq_neg_one_of_neg (by assumption)
    · exact Int.sign_eq_one_of_pos (by omega)
  rw [hs]
  by_cases h : y ∣ x <;> simp only [h,not_true_eq_false,not_false_eq_true,if_true,if_false, false_and,true_and] <;> (repeat' split) <;> omega

open closLang backend_common flat_to_clos

theorem shift8 (sh : ast.shift) (i : Int) (hi : 0 ≤ i ∧ i < 256) (vs : List closSem.v) :
    closSem.do_word_app (.WordShift .W8 sh (Num i)) vs =
    closSem.do_word_app (.WordShiftVar .W8 sh) (vs ++ [.Number i]) := by
  rcases vs with _ | ⟨x, _ | ⟨y,ys⟩⟩
  · rfl
  · cases x <;> try rfl
    rename_i j
    have he : (Num i : Int) = i := by
      have h : ∃ n : Nat, if 0 ≤ i then i = (n : Int) else i = -(n : Int) :=
        ⟨i.toNat,by simp [hi.1]; omega⟩
      have h' := Classical.epsilon_spec h
      change (if 0 ≤ i then i = (Num i : Int) else i = -(Num i : Int)) at h'
      rw [if_pos hi.1] at h'; exact h'.symm
    let c : word8 := n2w (Num i)
    have hc : w2n c = Num i := by
      change (BitVec.ofNat (dimindex (Fin 8)) (Num i)).toNat = Num i
      rw [BitVec.toNat_ofNat,Aux.dimindex_8,Nat.mod_eq_of_lt (by omega)]
    by_cases hj : ∃ w : word8, j = (w2n w : Int)
    · obtain ⟨w,rfl⟩ := hj
      have hr := closSem.do_word_app_WordShiftVar8 (sh := sh) (w := w) (n := c)
      rw [hc,he] at hr
      rw [List.singleton_append,hr,closSem.do_word_app,option_some]
      have hex : ∃ a : word8, (w2n w : Int) = w2n a := ⟨w,rfl⟩
      rw [dif_pos hex]
      have h := Classical.epsilon_spec hex
      have hw : w = Classical.epsilon (fun a : word8 => (w2n w : Int) = w2n a) :=
        BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp h)
      simp only [← hw]
    · have hn : ¬∃ p : word8 × word8, j = (w2n p.1 : Int) ∧ i = (w2n p.2 : Int) :=
        fun ⟨p,h,_⟩ => hj ⟨p.1,h⟩
      simp only [List.singleton_append,closSem.do_word_app,option_some,dif_neg hj,dif_neg hn]
  · cases x <;> first | rfl | (cases y <;> cases ys <;> rfl)

theorem shift64 (sh : ast.shift) (n : word64) (vs : List closSem.v) :
    closSem.do_word_app (.WordShift .W64 sh (w2n n)) vs =
    closSem.do_word_app (.WordShiftVar .W64 sh) (vs ++ [.Word64 n]) := by
  rcases vs with _ | ⟨x, _ | ⟨y,ys⟩⟩
  · rfl
  · cases x <;> rfl
  · cases x <;> first | rfl | (cases y <;> cases ys <;> rfl)

theorem eval_shift_aux {κ φ : Type} {tra : tra} {x c : exp}
    {env : List closSem.v} {s : closSem.state κ φ} {a b : word_op} {v : closSem.v}
    (hc : closSem.evaluate ([c],env,s) = (.Rval [v],s))
    (hop : ∀ vs, closSem.do_word_app a vs = closSem.do_word_app b (vs ++ [v])) :
    closSem.evaluate ([Op tra (WordOp a) [x]],env,s) =
    closSem.evaluate ([Op tra (WordOp b) [c,x]],env,s) := by
  obtain ⟨_,ec,_,_,_,_,_,eo,_⟩ := closSem.evaluate_def (κ := κ) (φ := φ)
  rw [eo,eo,ec,hc]
  simp only [HD]
  cases h : closSem.evaluate ([x],env,s) with
  | mk r t =>
    cases r with
    | Rerr => rfl
    | Rval vs => simp [REVERSE,closSem.do_app,hop]

end Aux.M9PartC
