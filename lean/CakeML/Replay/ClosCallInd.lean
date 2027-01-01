import CakeML.Compiler.Backend.ClosCall
/-! The induction rule that HOL4 derives from its definition of `clos_call$calls`. HOL4's `calls` is one function on lists of expressions; the
library's goes through `calls_sing`, so Lean's own induction rule has another form. Every recursive call is on smaller expressions, and that is
all the proof needs: the conditions in the hypotheses aren't used. The replayed proofs of `from_closProg` start from this rule. -/

namespace Aux.ClosCallInd

theorem size_map_snd (l : List (Nat × closLang.exp)) : sizeOf (HOL.MAP Prod.snd l) ≤ sizeOf l := by
  induction l with
  | nil => simp [HOL.MAP]
  | cons a l ih => obtain ⟨n, e⟩ := a; simp only [HOL.MAP, List.map, List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at ih ⊢; omega

theorem calls_ind : ∀ (x : List closLang.exp → HOL.spt Unit × List (Nat × Nat × closLang.exp) → Prop),
    ((∀ (x_1 : HOL.spt Unit × List (Nat × Nat × closLang.exp)), x [] x_1) ∧
        (∀ (x_1 x_2 : closLang.exp) (x_3 : List closLang.exp) (x_4 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
            (∀ (x_5 : List closLang.exp) (x_6 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                  (x_5, x_6) = clos_call.calls [x_1] x_4 → x (x_2 :: x_3) x_6) ∧
                x [x_1] x_4 →
              x (x_1 :: x_2 :: x_3) x_4) ∧
          (∀ (x_1 : backend_common.tra) (x_2 : Nat) (x_3 : HOL.spt Unit × List (Nat × Nat × closLang.exp)), x [closLang.exp.Var x_1 x_2] x_3) ∧
            (∀ (x_1 : backend_common.tra) (x_2 x_3 x_4 : closLang.exp) (x_5 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                (∀ (x_6 : List closLang.exp) (x_7 : HOL.spt Unit × List (Nat × Nat × closLang.exp)) (x_8 : List closLang.exp)
                      (x_9 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                      (x_6, x_7) = clos_call.calls [x_2] x_5 ∧ (x_8, x_9) = clos_call.calls [x_3] x_7 → x [x_4] x_9) ∧
                    (∀ (x_6 : List closLang.exp) (x_7 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                        (x_6, x_7) = clos_call.calls [x_2] x_5 → x [x_3] x_7) ∧
                      x [x_2] x_5 →
                  x [closLang.exp.If x_1 x_2 x_3 x_4] x_5) ∧
              (∀ (x_1 : backend_common.tra) (x_2 : List closLang.exp) (x_3 : closLang.exp) (x_4 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                  (∀ (x_5 : List closLang.exp) (x_6 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                        (x_5, x_6) = clos_call.calls x_2 x_4 → x [x_3] x_6) ∧
                      x x_2 x_4 →
                    x [closLang.exp.Let x_1 x_2 x_3] x_4) ∧
                (∀ (x_1 : backend_common.tra) (x_2 : closLang.exp) (x_3 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                    x [x_2] x_3 → x [closLang.exp.Raise x_1 x_2] x_3) ∧
                  (∀ (x_1 : backend_common.tra) (x_2 : closLang.exp) (x_3 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                      x [x_2] x_3 → x [closLang.exp.Tick x_1 x_2] x_3) ∧
                    (∀ (x_1 : backend_common.tra) (x_2 x_3 : closLang.exp) (x_4 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                        (∀ (x_5 : List closLang.exp) (x_6 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                              (x_5, x_6) = clos_call.calls [x_2] x_4 → x [x_3] x_6) ∧
                            x [x_2] x_4 →
                          x [closLang.exp.Handle x_1 x_2 x_3] x_4) ∧
                      (∀ (x_1 : backend_common.tra) (x_2 x_3 : Nat) (x_4 : List closLang.exp) (x_5 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                          x x_4 x_5 → x [closLang.exp.Call x_1 x_2 x_3 x_4] x_5) ∧
                        (∀ (x_1 : backend_common.tra) (x_2 : closLang.op) (x_3 : List closLang.exp)
                            (x_4 : HOL.spt Unit × List (Nat × Nat × closLang.exp)), x x_3 x_4 → x [closLang.exp.Op x_1 x_2 x_3] x_4) ∧
                          (∀ (x_1 : backend_common.tra) (x_2 : Option Nat) (x_3 : closLang.exp) (x_4 : List closLang.exp)
                              (x_5 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                              (∀ (x_6 : List closLang.exp) (x_7 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                                    (x_6, x_7) = clos_call.calls x_4 x_5 → x [x_3] x_7) ∧
                                  x x_4 x_5 →
                                x [closLang.exp.App x_1 x_2 x_3 x_4] x_5) ∧
                            (∀ (x_1 : mlstring.mlstring) (x_2 : Option Nat) (x_3 : Option (List Nat)) (x_4 : Nat) (x_5 : closLang.exp)
                                (x_6 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                                ((∀ (x_7 : Nat) (x_8 : HOL.spt Unit × List (Nat × Nat × closLang.exp)) (x_9 : List closLang.exp)
                                      (x_10 x_11 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                                      (x_7 = HOL.option_CASE x_2 0 fun (x : Nat) => x) ∧
                                          x_8 = clos_call.insert_each x_7 1 x_6 ∧
                                            (x_9, x_10) = clos_call.calls [x_5] x_8 ∧
                                              x_11 = (x_10.fst, (x_7 + 1, x_4, HOL.HD x_9) :: x_10.snd) ∧
                                                ¬clos_call.closed (closLang.exp.Fn x_1 x_2 x_3 x_4 (HOL.HD x_9)) →
                                        x [x_5] x_6) ∧
                                    ∀ (x_7 : Nat) (x_8 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                                      (x_7 = HOL.option_CASE x_2 0 fun (x : Nat) => x) ∧ x_8 = clos_call.insert_each x_7 1 x_6 → x [x_5] x_8) →
                                  x [closLang.exp.Fn x_1 x_2 x_3 x_4 x_5] x_6) ∧
                              ∀ (x_1 : List mlstring.mlstring) (x_2 : Option Nat) (x_3 : Option (List Nat)) (x_4 : List (Nat × closLang.exp))
                                (x_5 : closLang.exp) (x_6 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                                ((∀ (x_7 : Nat) (x_8 : HOL.spt Unit × List (Nat × Nat × closLang.exp)) (x_9 : List closLang.exp)
                                      (x_10 : HOL.spt Unit × List (Nat × Nat × closLang.exp)) (x_11 : List closLang.exp)
                                      (x_12 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                                      (x_7 = HOL.option_CASE x_2 0 fun (x : Nat) => x) ∧
                                          x_8 = clos_call.insert_each x_7 (HOL.LENGTH x_4) x_6 ∧
                                            (x_9, x_10) = clos_call.calls (HOL.MAP Prod.snd x_4) x_8 ∧
                                              ¬HOL.LIST_REL
                                                    (HOL.UNCURRY fun (n : Nat) (_0 p : closLang.exp) =>
                                                      clos_call.closed (closLang.exp.Fn (mlstring.mlstring.implode []) Option.none Option.none n p))
                                                    x_4 x_9 ∧
                                                (x_11, x_12) = clos_call.calls (HOL.MAP Prod.snd x_4) x_6 →
                                        x [x_5] x_12) ∧
                                    (∀ (x_7 : Nat) (x_8 : HOL.spt Unit × List (Nat × Nat × closLang.exp)) (x_9 : List closLang.exp)
                                        (x_10 x_11 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                                        (x_7 = HOL.option_CASE x_2 0 fun (x : Nat) => x) ∧
                                            x_8 = clos_call.insert_each x_7 (HOL.LENGTH x_4) x_6 ∧
                                              (x_9, x_10) = clos_call.calls (HOL.MAP Prod.snd x_4) x_8 ∧
                                                HOL.LIST_REL
                                                    (HOL.UNCURRY fun (n : Nat) (_0 p : closLang.exp) =>
                                                      clos_call.closed (closLang.exp.Fn (mlstring.mlstring.implode []) Option.none Option.none n p))
                                                    x_4 x_9 ∧
                                                  x_11 = clos_call.code_list x_7 (HOL.ZIP (HOL.MAP Prod.fst x_4, x_9)) x_10 →
                                          x [x_5] x_11) ∧
                                      (∀ (x_7 : Nat) (x_8 : HOL.spt Unit × List (Nat × Nat × closLang.exp)) (x_9 : List closLang.exp)
                                          (x_10 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                                          (x_7 = HOL.option_CASE x_2 0 fun (x : Nat) => x) ∧
                                              x_8 = clos_call.insert_each x_7 (HOL.LENGTH x_4) x_6 ∧
                                                (x_9, x_10) = clos_call.calls (HOL.MAP Prod.snd x_4) x_8 ∧
                                                  ¬HOL.LIST_REL
                                                      (HOL.UNCURRY fun (n : Nat) (_0 p : closLang.exp) =>
                                                        clos_call.closed (closLang.exp.Fn (mlstring.mlstring.implode []) Option.none Option.none n p))
                                                      x_4 x_9 →
                                            x (HOL.MAP Prod.snd x_4) x_6) ∧
                                        ∀ (x_7 : Nat) (x_8 : HOL.spt Unit × List (Nat × Nat × closLang.exp)),
                                          (x_7 = HOL.option_CASE x_2 0 fun (x : Nat) => x) ∧ x_8 = clos_call.insert_each x_7 (HOL.LENGTH x_4) x_6 →
                                            x (HOL.MAP Prod.snd x_4) x_8) →
                                  x [closLang.exp.Letrec x_1 x_2 x_3 x_4 x_5] x_6) →
      ∀ (x_1 : List closLang.exp) (x_2 : HOL.spt Unit × List (Nat × Nat × closLang.exp)), x x_1 x_2 := by
  intro P ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  suffices H : ∀ n xs g, sizeOf xs ≤ n → P xs g from fun xs g => H _ xs g (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro xs g h; cases xs <;> simp at h
  | succ n ih =>
    intro xs g h
    match xs with
    | [] => exact h0 g
    | a :: b :: l =>
      have ha : 1 ≤ sizeOf l := by cases l <;> simp <;> omega
      simp only [List.cons.sizeOf_spec] at h
      exact h1 a b l g ⟨fun _ g' _ => ih _ g' (by simp only [List.cons.sizeOf_spec]; omega), ih _ g (by simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega)⟩
    | [e] =>
      cases e with
      | Var => exact h2 _ _ _
      | If => simp at h; exact h3 _ _ _ _ g ⟨fun _ _ _ g' _ => ih _ g' (by simp; omega), fun _ g' _ => ih _ g' (by simp; omega), ih _ g (by simp; omega)⟩
      | Let => simp at h; exact h4 _ _ _ g ⟨fun _ g' _ => ih _ g' (by simp; omega), ih _ g (by omega)⟩
      | Raise => simp at h; exact h5 _ _ g (ih _ g (by simp; omega))
      | Tick => simp at h; exact h6 _ _ g (ih _ g (by simp; omega))
      | Handle => simp at h; exact h7 _ _ _ g ⟨fun _ g' _ => ih _ g' (by simp; omega), ih _ g (by simp; omega)⟩
      | Call => simp at h; exact h8 _ _ _ _ g (ih _ g (by omega))
      | Op => simp at h; exact h9 _ _ _ g (ih _ g (by omega))
      | App => simp at h; exact h10 _ _ _ _ g ⟨fun _ g' _ => ih _ g' (by simp; omega), ih _ g (by omega)⟩
      | Fn => simp at h; exact h11 _ _ _ _ _ g ⟨fun _ _ _ _ _ _ => ih _ g (by simp; omega), fun _ g' _ => ih _ g' (by simp; omega)⟩
      | Letrec _ _ _ l e =>
        have hl := size_map_snd l
        simp at h
        exact h12 _ _ _ _ _ g ⟨fun _ _ _ _ _ g' _ => ih _ g' (by simp; omega), fun _ _ _ _ g' _ => ih _ g' (by simp; omega),
          fun _ _ _ _ _ => ih _ g (by omega), fun _ g' _ => ih _ g' (by omega)⟩

end Aux.ClosCallInd
