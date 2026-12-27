import CakeML.Semantics.Ast

namespace Aux.M16PartI
open ast
open mlstring (mlstring)

theorem astInd (P : exp → Prop) (Q : List exp → Prop)
    (R : List (pat × exp) → Prop) (S : List (mlstring × mlstring × exp) → Prop)
    (hRaise : ∀ e, P e → P (Raise e))
    (hHandle : ∀ e xs, P e → R xs → P (Handle e xs))
    (hLit : ∀ l, P (Lit l))
    (hCon : ∀ c xs, Q xs → P (Con c xs))
    (hIdent : ∀ x, P (Ident x))
    (hFun : ∀ x e, P e → P (Fun x e))
    (hApp : ∀ op xs, Q xs → P (App op xs))
    (hLog : ∀ op e f, P e → P f → P (Log op e f))
    (hIf : ∀ e f g, P e → P f → P g → P (If e f g))
    (hMat : ∀ e xs, P e → R xs → P (Mat e xs))
    (hLet : ∀ x e f, P e → P f → P (Let x e f))
    (hLetrec : ∀ xs e, S xs → P e → P (Letrec xs e))
    (hTannot : ∀ e a, P e → P (Tannot e a))
    (hLannot : ∀ e a, P e → P (Lannot e a))
    (hOpen : ∀ path e, P e → P (Open path e))
    (hAssert : ∀ e a, P e → P (Assert e a))
    (hnil : Q []) (hcons : ∀ e es, P e → Q es → Q (e :: es))
    (hnil2 : R []) (hcons2 : ∀ v e es, P e → R es → R ((v,e) :: es))
    (hnil3 : S []) (hcons3 : ∀ v x e es, P e → S es → S ((v,x,e) :: es)) :
    (∀ e, P e) ∧ (∀ es, Q es) ∧ (∀ es, R es) ∧ ∀ es, S es := by
  have aux (n : Nat) : (∀ e, sizeOf e < n → P e) ∧ (∀ es, sizeOf es < n → Q es) ∧
      (∀ es, sizeOf es < n → R es) ∧ ∀ es, sizeOf es < n → S es := by
    induction n with
    | zero => exact ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h),
                     fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ n ih =>
      obtain ⟨p,q,r,s⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e he
        cases e
        all_goals
          first | apply hRaise | apply hHandle | apply hLit | apply hCon | apply hIdent | apply hFun
                | apply hApp | apply hLog | apply hIf | apply hMat | apply hLet | apply hLetrec
                | apply hTannot | apply hLannot | apply hOpen | apply hAssert
        all_goals first | apply p | apply q | apply r | apply s
        all_goals simp at he; omega
      · rintro (_ | ⟨e,es⟩) h
        · exact hnil
        · simp at h
          exact hcons _ _ (p _ (by omega)) (q _ (by omega))
      · rintro (_ | ⟨⟨v,e⟩,es⟩) h
        · exact hnil2
        · simp at h
          exact hcons2 _ _ _ (p _ (by omega)) (r _ (by omega))
      · rintro (_ | ⟨⟨v,x,e⟩,es⟩) h
        · exact hnil3
        · simp at h
          exact hcons3 _ _ _ _ (p _ (by omega)) (s _ (by omega))
  exact ⟨fun e => (aux _).1 e (Nat.lt_succ_self _), fun es => (aux _).2.1 es (Nat.lt_succ_self _),
    fun es => (aux _).2.2.1 es (Nat.lt_succ_self _), fun es => (aux _).2.2.2 es (Nat.lt_succ_self _)⟩

end Aux.M16PartI
