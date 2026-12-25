import CakeML.Aux.M15PartC.Patterns
import CakeML.Candle.Overloading.Syntax.HolSyntax

noncomputable section
namespace Aux.M15PartC
open Classical HOL mlstring overloading_holSyntax

theorem row_equation {γ : Type} (rhs : type × term × term → γ) (tm : term) :
    PMATCH_ROW (fun (t,l,r) => Comb (Comb (Const (mlit "=") t) l) r)
      (fun _ => True) rhs tm =
    match tm with
    | Comb (Comb (Const n t) l) r =>
      if n = mlit "=" then some (rhs (t,l,r)) else none
    | _ => none := by
  cases tm with
  | Comb f r =>
    cases f with
    | Comb g l =>
      cases g with
      | Const n t =>
        by_cases hn : n = mlit "="
        · subst n
          simp only [ite_true]
          apply row_eq
          intro v
          rcases v with ⟨t',l',r'⟩
          simp [and_assoc]
        · simp only [if_neg hn]
          apply row_none
          simp [Ne.symm hn]
      | _ => apply row_none; simp
    | _ => apply row_none; simp
  | _ => apply row_none; simp

theorem row_fun {γ : Type} (rhs : type × type → γ) (ty : type) :
    PMATCH_ROW (fun (a,b) => Fun a b) (fun _ => True) rhs ty =
      match ty with
      | Tyapp n [a,b] => if n = mlit "fun" then some (rhs (a,b)) else none
      | _ => none := by
  cases ty with
  | Tyvar n => apply row_none; simp [Fun]
  | Tyapp n ts =>
    cases ts with
    | nil => apply row_none; simp [Fun]
    | cons a ts =>
      cases ts with
      | nil => apply row_none; simp [Fun]
      | cons b ts =>
        cases ts with
        | cons c ts => apply row_none; simp [Fun]
        | nil =>
          by_cases hn : n = mlit "fun"
          · subst n
            simp only [ite_true]
            apply row_eq
            intro v
            rcases v with ⟨a',b'⟩
            simp [Fun]
          · simp only [if_neg hn]
            apply row_none
            simp [Fun, Ne.symm hn]

theorem row_two_equations {γ : Type} (rhs : type × term × term × type × term × term → γ)
    (tm1 tm2 : term) :
    PMATCH_ROW (fun (t,l,r,u,a,b) =>
      (Comb (Comb (Const (mlit "=") t) l) r, Comb (Comb (Const (mlit "=") u) a) b))
      (fun _ => True) rhs (tm1,tm2) =
    match tm1,tm2 with
    | Comb (Comb (Const n t) l) r, Comb (Comb (Const m u) a) b =>
      if n = mlit "=" ∧ m = mlit "=" then some (rhs (t,l,r,u,a,b)) else none
    | _,_ => none := by
  cases tm1 with
  | Comb f r =>
    cases f with
    | Comb g l =>
      cases g with
      | Const n t =>
        cases tm2 with
        | Comb f b =>
          cases f with
          | Comb g a =>
            cases g with
            | Const m u =>
              by_cases hn : n = mlit "=" ∧ m = mlit "="
              · rcases hn with ⟨rfl,rfl⟩
                simp only [ite_true, true_and]
                apply row_eq
                intro v
                rcases v with ⟨t',l',r',u',a',b'⟩
                simp [and_assoc]
              · simp only [if_neg hn]
                apply row_none
                rintro ⟨v,hv⟩
                simp only [Prod.mk.injEq, term.Comb.injEq, term.Const.injEq] at hv
                exact hn ⟨hv.1.1.1.1.symm,hv.2.1.1.1.symm⟩
            | _ => apply row_none; simp
          | _ => apply row_none; simp
        | _ => apply row_none; simp
      | _ => apply row_none; simp
    | _ => apply row_none; simp
  | _ => apply row_none; simp

end Aux.M15PartC
