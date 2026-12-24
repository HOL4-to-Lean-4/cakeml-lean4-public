import CakeML.Compiler.Backend.Semantics.ClosSem

/-! Facts about `LIST_REL` used to relate the results of `closSem.do_app` on related arguments. -/

open Classical
noncomputable section
namespace Aux.M9PartB
open HOL misc closSem
open semanticPrimitives (copy_array)
variable {vr : v → v → Prop} {xs ys : List v}

theorem lrFlip {α : Type} {R : α → α → Prop} (l k : List α) :
    LIST_REL (fun x y => R y x) l k ↔ LIST_REL R k l := by
  induction l generalizing k <;> cases k <;> simp_all [LIST_REL]

theorem lr0 {l : List v} : LIST_REL vr l [] ↔ l = [] := by cases l <;> simp [LIST_REL]

theorem lr1 {l : List v} {a : v} {k : List v} :
    LIST_REL vr l (a::k) ↔ ∃ x xs, l = x::xs ∧ vr x a ∧ LIST_REL vr xs k := by
  cases l <;> simp [LIST_REL,and_assoc]

theorem lrCat {α : Type} {R : α → α → Prop} {a b c d : List α}
    (h : LIST_REL R a b) (k : LIST_REL R c d) : LIST_REL R (a++c) (b++d) := by
  induction a generalizing b <;> cases b <;> simp_all [LIST_REL]

theorem lrRepl {α : Type} {R : α → α → Prop} {a b : α} (n : Nat)
    (h : R a b) : LIST_REL R (REPLICATE n a) (REPLICATE n b) := by
  induction n <;> simp_all [LIST_REL,REPLICATE]

theorem lrUpd {α : Type} {R : α → α → Prop} {x y : α} {a b : List α}
    (n : Nat) (h : R x y) (k : LIST_REL R a b) :
    LIST_REL R (LUPDATE x n a) (LUPDATE y n b) := by
  induction a generalizing b n <;> cases b <;> cases n <;> simp_all [LIST_REL,LUPDATE]

theorem lrLen (h : LIST_REL vr xs ys) : LENGTH xs = LENGTH ys := by
  induction xs generalizing ys <;> cases ys <;> simp_all [LIST_REL,LENGTH] <;> grind only

theorem lrEl {i : Nat} (h : LIST_REL vr xs ys) (hi : i < LENGTH ys) :
    vr (EL i xs) (EL i ys) := by
  induction xs generalizing ys i <;> cases ys <;> cases i <;>
    simp_all [LIST_REL,LENGTH,EL,TL,HD]

theorem lrTake (n : Nat) (h : LIST_REL vr xs ys) : LIST_REL vr (TAKE n xs) (TAKE n ys) := by
  induction xs generalizing ys n <;> cases ys <;> cases n <;> simp_all [LIST_REL,TAKE]

theorem lrDrop (n : Nat) (h : LIST_REL vr xs ys) : LIST_REL vr (DROP n xs) (DROP n ys) := by
  induction xs generalizing ys n <;> cases ys <;> cases n <;> simp_all [LIST_REL,DROP]

theorem copyNone {a b : List v} {i n : Int} {ds : List v} (h : LIST_REL vr a b)
    (e : copy_array (b,i) n none = some ds) :
    ∃ cs, copy_array (a,i) n none = some cs ∧ LIST_REL vr cs ds := by
  unfold copy_array at e ⊢
  dsimp only at e ⊢
  rw [lrLen h]
  split at e
  · contradiction
  · rename_i hc
    cases e
    exact ⟨_,by rw [if_neg hc],lrTake _ (lrDrop _ h)⟩

theorem copySome {a b c d : List v} {i n j : Int} {ds : List v} (h : LIST_REL vr a b)
    (k : LIST_REL vr c d) (e : copy_array (b,i) n (some (d,j)) = some ds) :
    ∃ cs, copy_array (a,i) n (some (c,j)) = some cs ∧ LIST_REL vr cs ds := by
  unfold copy_array at e ⊢
  dsimp only at e ⊢
  rw [lrLen h,lrLen k]
  split at e
  · contradiction
  · rename_i hc
    split at e
    · contradiction
    · rename_i hd
      cases e
      exact ⟨_,by rw [if_neg hc,if_neg hd],
        lrCat (lrCat (lrTake _ k) (lrTake _ (lrDrop _ h))) (lrDrop _ k)⟩

end Aux.M9PartB
