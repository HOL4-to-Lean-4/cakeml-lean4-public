import CakeML.Prelude.M23Library
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace result_monad
open HOL
open mlstring (concat implode mlstring strcat)

/- HOL4: (∀x f. monad_bind (INR x) f = f x) ∧ ∀y f. monad_bind (INL y) f = INL y -/
def bind {α β γ : Type} : α ⊕ γ → (γ → α ⊕ β) → α ⊕ β
  | Sum.inr x, f => f x
  | Sum.inl y, f => Sum.inl y

/- HOL4: (∀f. result_mmap f [] = INR []) ∧
  ∀f h0 t0. result_mmap f (h0::t0) = do h <- f h0; t <- result_mmap f t0; INR (h::t) od -/
def result_mmap {α β : Type} : (β → mlstring ⊕ α) → List β → mlstring ⊕ List α
  | f, [] => Sum.inr []
  | f, h0 :: t0 => bind (f h0) fun h => bind (result_mmap f t0) fun t => Sum.inr (h :: t)

/- HOL4: (∀f. result_mmap2 f [] [] = INR []) ∧
  (∀t1 t0 h1 h0 f. result_mmap2 f (h0::t0) (h1::t1) = do h <- f h0 h1; t <- result_mmap2 f t0 t1; INR (h::t) od) ∧
  (∀v11 v10 v0. result_mmap2 v0 [] (v10::v11) = INL «result_mmap2: Lists of different size») ∧
  ∀v7 v6 v0. result_mmap2 v0 (v6::v7) [] = INL «result_mmap2: Lists of different size» -/
def result_mmap2 {α β γ : Type} : (β → γ → mlstring ⊕ α) → List β → List γ → mlstring ⊕ List α
  | f, [], [] => Sum.inr []
  | f, h0 :: t0, h1 :: t1 => bind (f h0 h1) fun h => bind (result_mmap2 f t0 t1) fun t => Sum.inr (h :: t)
  | v0, [], v10 :: v11 => Sum.inl (implode (lit "result_mmap2: Lists of different size"))
  | v0, v6 :: v7, [] => Sum.inl (implode (lit "result_mmap2: Lists of different size"))

/- HOL4: ∀s r. prefix_error s r = case r of INL e => INL (s ^ e) | INR v3 => INR v3 -/
def prefix_error {α : Type} (s : mlstring) (r : mlstring ⊕ α) : mlstring ⊕ α :=
  match r with
  | .inl e => Sum.inl (strcat s e)
  | .inr v3 => Sum.inr v3

/- HOL4: ∀cur next. extend_path cur next = concat [cur; next; «:»] -/
def extend_path (cur : mlstring) (next : mlstring) : mlstring := concat [cur, next, implode (lit ":")]

end result_monad
