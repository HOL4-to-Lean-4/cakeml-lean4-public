/-
  Auxiliary (part B of the saved certificates): certificate of `balance_black`, one pattern row at a time.
-/
import CakeML.Aux.MCUPartB.PmatchDemo

noncomputable section
open Classical
namespace Aux.MCUPartB
open HOL mlstring «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And
open Aux.M7PartE ml_pmatch_demo
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

section
variable {c : «namespace» mlstring mlstring (Nat × stamp)} {bs b : List (ast.varN × v)}

theorem finePair {p q : ast.pat} {x y : v} (h : fine (pm c p x bs) = true)
    (g : ∀ b, fine (pm c q y b) = true) : fine (pm c (ast.Pcon none [p, q]) (Conv none [x, y]) bs) = true := by
  show fine (pmL c [p, q] [x, y] bs) = true
  have one : ∀ b, fine (pmL c [q] [y] b) = true := by
    intro b
    have := g b
    rw [pmL]
    cases e : pm c q y b with
    | err => rw [e] at this; cases this
    | no => rfl
    | ok b => rfl
  rw [pmL]
  cases e : pm c p x bs with
  | err => rw [e] at h; cases h
  | no =>
    have := one bs
    cases e2 : pmL c [q] [y] bs with
    | err => rw [e2] at this; cases this
    | no => simp only [e2]; rfl
    | ok b => simp only [e2]; rfl
  | ok b => exact one b

theorem pickNo {w : v} {p : ast.pat} {e : ast.exp} {ps : List (ast.pat × ast.exp)}
    (hn : nodup (ast.pat_bindings p) = true) (h : pm c p w [] = .no) : pick c w ((p, e) :: ps) = pick c w ps := by
  rw [pick, hn, h]; rfl

theorem pickOk {w : v} {p : ast.pat} {e : ast.exp} {ps : List (ast.pat × ast.exp)}
    (hn : nodup (ast.pat_bindings p) = true) (h : pm c p w [] = .ok b) (g : allFine c w ps = true) :
    pick c w ((p, e) :: ps) = some (b, e) := by
  rw [pick, hn, h, cond_true]; dsimp only; rw [g]; rfl

theorem allFineCons {w : v} {p : ast.pat} {e : ast.exp} {ps : List (ast.pat × ast.exp)}
    (h : fine (pm c p w []) = true) (g : allFine c w ps = true) : allFine c w ((p, e) :: ps) = true := by
  rw [allFine, h, g]; rfl
end

abbrev treeC : «namespace» mlstring mlstring (Nat × stamp) := (merge_env ml_pmatch_demo_env_1 init_env).c

abbrev pRed (p q r : ast.pat) : ast.pat := ast.Pcon (some (Short (mlit "Red"))) [p, q, r]
abbrev redV (x y z : v) : v := Conv (some (TypeStamp (mlit "Red") 3 1)) [x, y, z]

section
variable {α : Type} {a : α → v → Prop} {t : tree α} {u : v}

/-- the pattern `Red (Red _ _ _) _ _` -/
theorem patL (h : ML_PMATCH_DEMO_TREE_TYPE a t u) :
    (∃ l x m y r w1 w2 w3 w4 w5, t = .Red (.Red l x m) y r ∧ u = redV (redV w1 w2 w3) w4 w5 ∧
      ML_PMATCH_DEMO_TREE_TYPE a l w1 ∧ a x w2 ∧ ML_PMATCH_DEMO_TREE_TYPE a m w3 ∧ a y w4 ∧
      ML_PMATCH_DEMO_TREE_TYPE a r w5) ∨
    ((∀ l x m y r, t ≠ .Red (.Red l x m) y r) ∧ ∀ n1 n2 n3 n4 n5 bs,
      pm treeC (pRed (pRed (.Pvar n1) (.Pvar n2) (.Pvar n3)) (.Pvar n4) (.Pvar n5)) u bs = .no) := by
  rcases t with _ | ⟨l, y, r⟩ | ⟨l, y, r⟩
  · obtain rfl := h
    exact Or.inr ⟨by simp, fun _ _ _ _ _ _ => rfl⟩
  · obtain ⟨w0, w4, w5, rfl, h0, h4, h5⟩ := h
    rcases l with _ | ⟨l, x, m⟩ | ⟨l, x, m⟩
    · obtain rfl := h0
      exact Or.inr ⟨by simp, fun _ _ _ _ _ _ => rfl⟩
    · obtain ⟨w1, w2, w3, rfl, h1, h2, h3⟩ := h0
      exact Or.inl ⟨l, x, m, y, r, w1, w2, w3, w4, w5, rfl, rfl, h1, h2, h3, h4, h5⟩
    · obtain ⟨w1, w2, w3, rfl, h1, h2, h3⟩ := h0
      exact Or.inr ⟨by simp, fun _ _ _ _ _ _ => rfl⟩
  · obtain ⟨w1, w2, w3, rfl, h1, h2, h3⟩ := h
    exact Or.inr ⟨by simp, fun _ _ _ _ _ _ => rfl⟩

/-- the pattern `Red _ _ (Red _ _ _)` -/
theorem patR (h : ML_PMATCH_DEMO_TREE_TYPE a t u) :
    (∃ l x m y r w1 w2 w3 w4 w5, t = .Red l x (.Red m y r) ∧ u = redV w1 w2 (redV w3 w4 w5) ∧
      ML_PMATCH_DEMO_TREE_TYPE a l w1 ∧ a x w2 ∧ ML_PMATCH_DEMO_TREE_TYPE a m w3 ∧ a y w4 ∧
      ML_PMATCH_DEMO_TREE_TYPE a r w5) ∨
    ((∀ l x m y r, t ≠ .Red l x (.Red m y r)) ∧ ∀ n1 n2 n3 n4 n5 bs,
      pm treeC (pRed (.Pvar n1) (.Pvar n2) (pRed (.Pvar n3) (.Pvar n4) (.Pvar n5))) u bs = .no) := by
  rcases t with _ | ⟨l, x, r⟩ | ⟨l, x, r⟩
  · obtain rfl := h
    exact Or.inr ⟨by simp, fun _ _ _ _ _ _ => rfl⟩
  · obtain ⟨w1, w2, w0, rfl, h1, h2, h0⟩ := h
    rcases r with _ | ⟨m, y, r⟩ | ⟨m, y, r⟩
    · obtain rfl := h0
      exact Or.inr ⟨by simp, fun _ _ _ _ _ _ => rfl⟩
    · obtain ⟨w3, w4, w5, rfl, h3, h4, h5⟩ := h0
      exact Or.inl ⟨l, x, m, y, r, w1, w2, w3, w4, w5, rfl, rfl, h1, h2, h3, h4, h5⟩
    · obtain ⟨w3, w4, w5, rfl, h3, h4, h5⟩ := h0
      exact Or.inr ⟨by simp, fun _ _ _ _ _ _ => rfl⟩
  · obtain ⟨w1, w2, w3, rfl, h1, h2, h3⟩ := h
    exact Or.inr ⟨by simp, fun _ _ _ _ _ _ => rfl⟩

theorem fineL (h : ML_PMATCH_DEMO_TREE_TYPE a t u) (n1 n2 n3 n4 n5 : mlstring) (bs) :
    fine (pm treeC (pRed (pRed (.Pvar n1) (.Pvar n2) (.Pvar n3)) (.Pvar n4) (.Pvar n5)) u bs) = true := by
  rcases patL h with ⟨l, x, m, y, r, w1, w2, w3, w4, w5, rfl, rfl, _⟩ | ⟨_, k⟩
  · rfl
  · rw [k]; rfl

theorem fineR (h : ML_PMATCH_DEMO_TREE_TYPE a t u) (n1 n2 n3 n4 n5 : mlstring) (bs) :
    fine (pm treeC (pRed (.Pvar n1) (.Pvar n2) (pRed (.Pvar n3) (.Pvar n4) (.Pvar n5))) u bs) = true := by
  rcases patR h with ⟨l, x, m, y, r, w1, w2, w3, w4, w5, rfl, rfl, _⟩ | ⟨_, k⟩
  · rfl
  · rw [k]; rfl
end

section
variable {α : Type} {a b c d l r : tree α} {x y z n : α}

theorem bal1 : balance_black (.Red (.Red a x b) y c) n d = .Red (.Black a x b) y (.Black c n d) := by
  unfold balance_black; split <;> grind

theorem bal2 (h : ∀ t1 x t2 y t3, l ≠ .Red (.Red t1 x t2) y t3) (hl : l = .Red a x (.Red b y c)) :
    balance_black l n d = .Red (.Black a x b) y (.Black c n d) := by
  unfold balance_black; split <;> grind

theorem bal3 (h : ∀ t1 x t2 y t3, l ≠ .Red (.Red t1 x t2) y t3) (h' : ∀ t1 x t2 y t3, l ≠ .Red t1 x (.Red t2 y t3)) :
    balance_black l n (.Red (.Red b y c) z d) = .Red (.Black l n b) y (.Black c z d) := by
  unfold balance_black; split <;> grind

theorem bal4 (h : ∀ t1 x t2 y t3, l ≠ .Red (.Red t1 x t2) y t3) (h' : ∀ t1 x t2 y t3, l ≠ .Red t1 x (.Red t2 y t3))
    (g : ∀ t1 x t2 y t3, r ≠ .Red (.Red t1 x t2) y t3) (hr : r = .Red b y (.Red c z d)) :
    balance_black l n r = .Red (.Black l n b) y (.Black c z d) := by
  unfold balance_black; split <;> grind

theorem bal5 (h : ∀ t1 x t2 y t3, l ≠ .Red (.Red t1 x t2) y t3) (h' : ∀ t1 x t2 y t3, l ≠ .Red t1 x (.Red t2 y t3))
    (g : ∀ t1 x t2 y t3, r ≠ .Red (.Red t1 x t2) y t3) (g' : ∀ t1 x t2 y t3, r ≠ .Red t1 x (.Red t2 y t3)) :
    balance_black l n r = .Black l n r := by
  unfold balance_black; split <;> grind
end

/-- a row whose left (right) pattern does not match -/
theorem rowNoL {c : «namespace» mlstring mlstring (Nat × stamp)} {p : ast.pat} {x y : v} {m : mlstring}
    (h : pm c p x [] = .no) : pm c (ast.Pcon none [p, .Pvar m]) (Conv none [x, y]) [] = .no := by
  show pmL c [p, .Pvar m] [x, y] [] = .no
  rw [pmL, h]; rfl

theorem rowNoR {c : «namespace» mlstring mlstring (Nat × stamp)} {p : ast.pat} {x y : v} {m : mlstring}
    (h : ∀ bs, pm c p y bs = .no) : pm c (ast.Pcon none [.Pvar m, p]) (Conv none [x, y]) [] = .no := by
  show pmL c [p] [y] [(m, x)] = .no
  rw [pmL, h]; rfl

theorem c_balance {α : Type} (a : α → v → Prop) :
    Arrow (ML_PMATCH_DEMO_TREE_TYPE a) (Arrow a (Arrow (ML_PMATCH_DEMO_TREE_TYPE a) (ML_PMATCH_DEMO_TREE_TYPE a)))
      balance_black balance_black_v := by
  refine clA fun l u1 h1 => funA fun n u2 h2 => funA fun r u3 h3 => ?_
  have f1 := fun n1 n2 n3 n4 n5 m => finePair (bs := []) (q := .Pvar m) (y := u3) (fineL h1 n1 n2 n3 n4 n5 _) (fun _ => rfl)
  have f2 := fun n1 n2 n3 n4 n5 m => finePair (bs := []) (q := .Pvar m) (y := u3) (fineR h1 n1 n2 n3 n4 n5 _) (fun _ => rfl)
  have f3 := fun n1 n2 n3 n4 n5 m => finePair (c := treeC) (bs := []) (p := .Pvar m) (x := u1) rfl (fineL h3 n1 n2 n3 n4 n5)
  have f4 := fun n1 n2 n3 n4 n5 m => finePair (c := treeC) (bs := []) (p := .Pvar m) (x := u1) rfl (fineR h3 n1 n2 n3 n4 n5)
  rcases patL h1 with ⟨t1, x, t2, y, t3, w1, w2, w3, w4, w5, rfl, rfl, k1, k2, k3, k4, k5⟩ | ⟨e1, r1⟩
  · refine matPair rfl rfl (pickOk rfl rfl (allFineCons (f2 _ _ _ _ _ _) (allFineCons (f3 _ _ _ _ _ _)
      (allFineCons (f4 _ _ _ _ _ _) rfl)))) ?_
    exact congrE (redE rfl (blackE rfl (varE rfl k1) (varE rfl k2) (varE rfl k3)) (varE rfl k4)
      (blackE rfl (varE rfl k5) (varE rfl h2) (varE rfl h3))) bal1.symm
  have q1 := fun n1 n2 n3 n4 n5 m => rowNoL (y := u3) (m := m) (r1 n1 n2 n3 n4 n5 [])
  rcases patR h1 with ⟨t1, x, t2, y, t3, w1, w2, w3, w4, w5, hl, rfl, k1, k2, k3, k4, k5⟩ | ⟨e2, r2⟩
  · refine matPair rfl rfl ((pickNo rfl (q1 _ _ _ _ _ _)).trans (pickOk rfl rfl (allFineCons (f3 _ _ _ _ _ _)
      (allFineCons (f4 _ _ _ _ _ _) rfl)))) ?_
    exact congrE (redE rfl (blackE rfl (varE rfl k1) (varE rfl k2) (varE rfl k3)) (varE rfl k4)
      (blackE rfl (varE rfl k5) (varE rfl h2) (varE rfl h3))) (bal2 e1 hl).symm
  have q2 := fun n1 n2 n3 n4 n5 m => rowNoL (y := u3) (m := m) (r2 n1 n2 n3 n4 n5 [])
  rcases patL h3 with ⟨t1, x, t2, y, t3, w1, w2, w3, w4, w5, rfl, rfl, k1, k2, k3, k4, k5⟩ | ⟨e3, r3⟩
  · refine matPair rfl rfl ((pickNo rfl (q1 _ _ _ _ _ _)).trans ((pickNo rfl (q2 _ _ _ _ _ _)).trans
      (pickOk rfl rfl (allFineCons (f4 _ _ _ _ _ _) rfl)))) ?_
    exact congrE (redE rfl (blackE rfl (varE rfl h1) (varE rfl h2) (varE rfl k1)) (varE rfl k2)
      (blackE rfl (varE rfl k3) (varE rfl k4) (varE rfl k5))) (bal3 e1 e2).symm
  have q3 := fun n1 n2 n3 n4 n5 m => rowNoR (x := u1) (m := m) (r3 n1 n2 n3 n4 n5)
  rcases patR h3 with ⟨t1, x, t2, y, t3, w1, w2, w3, w4, w5, hr, rfl, k1, k2, k3, k4, k5⟩ | ⟨e4, r4⟩
  · refine matPair rfl rfl ((pickNo rfl (q1 _ _ _ _ _ _)).trans ((pickNo rfl (q2 _ _ _ _ _ _)).trans
      ((pickNo rfl (q3 _ _ _ _ _ _)).trans (pickOk rfl rfl rfl)))) ?_
    exact congrE (redE rfl (blackE rfl (varE rfl h1) (varE rfl h2) (varE rfl k1)) (varE rfl k2)
      (blackE rfl (varE rfl k3) (varE rfl k4) (varE rfl k5))) (bal4 e1 e2 e3 hr).symm
  have q4 := fun n1 n2 n3 n4 n5 m => rowNoR (x := u1) (m := m) (r4 n1 n2 n3 n4 n5)
  refine matPair rfl rfl ((pickNo rfl (q1 _ _ _ _ _ _)).trans ((pickNo rfl (q2 _ _ _ _ _ _)).trans
    ((pickNo rfl (q3 _ _ _ _ _ _)).trans ((pickNo rfl (q4 _ _ _ _ _ _)).trans rfl)))) ?_
  exact congrE (blackE rfl (varE rfl h1) (varE rfl h2) (varE rfl h3)) (bal5 e1 e2 e3 e4).symm

end Aux.MCUPartB
