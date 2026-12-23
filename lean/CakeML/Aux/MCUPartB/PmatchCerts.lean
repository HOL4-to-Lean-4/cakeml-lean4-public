/-
  Auxiliary (part B of the saved certificates): certificates of the functions of `MlPmatchDemo`.
-/
import CakeML.Aux.MCUPartB.PmatchDemo
import CakeML.Aux.MCUPartB.Curry

noncomputable section
open Classical
namespace Aux.MCUPartB
open HOL mlstring «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And
open Aux.M7PartE ml_pmatch_demo
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! steps of the matching function -/
section
variable {c : «namespace» mlstring mlstring (Nat × stamp)} {bs b : List (ast.varN × v)}

theorem pmCon {n : «namespace».id mlstring mlstring} {ps : List ast.pat} {s t : stamp} {vs : List v} {l : Nat}
    (h : getName c n = some (l, s)) (h1 : (stTy s t && Nat.beq ps.length l) = true) (h2 : stEq s t = true)
    (h3 : Nat.beq vs.length l = true) :
    pm c (ast.Pcon (some n) ps) (Conv (some t) vs) bs = pmL c ps vs bs := by
  rw [pm, h]
  dsimp only
  rw [h1, h2, h3]
  rfl

theorem pmL_ok1 {p : ast.pat} {x : v} {ps : List ast.pat} {xs : List v} (h : pm c p x bs = .ok b) :
    pmL c (p :: ps) (x :: xs) bs = pmL c ps xs b := by rw [pmL, h]

theorem pmL_no1 {p : ast.pat} {x : v} {ps : List ast.pat} {xs : List v} (h : pm c p x bs = .no)
    (g : fine (pmL c ps xs bs) = true) : pmL c (p :: ps) (x :: xs) bs = .no := by
  rw [pmL, h]
  dsimp only
  cases e : pmL c ps xs bs with
  | err => rw [e] at g; cases g
  | no => rfl
  | ok b => rfl

theorem litNo {l k : ast.lit} (h : litEq l k = some false) : pm c (ast.Plit l) (Litv k) bs = .no := by
  rw [pm, h]; rfl
end

/-! functions -/

theorem c_variant {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow b (Arrow a a) variant variant_v :=
  clA fun _ _ _ => funA fun _ _ hw => varE rfl hw

theorem c_is_var : Arrow ML_PMATCH_DEMO_TERM_TYPE BOOL is_var is_var_v := by
  refine clA fun t u hu => ?_
  cases t <;> obtain ⟨y0, y1, rfl, h0, h1⟩ := hu
  · exact matV rfl rfl trueE
  all_goals exact matV rfl rfl falseE

theorem filter_ap {α : Type} (a : α → v → Prop) (f : α → Prop) : ∀ l,
    Ap (Arrow a BOOL f) (Ap (LIST_TYPE a l) (LIST_TYPE a (FILTER f l))) filter_v := by
  intro l
  induction l with
  | nil =>
    unfold filter_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u2 = _ := h2
    exact matV rfl rfl (nilE rfl)
  | cons x l ih =>
    unfold filter_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    refine matV rfl rfl (ifT' (apE (varE rfl (arr1 h1)) (varE rfl g1)) (fun _ => ?_) (fun _ => ?_))
    · exact consE rfl (varE rfl g1) (apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl g2))
    · exact apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl g2)

theorem exists_ap {α : Type} (a : α → v → Prop) (f : α → Prop) : ∀ l,
    Ap (Arrow a BOOL f) (Ap (LIST_TYPE a l) (BOOL (EXISTS f l))) exists_v := by
  intro l
  induction l with
  | nil =>
    unfold exists_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u2 = _ := h2
    exact matV rfl rfl falseE
  | cons x l ih =>
    unfold exists_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    exact matV rfl rfl (orE (apE (varE rfl (arr1 h1)) (varE rfl g1))
      (apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl g2)))

theorem rev_assocd_ap {α β : Type} (a : α → v → Prop) (b : β → v → Prop) (hb : EqualityType b) (x : β) (d : α) :
    ∀ l, Ap (b x) (Ap (LIST_TYPE (PAIR_TYPE a b) l) (Ap (a d) (a (rev_assocd x l d)))) rev_assocd_v := by
  intro l
  induction l with
  | nil =>
    unfold rev_assocd_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    obtain rfl : u2 = _ := h2
    exact matV rfl rfl (varE rfl h3)
  | cons p l ih =>
    obtain ⟨p, q⟩ := p
    unfold rev_assocd_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    obtain ⟨w1, w2, rfl, ⟨z1, z2, rfl, e1, e2⟩, g2⟩ := h2
    exact matV rfl rfl (ifT' (eqE hb (varE rfl e2) (varE rfl h1)) (fun _ => varE rfl e1)
      (fun _ => apE (apE (apE (varE rfl ih) (varE rfl h1)) (varE rfl g2)) (varE rfl h3)))

theorem alphavars_ap {α : Type} (a : α → v → Prop) (ha : EqualityType a) (x y : α) :
    ∀ l, Ap (LIST_TYPE (PAIR_TYPE a a) l) (Ap (a x) (Ap (a y) (BOOL (alphavars l x y)))) alphavars_v := by
  intro l
  induction l with
  | nil =>
    unfold alphavars_v
    refine recE rfl rfl fun u2 h2 => funE fun u1 h1 => funE fun u3 h3 => ?_
    obtain rfl : u2 = _ := h2
    exact matV rfl rfl (eqE ha (varE rfl h1) (varE rfl h3))
  | cons p l ih =>
    obtain ⟨p, q⟩ := p
    unfold alphavars_v
    refine recE rfl rfl fun u2 h2 => funE fun u1 h1 => funE fun u3 h3 => ?_
    obtain ⟨w1, w2, rfl, ⟨z1, z2, rfl, e1, e2⟩, g2⟩ := h2
    refine matV rfl rfl (matV rfl rfl ?_)
    refine boolCongr (orE (andE (eqE ha (varE rfl e1) (varE rfl h1)) (eqE ha (varE rfl e2) (varE rfl h3)))
      (andE (andE (notE (eqE ha (varE rfl e1) (varE rfl h1))) (notE (eqE ha (varE rfl e2) (varE rfl h3))))
        (apE (apE (apE (varE rfl ih) (varE rfl g2)) (varE rfl h1)) (varE rfl h3)))) ?_
    rw [alphavars, and_assoc]

theorem vfree_in_ap (x : term) : ∀ t, Ap (ML_PMATCH_DEMO_TERM_TYPE x)
    (Ap (ML_PMATCH_DEMO_TERM_TYPE t) (BOOL (vfree_in x t))) vfree_in_v := by
  intro t
  induction t with
  | Vart s ty =>
    unfold vfree_in_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    have h2' := h2
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    exact matV rfl rfl (eqE demoTermEq (varE rfl h2') (varE rfl h1))
  | Const s ty =>
    unfold vfree_in_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    have h2' := h2
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    exact matV rfl rfl (eqE demoTermEq (varE rfl h2') (varE rfl h1))
  | Comb s t ihs iht =>
    unfold vfree_in_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    exact matV rfl rfl (orE (apE (apE (varE rfl ihs) (varE rfl h1)) (varE rfl g1))
      (apE (apE (varE rfl iht) (varE rfl h1)) (varE rfl g2)))
  | Abs s t ihs iht =>
    unfold vfree_in_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    exact matV rfl rfl (andE (notE (eqE demoTermEq (varE rfl h1) (varE rfl g1)))
      (apE (apE (varE rfl iht) (varE rfl h1)) (varE rfl g2)))

theorem c_codomain : Arrow ML_PMATCH_DEMO_TYPE_TYPE ML_PMATCH_DEMO_TYPE_TYPE codomain codomain_v := by
  refine clA fun t u hu => ?_
  have hu' := hu
  cases t with
  | Tyvar s =>
    rw [ML_PMATCH_DEMO_TYPE_TYPE] at hu
    obtain ⟨y, rfl, hy⟩ := hu
    exact matV rfl rfl (varE rfl hu')
  | Tyapp s l =>
    rw [ML_PMATCH_DEMO_TYPE_TYPE, demoTypeList] at hu
    obtain ⟨y, z, rfl, hy, hz⟩ := hu
    rcases l with _ | ⟨x1, _ | ⟨x2, l⟩⟩
    · obtain rfl : z = _ := hz
      exact matV rfl rfl (varE rfl hu')
    · obtain ⟨w1, w2, rfl, g1, g2⟩ := hz
      obtain rfl : w2 = _ := g2
      exact matV rfl rfl (varE rfl hu')
    · obtain ⟨w1, w2, rfl, g1, w3, w4, rfl, g3, g4⟩ := hz
      exact matV rfl rfl (varE rfl g3)

theorem varPat {e : ml_pmatch_demo.exp} {z : v} (hz : ML_PMATCH_DEMO_EXP_TYPE e z) (bs : List (ast.varN × v)) :
    pm (merge_env ml_pmatch_demo_env_3 init_env).c
      (ast.Pcon (some (Short (mlit "Var"))) [ast.Plit (ast.IntLit 1)]) z bs =
      if e = .Var 1 then .ok bs else .no := by
  cases e <;> rw [ML_PMATCH_DEMO_EXP_TYPE] at hz
  case Var n =>
    obtain ⟨_, rfl, rfl⟩ := hz
    by_cases hn : n = 1
    · subst hn
      rw [if_pos rfl]; rfl
    · rw [if_neg (by simpa using hn)]
      refine (pmCon rfl rfl rfl rfl).trans (pmL_no1 (litNo ?_) rfl)
      show some (decide ((1 : Int) = ↑n)) = some false
      rw [decide_eq_false (by omega)]
  case If => obtain ⟨_, _, _, rfl, _⟩ := hz; rw [if_neg (by simp)]; rfl
  case Let => obtain ⟨_, _, rfl, _⟩ := hz; rw [if_neg (by simp)]; rfl
  case Raise => obtain ⟨_, rfl, _⟩ := hz; rw [if_neg (by simp)]; rfl
  case Handle => obtain ⟨_, _, rfl, _⟩ := hz; rw [if_neg (by simp)]; rfl
  case Tick => obtain ⟨_, rfl, _⟩ := hz; rw [if_neg (by simp)]; rfl
  case Call => obtain ⟨_, _, _, rfl, _⟩ := hz; rw [if_neg (by simp)]; rfl
  case Op => obtain ⟨_, _, rfl, _⟩ := hz; rw [if_neg (by simp)]; rfl

theorem varPatFine {e : ml_pmatch_demo.exp} {z : v} (hz : ML_PMATCH_DEMO_EXP_TYPE e z) (bs : List (ast.varN × v)) :
    fine (pmL (merge_env ml_pmatch_demo_env_3 init_env).c
      [ast.Pcon (some (Short (mlit "Var"))) [ast.Plit (ast.IntLit 1)]] [z] bs) = true := by
  by_cases he : e = .Var 1
  · rw [pmL_ok1 ((varPat hz bs).trans (if_pos he))]; rfl
  · rw [pmL_no1 ((varPat hz bs).trans (if_neg he)) rfl]; rfl

theorem dest_none {l : List ml_pmatch_demo.exp} {e : ml_pmatch_demo.exp}
    (h : ∀ a b, l = [a, b] → e ≠ .Var 1) : dest_Seq (.Let l e) = none := by
  unfold dest_Seq
  split
  · rename_i a b heq
    cases heq
    exact (h _ _ rfl rfl).elim
  · rfl

theorem c_dest_seq : Arrow ML_PMATCH_DEMO_EXP_TYPE
    (ml_pmatch_demo.OPTION_TYPE (PAIR_TYPE ML_PMATCH_DEMO_EXP_TYPE ML_PMATCH_DEMO_EXP_TYPE))
    dest_Seq dest_seq_v := by
  refine clA fun t u hu => ?_
  cases t <;> rw [ML_PMATCH_DEMO_EXP_TYPE] at hu
  case Let l e =>
    rw [demoExpList] at hu
    obtain ⟨y, z, rfl, hy, hz⟩ := hu
    rcases l with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, l⟩⟩⟩
    · obtain rfl : y = _ := hy
      rw [dest_none (by simp)]
      exact matV rfl (pick2_no rfl ((pmCon rfl rfl rfl rfl).trans (pmL_no1 rfl (varPatFine hz _)))) (con0 rfl rfl)
    · obtain ⟨w1, w2, rfl, g1, g2⟩ := hy
      obtain rfl : w2 = _ := g2
      rw [dest_none (by simp)]
      exact matV rfl (pick2_no rfl ((pmCon rfl rfl rfl rfl).trans (pmL_no1 rfl (varPatFine hz _)))) (con0 rfl rfl)
    · obtain ⟨w1, w2, rfl, g1, w3, w4, rfl, g3, g4⟩ := hy
      obtain rfl : w4 = _ := g4
      by_cases he : e = .Var 1
      · subst he
        exact matV rfl (pick2_ok rfl ((pmCon rfl rfl rfl rfl).trans ((pmL_ok1 rfl).trans
          ((pmL_ok1 ((varPat hz _).trans (if_pos rfl))).trans rfl))))
          (con1 rfl (pairE (varE rfl g1) (varE rfl g3)) fun x hx => ⟨x, rfl, hx⟩)
      · rw [dest_none (fun _ _ _ => he)]
        exact matV rfl (pick2_no rfl ((pmCon rfl rfl rfl rfl).trans ((pmL_ok1 rfl).trans
          (pmL_no1 ((varPat hz _).trans (if_neg he)) rfl)))) (con0 rfl rfl)
    · obtain ⟨w1, w2, rfl, g1, w3, w4, rfl, g3, w5, w6, rfl, g5, g6⟩ := hy
      rw [dest_none (by simp)]
      exact matV rfl (pick2_no rfl ((pmCon rfl rfl rfl rfl).trans (pmL_no1 rfl (varPatFine hz _)))) (con0 rfl rfl)
  case If => obtain ⟨_, _, _, rfl, _⟩ := hu; exact matV rfl rfl (con0 rfl rfl)
  case Var => obtain ⟨_, rfl, _⟩ := hu; exact matV rfl rfl (con0 rfl rfl)
  case Raise => obtain ⟨_, rfl, _⟩ := hu; exact matV rfl rfl (con0 rfl rfl)
  case Handle => obtain ⟨_, _, rfl, _⟩ := hu; exact matV rfl rfl (con0 rfl rfl)
  case Tick => obtain ⟨_, rfl, _⟩ := hu; exact matV rfl rfl (con0 rfl rfl)
  case Call => obtain ⟨_, _, _, rfl, _⟩ := hu; exact matV rfl rfl (con0 rfl rfl)
  case Op => obtain ⟨_, _, rfl, _⟩ := hu; exact matV rfl rfl (con0 rfl rfl)

/-! equations as terms -/

def isEqT : term → Prop
  | .Comb (.Comb (.Const n _) _) _ => n = mlit "="
  | _ => False

theorem eqPat {n1 n2 n3 : mlstring} {t : term} {u : v} (h : ML_PMATCH_DEMO_TERM_TYPE t u)
    (bs : List (ast.varN × v)) :
    (isEqT t ∧ ∃ b, pm (merge_env ml_pmatch_demo_env_6 init_env).c (ast.Pcon (some (Short (mlit "Comb")))
      [ast.Pcon (some (Short (mlit "Comb"))) [ast.Pcon (some (Short (mlit "Const")))
        [ast.Plit (ast.StrLit (mlit "=")), ast.Pvar n1], ast.Pvar n2], ast.Pvar n3]) u bs = .ok b) ∨
    (¬isEqT t ∧ pm (merge_env ml_pmatch_demo_env_6 init_env).c (ast.Pcon (some (Short (mlit "Comb")))
      [ast.Pcon (some (Short (mlit "Comb"))) [ast.Pcon (some (Short (mlit "Const")))
        [ast.Plit (ast.StrLit (mlit "=")), ast.Pvar n1], ast.Pvar n2], ast.Pvar n3]) u bs = .no) := by
  rcases t with _ | _ | ⟨t, m⟩ | _
  case Comb =>
    obtain ⟨w1, w2, rfl, h1, h2⟩ := h
    rcases t with _ | _ | ⟨t, l⟩ | _
    case Comb =>
      obtain ⟨w3, w4, rfl, h3, h4⟩ := h1
      rcases t with _ | ⟨n, ty⟩ | _ | _
      case Const =>
        obtain ⟨w5, w6, rfl, h5, h6⟩ := h3
        obtain rfl : w5 = _ := h5
        by_cases hn : n = mlit "="
        · subst hn
          exact Or.inl ⟨rfl, _, rfl⟩
        · refine Or.inr ⟨hn, (pmCon rfl rfl rfl rfl).trans (pmL_no1 ((pmCon rfl rfl rfl rfl).trans
            (pmL_no1 ((pmCon rfl rfl rfl rfl).trans (pmL_no1 (litNo ?_) rfl)) rfl)) rfl)⟩
          exact congrArg some ((eqs_false _ _).mpr fun e => hn e.symm)
      all_goals
        obtain ⟨w5, w6, rfl, h5, h6⟩ := h3
        exact Or.inr ⟨id, rfl⟩
    all_goals
      obtain ⟨w3, w4, rfl, h3, h4⟩ := h1
      exact Or.inr ⟨id, rfl⟩
  all_goals
    obtain ⟨w1, w2, rfl, h1, h2⟩ := h
    exact Or.inr ⟨id, rfl⟩

theorem TRANS_eq (s t : term) : TRANS s t = if isEqT s ∧ isEqT t then HOL.lit "yes" else HOL.lit "no" := by
  unfold TRANS
  split
  · rfl
  · rename_i h
    rw [if_neg]
    rintro ⟨h1, h2⟩
    unfold isEqT at h1 h2
    split at h1
    · split at h2
      · exact h _ _ _ _ _ _ _ _ rfl rfl
      · exact h2
    · exact h1

theorem c_trans : Arrow ML_PMATCH_DEMO_TERM_TYPE (Arrow ML_PMATCH_DEMO_TERM_TYPE (LIST_TYPE CHAR)) TRANS trans_v := by
  refine clA fun s u1 h1 => funA fun t u2 h2 => ?_
  rw [TRANS_eq]
  have pairOk : ∀ (p q : ast.pat) (x y : v) (b bs : List (ast.varN × v)) c, pm c p x bs = .ok b →
      pm c (ast.Pcon none [p, q]) (Conv none [x, y]) bs = pmL c [q] [y] b := by
    intro p q x y b bs c h
    exact pmL_ok1 h
  have pairNo : ∀ (p q : ast.pat) (x y : v) (bs : List (ast.varN × v)) c, pm c p x bs = .no →
      fine (pmL c [q] [y] bs) = true → pm c (ast.Pcon none [p, q]) (Conv none [x, y]) bs = .no := by
    intro p q x y bs c h g
    exact pmL_no1 h g
  rcases eqPat (n1 := mlit "v32") (n2 := mlit "v30") (n3 := mlit "v28") h1 [] with ⟨e1, b, k1⟩ | ⟨e1, k1⟩
  · rcases eqPat (n1 := mlit "v26") (n2 := mlit "v24") (n3 := mlit "v23") h2 b with ⟨e2, b', k2⟩ | ⟨e2, k2⟩
    · rw [if_pos ⟨e1, e2⟩]
      refine matPair rfl rfl (pick2_ok rfl ((pairOk _ _ _ _ _ _ _ k1).trans (pmL_ok1 k2))) ?_
      exact consE rfl (charE _) (consE rfl (charE _) (consE rfl (charE _) (nilE rfl)))
    · rw [if_neg (fun h => e2 h.2)]
      refine matPair rfl rfl (pick2_no rfl ((pairOk _ _ _ _ _ _ _ k1).trans (pmL_no1 k2 rfl))) ?_
      exact consE rfl (charE _) (consE rfl (charE _) (nilE rfl))
  · rw [if_neg (fun h => e1 h.1)]
    refine matPair rfl rfl (pick2_no rfl (pairNo _ _ _ _ _ _ k1 ?_)) ?_
    · rcases eqPat (n1 := mlit "v26") (n2 := mlit "v24") (n3 := mlit "v23") h2 [] with ⟨e2, b', k2⟩ | ⟨e2, k2⟩
      · exact (congrArg fine (pmL_ok1 k2)).trans rfl
      · exact (congrArg fine (pmL_no1 k2 rfl)).trans rfl
    · exact consE rfl (charE _) (consE rfl (charE _) (nilE rfl))

/-! nested lists -/

def fooV (l : List (List Nat)) (k : Nat) : Nat := match l with | [a]::[b]::_ => a+b+3+k | _ => 5

theorem c_foo {α : Type} (a : α → v → Prop) (f : α → List (List Nat)) (x : α) (k : Nat) :
    Ap (Arrow a (LIST_TYPE (LIST_TYPE NUM)) f) (Ap (a x) (Ap (NUM k) (NUM (foo f x k)))) foo_v := by
  refine clE fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
  refine matE (apE (varE rfl (arr1 h1)) (varE rfl h2)) fun w hw => ?_
  show ∃ bs d, _ ∧ ml_translator.Eval _ d (NUM (fooV (f x) k))
  generalize f x = l at hw ⊢
  rcases l with _ | ⟨_ | ⟨p, s⟩, l⟩
  · obtain rfl := hw
    exact ⟨_, _, rfl, litNum 5 (by decide)⟩
  · obtain ⟨_, _, rfl, rfl, g3⟩ := hw
    rcases l with _ | ⟨_ | ⟨q, _ | ⟨q', t⟩⟩, l⟩
    · obtain rfl := g3
      exact ⟨_, _, rfl, litNum 5 (by decide)⟩
    · obtain ⟨_, _, rfl, rfl, _⟩ := g3
      exact ⟨_, _, rfl, litNum 5 (by decide)⟩
    · obtain ⟨_, _, rfl, ⟨_, _, rfl, _, rfl⟩, _⟩ := g3
      exact ⟨_, _, rfl, litNum 5 (by decide)⟩
    · obtain ⟨_, _, rfl, ⟨_, _, rfl, _, _, _, rfl, _, _⟩, _⟩ := g3
      exact ⟨_, _, rfl, litNum 5 (by decide)⟩
  · obtain ⟨_, _, rfl, ⟨w1, w2, rfl, g1, g2⟩, g3⟩ := hw
    rcases l with _ | ⟨_ | ⟨q, t⟩, l⟩
    · obtain rfl := g3
      rcases s with _ | ⟨p', s⟩
      · obtain rfl := g2
        exact ⟨_, _, rfl, litNum 5 (by decide)⟩
      · obtain ⟨_, _, rfl, _, _⟩ := g2
        exact ⟨_, _, rfl, litNum 5 (by decide)⟩
    · obtain ⟨_, _, rfl, rfl, _⟩ := g3
      rcases s with _ | ⟨p', s⟩
      · obtain rfl := g2
        exact ⟨_, _, rfl, litNum 5 (by decide)⟩
      · obtain ⟨_, _, rfl, _, _⟩ := g2
        exact ⟨_, _, rfl, litNum 5 (by decide)⟩
    · obtain ⟨_, _, rfl, ⟨w3, w4, rfl, g4, g5⟩, g6⟩ := g3
      rcases s with _ | ⟨p', s⟩
      · obtain rfl := g2
        rcases t with _ | ⟨q', t⟩
        · obtain rfl := g5
          exact ⟨_, _, rfl, numAdd (numAdd (numAdd (varE rfl g1) (varE rfl g4)) (litNum 3 (by decide))) (varE rfl h3)⟩
        · obtain ⟨_, _, rfl, _, _⟩ := g5
          exact ⟨_, _, rfl, litNum 5 (by decide)⟩
      · obtain ⟨_, _, rfl, _, _⟩ := g2
        rcases t with _ | ⟨q', t⟩
        · obtain rfl := g5
          exact ⟨_, _, rfl, litNum 5 (by decide)⟩
        · obtain ⟨_, _, rfl, _, _⟩ := g5
          exact ⟨_, _, rfl, litNum 5 (by decide)⟩

/-! substitution -/

theorem exists_iff {α : Type} (P : α → Prop) (l : List α) : EXISTS P l ↔ ∃ x ∈ l, P x := by
  induction l with
  | nil => simp [EXISTS]
  | cons x l ih => simp [EXISTS, ih]

abbrev THETA := LIST_TYPE (PAIR_TYPE ML_PMATCH_DEMO_TERM_TYPE ML_PMATCH_DEMO_TERM_TYPE)

theorem thetaEq : EqualityType THETA :=
  cfLetAuto.EqualityType_LIST_TYPE _ (cfLetAuto.EqualityType_PAIR_TYPE _ _ demoTermEq demoTermEq)

theorem vsubst_ap : ∀ (t : term) (l : List (term × term)),
    Ap (THETA l) (Ap (ML_PMATCH_DEMO_TERM_TYPE t) (ML_PMATCH_DEMO_TERM_TYPE (vsubst_aux l t))) vsubst_aux_v := by
  intro t
  induction t with
  | Vart s ty =>
    intro l
    unfold vsubst_aux_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    have h2' := h2
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    exact matV rfl rfl (apE (apE (apE (varE rfl (rev_assocd_ap _ _ demoTermEq _ _ l)) (varE rfl h2'))
      (varE rfl h1)) (varE rfl h2'))
  | Const s ty =>
    intro l
    unfold vsubst_aux_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    have h2' := h2
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    exact matV rfl rfl (varE rfl h2')
  | Comb s t ihs iht =>
    intro l
    unfold vsubst_aux_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    refine matV rfl rfl (letE (apE (apE (varE rfl (ihs l)) (varE rfl h1)) (varE rfl g1)) fun z1 k1 =>
      letE (apE (apE (varE rfl (iht l)) (varE rfl h1)) (varE rfl g2)) fun z2 k2 => ?_)
    exact combE rfl (varE rfl k1) (varE rfl k2)
  | Abs x b ihx ihb =>
    intro l
    unfold vsubst_aux_v
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    have h2' := h2
    obtain ⟨w1, w2, rfl, g1, g2⟩ := h2
    refine matV rfl rfl (ifE (notE (apE (varE rfl (arr1 c_is_var)) (varE rfl g1))) (fun hv => ?_) (fun hv => ?_))
    · refine congrE (varE rfl h2') ?_
      rw [vsubst_aux]
      exact (if_pos (Or.inl hv)).symm
    refine letE (P := THETA (FILTER (fun p => p.2 ≠ x) l)) ?_ fun z1 k1 => ?_
    · refine apE (apE (varE rfl (filter_ap _ (fun p : term × term => p.2 ≠ x) l)) (funA fun p u hu => ?_))
        (varE rfl h1)
      obtain ⟨p1, p2⟩ := p
      obtain ⟨y1, y2, rfl, e1, e2⟩ := hu
      exact matV rfl rfl (notE (eqE demoTermEq (varE rfl e2) (varE rfl g1)))
    refine ifE (eqE thetaEq (varE rfl k1) (nilE rfl)) (fun hm => ?_) (fun hm => ?_)
    · refine congrE (varE rfl h2') ?_
      rw [vsubst_aux]
      exact (if_pos (Or.inr hm)).symm
    have hc : ¬(¬is_var x ∨ FILTER (fun p => p.2 ≠ x) l = []) := fun h => h.elim hv hm
    refine letE (apE (apE (varE rfl (ihb _)) (varE rfl k1)) (varE rfl g2)) fun z2 k2 => ?_
    refine ifE (p := EXISTS (fun p : term × term => vfree_in x p.1 ∧ vfree_in p.2 b) (FILTER (fun p => p.2 ≠ x) l))
      (apE (apE (varE rfl (exists_ap _ _ _)) (funA fun p u hu => ?_)) (varE rfl k1)) (fun he => ?_) (fun he => ?_)
    · obtain ⟨p1, p2⟩ := p
      obtain ⟨y1, y2, rfl, e1, e2⟩ := hu
      exact matV rfl rfl (andE (apE (apE (varE rfl (vfree_in_ap x p1)) (varE rfl g1)) (varE rfl e1))
        (apE (apE (varE rfl (vfree_in_ap p2 b)) (varE rfl e2)) (varE rfl g2)))
    · rw [exists_iff] at he
      have e : vsubst_aux l (.Abs x b) = .Abs x (vsubst_aux ((x, x) :: FILTER (fun p => p.2 ≠ x) l) b) := by
        rw [vsubst_aux]
        exact (if_neg hc).trans (if_pos he)
      rw [e]
      refine letE (P := ML_PMATCH_DEMO_TERM_TYPE x) (apE (apE (varE rfl (arr2 (c_variant ML_PMATCH_DEMO_TERM_TYPE
        (LIST_TYPE ML_PMATCH_DEMO_TERM_TYPE)))) (consE rfl (varE rfl k2) (nilE rfl))) (varE rfl g1)) fun z3 k3 => ?_
      exact absTermE rfl (varE rfl k3) (apE (apE (varE rfl (ihb _))
        (consE rfl (pairE (varE rfl k3) (varE rfl g1)) (varE rfl k1))) (varE rfl g2))
    · rw [exists_iff] at he
      have e : vsubst_aux l (.Abs x b) = .Abs x (vsubst_aux (FILTER (fun p => p.2 ≠ x) l) b) := by
        rw [vsubst_aux]
        exact (if_neg hc).trans (if_neg he)
      rw [e]
      exact absTermE rfl (varE rfl g1) (varE rfl k2)

instance : Nonempty term := ⟨.Vart (mlit "") (.Tyvar (mlit ""))⟩

theorem c_vsubst : Arrow THETA (Arrow ML_PMATCH_DEMO_TERM_TYPE ML_PMATCH_DEMO_TERM_TYPE) vsubst_aux vsubst_aux_v :=
  toArr2 fun l t => vsubst_ap t l

theorem c_foo1 : Arrow THETA (Arrow ML_PMATCH_DEMO_TERM_TYPE ML_PMATCH_DEMO_TERM_TYPE) foo1 foo1_v :=
  clA fun _ _ h1 => funA fun _ _ h2 => apE (apE (varE rfl (arr2 c_vsubst)) (varE rfl h1)) (varE rfl h2)

end Aux.MCUPartB
