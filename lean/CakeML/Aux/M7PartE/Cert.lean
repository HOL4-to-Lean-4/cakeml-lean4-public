/-
  Auxiliary (milestone 7, part E): proofs of translation certificates by symbolic evaluation.
  Name lookups and pattern matching are computed by `rfl` on Boolean functions that are
  proved to agree with `nsLookup` and `pmatch`.
-/
import Lean
import CakeML.Translator.MlTranslator

namespace Aux.M7PartE
/-- like `exact`, but metavariables of the term may be solved by later goals -/
elab "cert_exact" e:term : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let r ← Lean.Elab.Tactic.elabTermEnsuringType e (← g.getType)
  g.assign r
  Lean.Elab.Tactic.replaceMainGoal []
end Aux.M7PartE

noncomputable section
open Classical
namespace Aux.M7PartE
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps ml_prog
open ml_translator hiding Eq And
open Aux.M5PartA

/-! names and lookups -/

def chars : mlstring → HOL.string | .implode s => s

/-- a number for a name; the kernel computes it once per literal -/
def code : mlstring → Nat | .implode s => s.foldl (fun n c => Nat.add (Nat.mul n 257) (ORD c)) 1

/-- equality of names; most different names are told apart by their numbers -/
def eqs (a b : mlstring) : Bool := bif Nat.beq (code a) (code b) then decide (chars a = chars b) else false

theorem eqs_iff (a b : mlstring) : eqs a b = true ↔ a = b := by
  constructor
  · intro h
    unfold eqs at h
    cases hb : Nat.beq (code a) (code b) with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      cases a; cases b
      exact congrArg _ (of_decide_eq_true h)
  · rintro rfl
    unfold eqs
    rw [Nat.beq_refl]
    exact decide_eq_true rfl

theorem eqs_false (a b : mlstring) : eqs a b = false ↔ a ≠ b := by
  rw [Ne, ← eqs_iff]; simp

def scan {α : Type} (n : mlstring) : List (mlstring × α) → Option α
  | [] => none
  | (k,z) :: xs => bif eqs k n then some z else scan n xs

theorem scan_eq {α : Type} (n : mlstring) (xs : List (mlstring × α)) : scan n xs = ALOOKUP xs n := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨k,z⟩ := h
    rw [scan, ALOOKUP, ih]
    by_cases hk : k = n
    · rw [(eqs_iff k n).mpr hk, if_pos hk]; rfl
    · rw [(eqs_false k n).mpr hk, if_neg hk]; rfl

def getName {α : Type} : «namespace» mlstring mlstring α → «namespace».id mlstring mlstring → Option α
  | .Bind xs _, .Short k => scan k xs
  | .Bind _ xs, .Long k m =>
    match scan k xs with
    | none => none
    | some u => getName u m

theorem getName_eq {α : Type} (n : «namespace».id mlstring mlstring) :
    ∀ env : «namespace» mlstring mlstring α, getName env n = nsLookup env n := by
  induction n with
  | Short k => intro env; cases env; exact scan_eq _ _
  | Long k m ih =>
    intro env
    cases env with
    | Bind xs ys =>
      rw [getName, nsLookup, scan_eq]
      cases ALOOKUP ys k with
      | none => rfl
      | some z => exact ih z

def nodup : List mlstring → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !eqs x y) && nodup xs

theorem nodup_ok : ∀ xs, nodup xs = true → ALL_DISTINCT xs
  | [], _ => trivial
  | x :: xs, h => by
    simp only [nodup, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨fun hx => ?_, nodup_ok xs h.2⟩
    have := h.1 x hx
    rw [(eqs_iff x x).mpr rfl] at this
    cases this

/-! stamps and patterns -/

def stTy : stamp → stamp → Bool
  | .TypeStamp _ a _, .TypeStamp _ b _ => Nat.beq a b
  | .ExnStamp _, .ExnStamp _ => true
  | _, _ => false

def stEq : stamp → stamp → Bool
  | .TypeStamp n a i, .TypeStamp m b j => Nat.beq i j && (Nat.beq a b && eqs n m)
  | .ExnStamp a, .ExnStamp b => Nat.beq a b
  | _, _ => false

theorem stTy_ok (a b : stamp) : stTy a b = true ↔ same_type a b := by
  cases a <;> cases b <;> simp [stTy, same_type]

theorem stEq_ok (a b : stamp) : stEq a b = true ↔ same_ctor a b := by
  cases a <;> cases b <;> simp [stEq, same_ctor, eqs_iff]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨h2, h1, h⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨h2, h1, h⟩

def litEq : ast.lit → ast.lit → Option Bool
  | .IntLit a, .IntLit b => some (decide (a = b))
  | .Char a, .Char b => some (decide (a = b))
  | .StrLit a, .StrLit b => some (eqs a b)
  | _, _ => none

inductive Res where
  | err : Res
  | no : Res
  | ok : List (varN × v) → Res

mutual
def pm (c : «namespace» mlstring mlstring (Nat × stamp)) : pat → v → List (varN × v) → Res
  | .Pany, _, bs => .ok bs
  | .Pvar x, u, bs => .ok ((x,u) :: bs)
  | .Plit l, .Litv k, bs =>
    match litEq l k with
    | none => .err
    | some b => bif b then .ok bs else .no
  | .Pcon (some n) ps, .Conv (some t) vs, bs =>
    match getName c n with
    | none => .err
    | some (l,s) =>
      bif stTy s t && Nat.beq ps.length l then
        bif stEq s t then
          bif Nat.beq vs.length l then pmL c ps vs bs else .err
        else .no
      else .err
  | .Pcon none ps, .Conv none vs, bs =>
    bif Nat.beq ps.length vs.length then pmL c ps vs bs else .err
  | _, _, _ => .err
def pmL (c : «namespace» mlstring mlstring (Nat × stamp)) : List pat → List v → List (varN × v) → Res
  | [], [], bs => .ok bs
  | p :: ps, x :: xs, bs =>
    match pm c p x bs with
    | .ok b => pmL c ps xs b
    | .no =>
      match pmL c ps xs bs with
      | .err => .err
      | _ => .no
    | .err => .err
  | _, _, _ => .err
end

def Sound : Res → match_result (List (varN × v)) → Prop
  | .err, _ => True
  | .no, r => r = No_match
  | .ok bs, r => r = Match bs

theorem lit_ok (l k : ast.lit) (b : Bool) (h : litEq l k = some b) :
    lit_same_type l k ∧ (b = true ↔ l = k) := by
  cases l <;> cases k <;> simp only [litEq] at h <;> cases h <;> simp [lit_same_type, eqs_iff]

mutual
theorem pm_ok (c : «namespace» mlstring mlstring (Nat × stamp)) (s : List (store_v v)) :
    ∀ (p : pat) (u : v) (bs : List (varN × v)), Sound (pm c p u bs) (pmatch c s p u bs)
  | .Pany, u, bs => by simp [pm, pmatch, Sound]
  | .Pvar x, u, bs => by simp [pm, pmatch, Sound]
  | .Plit l, u, bs => by
    cases u with
    | Litv k =>
      rw [pm, pmatch]
      cases h : litEq l k with
      | none => trivial
      | some b =>
        obtain ⟨h1, h2⟩ := lit_ok l k b h
        cases b with
        | true => rw [if_pos (h2.mp rfl)]; exact rfl
        | false => rw [if_neg (fun e => by cases h2.mpr e), if_pos h1]; exact rfl
    | _ => simp [pm, Sound]
  | .Pcon (some n) ps, u, bs => by
    cases u with
    | Conv o vs =>
      cases o with
      | none => simp [pm, Sound]
      | some t =>
        rw [pm, pmatch, getName_eq]
        cases nsLookup c n with
        | none => trivial
        | some q =>
          obtain ⟨l, st⟩ := q
          dsimp only
          cases h1 : (stTy st t && Nat.beq ps.length l) with
          | false => trivial
          | true =>
            simp only [Bool.and_eq_true, stTy_ok] at h1
            rw [if_pos (show same_type st t ∧ LENGTH ps = l from ⟨h1.1, Nat.eq_of_beq_eq_true h1.2⟩)]
            cases h2 : stEq st t with
            | false =>
              rw [if_neg (fun h => by rw [(stEq_ok st t).mpr h] at h2; cases h2)]
              exact rfl
            | true =>
              rw [if_pos ((stEq_ok st t).mp h2)]
              cases h3 : Nat.beq vs.length l with
              | false => trivial
              | true =>
                rw [if_pos (show LENGTH vs = l from Nat.eq_of_beq_eq_true h3)]
                exact pmL_ok c s ps vs bs
    | _ => simp [pm, Sound]
  | .Pcon none ps, u, bs => by
    cases u with
    | Conv o vs =>
      cases o with
      | some t => simp [pm, Sound]
      | none =>
        rw [pm, pmatch]
        cases h3 : Nat.beq ps.length vs.length with
        | false => trivial
        | true =>
          rw [if_pos (show LENGTH ps = LENGTH vs from Nat.eq_of_beq_eq_true h3)]
          exact pmL_ok c s ps vs bs
    | _ => simp [pm, Sound]
  | .Pref p, u, bs => by simp [pm, Sound]
  | .Pas p i, u, bs => by simp [pm, Sound]
  | .Ptannot p t, u, bs => by simp [pm, Sound]
theorem pmL_ok (c : «namespace» mlstring mlstring (Nat × stamp)) (s : List (store_v v)) :
    ∀ (ps : List pat) (us : List v) (bs : List (varN × v)), Sound (pmL c ps us bs) (pmatch_list c s ps us bs)
  | [], [], bs => by simp [pmL, pmatch_list, Sound]
  | [], _ :: _, bs => by simp [pmL, Sound]
  | _ :: _, [], bs => by simp [pmL, Sound]
  | p :: ps, x :: xs, bs => by
    have h1 := pm_ok c s p x bs
    rw [pmL, pmatch_list]
    cases e1 : pm c p x bs with
    | err => trivial
    | ok b =>
      rw [e1] at h1
      rw [show pmatch c s p x bs = Match b from h1]
      exact pmL_ok c s ps xs b
    | no =>
      rw [e1] at h1
      rw [show pmatch c s p x bs = No_match from h1]
      have h2 := pmL_ok c s ps xs bs
      cases e2 : pmL c ps xs bs with
      | err => trivial
      | ok b =>
        rw [e2] at h2
        rw [show pmatch_list c s ps xs bs = Match b from h2]
        exact rfl
      | no =>
        rw [e2] at h2
        rw [show pmatch_list c s ps xs bs = No_match from h2]
        exact rfl
end

def fine : Res → Bool
  | .err => false
  | _ => true

def allFine (c : «namespace» mlstring mlstring (Nat × stamp)) (w : v) : List (pat × exp) → Bool
  | [] => true
  | (p,_) :: ps => fine (pm c p w []) && allFine c w ps

def pick (c : «namespace» mlstring mlstring (Nat × stamp)) (w : v) :
    List (pat × exp) → Option (List (varN × v) × exp)
  | [] => none
  | (p,e) :: ps =>
    bif nodup (pat_bindings p) then
      match pm c p w [] with
      | .err => none
      | .no => pick c w ps
      | .ok bs => bif allFine c w ps then some (bs,e) else none
    else none

theorem fine_ok (c : «namespace» mlstring mlstring (Nat × stamp)) (s : List (store_v v)) (w : v) (p : pat)
    (h : fine (pm c p w []) = true) : pmatch c s p w [] ≠ Match_type_error := by
  have := pm_ok c s p w []
  cases e : pm c p w [] with
  | err => rw [e] at h; cases h
  | no => rw [e] at this; rw [show pmatch c s p w [] = No_match from this]; simp
  | ok b => rw [e] at this; rw [show pmatch c s p w [] = Match b from this]; simp

theorem allFine_ok (c : «namespace» mlstring mlstring (Nat × stamp)) (s : List (store_v v)) (w : v) :
    ∀ ps, allFine c w ps = true → can_pmatch_all c s (MAP Prod.fst ps) w
  | [], _ => trivial
  | (p,e) :: ps, h => by
    simp only [allFine, Bool.and_eq_true] at h
    simp only [MAP, List.map_cons, can_pmatch_all]
    rw [if_neg (fine_ok c s w p h.1)]
    exact allFine_ok c s w ps h.2

def bindAll (bs : List (varN × v)) (env : sem_env v) : sem_env v :=
  { env with v := nsAppend (alist_to_ns bs) env.v }

theorem pick_ok {φ : Type} (env : sem_env v) (s : state φ) (w : v) (bs : List (varN × v)) (e : exp) :
    ∀ ps, pick env.c w ps = some (bs,e) →
      can_pmatch_all env.c s.refs (MAP Prod.fst ps) w ∧
      ∀ j, evaluate_match {s with clock := j} env w ps bind_exn_v =
        evaluate.evaluate {s with clock := j} (bindAll bs env) [e]
  | [], h => by cases h
  | (p,d) :: ps, h => by
    rw [pick] at h
    cases hn : nodup (pat_bindings p) with
    | false => rw [hn] at h; cases h
    | true =>
      rw [hn, cond_true] at h
      have hp := fun q => pm_ok env.c q p w []
      cases e1 : pm env.c p w [] with
      | err => rw [e1] at h; cases h
      | no =>
        rw [e1] at h hp
        have hp : ∀ q, pmatch env.c q p w [] = No_match := hp
        obtain ⟨h1, h2⟩ := pick_ok env s w bs e ps h
        constructor
        · simp only [MAP, List.map_cons, can_pmatch_all]
          rw [if_neg (by rw [hp]; simp)]
          exact h1
        · intro j
          rw [evaluate_match_def.2, if_pos (nodup_ok _ hn), hp]
          exact h2 j
      | ok b =>
        rw [e1] at h hp
        have hp : ∀ q, pmatch env.c q p w [] = Match b := hp
        dsimp only at h
        cases ha : allFine env.c w ps with
        | false => rw [ha] at h; cases h
        | true =>
          rw [ha, cond_true] at h
          cases h
          constructor
          · simp only [MAP, List.map_cons, can_pmatch_all]
            rw [if_neg (by rw [hp]; simp)]
            exact allFine_ok _ _ _ _ ha
          · intro j
            rw [evaluate_match_def.2, if_pos (nodup_ok _ hn), hp]
            rfl

/-! evaluation rules -/

variable {α β : Type} {env : sem_env v} {a b c d e : exp} {P Q R S : v → Prop}

theorem matE {ps : List (pat × exp)} (h : Eval env a P)
    (g : ∀ w, P w → ∃ bs d, pick env.c w ps = some (bs,d) ∧ Eval (bindAll bs env) d Q) :
    Eval env (Mat a ps) Q := by
  apply matEval h
  intro w hw s
  obtain ⟨bs,d,h1,h2⟩ := g w hw
  obtain ⟨h3,h4⟩ := pick_ok env s w bs d ps h1
  exact ⟨h3, _, d, h2, h4⟩

theorem varE {n : «namespace».id mlstring mlstring} {w : v} (h : getName env.v n = some w) (hp : P w) :
    Eval env (Var n) P := by
  rw [getName_eq] at h
  exact varIff.mpr ⟨w, h, hp⟩

theorem matV {n : «namespace».id mlstring mlstring} {w : v} {ps : List (pat × exp)}
    {bs : List (varN × v)} {d : exp} (h : getName env.v n = some w)
    (h1 : pick env.c w ps = some (bs,d)) (h2 : Eval (bindAll bs env) d Q) :
    Eval env (Mat (Var n) ps) Q :=
  matE (varE (P := fun u => u = w) h rfl) (fun _ hu => ⟨bs, d, by rw [hu]; exact h1, h2⟩)

def Ap (P Q : v → Prop) (u : v) : Prop := AppReturns P u Q

theorem apE (h : Eval env a (Ap P Q)) (g : Eval env b P) : Eval env (App Opapp [a,b]) Q := by
  refine Eval_Arrow (fun _ : Unit => P) (fun _ : Unit => Q) id env a b () (weaken h ?_) g
  intro x hx _
  exact hx

theorem ap_mono {u : v} {Q' : v → Prop} (h : Ap P Q u) (g : ∀ w, Q w → Q' w) : Ap P Q' u := by
  intro x hx rs po
  obtain ⟨e,a,m,p,w,h1,h2,h3⟩ := h x hx rs po
  exact ⟨e,a,m,p,w,h1,h2,g w h3⟩

theorem arr1 {A : α → v → Prop} {B : β → v → Prop} {f : α → β} {u : v} {x : α} (h : Arrow A B f u) :
    Ap (A x) (B (f x)) u := h x

section Curry
variable {γ δ ε ζ η : Type} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} {D : δ → v → Prop}
  {E : ε → v → Prop} {F : ζ → v → Prop} {G : η → v → Prop} {u : v}
theorem arr2 {f : α → β → γ} {x : α} {y : β} (h : Arrow A (Arrow B C) f u) :
    Ap (A x) (Ap (B y) (C (f x y))) u := ap_mono (h x) fun _ h => arr1 h
theorem arr3 {f : α → β → γ → δ} {x : α} {y : β} {z : γ} (h : Arrow A (Arrow B (Arrow C D)) f u) :
    Ap (A x) (Ap (B y) (Ap (C z) (D (f x y z)))) u := ap_mono (h x) fun _ h => arr2 h
theorem arr4 {f : α → β → γ → δ → ε} {x : α} {y : β} {z : γ} {t : δ}
    (h : Arrow A (Arrow B (Arrow C (Arrow D E))) f u) :
    Ap (A x) (Ap (B y) (Ap (C z) (Ap (D t) (E (f x y z t))))) u := ap_mono (h x) fun _ h => arr3 h
theorem arr5 {f : α → β → γ → δ → ε → ζ} {x : α} {y : β} {z : γ} {t : δ} {r : ε}
    (h : Arrow A (Arrow B (Arrow C (Arrow D (Arrow E F)))) f u) :
    Ap (A x) (Ap (B y) (Ap (C z) (Ap (D t) (Ap (E r) (F (f x y z t r)))))) u :=
  ap_mono (h x) fun _ h => arr4 h
theorem arr6 {f : α → β → γ → δ → ε → ζ → η} {x : α} {y : β} {z : γ} {t : δ} {r : ε} {q : ζ}
    (h : Arrow A (Arrow B (Arrow C (Arrow D (Arrow E (Arrow F G))))) f u) :
    Ap (A x) (Ap (B y) (Ap (C z) (Ap (D t) (Ap (E r) (Ap (F q) (G (f x y z t r q))))))) u :=
  ap_mono (h x) fun _ h => arr5 h
theorem toArr1 {f : α → β} (h : ∀ x, Ap (A x) (B (f x)) u) : Arrow A B f u := h
theorem eqArr3 {f : α → β → γ → δ} {x : α} {y : β} {z : γ}
    (h : Ap (A x) (Ap (B y) (Ap (C z) (D (f x y z)))) u) :
    Arrow (ml_translator.Eq A x) (Arrow (ml_translator.Eq B y) (Arrow (ml_translator.Eq C z) D)) f u := by
  rintro x' w ⟨rfl, hx⟩
  refine ap_mono h (fun w hw => ?_) w hx
  rintro y' w' ⟨rfl, hy⟩
  refine ap_mono hw (fun w hw => ?_) w' hy
  rintro z' w' ⟨rfl, hz⟩
  exact hw w' hz
end Curry

theorem funE {n : mlstring} (h : ∀ u, P u → Eval (write n u env) e Q) : Eval env (Fun n e) (Ap P Q) := by
  apply funIff.mpr
  intro u hu rs po
  obtain ⟨z,m,q,hz⟩ := h u hu rs po
  exact ⟨_,_,m,q,z,rfl,hz⟩

theorem funA {n : mlstring} {A : α → v → Prop} {B : β → v → Prop} {f : α → β}
    (h : ∀ x u, A x u → Eval (write n u env) e (B (f x))) : Eval env (Fun n e) (Arrow A B f) :=
  Eval_Fun A B f env n e fun u x hu => h x u hu

theorem clE {n : mlstring} (h : ∀ u, P u → Eval (write n u env) e Q) : Ap P Q (Closure env n e) :=
  funIff.mp (funE h)

theorem clA {n : mlstring} {A : α → v → Prop} {B : β → v → Prop} {f : α → β}
    (h : ∀ x u, A x u → Eval (write n u env) e (B (f x))) : Arrow A B f (Closure env n e) :=
  funIff.mp (funA h)

def findR (n : mlstring) : List (mlstring × mlstring × exp) → Option (mlstring × exp)
  | [] => none
  | (f,x,e) :: fs => bif eqs f n then some (x,e) else findR n fs

theorem findR_eq (n : mlstring) : ∀ fs, findR n fs = find_recfun n fs
  | [] => rfl
  | (f,x,e) :: fs => by
    rw [findR, find_recfun, findR_eq n fs]
    by_cases hk : f = n
    · rw [(eqs_iff f n).mpr hk, if_pos hk]; rfl
    · rw [(eqs_false f n).mpr hk, if_neg hk]; rfl

def recEnv (fs : List (mlstring × mlstring × exp)) (env : sem_env v) : sem_env v :=
  { env with v := build_rec_env fs env env.v }

theorem recE {fs : List (mlstring × mlstring × exp)} {f n : mlstring}
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR f fs = some (n,e))
    (h : ∀ u, P u → Eval (write n u (recEnv fs env)) e Q) : Ap P Q (Recclosure env fs f) := by
  intro u hu rs po
  obtain ⟨z,m,q,hz⟩ := h u hu rs po
  refine ⟨_,_,m,q,z,?_,hz⟩
  rw [findR_eq] at h2
  have h1 := nodup_ok _ h1
  simp only [do_opapp]
  rw [if_pos (by simpa [MAP] using h1), h2]
  rfl

theorem congrE {T : α → v → Prop} {x y : α} (h : Eval env e (T x)) (hx : x = y) : Eval env e (T y) :=
  hx ▸ h

theorem ifE {p : Prop} (h : Eval env a (BOOL p)) (g : p → Eval env b P) (k : ¬p → Eval env c P) :
    Eval env (If a b c) P := ifBool h g k

theorem ifT {T : α → v → Prop} {p : Prop} {x y : α} (h : Eval env a (BOOL p)) (g : Eval env b (T x))
    (k : Eval env c (T y)) : Eval env (If a b c) (T (if p then x else y)) :=
  ifBool h (fun h => by rw [if_pos h]; exact g) (fun h => by rw [if_neg h]; exact k)

theorem letE {n : mlstring} (h : Eval env a P) (g : ∀ u, P u → Eval (write n u env) b Q) :
    Eval env (Let (some n) a b) Q := letEval h g

/-! constructors -/

theorem con0 {n : «namespace».id mlstring mlstring} {s : stamp} (h : getName env.c n = some (0,s))
    (g : P (Conv (some s) [])) : Eval env (Con (some n) []) P := by
  rw [getName_eq] at h
  refine Eval_Con env P n [] s ⟨h, trivial, ?_⟩
  intro vs hv
  cases vs with
  | nil => exact g
  | cons => exact hv.elim

theorem con1 {n : «namespace».id mlstring mlstring} {s : stamp} (h : getName env.c n = some (1,s))
    (ha : Eval env a P) (g : ∀ x, P x → Q (Conv (some s) [x])) : Eval env (Con (some n) [a]) Q := by
  rw [getName_eq] at h
  refine Eval_Con env Q n [(P,a)] s ⟨h, ⟨ha, trivial⟩, ?_⟩
  rintro (_ | ⟨x, _ | _⟩) hv <;> simp [LIST_REL] at hv
  exact g x hv

theorem con2 {n : «namespace».id mlstring mlstring} {s : stamp} (h : getName env.c n = some (2,s))
    (ha : Eval env a P) (hb : Eval env b Q) (g : ∀ x y, P x → Q y → R (Conv (some s) [x,y])) :
    Eval env (Con (some n) [a,b]) R := by
  rw [getName_eq] at h
  refine Eval_Con env R n [(P,a),(Q,b)] s ⟨h, ⟨ha, hb, trivial⟩, ?_⟩
  rintro (_ | ⟨x, _ | ⟨y, _ | _⟩⟩) hv <;> simp [LIST_REL] at hv
  exact g x y hv.1 hv.2

theorem con3 {n : «namespace».id mlstring mlstring} {s : stamp} (h : getName env.c n = some (3,s))
    (ha : Eval env a P) (hb : Eval env b Q) (hc : Eval env c R)
    (g : ∀ x y z, P x → Q y → R z → S (Conv (some s) [x,y,z])) :
    Eval env (Con (some n) [a,b,c]) S := by
  rw [getName_eq] at h
  refine Eval_Con env S n [(P,a),(Q,b),(R,c)] s ⟨h, ⟨ha, hb, hc, trivial⟩, ?_⟩
  rintro (_ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩) hv <;> simp [LIST_REL] at hv
  exact g x y z hv.1 hv.2.1 hv.2.2

theorem con4 {T : v → Prop} {n : «namespace».id mlstring mlstring} {s : stamp} (h : getName env.c n = some (4,s))
    (ha : Eval env a P) (hb : Eval env b Q) (hc : Eval env c R) (hd : Eval env d S)
    (g : ∀ x y z w, P x → Q y → R z → S w → T (Conv (some s) [x,y,z,w])) :
    Eval env (Con (some n) [a,b,c,d]) T := by
  rw [getName_eq] at h
  refine Eval_Con env T n [(P,a),(Q,b),(R,c),(S,d)] s ⟨h, ⟨ha, hb, hc, hd, trivial⟩, ?_⟩
  rintro (_ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | _⟩⟩⟩⟩) hv <;> simp [LIST_REL] at hv
  exact g x y z w hv.1 hv.2.1 hv.2.2.1 hv.2.2.2

theorem con5 {T U : v → Prop} {n : «namespace».id mlstring mlstring} {s : stamp} (h : getName env.c n = some (5,s))
    (ha : Eval env a P) (hb : Eval env b Q) (hc : Eval env c R) (hd : Eval env d S) (he : Eval env e T)
    (g : ∀ x y z w r, P x → Q y → R z → S w → T r → U (Conv (some s) [x,y,z,w,r])) :
    Eval env (Con (some n) [a,b,c,d,e]) U := by
  rw [getName_eq] at h
  refine Eval_Con env U n [(P,a),(Q,b),(R,c),(S,d),(T,e)] s ⟨h, ⟨ha, hb, hc, hd, he, trivial⟩, ?_⟩
  rintro (_ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨r, _ | _⟩⟩⟩⟩⟩) hv <;> simp [LIST_REL] at hv
  exact g x y z w r hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2

theorem nilE {A : α → v → Prop}
    (h : getName env.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0)) :
    Eval env (Con (some (Short (mlit "[]"))) []) (LIST_TYPE A []) := con0 h rfl

theorem consE {A : α → v → Prop} {x : α} {xs : List α}
    (h : getName env.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (ha : Eval env a (A x)) (hb : Eval env b (LIST_TYPE A xs)) :
    Eval env (Con (some (Short (mlit "::"))) [a,b]) (LIST_TYPE A (x :: xs)) :=
  con2 h ha hb fun u w hu hw => ⟨u, w, rfl, hu, hw⟩

theorem pairE {A : α → v → Prop} {B : β → v → Prop} {x : α} {y : β}
    (ha : Eval env a (A x)) (hb : Eval env b (B y)) :
    Eval env (Con none [a,b]) (PAIR_TYPE A B (x,y)) := by
  refine Eval_Con_NONE env _ [(A x,a),(B y,b)] ⟨⟨ha, hb, trivial⟩, ?_⟩
  rintro (_ | ⟨u, _ | ⟨w, _ | _⟩⟩) hv <;> simp [LIST_REL] at hv
  exact ⟨u, w, rfl, hv.1, hv.2⟩

/-! numbers -/

theorem litNum (i : Int) (h : 0 ≤ i) : Eval env (Lit (IntLit i)) (NUM i.toNat) := by
  apply litEval
  show _ = _
  rw [NUM_v, Int.toNat_of_nonneg h]

theorem numAdd {m n : Nat} (h : Eval env a (NUM m)) (g : Eval env b (NUM n)) :
    Eval env (App (Arith ast.Add IntT) [a,b]) (NUM (m + n)) := Eval_NUM_ADD env a b m n h g

theorem numSub {m n : Nat} (hn : n ≤ m) (h : Eval env a (NUM m)) (g : Eval env b (NUM n)) :
    Eval env (App (Arith ast.Sub IntT) [a,b]) (NUM (m - n)) := Eval_NUM_SUB env a b n m h g hn

theorem numMul {m n : Nat} (h : Eval env a (NUM m)) (g : Eval env b (NUM n)) :
    Eval env (App (Arith ast.Mul IntT) [a,b]) (NUM (m * n)) := Eval_NUM_MULT env a b m n h g

theorem numLe {m n : Nat} (h : Eval env a (NUM m)) (g : Eval env b (NUM n)) :
    Eval env (App (Test (Compare Leq) IntT) [a,b]) (BOOL (m ≤ n)) := Eval_NUM_LESS_EQ env a b m n h g

theorem numLt {m n : Nat} (h : Eval env a (NUM m)) (g : Eval env b (NUM n)) :
    Eval env (App (Test (Compare Lt) IntT) [a,b]) (BOOL (m < n)) := Eval_NUM_LESS env a b m n h g

theorem numGe {m n : Nat} (h : Eval env a (NUM m)) (g : Eval env b (NUM n)) :
    Eval env (App (Test (Compare Geq) IntT) [a,b]) (BOOL (m ≥ n)) := Eval_NUM_GREATER_EQ env a b m n h g

theorem numGt {m n : Nat} (h : Eval env a (NUM m)) (g : Eval env b (NUM n)) :
    Eval env (App (Test (Compare Gt) IntT) [a,b]) (BOOL (m > n)) := Eval_NUM_GREATER env a b m n h g

theorem numEq {m n : Nat} (h : Eval env a (NUM m)) (g : Eval env b (NUM n)) :
    Eval env (App (Test Equal IntT) [a,b]) (BOOL (m = n)) := Eval_NUM_EQ env a b m n h g

theorem strEq {m n : mlstring} (h : Eval env a (STRING_TYPE m)) (g : Eval env b (STRING_TYPE n)) :
    Eval env (App (Test Equal StrT) [a,b]) (BOOL (m = n)) := Eval_str_eq env a b m n h g

theorem trueE : Eval env (App (Test (Compare Leq) IntT) [Lit (IntLit 0), Lit (IntLit 0)]) (BOOL True) :=
  Eval_Val_BOOL_T env

theorem falseE : Eval env (App (Test (Compare Lt) IntT) [Lit (IntLit 0), Lit (IntLit 0)]) (BOOL False) :=
  Eval_Val_BOOL_F env

theorem appendE {A : α → v → Prop} {xs ys : List α} (h : Eval env a (LIST_TYPE A xs))
    (g : Eval env b (LIST_TYPE A ys)) : Eval env (App ListAppend [a,b]) (LIST_TYPE A (xs ++ ys)) :=
  Eval_ListAppend env b a A xs ys h g

theorem strE (s : mlstring) : Eval env (Lit (StrLit s)) (STRING_TYPE s) := Eval_Val_STRING env s

theorem andE {p q : Prop} (h : Eval env a (BOOL p)) (g : Eval env b (BOOL q)) :
    Eval env (Log Andalso a b) (BOOL (p ∧ q)) :=
  Eval_And env a b True True p q ⟨fun _ => h, fun _ => g⟩ ⟨trivial, fun _ => trivial⟩

theorem orE {p q : Prop} (h : Eval env a (BOOL p)) (g : Eval env b (BOOL q)) :
    Eval env (Log Orelse a b) (BOOL (p ∨ q)) :=
  Eval_Or env a b True True p q ⟨fun _ => h, fun _ => g⟩ ⟨trivial, fun _ => trivial⟩

theorem notE {p : Prop} (h : Eval env a (BOOL p)) : Eval env (App (Arith ast.Not BoolT) [a]) (BOOL (¬p)) :=
  Eval_Bool_Not env a p h

/-! characters, strings, integers -/

theorem divE {m n : Nat} (h : Eval env a (NUM m)) (g : Eval env b (NUM n)) (hn : n ≠ 0) :
    Eval env (App (Arith (ast.Div RoundDown) IntT) [a,b]) (NUM (m / n)) := Eval_NUM_DIV env a b m n h g hn

theorem modE {m n : Nat} (h : Eval env a (NUM m)) (g : Eval env b (NUM n)) (hn : n ≠ 0) :
    Eval env (App (Arith (ast.Mod RoundDown) IntT) [a,b]) (NUM (m % n)) := Eval_NUM_MOD env a b m n h g hn

theorem ordE {x : char} (h : Eval env a (CHAR x)) : Eval env (App (FromTo CharT IntT) [a]) (NUM (ORD x)) :=
  Eval_Ord env a x h

theorem chrE {n : Nat} (h : Eval env a (NUM n)) (hn : n < 256) :
    Eval env (App (FromTo IntT CharT) [a]) (CHAR (CHR n)) := Eval_Chr env a n h hn

theorem charE (x : char) : Eval env (Lit (ast.Char x)) (CHAR x) := Eval_Val_CHAR env x

theorem charEq {x y : char} (h : Eval env a (CHAR x)) (g : Eval env b (CHAR y)) :
    Eval env (App (Test ast.Equal CharT) [a,b]) (BOOL (x = y)) := Eval_char_eq env a b x y h g

theorem charLe {x y : char} (h : Eval env a (CHAR x)) (g : Eval env b (CHAR y)) :
    Eval env (App (Test (Compare Leq) CharT) [a,b]) (BOOL (char_le x y)) := Eval_char_le env a b x y h g

theorem strlenE {s : mlstring} (h : Eval env a (STRING_TYPE s)) : Eval env (App Strlen [a]) (NUM (strlen s)) :=
  Eval_strlen env a s h

theorem strsubE {s : mlstring} {n : Nat} (h : Eval env a (STRING_TYPE s)) (g : Eval env b (NUM n))
    (hn : n < strlen s) : Eval env (App Strsub [a,b]) (CHAR (strsub s n)) := Eval_strsub env a b s n h g hn

theorem substrE {s : mlstring} {m n : Nat} (h : Eval env a (STRING_TYPE s)) (g : Eval env b (NUM m))
    (f : Eval env c (NUM n)) (hn : m + n ≤ strlen s) :
    Eval env (App CopyStrStr [a,b,c]) (STRING_TYPE (substring s m n)) := Eval_substring env a b c n m s h g f hn

theorem implodeE {s : string} (h : Eval env a (LIST_TYPE CHAR s)) :
    Eval env (App Implode [a]) (STRING_TYPE (implode s)) := Eval_implode env a s h

theorem concatE {s : List mlstring} (h : Eval env a (LIST_TYPE STRING_TYPE s)) :
    Eval env (App Strcat [a]) (STRING_TYPE (concat s)) := Eval_concat env a s h

theorem intE (i : Int) : Eval env (Lit (IntLit i)) (INT i) := Eval_Val_INT env i

theorem intLe {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Test (Compare Leq) IntT) [a,b]) (BOOL (i ≤ j)) := Eval_INT_LESS_EQ env a b i j h g

theorem intLt {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Test (Compare Lt) IntT) [a,b]) (BOOL (i < j)) := Eval_INT_LESS env a b i j h g

theorem intSub {i j : Int} (h : Eval env a (INT i)) (g : Eval env b (INT j)) :
    Eval env (App (Arith ast.Sub IntT) [a,b]) (INT (i - j)) := Eval_INT_SUB env a b i j h g

theorem absE {i : Int} (h : Eval env a (INT i)) :
    Eval env (Let (some (mlit "k")) a
      (If (App (Test (Compare Lt) IntT) [Var (Short (mlit "k")), Lit (IntLit 0)])
        (App (Arith ast.Sub IntT) [Lit (IntLit 0), Var (Short (mlit "k"))]) (Var (Short (mlit "k")))))
      (NUM (Num (ABS i))) := Eval_Num_ABS env a i h

theorem unitE : Eval env (Con none []) (UNIT_TYPE ()) := Eval_Val_UNIT env

/-! tactics -/

/-- side conditions of the rules -/
macro "cert_side" : tactic => `(tactic| first | assumption | decide | omega | (simp at *; omega))

/-- use a hint (an arrow certificate or an induction hypothesis) for a function value -/
macro "cert_fn" h:term : tactic => `(tactic| first
  | cert_exact $h | cert_exact (arr1 $h :) | cert_exact (arr2 $h :) | cert_exact (arr3 $h :)
  | cert_exact (arr4 $h :) | cert_exact (arr5 $h :) | cert_exact (arr6 $h :))

/-- constructor rules; files add the rules of their types with `macro_rules` -/
syntax "cert_con" : tactic
macro_rules | `(tactic| cert_con) => `(tactic| apply nilE rfl)
macro_rules | `(tactic| cert_con) => `(tactic| apply consE rfl)
macro_rules | `(tactic| cert_con) => `(tactic| apply pairE)

syntax "cert_syn" "[" term,* "]" : tactic
/-- an application whose function is a variable: the function value is explained by an assumption
  or by the one given hint; the arguments may use all hints -/
syntax "cert_app" "[" term,* "]" "[" term,* "]" : tactic
macro_rules
  | `(tactic| cert_app [] [$hs,*]) => `(tactic| first
      | (apply apE; cert_app [] [$hs,*]; cert_syn [$hs,*])
      | (apply varE rfl; first | assumption | cert_exact arr1 (by assumption) | cert_exact arr2 (by assumption)))
  | `(tactic| cert_app [$h] [$hs,*]) => `(tactic| first
      | (apply apE; cert_app [$h] [$hs,*]; cert_syn [$hs,*])
      | (apply varE rfl; cert_fn $h))
macro_rules
  | `(tactic| cert_syn [$hs,*]) => do
    let gs ← hs.getElems.mapM fun h => `(tactic| cert_fn $h)
    let alts ← gs.mapM fun g => `(Lean.Parser.Tactic.tacticSeq| $g:tactic)
    let apps ← hs.getElems.mapM fun h => `(Lean.Parser.Tactic.tacticSeq| cert_app [$h] [$hs,*])
    `(tactic| first
      | (apply varE rfl; first | assumption | cert_exact arr1 (by assumption) | cert_exact arr2 (by assumption) $[| $alts]*)
      | (exact trueE)
      | (exact falseE)
      | (exact litNum _ (by decide))
      | (exact strE _)
      | (cert_app [] [$hs,*])
      $[| $apps]*
      | (cert_con <;> cert_syn [$hs,*])
      | (apply numAdd <;> cert_syn [$hs,*])
      | (apply numMul <;> cert_syn [$hs,*])
      | (focus (apply numSub; rotate_left 1; cert_syn [$hs,*]; cert_syn [$hs,*]; cert_side))
      | (focus (apply divE; cert_syn [$hs,*]; cert_syn [$hs,*]; cert_side))
      | (focus (apply modE; cert_syn [$hs,*]; cert_syn [$hs,*]; cert_side))
      | (exact charE _)
      | (exact unitE)
      | (apply ordE; cert_syn [$hs,*])
      | (focus (apply chrE; cert_syn [$hs,*]; cert_side))
      | (apply charEq <;> cert_syn [$hs,*])
      | (apply charLe <;> cert_syn [$hs,*])
      | (apply strlenE; cert_syn [$hs,*])
      | (focus (apply strsubE; cert_syn [$hs,*]; cert_syn [$hs,*]; cert_side))
      | (focus (apply substrE; cert_syn [$hs,*]; cert_syn [$hs,*]; cert_syn [$hs,*]; cert_side))
      | (apply implodeE; cert_syn [$hs,*])
      | (apply concatE; cert_syn [$hs,*])
      | (apply absE; cert_syn [$hs,*])
      | (apply numLe <;> cert_syn [$hs,*])
      | (apply numLt <;> cert_syn [$hs,*])
      | (apply numGe <;> cert_syn [$hs,*])
      | (apply numGt <;> cert_syn [$hs,*])
      | (apply numEq <;> cert_syn [$hs,*])
      | (apply strEq <;> cert_syn [$hs,*])
      | (apply appendE <;> cert_syn [$hs,*])
      | (apply andE <;> cert_syn [$hs,*])
      | (apply orE <;> cert_syn [$hs,*])
      | (apply notE; cert_syn [$hs,*])
      | (exact intE _)
      | (apply intLe <;> cert_syn [$hs,*])
      | (apply intLt <;> cert_syn [$hs,*])
      | (apply intSub <;> cert_syn [$hs,*])
      | fail "cert_syn: no rule")

/-- evaluate along matches and conditionals; the remaining goals are equations of results -/
syntax "cert_go" "[" term,* "]" : tactic
macro_rules
  | `(tactic| cert_go [$hs,*]) => do
    -- the name is visible to the user of the tactic
    let hc := Lean.mkIdent `hcond
    `(tactic| first
      | (refine matV rfl rfl ?_; cert_go [$hs,*])
      | (focus (apply ifE; cert_syn [$hs,*]; all_goals (intro $hc:ident; first | contradiction | cert_go [$hs,*])))
      | (apply letE; cert_syn [$hs,*]; intro wlet hlet; first
          | (obtain ⟨wl1, wl2, hlp, hl1, hl2⟩ := hlet; subst hlp; cert_go [$hs,*])
          | cert_go [$hs,*])
      | (apply congrE; cert_syn [$hs,*])
      | fail "cert_go: no rule")

end Aux.M7PartE
