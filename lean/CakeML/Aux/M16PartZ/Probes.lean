import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Encoders.Mips.MipsTarget
import CakeML.Aux.PartA.Basic

noncomputable section
namespace Aux.M16PartZ
open Classical HOL semanticPrimitives mlstring ml_prog «namespace» ast
open ml_translator hiding Eq And
open Aux.M5PartA
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

abbrev Key := Nat × stamp
abbrev Name := «namespace».id modN conN

def Supports (c : env_ctor) (ks : List Key) : Prop :=
  ∀ k ∈ ks, ∃ n, nsLookup c n = some k

theorem Supports.left {c : env_ctor} {xs ys : List Key} (h : Supports c (xs ++ ys)) :
    Supports c xs := fun k hk => h k (List.mem_append_left _ hk)

theorem Supports.right {c : env_ctor} {xs ys : List Key} (h : Supports c (xs ++ ys)) :
    Supports c ys := fun k hk => h k (List.mem_append_right _ hk)

-- Each new constructor is stored at the root, with the previous dictionary below it.
def dict : List Key → env_ctor
  | [] => .Bind [] []
  | k :: ks => .Bind [(mlit "", k)] [(mlit "", dict ks)]

theorem dictSupports (ks : List Key) : Supports (dict ks) ks := by
  induction ks with
  | nil => simp [Supports]
  | cons k ks ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨.Short (mlit ""), by simp [dict, nsLookup, ALOOKUP]⟩
    · obtain ⟨n,hn⟩ := ih x hm
      exact ⟨.Long (mlit "") n, by simp [dict, nsLookup, ALOOKUP, hn]⟩

def Reads (c : env_ctor) (e : exp) (u : v) (P : Prop) : Prop :=
  ∀ env : sem_env v, env.c = c → nsLookup env.v (.Short (mlit "")) = some u → Eval env e (BOOL P)

def yesNo (i : Int) : exp := .App (.Test .Equal .IntT) [.Lit (.IntLit i), .Lit (.IntLit 0)]

theorem yesNoEval (env : sem_env v) (i : Int) : Eval env (yesNo i) (BOOL (i = 0)) :=
  Eval_INT_EQ env _ _ i 0 (litEval rfl) (litEval rfl)

theorem yesEval (env : sem_env v) : Eval env (yesNo 0) (BOOL True) := by
  simpa using yesNoEval env 0

theorem noEval (env : sem_env v) : Eval env (yesNo 1) (BOOL False) := by
  simpa using yesNoEval env 1

def probe (n : Name) (ps : List pat) (e : exp) :=
  Mat (Var (.Short (mlit ""))) [(.Pcon (some n) ps, e), (.Pany, yesNo 1)]

variable {c : env_ctor} {n : Name} {ps : List pat} {e : exp} {u : v} {p : Prop}

theorem miss {s t : mlstring} {i j k : Nat} {vs : List v}
    (hn : nsLookup c n = some (ps.length, TypeStamp s i j)) (hne : j ≠ k)
    (hd : ALL_DISTINCT (pat_bindings (.Pcon (some n) ps))) :
    Reads c (probe n ps e) (Conv (some (TypeStamp t i k)) vs) False := by
  intro env hc hv
  apply matEval (Eval_Var_general env (fun z => z = _) _ rfl _ hv)
  rintro _ rfl st
  have hm (rs : store v) :
      pmatch env.c rs (.Pcon (some n) ps) (Conv (some (TypeStamp t i k)) vs) [] = No_match := by
    simp [pmatch, hc, hn, same_type, same_ctor, hne, LENGTH]
  constructor
  · simp only [MAP, List.map_cons, List.map_nil, can_pmatch_all, hm]
    simp [pmatch]
  · refine ⟨_, _, noEval env, ?_⟩
    intro m
    rw [evaluate.evaluate_match, if_pos hd, hm]
    simp [evaluate.evaluate_match, pmatch, pat_bindings, ALL_DISTINCT]
    cases env with | mk a b => cases a <;> rfl

theorem hit {s : mlstring} {i j : Nat} {vs : List v} {bs : List (varN × v)}
    (hn : nsLookup c n = some (ps.length, TypeStamp s i j))
    (hl : vs.length = ps.length)
    (hd : ALL_DISTINCT (pat_bindings (.Pcon (some n) ps)))
    (hp : ∀ rs, pmatch_list c rs ps vs [] = Match bs)
    (he : ∀ env : sem_env v, env.c = c →
      Eval {env with v := nsAppend (alist_to_ns bs) env.v} e (BOOL p)) :
    Reads c (probe n ps e) (Conv (some (TypeStamp s i j)) vs) p := by
  intro env hc hv
  apply matEval (Eval_Var_general env (fun z => z = _) _ rfl _ hv)
  rintro _ rfl st
  have hm (rs : store v) :
      pmatch env.c rs (.Pcon (some n) ps) (Conv (some (TypeStamp s i j)) vs) [] = Match bs := by
    simp [pmatch, hc, hn, same_type, same_ctor, LENGTH, hl, hp]
  constructor
  · simp only [MAP, List.map_cons, List.map_nil, can_pmatch_all, hm]
    simp [pmatch]
  · refine ⟨_, _, he env hc, ?_⟩
    intro m
    rw [evaluate.evaluate_match, if_pos hd, hm]

theorem boundRead (h : Reads c e u p) (env : sem_env v) (hc : env.c = c) :
    Eval {env with v := nsAppend (alist_to_ns [(mlit "",u)]) env.v} e (BOOL p) := by
  apply h
  · exact hc
  cases env with | mk a b => cases a <;> simp [nsAppend, alist_to_ns, nsLookup, ALOOKUP]

def both (a b : exp) := If a b (yesNo 1)

theorem readsBoth {a b : exp} {q : Prop} (h : Reads c a u p) (g : Reads c b u q) :
    Reads c (both a b) u (p ∧ q) := by
  intro env hc hv
  apply ifBool (h env hc hv)
  · intro hp; simpa [hp] using g env hc hv
  · intro hp; simpa [hp] using noEval env

theorem readsFalse {a b : exp} (h : Reads c a u False) :
    Reads c (both a b) u False := by
  intro env hc hv
  exact ifBool (h env hc hv) False.elim (fun _ => noEval env)

def Detect {α : Type} (R : α → v → Prop) (f : α → α) (x : α) : Prop :=
  ∃ ks : List Key, ∀ c, Supports c ks → ∃ e, ∀ y u, R y u → Reads c e u (f x = f y)

def Covers {α : Type} (f : α → α) : Prop := ∃ xs : List α, ∀ x, f x ∈ xs

theorem keyHead {key : Key} {ks : List Key} (h : Supports c (key :: ks)) :
    ∃ n, nsLookup c n = some key := h key (by simp)

theorem keyTail {key : Key} {ks : List Key} (h : Supports c (key :: ks)) :
    Supports c ks := fun k hk => h k (List.mem_cons.mpr (.inr hk))

def check0 (n : Name) : exp :=
  probe n [] (yesNo 0)

theorem miss0 {s t : mlstring} {i j k : Nat} {vs : List v}
    (hn : nsLookup c n = some (0, TypeStamp s i j)) (hne : j ≠ k) :
    Reads c (check0 n) (Conv (some (TypeStamp t i k)) vs) False := by
  exact miss hn hne (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])

theorem hit0 {s : mlstring} {i j : Nat}
    (hn : nsLookup c n = some (0, TypeStamp s i j))
     :
    Reads c (check0 n) (Conv (some (TypeStamp s i j)) []) (True) := by
  exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings]) (fun _ => rfl)
    (fun _ _ => yesEval _)

def check1 (n : Name) (e1 : exp) : exp :=
  (probe n [.Pvar (mlit "")] e1)

theorem miss1 {s t : mlstring} {i j k : Nat} {vs : List v} {e1 : exp}
    (hn : nsLookup c n = some (1, TypeStamp s i j)) (hne : j ≠ k) :
    Reads c (check1 n e1) (Conv (some (TypeStamp t i k)) vs) False := by
  exact miss hn hne (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])

theorem hit1 {s : mlstring} {i j : Nat}
    {u1 : v} {e1 : exp} {p1 : Prop}
    (hn : nsLookup c n = some (1, TypeStamp s i j))
    (h1 : Reads c e1 u1 p1) :
    Reads c (check1 n e1) (Conv (some (TypeStamp s i j)) [u1]) (p1) := by
  exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])
      (fun _ => rfl) (boundRead h1)

def check2 (n : Name) (e1 e2 : exp) : exp :=
  (both (probe n [.Pvar (mlit ""), .Pany] e1)
    (probe n [.Pany, .Pvar (mlit "")] e2))

theorem miss2 {s t : mlstring} {i j k : Nat} {vs : List v} {e1 e2 : exp}
    (hn : nsLookup c n = some (2, TypeStamp s i j)) (hne : j ≠ k) :
    Reads c (check2 n e1 e2) (Conv (some (TypeStamp t i k)) vs) False := by
  apply readsFalse
  exact miss hn hne (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])

theorem hit2 {s : mlstring} {i j : Nat}
    {u1 u2 : v} {e1 e2 : exp} {p1 p2 : Prop}
    (hn : nsLookup c n = some (2, TypeStamp s i j))
    (h1 : Reads c e1 u1 p1) (h2 : Reads c e2 u2 p2) :
    Reads c (check2 n e1 e2) (Conv (some (TypeStamp s i j)) [u1, u2]) (p1 ∧ p2) := by
  apply readsBoth
  · exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])
      (fun _ => rfl) (boundRead h1)
  · exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])
      (fun _ => rfl) (boundRead h2)

def check3 (n : Name) (e1 e2 e3 : exp) : exp :=
  (both (probe n [.Pvar (mlit ""), .Pany, .Pany] e1)
    (both (probe n [.Pany, .Pvar (mlit ""), .Pany] e2)
    (probe n [.Pany, .Pany, .Pvar (mlit "")] e3)))

theorem miss3 {s t : mlstring} {i j k : Nat} {vs : List v} {e1 e2 e3 : exp}
    (hn : nsLookup c n = some (3, TypeStamp s i j)) (hne : j ≠ k) :
    Reads c (check3 n e1 e2 e3) (Conv (some (TypeStamp t i k)) vs) False := by
  apply readsFalse
  exact miss hn hne (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])

theorem hit3 {s : mlstring} {i j : Nat}
    {u1 u2 u3 : v} {e1 e2 e3 : exp} {p1 p2 p3 : Prop}
    (hn : nsLookup c n = some (3, TypeStamp s i j))
    (h1 : Reads c e1 u1 p1) (h2 : Reads c e2 u2 p2) (h3 : Reads c e3 u3 p3) :
    Reads c (check3 n e1 e2 e3) (Conv (some (TypeStamp s i j)) [u1, u2, u3]) (p1 ∧ p2 ∧ p3) := by
  apply readsBoth
  · exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])
      (fun _ => rfl) (boundRead h1)
  apply readsBoth
  · exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])
      (fun _ => rfl) (boundRead h2)
  · exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])
      (fun _ => rfl) (boundRead h3)

def check4 (n : Name) (e1 e2 e3 e4 : exp) : exp :=
  (both (probe n [.Pvar (mlit ""), .Pany, .Pany, .Pany] e1)
    (both (probe n [.Pany, .Pvar (mlit ""), .Pany, .Pany] e2)
    (both (probe n [.Pany, .Pany, .Pvar (mlit ""), .Pany] e3)
    (probe n [.Pany, .Pany, .Pany, .Pvar (mlit "")] e4))))

theorem miss4 {s t : mlstring} {i j k : Nat} {vs : List v} {e1 e2 e3 e4 : exp}
    (hn : nsLookup c n = some (4, TypeStamp s i j)) (hne : j ≠ k) :
    Reads c (check4 n e1 e2 e3 e4) (Conv (some (TypeStamp t i k)) vs) False := by
  apply readsFalse
  exact miss hn hne (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])

theorem hit4 {s : mlstring} {i j : Nat}
    {u1 u2 u3 u4 : v} {e1 e2 e3 e4 : exp} {p1 p2 p3 p4 : Prop}
    (hn : nsLookup c n = some (4, TypeStamp s i j))
    (h1 : Reads c e1 u1 p1) (h2 : Reads c e2 u2 p2) (h3 : Reads c e3 u3 p3) (h4 : Reads c e4 u4 p4) :
    Reads c (check4 n e1 e2 e3 e4) (Conv (some (TypeStamp s i j)) [u1, u2, u3, u4]) (p1 ∧ p2 ∧ p3 ∧ p4) := by
  apply readsBoth
  · exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])
      (fun _ => rfl) (boundRead h1)
  apply readsBoth
  · exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])
      (fun _ => rfl) (boundRead h2)
  apply readsBoth
  · exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])
      (fun _ => rfl) (boundRead h3)
  · exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])
      (fun _ => rfl) (boundRead h4)

def check5 (n : Name) (e1 e2 e3 e4 e5 : exp) : exp :=
  (both (probe n [.Pvar (mlit ""), .Pany, .Pany, .Pany, .Pany] e1)
    (both (probe n [.Pany, .Pvar (mlit ""), .Pany, .Pany, .Pany] e2)
    (both (probe n [.Pany, .Pany, .Pvar (mlit ""), .Pany, .Pany] e3)
    (both (probe n [.Pany, .Pany, .Pany, .Pvar (mlit ""), .Pany] e4)
    (probe n [.Pany, .Pany, .Pany, .Pany, .Pvar (mlit "")] e5)))))

theorem miss5 {s t : mlstring} {i j k : Nat} {vs : List v} {e1 e2 e3 e4 e5 : exp}
    (hn : nsLookup c n = some (5, TypeStamp s i j)) (hne : j ≠ k) :
    Reads c (check5 n e1 e2 e3 e4 e5) (Conv (some (TypeStamp t i k)) vs) False := by
  apply readsFalse
  exact miss hn hne (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])

theorem hit5 {s : mlstring} {i j : Nat}
    {u1 u2 u3 u4 u5 : v} {e1 e2 e3 e4 e5 : exp} {p1 p2 p3 p4 p5 : Prop}
    (hn : nsLookup c n = some (5, TypeStamp s i j))
    (h1 : Reads c e1 u1 p1) (h2 : Reads c e2 u2 p2) (h3 : Reads c e3 u3 p3) (h4 : Reads c e4 u4 p4) (h5 : Reads c e5 u5 p5) :
    Reads c (check5 n e1 e2 e3 e4 e5) (Conv (some (TypeStamp s i j)) [u1, u2, u3, u4, u5]) (p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5) := by
  apply readsBoth
  · exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])
      (fun _ => rfl) (boundRead h1)
  apply readsBoth
  · exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])
      (fun _ => rfl) (boundRead h2)
  apply readsBoth
  · exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])
      (fun _ => rfl) (boundRead h3)
  apply readsBoth
  · exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])
      (fun _ => rfl) (boundRead h4)
  · exact hit hn rfl (by simp [ALL_DISTINCT, pat_bindings, pats_bindings, MEM])
      (fun _ => rfl) (boundRead h5)

end Aux.M16PartZ
