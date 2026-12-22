import CakeML.Translator.MlTranslator

noncomputable section
namespace Aux.M7PartC
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog
open ml_translator hiding Eq And
open Aux.M5PartA

variable {α β : Type} {A : α → v → Prop} {B : β → v → Prop} {f : α → β}
  {env : sem_env v} {n : mlstring} {e : exp} {P : v → Prop}

theorem closure (h : ∀ x w, A x w → Eval (write n w env) e (B (f x))) :
    Arrow A B f (Closure env n e) :=
  funIff.mp (Eval_Fun _ _ _ _ _ _ (fun w x => h x w))

-- Use decidable equality on the underlying character lists for closed name lookups.
local instance : DecidableEq mlstring
  | .implode a, .implode b => decidable_of_iff (a = b) (by simp)

def findName {γ : Type} (n : mlstring) : List (mlstring × γ) → Option γ
  | [] => none
  | (k,x) :: xs => if k = n then some x else findName n xs

def getName {γ : Type} (ns : «namespace» mlstring mlstring γ) (n : mlstring) :=
  match ns with
  | .Bind xs _ => findName n xs

theorem lookup {γ : Type} (ns : «namespace» mlstring mlstring γ) (n : mlstring) :
    nsLookup ns (Short n) = getName ns n := by
  cases ns with
  | Bind xs ms =>
    simp only [nsLookup, getName]
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      cases p
      simp only [ALOOKUP, findName, ih]

theorem variableEval {w : v} (hw : P w) (h : getName env.v n = some w) :
    Eval env (Var (Short n)) P :=
  varIff.mpr ⟨w, (lookup _ _).trans h, hw⟩

def checkPat (env : sem_env v) (rs : store v) (w : v) (p : pat) :=
  match p, w with
  | Pcon (some (Short k)) ps, Conv (some (TypeStamp m i j)) vs =>
    match getName env.c k with
    | some (l, TypeStamp a b c) =>
      if b = i ∧ ps.length = l then
        if a = m ∧ c = j then
          if vs.length = l then pmatch_list env.c rs ps vs [] else Match_type_error
        else No_match
      else Match_type_error
    | _ => Match_type_error
  | Pcon none ps, Conv none vs =>
      if ps.length = vs.length then pmatch_list env.c rs ps vs [] else Match_type_error
  | _, _ => Match_type_error

theorem checkPat_sound (rs : store v) (w : v) (p : pat)
    (h : checkPat env rs w p ≠ Match_type_error) :
    pmatch env.c rs p w [] = checkPat env rs w p := by
  unfold checkPat at *
  split at h <;> simp_all only [ne_eq, not_true_eq_false]
  · rename_i k ps m i j vs
    rw [pmatch, lookup]
    split at h <;> simp_all only [not_true_eq_false]
    rename_i l a b c he
    simp only [same_type, same_ctor, stamp.TypeStamp.injEq, LENGTH]
    split <;> rename_i hx
    · rw [hx.1]
      simp
    · simp_all
  · rw [pmatch]

def valid (p : pat) : Bool := (pat_bindings p).Nodup

def ready (env : sem_env v) (rs : store v) (w : v) : List (pat × exp) → Bool
  | [] => true
  | (p,_) :: ps =>
    match checkPat env rs w p with
    | Match_type_error => false
    | _ => ready env rs w ps

def selectCase (env : sem_env v) (rs : store v) (w : v) :
    List (pat × exp) → Option (List (varN × v) × exp)
  | [] => none
  | (p,d) :: ps =>
    if valid p then
      match checkPat env rs w p with
      | Match xs => some (xs,d)
      | No_match => selectCase env rs w ps
      | Match_type_error => none
    else none

def push (env : sem_env v) (xs : List (varN × v)) :=
  {env with v := nsAppend (alist_to_ns xs) env.v}

theorem ready_sound (rs : store v) (w : v) (ps : List (pat × exp))
    (h : ready env rs w ps) : can_pmatch_all env.c rs (MAP Prod.fst ps) w := by
  induction ps with
  | nil => trivial
  | cons hd ps ih =>
    obtain ⟨p,d⟩ := hd
    rw [ready] at h
    have hn : checkPat env rs w p ≠ Match_type_error := by intro he; rw [he] at h; contradiction
    simp only [MAP, List.map_cons, can_pmatch_all]
    rw [checkPat_sound rs w p hn, if_neg hn]
    apply ih
    cases he : checkPat env rs w p <;> simp_all

theorem selected (s : state Unit) (w : v) (ps : List (pat × exp)) {xs d}
    (h : selectCase env s.refs w ps = some (xs,d)) :
    evaluate_match s env w ps bind_exn_v = evaluate s (push env xs) [d] := by
  induction ps with
  | nil => contradiction
  | cons hd ps ih =>
    obtain ⟨p,b⟩ := hd
    rw [selectCase] at h
    split at h <;> try contradiction
    rename_i hv
    have hd : ALL_DISTINCT (pat_bindings p) := by
      simp [valid] at hv
      generalize pat_bindings p = l at *
      clear h ih
      induction l <;> simp_all [ALL_DISTINCT]
    have hn : checkPat env s.refs w p ≠ Match_type_error := by intro he; rw [he] at h; contradiction
    rw [evaluate_match_def.2, if_pos hd, checkPat_sound _ _ _ hn]
    cases he : checkPat env s.refs w p <;> rw [he] at h
    · exact ih h
    · contradiction
    · cases h; rfl

theorem matchVar {w : v} {ps : List (pat × exp)} {xs d}
    (h : getName env.v n = some w)
    (ok : ∀ rs, ready env rs w ps = true)
    (sel : ∀ rs, selectCase env rs w ps = some (xs,d))
    (body : Eval (push env xs) d P) :
    Eval env (Mat (Var (Short n)) ps) P := by
  apply matEval (variableEval (P := fun y => y = w) rfl h)
  rintro _ rfl s
  exact ⟨ready_sound _ _ _ (ok _), _, _, body, fun j => selected _ _ _ (sel _)⟩

theorem recur {k : mlstring} {U : v → Prop}
    (h : ∀ w, U w → Eval (write n w (write k (Recclosure env [(k,n,e)] k) env)) e P) :
    AppReturns U (Recclosure env [(k,n,e)] k) P := by
  rw [AppReturns_thm]
  intro w hw
  refine ⟨write n w (write k (Recclosure env [(k,n,e)] k) env), e, ?_, fun rs po => ?_⟩
  · simp [do_opapp, ALL_DISTINCT, MAP, find_recfun, build_rec_env, FOLDR, write]
  · obtain ⟨y,m,p,h₁,h₂⟩ := h w hw rs po
    exact ⟨m,p,y,h₁,h₂⟩

theorem call {x : v} {U : v → Prop} {a : exp} (hf : AppReturns U x P)
    (hn : getName env.v n = some x) (ha : Eval env a U) :
    Eval env (App Opapp [Var (Short n),a]) P :=
  Eval_Arrow (fun (_ : Unit) => U) (fun (_ : Unit) => P) id _ _ _ ()
    (variableEval (fun _ => hf) hn) ha

theorem nilEval (a : α → v → Prop)
    (h : getName env.c (mlit "[]") = some (0,TypeStamp (mlit "[]") 1 0)) :
    Eval env (Con (some (Short (mlit "[]"))) []) (LIST_TYPE a []) :=
  listNil a ((lookup _ _).trans h)

theorem consEval {x : α} {xs : List α} {a b : exp}
    (h : getName env.c (mlit "::") = some (2,TypeStamp (mlit "::") 1 1))
    (g : Eval env a (A x)) (f : Eval env b (LIST_TYPE A xs)) :
    Eval env (Con (some (Short (mlit "::"))) [a,b]) (LIST_TYPE A (x::xs)) :=
  listCons ((lookup _ _).trans h) g f

theorem conTwo {m : mlstring} {s : stamp} {a b : exp} {U V : v → Prop}
    (h : getName env.c m = some (2,s))
    (ha : Eval env a U) (hb : Eval env b V)
    (g : ∀ x y, U x → V y → P (Conv (some s) [x,y])) :
    Eval env (Con (some (Short m)) [a,b]) P := by
  refine Eval_Con env P (Short m) [(U,a),(V,b)] s ⟨(lookup _ _).trans h, ?_, ?_⟩
  · exact ⟨ha,hb,trivial⟩
  · rintro (_ | ⟨x, _ | ⟨y, _ | _⟩⟩) hu <;> simp [LIST_REL] at hu
    exact g _ _ hu.1 hu.2

def inModule (env : sem_env v) (m n : mlstring) : Option v :=
  match env.v with
  | .Bind _ ms => (findName m ms).bind (fun e => getName e n)

theorem moduleEval {w : v} {m : mlstring} (hw : P w) (h : inModule env m n = some w) :
    Eval env (Var (Long m (Short n))) P := by
  refine varIff.mpr ⟨w, ?_, hw⟩
  unfold inModule at h
  cases he : env.v with
  | Bind xs ms =>
    rw [he] at h
    rw [nsLookup]
    have hm := lookup (Bind ms ([] : List (mlstring × «namespace» mlstring mlstring _))) m
    rw [nsLookup, getName] at hm
    rw [hm]
    cases eq : findName m ms <;> simp_all only [Option.bind, lookup]

theorem applyArg {a b : exp} {x : α} (hf : Eval env a (Arrow A B f))
    (hx : Eval env b (A x)) : Eval env (App Opapp [a,b]) (B (f x)) :=
  Eval_Arrow _ _ _ _ _ _ _ hf hx

def Arr (U V : v → Prop) (w : v) := AppReturns U w V

theorem funStep {U : v → Prop} (h : ∀ w, U w → Eval (write n w env) e P) :
    Eval env (Fun n e) (Arr U P) :=
  funIff.mpr (closure (A := fun (_ : Unit) => U) (B := fun _ => P)
    (f := id) (fun _ => h) ())

theorem appStep {a b : exp} {U : v → Prop} (hf : Eval env a (Arr U P))
    (hx : Eval env b U) : Eval env (App Opapp [a,b]) P :=
  Eval_Arrow (fun (_ : Unit) => U) (fun (_ : Unit) => P) id _ _ _ ()
    (weaken hf (fun _ h _ => h)) hx

theorem allArgs [Nonempty α] {U : v → Prop} {W : α → v → Prop} {w : v}
    (h : ∀ x, Arr U (W x) w) : Arr U (fun y => ∀ x, W x y) w := by
  intro y hy rs po
  by_cases hn : Nonempty α
  · obtain ⟨x⟩ := hn
    obtain ⟨e,d,m,p,z,he,hz,_⟩ := h x y hy rs po
    refine ⟨e,d,m,p,z,he,hz,fun t => ?_⟩
    obtain ⟨e',d',m',p',z',he',hz',hw⟩ := h t y hy rs po
    rw [he] at he'
    cases he'
    exact (eval_rel_11 _ _ _ _ _ _ _ ⟨hz,hz'⟩).2.symm ▸ hw
  · contradiction

theorem arrow3 {γ δ : Type} [Nonempty β] [Nonempty γ]
    {C : γ → v → Prop} {D : δ → v → Prop} {g : α → β → γ → δ} {w : v}
    (h : ∀ x y z, Arr (A x) (Arr (B y) (Arr (C z) (D (g x y z)))) w) :
    Arrow A (Arrow B (Arrow C D)) g w := by
  intro x
  apply allArgs (W := fun y => Arr (B y) (Arrow C D (g x y)))
  intro y
  have hh := allArgs (W := fun z => Arr (B y) (Arr (C z) (D (g x y z)))) (h x y)
  intro u hu rs po
  obtain ⟨e,d,m,p,t,he,hz,ht⟩ := hh u hu rs po
  exact ⟨e,d,m,p,t,he,hz,allArgs (W := fun z => Arr (C z) (D (g x y z))) ht⟩

theorem branch {a b c : exp} {p : Prop} [Decidable p] {x y : α}
    (h : Eval env a (BOOL p)) (l : p → Eval env b (A x)) (r : ¬p → Eval env c (A y)) :
    Eval env (If a b c) (A (if p then x else y)) := by
  have he := Eval_If env a b c True p (¬p) p A x y ⟨fun _ => h,l,r⟩ ⟨trivial,id,id⟩
  split <;> simp_all

theorem pairEval {a b : exp} {x : α} {y : β}
    (ha : Eval env a (A x)) (hb : Eval env b (B y)) :
    Eval env (Con none [a,b]) (PAIR_TYPE A B (x,y)) := by
  refine Eval_Con_NONE env _ [(A x,a),(B y,b)] ⟨⟨ha,hb,trivial⟩,?_⟩
  rintro (_ | ⟨u, _ | ⟨t, _ | _⟩⟩) hu <;> simp [LIST_REL] at hu
  exact ⟨u,t,rfl,hu⟩

theorem restrictArg {a : exp} {x : α} (h : Eval env a (A x)) :
    Eval env a (ml_translator.Eq A x x) := weaken h (fun _ hw => ⟨rfl,hw⟩)

theorem conZero {s : stamp} (h : getName env.c n = some (0,s)) (g : P (Conv (some s) [])) :
    Eval env (Con (some (Short n)) []) P := by
  refine Eval_Con env P (Short n) [] s ⟨(lookup _ _).trans h, trivial, ?_⟩
  rintro (_ | _) hu
  · exact g
  · contradiction

end Aux.M7PartC
