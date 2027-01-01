import CakeML.Translator.MlTranslator

noncomputable section
open Classical
namespace Aux.M5PartC
open HOL

variable {α : Type}

theorem part_ok (p : α → Prop) (xs a b : List α)
    (ha : ∀ z ∈ a, p z) (hb : ∀ z ∈ b, ¬ p z) :
    let r := PART p xs a b
    (xs ++ a ++ b).Perm (r.1 ++ r.2) ∧ (∀ z ∈ r.1, p z) ∧ (∀ z ∈ r.2, ¬ p z) := by
  induction xs generalizing a b with
  | nil => exact ⟨List.Perm.refl _,ha,hb⟩
  | cons x xs ih =>
    rw [PART]
    split
    next h =>
      obtain ⟨hp,h1,h2⟩ := ih (x::a) b (by simp [h]; exact ha) hb
      refine ⟨?_,h1,h2⟩
      exact ((List.perm_middle (a := x) (l₁ := xs) (l₂ := a)).symm.append_right b).trans hp
    next h =>
      obtain ⟨hp,h1,h2⟩ := ih a (x::b) ha (by simp [h]; exact hb)
      refine ⟨?_,h1,h2⟩
      exact (List.perm_middle (a := x) (l₁ := xs ++ a) (l₂ := b)).symm.trans hp

theorem quicksort_ok (r : α → α → Prop) (ht : transitive r) (ho : total r) (xs : List α) :
    xs.Perm (QSORT r xs) ∧ (QSORT r xs).Pairwise r := by
  induction xs using QSORT.induct r with
  | case1 => simp [QSORT]
  | case2 x xs part h1 h2 =>
    let a := (PARTITION (fun y => r y x) xs).1
    let b := (PARTITION (fun y => r y x) xs).2
    have h : xs.Perm (a ++ b) ∧ (∀ z ∈ a, r z x) ∧ (∀ z ∈ b, ¬ r z x) := by
      simpa [a,b,PARTITION] using part_ok (fun y => r y x) xs [] [] (by simp) (by simp)
    rw [QSORT]
    change (x :: xs).Perm (QSORT r a ++ [x] ++ QSORT r b) ∧ _
    rw [List.append_assoc]
    have ha (y) (hy : y ∈ QSORT r a) := h.2.1 y (h1.1.mem_iff.mpr hy)
    have hb (y) (hy : y ∈ QSORT r b) := (ho x y).resolve_right (h.2.2 y (h2.1.mem_iff.mpr hy))
    constructor
    · exact ((h.1.trans (h1.1.append h2.1)).cons x).trans List.perm_middle.symm
    · change (QSORT r a ++ x :: QSORT r b).Pairwise r
      rw [List.pairwise_append]
      refine ⟨h1.2,List.pairwise_cons.mpr ⟨hb,h2.2⟩,?_⟩
      intro u hu v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ha _ hu
      · exact ht _ _ _ (ha _ hu) (hb _ hv)

theorem perm_hol {xs ys : List α} (h : xs.Perm ys) : PERM xs ys := by
  intro x
  induction h with
  | nil => rfl
  | cons y _ ih => simp [FILTER,ih]
  | swap a b l => by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all [FILTER]
  | trans _ _ ha hb => exact ha.trans hb

theorem sorted_hol {r : α → α → Prop} {xs : List α} (h : xs.Pairwise r) : SORTED r xs := by
  induction h with
  | nil => trivial
  | @cons x xs hx _ ih =>
    cases xs with
    | nil => trivial
    | cons y l => exact ⟨hx y (by simp),ih⟩

open mlstring ast «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And

def Ap (P Q : v → Prop) (u : v) := AppReturns P u Q

theorem ev_app {P Q : v → Prop} {e : sem_env v} {x y : exp}
    (h : Eval e x (Ap P Q)) (g : Eval e y P) : Eval e (App Opapp [x,y]) Q := by
  refine Eval_Arrow (fun _ : Unit => P) (fun _ : Unit => Q) id e x y () ?_ g
  intro rs po
  obtain ⟨u,m,o,he,hu⟩ := h rs po
  exact ⟨u,m,o,he,fun _ => hu⟩

theorem ev_var {e : sem_env v} {n : mlstring} {P : v → Prop} {x}
    (h : lookup_var n e = some x) (g : P x) : Eval e (Var (Short n)) P :=
  (Eval_Var ..).mpr ⟨x,h,g⟩

theorem ev_lam {e : sem_env v} {n : mlstring} {x : exp} {P Q : v → Prop}
    (h : ∀ u, P u → Eval (write n u e) x Q) : Eval e (Fun n x) (Ap P Q) := by
  intro rs po
  obtain ⟨u,m,o,he,hu⟩ := Eval_Fun (fun _ : Unit => P) (fun _ : Unit => Q) id e n x
    (fun v _ => h v) rs po
  exact ⟨u,m,o,he,hu ()⟩

theorem ev_rec {e : sem_env v} {n arg : mlstring} {x : exp} {P Q : v → Prop}
    (h : ∀ u, P u → Eval (write arg u (write n (Recclosure e [(n,arg,x)] n) e)) x Q) :
    Ap P Q (Recclosure e [(n,arg,x)] n) := by
  intro v hv rs po
  obtain ⟨u,m,o,he,hu⟩ := h v hv rs po
  refine ⟨_,_,m,o,u,?_,he,hu⟩
  simp [do_opapp,find_recfun,ALL_DISTINCT,MAP,build_rec_env,FOLDR,write]

theorem ev_cl {e : sem_env v} {arg : mlstring} {x : exp} {P Q : v → Prop}
    (h : ∀ u, P u → Eval (write arg u e) x Q) :
    Ap P Q (Closure e arg x) := by
  intro v hv rs po
  obtain ⟨u,m,o,he,hu⟩ := h v hv rs po
  exact ⟨_,_,m,o,u,rfl,he,hu⟩

def Lists (e : sem_env v) :=
  lookup_cons (Short (mlit "[]")) e = some (0,TypeStamp (mlit "[]") 1 0) ∧
  lookup_cons (Short (mlit "::")) e = some (2,TypeStamp (mlit "::") 1 1)

theorem lists_write {e : sem_env v} (n x) (h : Lists e) : Lists (write n x e) := h

variable {A : α → v → Prop} {e : sem_env v}

theorem ev_nil (h : Lists e) : Eval e (Con (some (Short (mlit "[]"))) []) (LIST_TYPE A []) := by
  refine Eval_Con _ _ _ [] _ ⟨h.1,trivial,?_⟩
  intro vs hv
  cases vs <;> simp_all [LIST_REL,LIST_TYPE]

theorem ev_cons {x y : exp} {v : α} {xs : List α} (h : Lists e)
    (hx : Eval e x (A v)) (hy : Eval e y (LIST_TYPE A xs)) :
    Eval e (Con (some (Short (mlit "::"))) [x,y]) (LIST_TYPE A (v::xs)) := by
  refine Eval_Con _ _ _ [(A v,x),(LIST_TYPE A xs,y)] _ ⟨h.2,⟨hx,hy,trivial⟩,?_⟩
  rintro (_ | ⟨a, _ | ⟨b, _ | _⟩⟩) hv <;> simp [LIST_REL] at hv
  exact ⟨_,_,rfl,hv⟩

theorem ev_pair {x y : exp} {P Q : v → Prop}
    (hx : Eval e x P) (hy : Eval e y Q) :
    Eval e (Con none [x,y]) (fun z => ∃ a b, z = Conv none [a,b] ∧ P a ∧ Q b) := by
  refine Eval_Con_NONE _ _ [(P,x),(Q,y)] ⟨⟨hx,hy,trivial⟩,?_⟩
  rintro (_ | ⟨a, _ | ⟨b, _ | _⟩⟩) hv <;> simp [LIST_REL] at hv
  exact ⟨_,_,rfl,hv⟩

theorem ev_mat {x y z : exp} {n m : mlstring} {xs : List α} {P : v → Prop}
    (hl : Lists e) (hn : n ≠ m) (hx : Eval e x (LIST_TYPE A xs))
    (hy : xs = [] → Eval e y P)
    (hz : ∀ a as u v, xs = a :: as → A a u → LIST_TYPE A as v →
      Eval (write m v (write n u e)) z P) :
    Eval e (Mat x [(Pcon (some (Short (mlit "[]"))) [],y),
      (Pcon (some (Short (mlit "::"))) [Pvar n,Pvar m],z)]) P := by
  refine IMP_Eval_Mat_cases (β := Unit) (γ := Unit) _ _ _ _ _
    (.inr [(Short (mlit "[]"),[],y,TypeStamp (mlit "[]") 1 0),
           (Short (mlit "::"),[n,m],z,TypeStamp (mlit "::") 1 1)]) ⟨hx,?_,?_,?_⟩
  · simp [ALL_DISTINCT,MAP]
  · simp [good_cons_env,EVERY,pats_bindings,pat_bindings,ALL_DISTINCT,hl.1,hl.2,same_type,HD,hn,Ne.symm hn]
  · intro w hw
    cases xs with
    | nil =>
      rw [LIST_TYPE] at hw
      exact ⟨_,[],_,[],y,hw,List.mem_cons_self,rfl,by simpa [ZIP,write_list] using hy rfl⟩
    | cons a as =>
      obtain ⟨u,v,he,ha,hb⟩ := hw
      exact ⟨_,[u,v],_,[n,m],z,he,List.mem_cons_of_mem _ List.mem_cons_self,rfl,by simpa [ZIP,write_list] using hz a as u v rfl ha hb⟩

theorem ev_mat_pair {x y : exp} {n m : mlstring} {P Q R : v → Prop}
    (hn : n ≠ m) (hx : Eval e x (fun z => ∃ a b, z = Conv none [a,b] ∧ P a ∧ Q b))
    (hy : ∀ a b, P a → Q b → Eval (write m b (write n a e)) y R) :
    Eval e (Mat x [(Pcon none [Pvar n,Pvar m],y)]) R := by
  refine IMP_Eval_Mat_cases (β := Unit) (γ := Unit) (fun _ : Unit => fun z => ∃ a b, z = Conv none [a,b] ∧ P a ∧ Q b) () _ _ _
    (.inl ([n,m],y)) ⟨hx,?_,?_⟩
  · simp [pats_bindings,pat_bindings,ALL_DISTINCT,MAP,hn,Ne.symm hn]
  · rintro w ⟨a,b,he,hp,hq⟩
    exact ⟨(),[a,b],(),he,rfl,by simpa [ZIP,write_list] using hy a b hp hq⟩

theorem ev_if {x y z : exp} {b : Prop} {P Q : v → Prop}
    (hx : Eval e x (BOOL b)) (hy : Eval e y P) (hz : Eval e z Q) :
    Eval e (If x y z) (if b then P else Q) :=
  Eval_If _ _ _ _ True True True b (fun u => u) P Q ⟨fun _ => hx,fun _ => hy,fun _ => hz⟩
    ⟨trivial,fun _ => trivial,fun _ => trivial⟩

theorem ev_let {x y : exp} {n : mlstring} {P Q : v → Prop}
    (hx : Eval e x P) (hy : ∀ u, P u → Eval (write n u e) y Q) :
    Eval e (Let (some n) x y) Q :=
  Eval_Let (fun _ : Unit => P) (fun _ : Unit => Q) id _ _ _ _ () ⟨hx,hy⟩

end Aux.M5PartC

namespace ml_translator_demo
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And


/- HOL4: (∀t_'a_v. OPTION_v t_'a_v NONE = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀t_'a_v a. OPTION_v t_'a_v (SOME a) = Conv (SOME (TypeStamp «Some» 2 1)) [t_'a_v a] -/
def OPTION_v {α : Type} (f : α → v) : Option α → v
  | none => Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some x => Conv (some (TypeStamp (mlit "Some") 2 1)) [f x]
/- HOL4: (∀a v. OPTION_TYPE a NONE v ⇔ v = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀a x_1_x2_1_ v.
    OPTION_TYPE a (SOME x_1_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Some» 2 1)) [v1_1] ∧ a x_1_x2_1_ v1_1 -/
def OPTION_TYPE {α : Type} (f : α → v → Prop) : Option α → v → Prop
  | none, u => u = Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some x, u => ∃ y, u = Conv (some (TypeStamp (mlit "Some") 2 1)) [y] ∧ f x y

abbrev PO := Nat → Nat → Prop
/-- The environment as the script builds it. HOL4 deletes its defining equation, so `ml_translator_demo_env` below is a chosen value with the saved lookup facts only. -/
def Aux.demo_env :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1)
    (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a --> PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)) PART part_v -/
def part_v := Recclosure (merge_env Aux.demo_env init_env)
  [((mlit "part"),(mlit "v3"), Fun (mlit "v6") (Fun (mlit "v4") (Fun (mlit "v5") (Mat (Var (Short (mlit "v6"))) [(Pcon (some (Short (mlit "[]"))) [],Con none [Var (Short (mlit "v4")), Var (Short (mlit "v5"))]), (Pcon (some (Short (mlit "::"))) [Pvar (mlit "v2"), Pvar (mlit "v1")], If
    (App Opapp [Var (Short (mlit "v3")), Var (Short (mlit "v2"))])
    (App Opapp [App Opapp [App Opapp [App Opapp [Var (Short (mlit "part")), Var (Short (mlit "v3"))], Var (Short (mlit "v1"))], Con (some (Short (mlit "::"))) [Var (Short (mlit "v2")), Var (Short (mlit "v4"))]], Var (Short (mlit "v5"))])
    (App Opapp [App Opapp [App Opapp [App Opapp [Var (Short (mlit "part")), Var (Short (mlit "v3"))], Var (Short (mlit "v1"))], Var (Short (mlit "v4"))], Con (some (Short (mlit "::"))) [Var (Short (mlit "v2")), Var (Short (mlit "v5"))]]))]))))] (mlit "part")

def Aux.demo_env_0 := write (mlit "part") part_v Aux.demo_env
/-- Same lookup functions. This is all that HOL4 saves about the two environments below. -/
def Aux.sameLookup (a b : sem_env v) : Prop :=
  nsLookup_Mod1 a.c = nsLookup_Mod1 b.c ∧ nsLookup_Mod1 a.v = nsLookup_Mod1 b.v ∧
  nsLookup_Short a.c = nsLookup_Short b.c ∧ nsLookup_Short a.v = nsLookup_Short b.v
/- HOL4: nsLookup_Mod1 ml_translator_demo_env.c = ALOOKUP [] ∧ nsLookup_Mod1 ml_translator_demo_env.v = ALOOKUP [] ∧
  nsLookup_Short ml_translator_demo_env.c =
  option_choice_f (ALOOKUP [(«Some»,1,TypeStamp «Some» 2 1)])
    (option_choice_f (ALOOKUP [(«None»,0,TypeStamp «None» 2 0)]) (ALOOKUP [])) ∧
  nsLookup_Short ml_translator_demo_env.v = ALOOKUP [] -/
def ml_translator_demo_env : sem_env v :=
  Classical.choose (show ∃ e, Aux.sameLookup e Aux.demo_env from ⟨_, rfl, rfl, rfl, rfl⟩)
/- HOL4: nsLookup_Mod1 ml_translator_demo_env_0.c = nsLookup_Mod1 ml_translator_demo_env.c ∧
  nsLookup_Mod1 ml_translator_demo_env_0.v = nsLookup_Mod1 ml_translator_demo_env.v ∧
  nsLookup_Short ml_translator_demo_env_0.c = nsLookup_Short ml_translator_demo_env.c ∧
  nsLookup_Short ml_translator_demo_env_0.v =
  option_choice_f (ALOOKUP [(«part»,part_v)]) (nsLookup_Short ml_translator_demo_env.v) -/
def ml_translator_demo_env_0 : sem_env v :=
  Classical.choose (show ∃ e, Aux.sameLookup e Aux.demo_env_0 from ⟨_, rfl, rfl, rfl, rfl⟩)

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)) PARTITION partition_v -/
def partition_v := Closure (merge_env Aux.demo_env_0 init_env)
  (mlit "v1") (Fun (mlit "v2")
    (App Opapp [App Opapp [App Opapp [App Opapp [Var (Short (mlit "part")), Var (Short (mlit "v1"))], Var (Short (mlit "v2"))], Con (some (Short (mlit "[]"))) []], Con (some (Short (mlit "[]"))) []]))

/- HOL4: nsLookup_Mod1 ml_translator_demo_env_1.c = nsLookup_Mod1 ml_translator_demo_env_0.c ∧
  nsLookup_Mod1 ml_translator_demo_env_1.v = nsLookup_Mod1 ml_translator_demo_env_0.v ∧
  nsLookup_Short ml_translator_demo_env_1.c = nsLookup_Short ml_translator_demo_env_0.c ∧
  nsLookup_Short ml_translator_demo_env_1.v =
  option_choice_f (ALOOKUP [(«partition»,partition_v)]) (nsLookup_Short ml_translator_demo_env_0.v) -/
def ml_translator_demo_env_1 := write (mlit "partition") partition_v Aux.demo_env_0

end ml_translator_demo
namespace Aux.M5PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog ml_translator_demo
open ml_translator hiding Eq And

theorem partition_correct {α : Type} (a : α → v → Prop) (p : α → Prop) (xs : List α) :
    Ap (Arrow a BOOL p) (Ap (LIST_TYPE a xs)
      (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a) (PARTITION p xs))) partition_v := by
  have hl : Lists (merge_env Aux.demo_env init_env) := by
    simp [Lists,lookup_cons,merge_env,Aux.demo_env,write_cons,empty_env,
      init_env,nsEmpty,nsSing,nsAppend,nsLookup,ALOOKUP]
    all_goals repeat' first | rfl | apply And.intro | rw [if_neg (by intro h; cases h)]
  let L := LIST_TYPE a
  let B := PAIR_TYPE L L
  have hp (p : α → Prop) (xs ys zs : List α) :
      Ap (Arrow a BOOL p) (Ap (L xs) (Ap (L ys) (Ap (L zs) (B (PART p xs ys zs))))) part_v := by
    induction xs generalizing ys zs with
    | nil =>
      apply ev_rec
      intro d hd
      apply ev_lam
      intro u hu
      apply ev_lam
      intro v hv
      apply ev_lam
      intro w hw
      refine ev_mat (xs := []) (A := a) hl (by intro h; cases h) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hu) ?_ ?_
      · intro _
        rw [PART]
        exact ev_pair (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hv) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hw)
      · intros; contradiction
    | cons x xs ih =>
      apply ev_rec
      intro d hd
      apply ev_lam
      intro u hu
      apply ev_lam
      intro v hv
      apply ev_lam
      intro w hw
      refine ev_mat (xs := x :: xs) (A := a) hl (by intro h; cases h) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hu) ?_ ?_
      · intro h; contradiction
      · rintro y t r l he hr ht
        cases he
        rw [PART,apply_ite B]
        refine ev_if (ev_app (P := a x) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) (hd x)) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hr)) ?_ ?_
        · exact ev_app (ev_app (ev_app (ev_app (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) (ih (x::ys) zs))
            (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hd)) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) ht))
            (ev_cons hl (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hr) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hv))) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hw)
        · exact ev_app (ev_app (ev_app (ev_app (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) (ih ys (x::zs)))
            (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hd)) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) ht))
            (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hv)) (ev_cons hl (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hr) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hw))
  have hp' (p : α → Prop) (xs : List α) :
      Ap (Arrow a BOOL p) (Ap (L xs) (B (PARTITION p xs))) partition_v := by
    apply ev_cl
    intro d hd
    apply ev_lam
    intro u hu
    exact ev_app (ev_app (ev_app (ev_app (ev_var (by simp only [lookup_var,write,merge_env,Aux.demo_env_0,namespaceProps.nsAppend_nsBind,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) (hp p xs [] []))
      (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hd)) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hu)) (ev_nil hl)) (ev_nil hl)
  exact hp' p xs

end Aux.M5PartC
namespace ml_translator_demo
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And

/- HOL4: ((a --> a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a) QSORT qsort_v -/
def qsort_v := Recclosure (merge_env ml_translator_demo_env_1 init_env)
  [((mlit "qsort"),(mlit "v7"), Fun (mlit "v8") (Mat (Var (Short (mlit "v8"))) [(Pcon (some (Short (mlit "[]"))) [],Con (some (Short (mlit "[]"))) []), (Pcon (some (Short (mlit "::"))) [Pvar (mlit "v6"), Pvar (mlit "v5")], Let (some (mlit "v3"))
    (App Opapp [App Opapp [Var (Short (mlit "partition")), Fun (mlit "v4")
    (App Opapp [App Opapp [Var (Short (mlit "v7")), Var (Short (mlit "v4"))], Var (Short (mlit "v6"))])], Var (Short (mlit "v5"))]) (Mat (Var (Short (mlit "v3"))) [(Pcon none [Pvar (mlit "v2"), Pvar (mlit "v1")], App ListAppend [App Opapp [App Opapp [Var (Short (mlit "qsort")), Var (Short (mlit "v7"))], Var (Short (mlit "v2"))], Con (some (Short (mlit "::"))) [Var (Short (mlit "v6")), App Opapp [App Opapp [Var (Short (mlit "qsort")), Var (Short (mlit "v7"))], Var (Short (mlit "v1"))]]])]))]))] (mlit "qsort")

/- HOL4: ml_translator_demo_env_2 = write «qsort» qsort_v ml_translator_demo_env_1 -/
def ml_translator_demo_env_2 : sem_env v :=
  write (mlit "qsort") qsort_v ml_translator_demo_env_1

/- HOL4: ∀ffi po.
    ml_translator_demo_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_demo_st {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}


/- HOL4: ((a --> a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a) QSORT qsort_v -/
theorem qsort_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (Arrow a (Arrow a BOOL)) (Arrow (LIST_TYPE a) (LIST_TYPE a)) QSORT qsort_v := by
  open Aux.M5PartC in
    have hl : Lists (merge_env Aux.demo_env init_env) := by
      simp [Lists,lookup_cons,merge_env,Aux.demo_env,write_cons,empty_env,
        init_env,nsEmpty,nsSing,nsAppend,nsLookup,ALOOKUP]
      all_goals repeat' first | rfl | apply And.intro | rw [if_neg (by intro h; cases h)]
    let L := LIST_TYPE a
    let B := PAIR_TYPE L L
    intro ord
    apply ev_rec
    intro R hR
    apply Eval_Fun
    intro v xs hv
    induction xs using QSORT.induct ord generalizing v with
    | case1 =>
      refine ev_mat (xs := []) (A := a) hl (by intro h; cases h) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hv) ?_ ?_
      · intro _
        rw [QSORT]
        exact ev_nil hl
      · intros; contradiction
    | case2 x xs ps ih1 ih2 =>
      refine ev_mat (xs := x :: xs) (A := a) hl (by intro h; cases h) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hv) ?_ ?_
      · intro h; contradiction
      · rintro y t r l he hr ht
        cases he
        have left : Ap (fun u => u = R) (Ap (L ps.1) (L (QSORT ord ps.1))) qsort_v := by
          apply ev_rec
          rintro _ rfl
          apply ev_lam
          exact ih1
        have right : Ap (fun u => u = R) (Ap (L ps.2) (L (QSORT ord ps.2))) qsort_v := by
          apply ev_rec
          rintro _ rfl
          apply ev_lam
          exact ih2
        refine ev_let (P := B ps) ?_ ?_
        · refine ev_app (ev_app (ev_var (by simp only [lookup_var,write,merge_env,ml_translator_demo_env_1,namespaceProps.nsAppend_nsBind,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) (partition_correct a (fun y => ord y x) xs)) ?_) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) ht)
          apply Eval_Fun
          intro u z hz
          exact Eval_Arrow a BOOL (ord z) _ _ _ x (ev_app (P := a z) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) (hR z)) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hz)) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hr)
        · intro w hw
          refine ev_mat_pair (P := L ps.1) (Q := L ps.2) (by intro h; cases h) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hw) ?_
          intro u1 u2 ha hb
          rw [QSORT]
          simp only [List.append_assoc,List.singleton_append]
          refine Eval_ListAppend _ _ _ a (QSORT ord ps.1) (x :: QSORT ord ps.2) ?_ ?_
          · exact ev_app (ev_app (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) left) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) (rfl : R = R))) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) ha)
          · exact ev_cons hl (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hr)
              (ev_app (ev_app (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) right) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) (rfl : R = R))) (ev_var (by simp only [lookup_var,write,namespaceProps.Aux.nsLookup_nsBind_eq,«namespace».id.Short.injEq,ite_true,eq_self]; (repeat' first | rfl | rw [if_neg (by intro h; cases h)])) hb))

/- HOL4: (init_state ffi with ptr_eq_oracle := po).clock = (ml_translator_demo_st (ffi,po)).clock ∧
  EVERY no_ptr_eq_dec
    [Dtype NoLocs [([«'a»],«option»,[(«None»,[]); («Some»,[Atvar «'a»])])];
     Dletrec NoLocs
       [(«part»,«v3»,
         Fun «v6»
           (Fun «v4»
              (Fun «v5»
                 (Mat (Var (Short «v6»))
                    [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v4»); Var (Short «v5»)]);
                     (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                      If (App Opapp [Var (Short «v3»); Var (Short «v2»)])
                        (App Opapp
                           [App Opapp
                              [App Opapp [App Opapp [Var (Short «part»); Var (Short «v3»)]; Var (Short «v1»)];
                               Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v4»)]]; Var (Short «v5»)])
                        (App Opapp
                           [App Opapp
                              [App Opapp [App Opapp [Var (Short «part»); Var (Short «v3»)]; Var (Short «v1»)];
                               Var (Short «v4»)]; Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v5»)]]))]))))];
     Dlet NoLocs (Pvar «partition»)
       (Fun «v1»
          (Fun «v2»
             (App Opapp
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «part»); Var (Short «v1»)]; Var (Short «v2»)];
                    Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []])));
     Dletrec NoLocs
       [(«qsort»,«v7»,
         Fun «v8»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                Let (SOME «v3»)
                  (App Opapp
                     [App Opapp
                        [Var (Short «partition»);
                         Fun «v4» (App Opapp [App Opapp [Var (Short «v7»); Var (Short «v4»)]; Var (Short «v6»)])];
                      Var (Short «v5»)])
                  (Mat (Var (Short «v3»))
                     [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                       App ListAppend
                         [App Opapp [App Opapp [Var (Short «qsort»); Var (Short «v7»)]; Var (Short «v2»)];
                          Con (SOME (Short «::»))
                            [Var (Short «v6»);
                             App Opapp [App Opapp [Var (Short «qsort»); Var (Short «v7»)]; Var (Short «v1»)]]])]))]))]] ∧
  ∃ck1 ck2.
    evaluate_dec_list (init_state ffi with <|clock := ck1; ptr_eq_oracle := po|>) init_env
      [Dtype NoLocs [([«'a»],«option»,[(«None»,[]); («Some»,[Atvar «'a»])])];
       Dletrec NoLocs
         [(«part»,«v3»,
           Fun «v6»
             (Fun «v4»
                (Fun «v5»
                   (Mat (Var (Short «v6»))
                      [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v4»); Var (Short «v5»)]);
                       (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                        If (App Opapp [Var (Short «v3»); Var (Short «v2»)])
                          (App Opapp
                             [App Opapp
                                [App Opapp [App Opapp [Var (Short «part»); Var (Short «v3»)]; Var (Short «v1»)];
                                 Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v4»)]]; Var (Short «v5»)])
                          (App Opapp
                             [App Opapp
                                [App Opapp [App Opapp [Var (Short «part»); Var (Short «v3»)]; Var (Short «v1»)];
                                 Var (Short «v4»)]; Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v5»)]]))]))))];
       Dlet NoLocs (Pvar «partition»)
         (Fun «v1»
            (Fun «v2»
               (App Opapp
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «part»); Var (Short «v1»)]; Var (Short «v2»)];
                      Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []])));
       Dletrec NoLocs
         [(«qsort»,«v7»,
           Fun «v8»
             (Mat (Var (Short «v8»))
                [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                 (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                  Let (SOME «v3»)
                    (App Opapp
                       [App Opapp
                          [Var (Short «partition»);
                           Fun «v4» (App Opapp [App Opapp [Var (Short «v7»); Var (Short «v4»)]; Var (Short «v6»)])];
                        Var (Short «v5»)])
                    (Mat (Var (Short «v3»))
                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                         App ListAppend
                           [App Opapp [App Opapp [Var (Short «qsort»); Var (Short «v7»)]; Var (Short «v2»)];
                            Con (SOME (Short «::»))
                              [Var (Short «v6»);
                               App Opapp [App Opapp [Var (Short «qsort»); Var (Short «v7»)]; Var (Short «v1»)]]])]))]))]] =
    (ml_translator_demo_st (ffi,po) with clock := ck2,Rval ml_translator_demo_env_2) -/
theorem evaluate_prog_thm {φ : Type} (ffi : ffi_state φ) (po : PO) :
    {init_state ffi with ptr_eq_oracle := po}.clock = (ml_translator_demo_st (ffi,po)).clock ∧
      EVERY evaluate_dec.no_ptr_eq_dec
        [Dtype ast.NoLocs [([(mlit "'a")],(mlit "option"),[((mlit "None"),[]), ((mlit "Some"),[Atvar (mlit "'a")])])],
         Dletrec ast.NoLocs
           [((mlit "part"),(mlit "v3"),
             Fun (mlit "v6")
               (Fun (mlit "v4")
                  (Fun (mlit "v5")
                     (Mat (Var (Short (mlit "v6")))
                        [(Pcon (some (Short (mlit "[]"))) [],Con none [Var (Short (mlit "v4")), Var (Short (mlit "v5"))]),
                         (Pcon (some (Short (mlit "::"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],
                          If (App Opapp [Var (Short (mlit "v3")), Var (Short (mlit "v2"))])
                            (App Opapp
                               [App Opapp
                                  [App Opapp [App Opapp [Var (Short (mlit "part")), Var (Short (mlit "v3"))], Var (Short (mlit "v1"))],
                                   Con (some (Short (mlit "::"))) [Var (Short (mlit "v2")), Var (Short (mlit "v4"))]], Var (Short (mlit "v5"))])
                            (App Opapp
                               [App Opapp
                                  [App Opapp [App Opapp [Var (Short (mlit "part")), Var (Short (mlit "v3"))], Var (Short (mlit "v1"))],
                                   Var (Short (mlit "v4"))], Con (some (Short (mlit "::"))) [Var (Short (mlit "v2")), Var (Short (mlit "v5"))]]))]))))],
         Dlet ast.NoLocs (Pvar (mlit "partition"))
           (Fun (mlit "v1")
              (Fun (mlit "v2")
                 (App Opapp
                    [App Opapp
                       [App Opapp [App Opapp [Var (Short (mlit "part")), Var (Short (mlit "v1"))], Var (Short (mlit "v2"))],
                        Con (some (Short (mlit "[]"))) []], Con (some (Short (mlit "[]"))) []]))),
         Dletrec ast.NoLocs
           [((mlit "qsort"),(mlit "v7"),
             Fun (mlit "v8")
               (Mat (Var (Short (mlit "v8")))
                  [(Pcon (some (Short (mlit "[]"))) [],Con (some (Short (mlit "[]"))) []),
                   (Pcon (some (Short (mlit "::"))) [Pvar (mlit "v6"), Pvar (mlit "v5")],
                    Let (some (mlit "v3"))
                      (App Opapp
                         [App Opapp
                            [Var (Short (mlit "partition")),
                             Fun (mlit "v4") (App Opapp [App Opapp [Var (Short (mlit "v7")), Var (Short (mlit "v4"))], Var (Short (mlit "v6"))])],
                          Var (Short (mlit "v5"))])
                      (Mat (Var (Short (mlit "v3")))
                         [(Pcon none [Pvar (mlit "v2"), Pvar (mlit "v1")],
                           App ListAppend
                             [App Opapp [App Opapp [Var (Short (mlit "qsort")), Var (Short (mlit "v7"))], Var (Short (mlit "v2"))],
                              Con (some (Short (mlit "::")))
                                [Var (Short (mlit "v6")),
                                 App Opapp [App Opapp [Var (Short (mlit "qsort")), Var (Short (mlit "v7"))], Var (Short (mlit "v1"))]]])]))]))]] ∧
      ∃ ck1 ck2,
        evaluate_dec.evaluate_dec_list {init_state ffi with clock := ck1, ptr_eq_oracle := po} init_env
          [Dtype ast.NoLocs [([(mlit "'a")],(mlit "option"),[((mlit "None"),[]), ((mlit "Some"),[Atvar (mlit "'a")])])],
           Dletrec ast.NoLocs
             [((mlit "part"),(mlit "v3"),
               Fun (mlit "v6")
                 (Fun (mlit "v4")
                    (Fun (mlit "v5")
                       (Mat (Var (Short (mlit "v6")))
                          [(Pcon (some (Short (mlit "[]"))) [],Con none [Var (Short (mlit "v4")), Var (Short (mlit "v5"))]),
                           (Pcon (some (Short (mlit "::"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],
                            If (App Opapp [Var (Short (mlit "v3")), Var (Short (mlit "v2"))])
                              (App Opapp
                                 [App Opapp
                                    [App Opapp [App Opapp [Var (Short (mlit "part")), Var (Short (mlit "v3"))], Var (Short (mlit "v1"))],
                                     Con (some (Short (mlit "::"))) [Var (Short (mlit "v2")), Var (Short (mlit "v4"))]], Var (Short (mlit "v5"))])
                              (App Opapp
                                 [App Opapp
                                    [App Opapp [App Opapp [Var (Short (mlit "part")), Var (Short (mlit "v3"))], Var (Short (mlit "v1"))],
                                     Var (Short (mlit "v4"))], Con (some (Short (mlit "::"))) [Var (Short (mlit "v2")), Var (Short (mlit "v5"))]]))]))))],
           Dlet ast.NoLocs (Pvar (mlit "partition"))
             (Fun (mlit "v1")
                (Fun (mlit "v2")
                   (App Opapp
                      [App Opapp
                         [App Opapp [App Opapp [Var (Short (mlit "part")), Var (Short (mlit "v1"))], Var (Short (mlit "v2"))],
                          Con (some (Short (mlit "[]"))) []], Con (some (Short (mlit "[]"))) []]))),
           Dletrec ast.NoLocs
             [((mlit "qsort"),(mlit "v7"),
               Fun (mlit "v8")
                 (Mat (Var (Short (mlit "v8")))
                    [(Pcon (some (Short (mlit "[]"))) [],Con (some (Short (mlit "[]"))) []),
                     (Pcon (some (Short (mlit "::"))) [Pvar (mlit "v6"), Pvar (mlit "v5")],
                      Let (some (mlit "v3"))
                        (App Opapp
                           [App Opapp
                              [Var (Short (mlit "partition")),
                               Fun (mlit "v4") (App Opapp [App Opapp [Var (Short (mlit "v7")), Var (Short (mlit "v4"))], Var (Short (mlit "v6"))])],
                            Var (Short (mlit "v5"))])
                        (Mat (Var (Short (mlit "v3")))
                           [(Pcon none [Pvar (mlit "v2"), Pvar (mlit "v1")],
                             App ListAppend
                               [App Opapp [App Opapp [Var (Short (mlit "qsort")), Var (Short (mlit "v7"))], Var (Short (mlit "v2"))],
                                Con (some (Short (mlit "::")))
                                  [Var (Short (mlit "v6")),
                                   App Opapp [App Opapp [Var (Short (mlit "qsort")), Var (Short (mlit "v7"))], Var (Short (mlit "v1"))]]])]))]))]] =
        ({ml_translator_demo_st (ffi,po) with clock := ck2},Rval ml_translator_demo_env_2) := by
  refine ⟨rfl,by simp [EVERY,evaluate_dec.no_ptr_eq_dec,evaluateProps.no_ptr_eq],0,0,?_⟩
  have ne : mlit "None" ≠ mlit "Some" := by
    intro h
    have he := mlstring.implode.inj h
    cases he
  simp [ne,evaluate_dec.evaluate_dec_list,evaluate.evaluate,check_dup_ctors,EVERY,ALL_DISTINCT,
    pat_bindings,MAP,pmatch,HD]
  repeat' first | apply And.intro | rfl

/- HOL4: nsLookup ml_translator_demo_env_2.v (Short «qsort») = SOME qsort_v -/
theorem lookup_qsort :
    nsLookup ml_translator_demo_env_2.v (Short (mlit "qsort")) = some qsort_v := by
  simp [ml_translator_demo_env_2,write,namespaceProps.Aux.nsLookup_nsBind_eq]

/- HOL4: (lookup_var name env = SOME x) /\ P x ==> Eval env (Var (Short name)) P -/
theorem Eval_Var_lemma :
    ∀ name env x (P : v → Prop), lookup_var name env = some x ∧ P x → Eval env (Var (Short name)) P := by
  rintro name e x P ⟨h,hp⟩ rs po
  refine ⟨x,[],po,⟨rfl,0,0,?_⟩,hp⟩
  unfold lookup_var at h
  simp [evaluate.evaluate,Var,h]

/- HOL4: !env tys a ord R l xs refs po.
      nsLookup env.v (Short «qsort») = SOME qsort_v /\
      LIST_TYPE a l xs /\ (lookup_var «xs» env = SOME xs) /\
      (a --> a --> BOOL) ord R /\ (lookup_var «R» env = SOME R) /\
      transitive ord /\ total ord
      ==>
      ?l' xs' refs' ck1 ck2 po'.
        [HOL4 proof text removed]
                                      ptr_eq_oracle := po |>) env
          [App Opapp [App Opapp [Var (Short «qsort»);
             Var (Short «R»)]; Var (Short «xs»)]] =
          [HOL4 proof text removed]
                               ptr_eq_oracle := po' |>,Rval [xs']) /\
        (LIST_TYPE a l' xs') /\ PERM l l' /\ SORTED ord l' -/
theorem ML_QSORT_CORRECT {α β : Type} :
    ∀ (env : sem_env v) (_tys : β) (a : α → v → Prop) ord R l xs refs po,
      nsLookup env.v (Short (mlit "qsort")) = some qsort_v ∧
      LIST_TYPE a l xs ∧ lookup_var (mlit "xs") env = some xs ∧
      Arrow a (Arrow a BOOL) ord R ∧ lookup_var (mlit "R") env = some R ∧
      transitive ord ∧ total ord →
      ∃ l' xs' refs' ck1 ck2 po',
        evaluate.evaluate {empty_state with clock := ck1, refs := refs, ptr_eq_oracle := po} env
          [App Opapp [App Opapp [Var (Short (mlit "qsort")), Var (Short (mlit "R"))],
                      Var (Short (mlit "xs"))]] =
          ({empty_state with clock := ck2, refs := refs ++ refs', ptr_eq_oracle := po'}, Rval [xs']) ∧
        LIST_TYPE a l' xs' ∧ PERM l l' ∧ SORTED ord l' := by
  rintro e _ a ord R l xs rs po ⟨hq,hx,hl,hr,ho,ht,hfull⟩
  have q := Eval_Var_lemma _ e _ _ ⟨hq,qsort_v_thm a⟩
  have o := Eval_Var_lemma _ e _ _ ⟨ho,hr⟩
  have x := Eval_Var_lemma _ e _ _ ⟨hl,hx⟩
  have eq := Eval_Arrow _ _ _ _ _ _ ord q o
  obtain ⟨u,more,po',⟨_,k,j,he⟩,hu⟩ := Eval_Arrow _ _ _ _ _ _ l eq x rs po
  obtain ⟨hp,hs⟩ := Aux.M5PartC.quicksort_ok ord ht hfull l
  exact ⟨_,u,more,k,j,po',he,hu,Aux.M5PartC.perm_hol hp,Aux.M5PartC.sorted_hol hs⟩

end ml_translator_demo
