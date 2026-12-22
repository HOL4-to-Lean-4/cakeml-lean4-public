import CakeML.Translator.MlTranslator

noncomputable section
open Classical
namespace Aux.M7PartB
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate ml_prog
open ml_translator hiding Eq And

variable {α β : Type} {A : α → v → Prop} {B : β → v → Prop}
  {f : α → β} {env : sem_env v} {n : mlstring} {body : exp} {Q : v → Prop}

theorem closure (h : ∀ x w, A x w → Eval (write n w env) body (B (f x))) :
    Arrow A B f (Closure env n body) :=
  M5PartA.funIff.mp (Eval_Fun _ _ _ _ _ _ fun w x => h x w)

theorem readVar {id : «namespace».id modN varN} {w : v}
    (h : Q w) (e : nsLookup env.v id = some w) : Eval env (Var id) Q :=
  Eval_Var_general _ _ _ h _ e

theorem casesVar {ps : List (pat × exp)} {w : v}
    (g : ∀ s : state Unit,
      can_pmatch_all (write n w env).c s.refs (MAP Prod.fst ps) w ∧
      ∃ e d, (∀ j, evaluate_match {s with clock := j} (write n w env) w ps bind_exn_v =
        evaluate {s with clock := j} e [d]) ∧ Eval e d Q) :
    Eval (write n w env) (Mat (Var (Short n)) ps) Q := by
  apply M5PartA.matEval (P := fun x => x = w)
  · exact readVar rfl (by rw [M5PartA.lookupWrite, if_pos rfl])
  rintro _ rfl s
  obtain ⟨hc,e,d,he,hd⟩ := g s
  exact ⟨hc,e,d,hd,he⟩

theorem hit {γ : Type} {x : γ} {xs : List (mlstring × γ)} {ms : List (mlstring × «namespace» mlstring mlstring γ)} :
    nsLookup (Bind ((n,x)::xs) ms) (Short n) = some x := by
  simp [nsLookup, ALOOKUP]

theorem skip {γ : Type} {x y : γ} {m : mlstring} {xs : List (mlstring × γ)}
    {ms : List (mlstring × «namespace» mlstring mlstring γ)}
    (ne : n ≠ m) (h : nsLookup (Bind xs ms) (Short n) = some y) :
    nsLookup (Bind ((m,x)::xs) ms) (Short n) = some y := by
  simpa [nsLookup, ALOOKUP, ne, Ne.symm ne] using h

theorem litNe {a b : String} (h : HOL.lit a ≠ HOL.lit b) : mlit a ≠ mlit b :=
  fun e => h (mlstring.implode.inj e)

theorem litEq {a b : String} : mlit a = mlit b ↔ HOL.lit a = HOL.lit b :=
  mlstring.implode.injEq _ _ |>.to_iff

theorem con0 {id : «namespace».id modN conN} {t : stamp}
    (l : nsLookup env.c id = some (0, t))
    (g : Q (Conv (some t) [])) :
    Eval env (Con (some id) []) Q := by
  refine Eval_Con env Q id [] t ⟨l, ?_, ?_⟩
  · simp [EVERY]
  intro vs h
  cases vs <;> simp [LIST_REL] at h
  exact g

theorem con1 {id : «namespace».id modN conN} {t : stamp}
    {p1 : v → Prop} {e1 : exp} (h1 : Eval env e1 p1)
    (l : nsLookup env.c id = some (1, t))
    (g : ∀ x1, p1 x1 → Q (Conv (some t) [x1])) :
    Eval env (Con (some id) [e1]) Q := by
  refine Eval_Con env Q id [(p1,e1)] t ⟨l, ?_, ?_⟩
  · simp [EVERY, h1]
  intro vs h
  cases vs with
  | nil => simp [LIST_REL] at h
  | cons x1 vs =>
    cases vs <;> simp [LIST_REL] at h
    exact g _ h

theorem con2 {id : «namespace».id modN conN} {t : stamp}
    {p1 : v → Prop} {e1 : exp} (h1 : Eval env e1 p1)
    {p2 : v → Prop} {e2 : exp} (h2 : Eval env e2 p2)
    (l : nsLookup env.c id = some (2, t))
    (g : ∀ x1 x2, p1 x1 → p2 x2 → Q (Conv (some t) [x1, x2])) :
    Eval env (Con (some id) [e1, e2]) Q := by
  refine Eval_Con env Q id [(p1,e1), (p2,e2)] t ⟨l, ?_, ?_⟩
  · simp [EVERY, h1, h2]
  intro vs h
  cases vs with
  | nil => simp [LIST_REL] at h
  | cons x1 vs =>
    cases vs with
    | nil => simp [LIST_REL] at h
    | cons x2 vs =>
      cases vs <;> simp [LIST_REL] at h
      exact g _ _ h.1 h.2

theorem con3 {id : «namespace».id modN conN} {t : stamp}
    {p1 : v → Prop} {e1 : exp} (h1 : Eval env e1 p1)
    {p2 : v → Prop} {e2 : exp} (h2 : Eval env e2 p2)
    {p3 : v → Prop} {e3 : exp} (h3 : Eval env e3 p3)
    (l : nsLookup env.c id = some (3, t))
    (g : ∀ x1 x2 x3, p1 x1 → p2 x2 → p3 x3 → Q (Conv (some t) [x1, x2, x3])) :
    Eval env (Con (some id) [e1, e2, e3]) Q := by
  refine Eval_Con env Q id [(p1,e1), (p2,e2), (p3,e3)] t ⟨l, ?_, ?_⟩
  · simp [EVERY, h1, h2, h3]
  intro vs h
  cases vs with
  | nil => simp [LIST_REL] at h
  | cons x1 vs =>
    cases vs with
    | nil => simp [LIST_REL] at h
    | cons x2 vs =>
      cases vs with
      | nil => simp [LIST_REL] at h
      | cons x3 vs =>
        cases vs <;> simp [LIST_REL] at h
        exact g _ _ _ h.1 h.2.1 h.2.2

theorem nested {ps : List (pat × exp)} {w : v} {e : exp}
    (h : Eval env e (fun z => z = w))
    (g : ∀ s : state Unit, can_pmatch_all env.c s.refs (MAP Prod.fst ps) w ∧
      ∃ e d, (∀ j, evaluate_match {s with clock := j} env w ps bind_exn_v =
        evaluate {s with clock := j} e [d]) ∧ Eval e d Q) :
    Eval env (Mat e ps) Q := by
  apply M5PartA.matEval h
  rintro _ rfl s
  obtain ⟨hc,e,d,he,hd⟩ := g s
  exact ⟨hc,e,d,hd,he⟩

theorem front {id : «namespace».id modN varN} {bad : exp} {x xs : v}
    (hx : Q x)
    (lookup : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "::") 1 1)) [x,xs]))
    (hn : nsLookup env.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0))
    (hc : nsLookup env.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1)) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "[]"))) [], bad),
      (Pcon (some (Short (mlit "::"))) [Pvar (mlit "v2"), Pvar (mlit "v1")],
       Var (Short (mlit "v2")))]) Q := by
  apply nested (readVar rfl lookup)
  intro s
  constructor
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, hn, hc, same_type, same_ctor, LENGTH]
  · apply Exists.intro
    apply Exists.intro
    constructor
    · intro j
      simp +decide [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
        litEq, pmatch, pmatch_list, hn, hc, same_type, same_ctor, LENGTH]
      rfl
    · apply readVar hx
      cases env.v
      apply skip
      · apply litNe
        decide
      apply hit

theorem pair {x : α} {y : β} {e d : exp} (h : Eval env e (A x)) (g : Eval env d (B y)) :
    Eval env (Con none [e,d]) (PAIR_TYPE A B (x,y)) := by
  refine Eval_Con_NONE env _ [(A x,e),(B y,d)] ⟨?_,?_⟩
  · simp [EVERY,h,g]
  intro vs hr
  cases vs with
  | nil => simp [LIST_REL] at hr
  | cons u vs =>
    cases vs with
    | nil => simp [LIST_REL] at hr
    | cons w vs =>
      cases vs <;> simp [LIST_REL] at hr
      exact ⟨u,w,rfl,hr⟩

theorem pairMatch {p : α × β} {e d : exp} {a b : String}
    (h : Eval env e (PAIR_TYPE A B p)) (ne : mlit a ≠ mlit b)
    (g : ∀ u w, A p.1 u → B p.2 w →
      Eval {env with v := nsAppend (alist_to_ns [(mlit b,w),(mlit a,u)]) env.v} d Q) :
    Eval env (Mat e [(Pcon none [Pvar (mlit a), Pvar (mlit b)],d)]) Q := by
  apply M5PartA.matEval h
  rintro _ ⟨u,w,rfl,hu,hw⟩ s
  refine ⟨?_,_,_,g u w hu hw,?_⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT, Ne.symm ne,
      pmatch, pmatch_list, LENGTH]

theorem nilList (A : α → v → Prop)
    (h : nsLookup env.c (Short (mlit "[]")) = some (0, TypeStamp (mlit "[]") 1 0)) :
    Eval env (Con (some (Short (mlit "[]"))) []) (LIST_TYPE A []) :=
  con0 h rfl

theorem consList {x : α} {xs : List α} {e d : exp}
    (h : Eval env e (A x)) (g : Eval env d (LIST_TYPE A xs))
    (l : nsLookup env.c (Short (mlit "::")) = some (2, TypeStamp (mlit "::") 1 1)) :
    Eval env (Con (some (Short (mlit "::"))) [e,d]) (LIST_TYPE A (x::xs)) :=
  con2 h g l fun u w hu hw => ⟨u,w,rfl,hu,hw⟩

theorem recAt {P : v → Prop} {name : mlstring}
    (h : ∀ w, P w → Eval (write n w (write name (Recclosure env [(name,n,body)] name) env)) body Q) :
    AppReturns P (Recclosure env [(name,n,body)] name) Q := by
  intro w hw rs po
  obtain ⟨z,m,p,hz⟩ := h w hw rs po
  refine ⟨_,_,m,p,z,?_,hz⟩
  simp [do_opapp, ALL_DISTINCT, MAP, find_recfun, build_rec_env, FOLDR, write]

theorem callAt {x : α} {w : v} {e : exp} {id : «namespace».id modN varN}
    (h : AppReturns (A x) w Q) (l : nsLookup env.v id = some w) (g : Eval env e (A x)) :
    Eval env (App Opapp [Var id, e]) Q := by
  have hh : Arrow (ml_translator.Eq A x) (fun _ : Unit => Q) (fun _ => ()) w := by
    rintro _ y ⟨rfl,hy⟩
    exact h y hy
  exact Eval_Arrow _ _ _ _ _ _ x (readVar hh l) (Eval_Eq _ _ A x g)

theorem collect {ι : Type} [Nonempty ι] {R : ι → β → v → Prop} {w : v}
    (h : ∀ i, Arrow A (R i) f w) : Arrow A (fun y u => ∀ i, R i y u) f w := by
  intro x u hu rs po
  obtain ⟨e,d,m,p,z,he,hz,_⟩ := h (Classical.choice inferInstance) x u hu rs po
  refine ⟨e,d,m,p,z,he,hz,?_⟩
  intro i
  obtain ⟨e',d',m',p',z',he',hz',hr⟩ := h i x u hu rs po
  rw [he] at he'
  cases he'
  rw [(eval_rel_11 _ _ _ _ _ _ _ ⟨hz,hz'⟩).2]
  exact hr

theorem mapArrow {C : β → v → Prop} {w : v} (h : Arrow A B f w)
    (g : ∀ x u, B x u → C x u) : Arrow A C f w := by
  intro x u hu rs po
  obtain ⟨e,d,m,p,z,he,hz,hr⟩ := h x u hu rs po
  exact ⟨e,d,m,p,z,he,hz,g _ _ hr⟩

theorem unrestricted {w : v} (h : ∀ x, Arrow (ml_translator.Eq A x) B f w) :
    Arrow A B f w := fun x u hu => h x x u ⟨rfl,hu⟩

theorem nilCase {e d : exp} {a b : String} {id : «namespace».id modN varN}
    (hn : nsLookup env.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0))
    (hc : nsLookup env.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "[]") 1 0)) []))
    (h : Eval env e Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "[]"))) [], e),
      (Pcon (some (Short (mlit "::"))) [Pvar (mlit a), Pvar (mlit b)], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, hn, hc, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, hn, hc, same_type, same_ctor, LENGTH]
    have he : nsAppend (alist_to_ns ([] : List (varN × v))) env.v = env.v := by
      cases env.v <;> simp [nsAppend, alist_to_ns]
    rw [he]

theorem consCase {x xs : v} {e d : exp} {a b : String} {id : «namespace».id modN varN}
    (hn : nsLookup env.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0))
    (hc : nsLookup env.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (ne : mlit a ≠ mlit b)
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "::") 1 1)) [x,xs]))
    (h : Eval {env with v := nsAppend (alist_to_ns [(mlit b,xs),(mlit a,x)]) env.v} d Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "[]"))) [], e),
      (Pcon (some (Short (mlit "::"))) [Pvar (mlit a), Pvar (mlit b)], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, hn, hc, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT, Ne.symm ne,
      pmatch, pmatch_list, hn, hc, same_type, same_ctor, LENGTH]

theorem onZero {e d : exp} {id : «namespace».id modN varN}
    {s10 : mlstring} 
    (h0 : nsLookup env.c (Short (mlit "Zero")) = some (0,TypeStamp (mlit "Zero") 7 0))
    (h1 : nsLookup env.c (Short (mlit "One")) = some (1,TypeStamp (mlit "One") 7 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Zero") 7 0)) []))
    (h : Eval {env with v := nsAppend (alist_to_ns []) env.v} e Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Zero"))) [], e),
      (Pcon (some (Short (mlit "One"))) [Pvar s10], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, h0, same_type, same_ctor, LENGTH]

theorem onLeaf {e d : exp} {id : «namespace».id modN varN}
    {s00 s10 s11 s12 : mlstring} {x0 : v}
    (h0 : nsLookup env.c (Short (mlit "Leaf")) = some (1,TypeStamp (mlit "Leaf") 6 0))
    (h1 : nsLookup env.c (Short (mlit "Node")) = some (3,TypeStamp (mlit "Node") 6 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Leaf") 6 0)) [x0]))
    (h : Eval {env with v := nsAppend (alist_to_ns [(s00,x0)]) env.v} e Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Leaf"))) [Pvar s00], e),
      (Pcon (some (Short (mlit "Node"))) [Pvar s10, Pvar s11, Pvar s12], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, h0, same_type, same_ctor, LENGTH]

theorem onOne {e d : exp} {id : «namespace».id modN varN}
    {s10 : mlstring} {x0 : v}
    (h0 : nsLookup env.c (Short (mlit "Zero")) = some (0,TypeStamp (mlit "Zero") 7 0))
    (h1 : nsLookup env.c (Short (mlit "One")) = some (1,TypeStamp (mlit "One") 7 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "One") 7 1)) [x0]))
    (h : Eval {env with v := nsAppend (alist_to_ns [(s10,x0)]) env.v} d Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Zero"))) [], e),
      (Pcon (some (Short (mlit "One"))) [Pvar s10], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
      pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]

theorem onNode {e d : exp} {id : «namespace».id modN varN}
    {s00 s10 s11 s12 : mlstring} {x0 x1 x2 : v}
    (h0 : nsLookup env.c (Short (mlit "Leaf")) = some (1,TypeStamp (mlit "Leaf") 6 0))
    (h1 : nsLookup env.c (Short (mlit "Node")) = some (3,TypeStamp (mlit "Node") 6 1))
    (hv : nsLookup env.v id = some (Conv (some (TypeStamp (mlit "Node") 6 1)) [x0,x1,x2]))
    (hd : ALL_DISTINCT [s12,s11,s10])
    (h : Eval {env with v := nsAppend (alist_to_ns [(s12,x2),(s11,x1),(s10,x0)]) env.v} d Q) :
    Eval env (Mat (Var id) [
      (Pcon (some (Short (mlit "Leaf"))) [Pvar s00], e),
      (Pcon (some (Short (mlit "Node"))) [Pvar s10, Pvar s11, Pvar s12], d)]) Q := by
  apply nested (readVar rfl hv)
  intro s
  refine ⟨?_,_,_,?_,h⟩
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]
  · intro j
    simp [evaluate_match_def.2, pat_bindings, pats_bindings, hd, ALL_DISTINCT,
      pmatch, pmatch_list, h0, h1, same_type, same_ctor, LENGTH]

end Aux.M7PartB
