/-
  Auxiliary (part C of the saved certificates): code that allocates one reference and only reads it.
  `Rd T loc x env e P`: in every state where `loc` points to a value related to `x`, `e` evaluates to a
  value satisfying `P`, and the reference is unchanged.
-/
import CakeML.Aux.MCUPartC.Tactic
import CakeML.Translator.Monadic.MlMonadTranslator

namespace Aux.MCUPartC.Meta
open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic

/-- prove `getName .. = some ?w`, `pick .. = some (?bs,?d)` and similar equations by the kernel -/
elab "lk" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    unless t.isAppOfArity ``Eq 3 do throwError "lk: not an equation"
    let r ← kwhnf (t.getArg! 1)
    unless ← isDefEq (t.getArg! 2) r do throwError "lk: lookup{indentExpr t}\n{r}"
    g.assign (← mkExpectedTypeHint (← mkEqRefl r) (← instantiateMVars t))
  replaceMainGoal []

end Aux.MCUPartC.Meta

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps ml_prog
open ml_translator hiding Eq And
open std_prelude cfHeapsBase set_sep ml_monadBase ml_monad_translatorBase ml_monad_translator
open _root_.Aux.M7PartE

variable {α β σ φ : Type} {T : α → v → Prop} {loc : v} {x : α} {env : sem_env v}
  {a b e : exp} {P Q : v → Prop} {n m : mlstring}

def noProj : ffi_proj Unit := (fun _ => FEMPTY, [])

/-- the heap with the one reference -/
def oneRef (T : α → v → Prop) (loc : v) (x : α) : (Unit → hprop) × ffi_proj Unit :=
  (fun _ => STAR (REF_REL T loc x) emp, noProj)

def Rd (T : α → v → Prop) (loc : v) (x : α) (env : sem_env v) (e : exp) (P : v → Prop) : Prop :=
  EvalM True env () e (PURE (fun (_ : Unit) => P) ()) (oneRef T loc x)

def RAp (T : α → v → Prop) (loc : v) (x : α) (P Q : v → Prop) (u : v) : Prop :=
  ∀ w, P w → ∃ env e, do_opapp [u,w] = some (env,e) ∧ Rd T loc x env e Q

theorem rdPure (h : Eval env e P) : Rd T loc x env e P := Eval_IMP_PURE _ _ _ _ _ _ _ h

theorem rdMono (h : Rd T loc x env e P) (g : ∀ w, P w → Q w) : Rd T loc x env e Q := by
  intro s hs
  obtain ⟨t,r,u,k,he,⟨w,hr,hu,hw⟩,hf⟩ := h s hs
  exact ⟨t,r,u,k,he,⟨w,hr,hu,g w hw⟩,hf⟩

theorem rdLet (h : Rd T loc x env a P) (g : ∀ u, P u → Rd T loc x (write n u env) b Q) :
    Rd T loc x env (Let (some n) a b) Q := by
  intro s hs
  obtain ⟨t,_,u,k,he,⟨w,rfl,rfl,hw⟩,hf⟩ := h s hs
  obtain ⟨v,r,u',i,he',hm,hf'⟩ := g w hw t (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
  obtain ⟨j,hj⟩ := _root_.Aux.M6PartA.evLet (n := some n) (e' := b) he he'
  exact ⟨_,_,_,_,hj,hm,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩

theorem rdLetN (h : Rd T loc x env a P) (g : Rd T loc x env b Q) : Rd T loc x env (Let none a b) Q := by
  intro s hs
  obtain ⟨t,_,u,k,he,⟨w,rfl,rfl,hw⟩,hf⟩ := h s hs
  obtain ⟨v,r,u',i,he',hm,hf'⟩ := g t (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
  obtain ⟨j,hj⟩ := _root_.Aux.M6PartA.evLet (n := none) (e' := b) he he'
  exact ⟨_,_,_,_,hj,hm,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩

theorem rdApp (h : Rd T loc x env a (RAp T loc x P Q)) (g : Rd T loc x env b P) :
    Rd T loc x env (App Opapp [a,b]) Q := by
  intro s hs
  obtain ⟨t,_,_,k,he,⟨w,rfl,rfl,hw⟩,hf⟩ := g s hs
  have ht := REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf
  obtain ⟨t',_,_,i,he',⟨f,rfl,rfl,hq⟩,hf'⟩ := h t ht
  have ht' := REFS_PRED_FRAME_imp _ _ _ _ _ _ ht hf'
  obtain ⟨env',d,hop,hd⟩ := hq w hw
  obtain ⟨t2,r,u',j,he2,hm,hf2⟩ := hd t' ht'
  obtain ⟨l,hl⟩ := _root_.Aux.M6PartA.evApp he he' hop he2
  exact ⟨_,_,_,_,hl,hm,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf (REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf' hf2)⟩

/-- a pure function is a reading function -/
theorem rdLift {u : v} (h : Ap P Q u) : RAp T loc x P Q u := by
  intro w hw
  obtain ⟨env,e,hop,run⟩ := (AppReturns_thm ..).mp h w hw
  refine ⟨env,e,hop,rdPure ?_⟩
  intro rs po
  obtain ⟨m,o,y,h1,h2⟩ := run rs po
  exact ⟨y,m,o,h1,h2⟩

theorem rdClos (h : ∀ u, P u → Rd T loc x (write n u env) e Q) : RAp T loc x P Q (Closure env n e) :=
  fun w hw => ⟨write n w env,e,by simp [do_opapp,write],h w hw⟩

theorem funV (h : P (Closure env n e)) : Eval env (Fun n e) P := by
  intro rs po
  refine ⟨_,[],po,?_,h⟩
  rw [List.append_nil]
  exact ⟨rfl,0,0,evaluate.eq_8 _ _ _ _⟩

theorem rdFun (h : ∀ u, P u → Rd T loc x (write n u env) e Q) :
    Rd T loc x env (Fun n e) (RAp T loc x P Q) := rdPure (funV (rdClos h))

theorem rdRec {fs : List (mlstring × mlstring × exp)} {f : mlstring}
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR f fs = some (n,e))
    (h : ∀ u, P u → Rd T loc x (write n u (recEnv fs env)) e Q) : RAp T loc x P Q (Recclosure env fs f) := by
  intro w hw
  refine ⟨write n w (recEnv fs env),e,?_,h w hw⟩
  rw [findR_eq] at h2
  have h1 := nodup_ok _ h1
  simp only [do_opapp]
  rw [if_pos (by simpa [MAP] using h1), h2]
  rfl

theorem rdLetrec {fs : List (mlstring × mlstring × exp)} (h1 : nodup (fs.map Prod.fst) = true)
    (h : Rd T loc x (recEnv fs env) b P) : Rd T loc x env (Letrec fs b) P := by
  intro s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := h s hs
  refine ⟨t,r,u,k,?_,hm,hf⟩
  rw [evaluate.eq_14, if_pos (by simpa [MAP] using nodup_ok _ h1)]
  exact he

theorem rdMat {ps : List (pat × exp)} {w : v} {bs : List (varN × v)} {d : exp}
    (h : getName env.v (Short n) = some w) (h1 : pick env.c w ps = some (bs,d))
    (h2 : Rd T loc x (_root_.Aux.M7PartE.bindAll bs env) d Q) : Rd T loc x env (Mat (Var (Short n)) ps) Q := by
  intro s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := h2 s hs
  refine ⟨t,r,u,k,?_,hm,hf⟩
  rw [getName_eq] at h
  obtain ⟨h3,h4⟩ := pick_ok env s w bs d ps h1
  have hv := _root_.Aux.M6PartA.evVar (env := env) (n := n) h {s with clock := k}
  rw [evaluate.eq_12, _root_.Aux.M6PartA.fix hv]
  dsimp only [HD]
  rw [if_pos h3, h4]
  exact he

theorem rdHandle {ps : List (pat × exp)} (h : Rd T loc x env a P) : Rd T loc x env (Handle a ps) P := by
  intro s hs
  obtain ⟨t,_,u,k,he,⟨w,rfl,hu,hw⟩,hf⟩ := h s hs
  refine ⟨t,_,u,k,?_,⟨w,rfl,hu,hw⟩,hf⟩
  rw [evaluate.eq_5, _root_.Aux.M6PartA.fix he]

/-- the result of a `run` -/
theorem rdSucc {i : Nat} (hc : getName env.c (Short (mlit "M_success")) = some (1,TypeStamp (mlit "M_success") i 0))
    (h : Rd T loc x env a P) : Rd T loc x env (handle_all (Con (some (Short (mlit "M_success"))) [a]) m)
      (fun w => ∃ y, w = Conv (some (TypeStamp (mlit "M_success") i 0)) [y] ∧ P y) := by
  apply rdHandle
  intro s hs
  obtain ⟨t,_,u,k,he,⟨w,rfl,hu,hw⟩,hf⟩ := h s hs
  rw [getName_eq] at hc
  exact ⟨t,_,u,k,evaluate_Success_CONS _ _ _ _ _ _ he hc,⟨_,rfl,hu,w,rfl,hw⟩,hf⟩

theorem rdGet (h : getName env.v (Short n) = some loc) : Rd T loc x env (App Opderef [Var (Short n)]) (T x) := by
  rw [getName_eq] at h
  intro s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := EvalM_read_heap True env () noProj n loc T (fun (_ : Unit) _ => False)
    (fun _ => emp) (fun _ => x) h s hs
  refine ⟨t,r,u,k,he,?_,hf⟩
  simp only [MONAD] at hm
  split at hm
  · rename_i heq
    cases heq
    exact ⟨_,rfl,rfl,hm.2⟩
  · exact hm.2.elim
  · exact hm.elim

/-- allocate the reference and run -/
theorem refE (h : Eval env a (T x)) (g : ∀ loc, Rd T loc x (write n loc env) b P) :
    Eval env (Let (some n) (App Opref [a]) b) P := by
  apply EvalSt_to_Eval env () _ P noProj
  refine EvalSt_Opref noProj b a (fun _ => x) n T () env (fun _ => emp) P () h ?_
  intro l s hs
  obtain ⟨t,_,u,k,he,⟨w,rfl,_,hw⟩,hf⟩ := g l s hs
  exact ⟨t,w,u,k,he,hw,hf⟩

/-- an exception that is raised and caught at once -/
theorem rdCatch {k : Nat} {c n1 : mlstring} {d : exp}
    (hc : getName env.c (Short c) = some (1,ExnStamp k)) (h : Eval env a P)
    (g : ∀ w, P w → Rd T loc x (write m w env) d Q) :
    Rd T loc x env (Handle (Let (some n1) (Raise (Con (some (Short c)) [a])) b)
      [(Pcon (some (Short c)) [Pvar m],d)]) Q := by
  intro s hs
  have h' : Eval env (Con (some (Short c)) [a]) (fun u => ∃ w, u = Conv (some (ExnStamp k)) [w] ∧ P w) :=
    con1 hc h fun w hw => ⟨w,rfl,hw⟩
  obtain ⟨_,j,po,i,he,w,rfl,hw⟩ := _root_.Aux.M6PartA.runPure h' s
  have hf := _root_.Aux.M6PartA.frame True (oneRef T loc x) () s j po
  obtain ⟨t,r,u,i',he',hm,hf'⟩ := g w hw _ (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
  obtain ⟨l,hl⟩ := evaluate_set_clock _ _ _ _ _ ⟨he,by simp⟩ i'
  have hl : evaluate {s with clock := l} env [Con (some (Short c)) [a]] =
      ({s with refs := s.refs ++ j,ptr_eq_oracle := po,clock := i'},Rval [Conv (some (ExnStamp k)) [w]]) := hl
  refine ⟨t,r,u,l,?_,hm,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩
  have h2 : evaluate {s with clock := l} env [Raise (Con (some (Short c)) [a])] =
      ({s with refs := s.refs ++ j,ptr_eq_oracle := po,clock := i'},Rerr (Rraise (Conv (some (ExnStamp k)) [w]))) := by
    rw [evaluate.eq_4, hl]
    rfl
  have h3 : evaluate {s with clock := l} env [Let (some n1) (Raise (Con (some (Short c)) [a])) b] =
      ({s with refs := s.refs ++ j,ptr_eq_oracle := po,clock := i'},Rerr (Rraise (Conv (some (ExnStamp k)) [w]))) := by
    rw [evaluate.eq_13, _root_.Aux.M6PartA.fix h2]
  rw [getName_eq] at hc
  rw [evaluate.eq_5, _root_.Aux.M6PartA.fix h3]
  have hp : ∀ rs, pmatch env.c rs (Pcon (some (Short c)) [Pvar m]) (Conv (some (ExnStamp k)) [w]) [] =
      Match [(m,w)] := by
    intro rs
    simp [pmatch,hc,same_type,same_ctor,pmatch_list]
  simp only [MAP,List.map_cons,List.map_nil,can_pmatch_all,hp,reduceCtorEq,↓reduceIte,
    evaluate_match.eq_2]
  rw [if_pos (by simp [pat_bindings,pats_bindings,ALL_DISTINCT])]
  have eq : ({env with v := nsAppend (alist_to_ns [(m,w)]) env.v} : sem_env v) = write m w env := by
    rcases env with ⟨⟨_,_⟩,_⟩
    rfl
  rw [eq]
  exact he'

/-! statements about `EvalM` -/

/-- a pure function whose monadic version does not use the state -/
theorem monPure {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} {H : (σ → hprop) × ffi_proj φ}
    {f : α → β} {fv : v} {g : α → M σ β γ} (hf : Arrow A B f fv) (hg : ∀ x t, g x t = (M_success (f x),t)) :
    ArrowP False H (PURE A) (MONAD B C) g fv := by
  rintro x t s _ _ ⟨⟨w,rfl,rfl,hw⟩,hs⟩
  obtain ⟨e,a,hop,run⟩ := (AppReturns_thm ..).mp (hf x) w hw
  have he : Eval e a (B (f x)) := by
    intro rs po
    obtain ⟨m,o,y,h1,h2⟩ := run rs po
    exact ⟨y,m,o,h1,h2⟩
  refine ⟨w,e,a,rfl,rfl,hop,?_⟩
  intro j
  obtain ⟨v,r,z,k,hr,hb,hf⟩ := EvalM_return False e t B (f x) a H C he _ (REFS_PRED_append j _ _ _ hs)
  refine ⟨z,v,r,k,hr,?_,REFS_PRED_FRAME_remove_junk _ _ _ _ _ _ _ hf⟩
  simpa only [MONAD,hg,st_ex_return] using hb

theorem starEmp (H : hprop) : STAR H emp = H := by
  rw [_root_.Aux.M6PartA.comm, EMP_STAR_GC]

theorem starTrue (H : hprop) : STAR H (set_sep.cond True) = H := by
  rw [_root_.Aux.M6PartA.comm]
  funext i
  apply propext
  rw [_root_.Aux.M6PartA.pureStar, true_and]

/-- read the only reference of the state -/
theorem getRef {E : β → v → Prop} (ro : Prop) (st : σ) (p : ffi_proj φ) (get : σ → α)
    (h : nsLookup env.v (Short n) = some loc) :
    EvalM ro env st (App Opderef [Var (Short n)]) (MONAD T E (fun s => (M_success (get s),s)))
      ((fun s => REF_REL T loc (get s)),p) := by
  have g := EvalM_read_heap ro env st p n loc T E (fun _ => emp) get h
  simp only [starEmp] at g
  exact g

/-- write the only reference of the state -/
theorem setRef {E : β → v → Prop} (ro : Prop) (st : σ) (p : ffi_proj φ) (get : σ → α) (set : α → σ → σ)
    (hs : ∀ s x, get (set x s) = x) (h : nsLookup env.v (Short n) = some loc) (he : Eval env e (T x)) :
    EvalM ro env st (App Opassign [Var (Short n),e]) (MONAD UNIT_TYPE E (fun s => (M_success (),set x s)))
      ((fun s => REF_REL T loc (get s)),p) := by
  have g := EvalM_write_heap ro st p n loc T (fun _ => True) E (fun _ => emp) get set x e env hs
    (fun _ _ => rfl) h (fun _ => trivial) he
  simp only [starEmp,starTrue] at g
  exact g

end Aux.MCUPartC
