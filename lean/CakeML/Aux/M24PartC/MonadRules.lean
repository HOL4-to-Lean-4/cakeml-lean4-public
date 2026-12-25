/-
  Auxiliary (kernel functions, part C): rules for monadic code.
  `Post a b S F` is a postcondition with one part for results and one for exceptions; the code is run
  forwards, and a leaf leaves the equation between the results as a goal.
-/
import CakeML.Aux.M7PartE.Monadic
import CakeML.Aux.MCUPartD.MonadRules

noncomputable section
open Classical
namespace Aux.M24PartC
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» evaluate ml_monadBase
open ml_monad_translatorBase ml_monad_translator cfStore ml_prog
open ml_translator hiding Eq And write_list
open _root_.Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {α β γ δ φ σ : Type} {ro : Prop} {H : (σ → hprop) × ffi_proj φ} {env : sem_env v} {st : σ}
  {e e1 e2 e3 : exp} {a : α → v → Prop} {b : β → v → Prop} {c : γ → v → Prop} {n m : mlstring}
  {S : α → σ → Prop} {F : β → σ → v → Prop}

/-! assertions about shapes -/

theorem asrt {ψ : Type} (s : semanticPrimitives.state ψ) {sa : shape_assert} {w : v}
    (hv : getName env.v (Short n) = some w) (hs : check_shape env.c sa w) :
    evaluate s env [Let none (Assert (ast.Ident (Short n)) sa) e] = evaluate s env [e] := by
  rw [getName_eq] at hv
  have h : evaluate s env [Assert (ast.Ident (Short n)) sa] = (s,Rval [w]) := by
    rw [evaluate.eq_18,evaluate.eq_7,hv]
    simp [HD,hs]
  rw [evaluate.eq_13,_root_.Aux.M6PartA.fix h]
  rfl

theorem asE {P : v → Prop} {sa : shape_assert} {w : v} (hv : getName env.v (Short n) = some w)
    (hs : check_shape env.c sa w) (h : ml_translator.Eval env e P) :
    ml_translator.Eval env (Let none (Assert (ast.Ident (Short n)) sa) e) P := by
  intro rs po
  obtain ⟨u,j,q,⟨hr,k,l,he⟩,hp⟩ := h rs po
  refine ⟨u,j,q,⟨hr,k,l,?_⟩,hp⟩
  rw [asrt _ hv hs]
  exact he

theorem asM {Q : σ → σ × result (List v) v → Prop} {sa : shape_assert} {w : v}
    (hv : getName env.v (Short n) = some w) (hs : check_shape env.c sa w) (h : EvalM ro env st e Q H) :
    EvalM ro env st (Let none (Assert (ast.Ident (Short n)) sa) e) Q H := by
  intro s hr
  obtain ⟨t,r,y,k,he,hp,hf⟩ := h s hr
  refine ⟨t,r,y,k,?_,hp,hf⟩
  rw [asrt _ hv hs]
  exact he

/-! the postcondition -/

def Post (a : α → v → Prop) (b : β → v → Prop) (S : α → σ → Prop) (F : β → σ → v → Prop) (_ : σ)
    (q : σ × result (List v) v) : Prop :=
  (∃ x w, q.2 = Rval [w] ∧ a x w ∧ S x q.1) ∨ (∃ y w, q.2 = Rerr (Rraise w) ∧ b y w ∧ F y q.1 w)

theorem monPost {g : M σ α β} {q : σ × result (List v) v} (h : MONAD a b g st q) :
    (∃ x w, q.2 = Rval [w] ∧ a x w ∧ g st = (M_success x,q.1)) ∨
      (∃ y w, q.2 = Rerr (Rraise w) ∧ b y w ∧ g st = (M_failure y,q.1)) := by
  obtain ⟨t,r⟩ := q
  simp only [MONAD] at h
  split at h
  · rename_i heq; obtain ⟨rfl,h⟩ := h; exact .inl ⟨_,_,rfl,h,heq⟩
  · rename_i heq; obtain ⟨rfl,h⟩ := h; exact .inr ⟨_,_,rfl,h,heq⟩
  · exact h.elim

theorem pStart {g : M σ α β}
    (h : EvalM ro env st e (Post a b (fun x s => g st = (M_success x,s)) (fun y s _ => g st = (M_failure y,s))) H) :
    EvalM ro env st e (MONAD a b g) H := by
  intro s hs
  obtain ⟨s',r,t,k,he,hp,hf⟩ := h s hs
  refine ⟨s',r,t,k,he,?_,hf⟩
  rcases hp with ⟨x,w,h1,h2,h3⟩ | ⟨y,w,h1,h2,h3⟩ <;>
    (dsimp only at h1 h3; subst h1; simp only [MONAD, h3]; exact ⟨trivial,h2⟩)

theorem pCall {g : M σ α β} (h : EvalM ro env st e (MONAD a b g) H)
    (h1 : ∀ x s, g st = (M_success x,s) → S x s)
    (h2 : ∀ y s w, g st = (M_failure y,s) → b y w → F y s w) : EvalM ro env st e (Post a b S F) H := by
  intro s hs
  obtain ⟨s',r,t,k,he,hp,hf⟩ := h s hs
  refine ⟨s',r,t,k,he,?_,hf⟩
  rcases monPost hp with ⟨x,w,g1,g2,g3⟩ | ⟨y,w,g1,g2,g3⟩
  · exact .inl ⟨x,w,g1,g2,h1 _ _ g3⟩
  · exact .inr ⟨y,w,g1,g2,h2 _ _ _ g3 g2⟩

theorem pRet {x : α} (h : ml_translator.Eval env e (a x)) (g : S x st) : EvalM ro env st e (Post a b S F) H := by
  intro s hs
  obtain ⟨w,j,po,k,he,hw⟩ := _root_.Aux.M6PartA.runPure h s
  exact ⟨_,_,_,k,he,.inl ⟨x,w,rfl,hw,g⟩,_root_.Aux.M6PartA.frame ro H st s j po⟩

theorem pBindK {S' : α → σ → Prop} {S : γ → σ → Prop}
    (h : EvalM ro env st e1 (Post a b S' F) H)
    (g : ∀ z s w, S' z s → a z w → EvalM ro (write n w env) s e2 (Post c b S F) H) :
    EvalM ro env st (Let (some n) e1 e2) (Post c b S F) H := by
  intro s hs
  obtain ⟨s',r,t,k,he,hp,hf⟩ := h s hs
  rcases hp with ⟨x,w,h1,h2,h3⟩ | ⟨y,w,h1,h2,h3⟩
  · dsimp only at h1 h3
    subst h1
    obtain ⟨u,r',t',i,he',hm,hf'⟩ := g _ _ _ h3 h2 _ (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
    obtain ⟨j,hj⟩ := _root_.Aux.M6PartA.evLet (n := some n) (e' := e2) he he'
    exact ⟨_,_,_,_,hj,hm,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩
  · dsimp only at h1 h3
    subst h1
    refine ⟨_,_,_,k,?_,.inr ⟨y,w,rfl,h2,h3⟩,hf⟩
    rw [evaluate.eq_13, _root_.Aux.M6PartA.fix he]

theorem pBind {g : M σ α β} {S : γ → σ → Prop} (h : EvalM ro env st e1 (MONAD a b g) H)
    (h1 : ∀ z s w, g st = (M_success z,s) → a z w → EvalM ro (write n w env) s e2 (Post c b S F) H)
    (h2 : ∀ y s w, g st = (M_failure y,s) → b y w → F y s w) :
    EvalM ro env st (Let (some n) e1 e2) (Post c b S F) H :=
  pBindK (S' := fun z s => g st = (M_success z,s)) (pCall h (fun _ _ h => h) h2) h1

/-- the bound expression is a compound computation -/
theorem pBindC {S : γ → σ → Prop}
    (h : EvalM ro env st e1
      (Post a b (fun z s => ∀ w, a z w → EvalM ro (write n w env) s e2 (Post c b S F) H) F) H) :
    EvalM ro env st (Let (some n) e1 e2) (Post c b S F) H := pBindK h fun _ _ _ h1 h2 => h1 _ h2

theorem letPM {P : v → Prop} {Q : σ → σ × result (List v) v → Prop} (h : ml_translator.Eval env e1 P)
    (g : ∀ u, P u → EvalM ro (write n u env) st e2 Q H) : EvalM ro env st (Let (some n) e1 e2) Q H := by
  intro s hs
  obtain ⟨w,j,po,k,he,hw⟩ := _root_.Aux.M6PartA.runPure h s
  have hf := _root_.Aux.M6PartA.frame ro H st s j po
  obtain ⟨_,_,_,_,he',hp,hg⟩ := g w hw _ (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
  obtain ⟨l,hl⟩ := _root_.Aux.M6PartA.evLet (n := some n) (e' := e2) he he'
  exact ⟨_,_,_,_,hl,hp,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hg⟩

theorem pIf {p : Prop} {Q : σ → σ × result (List v) v → Prop} (h : ml_translator.Eval env e1 (BOOL p))
    (g : p → EvalM ro env st e2 Q H) (k : ¬p → EvalM ro env st e3 Q H) : EvalM ro env st (If e1 e2 e3) Q H :=
  _root_.Aux.MCUPartD.ifM h g k

theorem pMat {k : «namespace».id mlstring mlstring} {w : v} {ps : List (pat × exp)}
    {Q : σ → σ × result (List v) v → Prop} (h : getName env.v k = some w)
    (g : ∃ bs d, pick env.c w ps = some (bs,d) ∧ EvalM ro (_root_.Aux.M7PartE.bindAll bs env) st d Q H) :
    EvalM ro env st (Mat (ast.Ident k) ps) Q H := by
  obtain ⟨bs,d,h1,h2⟩ := g
  exact matMV h h1 h2

theorem pMatPair {P R : v → Prop} {ps : List (pat × exp)}
    {Q : σ → σ × result (List v) v → Prop} (h : ml_translator.Eval env e1 P) (k : ml_translator.Eval env e2 R)
    (g : ∀ u w, P u → R w → ∃ bs d, pick env.c (Conv none [u,w]) ps = some (bs,d) ∧
      EvalM ro (_root_.Aux.M7PartE.bindAll bs env) st d Q H) :
    EvalM ro env st (Mat (Con none [e1,e2]) ps) Q H := by
  refine matM (P := fun z => ∃ u w, z = Conv none [u,w] ∧ P u ∧ R w) ?_ ?_
  · refine Eval_Con_NONE env _ [(P,e1),(R,e2)] ⟨⟨h, k, trivial⟩, ?_⟩
    rintro (_ | ⟨u, _ | ⟨w, _ | _⟩⟩) hv <;> simp [LIST_REL] at hv
    exact ⟨u, w, rfl, hv.1, hv.2⟩
  · rintro z ⟨u,w,rfl,h1,h2⟩
    exact g u w h1 h2

theorem pRaise {P : v → Prop} (h : ml_translator.Eval env e P) (g : ∀ w, P w → ∃ y, b y w ∧ F y st w) :
    EvalM ro env st (Raise e) (Post a b S F) H := by
  intro s hs
  obtain ⟨w,j,po,k,he,hw⟩ := _root_.Aux.M6PartA.runPure h s
  obtain ⟨y,g1,g2⟩ := g w hw
  refine ⟨_,_,_,k,?_,.inr ⟨y,w,rfl,g1,g2⟩,_root_.Aux.M6PartA.frame ro H st s j po⟩
  rw [evaluate.eq_4, he]
  rfl

theorem pickErr {ψ : Type} {bs : List (varN × v)} {d : exp} (w : v) {err : v} : ∀ ps : List (pat × exp),
    pick env.c w ps = some (bs,d) → ∀ s : semanticPrimitives.state ψ,
      evaluate_match s env w ps err = evaluate s (_root_.Aux.M7PartE.bindAll bs env) [d]
  | [], h, _ => by cases h
  | (p,d') :: ps, h4, s => by
    rw [pick] at h4
    cases hn : nodup (pat_bindings p) with
    | false => rw [hn] at h4; cases h4
    | true =>
      rw [hn, cond_true] at h4
      have hp := fun q => pm_ok env.c q p w []
      rw [evaluate_match_def.2, if_pos (nodup_ok _ hn)]
      cases e1 : pm env.c p w [] with
      | err => rw [e1] at h4; cases h4
      | no =>
        rw [e1] at h4 hp
        have hp : ∀ q, pmatch env.c q p w [] = No_match := hp
        rw [hp]
        exact pickErr w ps h4 s
      | ok b =>
        rw [e1] at h4 hp
        have hp : ∀ q, pmatch env.c q p w [] = Match b := hp
        rw [hp]
        dsimp only at h4
        cases ha : allFine env.c w ps with
        | false => rw [ha] at h4; cases h4
        | true => rw [ha, cond_true] at h4; cases h4; rfl

theorem handleAny {ps : List (pat × exp)} {F' : β → σ → v → Prop}
    (h : EvalM ro env st e1 (Post a b S F') H)
    (g : ∀ y s w, b y w → F' y s w →
      (∃ bs d, pick env.c w ps = some (bs,d) ∧
        EvalM ro (_root_.Aux.M7PartE.bindAll bs env) s d (Post a b S F) H)) :
    EvalM ro env st (Handle e1 ps) (Post a b S F) H := by
  intro s hs
  obtain ⟨s',r,t,k,he,hp,hf⟩ := h s hs
  rcases hp with ⟨x,w,h1,h2,h3⟩ | ⟨y,w,h1,h2,h3⟩
  · dsimp only at h1 h3
    subst h1
    refine ⟨_,_,_,k,?_,.inl ⟨x,w,rfl,h2,h3⟩,hf⟩
    rw [evaluate.eq_5, _root_.Aux.M6PartA.fix he]
  · dsimp only at h1 h3
    subst h1
    obtain ⟨bs,d,h4,h5⟩ := g _ _ _ h2 h3
    obtain ⟨u,r',t',i,he',hm,hf'⟩ := h5 _ (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
    obtain ⟨l,hl⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨he,by simp⟩ i
    obtain ⟨h6,h7⟩ := pick_ok env s' w bs d ps h4
    refine ⟨u,r',t',l,?_,hm,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩
    rw [evaluate.eq_5, _root_.Aux.M6PartA.fix hl]
    dsimp only
    rw [if_pos h6]
    exact (pickErr w ps h4 _).trans he'

theorem pHandle (h : EvalM ro env st e1
      (Post a b S (fun y s w => b y w → EvalM ro (write n w env) s e2 (Post a b S F) H)) H) :
    EvalM ro env st (Handle e1 [(Pvar n,e2)]) (Post a b S F) H := by
  refine handleAny h fun y s w hy g => ⟨[(n,w)],e2,rfl,?_⟩
  have eq : _root_.Aux.M7PartE.bindAll [(n,w)] env = write n w env := by
    rcases env with ⟨⟨_,_⟩,_⟩
    rfl
  rw [eq]
  exact g hy

/-! functions -/

def PV (P : v → Prop) : σ → σ × result (List v) v → Prop := PURE (fun _ : Unit => P) ()

/-- a monadic function applied to a value that satisfies `P` -/
def MA (ro : Prop) (H : (σ → hprop) × ffi_proj φ) (P : v → Prop) (R : σ → σ × result (List v) v → Prop) (u : v) : Prop :=
  ∀ w, P w → ∀ st s, REFS_PRED H st s → ∃ env e s' r t k, do_opapp [u,w] = some (env,e) ∧
    evaluate {s with clock := k} env [e] = (s',r) ∧ R st (t,r) ∧ REFS_PRED_FRAME ro H (st,s) (t,s')

theorem appK {P : v → Prop} {R : σ → σ × result (List v) v → Prop} (h : EvalM ro env st e1 (PV (MA ro H P R)) H)
    (g : ml_translator.Eval env e2 P) : EvalM ro env st (App Opapp [e1,e2]) R H := by
  intro s hs
  obtain ⟨t,_,_,k,he,⟨w,rfl,rfl,hw⟩,hf⟩ := Eval_IMP_PURE ro st H env e2 (fun _ : Unit => P) () g s hs
  have ht := REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf
  obtain ⟨t',_,_,i,he',⟨f,rfl,rfl,hq⟩,hf'⟩ := h t ht
  have ht' := REFS_PRED_FRAME_imp _ _ _ _ _ _ ht hf'
  obtain ⟨env',d,t2,r,u',j,hop,he2,hm,hf2⟩ := hq w hw _ _ ht'
  obtain ⟨l,hl⟩ := _root_.Aux.M6PartA.evApp he he' hop he2
  exact ⟨_,_,_,_,hl,hm,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf (REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf' hf2)⟩

theorem varK {P : v → Prop} {k : «namespace».id mlstring mlstring} {w : v} (hn : getName env.v k = some w) (hw : P w) :
    EvalM ro env st (ast.Ident k) (PV P) H := Eval_IMP_PURE ro st H env _ (fun _ : Unit => P) () (varE hn hw)

theorem varA {A : ml_monad_translator.H α σ} {B : ml_monad_translator.H β σ} {f : α → β} {k : «namespace».id mlstring mlstring} {w : v}
    (hn : getName env.v k = some w) (hw : ArrowP ro H A B f w) :
    EvalM ro env st (ast.Ident k) (ArrowM ro H A B f) H := _root_.Aux.MCUPartD.varM hn hw

theorem appA {A : α → v → Prop} {B : ml_monad_translator.H β σ} {f : α → β} {x : α}
    (h : EvalM ro env st e1 (ArrowM ro H (PURE A) B f) H) (g : EvalM ro env st e2 (PURE A x) H) :
    EvalM ro env st (App Opapp [e1,e2]) (B (f x)) H := EvalM_ArrowM ro env st H A B f e1 e2 x h g

theorem argP {x : α} (h : ml_translator.Eval env e (a x)) : EvalM ro env st e (PURE a x) H :=
  Eval_IMP_PURE ro st H env e a x h

theorem funK {P : v → Prop} {R : σ → σ × result (List v) v → Prop}
    (h : ∀ u, P u → ∀ st, EvalM ro (write n u env) st e R H) : EvalM ro env st (Fun n e) (PV (MA ro H P R)) H := by
  intro s _
  refine ⟨s,_,st,s.clock,evaluate.eq_8 _ _ _ _,⟨_,rfl,rfl,?_⟩,REFS_PRED_FRAME_same _ _ _ _⟩
  intro w hw st s hs
  obtain ⟨s',r,t,k,he,hp,hf⟩ := h w hw st s hs
  exact ⟨write n w env,e,s',r,t,k,by simp [do_opapp,write],he,hp,hf⟩

theorem recK {P : v → Prop} {R : σ → σ × result (List v) v → Prop} {fs : List (mlstring × mlstring × exp)} {f : mlstring}
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR f fs = some (n,e))
    (h : ∀ u, P u → ∀ st, EvalM ro (write n u (recEnv fs env)) st e R H) : MA ro H P R (Recclosure env fs f) := by
  intro w hw st s hs
  obtain ⟨s',r,t,k,he,hp,hf⟩ := h w hw st s hs
  refine ⟨write n w (recEnv fs env),e,s',r,t,k,?_,he,hp,hf⟩
  rw [findR_eq] at h2
  have h1 := nodup_ok _ h1
  simp only [do_opapp]
  rw [if_pos (by simpa [MAP] using h1), h2]
  rfl

section Rec
variable {fs : List (mlstring × mlstring × exp)} {k n1 n2 n3 : mlstring}

theorem mrec1 {R : ml_monad_translator.H β σ} {f : α → β} (μ : α → Nat)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,e))
    (h : ∀ x, (∀ x', μ x' < μ x → MA ro H (a x') (R (f x')) (Recclosure env fs k)) →
      ∀ u1, a x u1 → ∀ st, EvalM ro (write n1 u1 (recEnv fs env)) st e (R (f x)) H) :
    ArrowP ro H (PURE a) R f (Recclosure env fs k) := by
  have key : ∀ m x, μ x = m → ∀ u1, a x u1 → ∀ st, EvalM ro (write n1 u1 (recEnv fs env)) st e (R (f x)) H := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rintro x rfl
      exact h x fun x' hl => recK h1 h2 (ih _ hl x' rfl)
  exact _root_.Aux.MCUPartD.recM h1 h2 fun st w x hw => key _ x rfl w hw st

theorem mrec2 {R : ml_monad_translator.H γ σ} {f : α → β → γ} (μ : α → β → Nat)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 e))
    (h : ∀ x y, (∀ x' y', μ x' y' < μ x y → MA ro H (a x') (PV (MA ro H (b y') (R (f x' y')))) (Recclosure env fs k)) →
      ∀ u1 u2, a x u1 → b y u2 → ∀ st, EvalM ro (write n2 u2 (write n1 u1 (recEnv fs env))) st e (R (f x y)) H) :
    ArrowP ro H (PURE a) (ArrowM ro H (PURE b) R) f (Recclosure env fs k) := by
  have key : ∀ m x y, μ x y = m → ∀ u1 u2, a x u1 → b y u2 → ∀ st,
      EvalM ro (write n2 u2 (write n1 u1 (recEnv fs env))) st e (R (f x y)) H := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rintro x y rfl
      exact h x y fun x' y' hl => recK h1 h2 fun u1 hu1 st => funK fun u2 hu2 st => ih _ hl x' y' rfl u1 u2 hu1 hu2 st
  exact _root_.Aux.MCUPartD.recM h1 h2 fun st w x hw =>
    _root_.Aux.MCUPartD.funM fun st w' y hw' => key _ x y rfl w w' hw hw' st

theorem mrec3 {R : ml_monad_translator.H δ σ} {f : α → β → γ → δ} (μ : α → β → γ → Nat)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 (Fun n3 e)))
    (h : ∀ x y z, (∀ x' y' z', μ x' y' z' < μ x y z →
        MA ro H (a x') (PV (MA ro H (b y') (PV (MA ro H (c z') (R (f x' y' z')))))) (Recclosure env fs k)) →
      ∀ u1 u2 u3, a x u1 → b y u2 → c z u3 → ∀ st,
        EvalM ro (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env)))) st e (R (f x y z)) H) :
    ArrowP ro H (PURE a) (ArrowM ro H (PURE b) (ArrowM ro H (PURE c) R)) f (Recclosure env fs k) := by
  have key : ∀ m x y z, μ x y z = m → ∀ u1 u2 u3, a x u1 → b y u2 → c z u3 → ∀ st,
      EvalM ro (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env)))) st e (R (f x y z)) H := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rintro x y z rfl
      exact h x y z fun x' y' z' hl => recK h1 h2 fun u1 hu1 st => funK fun u2 hu2 st => funK fun u3 hu3 st =>
        ih _ hl x' y' z' rfl u1 u2 u3 hu1 hu2 hu3 st
  exact _root_.Aux.MCUPartD.recM h1 h2 fun st w x hw => _root_.Aux.MCUPartD.funM fun st w' y hw' =>
    _root_.Aux.MCUPartD.funM fun st w3 z hw3 => key _ x y z rfl w w' w3 hw hw' hw3 st
end Rec

/-! closures of several arguments -/

theorem mcl1 {R : ml_monad_translator.H β σ} {f : α → β}
    (h : ∀ x u1, a x u1 → ∀ st, EvalM ro (write n u1 env) st e (R (f x)) H) :
    ArrowP ro H (PURE a) R f (Closure env n e) := clM fun st w x hw => h x w hw st

theorem mcl2 {n2 : mlstring} {R : ml_monad_translator.H γ σ} {f : α → β → γ}
    (h : ∀ x y u1 u2, a x u1 → b y u2 → ∀ st, EvalM ro (write n2 u2 (write n u1 env)) st e (R (f x y)) H) :
    ArrowP ro H (PURE a) (ArrowM ro H (PURE b) R) f (Closure env n (Fun n2 e)) :=
  clM fun st w x hw => _root_.Aux.MCUPartD.funM fun st w' y hw' => h x y w w' hw hw' st

theorem mcl3 {n2 n3 : mlstring} {R : ml_monad_translator.H δ σ} {f : α → β → γ → δ}
    (h : ∀ x y z u1 u2 u3, a x u1 → b y u2 → c z u3 → ∀ st,
      EvalM ro (write n3 u3 (write n2 u2 (write n u1 env))) st e (R (f x y z)) H) :
    ArrowP ro H (PURE a) (ArrowM ro H (PURE b) (ArrowM ro H (PURE c) R)) f (Closure env n (Fun n2 (Fun n3 e))) :=
  clM fun st w x hw => _root_.Aux.MCUPartD.funM fun st w' y hw' => _root_.Aux.MCUPartD.funM fun st w3 z hw3 =>
    h x y z w w' w3 hw hw' hw3 st

end Aux.M24PartC
