/-
  Auxiliary (part M15C): evaluation rules for monadic code in a form that a syntax directed tactic can use.
  `Ev H env st e (Out A E o)`: from the state `st` the code `e` has the outcome `o` (a result and a new state).
  `MAp H P R u`: the value `u`, applied to an argument that satisfies `P` in the state `st`, behaves as `R st`.
-/
import CakeML.Aux.MCUPartC.Tactic
import CakeML.Aux.MCUPartD.MonadRules

noncomputable section
open Classical
namespace Aux.M15PartC
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» evaluate ml_monadBase
open ml_monad_translatorBase ml_monad_translator cfStore ml_prog
open ml_translator hiding Eq And write_list
open _root_.Aux.M7PartE (getName getName_eq pick pick_ok pm pm_ok nodup nodup_ok allFine allFine_ok fine_ok
  findR findR_eq recEnv Ap)
open _root_.Aux.M6PartA (fix runPure frame evVar evLet evApp)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {α β γ δ ε σ φ : Type} {H : (σ → hprop) × ffi_proj φ} {env : sem_env v} {st : σ}
  {a b e : exp} {P P1 P2 P3 P4 : v → Prop} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} {D : δ → v → Prop}
  {E : ε → v → Prop}

/-- an outcome -/
def Out (A : α → v → Prop) (E : ε → v → Prop) : exc α ε × σ → σ × result (List v) v → Prop
  | (.M_success x,s),q => s = q.1 ∧ ∃ w, q.2 = Rval [w] ∧ A x w
  | (.M_failure x,s),q => s = q.1 ∧ ∃ w, q.2 = Rerr (Rraise w) ∧ E x w

/-- a value, in an unchanged state -/
def Pur (Q : v → Prop) (st : σ) (q : σ × result (List v) v) : Prop := ∃ w, q.2 = Rval [w] ∧ st = q.1 ∧ Q w

theorem out_monad {f : M σ α ε} {q : σ × result (List v) v} : Out A E (f st) q ↔ MONAD A E f st q := by
  obtain ⟨t,r⟩ := q
  simp only [MONAD]
  rcases f st with ⟨x | x,s⟩
  · rcases r with (_ | ⟨w,_ | _⟩) | (_ | _) <;> simp [Out]
  · rcases r with (_ | ⟨w,_ | _⟩) | (_ | _) <;> simp [Out]

def Ev (H : (σ → hprop) × ffi_proj φ) (env : sem_env v) (st : σ) (e : exp)
    (Q : σ × result (List v) v → Prop) : Prop :=
  ∀ s, REFS_PRED H st s → ∃ s' r t k,
    evaluate {s with clock := k} env [e] = (s',r) ∧ Q (t,r) ∧ REFS_PRED_FRAME False H (st,s) (t,s')

theorem ev_start {f : M σ α ε} (h : Ev H env st e (Out A E (f st))) : EvalM False env st e (MONAD A E f) H := by
  intro s hs
  obtain ⟨s',r,t,k,h1,h2,h3⟩ := h s hs
  exact ⟨s',r,t,k,h1,out_monad.mp h2,h3⟩

theorem ev_of {f : M σ α ε} (h : EvalM False env st e (MONAD A E f) H) : Ev H env st e (Out A E (f st)) := by
  intro s hs
  obtain ⟨s',r,t,k,h1,h2,h3⟩ := h s hs
  exact ⟨s',r,t,k,h1,out_monad.mpr h2,h3⟩

theorem ev_conv {o o' : exc α ε × σ} (h : Ev H env st e (Out A E o)) (g : o' = o) : Ev H env st e (Out A E o') :=
  g ▸ h

variable {Q : σ × result (List v) v → Prop}

theorem ev_mat {ps : List (pat × exp)} (h : ml_translator.Eval env a P)
    (g : ∀ w, P w → ∃ bs d, pick env.c w ps = some (bs,d) ∧ Ev H (_root_.Aux.M7PartE.bindAll bs env) st d Q) :
    Ev H env st (Mat a ps) Q := by
  have := _root_.Aux.M7PartE.matM (ro := False) (H := H) (st := st) (Q := fun _ => Q) h g
  exact this

theorem ev_matV {n : «namespace».id mlstring mlstring} {w : v} {ps : List (pat × exp)}
    (h : getName env.v n = some w)
    (g : ∃ bs d, pick env.c w ps = some (bs,d) ∧ Ev H (_root_.Aux.M7PartE.bindAll bs env) st d Q) :
    Ev H env st (Mat (Ident n) ps) Q :=
  ev_mat (_root_.Aux.M7PartE.varE (P := fun u => u = w) h rfl) fun _ hu => by rw [hu]; exact g

theorem ev_matC {R : v → Prop} {ps : List (pat × exp)} (h : ml_translator.Eval env a P) (k : ml_translator.Eval env b R)
    (g : ∀ u w, P u → R w → ∃ bs d, pick env.c (Conv none [u,w]) ps = some (bs,d) ∧
      Ev H (_root_.Aux.M7PartE.bindAll bs env) st d Q) :
    Ev H env st (Mat (Con none [a,b]) ps) Q := by
  refine ev_mat (P := fun z => ∃ u w, z = Conv none [u,w] ∧ P u ∧ R w) ?_ ?_
  · refine Eval_Con_NONE env _ [(P,a),(R,b)] ⟨⟨h, k, trivial⟩, ?_⟩
    rintro (_ | ⟨u, _ | ⟨w, _ | _⟩⟩) hv <;> simp [LIST_REL] at hv
    exact ⟨u, w, rfl, hv.1, hv.2⟩
  · rintro z ⟨u,w,rfl,h1,h2⟩
    exact g u w h1 h2

theorem pickM {w : v} {ps : List (pat × exp)} (bs : List (varN × v)) (d : exp)
    (h : pick env.c w ps = some (bs,d)) (g : Ev H (_root_.Aux.M7PartE.bindAll bs env) st d Q) :
    ∃ bs d, pick env.c w ps = some (bs,d) ∧ Ev H (_root_.Aux.M7PartE.bindAll bs env) st d Q := ⟨bs,d,h,g⟩

theorem ev_if {p : Prop} {c : exp} (h : ml_translator.Eval env a (BOOL p)) (g : p → Ev H env st b Q)
    (k : ¬p → Ev H env st c Q) : Ev H env st (If a b c) Q :=
  _root_.Aux.MCUPartD.ifM (ro := False) (Q := fun _ => Q) h g k

theorem ev_ret {x : α} {o : exc α ε × σ} (h : ml_translator.Eval env e (A x)) (g : o = (.M_success x,st)) :
    Ev H env st e (Out A E o) := by
  subst g
  intro s hs
  obtain ⟨w,j,po,k,he,hw⟩ := runPure h s
  exact ⟨_,_,st,k,he,⟨rfl,w,rfl,hw⟩,frame _ _ _ _ _ _⟩

/-- a pure let -/
theorem ev_letP {n : Option mlstring} (h : ml_translator.Eval env a P)
    (g : ∀ u, P u → Ev H ⟨nsOptBind n u env.v,env.c⟩ st b Q) : Ev H env st (Let n a b) Q := by
  intro s hs
  obtain ⟨w,j,po,k,he,hw⟩ := runPure h s
  have hf := frame False H st s j po
  obtain ⟨t,r,u,i,he',hm,hf'⟩ := g w hw _ (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
  obtain ⟨l,hl⟩ := evLet (n := n) he he'
  exact ⟨_,_,_,l,hl,hm,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩

theorem ev_letQ {n : mlstring} (h : ml_translator.Eval env a P)
    (g : ∀ u, P u → Ev H (write n u env) st b Q) : Ev H env st (Let (some n) a b) Q := ev_letP h g

theorem letErr {n : Option mlstring} {s t : state φ} {er}
    (h : evaluate s env [a] = (t,Rerr er)) : evaluate s env [Let n a b] = (t,Rerr er) := by
  rw [evaluate.eq_13, fix h]

theorem ev_bind {n : Option mlstring} {o1 : exc β ε × σ} {o : exc α ε × σ} (h : Ev H env st a (Out B E o1))
    (g : ∀ z s2 w, o1 = (.M_success z,s2) → B z w → Ev H ⟨nsOptBind n w env.v,env.c⟩ s2 b (Out A E o))
    (k : ∀ x s2, o1 = (.M_failure x,s2) → o = (.M_failure x,s2)) : Ev H env st (Let n a b) (Out A E o) := by
  intro s hs
  obtain ⟨t,r,u,i,he,hm,hf⟩ := h s hs
  rcases o1 with ⟨x | x,s2⟩
  · obtain ⟨rfl,w,rfl,hw⟩ := hm
    obtain ⟨t',r,u',j,he',hm',hf'⟩ := g x _ w rfl hw t (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
    obtain ⟨l,hl⟩ := evLet (n := n) he he'
    exact ⟨_,_,_,l,hl,hm',REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩
  · obtain ⟨rfl,w,rfl,hw⟩ := hm
    cases k x _ rfl
    exact ⟨_,_,_,i,letErr he,⟨rfl,w,rfl,hw⟩,hf⟩

theorem ev_let {n : mlstring} {o1 : exc β ε × σ} {o : exc α ε × σ} (h : Ev H env st a (Out B E o1))
    (g : ∀ z s2 w, o1 = (.M_success z,s2) → B z w → Ev H (write n w env) s2 b (Out A E o))
    (k : ∀ x s2, o1 = (.M_failure x,s2) → o = (.M_failure x,s2)) : Ev H env st (Let (some n) a b) (Out A E o) :=
  ev_bind h g k

theorem ev_letN {o1 : exc β ε × σ} {o : exc α ε × σ} (h : Ev H env st a (Out B E o1))
    (g : ∀ z s2 w, o1 = (.M_success z,s2) → B z w → Ev H env s2 b (Out A E o))
    (k : ∀ x s2, o1 = (.M_failure x,s2) → o = (.M_failure x,s2)) : Ev H env st (Let none a b) (Out A E o) :=
  ev_bind h g k

/-- the first computation is known to succeed -/
theorem ev_letS {n : mlstring} {z : β} {s2 : σ} {o : exc α ε × σ} (h : Ev H env st a (Out B E (.M_success z,s2)))
    (g : ∀ w, B z w → Ev H (write n w env) s2 b (Out A E o)) : Ev H env st (Let (some n) a b) (Out A E o) :=
  ev_bind h (fun _ _ w h hw => by cases h; exact g w hw) (fun _ _ h => by cases h)

theorem ev_letNS {z : β} {s2 : σ} {o : exc α ε × σ} (h : Ev H env st a (Out B E (.M_success z,s2)))
    (g : ∀ w, B z w → Ev H env s2 b (Out A E o)) : Ev H env st (Let none a b) (Out A E o) :=
  ev_bind h (fun _ _ w h hw => by cases h; exact g w hw) (fun _ _ h => by cases h)

/-! assertions -/

theorem assertRun {n : mlstring} {sa : shape_assert} {u : v} (h : getName env.v (Short n) = some u)
    (g : check_shape env.c sa u) (s : state φ) :
    evaluate s env [Assert (Ident (Short n)) sa] = (s,Rval [u]) := by
  rw [getName_eq] at h
  have hv := evVar (env := env) (n := n) h s
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [show evaluate s env [Ident (Short n)] = _ from hv]
  simp only [HD]
  rw [if_pos g]

theorem ev_assert {n : mlstring} {sa : shape_assert} {u : v} (h : getName env.v (Short n) = some u)
    (g : check_shape env.c sa u) (k : Ev H env st b Q) : Ev H env st (Let none (Assert (Ident (Short n)) sa) b) Q := by
  intro s hs
  obtain ⟨t,r,z,i,he,hm,hf⟩ := k s hs
  obtain ⟨l,hl⟩ := evLet (n := none) (assertRun h g {s with clock := i}) he
  exact ⟨_,_,_,l,hl,hm,hf⟩

theorem assertE {n : mlstring} {sa : shape_assert} {u : v} (h : getName env.v (Short n) = some u)
    (g : check_shape env.c sa u) (k : ml_translator.Eval env b P) :
    ml_translator.Eval env (Let none (Assert (Ident (Short n)) sa) b) P := by
  refine _root_.Aux.MCUPartC.letN (P := fun _ => True) ?_ fun _ _ => k
  intro rs po
  refine ⟨u,[],po,?_,trivial⟩
  rw [List.append_nil]
  exact ⟨rfl,0,0,assertRun h g _⟩

/-! raise and handle -/

theorem ev_raise {n : «namespace».id mlstring mlstring} {k : Nat} {x : ε} {o : exc α ε × σ}
    (hc : getName env.c n = some (1,ExnStamp k)) (h : ml_translator.Eval env a P)
    (hE : ∀ w, P w → E x (Conv (some (ExnStamp k)) [w])) (g : o = (.M_failure x,st)) :
    Ev H env st (Raise (Con (some n) [a])) (Out A E o) := by
  subst g
  exact ev_of (f := fun s => (.M_failure x,s))
    (_root_.Aux.MCUPartD.raise1 (_root_.Aux.MCUPartD.cons_ok hc) h hE rfl)

/-- a raised variable -/
theorem ev_raiseV {x : ε} {o : exc α ε × σ} (h : ml_translator.Eval env a (E x)) (g : o = (.M_failure x,st)) :
    Ev H env st (Raise a) (Out A E o) := by
  subst g
  intro s hs
  obtain ⟨w,j,po,k,he,hw⟩ := runPure h s
  refine ⟨{s with refs := s.refs ++ j,ptr_eq_oracle := po},_,st,k,?_,⟨rfl,w,rfl,hw⟩,frame False H st s j po⟩
  rw [evaluate.eq_4, he]
  rfl

def missAll (c : «namespace» mlstring mlstring (Nat × stamp)) (w : v) : List (pat × exp) → Bool
  | [] => true
  | (p,_) :: ps => nodup (pat_bindings p) && ((match pm c p w [] with | .no => true | _ => false) && missAll c w ps)

theorem pick_okX (env : sem_env v) (s : state φ) (w : v) (bs : List (varN × v)) (e : exp) :
    ∀ ps, pick env.c w ps = some (bs,e) →
      can_pmatch_all env.c s.refs (MAP Prod.fst ps) w ∧
      ∀ r, evaluate_match s env w ps r = evaluate s (_root_.Aux.M7PartE.bindAll bs env) [e]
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
        obtain ⟨h1, h2⟩ := pick_okX env s w bs e ps h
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

theorem miss_ok (env : sem_env v) (s : state φ) (w : v) :
    ∀ ps, missAll env.c w ps = true → can_pmatch_all env.c s.refs (MAP Prod.fst ps) w ∧
      ∀ r, evaluate_match s env w ps r = (s,Rerr (Rraise r))
  | [], _ => ⟨trivial,fun r => evaluate_match_def.1 ..⟩
  | (p,d) :: ps, h => by
    simp only [missAll, Bool.and_eq_true] at h
    obtain ⟨h1,h2,h3⟩ := h
    have hp := fun q => pm_ok env.c q p w []
    cases e1 : pm env.c p w [] with
    | err => rw [e1] at h2; cases h2
    | ok => rw [e1] at h2; cases h2
    | no =>
      rw [e1] at hp
      have hp : ∀ q, pmatch env.c q p w [] = No_match := hp
      obtain ⟨g1, g2⟩ := miss_ok env s w ps h3
      constructor
      · simp only [MAP, List.map_cons, can_pmatch_all]
        rw [if_neg (by rw [hp]; simp)]
        exact g1
      · intro j
        rw [evaluate_match_def.2, if_pos (nodup_ok _ h1), hp]
        exact g2 j

theorem ev_handle {ps : List (pat × exp)} {o1 o : exc α ε × σ} (h : Ev H env st a (Out A E o1))
    (g : ∀ z s2, o1 = (.M_success z,s2) → o = (.M_success z,s2))
    (k : ∀ x s2 w, o1 = (.M_failure x,s2) → E x w →
      (∃ bs d, pick env.c w ps = some (bs,d) ∧ Ev H (_root_.Aux.M7PartE.bindAll bs env) s2 d (Out A E o)) ∨
      (missAll env.c w ps = true ∧ o = (.M_failure x,s2))) : Ev H env st (Handle a ps) (Out A E o) := by
  intro s hs
  obtain ⟨t,r,u,i,he,hm,hf⟩ := h s hs
  rcases o1 with ⟨x | x,s2⟩
  · obtain ⟨rfl,w,rfl,hw⟩ := hm
    cases g x _ rfl
    exact ⟨_,_,_,i,by rw [evaluate.eq_5, fix he],⟨rfl,w,rfl,hw⟩,hf⟩
  · obtain ⟨rfl,w,rfl,hw⟩ := hm
    have hr : ∀ l t', evaluate {s with clock := l} env [a] = (t',Rerr (Rraise w)) →
        can_pmatch_all env.c t'.refs (MAP Prod.fst ps) w →
        evaluate {s with clock := l} env [Handle a ps] = evaluate_match t' env w ps w := by
      intro l t' h1 h2
      rw [evaluate.eq_5, fix h1]
      dsimp only
      rw [if_pos h2]
    rcases k x _ w rfl hw with ⟨bs,d,h1,h2⟩ | ⟨h1,rfl⟩
    · obtain ⟨t',r,u',j,he',hm',hf'⟩ := h2 t (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
      obtain ⟨l,hl⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨he,by simp⟩ j
      have hl : evaluate {s with clock := l} env [a] = ({t with clock := j},Rerr (Rraise w)) := hl
      obtain ⟨h3,h4⟩ := pick_okX env {t with clock := j} w bs d ps h1
      refine ⟨t',r,u',l,?_,hm',REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩
      rw [hr _ _ hl h3, h4]
      exact he'
    · obtain ⟨h3,h4⟩ := miss_ok env t w ps h1
      exact ⟨t,_,_,i,by rw [hr _ _ he h3, h4],⟨rfl,w,rfl,hw⟩,hf⟩

/-! functions -/

def MAp (H : (σ → hprop) × ffi_proj φ) (P : v → Prop) (R : σ → σ × result (List v) v → Prop) (u : v) : Prop :=
  ∀ w, P w → ∀ st s, REFS_PRED H st s → ∃ env e, do_opapp [u,w] = some (env,e) ∧
    ∃ s' r t k, evaluate {s with clock := k} env [e] = (s',r) ∧ R st (t,r) ∧ REFS_PRED_FRAME False H (st,s) (t,s')

variable {R R' : σ → σ × result (List v) v → Prop} {u : v}

def MAp2 (H : (σ → hprop) × ffi_proj φ) (P1 P2 : v → Prop) (R : σ → σ × result (List v) v → Prop) : v → Prop :=
  MAp H P1 (Pur (MAp H P2 R))
def MAp3 (H : (σ → hprop) × ffi_proj φ) (P1 P2 P3 : v → Prop) (R : σ → σ × result (List v) v → Prop) : v → Prop :=
  MAp H P1 (Pur (MAp2 H P2 P3 R))
def MAp4 (H : (σ → hprop) × ffi_proj φ) (P1 P2 P3 P4 : v → Prop) (R : σ → σ × result (List v) v → Prop) : v → Prop :=
  MAp H P1 (Pur (MAp3 H P2 P3 P4 R))

theorem map_mono (h : MAp H P R u) (g : ∀ st q, R st q → R' st q) : MAp H P R' u := by
  intro w hw st s hs
  obtain ⟨env,e,h1,s',r,t,k,h2,h3,h4⟩ := h w hw st s hs
  exact ⟨env,e,h1,s',r,t,k,h2,g _ _ h3,h4⟩

theorem pur_mono {P Q : v → Prop} (h : ∀ w, P w → Q w) {st : σ} {q} (g : Pur P st q) : Pur Q st q := by
  obtain ⟨w,h1,h2,h3⟩ := g
  exact ⟨w,h1,h2,h w h3⟩

theorem ofArrowP {T : ml_monad_translator.H β σ} {f : α → β} (h : ArrowP False H (PURE A) T f u) (x : α) :
    MAp H (A x) (T (f x)) u := by
  intro w hw st s hs
  obtain ⟨_,env,e,_,he,hop,g⟩ := h x st s st (Rval [w]) ⟨⟨w,rfl,rfl,hw⟩,hs⟩
  cases he
  obtain ⟨t,s',r,k,h1,h2,h3⟩ := g []
  refine ⟨env,e,hop,s',r,t,k,?_,h2,h3⟩
  rw [← h1, List.append_nil]

theorem toArrowP {T : ml_monad_translator.H β σ} {f : α → β} (h : ∀ x, MAp H (A x) (T (f x)) u) :
    ArrowP False H (PURE A) T f u := by
  rintro x t s t' r ⟨⟨w,rfl,rfl,hw⟩,hs⟩
  obtain ⟨env,e,hop,_⟩ := h x w hw _ s hs
  refine ⟨w,env,e,rfl,rfl,hop,?_⟩
  intro j
  obtain ⟨env',e',hop',s',r,t',k,h2,h3,h4⟩ := h x w hw _ _ (REFS_PRED_append j _ _ _ hs)
  rw [hop] at hop'
  cases hop'
  exact ⟨t',s',r,k,h2,h3,REFS_PRED_FRAME_remove_junk _ _ _ _ _ _ _ h4⟩

theorem marr1 {f : α → M σ β ε} {x : α} (h : ArrowP False H (PURE A) (MONAD B E) f u) :
    MAp H (A x) (fun st => Out B E (f x st)) u := map_mono (ofArrowP h x) fun _ _ h => out_monad.mpr h

theorem marr2 {f : α → β → M σ γ ε} {x : α} {y : β}
    (h : ArrowP False H (PURE A) (ArrowM False H (PURE B) (MONAD C E)) f u) :
    MAp2 H (A x) (B y) (fun st => Out C E (f x y st)) u :=
  map_mono (ofArrowP h x) fun _ _ h => pur_mono (fun _ h => marr1 h) h

theorem marr3 {f : α → β → γ → M σ δ ε} {x : α} {y : β} {z : γ}
    (h : ArrowP False H (PURE A) (ArrowM False H (PURE B) (ArrowM False H (PURE C) (MONAD D E))) f u) :
    MAp3 H (A x) (B y) (C z) (fun st => Out D E (f x y z st)) u :=
  map_mono (ofArrowP h x) fun _ _ h => pur_mono (fun _ h => marr2 h) h

theorem toM1 {f : α → M σ β ε} (h : ∀ x, MAp H (A x) (fun st => Out B E (f x st)) u) :
    ArrowP False H (PURE A) (MONAD B E) f u :=
  toArrowP fun x => map_mono (h x) fun _ _ h => out_monad.mp h

/-- a pure function whose monadic version does not use the state -/
theorem map_var {n : «namespace».id mlstring mlstring} (h : getName env.v n = some u) (g : P u) :
    Ev H env st (Ident n) (Pur P st) := by
  intro s hs
  refine ⟨s,Rval [u],st,s.clock,?_,⟨u,rfl,rfl,g⟩,REFS_PRED_FRAME_same _ _ _ _⟩
  rw [getName_eq] at h
  rw [evaluate_def.2.2.2.2.2.2.1, h]

theorem ev_app (h : Ev H env st a (Pur (MAp H P R) st)) (g : ml_translator.Eval env b P) :
    Ev H env st (App Opapp [a,b]) (R st) := by
  intro s hs
  obtain ⟨w,j,po,k,he,hw⟩ := runPure g s
  have hf := frame False H st s j po
  have ht := REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf
  obtain ⟨t',_,_,i,he',⟨f,rfl,rfl,hq⟩,hf'⟩ := h _ ht
  have ht' := REFS_PRED_FRAME_imp _ _ _ _ _ _ ht hf'
  obtain ⟨env',d,hop,t2,r,u',j,he2,hm,hf2⟩ := hq w hw _ t' ht'
  obtain ⟨l,hl⟩ := evApp he he' hop he2
  exact ⟨_,_,_,_,hl,hm,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf (REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf' hf2)⟩

section
variable {n : «namespace».id mlstring mlstring} {a1 a2 a3 a4 : exp}
theorem ev_app1 (h : getName env.v n = some u) (g : MAp H P1 R u) (h1 : ml_translator.Eval env a1 P1) :
    Ev H env st (App Opapp [Ident n,a1]) (R st) := ev_app (map_var h g) h1
theorem ev_app2 (h : getName env.v n = some u) (g : MAp2 H P1 P2 R u) (h1 : ml_translator.Eval env a1 P1)
    (h2 : ml_translator.Eval env a2 P2) :
    Ev H env st (App Opapp [App Opapp [Ident n,a1],a2]) (R st) := ev_app (ev_app (map_var h g) h1) h2
theorem ev_app3 (h : getName env.v n = some u) (g : MAp3 H P1 P2 P3 R u) (h1 : ml_translator.Eval env a1 P1)
    (h2 : ml_translator.Eval env a2 P2) (h3 : ml_translator.Eval env a3 P3) :
    Ev H env st (App Opapp [App Opapp [App Opapp [Ident n,a1],a2],a3]) (R st) :=
  ev_app (ev_app (ev_app (map_var h g) h1) h2) h3
theorem ev_app4 (h : getName env.v n = some u) (g : MAp4 H P1 P2 P3 P4 R u) (h1 : ml_translator.Eval env a1 P1)
    (h2 : ml_translator.Eval env a2 P2) (h3 : ml_translator.Eval env a3 P3) (h4 : ml_translator.Eval env a4 P4) :
    Ev H env st (App Opapp [App Opapp [App Opapp [App Opapp [Ident n,a1],a2],a3],a4]) (R st) :=
  ev_app (ev_app (ev_app (ev_app (map_var h g) h1) h2) h3) h4
end

theorem ev_funV {n : mlstring} (h : P (Closure env n e)) : Ev H env st (Fun n e) (Pur P st) := by
  intro s hs
  refine ⟨s,_,st,s.clock,?_,⟨_,rfl,rfl,h⟩,REFS_PRED_FRAME_same _ _ _ _⟩
  exact evaluate.eq_8 _ _ _ _

theorem map_cl {n : mlstring} (h : ∀ u, P u → ∀ st, Ev H (write n u env) st e (R st)) :
    MAp H P R (Closure env n e) :=
  fun w hw st s hs => ⟨write n w env,e,by simp [do_opapp,write],h w hw st s hs⟩

theorem map_rec {fs : List (mlstring × mlstring × exp)} {k n : mlstring}
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n,e))
    (h : ∀ u, P u → ∀ st, Ev H (write n u (recEnv fs env)) st e (R st)) : MAp H P R (Recclosure env fs k) := by
  intro w hw st s hs
  refine ⟨write n w (recEnv fs env),e,?_,h w hw st s hs⟩
  rw [findR_eq] at h2
  have h1 := nodup_ok _ h1
  simp only [do_opapp]
  rw [if_pos (by simpa [MAP] using h1), h2]
  rfl

/-! monadic closures -/

section
variable {n1 n2 n3 : mlstring}
theorem mcl1 {f : α → M σ β ε} (h : ∀ x st u1, A x u1 → Ev H (write n1 u1 env) st e (Out B E (f x st))) :
    ArrowP False H (PURE A) (MONAD B E) f (Closure env n1 e) :=
  toM1 fun x => map_cl fun u hu st => h x st u hu

theorem mcl2 {f : α → β → M σ γ ε}
    (h : ∀ x y st u1 u2, A x u1 → B y u2 → Ev H (write n2 u2 (write n1 u1 env)) st e (Out C E (f x y st))) :
    ArrowP False H (PURE A) (ArrowM False H (PURE B) (MONAD C E)) f (Closure env n1 (Fun n2 e)) :=
  toArrowP fun x => map_cl fun u hu _ => ev_funV (mcl1 fun y st u2 hu2 => h x y st u u2 hu hu2)

theorem mcl3 {f : α → β → γ → M σ δ ε}
    (h : ∀ x y z st u1 u2 u3, A x u1 → B y u2 → C z u3 →
      Ev H (write n3 u3 (write n2 u2 (write n1 u1 env))) st e (Out D E (f x y z st))) :
    ArrowP False H (PURE A) (ArrowM False H (PURE B) (ArrowM False H (PURE C) (MONAD D E))) f
      (Closure env n1 (Fun n2 (Fun n3 e))) :=
  toArrowP fun x => map_cl fun u hu _ => ev_funV (mcl2 fun y z st u2 u3 hu2 hu3 => h x y z st u u2 u3 hu hu2 hu3)

/-- a monadic function as an argument -/
theorem funMP {f : α → M σ β ε} (h : ∀ x st u1, A x u1 → Ev H (write n1 u1 env) st e (Out B E (f x st))) :
    ml_translator.Eval env (Fun n1 e) (ArrowP False H (PURE A) (MONAD B E) f) :=
  _root_.Aux.M5PartA.funIff.mpr (mcl1 h)

variable {fs : List (mlstring × mlstring × exp)} {k : mlstring}

theorem mrec1 {f : α → M σ β ε} (μ : α → Nat)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,e))
    (h : ∀ x, (∀ x', μ x' < μ x → MAp H (A x') (fun st => Out B E (f x' st)) (Recclosure env fs k)) →
      ∀ st u1, A x u1 → Ev H (write n1 u1 (recEnv fs env)) st e (Out B E (f x st))) :
    ArrowP False H (PURE A) (MONAD B E) f (Recclosure env fs k) := by
  apply toM1
  intro x
  generalize hm : μ x = m
  induction m using Nat.strongRecOn generalizing x with
  | ind m ih =>
    subst hm
    exact map_rec h1 h2 fun u hu st => h x (fun x' hl => ih _ hl x' rfl) st u hu

theorem mrec2 {f : α → β → M σ γ ε} (μ : α → β → Nat)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 e))
    (h : ∀ x y, (∀ x' y', μ x' y' < μ x y →
        MAp2 H (A x') (B y') (fun st => Out C E (f x' y' st)) (Recclosure env fs k)) →
      ∀ st u1 u2, A x u1 → B y u2 → Ev H (write n2 u2 (write n1 u1 (recEnv fs env))) st e (Out C E (f x y st))) :
    ArrowP False H (PURE A) (ArrowM False H (PURE B) (MONAD C E)) f (Recclosure env fs k) := by
  have g : ∀ x y st u1 u2, A x u1 → B y u2 →
      Ev H (write n2 u2 (write n1 u1 (recEnv fs env))) st e (Out C E (f x y st)) := by
    intro x y
    generalize hm : μ x y = m
    induction m using Nat.strongRecOn generalizing x y with
    | ind m ih =>
      subst hm
      exact h x y fun x' y' hl => map_rec h1 h2 fun u hu _ => ev_funV
        (map_cl fun u2 hu2 st => ih _ hl x' y' rfl st u u2 hu hu2)
  exact toArrowP fun x => map_rec h1 h2 fun u hu _ => ev_funV (mcl1 fun y st u2 hu2 => g x y st u u2 hu hu2)

theorem mrec3 {f : α → β → γ → M σ δ ε} (μ : α → β → γ → Nat)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 (Fun n3 e)))
    (h : ∀ x y z, (∀ x' y' z', μ x' y' z' < μ x y z →
        MAp3 H (A x') (B y') (C z') (fun st => Out D E (f x' y' z' st)) (Recclosure env fs k)) →
      ∀ st u1 u2 u3, A x u1 → B y u2 → C z u3 →
        Ev H (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env)))) st e (Out D E (f x y z st))) :
    ArrowP False H (PURE A) (ArrowM False H (PURE B) (ArrowM False H (PURE C) (MONAD D E))) f
      (Recclosure env fs k) := by
  have g : ∀ x y z st u1 u2 u3, A x u1 → B y u2 → C z u3 →
      Ev H (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env)))) st e (Out D E (f x y z st)) := by
    intro x y z
    generalize hm : μ x y z = m
    induction m using Nat.strongRecOn generalizing x y z with
    | ind m ih =>
      subst hm
      exact h x y z fun x' y' z' hl => map_rec h1 h2 fun u hu _ => ev_funV
        (map_cl fun u2 hu2 _ => ev_funV (map_cl fun u3 hu3 st => ih _ hl x' y' z' rfl st u u2 u3 hu hu2 hu3))
  exact toArrowP fun x => map_rec h1 h2 fun u hu _ => ev_funV
    (mcl2 fun y z st u2 u3 hu2 hu3 => g x y z st u u2 u3 hu hu2 hu3)
end

/-! shapes -/

section
variable {c : «namespace» mlstring mlstring (Nat × stamp)} {sa sb : shape_assert}

theorem shape_str {x : mlstring} (h : STRING_TYPE x u) : check_shape c (PrimA StrT) u := by
  cases h; exact ⟨_,rfl⟩

theorem shape_list {xs : List α} (g : ∀ x w, A x w → check_shape c sa w) :
    ∀ {u}, LIST_TYPE A xs u → check_shape c (ListA sa) u := by
  have key : ∀ (xs : List α) u, LIST_TYPE A xs u → ∃ us, v_to_list u = some us ∧ EVERY (check_shape c sa) us := by
    intro xs
    induction xs with
    | nil => rintro u rfl; exact ⟨[],by simp [v_to_list,list_type_num],trivial⟩
    | cons x xs ih =>
      rintro u ⟨y,z,rfl,h1,h2⟩
      obtain ⟨us,h3,h4⟩ := ih z h2
      exact ⟨y::us,by simp [v_to_list,list_type_num,h3],g x y h1,h4⟩
  intro u h
  obtain ⟨us,h1,h2⟩ := key xs u h
  simp only [check_shape, h1]
  exact h2

theorem shape_pair {x : α × β} (g1 : ∀ x w, A x w → check_shape c sa w) (g2 : ∀ x w, B x w → check_shape c sb w)
    (h : PAIR_TYPE A B x u) : check_shape c (TupleA [sa,sb]) u := by
  obtain ⟨y,z,rfl,h1,h2⟩ := h
  simp only [check_shape, check_shapes]
  exact ⟨g1 _ _ h1,g2 _ _ h2,trivial⟩

/-- a constructor of a type: the value has a stamp of the same type and the right number of arguments -/
theorem shape_con {n : «namespace».id mlstring mlstring} {k : Nat} {s t : stamp} {vs : List v}
    (h : getName c n = some (k,s)) (h1 : same_type s t) (h2 : same_ctor s t → vs.length = k) :
    check_shape c (ConsA n) (Conv (some t) vs) := by
  rw [getName_eq] at h
  have key : ∀ (k : Nat) (vs : List v) bs, vs.length = k →
      pmatch_list c [] (REPLICATE k Pany) vs bs = Match bs := by
    intro k
    induction k with
    | zero => intro vs bs hl; cases vs with
      | nil => simp [REPLICATE, pmatch_list]
      | cons => simp at hl
    | succ k ih => intro vs bs hl; cases vs with
      | nil => simp at hl
      | cons w vs =>
        simp only [REPLICATE, pmatch_list, pmatch]
        exact ih vs bs (by simpa using hl)
  have hl : LENGTH (REPLICATE k Pany) = k := by
    clear key h h1 h2
    induction k with
    | zero => rfl
    | succ k ih => simp only [REPLICATE, LENGTH, List.length_cons] at ih ⊢; rw [ih]
  simp only [check_shape, con_arity, h, pmatch]
  rw [if_pos ⟨h1,hl⟩]
  by_cases hc : same_ctor s t
  · rw [if_pos hc, if_pos (h2 hc), key k vs _ (h2 hc)]; simp
  · rw [if_neg hc]; simp
end

end Aux.M15PartC
