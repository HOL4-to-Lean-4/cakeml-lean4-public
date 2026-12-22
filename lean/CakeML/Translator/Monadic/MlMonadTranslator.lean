import CakeML.Translator.MlTranslator
import CakeML.Aux.M6PartA.Run
import CakeML.Aux.M6PartA.Heap
import CakeML.Aux.M6PartA.Refs
import CakeML.Translator.MlPmatch
import CakeML.Semantics.Ast
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Translator.MlProg
import CakeML.Characteristic.CfHeapsBase
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Translator.Monadic.MlMonadTranslatorBase
import CakeML.Characteristic.CfStore
import CakeML.Characteristic.Cf

noncomputable section
open Classical
namespace ml_monad_translator
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» evaluate ml_monadBase ml_monad_translatorBase
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: Type H = 'a -> 'refs -> 'refs # (v list,v) result -> bool -/
abbrev H (α σ : Type) := α → σ → σ × result (List v) v → Prop
variable {σ : Type}
/- HOL4: ∀ro env st exp P H.
    EvalM ro env st exp P H ⇔
    ∀s. REFS_PRED H st s ⇒
        ∃s2 res st2 ck.
          evaluate (s with clock := ck) env [exp] = (s2,res) ∧ P st (st2,res) ∧ REFS_PRED_FRAME ro H (st,s) (st2,s2) -/
def EvalM (ro : Prop) (env : sem_env v) (st : σ) (e : exp) (p : σ → σ × result (List v) v → Prop) (h : (σ → hprop) × ffi_proj φ) :=
  ∀ s, REFS_PRED h st s → ∃ s' r t k,
    evaluate {s with clock := k} env [e] = (s',r) ∧ p st (t,r) ∧ REFS_PRED_FRAME ro h (st,s) (t,s')
/- HOL4: ∀a b x state1 state2 res.
    MONAD a b x state1 (state2,res) ⇔
    case (x state1,res) of
      ((M_success y,st),Rval []) => F
    | ((M_success y,st),Rval [v]) => st = state2 ∧ a y v
    | ((M_success y,st),Rval (v::v23::v24)) => F
    | ((M_success y,st),Rerr v16) => F
    | ((M_failure e,st),Rval v27) => F
    | ((M_failure e,st),Rerr (Rraise v')) => st = state2 ∧ b e v'
    | ((M_failure e,st),Rerr (Rabort v32)) => F -/
def MONAD (a : α → v → Prop) (b : β → v → Prop) : H (M σ α β) σ := fun x s (t,r) =>
  match x s,r with
  | (.M_success y,u),.Rval [w] => u = t ∧ a y w
  | (.M_failure z,u),.Rerr (.Rraise w) => u = t ∧ b z w
  | _,_ => False
/- HOL4: ∀a x st1 st2 res. PURE a x st1 (st2,res) ⇔ ∃v. res = Rval [v] ∧ st1 = st2 ∧ a x v -/
def PURE (a : α → v → Prop) : H α σ := fun x s (t,r) => ∃ w, r = Rval [w] ∧ s = t ∧ a x w
/- HOL4: ∀abs st. EqSt abs st = (λx st1 (st2,res). st = st1 ∧ abs x st1 (st2,res)) -/
def EqSt (a : α → σ → β × γ → Prop) (s : σ) := fun x t r => s = t ∧ a x t r
/- HOL4: ∀ro H a b f c.
    ArrowP ro H a b f c ⇔
    ∀x st1 s1 st2 res.
      a x st1 (st2,res) ∧ REFS_PRED H st1 s1 ⇒
      ∃v env exp.
        st2 = st1 ∧ res = Rval [v] ∧ do_opapp [c; v] = SOME (env,exp) ∧
        ∀junk. ∃st3 s3 res3 ck.
          evaluate (s1 with <|refs := s1.refs ++ junk; clock := ck|>) env [exp] = (s3,res3) ∧ b (f x) st1 (st3,res3) ∧
          REFS_PRED_FRAME ro H (st1,s1) (st3,s3) -/
def ArrowP (ro : Prop) (h : (σ → hprop) × ffi_proj φ) (a : H α σ) (b : H β σ) (f : α → β) (c : v) :=
  ∀ x t s t' r, a x t (t',r) ∧ REFS_PRED h t s →
    ∃ w env e, t' = t ∧ r = Rval [w] ∧ do_opapp [c,w] = some (env,e) ∧
      ∀ junk, ∃ u s' r' k, evaluate {s with refs := s.refs ++ junk, clock := k} env [e] = (s',r') ∧
        b (f x) t (u,r') ∧ REFS_PRED_FRAME ro h (t,s) (u,s')
/- HOL4: ∀ro H a b. ArrowM ro H a b = PURE (ArrowP ro H a b) -/
def ArrowM (ro : Prop) (h : (σ → hprop) × ffi_proj φ) (a : H α σ) (b : H β σ) : H (α → β) σ := PURE (ArrowP ro h a b)
/- HOL4: (∀env. write_list [] [] env = env) ∧ ∀vl v nl n env. write_list (n::nl) (v::vl) env = write_list nl vl (write n v env) -/
def write_list : List mlstring → List v → sem_env v → sem_env v
  | [],[],env => env
  | n::ns,x::xs,env => write_list ns xs (ml_prog.write n x env)
  | ns,vs,env => Classical.choice (inferInstance : Nonempty (List mlstring → List v → sem_env v → sem_env v)) ns vs env
/- HOL4: ZIP3 ([],[],[]) = [] ∧ ∀x3 x2 x1 l3 l2 l1. ZIP3 (x1::l1,x2::l2,x3::l3) = (x1,x2,x3)::ZIP3 (l1,l2,l3) -/
def ZIP3 : List α × List β × List γ → List (α × β × γ)
  | ([],[],[]) => []
  | (x::xs,y::ys,z::zs) => (x,y,z)::ZIP3 (xs,ys,zs)
  | t => Classical.choice (inferInstance : Nonempty (List α × List β × List γ → List (α × β × γ))) t
/- HOL4: (LIST_CONJ [] ⇔ T) ∧ ∀x l. LIST_CONJ (x::l) ⇔ x ∧ LIST_CONJ l -/
def LIST_CONJ (xs : List Prop) := ∀ p ∈ xs, p
/- HOL4: ∀A r x. STATE_REF A r x = SEP_EXISTS v. r ~~> v * &A x v -/
def STATE_REF (a : α → v → Prop) (r : v) (x : α) : hprop := SEP_EXISTS fun w => STAR (REF r w) (cond (a x w))
/- HOL4: (∀A. STATE_REFS A [] [] = emp) ∧
  (∀x state refs r A. STATE_REFS A (r::refs) (x::state) = STATE_REF A r x * STATE_REFS A refs state) ∧
  (∀x state A. STATE_REFS A [] (x::state) = &F) ∧ ∀refs r A. STATE_REFS A (r::refs) [] = &F -/
def STATE_REFS (a : α → v → Prop) : List v → List α → hprop
  | [],[] => emp
  | r::rs,x::xs => STAR (STATE_REF a r x) (STATE_REFS a rs xs)
  | _,_ => cond False
/- HOL4: ∀A. RES_MONAD A = MONAD A (λx v. F) -/
def RES_MONAD (a : α → v → Prop) : H (M σ α β) σ := MONAD a (fun _ _ => False)
/- HOL4: ∀av l. ARRAY2D av l = SEP_EXISTS fl. ARRAY av fl * &(fl = FLAT l) -/
def ARRAY2D (av : v) (l : List (List v)) : hprop := SEP_EXISTS fun fl => STAR (ARRAY av fl) (cond (fl = l.flatten))
/- HOL4: ∀rv l. RARRAY2D rv l = SEP_EXISTS av. rv ~~> av * ARRAY2D av l -/
def RARRAY2D (rv : v) (l : List (List v)) : hprop := SEP_EXISTS fun av => STAR (REF rv av) (ARRAY2D av l)
/- HOL4: ∀env st exp P H.
    EvalSt env st exp P H ⇔
    ∀s. REFS_PRED H st s ⇒
        ∃s2 res st2 ck.
          evaluate (s with clock := ck) env [exp] = (s2,Rval [res]) ∧ P res ∧ REFS_PRED_FRAME T H (st,s) (st2,s2) -/
def EvalSt (env : sem_env v) (st : σ) (e : exp) (p : v → Prop) (h : (σ → hprop) × ffi_proj Unit) :=
  ∀ s, REFS_PRED h st s → ∃ s' w t k, evaluate {s with clock := k} env [e] = (s',Rval [w]) ∧ p w ∧ REFS_PRED_FRAME True h (st,s) (t,s')
/- HOL4: ∀exp ename. handle_all exp ename = Handle exp [(Pvar «e»,Con (SOME (Short ename)) [Var (Short «e»)])] -/
def handle_all (e : exp) (n : mlstring) := Handle e [(Pvar (mlit "e"),Con (some (Short n)) [Var (Short (mlit "e"))])]
/- HOL4: handle_mult [] exp1 ename = exp1 ∧
  handle_mult (v4::v5) exp1 ename = Handle exp1 [(Pvar «e»,Con (SOME (Short ename)) [Var (Short «e»)])] -/
def handle_mult (xs : List string) (e : exp) (n : mlstring) := if xs = [] then e else handle_all e n
/- HOL4: (∀stamp a b x_2 v.
     EXC_TYPE_aux stamp a b (M_failure x_2) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «M_failure» stamp 1)) [v2_1] ∧ b x_2 v2_1) ∧
  ∀stamp a b x_1 v.
    EXC_TYPE_aux stamp a b (M_success x_1) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «M_success» stamp 0)) [v1_1] ∧ a x_1 v1_1 -/
def EXC_TYPE_aux (i : Nat) (a : α → v → Prop) (b : β → v → Prop) : exc α β → v → Prop
  | .M_success x,w => ∃ y, w = Conv (some (TypeStamp (mlit "M_success") i 0)) [y] ∧ a x y
  | .M_failure x,w => ∃ y, w = Conv (some (TypeStamp (mlit "M_failure") i 1)) [y] ∧ b x y
/- HOL4: ∀x y. EQ x y ⇔ x = y -/
def EQ (x y : α) := x = y

/- HOL4: ml_monad_translator_interfaceLib overload monad_bind = st_ex_bind -/
abbrev monad_bind (x : M σ α γ) (k : α → M σ β γ) := st_ex_bind x k
/- HOL4: ml_monad_translator_interfaceLib overload monad_unitbind = st_ex_ignore_bind -/
abbrev monad_unitbind (x : M σ α γ) (y : M σ β γ) := st_ex_ignore_bind x y
/- HOL4: ml_monad_translator_interfaceLib overload monad_ignore_bind = st_ex_ignore_bind -/
abbrev monad_ignore_bind (x : M σ α γ) (y : M σ β γ) := st_ex_ignore_bind x y
/- HOL4: ml_monad_translator_interfaceLib overload return = st_ex_return -/
abbrev «return» (x : α) : M σ α γ := st_ex_return x

open cfStore ml_prog ml_pmatch
open ml_translator hiding Eq And

/- HOL4: !s. (s with clock := s.clock) = s -/
theorem s_with_same_clock :
    ∀ s : state φ, {s with clock := s.clock} = s := by
  intro s
  rfl

/- HOL4: s with <|clock := s.clock; refs := refs; ptr_eq_oracle := po|> =
  (s with refs := refs) with ptr_eq_oracle := po -/
theorem s_with_same_clock_refs_oracle (s : state φ) (refs : store v) (po : Nat → Nat → Prop) :
    {s with clock := s.clock, refs := refs, ptr_eq_oracle := po} =
      {s with refs := refs, ptr_eq_oracle := po} := by
  rfl

/- HOL4: (s with <|refs := refs; ffi := s.ffi; ptr_eq_oracle := po|> =
   s with <|refs := refs; ptr_eq_oracle := po|>) /\
  (s with <|clock := ck; refs := refs; ffi := s.ffi; ptr_eq_oracle := po|> =
   s with <|clock := ck; refs := refs; ptr_eq_oracle := po|>) -/
theorem s_with_same_ffi_refs_oracle (s : state φ) (refs : store v) (po : Nat → Nat → Prop) (ck : Nat) :
    {s with refs := refs, ffi := s.ffi, ptr_eq_oracle := po} =
      {s with refs := refs, ptr_eq_oracle := po} ∧
    { s with clock := ck, refs := refs, ffi := s.ffi, ptr_eq_oracle := po } =
      {s with clock := ck, refs := refs, ptr_eq_oracle := po} := by
  exact ⟨rfl,rfl⟩

/- HOL4: !A B s. (A * B * GC) s ==> (A * GC) s -/
theorem GC_ABSORB_L :
    ∀ A B s, STAR (STAR A B) GC s → STAR A GC s := by
  exact ml_monad_translatorBase.GC_ABSORB_L

/- HOL4: !A B s. (A * GC * B) s ==> (A * GC) s -/
theorem GC_ABSORB_R :
    ∀ A B s, STAR (STAR A GC) B s → STAR A GC s := by
  intro A B s h
  rw [Aux.M6PartA.assoc, Aux.M6PartA.comm GC, ← Aux.M6PartA.assoc] at h
  exact GC_ABSORB_L _ _ _ h

/- HOL4: (rv ~~> v * H) s ==> ?l. rv = Loc T l -/
theorem REF_EXISTS_LOC (rv v : v) (H : hprop) (s : heap) :
    STAR (REF rv v) H s → ∃ l, rv = Loc True l := by
  rintro ⟨_,_,_,⟨l,_,_,_,⟨_,e⟩,_⟩,_⟩
  exact ⟨l,e⟩

/- HOL4: (ARRAY rv v * H) s ==> ?l. rv = Loc T l -/
theorem ARRAY_EXISTS_LOC (rv : v) (v : List v) (H : hprop) (s : heap) :
    STAR (ARRAY rv v) H s → ∃ l, rv = Loc True l := by
  rintro ⟨_,_,_,⟨l,_,_,_,⟨_,e⟩,_⟩,_⟩
  exact ⟨l,e⟩

/- HOL4: !p s. !l xv xv' H H'. (l ~~>> xv * H) (st2heap p s) /\ (l ~~>> xv' * H') (st2heap p s) ==> xv' = xv -/
theorem UNIQUE_CELLS :
    ∀ (p : ffi_proj φ) s, ∀ l xv xv' H H',
      STAR (cell l xv) H (st2heap p s) ∧ STAR (cell l xv') H' (st2heap p s) → xv' = xv := by
  rintro p s l x y H J ⟨hx,hy⟩
  exact store2heap_IN_unique_key _ _ _ (st2heap_CELL_MEM _ _ _ _ _ hy) _ (st2heap_CELL_MEM _ _ _ _ _ hx)

/- HOL4: !H b. Eval env exp (a x) ==>
         EvalM ro env st exp (MONAD a b (st_ex_return x)) ^H -/
theorem EvalM_return (ro : Prop) (env : sem_env v) (st : σ) (a : α → v → Prop) (x : α) (exp : exp) :
    ∀ (H : (σ → hprop) × ffi_proj φ) (b : β → v → Prop), Eval env exp (a x) → EvalM ro env st exp (MONAD a b (st_ex_return x)) H := by
  intro H b h s _
  obtain ⟨w,j,po,k,he,hw⟩ := Aux.M6PartA.runPure h s
  exact ⟨_,_,st,k,he,⟨rfl,hw⟩,Aux.M6PartA.frame _ _ _ _ _ _⟩

/- HOL4: (a1 ==> EvalM ro env st e1 (MONAD b c (x:('refs, 'b, 'c) M))
             (H:('refs -> hprop) # 'ffi ffi_proj)) /\
   (!z v. b z v ==> a2 z ==>
      EvalM ro (write name v env) (SND (x st)) e2
        (MONAD a c ((f z):('refs, 'a, 'c) M)) H) ==>
   (a1 /\ !z. (CONTAINER(FST(x st) = M_success z) ==> a2 z)) ==>
   EvalM ro env st (Let (SOME name) e1 e2) (MONAD a c (st_ex_bind x f)) H -/
theorem EvalM_bind (ro : Prop) (env : sem_env v) (st : σ) (H : (σ → hprop) × ffi_proj φ) (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop)
    (x : M σ β γ) (f : β → M σ α γ) (e1 e2 : exp) (name : mlstring) (a1 : Prop) (a2 : β → Prop) :
    (a1 → EvalM ro env st e1 (MONAD b c x) H) ∧
      (∀ z v, b z v → a2 z → EvalM ro (write name v env) (Prod.snd (x st)) e2 (MONAD a c (f z)) H) →
      a1 ∧ (∀ z, CONTAINER (Prod.fst (x st) = M_success z) → a2 z) →
      EvalM ro env st (Let (some name) e1 e2) (MONAD a c (st_ex_bind x f)) H := by
  rintro ⟨hx,hy⟩ ⟨h1,h2⟩ s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := hx h1 s hs
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    obtain ⟨rfl,hw⟩ := hm
    have hp := REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf
    have hh := hy y w hw (h2 y (by unfold CONTAINER; rw [heq]))
    rw [heq] at hh
    obtain ⟨v,r',u',i,he',hm',hf'⟩ := hh t hp
    obtain ⟨j,hj⟩ := Aux.M6PartA.evLet (n := some name) (e' := e2) he he'
    refine ⟨_,_,_,_,hj,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩
    simpa [MONAD,st_ex_bind,heq] using hm'
  · rename_i y z w heq
    refine ⟨t,Rerr (Rraise w),u,k,?_,?_,hf⟩
    · rw [evaluate.eq_13,Aux.M6PartA.fix he]
    · simpa [MONAD,st_ex_bind,heq] using hm
  · contradiction

/- HOL4: (EvalM ro env st e1 (MONAD b c (x:('refs, 'b, 'c) M))
          (H:('refs -> hprop) # 'ffi ffi_proj)) /\
   (EvalM ro env (SND (x st)) e2 (MONAD a c (f:('refs, 'a, 'c) M)) H) ==>
   EvalM ro env st (Let NONE e1 e2) (MONAD a c (st_ex_ignore_bind x f)) H -/
theorem EvalM_bind_ignore (ro : Prop) (env : sem_env v) (st : σ) (H : (σ → hprop) × ffi_proj φ) (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop)
    (x : M σ β γ) (f : M σ α γ) (e1 e2 : exp) :
    EvalM ro env st e1 (MONAD b c x) H ∧ EvalM ro env (Prod.snd (x st)) e2 (MONAD a c f) H →
      EvalM ro env st (Let none e1 e2) (MONAD a c (st_ex_ignore_bind x f)) H := by
  rintro ⟨hx,hy⟩ s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := hx s hs
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    obtain ⟨rfl,hw⟩ := hm
    have hp := REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf
    have hh := hy
    rw [heq] at hh
    obtain ⟨v,r',u',i,he',hm',hf'⟩ := hh t hp
    obtain ⟨j,hj⟩ := Aux.M6PartA.evLet (n := none) (e' := e2) he he'
    refine ⟨_,_,_,_,hj,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩
    simpa [MONAD,st_ex_ignore_bind,st_ex_bind,heq] using hm'
  · rename_i y z w heq
    refine ⟨t,Rerr (Rraise w),u,k,?_,?_,hf⟩
    · rw [evaluate.eq_13,Aux.M6PartA.fix he]
    · simpa [MONAD,st_ex_ignore_bind,st_ex_bind,heq] using hm
  · contradiction

/- HOL4: Eval env e1 (c y) ∧
  EvalM ro env st e2 (MONAD a b x) ^H ⇒
  EvalM ro env st (Let NONE e1 e2) (MONAD a b (pure_seq y x)) ^H -/
theorem EvalM_pure_seq (ro : Prop) (env : sem_env v) (st : σ) (H : (σ → hprop) × ffi_proj φ) (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop)
    (y : γ) (x : M σ α β) (e1 e2 : exp) :
    Eval env e1 (c y) ∧ EvalM ro env st e2 (MONAD a b x) H → EvalM ro env st (Let none e1 e2) (MONAD a b (pure_seq y x)) H := by
  rintro ⟨hx,hy⟩ s hs
  obtain ⟨w,j,po,k,he,_⟩ := Aux.M6PartA.runPure hx s
  have hf := Aux.M6PartA.frame ro H st s j po
  obtain ⟨_,_,_,_,he',hp,hg⟩ := hy _ (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
  obtain ⟨l,hl⟩ := Aux.M6PartA.evLet (n := none) (e' := e2) he he'
  exact ⟨_,_,_,_,hl,hp,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hg⟩

/- HOL4: (s with <|clock := s.clock; refs := refs'|>) =
    s with <| refs := refs'|> -/
theorem state_update_clock_id (s : state φ) (refs' : store v) :
    {s with clock := s.clock, refs := refs'} = {s with refs := refs'} := by
  rfl

/- HOL4: !H env exp P x. Eval env exp (P x) ==> EvalM ro env st exp (PURE P x) ^H -/
theorem Eval_IMP_PURE (ro : Prop) (st : σ) :
    ∀ (H : (σ → hprop) × ffi_proj φ) env exp (P : α → v → Prop) x, Eval env exp (P x) → EvalM ro env st exp (PURE P x) H := by
  intro H env e P x h s _
  obtain ⟨w,j,po,k,he,hw⟩ := Aux.M6PartA.runPure h s
  exact ⟨_,_,st,k,he,⟨w,rfl,rfl,hw⟩,Aux.M6PartA.frame _ _ _ _ _ _⟩

/- HOL4: !H env exp P x. Eval env exp (P x) ==> EvalM T env st exp (PURE P x) ^H -/
theorem Eval_IMP_PURE_EvalM_T (st : σ) :
    ∀ (H : (σ → hprop) × ffi_proj φ) env exp (P : α → v → Prop) x, Eval env exp (P x) → EvalM True env st exp (PURE P x) H := by
  exact Eval_IMP_PURE True st

/- HOL4: EvalM ro env st x1 ((ArrowM ro H (PURE a) b) f) H ==>
    EvalM ro env st x2 (PURE a x) H ==>
    EvalM ro env st (App Opapp [x1;x2]) (b (f x)) ^H -/
theorem EvalM_ArrowM (ro : Prop) (env : sem_env v) (st : σ) (H : (σ → hprop) × ffi_proj φ)
    (a : α → v → Prop) (b : ml_monad_translator.H β σ) (f : α → β)
    (x1 x2 : exp) (x : α) :
    EvalM ro env st x1 (ArrowM ro H (PURE a) b f) H →
      EvalM ro env st x2 (PURE a x) H →
      EvalM ro env st (App Opapp [x1, x2]) (b (f x)) H := by
  intro h1 h2 s hs
  obtain ⟨t,_,_,_,he,⟨w,rfl,rfl,hw⟩,hf⟩ := h2 s hs
  obtain ⟨u,_,_,_,he',⟨z,rfl,rfl,hz⟩,hg⟩ := h1 t (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
  have h := REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hg
  obtain ⟨w',e,body,_,eq,hop,hr⟩ := hz x st u st (Rval [w]) ⟨⟨w,rfl,rfl,hw⟩,REFS_PRED_FRAME_imp _ _ _ _ _ _ hs h⟩
  cases eq
  obtain ⟨_,_,_,i,hh,hb,hf'⟩ := hr []
  rw [List.append_nil] at hh
  obtain ⟨k,hk⟩ := Aux.M6PartA.evApp he he' hop hh
  exact ⟨_,_,_,_,hk,hb,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ h hf'⟩

/- HOL4: EvalM ro env st x1 ((ArrowM ro H (EqSt (PURE a) st) b) f) H ==>
    EvalM ro env st x2 (PURE a x) H ==>
    EvalM ro env st (App Opapp [x1;x2]) (b (f x)) ^H -/
theorem EvalM_ArrowM_EqSt (ro : Prop) (env : sem_env v) (st : σ) (H : (σ → hprop) × ffi_proj φ)
    (a : α → v → Prop) (b : ml_monad_translator.H β σ) (f : α → β)
    (x1 x2 : exp) (x : α) :
    EvalM ro env st x1 (ArrowM ro H (EqSt (PURE a) st) b f) H →
      EvalM ro env st x2 (PURE a x) H →
      EvalM ro env st (App Opapp [x1, x2]) (b (f x)) H := by
  intro h1 h2 s hs
  obtain ⟨t,_,_,_,he,⟨w,rfl,rfl,hw⟩,hf⟩ := h2 s hs
  obtain ⟨u,_,_,_,he',⟨z,rfl,rfl,hz⟩,hg⟩ := h1 t (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
  have h := REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hg
  obtain ⟨w',e,body,_,eq,hop,hr⟩ := hz x st u st (Rval [w]) ⟨⟨rfl,w,rfl,rfl,hw⟩,REFS_PRED_FRAME_imp _ _ _ _ _ _ hs h⟩
  cases eq
  obtain ⟨_,_,_,i,hh,hb,hf'⟩ := hr []
  rw [List.append_nil] at hh
  obtain ⟨k,hk⟩ := Aux.M6PartA.evApp he he' hop hh
  exact ⟨_,_,_,_,hk,hb,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ h hf'⟩

/- HOL4: EvalM ro env st x1 ((ArrowM ro H (PURE (Eq a x)) b) f) H ==>
    EvalM ro env st x2 (PURE a x) H ==>
    EvalM ro env st (App Opapp [x1;x2]) (b (f x)) ^H -/
theorem EvalM_ArrowM_Eq (ro : Prop) (env : sem_env v) (st : σ) (H : (σ → hprop) × ffi_proj φ)
    (a : α → v → Prop) (b : ml_monad_translator.H β σ) (f : α → β)
    (x1 x2 : exp) (x : α) :
    EvalM ro env st x1 (ArrowM ro H (PURE (ml_translator.Eq a x)) b f) H →
      EvalM ro env st x2 (PURE a x) H →
      EvalM ro env st (App Opapp [x1, x2]) (b (f x)) H := by
  intro h1 h2
  apply EvalM_ArrowM ro env st H (ml_translator.Eq a x) b f x1 x2 x h1
  intro s hs
  obtain ⟨t,r,u,k,he,⟨w,hr,hu,hw⟩,ht⟩ := h2 s hs
  exact ⟨t,r,u,k,he,⟨w,hr,hu,rfl,hw⟩,ht⟩

/- HOL4: EvalM ro env st x1 ((ArrowM ro H (EqSt (PURE (Eq a x)) st) b) f) H ==>
    EvalM ro env st x2 (PURE a x) H ==>
    EvalM ro env st (App Opapp [x1;x2]) (b (f x)) ^H -/
theorem EvalM_ArrowM_EqSt_Eq (ro : Prop) (env : sem_env v) (st : σ) (H : (σ → hprop) × ffi_proj φ)
    (a : α → v → Prop) (b : ml_monad_translator.H β σ) (f : α → β)
    (x1 x2 : exp) (x : α) :
    EvalM ro env st x1 (ArrowM ro H (EqSt (PURE (ml_translator.Eq a x)) st) b f) H →
      EvalM ro env st x2 (PURE a x) H →
      EvalM ro env st (App Opapp [x1, x2]) (b (f x)) H := by
  intro h1 h2
  apply EvalM_ArrowM_EqSt ro env st H (ml_translator.Eq a x) b f x1 x2 x h1
  intro s hs
  obtain ⟨t,r,u,k,he,⟨w,hr,hu,hw⟩,ht⟩ := h2 s hs
  exact ⟨t,r,u,k,he,⟨w,hr,hu,rfl,hw⟩,ht⟩

/- HOL4: (!v x. a x v ==> EvalM ro (write name v env) n_st body (b (f x)) H) ==>
    EvalM ro env st (Fun name body) (ArrowM ro H (EqSt (PURE a) n_st) b f) ^H -/
theorem EvalM_Fun (ro : Prop) (env : sem_env v) (st : σ) (H : (σ → hprop) × ffi_proj φ)
    (a : α → v → Prop) (b : ml_monad_translator.H β σ) (f : α → β)
    (name : mlstring) (n_st : σ) (body : exp) :
    (∀ v x, a x v → EvalM ro (write name v env) n_st body (b (f x)) H) →
      EvalM ro env st (Fun name body) (ArrowM ro H (EqSt (PURE a) n_st) b f) H := by
  intro h s _
  refine ⟨s,Rval [Closure env name body],st,s.clock,evaluate.eq_8 _ _ _ _,⟨_,rfl,rfl,?_⟩,REFS_PRED_FRAME_same _ _ _ _⟩
  rintro x t u t' r ⟨⟨rfl,w,rfl,rfl,hw⟩,hu⟩
  refine ⟨w, write name w env,body,rfl,rfl,by simp [do_opapp,write],?_⟩
  intro j
  obtain ⟨v,r,z,k,he,hb,hf⟩ := h w x hw _ (REFS_PRED_append j _ _ _ hu)
  exact ⟨z,v,r,k,he,hb,REFS_PRED_FRAME_remove_junk _ _ _ _ _ _ _ hf⟩

/- HOL4: EvalM ro cl_env st (Fun n exp) (PURE P f) H ==>
   ∀name. LOOKUP_VAR name env (Closure cl_env n exp) ==>
          EvalM ro env st (Var (Short name)) (PURE P f) ^H -/
theorem EvalM_Fun_Var_intro (ro : Prop) (env : sem_env v) (st : σ) (H : (σ → hprop) × ffi_proj φ) (cl_env : sem_env v) (n : mlstring) (exp : exp)
    (P : α → v → Prop) (f : α) :
    EvalM ro cl_env st (Fun n exp) (PURE P f) H →
      ∀ name, LOOKUP_VAR name env (Closure cl_env n exp) → EvalM ro env st (Var (Short name)) (PURE P f) H := by
  intro h name hv s hs
  obtain ⟨t,r,u,k,he,⟨w,rfl,rfl,hw⟩,hf⟩ := h s hs
  rw [evaluate.eq_8] at he
  cases he
  exact ⟨s,_,st,s.clock,Aux.M6PartA.evVar hv s,⟨_,rfl,rfl,hw⟩,REFS_PRED_FRAME_same _ _ _ _⟩

/- HOL4: (!v. a x v ==> EvalM ro (write name v env) n_st body (b (f x)) H) ==>
   EvalM ro env st (Fun name body)
     ((ArrowM ro H (EqSt (PURE (Eq a x)) n_st) b) f) ^H -/
theorem EvalM_Fun_Eq (ro : Prop) (env : sem_env v) (st : σ) (H : (σ → hprop) × ffi_proj φ)
    (a : α → v → Prop) (b : ml_monad_translator.H β σ) (f : α → β)
    (name : mlstring) (n_st : σ) (body : exp) (x : α) :
    (∀ v, a x v → EvalM ro (write name v env) n_st body (b (f x)) H) →
      EvalM ro env st (Fun name body) (ArrowM ro H (EqSt (PURE (ml_translator.Eq a x)) n_st) b f) H := by
  intro h
  apply EvalM_Fun
  rintro w y ⟨rfl,hw⟩
  exact h w hw

/- HOL4: (!st env. LOOKUP_VAR n env v ==>
             EvalM ro env st (Var (Short n)) (ArrowM ro H a b f) H) ==>
    ArrowP ro ^H a b f v -/
theorem LOOKUP_VAR_EvalM_ArrowM_IMP (ro : Prop) (a : H α σ) (b : H β σ) (f : α → β) (H : (σ → hprop) × ffi_proj φ) (n : mlstring) (v : v) :
    (∀ st env, LOOKUP_VAR n env v → EvalM ro env st (Var (Short n)) (ArrowM ro H a b f) H) → ArrowP ro H a b f v := by
  intro h z t s u r ha
  let E : sem_env semanticPrimitives.v := ⟨.Bind [(n,v)] [],.Bind [] []⟩
  have hv : LOOKUP_VAR n E v := by simp [LOOKUP_VAR,lookup_var,E,nsLookup,ALOOKUP]
  obtain ⟨t',_,_,k,he,⟨w,rfl,_,hw⟩,_⟩ := h t E hv s ha.2
  rw [Aux.M6PartA.evVar hv] at he
  cases he
  exact hw z t s u r ha

/- HOL4: EvalM ro (write n x env) st (Var (Short y)) P ^H =
    if n = y then EvalM ro (write n x env) st (Var (Short y)) P H
             else EvalM ro env st (Var (Short y)) P H -/
theorem EvalM_Var_SIMP (ro : Prop) (env : sem_env v) (st : σ) (H : (σ → hprop) × ffi_proj φ) (n y : mlstring) (x : v)
    (P : σ → σ × result (List v) v → Prop) :
    EvalM ro (write n x env) st (Var (Short y)) P H ↔
      if n = y then EvalM ro (write n x env) st (Var (Short y)) P H else EvalM ro env st (Var (Short y)) P H := by
  split
  · rfl
  · rename_i hn
    unfold EvalM Var
    simp only [evaluate.eq_7, Aux.M6PartA.lookupWrite, if_neg hn]

/- HOL4: (!st. EvalM ro (write nv v env) st (Var (Short n)) (ArrowM ro H a b x) H) =
    if nv = n then ArrowP ro H a b x v
    else (!st. EvalM ro env st (Var (Short n)) (ArrowM ro H a b x) ^H) -/
theorem EvalM_Var_SIMP_ArrowM (ro : Prop) (a : H α σ) (b : H β σ) (x : α → β) (H : (σ → hprop) × ffi_proj φ)
    (env : sem_env v) (nv n : mlstring) (v : v) :
    (∀ st, EvalM ro (write nv v env) st (Var (Short n)) (ArrowM ro H a b x) H) ↔
      if nv = n then ArrowP ro H a b x v else ∀ st, EvalM ro env st (Var (Short n)) (ArrowM ro H a b x) H := by
  split
  · rename_i he
    subst nv
    have hv : LOOKUP_VAR n (write n v env) v := by simp [LOOKUP_VAR,lookup_var,Aux.M6PartA.lookupWrite]
    constructor
    · intro h z t s u r ha
      obtain ⟨t',_,_,k,he,⟨w,rfl,_,hw⟩,_⟩ := h t s ha.2
      rw [Aux.M6PartA.evVar hv] at he
      cases he
      exact hw z t s u r ha
    · intro h st s _
      exact ⟨s,_,st,s.clock,Aux.M6PartA.evVar hv s,⟨_,rfl,rfl,h⟩,REFS_PRED_FRAME_same _ _ _ _⟩
  · rename_i hn
    exact forall_congr' fun st => (EvalM_Var_SIMP _ _ _ _ _ _ _ _).trans (by rw [if_neg hn])

/- HOL4: !H funs fname name body.
     ALL_DISTINCT (MAP (λ(f,x,e). f) funs) ==>
     (∀st v.
        a n v ==>
        EvalM ro (write name v (write_rec funs env2 env2)) st body (b (f n)) H) ==>
     LOOKUP_VAR fname env (Recclosure env2 funs fname) ==>
     find_recfun fname funs = SOME (name,body) ==>
     EvalM ro env st (Var (Short fname)) ((ArrowM ro H (PURE (Eq a n)) b) f) ^H -/
theorem EvalM_Recclosure_ALT (ro : Prop) (env : sem_env v) (st : σ) (a : α → v → Prop) (b : H β σ) (f : α → β) (n : α) (env2 : sem_env v) :
    ∀ (H : (σ → hprop) × ffi_proj φ) (funs : List (mlstring × mlstring × exp)) fname name body,
        ALL_DISTINCT (MAP (fun z => z.1) funs) →
        (∀ st v, a n v → EvalM ro (write name v (write_rec funs env2 env2)) st body (b (f n)) H) →
        LOOKUP_VAR fname env (Recclosure env2 funs fname) →
        find_recfun fname funs = some (name,body) →
        EvalM ro env st (Var (Short fname)) (ArrowM ro H (PURE (ml_translator.Eq a n)) b f) H := by
  intro H fs fn name body hd h hv hr s _
  refine ⟨s,_,st,s.clock,Aux.M6PartA.evVar hv s,⟨_,rfl,rfl,?_⟩,REFS_PRED_FRAME_same _ _ _ _⟩
  rintro x t u t' r ⟨⟨w,rfl,rfl,rfl,hw⟩,hu⟩
  refine ⟨w,write name w (write_rec fs env2 env2),body,rfl,rfl,?_,?_⟩
  · simp [do_opapp,hr,hd,write,write_rec_thm]
  · intro j
    obtain ⟨v,r,z,k,he,hb,hf⟩ := h t w hw _ (REFS_PRED_append j _ _ _ hu)
    exact ⟨z,v,r,k,he,hb,REFS_PRED_FRAME_remove_junk _ _ _ _ _ _ _ hf⟩

/- HOL4: !H funs fname.
     A n_st ==>
     !name body.
     ALL_DISTINCT (MAP (λ(f,x,e). f) funs) ==>
     (∀st v.
        A st ==>
        a n v ==>
        EvalM ro (write name v (write_rec funs env2 env2)) st body (b (f n)) H) ==>
     LOOKUP_VAR fname env (Recclosure env2 funs fname) ==>
     find_recfun fname funs = SOME (name,body) ==>
     EvalM ro env st (Var (Short fname))
       ((ArrowM ro H (EqSt (PURE (Eq a n)) n_st) b) f) ^H -/
theorem EvalM_Recclosure_ALT2 (ro : Prop) (env : sem_env v) (st : σ) (a : α → v → Prop) (b : H β σ) (f : α → β) (n : α) (env2 : sem_env v)
    (A : σ → Prop) (n_st : σ) :
    ∀ (H : (σ → hprop) × ffi_proj φ) (funs : List (mlstring × mlstring × exp)) fname,
        A n_st →
        ∀ name body,
          ALL_DISTINCT (MAP (fun z => z.1) funs) →
          (∀ st v, A st → a n v → EvalM ro (write name v (write_rec funs env2 env2)) st body (b (f n)) H) →
          LOOKUP_VAR fname env (Recclosure env2 funs fname) →
          find_recfun fname funs = some (name,body) →
          EvalM ro env st (Var (Short fname)) (ArrowM ro H (EqSt (PURE (ml_translator.Eq a n)) n_st) b f) H := by
  intro H fs fn ha name body hd h hv hr s _
  refine ⟨s,_,st,s.clock,Aux.M6PartA.evVar hv s,⟨_,rfl,rfl,?_⟩,REFS_PRED_FRAME_same _ _ _ _⟩
  rintro x t u t' r ⟨⟨rfl,w,rfl,rfl,rfl,hw⟩,hu⟩
  refine ⟨w,write name w (write_rec fs env2 env2),body,rfl,rfl,?_,?_⟩
  · simp [do_opapp,hr,hd,write,write_rec_thm]
  · intro j
    obtain ⟨v,r,z,k,he,hb,hf⟩ := h n_st w ha hw _ (REFS_PRED_append j _ _ _ hu)
    exact ⟨z,v,r,k,he,hb,REFS_PRED_FRAME_remove_junk _ _ _ _ _ _ _ hf⟩

/- HOL4: !H funs fname name body.
     (∀st v.
        A st ==>
        a n v ==>
        EvalM ro (write name v (write_rec funs env2 env2)) st body (b (f n)) H) ==>
     A n_st ==>
     ALL_DISTINCT (MAP (λ(f,x,e). f) funs) ==>
     LOOKUP_VAR fname env (Recclosure env2 funs fname) ==>
     find_recfun fname funs = SOME (name,body) ==>
     EvalM ro env st (Var (Short fname))
       ((ArrowM ro H (EqSt (PURE (Eq a n)) n_st) b) f) ^H -/
theorem EvalM_Recclosure_ALT3 (ro : Prop) (env : sem_env v) (st : σ) (a : α → v → Prop) (b : H β σ) (f : α → β) (n : α) (env2 : sem_env v)
    (A : σ → Prop) (n_st : σ) :
    ∀ (H : (σ → hprop) × ffi_proj φ) (funs : List (mlstring × mlstring × exp)) fname name body,
        (∀ st v, A st → a n v → EvalM ro (write name v (write_rec funs env2 env2)) st body (b (f n)) H) →
        A n_st →
        ALL_DISTINCT (MAP (fun z => z.1) funs) →
        LOOKUP_VAR fname env (Recclosure env2 funs fname) →
        find_recfun fname funs = some (name,body) →
        EvalM ro env st (Var (Short fname)) (ArrowM ro H (EqSt (PURE (ml_translator.Eq a n)) n_st) b f) H := by
  intro H fs fn name body h ha hd
  exact EvalM_Recclosure_ALT2 ro env st a b f n env2 A n_st H fs fn ha name body hd h

/- HOL4: !H. (!st v. a n v ==>
         EvalM ro (write name v (write_rec [(fname,name,body)] env2 env2))
               st body (b (f n)) H) ==>
    LOOKUP_VAR fname env (Recclosure env2 [(fname,name,body)] fname) ==>
    EvalM ro env st (Var (Short fname)) ((ArrowM ro H (PURE (Eq a n)) b) f) ^H -/
theorem EvalM_Recclosure (ro : Prop) (env : sem_env v) (st : σ) (a : α → v → Prop) (b : H β σ) (f : α → β) (n : α) (env2 : sem_env v)
    (fname name : mlstring) (body : exp) :
    ∀ (H : (σ → hprop) × ffi_proj φ), (∀ st v, a n v → EvalM ro (write name v (write_rec [(fname,name,body)] env2 env2)) st body (b (f n)) H) →
          LOOKUP_VAR fname env (Recclosure env2 [(fname,name,body)] fname) →
          EvalM ro env st (Var (Short fname)) (ArrowM ro H (PURE (ml_translator.Eq a n)) b f) H := by
  intro H h hv
  exact EvalM_Recclosure_ALT ro env st a b f n env2 H _ _ _ _ (by simp [MAP,ALL_DISTINCT]) h hv (by simp [find_recfun])

/- HOL4: LOOKUP_VAR name env (Recclosure x1 x2 x3) ==>
    (ArrowP ro H a b f (Recclosure x1 x2 x3) =
     (!st. EvalM ro env st (Var (Short name)) (ArrowM ro H a b f) ^H)) -/
theorem EvalM_Eq_Recclosure (ro : Prop) (a : H α σ) (b : H β σ) (f : α → β) (H : (σ → hprop) × ffi_proj φ)
    (env x1 : sem_env v) (name x3 : mlstring) (x2 : List (mlstring × mlstring × exp)) :
    LOOKUP_VAR name env (Recclosure x1 x2 x3) →
      (ArrowP ro H a b f (Recclosure x1 x2 x3) ↔ ∀ st, EvalM ro env st (Var (Short name)) (ArrowM ro H a b f) H) := by
  intro hv
  constructor
  · intro h st s _
    exact ⟨s,_,st,s.clock,Aux.M6PartA.evVar hv s,⟨_,rfl,rfl,h⟩,REFS_PRED_FRAME_same _ _ _ _⟩
  · intro h z t s u r ha
    obtain ⟨t',_,_,k,he,⟨w,rfl,_,hw⟩,_⟩ := h t s ha.2
    rw [Aux.M6PartA.evVar hv] at he
    cases he
    exact hw z t s u r ha

/- HOL4: (!st. EvalM ro env st (Var (Short n)) (ArrowM ro H (PURE a) b x) H) ==>
   LOOKUP_VAR n env v ==>
   ArrowP ro ^H (PURE a) b x v -/
theorem EvalM_Var_ArrowP (ro : Prop) (env : sem_env v) (a : α → v → Prop) (b : H β σ) (x : α → β) (H : (σ → hprop) × ffi_proj φ)
    (n : mlstring) (v : v) :
    (∀ st, EvalM ro env st (Var (Short n)) (ArrowM ro H (PURE a) b x) H) → LOOKUP_VAR n env v → ArrowP ro H (PURE a) b x v := by
  intro h hv z t s u r ha
  obtain ⟨t',_,_,k,he,⟨w,rfl,_,hw⟩,_⟩ := h t s ha.2
  rw [Aux.M6PartA.evVar hv] at he
  cases he
  exact hw z t s u r ha

/- HOL4: (!st. EvalM ro env st (Var (Short n)) (ArrowM ro H (EqSt (PURE a) n_st) b x) H) ==>
   LOOKUP_VAR n env v ==>
   ArrowP ro ^H (EqSt (PURE a) n_st) b x v -/
theorem EvalM_Var_ArrowP_EqSt (ro : Prop) (env : sem_env v) (a : α → v → Prop) (b : H β σ) (x : α → β) (H : (σ → hprop) × ffi_proj φ)
    (n : mlstring) (v : v) (n_st : σ) :
    (∀ st, EvalM ro env st (Var (Short n)) (ArrowM ro H (EqSt (PURE a) n_st) b x) H) →
      LOOKUP_VAR n env v →
      ArrowP ro H (EqSt (PURE a) n_st) b x v := by
  intro h hv z t s u r ha
  obtain ⟨t',_,_,k,he,⟨w,rfl,_,hw⟩,_⟩ := h t s ha.2
  rw [Aux.M6PartA.evVar hv] at he
  cases he
  exact hw z t s u r ha

/- HOL4: (!x. EvalM ro env st exp (PURE (P x) f) H) ==>
    EvalM ro env st exp (PURE (FUN_FORALL x. P x) f) ^H -/
theorem EvalM_FUN_FORALL [Nonempty α] (ro : Prop) (env : sem_env v) (st : σ) (H : (σ → hprop) × ffi_proj φ) (exp : exp) (P : α → β → v → Prop) (f : β) :
    (∀ x, EvalM ro env st exp (PURE (P x) f) H) → EvalM ro env st exp (PURE (FUN_FORALL fun x => P x) f) H := by
  intro h s hs
  obtain ⟨t,_,_,k,he,⟨w,rfl,rfl,_⟩,hf⟩ := h (Classical.choice (inferInstance : Nonempty α)) s hs
  refine ⟨_,_,_,_,he,⟨w,rfl,rfl,?_⟩,hf⟩
  intro i
  obtain ⟨_,_,_,_,he',⟨z,rfl,_,hz⟩,_⟩ := h i s hs
  rwa [Aux.M6PartA.unique he he']

/- HOL4: (!x. EvalM ro env st exp (PURE (P x) f) H) =
    EvalM ro env st exp (PURE (FUN_FORALL x. P x) f) ^H -/
theorem EvalM_FUN_FORALL_EQ [Nonempty α] (ro : Prop) (env : sem_env v) (st : σ) (H : (σ → hprop) × ffi_proj φ) (exp : exp) (P : α → β → v → Prop) (f : β) :
    (∀ x, EvalM ro env st exp (PURE (P x) f) H) ↔ EvalM ro env st exp (PURE (FUN_FORALL fun x => P x) f) H := by
  refine ⟨EvalM_FUN_FORALL _ _ _ _ _ _ _,?_⟩
  intro h i s hs
  obtain ⟨_,_,_,_,he,⟨w,hr,ht,hw⟩,hf⟩ := h s hs
  exact ⟨_,_,_,_,he,⟨w,hr,ht,hw i⟩,hf⟩

/- HOL4: (FUN_FORALL x. ArrowP ro ^H a (PURE (b x))) =
   (ArrowP ro H a (PURE (FUN_FORALL x. b x))) -/
theorem M_FUN_FORALL_PUSH1 [Nonempty δ] (ro : Prop) (a : H β α) (b : δ → γ → v → Prop) (H : (α → hprop) × ffi_proj φ) :
    (FUN_FORALL fun x => ArrowP ro H a (PURE (b x))) =
      ArrowP ro H a (PURE (FUN_FORALL fun x => b x)) := by
  funext f v
  apply propext
  constructor
  · intro h x t s u r ha
    obtain ⟨w,env,e,hu,hr,hop,hg⟩ := h (Classical.choice (inferInstance : Nonempty δ)) x t s u r ha
    refine ⟨w,env,e,hu,hr,hop,fun j => ?_⟩
    obtain ⟨_,_,_,_,he,⟨z,rfl,rfl,_⟩,hf⟩ := hg j
    refine ⟨_,_,_,_,he,⟨z,rfl,rfl,?_⟩,hf⟩
    intro i
    obtain ⟨w',env',e',_,hr',hop',hg'⟩ := h i x t s u r ha
    rw [hr] at hr'
    cases hr'
    rw [hop] at hop'
    cases hop'
    obtain ⟨_,_,_,_,he',⟨y,rfl,_,hy⟩,_⟩ := hg' j
    rwa [Aux.M6PartA.unique (s := {s with refs := s.refs ++ j}) he he']
  · intro h i x t s u r ha
    obtain ⟨w,env,e,hu,hr,hop,hg⟩ := h x t s u r ha
    refine ⟨w,env,e,hu,hr,hop,fun j => ?_⟩
    obtain ⟨_,_,_,_,he,⟨z,hr,ht,hz⟩,hf⟩ := hg j
    exact ⟨_,_,_,_,he,⟨z,hr,ht,hz i⟩,hf⟩

/- HOL4: (∀a. (FUN_EXISTS x. Eq a x) = a) ∧
  (FUN_FORALL x. ArrowP ro H a (PURE (b x))) = ArrowP ro H a (PURE (FUN_FORALL x. b x)) ∧
  (∀ro b a H. (FUN_FORALL x. ArrowP ro H (PURE (a x)) b) = ArrowP ro H (PURE (FUN_EXISTS x. a x)) b) ∧
  ∀ro b a H. (FUN_FORALL st. ArrowP ro H (EqSt a st) b) = ArrowP ro H a b -/
theorem M_FUN_QUANT_SIMP [Nonempty δ] (ro : Prop) (a : H β α) (b : δ → γ → v → Prop) (H : (α → hprop) × ffi_proj φ) :
    (∀ a : α → v → Prop, (FUN_EXISTS fun x => ml_translator.Eq a x) = a) ∧
    (FUN_FORALL fun x => ArrowP ro H a (PURE (b x))) =
      ArrowP ro H a (PURE (FUN_FORALL fun x => b x)) ∧
    (∀ ro (b : ml_monad_translator.H γ α) (a : δ → β → v → Prop) (H : (α → hprop) × ffi_proj φ),
      (FUN_FORALL fun x => ArrowP ro H (PURE (a x)) b) = ArrowP ro H (PURE (FUN_EXISTS fun x => a x)) b) ∧
    ∀ ro (b : ml_monad_translator.H γ α) (a : ml_monad_translator.H β α) (H : (α → hprop) × ffi_proj φ),
      (FUN_FORALL fun st => ArrowP ro H (EqSt a st) b) = ArrowP ro H a b := by
  refine ⟨?_,M_FUN_FORALL_PUSH1 _ _ _ _,?_,?_⟩
  · intro A
    funext x v
    simp [FUN_EXISTS, ml_translator.Eq]
  · intro r B A P
    funext f v
    apply propext
    constructor
    · rintro h x t s u z ⟨⟨w,hz,ht,i,hw⟩,hs⟩
      exact h i x t s u z ⟨⟨w,hz,ht,hw⟩,hs⟩
    · rintro h i x t s u z ⟨⟨w,hz,ht,hw⟩,hs⟩
      exact h x t s u z ⟨⟨w,hz,ht,i,hw⟩,hs⟩
  · intro r B A P
    funext f v
    apply propext
    constructor
    · intro h x t s u z ha
      exact h t x t s u z ⟨⟨rfl,ha.1⟩,ha.2⟩
    · intro h i x t s u z ha
      exact h x t s u z ⟨ha.1.2,ha.2⟩

/- HOL4: EvalM ro env st exp (PURE a x) H ==> EvalM ro env st exp (PURE (Eq a x) x) ^H -/
theorem EvalM_Eq (ro : Prop) (env : sem_env v) (st : σ) (H : (σ → hprop) × ffi_proj φ) (a : α → v → Prop) (x : α) (exp : exp) :
    EvalM ro env st exp (PURE a x) H → EvalM ro env st exp (PURE (ml_translator.Eq a x) x) H := by
  intro h s hs
  obtain ⟨t,r,u,k,he,⟨w,hr,hu,hw⟩,ht⟩ := h s hs
  exact ⟨t,r,u,k,he,⟨w,hr,hu,rfl,hw⟩,ht⟩

/- HOL4: (!st_v. EvalM ro env st exp (ArrowM ro H (EqSt a st_v) b f) H) ==>
   EvalM ro env st exp (ArrowM ro H a b f) ^H -/
theorem ArrowM_EqSt_elim (ro : Prop) (a : H α σ) (b : H β σ) (f : α → β) (H : (σ → hprop) × ffi_proj φ)
    (env : sem_env v) (st : σ) (exp : exp) :
    (∀ st_v, EvalM ro env st exp (ArrowM ro H (EqSt a st_v) b f) H) → EvalM ro env st exp (ArrowM ro H a b f) H := by
  intro h
  haveI : Nonempty σ := ⟨st⟩
  have hh := EvalM_FUN_FORALL ro env st H exp (fun t => ArrowP ro H (EqSt a t) b) f h
  intro s hs
  obtain ⟨_,_,_,_,he,⟨w,hr,ht,hw⟩,hf⟩ := hh s hs
  refine ⟨_,_,_,_,he,⟨w,hr,ht,?_⟩,hf⟩
  intro x t u z r ha
  exact hw t x t u z r ⟨⟨rfl,ha.1⟩,ha.2⟩

/- HOL4: (!st_v. ArrowP ro H (EqSt a st_v) b f v) ==> ArrowP ro ^H a b f v -/
theorem ArrowP_EqSt_elim (ro : Prop) (a : H α σ) (b : H β σ) (f : α → β) (H : (σ → hprop) × ffi_proj φ) (v : v) :
    (∀ st_v, ArrowP ro H (EqSt a st_v) b f v) → ArrowP ro H a b f v := by
  intro h x t s u r ha
  exact h t x t s u r ⟨⟨rfl, ha.1⟩, ha.2⟩

/- HOL4: !H b n.
     ((a1 ==> EvalM ro env st exp1 (MONAD a b x1) H) /\
     (!st i. a2 st ==> EvalM ro (write n i env) st exp2 (MONAD a b x2) H)) ==>
     (a1 /\ !st'. (CONTAINER(SND(x1 st) = st') ==> a2 st')) ==>
     EvalM ro env st (Handle exp1 [(Pvar n,exp2)])
       (MONAD a b (x1 otherwise x2)) ^H -/
theorem EvalM_otherwise (ro : Prop) (env : sem_env v) (st : σ) (a : α → v → Prop) (x1 x2 : M σ α β)
    (a1 : Prop) (a2 : σ → Prop) (exp1 exp2 : exp) :
    ∀ (H : (σ → hprop) × ffi_proj φ) b n,
        (a1 → EvalM ro env st exp1 (MONAD a b x1) H) ∧ (∀ st i, a2 st → EvalM ro (write n i env) st exp2 (MONAD a b x2) H) →
        a1 ∧ (∀ st', CONTAINER (Prod.snd (x1 st) = st') → a2 st') →
        EvalM ro env st (Handle exp1 [(Pvar n,exp2)]) (MONAD a b (otherwise x1 x2)) H := by
  rintro H b n ⟨hx,hy⟩ ⟨h1,h2⟩ s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := hx h1 s hs
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    refine ⟨t,Rval [w],u,k,?_,?_,hf⟩
    · rw [evaluate.eq_5,Aux.M6PartA.fix he]
    · simpa [MONAD,otherwise,heq] using hm
  · rename_i y z w heq
    obtain ⟨rfl,hw⟩ := hm
    have hp := REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf
    obtain ⟨v,r',u',i,he',hm',hf'⟩ := hy z w (h2 z (by unfold CONTAINER;rw [heq])) t hp
    obtain ⟨l,hl⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨he,by simp⟩ i
    refine ⟨v,r',u',l,?_,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩
    · rw [evaluate.eq_5,Aux.M6PartA.fix hl]
      simp [MAP,can_pmatch_all,pmatch,evaluate_match.eq_2,pat_bindings,ALL_DISTINCT]
      have eq : nsAppend (alist_to_ns [(n,w)]) env.v = nsBind n w env.v := by cases env.v; rfl
      rw [eq]
      exact he'
    · simpa [MONAD,otherwise,heq] using hm'
  · contradiction

/- HOL4: !H.
     (a1 ==> Eval env x1 (BOOL b1)) /\
     (a2 ==> EvalM ro env st x2 (a b2) H) /\
     (a3 ==> EvalM ro env st x3 (a b3) H) ==>
     (a1 /\ (CONTAINER b1 ==> a2) /\ (~CONTAINER b1 ==> a3) ==>
     EvalM ro env st (If x1 x2 x3) (a (if b1 then b2 else b3)) ^H) -/
theorem EvalM_If (ro : Prop) (env : sem_env v) (st : σ) (a1 a2 a3 b1 : Prop) (x1 x2 x3 : exp) (a : H α σ) (b2 b3 : α) :
    ∀ (H : (σ → hprop) × ffi_proj φ), (a1 → Eval env x1 (BOOL b1)) ∧ (a2 → EvalM ro env st x2 (a b2) H) ∧ (a3 → EvalM ro env st x3 (a b3) H) →
          a1 ∧ (CONTAINER b1 → a2) ∧ (¬CONTAINER b1 → a3) →
          EvalM ro env st (If x1 x2 x3) (a (if b1 then b2 else b3)) H := by
  rintro H ⟨hx,hy,hz⟩ ⟨h1,h2,h3⟩ s hs
  obtain ⟨w,j,po,k,he,hw⟩ := Aux.M6PartA.runPure (hx h1) s
  change w = Boolv b1 at hw
  subst w
  have hf := Aux.M6PartA.frame ro H st s j po
  have hh := REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf
  by_cases hb : b1
  · rw [if_pos hb]
    obtain ⟨t,r,u,l,he',hp,hg⟩ := hy (h2 hb) _ hh
    obtain ⟨k',hk⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨he,by simp⟩ l
    refine ⟨_,_,_,k',?_,hp,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hg⟩
    rw [evaluate.eq_11, Aux.M6PartA.fix hk]
    dsimp only [HD]
    have hif : do_if (Boolv b1) x2 x3 = some (if b1 then x2 else x3) := by simp [do_if,Boolv,hb]
    rw [hif,if_pos hb]
    exact he'
  · rw [if_neg hb]
    obtain ⟨t,r,u,l,he',hp,hg⟩ := hz (h3 hb) _ hh
    obtain ⟨k',hk⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨he,by simp⟩ l
    refine ⟨_,_,_,k',?_,hp,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hg⟩
    rw [evaluate.eq_11, Aux.M6PartA.fix hk]
    dsimp only [HD]
    have hif : do_if (Boolv b1) x2 x3 = some (if b1 then x2 else x3) := by simp [do_if,Boolv,hb]
    rw [hif,if_neg hb]
    exact he'

/- HOL4: !H.
    Eval env exp (a res) /\
    (!v. a res v ==> EvalM ro (write name v env) st body (b (f res)) H) ==>
    EvalM ro env st (Let (SOME name) exp body) (b (LET f res)) ^H -/
theorem EvalM_Let (ro : Prop) (env : sem_env v) (st : σ) (a : α → v → Prop) (b : H β σ) (f : α → β) (res : α)
    (name : mlstring) (exp body : ast.exp) :
    ∀ (H : (σ → hprop) × ffi_proj φ), Eval env exp (a res) ∧ (∀ v, a res v → EvalM ro (write name v env) st body (b (f res)) H) →
          EvalM ro env st (Let (some name) exp body) (b (LET f res)) H := by
  rintro H ⟨hx,hy⟩ s hs
  obtain ⟨w,j,po,k,he,hw⟩ := Aux.M6PartA.runPure hx s
  have hf := Aux.M6PartA.frame ro H st s j po
  obtain ⟨_,_,_,_,he',hp,hg⟩ := hy w hw _ (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
  obtain ⟨l,hl⟩ := Aux.M6PartA.evLet (n := some name) (e' := body) he he'
  exact ⟨_,_,_,_,hl,hp,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hg⟩

/- HOL4: !H b x xv a.
      Eval env x (a xv) ==>
      pmatch_all_no_type_error env.c a ([]:(pat # exp) list) /\
      (CONTAINER F ==>
       EvalM ro env st (Mat x []) (b (PMATCH xv [])) ^H) -/
theorem EvalM_PMATCH_NIL [Nonempty β] (ro : Prop) (env : sem_env v) (st : σ) :
    ∀ (bH : (σ → hprop) × ffi_proj φ) (b : H β σ) x (xv : α) a,
        Eval env x (a xv) →
        pmatch_all_no_type_error env.c a ([] : List (pat × exp)) ∧ (CONTAINER False → EvalM ro env st (Mat x []) (b (PMATCH xv [])) bH) := by
  intro H b x xv a _
  exact ⟨by simp [pmatch_all_no_type_error, EVERY], fun h => False.elim h⟩

/- HOL4: !H b a x xv.
      ALL_DISTINCT (pat_bindings pt) ⇒
      (∀v1 v2. pat v1 = pat v2 ⇒ v1 = v2) ⇒
      Eval env x (a xv) ⇒
      (pt1 xv ⇒ EvalM ro env st (Mat x ys) (b (PMATCH xv yrs)) H) ⇒
      EvalPatRel env a pt pat ⇒
      (∀env2 vars.
        EvalPatBind env a pt pat vars env2 ∧ pt2 vars ⇒
        EvalM ro env2 st e (b (res vars)) H) ⇒
      pmatch_all_no_type_error env.c a ys ⇒
      pmatch_all_no_type_error env.c a ((pt,e)::ys) /\
      ((∀vars. PMATCH_ROW_COND pat (K T) xv vars ⇒ pt2 vars) ∧
       ((∀vars. ¬PMATCH_ROW_COND pat (K T) xv vars) ⇒ pt1 xv) ⇒
       EvalM ro env st (Mat x ((pt,e)::ys))
         (b (PMATCH xv ((PMATCH_ROW pat (K T) res)::yrs))) ^H) -/
theorem EvalM_PMATCH [Nonempty β] (ro : Prop) (env : sem_env v) (st : σ) (pt : pat) (pat : γ → α) (pt1 : α → Prop) (pt2 : γ → Prop)
    (ys : List (ast.pat × exp)) (yrs : List (α → Option β)) (res : γ → β) (e : exp) :
    ∀ (H : (σ → hprop) × ffi_proj φ) (b : ml_monad_translator.H β σ) a x xv,
        ALL_DISTINCT (pat_bindings pt) →
        (∀ v1 v2, pat v1 = pat v2 → v1 = v2) →
        Eval env x (a xv) →
        (pt1 xv → EvalM ro env st (Mat x ys) (b (PMATCH xv yrs)) H) →
        EvalPatRel env a pt pat →
        (∀ env2 vars, EvalPatBind env a pt pat vars env2 ∧ pt2 vars → EvalM ro env2 st e (b (res vars)) H) →
        pmatch_all_no_type_error env.c a ys →
        pmatch_all_no_type_error env.c a ((pt,e)::ys) ∧
        ((∀ vars, PMATCH_ROW_COND pat (K True) xv vars → pt2 vars) ∧ ((∀ vars, ¬PMATCH_ROW_COND pat (K True) xv vars) → pt1 xv) →
         EvalM ro env st (Mat x ((pt,e)::ys)) (b (PMATCH xv (PMATCH_ROW pat (K True) res::yrs))) H) := by
  intro H b a x xv hd _ hx hy hp hb hall
  have safe : pmatch_all_no_type_error env.c a ((pt,e)::ys) := by
    refine ⟨⟨hd,?_⟩,hall⟩
    intro z u rs hu
    by_cases h : ∃ w, PMATCH_ROW_COND pat (K True) z w
    · obtain ⟨w,hw⟩ := h
      obtain ⟨_,ht⟩ := pmatch_PMATCH_ROW_COND_Match _ _ _ _ _ _ _ rs ⟨hp,hw,hu⟩
      rw [ht];simp
    · rw [pmatch_PMATCH_ROW_COND_No_match _ _ _ _ _ _ rs ⟨hp,not_exists.mp h,hu⟩];simp
  refine ⟨safe,?_⟩
  rintro ⟨h1,h2⟩ s hs
  by_cases h : ∃ w, PMATCH_ROW_COND pat (K True) xv w
  · haveI : Nonempty γ := h.nonempty
    let w := Classical.epsilon (PMATCH_ROW_COND pat (K True) xv)
    have hw : PMATCH_ROW_COND pat (K True) xv w := Classical.epsilon_spec h
    rw [PMATCH,PMATCH_ROW,option_some,dif_pos h]
    obtain ⟨u,j,o,k,he,hu⟩ := Aux.M6PartA.runPure hx s
    obtain ⟨bs,hbs⟩ := pmatch_PMATCH_ROW_COND_Match _ _ _ _ _ _ _ (s.refs ++ j) ⟨hp,hw,hu⟩
    have ht := pmatch_imp_Pmatch.1 (s.refs ++ j) pt u [] env
    rw [hbs] at ht
    obtain ⟨bs',eq,ht'⟩ := ht
    rw [List.append_nil] at eq
    subst bs'
    have hf := Aux.M6PartA.frame ro H st s j o
    obtain ⟨t,r,z,i,hg,hr,hf'⟩ := hb _ w ⟨⟨xv,u,_,hu,ht',hw.1⟩,h1 _ hw⟩ _ (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
    obtain ⟨l,hl⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨he,by simp⟩ i
    refine ⟨t,r,z,l,?_,hr,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩
    rw [evaluate.eq_12,Aux.M6PartA.fix hl]
    have hc := pmatch_all_no_type_error_IMP_can_pmatch_all env a _ xv u (s.refs ++ j) ⟨safe,hu⟩
    simp only [HD,hc,if_true,evaluate_match.eq_2,hd,hbs]
    exact hg
  · rw [PMATCH,PMATCH_ROW,option_some,dif_neg h]
    obtain ⟨t,r,z,k,he,hr,hf⟩ := hy (h2 (not_exists.mp h)) s hs
    refine ⟨t,r,z,k,?_,hr,hf⟩
    rw [evaluate.eq_12] at he ⊢
    obtain ⟨u,j,o,i,hg,hu⟩ := Aux.M6PartA.runPure hx s
    rcases evaluateProps.evaluate_set_init_clock _ _ _ _ _ ⟨hg,by simp⟩ k with ⟨ck,r',s',he',hr'⟩
    rw [Aux.M6PartA.fix he'] at he ⊢
    rcases hr' with ⟨rfl,rfl⟩|⟨rfl,_⟩
    · have hc := pmatch_all_no_type_error_IMP_can_pmatch_all env a _ xv u (s.refs ++ j) ⟨safe,hu⟩
      have hc' := pmatch_all_no_type_error_IMP_can_pmatch_all env a _ xv u (s.refs ++ j) ⟨hall,hu⟩
      have hbs := pmatch_PMATCH_ROW_COND_No_match _ _ _ _ _ _ (s.refs ++ j) ⟨hp,not_exists.mp h,hu⟩
      simp only [HD,hc,hc',if_true,evaluate_match.eq_2,hd,hbs] at he ⊢
      exact he
    · exact he

/- HOL4: !bind_names.
  pats_bindings (MAP (\x. Pvar x) bind_names) =
  (REVERSE bind_names) -/
theorem pats_bindings_MAP_Pvar :
    ∀ bind_names, pats_bindings (MAP (fun x => Pvar x) bind_names) = REVERSE bind_names := by
  intro ns
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [MAP, pats_bindings, pat_bindings, REVERSE] at ih ⊢; exact ih

/- HOL4: !bind_names. ALL_DISTINCT bind_names ==>
  ALL_DISTINCT (pats_bindings (MAP (λx. Pvar x) bind_names)) -/
theorem ALL_DISTINCT_pats_bindings :
    ∀ bind_names, ALL_DISTINCT bind_names → ALL_DISTINCT (pats_bindings (MAP (fun x => Pvar x) bind_names)) := by
  intro ns h
  rw [pats_bindings_MAP_Pvar]
  have hh (l : List mlstring) : ALL_DISTINCT l ↔ l.Nodup := by
    induction l <;> simp_all [ALL_DISTINCT]
  exact (hh _).mpr ((List.reverse_perm ns).nodup_iff.mpr ((hh _).mp h))

/- HOL4: !bind_names paramsv env already_bound s.
  LENGTH paramsv = LENGTH bind_names==>
  pmatch_list env s (MAP (λx. Pvar x) bind_names) paramsv already_bound = Match ((REVERSE(ZIP (bind_names,paramsv))) ++ already_bound) -/
theorem pmatch_list_MAP_Pvar :
    ∀ bind_names paramsv env already_bound s,
      LENGTH paramsv = LENGTH bind_names →
      pmatch_list env s (MAP (fun x => Pvar x) bind_names) paramsv already_bound =
        Match (REVERSE (ZIP (bind_names, paramsv)) ++ already_bound) := by
  intro names vs env l s h
  exact ml_translator.pmatch_list_MAP_Pvar _ _ _ _ _ h.symm

/- HOL4: !a b env. nsAppend (Bind (a ++ b) []) env = nsAppend (Bind a []) (nsAppend (Bind b []) env) -/
theorem nsAppend_append :
    ∀ a b (env : «namespace» α β γ),
      nsAppend (.Bind (a ++ b) []) env = nsAppend (.Bind a []) (nsAppend (.Bind b []) env) := by
  intro a b env
  cases env
  simp [nsAppend]

/- HOL4: !bind_names paramsv l1 l2 cenv.
  LENGTH paramsv = LENGTH bind_names ==>
  write_list bind_names paramsv (sem_env (Bind l1 l2) cenv) = sem_env (Bind ((REVERSE (ZIP (bind_names,paramsv))) ++ l1) l2) cenv -/
theorem write_list_eq :
    ∀ bind_names paramsv l1 l2 cenv,
      LENGTH paramsv = LENGTH bind_names →
      write_list bind_names paramsv ⟨.Bind l1 l2, cenv⟩ =
        ⟨.Bind (REVERSE (ZIP (bind_names, paramsv)) ++ l1) l2, cenv⟩ := by
  intro names
  induction names with
  | nil => intro vs l1 l2 c h; cases vs <;> simp_all [LENGTH, write_list, REVERSE, ZIP]
  | cons n ns ih =>
    intro vs l1 l2 c h
    cases vs with
    | nil => simp [LENGTH] at h
    | cons w ws =>
      simp [LENGTH] at h
      rw [write_list]
      simpa [write, nsBind, REVERSE, ZIP] using ih ws ((n,w)::l1) l2 c h

/- HOL4: !bind_names paramsv env.
  LENGTH paramsv = LENGTH bind_names ==>
  env with v := nsAppend (alist_to_ns (REVERSE (ZIP (bind_names,paramsv)))) env.v = write_list bind_names paramsv env -/
theorem nsAppend_write_list_eq :
    ∀ bind_names paramsv (env : sem_env v),
      LENGTH paramsv = LENGTH bind_names →
      {env with v := nsAppend (alist_to_ns (REVERSE (ZIP (bind_names, paramsv)))) env.v} =
        write_list bind_names paramsv env := by
  rintro names vs ⟨⟨l1,l2⟩,c⟩ h
  rw [write_list_eq _ _ _ _ _ h]
  rfl

/- HOL4: !cons_name stamp CORRECT_CONS PARAMS_CONDITIONS EXN_TYPE
   handle_fun x1 x2 arity a2 bind_names a H.
  (!s E s1.
     CORRECT_CONS E ==>
     x1 s = (M_failure E, s1) ==>
     handle_fun x1 x2 s = x2 E s1)
   ==>
  (!s.
    (!E s1.
       CORRECT_CONS E ==> x1 s <> (M_failure E, s1)) ==>
       handle_fun x1 x2 s = x1 s)
  ==>
  (!E ev. EXN_TYPE E ev ==>
          CORRECT_CONS E ==>
   ?paramsv.
   ev = Conv (SOME (ExnStamp stamp)) paramsv /\
   PARAMS_CONDITIONS E paramsv /\ LENGTH paramsv = arity)
  ==>
  (!E ev.
     EXN_TYPE E ev ==>
     ~CORRECT_CONS E ==>
     ?paramsv stamp_1.
     ev = Conv (SOME (ExnStamp stamp_1)) paramsv
          /\ stamp_1 <> stamp)
  ==>
  ALL_DISTINCT bind_names ==>
  LENGTH bind_names = arity ==>
  lookup_cons cons_name env = SOME (arity,ExnStamp stamp)
  ==>
    ((a1 ==> EvalM ro env st exp1 (MONAD a EXN_TYPE x1) H) /\
     (!st E paramsv.
        PARAMS_CONDITIONS E paramsv ==>
        a2 st E ==>
        EvalM ro (write_list bind_names paramsv env) st exp2
          (MONAD a EXN_TYPE (x2 E)) H)) ==>
     (!st' E.
        a1 /\
        (CONTAINER (x1 st = (M_failure E, st') /\ CORRECT_CONS E) ==> a2 st' E))
    ==>
      EvalM ro env st
        (Handle exp1 [(Pcon (SOME cons_name)
                            (MAP (\x. Pvar x) bind_names),exp2)])
        (MONAD a EXN_TYPE (handle_fun x1 x2)) H -/
theorem EvalM_handle [Nonempty β] (ro : Prop) (env : sem_env v) (st : σ) (a1 : Prop) (exp1 exp2 : exp) :
    ∀ cons_name stamp (CORRECT_CONS : β → Prop) (PARAMS_CONDITIONS : β → List v → Prop)
        (EXN_TYPE : β → v → Prop) (handle_fun : M σ α β → (β → M σ α β) → M σ α β)
        (x1 : M σ α β) (x2 : β → M σ α β) arity (a2 : σ → β → Prop) bind_names a (H : (σ → hprop) × ffi_proj φ),
        (∀ s E s1, CORRECT_CONS E → x1 s = (M_failure E,s1) → handle_fun x1 x2 s = x2 E s1) →
        (∀ s, (∀ E s1, CORRECT_CONS E → x1 s ≠ (M_failure E,s1)) → handle_fun x1 x2 s = x1 s) →
        (∀ E ev,
           EXN_TYPE E ev →
           CORRECT_CONS E →
           ∃ paramsv, ev = Conv (some (ExnStamp stamp)) paramsv ∧ PARAMS_CONDITIONS E paramsv ∧ LENGTH paramsv = arity) →
        (∀ E ev,
           EXN_TYPE E ev → ¬CORRECT_CONS E → ∃ paramsv stamp_1, ev = Conv (some (ExnStamp stamp_1)) paramsv ∧ stamp_1 ≠ stamp) →
        ALL_DISTINCT bind_names →
        LENGTH bind_names = arity →
        lookup_cons cons_name env = some (arity,ExnStamp stamp) →
        (a1 → EvalM ro env st exp1 (MONAD a EXN_TYPE x1) H) ∧
        (∀ st E paramsv,
           PARAMS_CONDITIONS E paramsv →
           a2 st E →
           EvalM ro (write_list bind_names paramsv env) st exp2 (MONAD a EXN_TYPE (x2 E)) H) →
        (∀ st' E, a1 ∧ (CONTAINER (x1 st = (M_failure E,st') ∧ CORRECT_CONS E) → a2 st' E)) →
        EvalM ro env st (Handle exp1 [(Pcon (some cons_name) (MAP (fun x => Pvar x) bind_names),exp2)])
          (MONAD a EXN_TYPE (handle_fun x1 x2)) H := by
  rintro cn stamp good params E handle x y arity a2 names a H hit miss yes no hd len hc ⟨hx,hy⟩ ha s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := hx (ha st (Classical.choice (inferInstance : Nonempty β))).1 s hs
  unfold lookup_cons at hc
  have hd' := ALL_DISTINCT_pats_bindings names hd
  simp only [MONAD] at hm
  split at hm
  · rename_i z w v heq
    have eq := miss st (by intro i j _; rw [heq];simp)
    refine ⟨t,Rval [v],u,k,?_,?_,hf⟩
    · rw [evaluate.eq_5,Aux.M6PartA.fix he]
    · simpa [MONAD,eq,heq] using hm
  · rename_i err z v heq
    obtain ⟨rfl,hv⟩ := hm
    by_cases hg : good err
    · obtain ⟨vs,rfl,hp,hv⟩ := yes _ _ hv hg
      obtain ⟨w,r',u',i,hw,hm',hf'⟩ := hy z err vs hp ((ha z err).2 ⟨heq,hg⟩) _ (REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf)
      obtain ⟨l,hl⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨he,by simp⟩ i
      refine ⟨w,r',u',l,?_,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩
      · have hp' : pmatch env.c t.refs (Pcon (some cn) (MAP Pvar names)) (Conv (some (ExnStamp stamp)) vs) [] =
            Match (REVERSE (ZIP (names,vs))) := by
          rw [pmatch]
          simp [hc,same_type,same_ctor,show LENGTH (MAP Pvar names) = arity by simpa [LENGTH,MAP] using len,hv,
            pmatch_list_MAP_Pvar _ _ _ _ _ (hv.trans len.symm)]
        rw [evaluate.eq_5,Aux.M6PartA.fix hl]
        simp only [MAP,List.map_cons,List.map_nil,can_pmatch_all,hp',reduceCtorEq,↓reduceIte,
          evaluate_match.eq_2,pat_bindings,hd']
        rw [← nsAppend_write_list_eq _ _ _ (hv.trans len.symm)] at hw
        exact hw
      · simpa [MONAD,hit _ _ _ hg heq] using hm'
    · obtain ⟨vs,i,rfl,hne⟩ := no _ _ hv hg
      have eq := miss st (by intro a b ga g;rw [heq] at g;cases g;contradiction)
      refine ⟨t,Rerr (Rraise (Conv (some (ExnStamp i)) vs)),z,k,?_,?_,hf⟩
      · have hp' : pmatch env.c t.refs (Pcon (some cn) (MAP Pvar names)) (Conv (some (ExnStamp i)) vs) [] = No_match := by
          rw [pmatch]
          simp [hc,same_type,same_ctor,hne,Ne.symm hne,show LENGTH (MAP Pvar names) = arity by simpa [LENGTH,MAP] using len]
        rw [evaluate.eq_5,Aux.M6PartA.fix he]
        simp only [MAP,List.map_cons,List.map_nil,can_pmatch_all,hp',reduceCtorEq,↓reduceIte,
          evaluate_match.eq_2,pat_bindings,hd',evaluate_match.eq_1]
      · simp [MONAD,eq,heq,hv]
  · contradiction

/- HOL4: !a b. LIST_CONJ (a++b) = (LIST_CONJ a /\ LIST_CONJ b) -/
theorem LIST_CONJ_APPEND :
    ∀ a b, LIST_CONJ (a ++ b) ↔ LIST_CONJ a ∧ LIST_CONJ b := by
  simp [LIST_CONJ, or_imp, forall_and]

/- HOL4: !x. LIST_CONJ (REVERSE x) = LIST_CONJ x -/
theorem LIST_CONJ_REVERSE :
    ∀ x, LIST_CONJ (REVERSE x) ↔ LIST_CONJ x := by
  simp [LIST_CONJ, REVERSE]

/- HOL4: !xs Ps s:'d state.
      LIST_CONJ (MAP (λ(exp,P). Eval env exp P) (ZIP (xs,Ps))) /\
      LENGTH xs = LENGTH Ps ==>
      ?ck vs junk po.
         evaluate (s with clock := ck) env xs =
           (s with <|refs := s.refs ++ junk; ptr_eq_oracle := po|>,Rval vs) /\
         LIST_REL (\f x. f x) Ps vs -/
theorem LIST_CONJ_Eval (env : sem_env v) :
    ∀ xs Ps (s : state φ),
      LIST_CONJ (MAP (fun (exp, P) => Eval env exp P) (ZIP (xs, Ps))) ∧ LENGTH xs = LENGTH Ps →
      ∃ ck vs junk po, evaluate {s with clock := ck} env xs =
        ({s with refs := s.refs ++ junk, ptr_eq_oracle := po}, Rval vs) ∧
        LIST_REL (fun f x => f x) Ps vs := by
  intro xs
  induction xs with
  | nil =>
    intro ps s h
    cases ps with
    | nil =>
      refine ⟨s.clock,[],[],s.ptr_eq_oracle,?_,by simp [LIST_REL]⟩
      rw [List.append_nil,evaluate.eq_1]
    | cons => simp [LENGTH] at h
  | cons x xs ih =>
    rintro ps s ⟨hc,hl⟩
    cases ps with
    | nil => simp [LENGTH] at hl
    | cons p ps =>
      simp [LENGTH] at hl
      simp only [ZIP, MAP, List.map_cons] at hc
      obtain ⟨y,j,o,k,he,hy⟩ := Aux.M6PartA.runPure (P := p) (e := x) (env := env)
        (hc _ List.mem_cons_self) s
      cases xs with
      | nil =>
        cases ps with
        | nil => exact ⟨_,_,_,_,he,hy,trivial⟩
        | cons => simp at hl
      | cons z zs =>
        obtain ⟨i,vs,j',o',ht,hr⟩ := ih ps {s with refs := s.refs ++ j,ptr_eq_oracle := o}
          ⟨fun q hq => hc q (List.mem_cons_of_mem _ hq),hl⟩
        obtain ⟨k',hk⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨he,by simp⟩ i
        refine ⟨k',y::vs,j ++ j',o',?_,hy,hr⟩
        rw [evaluate.eq_2,Aux.M6PartA.fix hk]
        dsimp only at ht
        simp only [ht]
        rw [← List.append_assoc]
        rfl

/- HOL4: !xs ys.
      LENGTH xs = LENGTH ys ⇒
      LIST_REL (λf x. f x) xs ys =
      LIST_CONJ (MAP (λ(P,v). P v) (ZIP (xs,ys))) -/
theorem LIST_REL_EQ_LIST_CONJ_MAP :
    ∀ (xs : List (α → Prop)) ys, LENGTH xs = LENGTH ys →
      (LIST_REL (fun f x => f x) xs ys ↔ LIST_CONJ (MAP (fun (P, v) => P v) (ZIP (xs, ys)))) := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> simp_all [LENGTH, ZIP, MAP, LIST_REL, LIST_CONJ]
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [LENGTH] at h
    | cons y ys =>
      simp [LENGTH] at h
      have hc (p : Prop) (ps : List Prop) : LIST_CONJ (p::ps) ↔ p ∧ LIST_CONJ ps := by
        change LIST_CONJ ([p] ++ ps) ↔ _
        rw [LIST_CONJ_APPEND]
        simp [LIST_CONJ]
        grind
      simp only [ZIP, MAP, List.map_cons, LIST_REL, hc]
      exact and_congr_right fun _ => ih ys h

/- HOL4: !cons_name stamp EXN_TYPE EVAL_CONDS arity E exprs f a H.
  (!values.
     LENGTH values = arity ==>
     LIST_CONJ (MAP (\(P,v). P v) (ZIP(EVAL_CONDS,values))) ==>
     EXN_TYPE E (Conv (SOME (ExnStamp stamp)) values))
  ==>
  f st = (M_failure E, st) ==>
  LENGTH exprs = arity ==>
  LENGTH EVAL_CONDS = arity ==>
  lookup_cons cons_name env = SOME (arity, ExnStamp stamp) ==>
  LIST_CONJ (MAP (\(exp,P). Eval env exp P) (ZIP (exprs,EVAL_CONDS))) ==>
  EvalM ro env st (Raise (Con (SOME cons_name) exprs))
    (MONAD a EXN_TYPE f) H -/
theorem EvalM_raise (ro : Prop) (env : sem_env v) (st : σ) :
    ∀ cons_name stamp (EXN_TYPE : β → v → Prop) (EVAL_CONDS : List (v → Prop)) arity E exprs
        (f : M σ α β) a (H : (σ → hprop) × ffi_proj φ),
        (∀ (values : List v),
           LENGTH values = arity →
           LIST_CONJ (MAP (fun (P,v) => P v) (ZIP (EVAL_CONDS,values))) →
           EXN_TYPE E (Conv (some (ExnStamp stamp)) values)) →
        f st = (M_failure E,st) →
        LENGTH exprs = arity →
        LENGTH EVAL_CONDS = arity →
        lookup_cons cons_name env = some (arity,ExnStamp stamp) →
        LIST_CONJ (MAP (fun (exp,P) => Eval env exp P) (ZIP (exprs,EVAL_CONDS))) →
        EvalM ro env st (Raise (Con (some cons_name) exprs)) (MONAD a EXN_TYPE f) H := by
  intro cn stamp E Ps arity err es f a H h hf hes hps hc hall s _
  have rel (xs : List ast.exp) (ys : List (v → Prop)) (hl : LENGTH xs = LENGTH ys) :
      LIST_REL (fun x p => ml_translator.Eval env x p) xs ys ↔
      LIST_CONJ (MAP (fun (x,p) => ml_translator.Eval env x p) (ZIP (xs,ys))) := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all [LENGTH,LIST_CONJ,MAP,LIST_REL,ZIP]
    | cons x xs ih =>
      cases ys with
      | nil => simp [LENGTH] at hl
      | cons p ps =>
        simp [LENGTH] at hl
        simp only [LIST_REL,MAP,ZIP,List.map_cons,ih ps hl]
        exact ⟨fun hh q hq => by
          rcases List.mem_cons.mp hq with hq|hq
          · subst q;exact hh.1
          · exact hh.2 q hq,fun hh => ⟨hh _ List.mem_cons_self,fun q hq => hh q (List.mem_cons_of_mem _ hq)⟩⟩
  have hr := Aux.M6PartA.revRel ((rel _ _ (hes.trans hps.symm)).mpr hall)
  have len : LENGTH (REVERSE es) = LENGTH (REVERSE Ps) := Aux.M6PartA.relationLength hr
  obtain ⟨k,vs,j,o,he,hv⟩ := LIST_CONJ_Eval env _ _ s ⟨(rel _ _ len).mp hr,len⟩
  have hv' := Aux.M6PartA.revRel hv
  rw [List.reverse_reverse] at hv'
  have hl : LENGTH Ps = LENGTH (REVERSE vs) := Aux.M6PartA.relationLength hv'
  have hw := h (REVERSE vs) (hl.symm.trans hps) ((LIST_REL_EQ_LIST_CONJ_MAP _ _ hl).mp hv')
  refine ⟨_,Rerr (Rraise (Conv (some (ExnStamp stamp)) (REVERSE vs))),st,k,?_,?_,Aux.M6PartA.frame _ _ _ s j o⟩
  · unfold lookup_cons at hc
    rw [evaluate.eq_4,evaluate.eq_6]
    simp [do_con_check,hc,hes,he,build_conv,HD]
  · simp [MONAD,hf,hw]

/- HOL4: !vname loc TYPE EXC_TYPE H get_var.
    (nsLookup env.v (Short vname) = SOME loc) ==>
    EvalM ro env st (App Opderef [Var (Short vname)])
    (MONAD TYPE EXC_TYPE (λrefs. (M_success (get_var refs), refs)))
    ((λrefs. REF_REL TYPE loc (get_var refs) * H refs), (p:'ffi ffi_proj)) -/
theorem EvalM_read_heap (ro : Prop) (env : sem_env v) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (TYPE : α → v → Prop) (EXC_TYPE : β → v → Prop) (H : σ → hprop) (get_var : σ → α),
        nsLookup env.v (Short vname) = some loc →
        EvalM ro env st (App Opderef [Var (Short vname)]) (MONAD TYPE EXC_TYPE (fun refs => (M_success (get_var refs),refs)))
          ((fun refs => STAR (REF_REL TYPE loc (get_var refs)) (H refs)),p) := by
  intro name loc T E H get hv s hs
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨a,b,hab,⟨ws,ha⟩,hb⟩ := hs
  rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at ha
  have hs : STAR (REF loc ws) (STAR (H st) GC) (st2heap p s) := ⟨a,b,hab,ha.2,hb⟩
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ hs
  have he := STATE_EXTRACT_FROM_HPROP_REF _ _ _ _ _ hs []
  rw [List.append_nil] at he
  have hl := store2heap_IN_LENGTH _ _ _ (st2heap_REF_MEM _ _ _ _ _ hs)
  have hd : do_app (s.refs,s.ffi) Opderef [Loc True l] = some ((s.refs,s.ffi),Rval ws) := by
    change (match store_lookup l s.refs with
      | some (Refv x) => some ((s.refs,s.ffi), Rval x)
      | _ => none) = _
    simp [store_lookup,hl,he]
  have h1 := Aux.M6PartA.unary (Aux.M6PartA.evVar (env := env) (n := name) hv s) hd (by simp)
  refine ⟨s,_,st,s.clock,h1,?_,REFS_PRED_FRAME_same _ _ _ _⟩
  exact ⟨rfl,ha.1⟩

/- HOL4: !vname loc TYPE PINV EXC_TYPE H get_var set_var x exp env.
  (!refs x. get_var (set_var x refs) = x) ==>
  (!refs x. H (set_var x refs) = H refs) ==>
  nsLookup env.v (Short vname) = SOME loc ==>
  CONTAINER (PINV st ==> PINV (set_var x st)) ==>
  Eval env exp (TYPE x) ==>
  EvalM ro env st (App Opassign [Var (Short vname); exp])
  ((MONAD UNIT_TYPE EXC_TYPE) (λrefs. (M_success (), set_var x refs)))
  ((λrefs. REF_REL TYPE loc (get_var refs) * H refs * &PINV refs), p:'ffi ffi_proj) -/
theorem EvalM_write_heap (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (TYPE : α → v → Prop) (PINV : σ → Prop) (EXC_TYPE : β → v → Prop) (H : σ → hprop) (get_var : σ → α) (set_var : α → σ → σ)
        x exp (env : sem_env v),
        (∀ refs x, get_var (set_var x refs) = x) →
        (∀ refs x, H (set_var x refs) = H refs) →
        nsLookup env.v (Short vname) = some loc →
        CONTAINER (PINV st → PINV (set_var x st)) →
        Eval env exp (TYPE x) →
        EvalM ro env st (App Opassign [Var (Short vname), exp])
          (MONAD UNIT_TYPE EXC_TYPE (fun refs => (M_success (),set_var x refs)))
          ((fun refs => STAR (STAR (REF_REL TYPE loc (get_var refs)) (H refs)) (cond (PINV refs))),p) := by
  intro name loc T inv E H get set x xe env hget hH hv hi hx s hs
  obtain ⟨y,j,po,k,he,hy⟩ := Aux.M6PartA.runPure hx s
  unfold REFS_PRED at hs
  dsimp only at hs
  simp only [Aux.M6PartA.assoc] at hs
  obtain ⟨a,b,hab,⟨z,hz⟩,hb⟩ := hs
  rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at hz
  have ht : STAR (REF loc z) (STAR (H st) (STAR (set_sep.cond (inv st)) GC)) (st2heap p s) := ⟨a,b,hab,hz.2,hb⟩
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ ht
  have hl := store2heap_IN_LENGTH _ _ _ (st2heap_REF_MEM _ _ _ _ _ ht)
  have hd := Aux.M6PartA.assignResult (s := {s with refs := s.refs ++ j,ptr_eq_oracle := po}) y
    (x := z) (by
      have hh : l < s.refs.length := hl
      change store_lookup l (s.refs ++ j) = _
      rw [store_lookup,if_pos (by simp [LENGTH];omega),STATE_EXTRACT_FROM_HPROP_REF _ _ _ _ _ ht j])
  have ho := Aux.M6PartA.binary he (Aux.M6PartA.evVar (n := name) (env := env) hv _) hd (by simp)
  refine ⟨_,_,set x st,_,ho,⟨rfl,rfl⟩,fun _ => ⟨_,_,rfl⟩,rfl,rfl,?_⟩
  dsimp only
  rw [hget,hH,Aux.M6PartA.luAppend _ _ hl]
  intro F hF
  apply STATE_APPEND_JUNK _ p s _ j
  simp only [Aux.M6PartA.assoc] at hF ⊢
  obtain ⟨a',b',hab',⟨z',hz'⟩,hb'⟩ := hF
  rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at hz'
  have href : STAR (REF (Loc True l) z') (STAR (H st) (STAR (set_sep.cond (inv st)) F)) (st2heap p s) :=
    ⟨a',b',hab',hz'.2,hb'⟩
  obtain ⟨u,v,hsp,hu,v₁,v₂,hsp',h₁,h₂⟩ := STATE_UPDATE_HPROP_REF _ _ _ _ _ y href
  rw [Aux.M6PartA.pureStar] at h₂
  exact ⟨u,v,hsp,⟨y,u,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hu,rfl,hy⟩,v₁,v₂,hsp',h₁,
    (Aux.M6PartA.pureStar _ _ _).mpr ⟨hi h₂.1,h₂.2⟩⟩

/- HOL4: !H junk. A (cons x) res ==>
            (STATE_REFS A ptrs state * H) (st2heap (p:'ffi ffi_proj) s) ==>
    (STATE_REFS A (Loc T (LENGTH (s.refs ++ junk))::ptrs)
     (cons x::state) * H * GC) (st2heap p
        (s with refs := s.refs ++ junk ++ [Refv res])) -/
theorem valid_state_refs_frame_extension (A : α → v → Prop) (cons : β → α) (x : β) (res : v) (ptrs : List v)
    (state : List α) (p : ffi_proj φ) (s : semanticPrimitives.state φ) :
    ∀ H junk, A (cons x) res →
      STAR (STATE_REFS A ptrs state) H (st2heap p s) →
      STAR (STAR (STATE_REFS A (Loc True (LENGTH (s.refs ++ junk)) :: ptrs) (cons x :: state)) H) GC
        (st2heap p {s with refs := s.refs ++ junk ++ [Refv res]}) := by
  intro H junk ha hs
  rw [STATE_REFS, Aux.M6PartA.assoc, Aux.M6PartA.assoc]
  have ht := STATE_APPEND_JUNK _ p s s.refs junk hs
  rw [Aux.M6PartA.assoc] at ht
  refine ⟨_,_,(SPLIT_SYM _ _ _).mp (st2heap_SPLIT p {s with refs := s.refs ++ junk} [Refv res]),?_,ht⟩
  refine ⟨res,_,EMPTY,(SPLIT_emp2 _ _).mpr rfl,?_,rfl,ha⟩
  rw [REF_HPROP_SAT_EQ]
  rfl

/- HOL4: A (cons x) res
   ==>
   REFS_PRED (STATE_REFS A ptrs,p:'ffi ffi_proj) refs s
   ==>
   REFS_PRED (STATE_REFS A (Loc T (LENGTH (s.refs ++ junk))::ptrs), p)
             (cons x ::refs)
             (s with refs := s.refs ++ junk ++ [Refv res]) -/
theorem valid_state_refs_extension (A : α → v → Prop) (cons : β → α) (x : β) (res : v) (ptrs : List v)
    (refs : List α) (p : ffi_proj φ) (s : state φ) (junk : store v) :
    A (cons x) res → REFS_PRED (STATE_REFS A ptrs, p) refs s →
      REFS_PRED (STATE_REFS A (Loc True (LENGTH (s.refs ++ junk)) :: ptrs), p)
        (cons x :: refs) {s with refs := s.refs ++ junk ++ [Refv res]} := by
  intro ha hs
  exact GC_ABSORB_L _ _ _ (valid_state_refs_frame_extension A cons x res ptrs refs p s GC junk ha hs)

/- HOL4: !ptrs state H.
   (STATE_REFS A ptrs state * H) s ==> LENGTH ptrs = LENGTH state -/
theorem STATE_REFS_LENGTH (A : α → v → Prop) (s : heap) :
    ∀ ptrs state H, STAR (STATE_REFS A ptrs state) H s → LENGTH ptrs = LENGTH state := by
  intro ptrs
  induction ptrs generalizing s with
  | nil =>
    intro xs H h
    cases xs with
    | nil => rfl
    | cons => obtain ⟨_,_,_,⟨_,hf⟩,_⟩ := h; contradiction
  | cons r rs ih =>
    intro xs H h
    cases xs with
    | nil => obtain ⟨_,_,_,⟨_,hf⟩,_⟩ := h; contradiction
    | cons x xs =>
      rw [STATE_REFS] at h
      obtain ⟨_,_,_,⟨u,t,hs,hu,ht⟩,_⟩ := h
      have he := ih _ xs (STATE_REF A r x) ⟨t,u,(SPLIT_SYM _ _ _).mp hs,ht,hu⟩
      simp [LENGTH] at he ⊢
      exact he

/- HOL4: (STATE_REFS A (rv::ptrs) refs * H * GC) s
   ==>
   (STATE_REFS A ptrs (TL refs) * H * GC) s -/
theorem valid_state_refs_reduction (A : α → v → Prop) (rv : v) (ptrs : List v) (refs : List α) (H : hprop) (s : heap) :
    STAR (STAR (STATE_REFS A (rv :: ptrs) refs) H) GC s →
      STAR (STAR (STATE_REFS A ptrs (TL refs)) H) GC s := by
  intro h
  cases refs with
  | nil => obtain ⟨_,_,_,⟨_,_,_,⟨_,_⟩,_⟩,_⟩ := h; contradiction
  | cons x xs =>
    rw [STATE_REFS, Aux.M6PartA.assoc (STATE_REF _ _ _) _ H, Aux.M6PartA.comm (STATE_REF _ _ _)] at h
    exact GC_ABSORB_L _ _ _ h

/- HOL4: Eval env xexpr (A (cons x)) ==>
   (!rv r.
      EvalM ro (write rname rv env) ((cons x)::st) exp
        (MONAD TYPE MON_EXN_TYPE (f r))
        (STATE_REFS A (rv::ptrs),p:'ffi ffi_proj)) ==>
   EvalM ro env st (Let (SOME rname) (App Opref [xexpr]) exp)
     (MONAD TYPE MON_EXN_TYPE (ref_bind (Mref cons x) f (Mpop_ref e)))
     (STATE_REFS A ptrs,p) -/
theorem EvalM_ref_bind (ro : Prop) (env : sem_env v) (st : List α) (A : α → v → Prop) (cons : β → α) (x : β)
    (xexpr exp : ast.exp) (rname : mlstring) (TYPE : γ → v → Prop) (MON_EXN_TYPE : δ → v → Prop)
    (f : store_ref → M (List α) γ δ) (e : δ) (ptrs : List v) (p : ffi_proj φ) :
    Eval env xexpr (A (cons x)) →
      (∀ rv r, EvalM ro (write rname rv env) (cons x::st) exp (MONAD TYPE MON_EXN_TYPE (f r)) (STATE_REFS A (rv::ptrs),p)) →
      EvalM ro env st (Let (some rname) (App Opref [xexpr]) exp)
        (MONAD TYPE MON_EXN_TYPE (ref_bind (Mref cons x) f (Mpop_ref e))) (STATE_REFS A ptrs,p) := by
  intro hx h s hs
  obtain ⟨v,j,po,k,he,hy⟩ := Aux.M6PartA.runPure hx s
  let l := Loc True (LENGTH (s.refs ++ j))
  let t := {s with refs := s.refs ++ j ++ [Refv v],ptr_eq_oracle := po}
  have ha := Aux.M6PartA.alloc he (o := Opref) (rs := s.refs ++ j ++ [Refv v]) (y := l) rfl (by simp)
  have ht : REFS_PRED (STATE_REFS A (l::ptrs),p) (cons x::st) t :=
    valid_state_refs_extension _ _ _ _ _ _ _ _ _ hy hs
  obtain ⟨u,r,z,i,hb,hm,hf⟩ := h l (StoreRef st.length) t ht
  obtain ⟨m,hg⟩ := Aux.M6PartA.evLet (n := some rname) (e' := exp) ha hb
  have hfr : REFS_PRED_FRAME ro (STATE_REFS A ptrs,p) (st,s) (TL z,u) := by
    refine ⟨?_,hf.2.1,hf.2.2.1,?_⟩
    · intro hr
      obtain ⟨rs,o,hu⟩ := hf.1 hr
      exact ⟨rs,o,hu⟩
    · intro F hF
      have h₁ := valid_state_refs_frame_extension _ _ _ _ _ _ _ _ F j hy hF
      have h₂ := hf.2.2.2 (STAR F GC) (by rw [← Aux.M6PartA.assoc]; exact h₁)
      rw [← Aux.M6PartA.assoc] at h₂
      exact valid_state_refs_reduction _ _ _ _ _ _ (GC_ABSORB_L _ _ _ h₂)
  refine ⟨_,_,_,_,hg,?_,hfr⟩
  have hn := REFS_PRED_FRAME_imp _ _ _ _ _ _ ht hf
  have hl := STATE_REFS_LENGTH _ _ _ _ _ hn
  cases z with
  | nil => simp [LENGTH] at hl
  | cons b bs =>
    simp only [MONAD] at hm
    split at hm
    · rename_i y z w heq
      obtain ⟨rfl,hw⟩ := hm
      simp [MONAD,ref_bind,Mref,Mpop_ref,heq,TL,hw]
    · rename_i y z w heq
      obtain ⟨rfl,hw⟩ := hm
      simp [MONAD,ref_bind,Mref,Mpop_ref,heq,TL,hw]
    · contradiction

/- HOL4: !ptrs1 r ptrs2 refs TYPE H (p:'ffi ffi_proj) s.
   ((STATE_REFS TYPE (ptrs1 ++ [r] ++ ptrs2) refs) * H) (st2heap p s) ==>
   ((STATE_REFS TYPE ptrs1 (TAKE (LENGTH ptrs1) refs) *
   (STATE_REF TYPE r (EL (LENGTH ptrs1) refs)) *
   (STATE_REFS TYPE ptrs2 (DROP (LENGTH ptrs1 + 1) refs)) * H)) (st2heap p s) -/
theorem STATE_REFS_EXTRACT [Nonempty α] :
    ∀ ptrs1 r ptrs2 refs (TYPE : α → v → Prop) H (p : ffi_proj φ) s,
      STAR (STATE_REFS TYPE (ptrs1 ++ [r] ++ ptrs2) refs) H (st2heap p s) →
      STAR (STAR (STAR (STATE_REFS TYPE ptrs1 (TAKE (LENGTH ptrs1) refs))
        (STATE_REF TYPE r (EL (LENGTH ptrs1) refs)))
        (STATE_REFS TYPE ptrs2 (DROP (LENGTH ptrs1 + 1) refs))) H (st2heap p s) := by
  intro ps r qs xs T H p s h
  have hl := STATE_REFS_LENGTH _ _ _ _ _ h
  simp [LENGTH] at hl
  have eq : STATE_REFS T (ps ++ [r] ++ qs) xs =
      STAR (STAR (STATE_REFS T ps (TAKE (LENGTH ps) xs)) (STATE_REF T r (EL (LENGTH ps) xs)))
        (STATE_REFS T qs (DROP (LENGTH ps + 1) xs)) := by
    clear h
    induction ps generalizing xs with
    | nil =>
      cases xs with
      | nil => simp at hl
      | cons x xs => simp [STATE_REFS, Aux.M6PartA.zero,LENGTH,TAKE,DROP,EL,HD]
    | cons a ps ih =>
      cases xs with
      | nil => simp at hl
      | cons x xs =>
        simp only [List.cons_append, STATE_REFS, LENGTH, List.length_cons, TAKE, DROP, List.take_succ_cons,
          List.drop_succ_cons, EL, TL, ih xs (by simp at hl; omega), Aux.M6PartA.assoc]
  rwa [← eq]

/- HOL4: !ptrs1 r ptrs2 refs1 x refs2 TYPE H (p:'ffi ffi_proj) s.
  LENGTH ptrs1 = LENGTH refs1 ==>
  LENGTH ptrs2 = LENGTH refs2 ==>
  (STATE_REFS TYPE (ptrs1 ++ [r] ++ ptrs2) (refs1 ++ [x] ++ refs2) * H) (st2heap p s) ==>
  (STATE_REFS TYPE ptrs1 refs1 *
  STATE_REF TYPE r x *
  STATE_REFS TYPE ptrs2 refs2 *
  H) (st2heap p s) -/
theorem STATE_REFS_EXTRACT_2 :
    ∀ ptrs1 r ptrs2 refs1 x refs2 (TYPE : α → v → Prop) H (p : ffi_proj φ) s,
      LENGTH ptrs1 = LENGTH refs1 → LENGTH ptrs2 = LENGTH refs2 →
      STAR (STATE_REFS TYPE (ptrs1 ++ [r] ++ ptrs2) (refs1 ++ [x] ++ refs2)) H (st2heap p s) →
      STAR (STAR (STAR (STATE_REFS TYPE ptrs1 refs1) (STATE_REF TYPE r x))
        (STATE_REFS TYPE ptrs2 refs2)) H (st2heap p s) := by
  intro ps r qs xs x ys T H p s hl _ h
  have eq : STATE_REFS T (ps ++ [r] ++ qs) (xs ++ [x] ++ ys) =
      STAR (STAR (STATE_REFS T ps xs) (STATE_REF T r x)) (STATE_REFS T qs ys) := by
    clear h
    induction ps generalizing xs with
    | nil => cases xs <;> simp_all [LENGTH,STATE_REFS,Aux.M6PartA.zero]
    | cons a ps ih =>
      cases xs with
      | nil => simp [LENGTH] at hl
      | cons b xs =>
        simp [LENGTH] at hl
        simp only [List.cons_append, STATE_REFS,ih xs hl,Aux.M6PartA.assoc]
  rwa [← eq]

/- HOL4: !ptrs1 r ptrs2 refs1 y refs2 TYPE H (p:'ffi ffi_proj) s.
  ((STATE_REFS TYPE ptrs1 refs1) *
  (STATE_REF TYPE r y) *
  (STATE_REFS TYPE ptrs2 refs2) *
  H) (st2heap p s) ==>
  ((STATE_REFS TYPE (ptrs1 ++ [r] ++ ptrs2) (refs1 ++ [y] ++ refs2)) * H) (st2heap p s) -/
theorem STATE_REFS_RECONSTRUCT :
    ∀ ptrs1 r ptrs2 refs1 y refs2 (TYPE : α → v → Prop) H (p : ffi_proj φ) s,
      STAR (STAR (STAR (STATE_REFS TYPE ptrs1 refs1) (STATE_REF TYPE r y))
        (STATE_REFS TYPE ptrs2 refs2)) H (st2heap p s) →
      STAR (STATE_REFS TYPE (ptrs1 ++ [r] ++ ptrs2) (refs1 ++ [y] ++ refs2)) H (st2heap p s) := by
  intro ps r qs xs x ys T H p s h
  have hl : LENGTH ps = LENGTH xs := by
    rw [Aux.M6PartA.assoc,Aux.M6PartA.assoc] at h
    exact STATE_REFS_LENGTH _ _ _ _ _ h
  have eq : STATE_REFS T (ps ++ [r] ++ qs) (xs ++ [x] ++ ys) =
      STAR (STAR (STATE_REFS T ps xs) (STATE_REF T r x)) (STATE_REFS T qs ys) := by
    clear h
    induction ps generalizing xs with
    | nil => cases xs <;> simp_all [LENGTH,STATE_REFS,Aux.M6PartA.zero]
    | cons a ps ih =>
      cases xs with
      | nil => simp [LENGTH] at hl
      | cons b xs =>
        simp [LENGTH] at hl
        simp only [List.cons_append, STATE_REFS,ih xs hl,Aux.M6PartA.assoc]
  rwa [eq]

/- HOL4: !ptrs1 r ptrs2 refs TYPE H (p:'ffi ffi_proj) s. ((STATE_REFS TYPE (ptrs1 ++ [r] ++ ptrs2) refs) * H) (st2heap p s) <=>
  ?refs1 y refs2.
  refs = refs1 ++ [y] ++ refs2 /\
  ((STATE_REFS TYPE ptrs1 refs1 *
  (STATE_REF TYPE r y) *
  (STATE_REFS TYPE ptrs2 refs2) *
  H)) (st2heap p s) -/
theorem STATE_REFS_DECOMPOSE :
    ∀ ptrs1 r ptrs2 refs (TYPE : α → v → Prop) H (p : ffi_proj φ) s,
      STAR (STATE_REFS TYPE (ptrs1 ++ [r] ++ ptrs2) refs) H (st2heap p s) ↔
      ∃ refs1 y refs2, refs = refs1 ++ [y] ++ refs2 ∧
      STAR (STAR (STAR (STATE_REFS TYPE ptrs1 refs1) (STATE_REF TYPE r y))
        (STATE_REFS TYPE ptrs2 refs2)) H (st2heap p s) := by
  intro ps r qs xs T H p s
  constructor
  · intro h
    have hl := STATE_REFS_LENGTH _ _ _ _ _ h
    simp [LENGTH] at hl
    have hex : ∃ as' y bs, xs = as' ++ [y] ++ bs ∧ ps.length = as'.length ∧ qs.length = bs.length := by
      clear h
      induction ps generalizing xs with
      | nil => cases xs with
        | nil => simp at hl
        | cons x xs => exact ⟨[],x,xs,rfl,rfl,by simp at hl; omega⟩
      | cons a ps ih =>
        cases xs with
        | nil => simp at hl
        | cons x xs =>
          obtain ⟨as',y,bs,rfl,ha,hb⟩ := ih xs (by simp at hl; omega)
          exact ⟨x::as',y,bs,rfl,by simp [ha],hb⟩
    obtain ⟨as',y,bs,rfl,ha,hb⟩ := hex
    exact ⟨as',y,bs,rfl,STATE_REFS_EXTRACT_2 _ _ _ _ _ _ _ _ _ _ ha hb h⟩
  · rintro ⟨as',y,bs,rfl,h⟩
    exact STATE_REFS_RECONSTRUCT _ _ _ _ _ _ _ _ _ _ h

/- HOL4: !ptrs1 r ptrs2 refs1 x refs2 TYPE H (p:'ffi ffi_proj) s.
  LENGTH ptrs1 = LENGTH refs1 ==>
  LENGTH ptrs2 = LENGTH refs2 ==>
  (((STATE_REFS TYPE (ptrs1 ++ [r] ++ ptrs2) (refs1 ++ [x] ++ refs2)) * H) (st2heap p s) <=>
  ((STATE_REFS TYPE ptrs1 refs1 *
  (STATE_REF TYPE r x) *
  (STATE_REFS TYPE ptrs2 refs2) *
  H)) (st2heap p s)) -/
theorem STATE_REFS_DECOMPOSE_2 :
    ∀ ptrs1 r ptrs2 refs1 x refs2 (TYPE : α → v → Prop) H (p : ffi_proj φ) s,
      LENGTH ptrs1 = LENGTH refs1 → LENGTH ptrs2 = LENGTH refs2 →
      (STAR (STATE_REFS TYPE (ptrs1 ++ [r] ++ ptrs2) (refs1 ++ [x] ++ refs2)) H (st2heap p s) ↔
      STAR (STAR (STAR (STATE_REFS TYPE ptrs1 refs1) (STATE_REF TYPE r x))
        (STATE_REFS TYPE ptrs2 refs2)) H (st2heap p s)) := by
  intro ps r qs xs x ys T H p s ha hb
  exact ⟨STATE_REFS_EXTRACT_2 _ _ _ _ _ _ _ _ _ _ ha hb, STATE_REFS_RECONSTRUCT _ _ _ _ _ _ _ _ _ _⟩

/- HOL4: (l ~~>> res * H) (st2heap (p:'ffi ffi_proj) s) ==> store_lookup l (s.refs ++ junk) = SOME res -/
theorem store_lookup_CELL_st2heap (l : Nat) (H : hprop) (p : ffi_proj φ) (s : state φ) (res : store_v v) (junk : store v) :
    STAR (cell l res) H (st2heap p s) → store_lookup l (s.refs ++ junk) = some res := by
  intro h
  have hl := store2heap_IN_LENGTH _ _ _ (st2heap_CELL_MEM _ _ _ _ _ h)
  change l < s.refs.length at hl
  rw [store_lookup, if_pos (by simp [LENGTH]; omega), STATE_EXTRACT_FROM_HPROP _ _ _ _ _ h junk]

/- HOL4: (Loc T l ~~> v * H) (st2heap (p:'ffi ffi_proj) s) ==> store_lookup l s.refs = SOME (Refv v) -/
theorem store_lookup_REF_st2heap (l : Nat) (H : hprop) (p : ffi_proj φ) (s : state φ) (v : v) :
    STAR (REF (Loc True l) v) H (st2heap p s) → store_lookup l s.refs = some (Refv v) := by
  intro h
  have hl := store2heap_IN_LENGTH _ _ _ (st2heap_REF_MEM _ _ _ _ _ h)
  have he := STATE_EXTRACT_FROM_HPROP_REF _ _ _ _ _ h []
  rw [List.append_nil] at he
  simp [store_lookup,hl,he]

/- HOL4: (Loc T l ~~> v * H) (st2heap (p:'ffi ffi_proj) s) ==> store_lookup l (s.refs ++ junk) = SOME (Refv v) -/
theorem store_lookup_REF_st2heap_junk (l : Nat) (H : hprop) (p : ffi_proj φ) (s : state φ) (junk : store v) (v : v) :
    STAR (REF (Loc True l) v) H (st2heap p s) → store_lookup l (s.refs ++ junk) = some (Refv v) := by
  intro h
  have hl := store2heap_IN_LENGTH _ _ _ (st2heap_REF_MEM _ _ _ _ _ h)
  change l < s.refs.length at hl
  rw [store_lookup, if_pos (by simp [LENGTH]; omega), STATE_EXTRACT_FROM_HPROP_REF _ _ _ _ _ h junk]

/- HOL4: (ARRAY (Loc T l) av * H) (st2heap (p:'ffi ffi_proj) s) ==> store_lookup l s.refs = SOME (Varray av) -/
theorem store_lookup_ARRAY_st2heap (l : Nat) (H : hprop) (p : ffi_proj φ) (s : state φ) (av : List v) :
    STAR (ARRAY (Loc True l) av) H (st2heap p s) → store_lookup l s.refs = some (Varray av) := by
  intro h
  have hl := store2heap_IN_LENGTH _ _ _ (st2heap_ARRAY_MEM _ _ _ _ _ h)
  have he := STATE_EXTRACT_FROM_HPROP_ARRAY _ _ _ _ _ h []
  rw [List.append_nil] at he
  simp [store_lookup,hl,he]

/- HOL4: nsLookup env.v (Short rname) = SOME rv ==>
  r = LENGTH ptrs2 ==>
  EvalM ro env st (App Opderef [Var (Short rname)])
  (MONAD TYPE (\x v. F) (Mdref e (StoreRef r)))
    (STATE_REFS TYPE (ptrs1 ++ [rv] ++ ptrs2),p:'ffi ffi_proj) -/
theorem EvalM_Mdref (ro : Prop) (env : sem_env v) (st : List α) (rname : mlstring) (rv : v) (r : Nat)
    (ptrs1 ptrs2 : List v) (TYPE : α → v → Prop) (e : β) (p : ffi_proj φ) :
    nsLookup env.v (Short rname) = some rv →
      r = LENGTH ptrs2 →
      EvalM ro env st (App Opderef [Var (Short rname)]) (MONAD TYPE (fun _ _ => False) (Mdref e (StoreRef r)))
        (STATE_REFS TYPE (ptrs1 ++ [rv] ++ ptrs2),p) := by
  rintro hv rfl s hs
  obtain ⟨xs,y,ys,rfl,h⟩ := (STATE_REFS_DECOMPOSE ptrs1 rv ptrs2 st TYPE GC p s).mp hs
  simp only [Aux.M6PartA.assoc] at h
  rw [← Aux.M6PartA.assoc,Aux.M6PartA.rotate] at h
  have hl := STATE_REFS_LENGTH _ _ _ _ _ h
  rw [Aux.M6PartA.rotate,Aux.M6PartA.assoc,Aux.M6PartA.rotate] at h
  obtain ⟨a,b,hab,⟨w,ha⟩,hb⟩ := h
  rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at ha
  have href : STAR (REF rv w) (STAR (STATE_REFS TYPE ptrs1 xs) (STAR (STATE_REFS TYPE ptrs2 ys) GC)) (st2heap p s) := ⟨a,b,hab,ha.2,hb⟩
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ href
  have hind : (xs ++ [y] ++ ys).length - LENGTH ptrs2 - 1 = xs.length := by rw [hl];simp [LENGTH];omega
  have hd : do_app (s.refs,s.ffi) Opderef [Loc True l] = some ((s.refs,s.ffi),Rval w) := by
    change (match store_lookup l s.refs with
      | some (Refv x) => some ((s.refs,s.ffi), Rval x)
      | _ => none) = _
    rw [store_lookup_REF_st2heap _ _ _ _ _ href]
  have hv' := Aux.M6PartA.unary (Aux.M6PartA.evVar (n := rname) (env := env) hv s) hd (by simp)
  refine ⟨_,_,_,_,hv',?_,REFS_PRED_FRAME_same _ _ _ _⟩
  have hh (as' : List α) : Msub e as'.length (as' ++ [y] ++ ys) = M_success y := by
    induction as' with
    | nil => rfl
    | cons _ _ ih => exact ih
  simp only [MONAD,Mdref,Mdref_aux,hind,hh]
  exact ⟨trivial,ha.1⟩

/- HOL4: (Loc T l ~~> v * H) (st2heap (p:'ffi ffi_proj) s) ==>
  store_assign l (Refv res) (s.refs ++ junk) = SOME (LUPDATE (Refv res) l (s.refs ++ junk)) -/
theorem store_assign_REF_st2heap (l : Nat) (H : hprop) (p : ffi_proj φ) (s : semanticPrimitives.state φ) (junk : store v) (v res : semanticPrimitives.v) :
    STAR (REF (Loc True l) v) H (st2heap p s) →
      store_assign l (Refv res) (s.refs ++ junk) = some (LUPDATE (Refv res) l (s.refs ++ junk)) := by
  intro h
  have hl := store2heap_IN_LENGTH _ _ _ (st2heap_REF_MEM _ _ _ _ _ h)
  change l < s.refs.length at hl
  rw [store_assign, STATE_EXTRACT_FROM_HPROP_REF _ _ _ _ _ h junk]
  simp [store_v_same_type,LENGTH]
  omega

/- HOL4: !ptrs2 l ptrs1 x res TYPE junk refs p s.
  TYPE x res ==>
  REFS_PRED_FRAME ro (STATE_REFS TYPE (ptrs1 ++ [Loc T l] ++ ptrs2),p:'ffi ffi_proj) (refs, s)
  (ref_assign (LENGTH ptrs2) x refs, s with refs := LUPDATE (Refv res) l (s.refs ++ junk)) -/
theorem UPDATE_STATE_REFS (ro : Prop) :
    ∀ ptrs2 l ptrs1 x res (TYPE : α → v → Prop) junk refs (p : ffi_proj φ) (s : state φ),
      TYPE x res →
      REFS_PRED_FRAME ro (STATE_REFS TYPE (ptrs1 ++ [Loc True l] ++ ptrs2), p) (refs, s)
        (ref_assign (LENGTH ptrs2) x refs, {s with refs := LUPDATE (Refv res) l (s.refs ++ junk)}) := by
  intro qs l ps x v T j xs p s hx
  refine ⟨fun _ => ⟨_,_,rfl⟩,rfl,rfl,?_⟩
  dsimp only
  intro F h
  obtain ⟨as',y,bs,rfl,ht⟩ := (STATE_REFS_DECOMPOSE _ _ _ _ _ _ _ _).mp h
  rw [Aux.M6PartA.assoc _ (STATE_REFS T qs bs),Aux.M6PartA.rotate] at ht
  have hl := STATE_REFS_LENGTH _ _ _ _ _ ht
  rw [Aux.M6PartA.rotate,Aux.M6PartA.assoc,Aux.M6PartA.rotate] at ht
  obtain ⟨a,b,hab,⟨w,ha⟩,hb⟩ := ht
  rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at ha
  have href : STAR (REF (Loc True l) w) (STAR (STATE_REFS T ps as') (STAR (STATE_REFS T qs bs) F)) (st2heap p s) :=
    ⟨a,b,hab,ha.2,hb⟩
  have hd := store2heap_IN_LENGTH _ _ _ (st2heap_REF_MEM _ _ _ _ _ href)
  obtain ⟨u,z,hu,hv,hz⟩ := STATE_UPDATE_HPROP_REF _ _ _ _ _ v href
  have he : ref_assign (LENGTH qs) x (as' ++ [y] ++ bs) = as' ++ [x] ++ bs := by
    unfold ref_assign
    rw [hl,show (as' ++ [y] ++ bs).length - LENGTH bs - 1 = as'.length by simp [LENGTH];omega]
    have aux (ls : List α) : LUPDATE x ls.length (ls ++ [y] ++ bs) = ls ++ [x] ++ bs := by
      induction ls with
      | nil => rfl
      | cons a t ih => exact congrArg (List.cons a) ih
    exact aux _
  rw [he,Aux.M6PartA.luAppend _ _ hd]
  apply STATE_APPEND_JUNK _ p s _ j
  apply STATE_REFS_RECONSTRUCT
  simp only [Aux.M6PartA.assoc]
  rw [Aux.M6PartA.rotate]
  exact ⟨u,z,hu,⟨v,u,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hv,rfl,hx⟩,hz⟩

/- HOL4: nsLookup env.v (Short rname) = SOME rv ==>
  r = LENGTH ptrs2 ==>
  Eval env xexpr (TYPE x) ==>
  EvalM ro env st (App Opassign [Var (Short rname); xexpr])
  (MONAD UNIT_TYPE (\x v. F) (Mref_assign e (StoreRef r) x)) (STATE_REFS TYPE (ptrs1 ++ [rv] ++ ptrs2),p:'ffi ffi_proj) -/
theorem EvalM_Mref_assign (ro : Prop) (env : sem_env v) (st : List α) (rname : mlstring) (rv : v) (r : Nat)
    (ptrs1 ptrs2 : List v) (TYPE : α → v → Prop) (e : β) (p : ffi_proj φ) (xexpr : exp) (x : α) :
    nsLookup env.v (Short rname) = some rv →
      r = LENGTH ptrs2 →
      Eval env xexpr (TYPE x) →
      EvalM ro env st (App Opassign [Var (Short rname), xexpr]) (MONAD UNIT_TYPE (fun _ _ => False) (Mref_assign e (StoreRef r) x))
        (STATE_REFS TYPE (ptrs1 ++ [rv] ++ ptrs2),p) := by
  rintro hv rfl hx s hs
  obtain ⟨xs,y,ys,rfl,h⟩ := (STATE_REFS_DECOMPOSE ptrs1 rv ptrs2 st TYPE GC p s).mp hs
  simp only [Aux.M6PartA.assoc] at h
  rw [← Aux.M6PartA.assoc,Aux.M6PartA.rotate] at h
  have hl := STATE_REFS_LENGTH _ _ _ _ _ h
  rw [Aux.M6PartA.rotate,Aux.M6PartA.assoc,Aux.M6PartA.rotate] at h
  obtain ⟨a,b,hab,⟨w,ha⟩,hb⟩ := h
  rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at ha
  have href : STAR (REF rv w) (STAR (STATE_REFS TYPE ptrs1 xs) (STAR (STATE_REFS TYPE ptrs2 ys) GC)) (st2heap p s) := ⟨a,b,hab,ha.2,hb⟩
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ href
  have hind : (xs ++ [y] ++ ys).length - LENGTH ptrs2 - 1 = xs.length := by rw [hl];simp [LENGTH];omega
  obtain ⟨v,j,po,k,he,hy⟩ := Aux.M6PartA.runPure hx s
  have hd := Aux.M6PartA.assignResult (s := {s with refs := s.refs ++ j,ptr_eq_oracle := po}) v (store_lookup_REF_st2heap_junk _ _ _ _ _ _ href)
  have ho := Aux.M6PartA.binary he (Aux.M6PartA.evVar (n := rname) (env := env) hv _) hd (by simp)
  refine ⟨_,_,_,_,ho,?_,(REFS_PRED_FRAME_refs_ptr_eq_oracle _ _ _ _ _ s _ _).mpr
    (UPDATE_STATE_REFS ro ptrs2 l ptrs1 x v TYPE j _ p s hy)⟩
  simp only [MONAD,Mref_assign,Mref_assign_aux,Aux.M6PartA.update,ref_assign,hind]
  rw [if_pos (by simp [LENGTH])]
  exact ⟨rfl,rfl⟩

/- HOL4: !H s refs. (STATE_REFS A ptrs refs * H) (st2heap (p:'ffi ffi_proj) s) ==>
  !x xv. A x xv ==>
  (STATE_REFS A (Loc T (LENGTH s.refs)::ptrs) (x::refs) * H)(st2heap p (s with refs := s.refs ++ [Refv xv])) -/
theorem STATE_REFS_EXTEND (A : α → v → Prop) (ptrs : List v) (p : ffi_proj φ) :
    ∀ H s refs, STAR (STATE_REFS A ptrs refs) H (st2heap p s) →
      ∀ x xv, A x xv →
      STAR (STATE_REFS A (Loc True (LENGTH s.refs) :: ptrs) (x :: refs)) H
        (st2heap p {s with refs := s.refs ++ [Refv xv]}) := by
  intro H s refs hs x xv ha
  rw [STATE_REFS, Aux.M6PartA.assoc]
  refine ⟨_,_,(SPLIT_SYM _ _ _).mp (st2heap_SPLIT p s [Refv xv]),?_,hs⟩
  refine ⟨xv,_,EMPTY,(SPLIT_emp2 _ _).mpr rfl,?_,rfl,ha⟩
  rw [REF_HPROP_SAT_EQ]
  rfl

/- HOL4: Num(ABS(&n))=n -/
theorem ABS_NUM_EQ (n : Nat) :
    Num (ABS (int_of_num n)) = n := by
  have h : (n : Int) = ↑(Num (n : Int)) := Classical.epsilon_spec (p := fun m : Nat => (n : Int) = ↑m) ⟨n,rfl⟩
  unfold ABS int_of_num
  rw [if_neg (by omega)]
  omega

/- HOL4: (REF (Loc T loc) v * H refs) (st2heap (p:'ffi ffi_proj) s) ==>
  !junk. do_app (s.refs ++ junk, s.ffi) Opderef [Loc T loc] =
    SOME ((s.refs ++ junk, s.ffi), Rval v) -/
theorem do_app_Opderef_REF (p : ffi_proj φ) (s : state φ) (loc : Nat) (H : α → hprop) (refs : α) (v : v) :
    STAR (REF (Loc True loc) v) (H refs) (st2heap p s) →
      ∀ junk, do_app (s.refs ++ junk, s.ffi) Opderef [Loc True loc] = some ((s.refs ++ junk, s.ffi), Rval v) := by
  intro h junk
  change (match store_lookup loc (s.refs ++ junk) with
    | some (Refv x) => some ((s.refs ++ junk,s.ffi), Rval x)
    | _ => none) = _
  rw [store_lookup_REF_st2heap_junk _ _ _ _ _ _ h]

/- HOL4: (ARRAY rv v * H) (st2heap (p:'ffi ffi_proj) s) ==>
  do_app (s.refs, s.ffi) Alength [rv] =
  SOME ((s.refs, s.ffi), Rval (Litv(IntLit(int_of_num(LENGTH v))))) -/
theorem do_app_Alength_ARRAY (p : ffi_proj φ) (s : state φ) (H : hprop) (rv : v) (v : List v) :
    STAR (ARRAY rv v) H (st2heap p s) →
      do_app (s.refs, s.ffi) Alength [rv] = some ((s.refs, s.ffi), Rval (Litv (IntLit (int_of_num (LENGTH v))))) := by
  intro h
  obtain ⟨l,rfl⟩ := ARRAY_EXISTS_LOC _ _ _ _ h
  change (match store_lookup l s.refs with
    | some (Varray a) => some ((s.refs,s.ffi), Rval (Litv (IntLit (int_of_num (LENGTH a)))))
    | _ => none) = _
  rw [store_lookup_ARRAY_st2heap _ _ _ _ _ h]

/- HOL4: !vname loc TYPE EXC_TYPE H get_arr x env.
    nsLookup env.v (Short vname) = SOME loc ==>
    EvalM ro env st (App Alength [App Opderef [Var (Short vname)]])
    ((MONAD NUM EXC_TYPE) (Marray_length get_arr))
    ((λrefs. RARRAY_REL TYPE loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_R_Marray_length (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (TYPE : α → v → Prop) (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List α) (x : γ) (env : sem_env v),
        nsLookup env.v (Short vname) = some loc →
        EvalM ro (env : sem_env v) st (App Alength [App Opderef [Var (Short vname)]]) (MONAD NUM EXC_TYPE (Marray_length get_arr))
          ((fun refs => STAR (RARRAY_REL TYPE loc (get_arr refs)) (H refs)),p) := by
  intro name loc T E H get _ env hv s hs
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨a,b,hab,⟨ws,ha⟩,hb⟩ := hs
  rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at ha
  have hs : STAR (RARRAY loc ws) (STAR (H st) GC) (st2heap p s) := ⟨a,b,hab,ha.2,hb⟩
  obtain ⟨a',b',hab',⟨x,hx⟩,hb'⟩ := hs
  have ht : STAR (STAR (REF loc x) (ARRAY x ws)) (STAR (H st) GC) (st2heap p s) := ⟨a',b',hab',hx,hb'⟩
  rw [Aux.M6PartA.assoc] at ht
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ ht
  have hd := do_app_Opderef_REF p s l (fun _ : Unit => _) () _ ht []
  rw [List.append_nil] at hd
  have h1 := Aux.M6PartA.unary (Aux.M6PartA.evVar (env := env) (n := name) hv s) hd (by simp)
  rw [← Aux.M6PartA.assoc, Aux.M6PartA.comm (REF _ _), Aux.M6PartA.assoc] at ht
  have h2 := Aux.M6PartA.unary h1 (do_app_Alength_ARRAY _ _ _ _ _ ht) (by simp)
  refine ⟨s,_,st,s.clock,h2,?_,REFS_PRED_FRAME_same _ _ _ _⟩
  exact ⟨rfl,by rw [Aux.M6PartA.relationLength ha.1];rfl⟩

/- HOL4: (ARRAY rv v * H) (st2heap (p:'ffi ffi_proj) s) ==>
  !junk. do_app (s.refs ++ junk, s.ffi) Asub [rv; Litv (IntLit (&n))] =
    if n < LENGTH v then SOME ((s.refs ++ junk, s.ffi), Rval (EL n v))
    else SOME ((s.refs ++ junk, s.ffi), Rerr (Rraise ^Conv_Subscript)) -/
theorem do_app_Asub_ARRAY (p : ffi_proj φ) (s : state φ) (H : hprop) (n : Nat) (rv : v) (v : List semanticPrimitives.v) :
    STAR (ARRAY rv v) H (st2heap p s) →
      ∀ junk, do_app (s.refs ++ junk, s.ffi) Asub [rv, Litv (IntLit (int_of_num n))] =
        if n < LENGTH v then
          some ((s.refs ++ junk, s.ffi), Rval (EL n v))
        else some ((s.refs ++ junk, s.ffi), Rerr (Rraise sub_exn_v)) := by
  intro h j
  obtain ⟨l,rfl⟩ := ARRAY_EXISTS_LOC _ _ _ _ h
  have hl := store2heap_IN_LENGTH _ _ _ (st2heap_ARRAY_MEM _ _ _ _ _ h)
  change l < s.refs.length at hl
  have he : store_lookup l (s.refs ++ j) = some (Varray v) := by
    rw [store_lookup, if_pos (by simp [LENGTH]; omega), STATE_EXTRACT_FROM_HPROP_ARRAY _ _ _ _ _ h j]
  change (match store_lookup l (s.refs ++ j) with
    | some (Varray vs) =>
      if int_of_num n < 0 then some ((s.refs ++ j,s.ffi), Rerr (Rraise sub_exn_v))
      else if Num (ABS (int_of_num n)) ≥ LENGTH vs then some ((s.refs ++ j,s.ffi), Rerr (Rraise sub_exn_v))
      else some ((s.refs ++ j,s.ffi), Rval (EL (Num (ABS (int_of_num n))) vs))
    | _ => none) = _
  rw [he]
  simp [ABS_NUM_EQ,show ¬ int_of_num n < 0 by unfold int_of_num; omega,ge_iff_le,← Nat.not_lt]

/- HOL4: !vname loc TYPE EXC_TYPE H get_arr e env n nexp.
     EXC_TYPE e ^Conv_Subscript ==>
     nsLookup env.v (Short vname) = SOME loc ==>
     lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
     Eval env nexp (NUM n) ==>
     EvalM ro env st (App Asub [App Opderef [Var (Short vname)]; nexp])
     ((MONAD TYPE EXC_TYPE) (Marray_sub get_arr e n))
     ((λrefs. RARRAY_REL TYPE loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_R_Marray_sub_subscript (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (TYPE : α → v → Prop) (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List α) e (env : sem_env v) n nexp,
        EXC_TYPE e sub_exn_v →
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        Eval env nexp (NUM n) →
        EvalM ro env st (App Asub [App Opderef [Var (Short vname)], nexp]) (MONAD TYPE EXC_TYPE (Marray_sub get_arr e n))
          ((fun refs => STAR (RARRAY_REL TYPE loc (get_arr refs)) (H refs)),p) := by
  intro name loc T E H get e env n ne hn hv hc hnum s hs
  obtain ⟨m,j,po,k,he,hm⟩ := Aux.M6PartA.runPure hnum s
  change m = Litv (IntLit (int_of_num n)) at hm
  subst m
  let t := {s with refs := s.refs ++ j, ptr_eq_oracle := po}
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨a,b,hab,⟨ws,ha⟩,hb⟩ := hs
  rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at ha
  have hs : STAR (RARRAY loc ws) (STAR (H st) GC) (st2heap p s) := ⟨a,b,hab,ha.2,hb⟩
  obtain ⟨a',b',hab',⟨x,hx⟩,hb'⟩ := hs
  have ht : STAR (STAR (REF loc x) (ARRAY x ws)) (STAR (H st) GC) (st2heap p s) := ⟨a',b',hab',hx,hb'⟩
  rw [Aux.M6PartA.assoc] at ht
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ ht
  have hd := do_app_Opderef_REF p s l (fun _ : Unit => _) () _ ht j
  have h1 := Aux.M6PartA.unary (Aux.M6PartA.evVar (env := env) (n := name) hv t) hd (by simp)
  rw [← Aux.M6PartA.assoc, Aux.M6PartA.comm (REF _ _), Aux.M6PartA.assoc] at ht
  have hg := do_app_Asub_ARRAY p s _ n _ _ ht j
  have hlen : LENGTH (get st) = LENGTH ws := Aux.M6PartA.relationLength ha.1
  by_cases h : n < LENGTH ws
  · rw [if_pos h] at hg
    have ho := Aux.M6PartA.binary he h1 hg (by simp)
    refine ⟨_,_,_,_,ho,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    obtain ⟨y,hy,hy'⟩ := Aux.M6PartA.subOk ha.1 e n h
    simp only [MONAD,Marray_sub,list_result,hy]
    exact ⟨trivial,hy'⟩
  · rw [if_neg h] at hg
    have ho := Aux.M6PartA.binary he h1 hg (by simp)
    refine ⟨_,_,_,_,ho,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    have hy := Aux.M6PartA.subBad (get st) e n (by rwa [hlen])
    simp only [MONAD,Marray_sub,list_result,hy]
    exact ⟨trivial,hn⟩

/- HOL4: !vname loc TYPE EXC_TYPE H get_arr e rexp env n nexp.
     nsLookup env.v (Short vname) = SOME loc ==>
     lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
     Eval env nexp (NUM n) ==>
     Eval env rexp (EXC_TYPE e) ==>
     EvalM ro env st (Handle (App Asub [App Opderef [Var (Short vname)]; nexp])
                [(Pcon (SOME (Short(«Subscript»))) [], Raise rexp)])
     ((MONAD TYPE EXC_TYPE) (Marray_sub get_arr e n))
     ((λrefs. RARRAY_REL TYPE loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_R_Marray_sub_handle (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (TYPE : α → v → Prop) (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List α) e rexp (env : sem_env v) n nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        Eval env nexp (NUM n) →
        Eval env rexp (EXC_TYPE e) →
        EvalM ro env st
          (Handle (App Asub [App Opderef [Var (Short vname)], nexp]) [(Pcon (some (Short (mlit "Subscript"))) [],Raise rexp)])
          (MONAD TYPE EXC_TYPE (Marray_sub get_arr e n)) ((fun refs => STAR (RARRAY_REL TYPE loc (get_arr refs)) (H refs)),p) := by
  intro name loc T E H get e rexp env n ne hv hc hnum hr s hs
  have h := EvalM_R_Marray_sub_subscript ro st p name loc T (fun z w => z = e ∧ w = sub_exn_v) H get e env n ne ⟨rfl,rfl⟩ hv hc hnum s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := h
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    refine ⟨t,Rval [w],u,k,?_,?_,hf⟩
    · rw [evaluate.eq_5,Aux.M6PartA.fix he]
    · simpa [MONAD,heq] using hm
  · rename_i y z w heq
    obtain ⟨hu,rfl,rfl⟩ := hm
    obtain ⟨v,j,po,i,hg,hv'⟩ := Aux.M6PartA.runPure hr t
    obtain ⟨l,hl⟩ := Aux.M6PartA.catchSub hc he hg
    refine ⟨_,_,u,l,hl,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf (Aux.M6PartA.frame _ _ _ _ _ _)⟩
    simp [MONAD,heq,hu,hv']
  · contradiction

/- HOL4: !vname loc TYPE EXC_TYPE H get_arr set_arr e env n x xexp nexp.
     nsLookup env.v (Short vname) = SOME loc ==>
     lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
     EXC_TYPE e ^Conv_Subscript ==>
     (!refs x. get_arr (set_arr x refs) = x) ==>
     (!refs x. H (set_arr x refs) = H refs) ==>
     Eval env nexp (NUM n) ==>
     Eval env xexp (TYPE x) ==>
     EvalM ro env st (App Aupdate [App Opderef [Var (Short vname)]; nexp; xexp])
     ((MONAD UNIT_TYPE EXC_TYPE) (Marray_update get_arr set_arr e n x))
     ((λrefs. RARRAY_REL TYPE loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_R_Marray_update_subscript (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (TYPE : α → v → Prop) (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List α) (set_arr : List α → σ → σ) e (env : sem_env v) n x xexp nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        EXC_TYPE e sub_exn_v →
        (∀ refs x, get_arr (set_arr x refs) = x) →
        (∀ refs x, H (set_arr x refs) = H refs) →
        Eval env nexp (NUM n) →
        Eval env xexp (TYPE x) →
        EvalM ro env st (App Aupdate [App Opderef [Var (Short vname)], nexp, xexp])
          (MONAD UNIT_TYPE EXC_TYPE (Marray_update get_arr set_arr e n x))
          ((fun refs => STAR (RARRAY_REL TYPE loc (get_arr refs)) (H refs)),p) := by
  intro name loc T E H get set e env n val xe ne hv hc hn hget hH hnum hxval s hs
  obtain ⟨yv,j₁,po₁,k₁,he₁,hyv⟩ := Aux.M6PartA.runPure hxval s
  obtain ⟨m,j₂,po,k,he,hm⟩ := Aux.M6PartA.runPure hnum {s with refs := s.refs ++ j₁,ptr_eq_oracle := po₁}
  dsimp only at he
  rw [List.append_assoc] at he
  let j := j₁ ++ j₂
  change m = Litv (IntLit (int_of_num n)) at hm
  subst m
  let t := {s with refs := s.refs ++ j, ptr_eq_oracle := po}
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨a,b,hab,⟨ws,ha⟩,hb⟩ := hs
  rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at ha
  have hs : STAR (RARRAY loc ws) (STAR (H st) GC) (st2heap p s) := ⟨a,b,hab,ha.2,hb⟩
  have hsKeep := hs
  obtain ⟨a',b',hab',⟨x,hx⟩,hb'⟩ := hs
  have ht : STAR (STAR (REF loc x) (ARRAY x ws)) (STAR (H st) GC) (st2heap p s) := ⟨a',b',hab',hx,hb'⟩
  rw [Aux.M6PartA.assoc] at ht
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ ht
  have hRef := ht
  have hd := do_app_Opderef_REF p s l (fun _ : Unit => _) () _ ht j
  have h1 := Aux.M6PartA.unary (Aux.M6PartA.evVar (env := env) (n := name) hv t) hd (by simp)
  rw [← Aux.M6PartA.assoc, Aux.M6PartA.comm (REF _ _), Aux.M6PartA.assoc] at ht
  obtain ⟨q,rfl⟩ := ARRAY_EXISTS_LOC _ _ _ _ ht
  have hlq := store2heap_IN_LENGTH _ _ _ (st2heap_ARRAY_MEM _ _ _ _ _ ht)
  have hlookup (js : store v) : store_lookup q (s.refs ++ js) = some (Varray ws) := by
    have hq : q < s.refs.length := hlq
    rw [store_lookup, if_pos (by simp [LENGTH]; omega), STATE_EXTRACT_FROM_HPROP_ARRAY _ _ _ _ _ ht js]
  have hg := Aux.M6PartA.AupdateResult (s := t) n yv (hlookup j)
  have hlen : LENGTH (get st) = LENGTH ws := Aux.M6PartA.relationLength ha.1
  by_cases h : n < LENGTH ws
  · rw [if_pos h, Aux.M6PartA.luAppend _ _ hlq] at hg
    obtain ⟨i,hi⟩ := Aux.M6PartA.ternary he₁ he h1 hg (by simp)
    refine ⟨_,_,set (LUPDATE val n (get st)) st,_,hi,?_,?_⟩
    · simp [MONAD,Marray_update,Aux.M6PartA.update,hlen,h,list_result,UNIT_TYPE,UNIT_v]
    refine ⟨fun _ => ⟨_,_,rfl⟩,rfl,rfl,?_⟩
    dsimp only
    rw [hget,hH]
    intro F hF
    rw [Aux.M6PartA.assoc] at hF
    obtain ⟨a₀,b₀,hab₀,⟨ws₀,ha₀⟩,hb₀⟩ := hF
    rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at ha₀
    have hu : STAR (RARRAY (Loc True l) ws₀) (STAR (H st) F) (st2heap p s) := ⟨a₀,b₀,hab₀,ha₀.2,hb₀⟩
    obtain ⟨a₁,b₁,hab₁,⟨x₁,hx₁⟩,hb₁⟩ := hu
    have hu : STAR (STAR (REF (Loc True l) x₁) (ARRAY x₁ ws₀)) (STAR (H st) F) (st2heap p s) := ⟨a₁,b₁,hab₁,hx₁,hb₁⟩
    rw [Aux.M6PartA.assoc] at hu
    have heq := store_lookup_REF_st2heap _ _ _ _ _ hu
    rw [store_lookup_REF_st2heap _ _ _ _ _ hRef] at heq
    cases heq
    rw [← Aux.M6PartA.assoc,Aux.M6PartA.comm (REF _ _),Aux.M6PartA.assoc] at hu
    have heq := store_lookup_ARRAY_st2heap _ _ _ _ _ hu
    rw [store_lookup_ARRAY_st2heap _ _ _ _ _ ht] at heq
    cases heq
    have hu' := STATE_UPDATE_HPROP_ARRAY _ _ _ _ _ (LUPDATE yv n ws) hu
    rw [← Aux.M6PartA.assoc,Aux.M6PartA.comm (ARRAY _ _)] at hu'
    obtain ⟨a₂,b₂,hab₂,ha₂,hb₂⟩ := hu'
    apply STATE_APPEND_JUNK _ p s _ j
    rw [Aux.M6PartA.assoc]
    exact ⟨a₂,b₂,hab₂,⟨_,a₂,EMPTY,(SPLIT_emp2 _ _).mpr rfl,⟨_,ha₂⟩,rfl,Aux.M6PartA.updateRel ha.1 hyv n⟩,hb₂⟩
  · rw [if_neg h] at hg
    obtain ⟨i,hi⟩ := Aux.M6PartA.ternary he₁ he h1 hg (by simp)
    refine ⟨_,_,st,_,hi,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    simp [MONAD,Marray_update,Aux.M6PartA.update,hlen,h,list_result,hn]

/- HOL4: !vname loc TYPE EXC_TYPE H get_arr set_arr e rexp env n x xexp nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   (!refs x. get_arr (set_arr x refs) = x) ==>
   (!refs x. H (set_arr x refs) = H refs) ==>
   Eval env nexp (NUM n) ==>
   Eval env rexp (EXC_TYPE e) ==>
   Eval env xexp (TYPE x) ==>
   EvalM ro env st (Handle (App Aupdate [App Opderef [Var (Short vname)]; nexp; xexp])
              [(Pcon (SOME (Short(«Subscript»))) [], Raise rexp)])
   ((MONAD UNIT_TYPE EXC_TYPE) (Marray_update get_arr set_arr e n x))
   ((λrefs. RARRAY_REL TYPE loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_R_Marray_update_handle (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (TYPE : α → v → Prop) (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List α) (set_arr : List α → σ → σ) e rexp (env : sem_env v) n x xexp nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        (∀ refs x, get_arr (set_arr x refs) = x) →
        (∀ refs x, H (set_arr x refs) = H refs) →
        Eval env nexp (NUM n) →
        Eval env rexp (EXC_TYPE e) →
        Eval env xexp (TYPE x) →
        EvalM ro env st
          (Handle (App Aupdate [App Opderef [Var (Short vname)], nexp, xexp])
             [(Pcon (some (Short (mlit "Subscript"))) [],Raise rexp)])
          (MONAD UNIT_TYPE EXC_TYPE (Marray_update get_arr set_arr e n x))
          ((fun refs => STAR (RARRAY_REL TYPE loc (get_arr refs)) (H refs)),p) := by
  intro name loc T E H get set e rexp env n val xe ne hv hc hget hH hnum hr hxval s hs
  have h := EvalM_R_Marray_update_subscript ro st p name loc T (fun z w => z = e ∧ w = sub_exn_v) H get set e env n val xe ne hv hc ⟨rfl,rfl⟩ hget hH hnum hxval s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := h
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    refine ⟨t,Rval [w],u,k,?_,?_,hf⟩
    · rw [evaluate.eq_5,Aux.M6PartA.fix he]
    · simpa [MONAD,heq] using hm
  · rename_i y z w heq
    obtain ⟨hu,rfl,rfl⟩ := hm
    obtain ⟨v,j,po,i,hg,hv'⟩ := Aux.M6PartA.runPure hr t
    obtain ⟨l,hl⟩ := Aux.M6PartA.catchSub hc he hg
    refine ⟨_,_,u,l,hl,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf (Aux.M6PartA.frame _ _ _ _ _ _)⟩
    simp [MONAD,heq,hu,hv']
  · contradiction

/- HOL4: (A * B) s ==> (A * GC) s -/
theorem HPROP_TO_GC_R (A B : hprop) (s : heap) :
    STAR A B s → STAR A GC s := by
  rintro ⟨x,y,hs,hx,_⟩
  exact ⟨x,y,hs,hx,SAT_GC _⟩

/- HOL4: (A * B) s ==> (GC * B) s -/
theorem HPROP_TO_GC_L (A B : hprop) (s : heap) :
    STAR A B s → STAR GC B s := by
  rintro ⟨x,y,hs,_,hy⟩
  exact ⟨x,y,hs,SAT_GC _,hy⟩

/- HOL4: !vname loc TYPE EXC_TYPE H get_arr set_arr n x env nexp xexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   (!refs x. get_arr (set_arr x refs) = x) ==>
   (!refs x. H (set_arr x refs) = H refs) ==>
   Eval env nexp (NUM n) ==>
   Eval env xexp (TYPE x) ==>
   EvalM ro env st (App Opassign [Var (Short vname); App Aalloc [nexp; xexp]])
   ((MONAD UNIT_TYPE EXC_TYPE) (Marray_alloc set_arr n x))
   ((λrefs. RARRAY_REL TYPE loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_R_Marray_alloc (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (TYPE : α → v → Prop) (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List α) (set_arr : List α → σ → σ) n x (env : sem_env v) nexp xexp,
        nsLookup env.v (Short vname) = some loc →
        (∀ refs x, get_arr (set_arr x refs) = x) →
        (∀ refs x, H (set_arr x refs) = H refs) →
        Eval env nexp (NUM n) →
        Eval env xexp (TYPE x) →
        EvalM ro env st (App Opassign [Var (Short vname), App Aalloc [nexp, xexp]])
          (MONAD UNIT_TYPE EXC_TYPE (Marray_alloc set_arr n x)) ((fun refs => STAR (RARRAY_REL TYPE loc (get_arr refs)) (H refs)),p) := by
  intro name loc T E H get set n x env ne xe hv hget hH hn hx s hs
  obtain ⟨y,j,po,k,hy,he⟩ := Aux.M6PartA.allocArray s env n ne xe _ hn hx
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨a,b,hab,⟨ws,ha⟩,hb⟩ := hs
  rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at ha
  have hs : STAR (RARRAY loc ws) (STAR (H st) GC) (st2heap p s) := ⟨a,b,hab,ha.2,hb⟩
  have init := hs
  obtain ⟨a',b',hab',⟨z,hz⟩,hb'⟩ := hs
  have ht : STAR (STAR (REF loc z) (ARRAY z ws)) (STAR (H st) GC) (st2heap p s) := ⟨a',b',hab',hz,hb'⟩
  rw [Aux.M6PartA.assoc] at ht
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ ht
  have hlq := store2heap_IN_LENGTH _ _ _ (st2heap_REF_MEM _ _ _ _ _ ht)
  let t := {s with refs := s.refs ++ j ++ [Varray (REPLICATE n y)],ptr_eq_oracle := po}
  have hlookup := store_lookup_REF_st2heap_junk _ _ _ _ (j ++ [Varray (REPLICATE n y)]) _ ht
  rw [← List.append_assoc] at hlookup
  have hd := Aux.M6PartA.assignResult (s := t) (Loc True (LENGTH (s.refs ++ j))) hlookup
  have ho := Aux.M6PartA.binary he (Aux.M6PartA.evVar (n := name) (env := env) hv _) hd (by simp)
  refine ⟨_,_,set (REPLICATE n x) st,_,ho,⟨by
    have hrepl (l : Nat) (y : α) : List.replicate l y = REPLICATE l y := by
      induction l <;> simp_all only [List.replicate_zero,List.replicate_succ,REPLICATE]
    rw [hrepl],rfl⟩,?_⟩
  refine ⟨fun _ => ⟨_,_,rfl⟩,rfl,rfl,?_⟩
  dsimp only [t]
  rw [hget,hH,List.append_assoc,Aux.M6PartA.luAppend _ _ hlq,← List.append_assoc]
  intro F hF
  rw [Aux.M6PartA.assoc] at hF
  obtain ⟨a₀,b₀,hab₀,⟨ws₀,ha₀⟩,hb₀⟩ := hF
  rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at ha₀
  obtain ⟨z₀,hz₀⟩ := ha₀.2
  have hu : STAR (STAR (REF (Loc True l) z₀) (ARRAY z₀ ws₀)) (STAR (H st) F) (st2heap p s) := ⟨a₀,b₀,hab₀,hz₀,hb₀⟩
  rw [Aux.M6PartA.assoc] at hu
  let m := LENGTH (s.refs ++ j)
  let rs := LUPDATE (Refv (Loc True m)) l s.refs ++ j
  have hlen : LENGTH rs = m := by
    have lu (i : Nat) (rs : store v) (v' : store_v v) : (LUPDATE v' i rs).length = rs.length := by
      induction i generalizing rs with
      | zero => cases rs <;> rfl
      | succ i ih => cases rs <;> simp [LUPDATE,ih]
    simp [m,rs,LENGTH,lu]
  have hj := STATE_APPEND_JUNK _ p s _ j (STATE_UPDATE_HPROP_REF _ _ _ _ _ (Loc True m) hu)
  have hh : STAR (STAR (REF (Loc True l) (Loc True m)) (STAR (ARRAY z₀ ws₀) (STAR (H st) F))) GC
      (st2heap p {s with refs := rs}) := hj
  have ha' : ARRAY (Loc True m) (REPLICATE n y) (store2heap_aux (LENGTH rs) [Varray (REPLICATE n y)]) := by
    rw [hlen,ARRAY_HPROP_SAT_EQ];rfl
  have ho' := (show STAR (ARRAY (Loc True m) (REPLICATE n y)) _ _ from
    ⟨_,_,(SPLIT_SYM _ _ _).mp (st2heap_SPLIT p {s with refs := rs} [Varray (REPLICATE n y)]),ha',hh⟩)
  simp only [Aux.M6PartA.assoc] at ho'
  rw [Aux.M6PartA.rotate,← Aux.M6PartA.assoc,Aux.M6PartA.rotate (ARRAY z₀ ws₀) (H st),
    Aux.M6PartA.rotate (ARRAY z₀ ws₀) F] at ho'
  rw [Aux.M6PartA.assoc,Aux.M6PartA.assoc]
  obtain ⟨u,v,hsp,ha',hb'⟩ := ho'
  refine ⟨u,v,hsp,⟨_,u,EMPTY,(SPLIT_emp2 _ _).mpr rfl,⟨_,ha'⟩,rfl,Aux.M6PartA.replicateRel hy n⟩,?_⟩
  obtain ⟨_,_,hh',h₁,_,_,hh'',h₂,_⟩ := hb'
  exact ⟨_,_,hh',h₁,_,_,hh'',h₂,SAT_GC _⟩

/- HOL4: !vname loc TYPE EXC_TYPE H get_arr x env.
    nsLookup env.v (Short vname) = SOME loc ==>
    EvalM ro env st (App Alength [Var (Short vname)])
    ((MONAD NUM EXC_TYPE) (Marray_length get_arr))
    ((λrefs. ARRAY_REL TYPE loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_F_Marray_length (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (TYPE : α → v → Prop) (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List α) (x : γ) (env : sem_env v),
        nsLookup env.v (Short vname) = some loc →
        EvalM ro (env : sem_env v) st (App Alength [Var (Short vname)]) (MONAD NUM EXC_TYPE (Marray_length get_arr))
          ((fun refs => STAR (ARRAY_REL TYPE loc (get_arr refs)) (H refs)),p) := by
  intro name loc T E H get _ env hv s hs
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨a,b,hab,⟨ws,ha⟩,hb⟩ := hs
  rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at ha
  have hs : STAR (ARRAY loc ws) (STAR (H st) GC) (st2heap p s) := ⟨a,b,hab,ha.2,hb⟩
  have h1 := Aux.M6PartA.evVar (env := env) (n := name) hv s
  have h2 := Aux.M6PartA.unary h1 (do_app_Alength_ARRAY _ _ _ _ _ hs) (by simp)
  refine ⟨s,_,st,s.clock,h2,?_,REFS_PRED_FRAME_same _ _ _ _⟩
  exact ⟨rfl,by rw [Aux.M6PartA.relationLength ha.1];rfl⟩

/- HOL4: !vname loc TYPE EXC_TYPE H get_arr e env n nexp.
   EXC_TYPE e ^Conv_Subscript ==>
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   Eval env nexp (NUM n) ==>
   EvalM ro env st (App Asub [Var (Short vname); nexp])
   ((MONAD TYPE EXC_TYPE) (Marray_sub get_arr e n))
   ((λrefs. ARRAY_REL TYPE loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_F_Marray_sub_subscript (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (TYPE : α → v → Prop) (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List α) e (env : sem_env v) n nexp,
        EXC_TYPE e sub_exn_v →
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        Eval env nexp (NUM n) →
        EvalM ro env st (App Asub [Var (Short vname), nexp]) (MONAD TYPE EXC_TYPE (Marray_sub get_arr e n))
          ((fun refs => STAR (ARRAY_REL TYPE loc (get_arr refs)) (H refs)),p) := by
  intro name loc T E H get e env n ne hn hv hc hnum s hs
  obtain ⟨m,j,po,k,he,hm⟩ := Aux.M6PartA.runPure hnum s
  change m = Litv (IntLit (int_of_num n)) at hm
  subst m
  let t := {s with refs := s.refs ++ j, ptr_eq_oracle := po}
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨a,b,hab,⟨ws,ha⟩,hb⟩ := hs
  rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at ha
  have hs : STAR (ARRAY loc ws) (STAR (H st) GC) (st2heap p s) := ⟨a,b,hab,ha.2,hb⟩
  have h1 := Aux.M6PartA.evVar (env := env) (n := name) hv t
  have hg := do_app_Asub_ARRAY p s _ n _ _ hs j
  have hlen : LENGTH (get st) = LENGTH ws := Aux.M6PartA.relationLength ha.1
  by_cases h : n < LENGTH ws
  · rw [if_pos h] at hg
    have ho := Aux.M6PartA.binary he h1 hg (by simp)
    refine ⟨_,_,_,_,ho,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    obtain ⟨y,hy,hy'⟩ := Aux.M6PartA.subOk ha.1 e n h
    simp only [MONAD,Marray_sub,list_result,hy]
    exact ⟨trivial,hy'⟩
  · rw [if_neg h] at hg
    have ho := Aux.M6PartA.binary he h1 hg (by simp)
    refine ⟨_,_,_,_,ho,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    have hy := Aux.M6PartA.subBad (get st) e n (by rwa [hlen])
    simp only [MONAD,Marray_sub,list_result,hy]
    exact ⟨trivial,hn⟩

/- HOL4: !vname loc TYPE EXC_TYPE H get_arr e rexp env n nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   Eval env nexp (NUM n) ==>
   Eval env rexp (EXC_TYPE e) ==>
   EvalM ro env st (Handle (App Asub [Var (Short vname); nexp])
              [(Pcon (SOME (Short(«Subscript»))) [], Raise rexp)])
   ((MONAD TYPE EXC_TYPE) (Marray_sub get_arr e n))
   ((λrefs. ARRAY_REL TYPE loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_F_Marray_sub_handle (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (TYPE : α → v → Prop) (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List α) e rexp (env : sem_env v) n nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        Eval env nexp (NUM n) →
        Eval env rexp (EXC_TYPE e) →
        EvalM ro env st (Handle (App Asub [Var (Short vname), nexp]) [(Pcon (some (Short (mlit "Subscript"))) [],Raise rexp)])
          (MONAD TYPE EXC_TYPE (Marray_sub get_arr e n)) ((fun refs => STAR (ARRAY_REL TYPE loc (get_arr refs)) (H refs)),p) := by
  intro name loc T E H get e rexp env n ne hv hc hnum hr s hs
  have h := EvalM_F_Marray_sub_subscript ro st p name loc T (fun z w => z = e ∧ w = sub_exn_v) H get e env n ne ⟨rfl,rfl⟩ hv hc hnum s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := h
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    refine ⟨t,Rval [w],u,k,?_,?_,hf⟩
    · rw [evaluate.eq_5,Aux.M6PartA.fix he]
    · simpa [MONAD,heq] using hm
  · rename_i y z w heq
    obtain ⟨hu,rfl,rfl⟩ := hm
    obtain ⟨v,j,po,i,hg,hv'⟩ := Aux.M6PartA.runPure hr t
    obtain ⟨l,hl⟩ := Aux.M6PartA.catchSub hc he hg
    refine ⟨_,_,u,l,hl,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf (Aux.M6PartA.frame _ _ _ _ _ _)⟩
    simp [MONAD,heq,hu,hv']
  · contradiction

/- HOL4: !vname loc TYPE EXC_TYPE H get_arr set_arr e env n x xexp nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   EXC_TYPE e ^Conv_Subscript ==>
   (!refs x. get_arr (set_arr x refs) = x) ==>
   (!refs x. H (set_arr x refs) = H refs) ==>
   Eval env nexp (NUM n) ==>
   Eval env xexp (TYPE x) ==>
   EvalM ro env st (App Aupdate [Var (Short vname); nexp; xexp])
   ((MONAD UNIT_TYPE EXC_TYPE) (Marray_update get_arr set_arr e n x))
   ((λrefs. ARRAY_REL TYPE loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_F_Marray_update_subscript (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (TYPE : α → v → Prop) (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List α) (set_arr : List α → σ → σ) e (env : sem_env v) n x xexp nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        EXC_TYPE e sub_exn_v →
        (∀ refs x, get_arr (set_arr x refs) = x) →
        (∀ refs x, H (set_arr x refs) = H refs) →
        Eval env nexp (NUM n) →
        Eval env xexp (TYPE x) →
        EvalM ro env st (App Aupdate [Var (Short vname), nexp, xexp])
          (MONAD UNIT_TYPE EXC_TYPE (Marray_update get_arr set_arr e n x))
          ((fun refs => STAR (ARRAY_REL TYPE loc (get_arr refs)) (H refs)),p) := by
  intro name loc T E H get set e env n val xe ne hv hc hn hget hH hnum hxval s hs
  obtain ⟨yv,j₁,po₁,k₁,he₁,hyv⟩ := Aux.M6PartA.runPure hxval s
  obtain ⟨m,j₂,po,k,he,hm⟩ := Aux.M6PartA.runPure hnum {s with refs := s.refs ++ j₁,ptr_eq_oracle := po₁}
  dsimp only at he
  rw [List.append_assoc] at he
  let j := j₁ ++ j₂
  change m = Litv (IntLit (int_of_num n)) at hm
  subst m
  let t := {s with refs := s.refs ++ j, ptr_eq_oracle := po}
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨a,b,hab,⟨ws,ha⟩,hb⟩ := hs
  rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at ha
  have hs : STAR (ARRAY loc ws) (STAR (H st) GC) (st2heap p s) := ⟨a,b,hab,ha.2,hb⟩
  have h1 := Aux.M6PartA.evVar (env := env) (n := name) hv t
  obtain ⟨q,rfl⟩ := ARRAY_EXISTS_LOC _ _ _ _ hs
  have hlq := store2heap_IN_LENGTH _ _ _ (st2heap_ARRAY_MEM _ _ _ _ _ hs)
  have hlookup (js : store v) : store_lookup q (s.refs ++ js) = some (Varray ws) := by
    have hq : q < s.refs.length := hlq
    rw [store_lookup, if_pos (by simp [LENGTH]; omega), STATE_EXTRACT_FROM_HPROP_ARRAY _ _ _ _ _ hs js]
  have hg := Aux.M6PartA.AupdateResult (s := t) n yv (hlookup j)
  have hlen : LENGTH (get st) = LENGTH ws := Aux.M6PartA.relationLength ha.1
  by_cases h : n < LENGTH ws
  · rw [if_pos h, Aux.M6PartA.luAppend _ _ hlq] at hg
    obtain ⟨i,hi⟩ := Aux.M6PartA.ternary he₁ he h1 hg (by simp)
    refine ⟨_,_,set (LUPDATE val n (get st)) st,_,hi,?_,?_⟩
    · simp [MONAD,Marray_update,Aux.M6PartA.update,hlen,h,list_result,UNIT_TYPE,UNIT_v]
    refine ⟨fun _ => ⟨_,_,rfl⟩,rfl,rfl,?_⟩
    dsimp only
    rw [hget,hH]
    intro F hF
    rw [Aux.M6PartA.assoc] at hF
    obtain ⟨a₀,b₀,hab₀,⟨ws₀,ha₀⟩,hb₀⟩ := hF
    rw [Aux.M6PartA.comm,Aux.M6PartA.pureStar] at ha₀
    have hu : STAR (ARRAY (Loc True q) ws₀) (STAR (H st) F) (st2heap p s) := ⟨a₀,b₀,hab₀,ha₀.2,hb₀⟩
    have heq := store_lookup_ARRAY_st2heap _ _ _ _ _ hu
    rw [store_lookup_ARRAY_st2heap _ _ _ _ _ hs] at heq
    cases heq
    have hu' := STATE_UPDATE_HPROP_ARRAY _ _ _ _ _ (LUPDATE yv n ws) hu
    obtain ⟨a₂,b₂,hab₂,ha₂,hb₂⟩ := hu'
    apply STATE_APPEND_JUNK _ p s _ j
    rw [Aux.M6PartA.assoc]
    exact ⟨a₂,b₂,hab₂,⟨_,a₂,EMPTY,(SPLIT_emp2 _ _).mpr rfl,ha₂,rfl,Aux.M6PartA.updateRel ha.1 hyv n⟩,hb₂⟩
  · rw [if_neg h] at hg
    obtain ⟨i,hi⟩ := Aux.M6PartA.ternary he₁ he h1 hg (by simp)
    refine ⟨_,_,st,_,hi,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    simp [MONAD,Marray_update,Aux.M6PartA.update,hlen,h,list_result,hn]

/- HOL4: !vname loc TYPE EXC_TYPE H get_arr set_arr e rexp env n x xexp nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   (!refs x. get_arr (set_arr x refs) = x) ==>
   (!refs x. H (set_arr x refs) = H refs) ==>
   Eval env nexp (NUM n) ==>
   Eval env rexp (EXC_TYPE e) ==>
   Eval env xexp (TYPE x) ==>
   EvalM ro env st (Handle (App Aupdate [Var (Short vname); nexp; xexp])
              [(Pcon (SOME (Short(«Subscript»))) [], Raise rexp)])
   ((MONAD UNIT_TYPE EXC_TYPE) (Marray_update get_arr set_arr e n x))
   ((λrefs. ARRAY_REL TYPE loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_F_Marray_update_handle (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (TYPE : α → v → Prop) (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List α) (set_arr : List α → σ → σ) e rexp (env : sem_env v) n x xexp nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        (∀ refs x, get_arr (set_arr x refs) = x) →
        (∀ refs x, H (set_arr x refs) = H refs) →
        Eval env nexp (NUM n) →
        Eval env rexp (EXC_TYPE e) →
        Eval env xexp (TYPE x) →
        EvalM ro env st
          (Handle (App Aupdate [Var (Short vname), nexp, xexp]) [(Pcon (some (Short (mlit "Subscript"))) [],Raise rexp)])
          (MONAD UNIT_TYPE EXC_TYPE (Marray_update get_arr set_arr e n x))
          ((fun refs => STAR (ARRAY_REL TYPE loc (get_arr refs)) (H refs)),p) := by
  intro name loc T E H get set e rexp env n val xe ne hv hc hget hH hnum hr hxval s hs
  have h := EvalM_F_Marray_update_subscript ro st p name loc T (fun z w => z = e ∧ w = sub_exn_v) H get set e env n val xe ne hv hc ⟨rfl,rfl⟩ hget hH hnum hxval s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := h
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    refine ⟨t,Rval [w],u,k,?_,?_,hf⟩
    · rw [evaluate.eq_5,Aux.M6PartA.fix he]
    · simpa [MONAD,heq] using hm
  · rename_i y z w heq
    obtain ⟨hu,rfl,rfl⟩ := hm
    obtain ⟨v,j,po,i,hg,hv'⟩ := Aux.M6PartA.runPure hr t
    obtain ⟨l,hl⟩ := Aux.M6PartA.catchSub hc he hg
    refine ⟨_,_,u,l,hl,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf (Aux.M6PartA.frame _ _ _ _ _ _)⟩
    simp [MONAD,heq,hu,hv']
  · contradiction

/- HOL4: (W8ARRAY rv v * H) s ==> ?l. rv = Loc T l -/
theorem W8ARRAY_EXISTS_LOC (rv : v) (v : List word8) (H : hprop) (s : heap) :
    STAR (W8ARRAY rv v) H s → ∃ l, rv = Loc True l := by
  rintro ⟨_,_,_,⟨l,_,_,_,⟨_,e⟩,_⟩,_⟩
  exact ⟨l,e⟩

/- HOL4: (W8ARRAY rv v * H) (st2heap (p:'ffi ffi_proj) s) ==>
  do_app (s.refs, s.ffi) Aw8length [rv] =
  SOME ((s.refs, s.ffi), Rval (Litv(IntLit(int_of_num(LENGTH v))))) -/
theorem do_app_Aw8length_W8ARRAY (p : ffi_proj φ) (s : state φ) (H : hprop) (rv : v) (v : List word8) :
    STAR (W8ARRAY rv v) H (st2heap p s) →
      do_app (s.refs, s.ffi) Aw8length [rv] = some ((s.refs, s.ffi), Rval (Litv (IntLit (int_of_num (LENGTH v))))) := by
  intro h
  obtain ⟨l,rfl⟩ := W8ARRAY_EXISTS_LOC _ _ _ _ h
  change (match store_lookup l s.refs with
    | some (W8array a) => some ((s.refs,s.ffi), Rval (Litv (IntLit (int_of_num (LENGTH a)))))
    | _ => none) = _
  have he := (Aux.M6PartA.wlookup _ _ _ _ _ h).2 []
  rw [List.append_nil] at he
  rw [he]

/- HOL4: (W8ARRAY rv v * H) (st2heap (p:'ffi ffi_proj) s) ==>
  !junk. do_app (s.refs ++ junk, s.ffi) Aw8sub [rv; Litv (IntLit (&n))] =
    if n < LENGTH v then SOME ((s.refs ++ junk, s.ffi), Rval (Litv (Word8 (EL n v))))
    else SOME ((s.refs ++ junk, s.ffi), Rerr (Rraise ^Conv_Subscript)) -/
theorem do_app_Aw8sub_W8ARRAY (p : ffi_proj φ) (s : state φ) (H : hprop) (n : Nat) (rv : v) (v : List word8) :
    STAR (W8ARRAY rv v) H (st2heap p s) →
      ∀ junk, do_app (s.refs ++ junk, s.ffi) Aw8sub [rv, Litv (IntLit (int_of_num n))] =
        if n < LENGTH v then
          some ((s.refs ++ junk, s.ffi), Rval (Litv (Word8 (EL n v))))
        else some ((s.refs ++ junk, s.ffi), Rerr (Rraise sub_exn_v)) := by
  intro h j
  obtain ⟨l,rfl⟩ := W8ARRAY_EXISTS_LOC _ _ _ _ h
  have he := (Aux.M6PartA.wlookup _ _ _ _ _ h).2 j
  change (match store_lookup l (s.refs ++ j) with
    | some (W8array vs) =>
      if int_of_num n < 0 then some ((s.refs ++ j,s.ffi), Rerr (Rraise sub_exn_v))
      else if Num (ABS (int_of_num n)) ≥ LENGTH vs then some ((s.refs ++ j,s.ffi), Rerr (Rraise sub_exn_v))
      else some ((s.refs ++ j,s.ffi), Rval (Litv (Word8 (EL (Num (ABS (int_of_num n))) vs))))
    | _ => none) = _
  rw [he]
  simp [ABS_NUM_EQ,show ¬ int_of_num n < 0 by unfold int_of_num; omega,ge_iff_le,← Nat.not_lt]

/- HOL4: WORD (w:word8) v <=> v = Litv (Word8 w) -/
theorem WORD8_EQ (w : word8) (v : v) :
    WORD (α := Fin 8) w v ↔ v = Litv (Word8 w) := by
  have hw : (w2w w : word8) = w := by simp [w2w,w2n,n2w]
  simp [WORD,WORD_v,Aux.dimindex_8,hw]

/- HOL4: !vname loc EXC_TYPE H get_arr env.
    nsLookup env.v (Short vname) = SOME loc ==>
    EvalM ro env st (App Aw8length [Var (Short vname)])
    ((MONAD NUM EXC_TYPE) (Marray_length get_arr))
    ((λrefs. W8ARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_B_Marray_length (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List word8) (env : sem_env v),
        nsLookup env.v (Short vname) = some loc →
        EvalM ro (env : sem_env v) st (App Aw8length [Var (Short vname)]) (MONAD NUM EXC_TYPE (Marray_length get_arr))
          ((fun refs => STAR (W8ARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get env hv s hs
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  have h1 := Aux.M6PartA.evVar (env := env) (n := name) hv s
  have h2 := Aux.M6PartA.unary h1 (do_app_Aw8length_W8ARRAY _ _ _ _ _ hs) (by simp)
  refine ⟨s,_,st,s.clock,h2,?_,REFS_PRED_FRAME_same _ _ _ _⟩
  exact ⟨rfl,rfl⟩

/- HOL4: !vname loc EXC_TYPE H get_arr e env n nexp.
   EXC_TYPE e ^Conv_Subscript ==>
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   Eval env nexp (NUM n) ==>
   EvalM ro env st (App Aw8sub [Var (Short vname); nexp])
   ((MONAD WORD EXC_TYPE) (Marray_sub get_arr e n))
   ((λrefs. W8ARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_B_Marray_sub_subscript (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List word8) e (env : sem_env v) n nexp,
        EXC_TYPE e sub_exn_v →
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        Eval env nexp (NUM n) →
        EvalM ro env st (App Aw8sub [Var (Short vname), nexp]) (MONAD (WORD (α := Fin 8)) EXC_TYPE (Marray_sub get_arr e n))
          ((fun refs => STAR (W8ARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get e env n ne hn hv hc hnum s hs
  obtain ⟨m,j,po,k,he,hm⟩ := Aux.M6PartA.runPure hnum s
  change m = Litv (IntLit (int_of_num n)) at hm
  subst m
  let t := {s with refs := s.refs ++ j, ptr_eq_oracle := po}
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  have h1 := Aux.M6PartA.evVar (env := env) (n := name) hv t
  have hg := do_app_Aw8sub_W8ARRAY p s _ n _ _ hs j
  
  by_cases h : n < LENGTH (get st)
  · rw [if_pos h] at hg
    have ho := Aux.M6PartA.binary he h1 hg (by simp)
    refine ⟨_,_,_,_,ho,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    obtain ⟨y,hy,hy'⟩ := Aux.M6PartA.subOk (Aux.M6PartA.selfRel (get st)) e n h
    simp only [MONAD,Marray_sub,list_result,hy]
    exact ⟨trivial,(WORD8_EQ _ _).mpr (by rw [hy'])⟩
  · rw [if_neg h] at hg
    have ho := Aux.M6PartA.binary he h1 hg (by simp)
    refine ⟨_,_,_,_,ho,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    have hy := Aux.M6PartA.subBad (get st) e n h
    simp only [MONAD,Marray_sub,list_result,hy]
    exact ⟨trivial,hn⟩

/- HOL4: !vname loc EXC_TYPE H get_arr e rexp env n nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   Eval env nexp (NUM n) ==>
   Eval env rexp (EXC_TYPE e) ==>
   EvalM ro env st (Handle (App Aw8sub [Var (Short vname); nexp])
              [(Pcon (SOME (Short(«Subscript»))) [], Raise rexp)])
   ((MONAD WORD EXC_TYPE) (Marray_sub get_arr e n))
   ((λrefs. W8ARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_B_Marray_sub_handle (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List word8) e rexp (env : sem_env v) n nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        Eval env nexp (NUM n) →
        Eval env rexp (EXC_TYPE e) →
        EvalM ro env st (Handle (App Aw8sub [Var (Short vname), nexp]) [(Pcon (some (Short (mlit "Subscript"))) [],Raise rexp)])
          (MONAD (WORD (α := Fin 8)) EXC_TYPE (Marray_sub get_arr e n)) ((fun refs => STAR (W8ARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get e rexp env n ne hv hc hnum hr s hs
  have h := EvalM_B_Marray_sub_subscript ro st p name loc (fun z w => z = e ∧ w = sub_exn_v) H get e env n ne ⟨rfl,rfl⟩ hv hc hnum s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := h
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    refine ⟨t,Rval [w],u,k,?_,?_,hf⟩
    · rw [evaluate.eq_5,Aux.M6PartA.fix he]
    · simpa [MONAD,heq] using hm
  · rename_i y z w heq
    obtain ⟨hu,rfl,rfl⟩ := hm
    obtain ⟨v,j,po,i,hg,hv'⟩ := Aux.M6PartA.runPure hr t
    obtain ⟨l,hl⟩ := Aux.M6PartA.catchSub hc he hg
    refine ⟨_,_,u,l,hl,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf (Aux.M6PartA.frame _ _ _ _ _ _)⟩
    simp [MONAD,heq,hu,hv']
  · contradiction

/- HOL4: (W8ARRAY (Loc T l) av * H) (st2heap p s) ==> (W8ARRAY (Loc T l) av' * H)
     (st2heap p (s with refs := (LUPDATE (W8array av') l s.refs))) -/
theorem STATE_UPDATE_HPROP_W8ARRAY (l : Nat) (H : hprop) (p : ffi_proj φ) (s : state φ) (av av' : List word8) :
    STAR (W8ARRAY (Loc True l) av) H (st2heap p s) →
      STAR (W8ARRAY (Loc True l) av') H (st2heap p {s with refs := LUPDATE (W8array av') l s.refs}) := by
  rw [Aux.M6PartA.wcell, Aux.M6PartA.wcell]
  exact STATE_UPDATE_HPROP_CELL _ _ _ _ _ _

/- HOL4: (W8ARRAY (Loc T l) av * H) (st2heap (p:'ffi ffi_proj) s) ==>
  l < LENGTH s.refs /\ !junk. store_lookup l (s.refs ++ junk) = SOME (W8array av) -/
theorem store_lookup_W8ARRAY_st2heap (l : Nat) (H : hprop) (p : ffi_proj φ) (s : state φ) (av : List word8) :
    STAR (W8ARRAY (Loc True l) av) H (st2heap p s) →
      l < LENGTH s.refs ∧ ∀ junk, store_lookup l (s.refs ++ junk) = some (W8array av) := by
  exact Aux.M6PartA.wlookup _ _ _ _ _

/- HOL4: !vname loc EXC_TYPE H get_arr set_arr e env n x xexp nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   EXC_TYPE e ^Conv_Subscript ==>
   (!refs x. get_arr (set_arr x refs) = x) ==>
   (!refs x. H (set_arr x refs) = H refs) ==>
   Eval env nexp (NUM n) ==>
   Eval env xexp (WORD x) ==>
   EvalM ro env st (App Aw8update [Var (Short vname); nexp; xexp])
   ((MONAD UNIT_TYPE EXC_TYPE) (Marray_update get_arr set_arr e n x))
   ((λrefs. W8ARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_B_Marray_update_subscript (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List word8) (set_arr : List word8 → σ → σ) e (env : sem_env v) n x xexp nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        EXC_TYPE e sub_exn_v →
        (∀ refs x, get_arr (set_arr x refs) = x) →
        (∀ refs x, H (set_arr x refs) = H refs) →
        Eval env nexp (NUM n) →
        Eval env xexp ((WORD (α := Fin 8)) x) →
        EvalM ro env st (App Aw8update [Var (Short vname), nexp, xexp])
          (MONAD UNIT_TYPE EXC_TYPE (Marray_update get_arr set_arr e n x)) ((fun refs => STAR (W8ARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get set e env n val xe ne hv hc hn hget hH hnum hxval s hs
  obtain ⟨yv,j₁,po₁,k₁,he₁,hyv⟩ := Aux.M6PartA.runPure hxval s
  rw [WORD8_EQ] at hyv
  subst yv
  obtain ⟨m,j₂,po,k,he,hm⟩ := Aux.M6PartA.runPure hnum {s with refs := s.refs ++ j₁,ptr_eq_oracle := po₁}
  dsimp only at he
  rw [List.append_assoc] at he
  let j := j₁ ++ j₂
  change m = Litv (IntLit (int_of_num n)) at hm
  subst m
  let t := {s with refs := s.refs ++ j, ptr_eq_oracle := po}
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  have h1 := Aux.M6PartA.evVar (env := env) (n := name) hv t
  obtain ⟨q,rfl⟩ := W8ARRAY_EXISTS_LOC _ _ _ _ hs
  obtain ⟨hlq,hlookup⟩ := Aux.M6PartA.wlookup _ _ _ _ _ hs
  have hg := Aux.M6PartA.Aw8updateResult (s := t) n val (hlookup j)
  have hlen : LENGTH (get st) = LENGTH (get st) := rfl
  by_cases h : n < LENGTH (get st)
  · rw [if_pos h, Aux.M6PartA.luAppend _ _ hlq] at hg
    obtain ⟨i,hi⟩ := Aux.M6PartA.ternary he₁ he h1 hg (by simp)
    refine ⟨_,_,set (LUPDATE val n (get st)) st,_,hi,?_,?_⟩
    · simp [MONAD,Marray_update,Aux.M6PartA.update,hlen,h,list_result,UNIT_TYPE,UNIT_v]
    refine ⟨fun _ => ⟨_,_,rfl⟩,rfl,rfl,?_⟩
    dsimp only
    rw [hget,hH]
    intro F hF
    rw [Aux.M6PartA.assoc] at hF
    have hu := STATE_UPDATE_HPROP_W8ARRAY q _ p s _ (LUPDATE val n (get st)) hF
    rw [← Aux.M6PartA.assoc] at hu
    exact STATE_APPEND_JUNK _ p s _ j hu
  · rw [if_neg h] at hg
    obtain ⟨i,hi⟩ := Aux.M6PartA.ternary he₁ he h1 hg (by simp)
    refine ⟨_,_,st,_,hi,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    simp [MONAD,Marray_update,Aux.M6PartA.update,hlen,h,list_result,hn]

/- HOL4: !vname loc EXC_TYPE H get_arr set_arr e rexp env n x xexp nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   (!refs x. get_arr (set_arr x refs) = x) ==>
   (!refs x. H (set_arr x refs) = H refs) ==>
   Eval env nexp (NUM n) ==>
   Eval env rexp (EXC_TYPE e) ==>
   Eval env xexp (WORD x) ==>
   EvalM ro env st (Handle (App Aw8update [Var (Short vname); nexp; xexp])
              [(Pcon (SOME (Short(«Subscript»))) [], Raise rexp)])
   ((MONAD UNIT_TYPE EXC_TYPE) (Marray_update get_arr set_arr e n x))
   ((λrefs. W8ARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_B_Marray_update_handle (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List word8) (set_arr : List word8 → σ → σ) e rexp (env : sem_env v) n x xexp nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        (∀ refs x, get_arr (set_arr x refs) = x) →
        (∀ refs x, H (set_arr x refs) = H refs) →
        Eval env nexp (NUM n) →
        Eval env rexp (EXC_TYPE e) →
        Eval env xexp ((WORD (α := Fin 8)) x) →
        EvalM ro env st
          (Handle (App Aw8update [Var (Short vname), nexp, xexp]) [(Pcon (some (Short (mlit "Subscript"))) [],Raise rexp)])
          (MONAD UNIT_TYPE EXC_TYPE (Marray_update get_arr set_arr e n x)) ((fun refs => STAR (W8ARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get set e rexp env n val xe ne hv hc hget hH hnum hr hxval s hs
  have h := EvalM_B_Marray_update_subscript ro st p name loc (fun z w => z = e ∧ w = sub_exn_v) H get set e env n val xe ne hv hc ⟨rfl,rfl⟩ hget hH hnum hxval s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := h
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    refine ⟨t,Rval [w],u,k,?_,?_,hf⟩
    · rw [evaluate.eq_5,Aux.M6PartA.fix he]
    · simpa [MONAD,heq] using hm
  · rename_i y z w heq
    obtain ⟨hu,rfl,rfl⟩ := hm
    obtain ⟨v,j,po,i,hg,hv'⟩ := Aux.M6PartA.runPure hr t
    obtain ⟨l,hl⟩ := Aux.M6PartA.catchSub hc he hg
    refine ⟨_,_,u,l,hl,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf (Aux.M6PartA.frame _ _ _ _ _ _)⟩
    simp [MONAD,heq,hu,hv']
  · contradiction

/- HOL4: A * (B * C) = B * (A * C) -/
theorem STAR_ROTATE (A B C : set (set α)) :
    STAR A (STAR B C) = STAR B (STAR A C) := by
  rw [← Aux.M6PartA.assoc, Aux.M6PartA.comm A B, Aux.M6PartA.assoc]

/- HOL4: (RW8ARRAY rv av * H) (st2heap (p:'ffi ffi_proj) s) ==>
  ?l l2. rv = Loc T l /\ l < LENGTH s.refs /\ l2 < LENGTH s.refs /\
    !junk. store_lookup l (s.refs ++ junk) = SOME (Refv (Loc T l2)) /\
           store_lookup l2 (s.refs ++ junk) = SOME (W8array av) -/
theorem RW8ARRAY_st2heap (p : ffi_proj φ) (s : state φ) (H : hprop) (rv : v) (av : List word8) :
    STAR (RW8ARRAY rv av) H (st2heap p s) →
      ∃ l l2, rv = Loc True l ∧ l < LENGTH s.refs ∧ l2 < LENGTH s.refs ∧
        ∀ junk, store_lookup l (s.refs ++ junk) = some (Refv (Loc True l2)) ∧
                store_lookup l2 (s.refs ++ junk) = some (W8array av) := by
  rintro ⟨a,b,hs,⟨x,hx⟩,hb⟩
  have h : STAR (STAR (REF rv x) (W8ARRAY x av)) H (st2heap p s) := ⟨a,b,hs,hx,hb⟩
  rw [Aux.M6PartA.assoc] at h
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ h
  have ht := h
  rw [STAR_ROTATE] at ht
  obtain ⟨k,rfl⟩ := W8ARRAY_EXISTS_LOC _ _ _ _ ht
  obtain ⟨hk,hw⟩ := store_lookup_W8ARRAY_st2heap _ _ _ _ _ ht
  exact ⟨l,k,rfl,store2heap_IN_LENGTH _ _ _ (st2heap_REF_MEM _ _ _ _ _ h),hk,
    fun j => ⟨store_lookup_REF_st2heap_junk _ _ _ _ j _ h,hw j⟩⟩

/- HOL4: (RW8ARRAY (Loc T l) av * H) (st2heap (p:'ffi ffi_proj) s) /\
  store_lookup l s.refs = SOME (Refv (Loc T l2)) ==>
  !av' junk. (RW8ARRAY (Loc T l) av' * H * GC)
    (st2heap p (s with refs := LUPDATE (W8array av') l2 s.refs ++ junk)) -/
theorem RW8ARRAY_update_st2heap (l : Nat) (H : hprop) (p : ffi_proj φ) (s : state φ) (av : List word8) (l2 : Nat) :
    STAR (RW8ARRAY (Loc True l) av) H (st2heap p s) ∧
      store_lookup l s.refs = some (Refv (Loc True l2)) →
      ∀ av' junk, STAR (STAR (RW8ARRAY (Loc True l) av') H) GC
        (st2heap p {s with refs := LUPDATE (W8array av') l2 s.refs ++ junk}) := by
  rintro ⟨⟨a,b,hs,⟨x,hx⟩,hb⟩,he⟩ ws j
  have h : STAR (STAR (REF (Loc True l) x) (W8ARRAY x av)) H (st2heap p s) := ⟨a,b,hs,hx,hb⟩
  rw [Aux.M6PartA.assoc] at h
  have hl := store_lookup_REF_st2heap _ _ _ _ _ h
  rw [he] at hl
  cases hl
  rw [STAR_ROTATE] at h
  have ho := STATE_UPDATE_HPROP_W8ARRAY _ _ _ _ _ ws h
  rw [STAR_ROTATE, ← Aux.M6PartA.assoc] at ho
  obtain ⟨a',b',hs',ha',hb'⟩ := ho
  apply STATE_APPEND_JUNK _ p s _ j
  exact ⟨a',b',hs',⟨_,ha'⟩,hb'⟩

/- HOL4: H (st2heap p (s with refs := refs)) /\ n = LENGTH refs ==>
  (W8ARRAY (Loc T n) av * H) (st2heap p (s with refs := refs ++ [W8array av])) -/
theorem W8ARRAY_alloc_st2heap (p : ffi_proj φ) (s : state φ) (H : hprop) (n : Nat) (refs : store v) (av : List word8) :
    H (st2heap p {s with refs := refs}) ∧ n = LENGTH refs →
      STAR (W8ARRAY (Loc True n) av) H (st2heap p {s with refs := refs ++ [W8array av]}) := by
  rintro ⟨h,rfl⟩
  rw [Aux.M6PartA.wcell]
  exact ⟨_,_,(SPLIT_SYM _ _ _).mp (st2heap_SPLIT p {s with refs := refs} [W8array av]),rfl,h⟩

/- HOL4: (RW8ARRAY (Loc T l) av * H) (st2heap (p:'ffi ffi_proj) s) ==>
  !junk av'. (RW8ARRAY (Loc T l) av' * H * GC)
    (st2heap p (s with refs := LUPDATE (Refv (Loc T (LENGTH (s.refs ++ junk)))) l
                                 s.refs ++ junk ++ [W8array av'])) -/
theorem RW8ARRAY_alloc_st2heap (l : Nat) (H : hprop) (p : ffi_proj φ) (s : state φ) (av : List word8) :
    STAR (RW8ARRAY (Loc True l) av) H (st2heap p s) →
      ∀ junk av', STAR (STAR (RW8ARRAY (Loc True l) av') H) GC
        (st2heap p {s with refs := LUPDATE (Refv (Loc True (LENGTH (s.refs ++ junk)))) l s.refs ++ junk ++ [W8array av']}) := by
  rintro ⟨a,b,hs,⟨x,hx⟩,hb⟩ j ws
  have h : STAR (STAR (REF (Loc True l) x) (W8ARRAY x av)) H (st2heap p s) := ⟨a,b,hs,hx,hb⟩
  rw [Aux.M6PartA.assoc] at h
  let m := LENGTH (s.refs ++ j)
  have hu := STATE_UPDATE_HPROP_REF _ _ _ _ _ (Loc True m) h
  have hj := STATE_APPEND_JUNK _ p s _ j hu
  have lu (i : Nat) (rs : store v) (v' : store_v v) : (LUPDATE v' i rs).length = rs.length := by
    induction i generalizing rs <;> cases rs <;> simp_all [LUPDATE]
  have hw := W8ARRAY_alloc_st2heap p s _ m (LUPDATE (Refv (Loc True m)) l s.refs ++ j) ws
    ⟨hj,by simp [m,LENGTH,lu]⟩
  simp only [Aux.M6PartA.assoc] at hw
  rw [STAR_ROTATE, ← Aux.M6PartA.assoc, STAR_ROTATE (W8ARRAY x av) H, ← Aux.M6PartA.assoc] at hw
  have hg := HPROP_TO_GC_R _ _ _ hw
  obtain ⟨_,_,hs',⟨_,_,hs'',ha,hb⟩,hc⟩ := hg
  exact ⟨_,_,hs',⟨_,_,hs'',⟨_,ha⟩,hb⟩,hc⟩

/- HOL4: !vname loc EXC_TYPE H get_arr env.
    nsLookup env.v (Short vname) = SOME loc ==>
    EvalM ro env st (App Aw8length [App Opderef [Var (Short vname)]])
    ((MONAD NUM EXC_TYPE) (Marray_length get_arr))
    ((λrefs. RW8ARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_RB_Marray_length (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List word8) (env : sem_env v),
        nsLookup env.v (Short vname) = some loc →
        EvalM ro (env : sem_env v) st (App Aw8length [App Opderef [Var (Short vname)]]) (MONAD NUM EXC_TYPE (Marray_length get_arr))
          ((fun refs => STAR (RW8ARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get env hv s hs
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨a',b',hab',⟨x,hx⟩,hb'⟩ := hs
  have ht : STAR (STAR (REF loc x) (W8ARRAY x (get st))) (STAR (H st) GC) (st2heap p s) := ⟨a',b',hab',hx,hb'⟩
  rw [Aux.M6PartA.assoc] at ht
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ ht
  have hd := do_app_Opderef_REF p s l (fun _ : Unit => _) () _ ht []
  rw [List.append_nil] at hd
  have h1 := Aux.M6PartA.unary (Aux.M6PartA.evVar (env := env) (n := name) hv s) hd (by simp)
  rw [STAR_ROTATE] at ht
  have h2 := Aux.M6PartA.unary h1 (do_app_Aw8length_W8ARRAY _ _ _ _ _ ht) (by simp)
  refine ⟨s,_,st,s.clock,h2,?_,REFS_PRED_FRAME_same _ _ _ _⟩
  exact ⟨rfl,rfl⟩

/- HOL4: !vname loc EXC_TYPE H get_arr e env n nexp.
   EXC_TYPE e ^Conv_Subscript ==>
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   Eval env nexp (NUM n) ==>
   EvalM ro env st (App Aw8sub [App Opderef [Var (Short vname)]; nexp])
   ((MONAD WORD EXC_TYPE) (Marray_sub get_arr e n))
   ((λrefs. RW8ARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_RB_Marray_sub_subscript (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List word8) e (env : sem_env v) n nexp,
        EXC_TYPE e sub_exn_v →
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        Eval env nexp (NUM n) →
        EvalM ro env st (App Aw8sub [App Opderef [Var (Short vname)], nexp]) (MONAD (WORD (α := Fin 8)) EXC_TYPE (Marray_sub get_arr e n))
          ((fun refs => STAR (RW8ARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get e env n ne hn hv hc hnum s hs
  obtain ⟨m,j,po,k,he,hm⟩ := Aux.M6PartA.runPure hnum s
  change m = Litv (IntLit (int_of_num n)) at hm
  subst m
  let t := {s with refs := s.refs ++ j, ptr_eq_oracle := po}
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨a',b',hab',⟨x,hx⟩,hb'⟩ := hs
  have ht : STAR (STAR (REF loc x) (W8ARRAY x (get st))) (STAR (H st) GC) (st2heap p s) := ⟨a',b',hab',hx,hb'⟩
  rw [Aux.M6PartA.assoc] at ht
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ ht
  have hd := do_app_Opderef_REF p s l (fun _ : Unit => _) () _ ht j
  have h1 := Aux.M6PartA.unary (Aux.M6PartA.evVar (env := env) (n := name) hv t) hd (by simp)
  rw [STAR_ROTATE] at ht
  have hg := do_app_Aw8sub_W8ARRAY p s _ n _ _ ht j
  
  by_cases h : n < LENGTH (get st)
  · rw [if_pos h] at hg
    have ho := Aux.M6PartA.binary he h1 hg (by simp)
    refine ⟨_,_,_,_,ho,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    obtain ⟨y,hy,hy'⟩ := Aux.M6PartA.subOk (Aux.M6PartA.selfRel (get st)) e n h
    simp only [MONAD,Marray_sub,list_result,hy]
    exact ⟨trivial,(WORD8_EQ _ _).mpr (by rw [hy'])⟩
  · rw [if_neg h] at hg
    have ho := Aux.M6PartA.binary he h1 hg (by simp)
    refine ⟨_,_,_,_,ho,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    have hy := Aux.M6PartA.subBad (get st) e n h
    simp only [MONAD,Marray_sub,list_result,hy]
    exact ⟨trivial,hn⟩

/- HOL4: !vname loc EXC_TYPE H get_arr e rexp env n nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   Eval env nexp (NUM n) ==>
   Eval env rexp (EXC_TYPE e) ==>
   EvalM ro env st (Handle (App Aw8sub [App Opderef [Var (Short vname)]; nexp])
              [(Pcon (SOME (Short(«Subscript»))) [], Raise rexp)])
   ((MONAD WORD EXC_TYPE) (Marray_sub get_arr e n))
   ((λrefs. RW8ARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_RB_Marray_sub_handle (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List word8) e rexp (env : sem_env v) n nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        Eval env nexp (NUM n) →
        Eval env rexp (EXC_TYPE e) →
        EvalM ro env st
          (Handle (App Aw8sub [App Opderef [Var (Short vname)], nexp]) [(Pcon (some (Short (mlit "Subscript"))) [],Raise rexp)])
          (MONAD (WORD (α := Fin 8)) EXC_TYPE (Marray_sub get_arr e n)) ((fun refs => STAR (RW8ARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get e rexp env n ne hv hc hnum hr s hs
  have h := EvalM_RB_Marray_sub_subscript ro st p name loc (fun z w => z = e ∧ w = sub_exn_v) H get e env n ne ⟨rfl,rfl⟩ hv hc hnum s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := h
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    refine ⟨t,Rval [w],u,k,?_,?_,hf⟩
    · rw [evaluate.eq_5,Aux.M6PartA.fix he]
    · simpa [MONAD,heq] using hm
  · rename_i y z w heq
    obtain ⟨hu,rfl,rfl⟩ := hm
    obtain ⟨v,j,po,i,hg,hv'⟩ := Aux.M6PartA.runPure hr t
    obtain ⟨l,hl⟩ := Aux.M6PartA.catchSub hc he hg
    refine ⟨_,_,u,l,hl,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf (Aux.M6PartA.frame _ _ _ _ _ _)⟩
    simp [MONAD,heq,hu,hv']
  · contradiction

/- HOL4: !vname loc EXC_TYPE H get_arr set_arr e env n x xexp nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   EXC_TYPE e ^Conv_Subscript ==>
   (!refs x. get_arr (set_arr x refs) = x) ==>
   (!refs x. H (set_arr x refs) = H refs) ==>
   Eval env nexp (NUM n) ==>
   Eval env xexp (WORD x) ==>
   EvalM ro env st (App Aw8update [App Opderef [Var (Short vname)]; nexp; xexp])
   ((MONAD UNIT_TYPE EXC_TYPE) (Marray_update get_arr set_arr e n x))
   ((λrefs. RW8ARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_RB_Marray_update_subscript (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List word8) (set_arr : List word8 → σ → σ) e (env : sem_env v) n x xexp nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        EXC_TYPE e sub_exn_v →
        (∀ refs x, get_arr (set_arr x refs) = x) →
        (∀ refs x, H (set_arr x refs) = H refs) →
        Eval env nexp (NUM n) →
        Eval env xexp ((WORD (α := Fin 8)) x) →
        EvalM ro env st (App Aw8update [App Opderef [Var (Short vname)], nexp, xexp])
          (MONAD UNIT_TYPE EXC_TYPE (Marray_update get_arr set_arr e n x)) ((fun refs => STAR (RW8ARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get set e env n val xe ne hv hc hn hget hH hnum hxval s hs
  obtain ⟨yv,j₁,po₁,k₁,he₁,hyv⟩ := Aux.M6PartA.runPure hxval s
  rw [WORD8_EQ] at hyv
  subst yv
  obtain ⟨m,j₂,po,k,he,hm⟩ := Aux.M6PartA.runPure hnum {s with refs := s.refs ++ j₁,ptr_eq_oracle := po₁}
  dsimp only at he
  rw [List.append_assoc] at he
  let j := j₁ ++ j₂
  change m = Litv (IntLit (int_of_num n)) at hm
  subst m
  let t := {s with refs := s.refs ++ j, ptr_eq_oracle := po}
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  have hsKeep := hs
  obtain ⟨a',b',hab',⟨x,hx⟩,hb'⟩ := hs
  have ht : STAR (STAR (REF loc x) (W8ARRAY x (get st))) (STAR (H st) GC) (st2heap p s) := ⟨a',b',hab',hx,hb'⟩
  rw [Aux.M6PartA.assoc] at ht
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ ht
  have hRef := ht
  have hd := do_app_Opderef_REF p s l (fun _ : Unit => _) () _ ht j
  have h1 := Aux.M6PartA.unary (Aux.M6PartA.evVar (env := env) (n := name) hv t) hd (by simp)
  rw [STAR_ROTATE] at ht
  obtain ⟨q,rfl⟩ := W8ARRAY_EXISTS_LOC _ _ _ _ ht
  obtain ⟨hlq,hlookup⟩ := Aux.M6PartA.wlookup _ _ _ _ _ ht
  have hg := Aux.M6PartA.Aw8updateResult (s := t) n val (hlookup j)
  have hlen : LENGTH (get st) = LENGTH (get st) := rfl
  by_cases h : n < LENGTH (get st)
  · rw [if_pos h, Aux.M6PartA.luAppend _ _ hlq] at hg
    obtain ⟨i,hi⟩ := Aux.M6PartA.ternary he₁ he h1 hg (by simp)
    refine ⟨_,_,set (LUPDATE val n (get st)) st,_,hi,?_,?_⟩
    · simp [MONAD,Marray_update,Aux.M6PartA.update,hlen,h,list_result,UNIT_TYPE,UNIT_v]
    refine ⟨fun _ => ⟨_,_,rfl⟩,rfl,rfl,?_⟩
    dsimp only
    rw [hget,hH]
    intro F hF
    rw [Aux.M6PartA.assoc] at hF
    have hu := RW8ARRAY_update_st2heap l _ p s _ q ⟨hF,store_lookup_REF_st2heap _ _ _ _ _ hRef⟩ (LUPDATE val n (get st)) j
    rwa [← Aux.M6PartA.assoc] at hu
  · rw [if_neg h] at hg
    obtain ⟨i,hi⟩ := Aux.M6PartA.ternary he₁ he h1 hg (by simp)
    refine ⟨_,_,st,_,hi,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    simp [MONAD,Marray_update,Aux.M6PartA.update,hlen,h,list_result,hn]

/- HOL4: !vname loc EXC_TYPE H get_arr set_arr e rexp env n x xexp nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   (!refs x. get_arr (set_arr x refs) = x) ==>
   (!refs x. H (set_arr x refs) = H refs) ==>
   Eval env nexp (NUM n) ==>
   Eval env rexp (EXC_TYPE e) ==>
   Eval env xexp (WORD x) ==>
   EvalM ro env st (Handle (App Aw8update [App Opderef [Var (Short vname)]; nexp; xexp])
              [(Pcon (SOME (Short(«Subscript»))) [], Raise rexp)])
   ((MONAD UNIT_TYPE EXC_TYPE) (Marray_update get_arr set_arr e n x))
   ((λrefs. RW8ARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_RB_Marray_update_handle (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List word8) (set_arr : List word8 → σ → σ) e rexp (env : sem_env v) n x xexp nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        (∀ refs x, get_arr (set_arr x refs) = x) →
        (∀ refs x, H (set_arr x refs) = H refs) →
        Eval env nexp (NUM n) →
        Eval env rexp (EXC_TYPE e) →
        Eval env xexp ((WORD (α := Fin 8)) x) →
        EvalM ro env st
          (Handle (App Aw8update [App Opderef [Var (Short vname)], nexp, xexp])
             [(Pcon (some (Short (mlit "Subscript"))) [],Raise rexp)])
          (MONAD UNIT_TYPE EXC_TYPE (Marray_update get_arr set_arr e n x)) ((fun refs => STAR (RW8ARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get set e rexp env n val xe ne hv hc hget hH hnum hr hxval s hs
  have h := EvalM_RB_Marray_update_subscript ro st p name loc (fun z w => z = e ∧ w = sub_exn_v) H get set e env n val xe ne hv hc ⟨rfl,rfl⟩ hget hH hnum hxval s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := h
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    refine ⟨t,Rval [w],u,k,?_,?_,hf⟩
    · rw [evaluate.eq_5,Aux.M6PartA.fix he]
    · simpa [MONAD,heq] using hm
  · rename_i y z w heq
    obtain ⟨hu,rfl,rfl⟩ := hm
    obtain ⟨v,j,po,i,hg,hv'⟩ := Aux.M6PartA.runPure hr t
    obtain ⟨l,hl⟩ := Aux.M6PartA.catchSub hc he hg
    refine ⟨_,_,u,l,hl,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf (Aux.M6PartA.frame _ _ _ _ _ _)⟩
    simp [MONAD,heq,hu,hv']
  · contradiction

/- HOL4: !vname loc EXC_TYPE H get_arr set_arr n x env nexp xexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   (!refs x. get_arr (set_arr x refs) = x) ==>
   (!refs x. H (set_arr x refs) = H refs) ==>
   Eval env nexp (NUM n) ==>
   Eval env xexp (WORD x) ==>
   EvalM ro env st (App Opassign [Var (Short vname); App Aw8alloc [nexp; xexp]])
   ((MONAD UNIT_TYPE EXC_TYPE) (Marray_alloc set_arr n x))
   ((λrefs. RW8ARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_RB_Marray_alloc (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List word8) (set_arr : List word8 → σ → σ) n x (env : sem_env v) nexp xexp,
        nsLookup env.v (Short vname) = some loc →
        (∀ refs x, get_arr (set_arr x refs) = x) →
        (∀ refs x, H (set_arr x refs) = H refs) →
        Eval env nexp (NUM n) →
        Eval env xexp ((WORD (α := Fin 8)) x) →
        EvalM ro env st (App Opassign [Var (Short vname), App Aw8alloc [nexp, xexp]])
          (MONAD UNIT_TYPE EXC_TYPE (Marray_alloc set_arr n x)) ((fun refs => STAR (RW8ARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get set n x env ne xe hv hget hH hn hx s hs
  rw [show WORD (α := Fin 8) x = (fun z => z = Litv (Word8 x)) from funext fun z => propext (WORD8_EQ _ _)] at hx
  obtain ⟨j,po,k,he⟩ := Aux.M6PartA.allocByte s env n ne xe x hn hx
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  have init := hs
  obtain ⟨a',b',hab',⟨z,hz⟩,hb'⟩ := hs
  have ht : STAR (STAR (REF loc z) (W8ARRAY z (get st))) (STAR (H st) GC) (st2heap p s) := ⟨a',b',hab',hz,hb'⟩
  rw [Aux.M6PartA.assoc] at ht
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ ht
  have hlq := store2heap_IN_LENGTH _ _ _ (st2heap_REF_MEM _ _ _ _ _ ht)
  let t := {s with refs := s.refs ++ j ++ [W8array (REPLICATE n x)],ptr_eq_oracle := po}
  have hlookup := store_lookup_REF_st2heap_junk _ _ _ _ (j ++ [W8array (REPLICATE n x)]) _ ht
  rw [← List.append_assoc] at hlookup
  have hd := Aux.M6PartA.assignResult (s := t) (Loc True (LENGTH (s.refs ++ j))) hlookup
  have ho := Aux.M6PartA.binary he (Aux.M6PartA.evVar (n := name) (env := env) hv _) hd (by simp)
  refine ⟨_,_,set (REPLICATE n x) st,_,ho,⟨by
    have hrepl (l : Nat) (y : word8) : List.replicate l y = REPLICATE l y := by
      induction l <;> simp_all only [List.replicate_zero,List.replicate_succ,REPLICATE]
    rw [hrepl],rfl⟩,?_⟩
  refine ⟨fun _ => ⟨_,_,rfl⟩,rfl,rfl,?_⟩
  dsimp only [t]
  rw [hget,hH,List.append_assoc,Aux.M6PartA.luAppend _ _ hlq,← List.append_assoc]
  intro F hF
  rw [Aux.M6PartA.assoc] at hF
  have hu := RW8ARRAY_alloc_st2heap _ _ _ _ _ hF j (REPLICATE n x)
  rwa [← Aux.M6PartA.assoc] at hu

/- HOL4: (BITARRAY rv bs * H) h <=>
  ?ws. (W8ARRAY rv ws * H) h /\ bs = bytes_to_bits ws -/
theorem BITARRAY_STAR (rv : v) (bs : List Prop) (H : hprop) (h : heap) :
    STAR (BITARRAY rv bs) H h ↔
      ∃ ws, STAR (W8ARRAY rv ws) H h ∧ bs = bytes_to_bits ws := by
  exact Aux.M6PartA.bytes (W8ARRAY rv) bs H h

/- HOL4: (RBITARRAY rv bs * H) h <=>
  ?ws. (RW8ARRAY rv ws * H) h /\ bs = bytes_to_bits ws -/
theorem RBITARRAY_STAR (rv : v) (bs : List Prop) (H : hprop) (h : heap) :
    STAR (RBITARRAY rv bs) H h ↔
      ∃ ws, STAR (RW8ARRAY rv ws) H h ∧ bs = bytes_to_bits ws := by
  exact Aux.M6PartA.bytes (RW8ARRAY rv) bs H h

/- HOL4: BOOL b v <=> v = Boolv b -/
theorem BOOL_EQ (b : Prop) (v : v) :
    BOOL b v ↔ v = Boolv b := by
  rfl

/- HOL4: (&n < 8 * &LENGTH ws <=> n < 8 * LENGTH ws) /\
  (0 <= &n) /\ Num (&n) = n -/
theorem Num_8_LENGTH (n : Nat) (ws : List α) :
    (int_of_num n < 8 * int_of_num (LENGTH ws) ↔ n < 8 * LENGTH ws) ∧
      0 ≤ int_of_num n ∧ Num (int_of_num n) = n := by
  have h := ABS_NUM_EQ n
  unfold ABS int_of_num at *
  rw [if_neg (by omega)] at h
  omega

/- HOL4: !vname loc EXC_TYPE H get_arr env.
    nsLookup env.v (Short vname) = SOME loc ==>
    EvalM ro env st
      (App (Arith Mul IntT) [Lit (IntLit 8); App Aw8length [Var (Short vname)]])
    ((MONAD NUM EXC_TYPE) (Marray_length get_arr))
    ((λrefs. BITARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_BITS_Marray_length (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List Prop) (env : sem_env v),
        nsLookup env.v (Short vname) = some loc →
        EvalM ro (env : sem_env v) st (App (Arith Mul IntT) [Lit (IntLit 8), App Aw8length [Var (Short vname)]])
          (MONAD NUM EXC_TYPE (Marray_length get_arr)) ((fun refs => STAR (BITARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get env hv s hs
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨ws,hs,hl⟩ := (BITARRAY_STAR _ _ _ _).mp hs
  have h1 := Aux.M6PartA.evVar (env := env) (n := name) hv s
  have h2 := Aux.M6PartA.unary h1 (do_app_Aw8length_W8ARRAY _ _ _ _ _ hs) (by simp)
  have h3 := Aux.M6PartA.binary h2 (evaluate.eq_3 _ _ (IntLit 8)) (o := Arith Mul IntT)
    (r := Rval (NUM_v (get st).length)) (rs := s.refs) (by
      rw [hl]; change _ = some ((s.refs,s.ffi),Rval (NUM_v (LENGTH (bytes_to_bits ws)))); rw [LENGTH_bytes_to_bits]; simp [NUM_v,int_of_num]
      let vs := [Litv (IntLit 8), Litv (IntLit ↑(LENGTH ws))]
      change (if EVERY (check_type IntT) vs then
          match do_arith Mul IntT vs with
          | some (Sum.inr res) => some ((s.refs,s.ffi), Rval res)
          | some (Sum.inl exn) => some ((s.refs,s.ffi), Rerr (Rraise exn))
          | none => none
        else none) = _
      simp [vs, EVERY, check_type,do_arith,the_Litv_IntLit]) (by simp)
  refine ⟨s,_,st,s.clock,h3,?_,REFS_PRED_FRAME_same _ _ _ _⟩
  exact ⟨rfl,rfl⟩

/- HOL4: (W8ARRAY rv v * H) (st2heap (p:'ffi ffi_proj) s) ==>
  !junk. do_app (s.refs ++ junk, s.ffi) Aw8subBit [rv; Litv (IntLit (&n))] =
    if n < 8 * LENGTH v then
      SOME ((s.refs ++ junk, s.ffi),
            Rval (Boolv (EL n (bytes_to_bits v))))
    else SOME ((s.refs ++ junk, s.ffi), Rerr (Rraise ^Conv_Subscript)) -/
theorem do_app_Aw8subBit_W8ARRAY (p : ffi_proj φ) (s : state φ) (H : hprop) (n : Nat) (rv : v) (v : List word8) :
    STAR (W8ARRAY rv v) H (st2heap p s) →
      ∀ junk, do_app (s.refs ++ junk, s.ffi) Aw8subBit [rv, Litv (IntLit (int_of_num n))] =
        if n < 8 * LENGTH v then
          some ((s.refs ++ junk, s.ffi), Rval (Boolv (EL n (bytes_to_bits v))))
        else some ((s.refs ++ junk, s.ffi), Rerr (Rraise sub_exn_v)) := by
  intro h j
  obtain ⟨l,rfl⟩ := W8ARRAY_EXISTS_LOC _ _ _ _ h
  have he := (store_lookup_W8ARRAY_st2heap _ _ _ _ _ h).2 j
  change (match store_lookup l (s.refs ++ j) with
    | some (W8array vs) =>
      if 0 ≤ int_of_num n ∧ int_of_num n < 8 * int_of_num (LENGTH vs) then
        some ((s.refs ++ j,s.ffi),Rval (Boolv (fcp_index (EL (Num (int_of_num n) / 8) vs) (Num (int_of_num n) % 8))))
      else some ((s.refs ++ j,s.ffi), Rerr (Rraise sub_exn_v))
    | _ => none) = _
  rw [he]
  obtain ⟨ha,hb,hc⟩ := Num_8_LENGTH n v
  by_cases hn : n < 8 * LENGTH v
  · simp [ha,hb,hc,hn,EL_bytes_to_bits _ _ hn]
  · simp [ha,hb,hn]

/- HOL4: !vname loc EXC_TYPE H get_arr e env n nexp.
   EXC_TYPE e ^Conv_Subscript ==>
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   Eval env nexp (NUM n) ==>
   EvalM ro env st (App Aw8subBit [Var (Short vname); nexp])
   ((MONAD BOOL EXC_TYPE) (Marray_sub get_arr e n))
   ((λrefs. BITARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_BITS_Marray_sub_subscript (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List Prop) e (env : sem_env v) n nexp,
        EXC_TYPE e sub_exn_v →
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        Eval env nexp (NUM n) →
        EvalM ro env st (App Aw8subBit [Var (Short vname), nexp]) (MONAD BOOL EXC_TYPE (Marray_sub get_arr e n))
          ((fun refs => STAR (BITARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get e env n ne hn hv hc hnum s hs
  obtain ⟨m,j,po,k,he,hm⟩ := Aux.M6PartA.runPure hnum s
  change m = Litv (IntLit (int_of_num n)) at hm
  subst m
  let t := {s with refs := s.refs ++ j, ptr_eq_oracle := po}
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨ws,hs,hl⟩ := (BITARRAY_STAR _ _ _ _).mp hs
  have h1 := Aux.M6PartA.evVar (env := env) (n := name) hv t
  have hg := do_app_Aw8subBit_W8ARRAY p s _ n _ _ hs j
  have hlen : LENGTH (get st) = 8 * LENGTH ws := by rw [hl,LENGTH_bytes_to_bits]
  by_cases h : n < 8 * LENGTH ws
  · rw [if_pos h] at hg
    have ho := Aux.M6PartA.binary he h1 hg (by simp)
    refine ⟨_,_,_,_,ho,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    rw [← LENGTH_bytes_to_bits] at h
    obtain ⟨y,hy,hy'⟩ := Aux.M6PartA.subOk (Aux.M6PartA.selfRel (bytes_to_bits ws)) e n h
    simp only [MONAD,Marray_sub,list_result,hl,hy]
    exact ⟨trivial,(BOOL_EQ _ _).mpr (by rw [hy'])⟩
  · rw [if_neg h] at hg
    have ho := Aux.M6PartA.binary he h1 hg (by simp)
    refine ⟨_,_,_,_,ho,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    have hy := Aux.M6PartA.subBad (get st) e n (by rwa [hlen])
    simp only [MONAD,Marray_sub,list_result,hy]
    exact ⟨trivial,hn⟩

/- HOL4: !vname loc EXC_TYPE H get_arr e rexp env n nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   Eval env nexp (NUM n) ==>
   Eval env rexp (EXC_TYPE e) ==>
   EvalM ro env st (Handle (App Aw8subBit [Var (Short vname); nexp])
              [(Pcon (SOME (Short(«Subscript»))) [], Raise rexp)])
   ((MONAD BOOL EXC_TYPE) (Marray_sub get_arr e n))
   ((λrefs. BITARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_BITS_Marray_sub_handle (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List Prop) e rexp (env : sem_env v) n nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        Eval env nexp (NUM n) →
        Eval env rexp (EXC_TYPE e) →
        EvalM ro env st (Handle (App Aw8subBit [Var (Short vname), nexp]) [(Pcon (some (Short (mlit "Subscript"))) [],Raise rexp)])
          (MONAD BOOL EXC_TYPE (Marray_sub get_arr e n)) ((fun refs => STAR (BITARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get e rexp env n ne hv hc hnum hr s hs
  have h := EvalM_BITS_Marray_sub_subscript ro st p name loc (fun z w => z = e ∧ w = sub_exn_v) H get e env n ne ⟨rfl,rfl⟩ hv hc hnum s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := h
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    refine ⟨t,Rval [w],u,k,?_,?_,hf⟩
    · rw [evaluate.eq_5,Aux.M6PartA.fix he]
    · simpa [MONAD,heq] using hm
  · rename_i y z w heq
    obtain ⟨hu,rfl,rfl⟩ := hm
    obtain ⟨v,j,po,i,hg,hv'⟩ := Aux.M6PartA.runPure hr t
    obtain ⟨l,hl⟩ := Aux.M6PartA.catchSub hc he hg
    refine ⟨_,_,u,l,hl,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf (Aux.M6PartA.frame _ _ _ _ _ _)⟩
    simp [MONAD,heq,hu,hv']
  · contradiction

/- HOL4: (W8ARRAY (Loc T l) ws * H0) (st2heap p s) ==>
  (!F. (W8ARRAY (Loc T l) ws * H1 * F) (st2heap p s) ==>
       (W8ARRAY (Loc T l) ws' * H2 * F * GC) (st2heap p s')) ==>
  (!F. (BITARRAY (Loc T l) (bytes_to_bits ws) * H1 * F) (st2heap p s) ==>
       (BITARRAY (Loc T l) (bytes_to_bits ws') * H2 * F * GC) (st2heap p s')) -/
theorem BITARRAY_UPDATE_FRAME (l : Nat) (ws ws' : List word8) (H0 H1 H2 : hprop)
    (p : ffi_proj φ) (s s' : state φ) :
    STAR (W8ARRAY (Loc True l) ws) H0 (st2heap p s) →
      (∀ F, STAR (STAR (W8ARRAY (Loc True l) ws) H1) F (st2heap p s) →
        STAR (STAR (STAR (W8ARRAY (Loc True l) ws') H2) F) GC (st2heap p s')) →
      (∀ F, STAR (STAR (BITARRAY (Loc True l) (bytes_to_bits ws)) H1) F (st2heap p s) →
        STAR (STAR (STAR (BITARRAY (Loc True l) (bytes_to_bits ws')) H2) F) GC (st2heap p s')) := by
  intro h step F hf
  rw [Aux.M6PartA.assoc, BITARRAY_STAR] at hf
  obtain ⟨bs,hb,_⟩ := hf
  rw [Aux.M6PartA.wcell] at h hb
  have e := UNIQUE_CELLS p s _ _ _ _ _ ⟨h,hb⟩
  cases e
  rw [← Aux.M6PartA.wcell, ← Aux.M6PartA.assoc] at hb
  have out := step F hb
  simp only [Aux.M6PartA.assoc] at out ⊢
  exact (BITARRAY_STAR _ _ _ _).mpr ⟨_,out,rfl⟩

/- HOL4: !vname loc EXC_TYPE H get_arr set_arr e env n x xexp nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   EXC_TYPE e ^Conv_Subscript ==>
   (!refs x. get_arr (set_arr x refs) = x) ==>
   (!refs x. H (set_arr x refs) = H refs) ==>
   Eval env nexp (NUM n) ==>
   Eval env xexp (BOOL x) ==>
   EvalM ro env st (App Aw8updateBit [Var (Short vname); nexp; xexp])
   ((MONAD UNIT_TYPE EXC_TYPE) (Marray_update get_arr set_arr e n x))
   ((λrefs. BITARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_BITS_Marray_update_subscript (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List Prop) (set_arr : List Prop → σ → σ) e (env : sem_env v) n x xexp nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        EXC_TYPE e sub_exn_v →
        (∀ refs x, get_arr (set_arr x refs) = x) →
        (∀ refs x, H (set_arr x refs) = H refs) →
        Eval env nexp (NUM n) →
        Eval env xexp (BOOL x) →
        EvalM ro env st (App Aw8updateBit [Var (Short vname), nexp, xexp])
          (MONAD UNIT_TYPE EXC_TYPE (Marray_update get_arr set_arr e n x)) ((fun refs => STAR (BITARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get set e env n val xe ne hv hc hn hget hH hnum hxval s hs
  obtain ⟨yv,j₁,po₁,k₁,he₁,hyv⟩ := Aux.M6PartA.runPure hxval s
  rw [BOOL_EQ] at hyv
  subst yv
  obtain ⟨m,j₂,po,k,he,hm⟩ := Aux.M6PartA.runPure hnum {s with refs := s.refs ++ j₁,ptr_eq_oracle := po₁}
  dsimp only at he
  rw [List.append_assoc] at he
  let j := j₁ ++ j₂
  change m = Litv (IntLit (int_of_num n)) at hm
  subst m
  let t := {s with refs := s.refs ++ j, ptr_eq_oracle := po}
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨ws,hs,hl⟩ := (BITARRAY_STAR _ _ _ _).mp hs
  have h1 := Aux.M6PartA.evVar (env := env) (n := name) hv t
  obtain ⟨q,rfl⟩ := W8ARRAY_EXISTS_LOC _ _ _ _ hs
  obtain ⟨hlq,hlookup⟩ := Aux.M6PartA.wlookup _ _ _ _ _ hs
  have hg := Aux.M6PartA.Aw8updateBitResult (s := t) n val (hlookup j)
  have hlen : LENGTH (get st) = 8 * LENGTH ws := by rw [hl,LENGTH_bytes_to_bits]
  by_cases h : n < 8 * LENGTH ws
  · rw [if_pos h, Aux.M6PartA.luAppend _ _ hlq] at hg
    obtain ⟨i,hi⟩ := Aux.M6PartA.ternary he₁ he h1 hg (by simp)
    refine ⟨_,_,set (LUPDATE val n (get st)) st,_,hi,?_,?_⟩
    · simp [MONAD,Marray_update,Aux.M6PartA.update,hlen,h,list_result,UNIT_TYPE,UNIT_v]
    refine ⟨fun _ => ⟨_,_,rfl⟩,rfl,rfl,?_⟩
    dsimp only
    rw [hget,hH]
    rw [hl,LUPDATE_bytes_to_bits _ _ _ h]
    apply BITARRAY_UPDATE_FRAME _ _ _ _ _ _ p s _ hs
    intro F hF
    rw [Aux.M6PartA.assoc] at hF
    have hu := STATE_UPDATE_HPROP_W8ARRAY q _ p s _ (LUPDATE (FCP_UPDATE (n % 8) val (EL (n / 8) ws)) (n / 8) ws) hF
    rw [← Aux.M6PartA.assoc] at hu
    exact STATE_APPEND_JUNK _ p s _ j hu
  · rw [if_neg h] at hg
    obtain ⟨i,hi⟩ := Aux.M6PartA.ternary he₁ he h1 hg (by simp)
    refine ⟨_,_,st,_,hi,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    simp [MONAD,Marray_update,Aux.M6PartA.update,hlen,h,list_result,hn]

/- HOL4: !vname loc EXC_TYPE H get_arr set_arr e rexp env n x xexp nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   (!refs x. get_arr (set_arr x refs) = x) ==>
   (!refs x. H (set_arr x refs) = H refs) ==>
   Eval env nexp (NUM n) ==>
   Eval env rexp (EXC_TYPE e) ==>
   Eval env xexp (BOOL x) ==>
   EvalM ro env st (Handle (App Aw8updateBit [Var (Short vname); nexp; xexp])
              [(Pcon (SOME (Short(«Subscript»))) [], Raise rexp)])
   ((MONAD UNIT_TYPE EXC_TYPE) (Marray_update get_arr set_arr e n x))
   ((λrefs. BITARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_BITS_Marray_update_handle (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List Prop) (set_arr : List Prop → σ → σ) e rexp (env : sem_env v) n x xexp nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        (∀ refs x, get_arr (set_arr x refs) = x) →
        (∀ refs x, H (set_arr x refs) = H refs) →
        Eval env nexp (NUM n) →
        Eval env rexp (EXC_TYPE e) →
        Eval env xexp (BOOL x) →
        EvalM ro env st
          (Handle (App Aw8updateBit [Var (Short vname), nexp, xexp]) [(Pcon (some (Short (mlit "Subscript"))) [],Raise rexp)])
          (MONAD UNIT_TYPE EXC_TYPE (Marray_update get_arr set_arr e n x)) ((fun refs => STAR (BITARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get set e rexp env n val xe ne hv hc hget hH hnum hr hxval s hs
  have h := EvalM_BITS_Marray_update_subscript ro st p name loc (fun z w => z = e ∧ w = sub_exn_v) H get set e env n val xe ne hv hc ⟨rfl,rfl⟩ hget hH hnum hxval s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := h
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    refine ⟨t,Rval [w],u,k,?_,?_,hf⟩
    · rw [evaluate.eq_5,Aux.M6PartA.fix he]
    · simpa [MONAD,heq] using hm
  · rename_i y z w heq
    obtain ⟨hu,rfl,rfl⟩ := hm
    obtain ⟨v,j,po,i,hg,hv'⟩ := Aux.M6PartA.runPure hr t
    obtain ⟨l,hl⟩ := Aux.M6PartA.catchSub hc he hg
    refine ⟨_,_,u,l,hl,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf (Aux.M6PartA.frame _ _ _ _ _ _)⟩
    simp [MONAD,heq,hu,hv']
  · contradiction

/- HOL4: (RW8ARRAY (Loc T l) ws * H0) (st2heap p s) ==>
  (!F. (RW8ARRAY (Loc T l) ws * H1 * F) (st2heap p s) ==>
       (RW8ARRAY (Loc T l) ws' * H2 * F * GC) (st2heap p s')) ==>
  (!F. (RBITARRAY (Loc T l) (bytes_to_bits ws) * H1 * F) (st2heap p s) ==>
       (RBITARRAY (Loc T l) (bytes_to_bits ws') * H2 * F * GC) (st2heap p s')) -/
theorem RBITARRAY_FRAME (l : Nat) (ws ws' : List word8) (H0 H1 H2 : hprop)
    (p : ffi_proj φ) (s s' : state φ) :
    STAR (RW8ARRAY (Loc True l) ws) H0 (st2heap p s) →
      (∀ F, STAR (STAR (RW8ARRAY (Loc True l) ws) H1) F (st2heap p s) →
        STAR (STAR (STAR (RW8ARRAY (Loc True l) ws') H2) F) GC (st2heap p s')) →
      (∀ F, STAR (STAR (RBITARRAY (Loc True l) (bytes_to_bits ws)) H1) F (st2heap p s) →
        STAR (STAR (STAR (RBITARRAY (Loc True l) (bytes_to_bits ws')) H2) F) GC (st2heap p s')) := by
  intro h step F hf
  rw [Aux.M6PartA.assoc, RBITARRAY_STAR] at hf
  obtain ⟨bs,hb,_⟩ := hf
  have he : bs = ws := by
    obtain ⟨_,_,e1,_,_,ha⟩ := RW8ARRAY_st2heap _ _ _ _ _ h
    obtain ⟨_,_,e2,_,_,hc⟩ := RW8ARRAY_st2heap _ _ _ _ _ hb
    specialize ha []
    specialize hc []
    grind
  subst bs
  rw [← Aux.M6PartA.assoc] at hb
  have out := step F hb
  simp only [Aux.M6PartA.assoc] at out ⊢
  exact (RBITARRAY_STAR _ _ _ _).mpr ⟨_,out,rfl⟩

/- HOL4: !vname loc EXC_TYPE H get_arr env.
    nsLookup env.v (Short vname) = SOME loc ==>
    EvalM ro env st
      (App (Arith Mul IntT)
         [Lit (IntLit 8); App Aw8length [App Opderef [Var (Short vname)]]])
    ((MONAD NUM EXC_TYPE) (Marray_length get_arr))
    ((λrefs. RBITARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_RBITS_Marray_length (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List Prop) (env : sem_env v),
        nsLookup env.v (Short vname) = some loc →
        EvalM ro (env : sem_env v) st (App (Arith Mul IntT) [Lit (IntLit 8), App Aw8length [App Opderef [Var (Short vname)]]])
          (MONAD NUM EXC_TYPE (Marray_length get_arr)) ((fun refs => STAR (RBITARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get env hv s hs
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨ws,hs,hl⟩ := (RBITARRAY_STAR _ _ _ _).mp hs
  obtain ⟨a',b',hab',⟨x,hx⟩,hb'⟩ := hs
  have ht : STAR (STAR (REF loc x) (W8ARRAY x ws)) (STAR (H st) GC) (st2heap p s) := ⟨a',b',hab',hx,hb'⟩
  rw [Aux.M6PartA.assoc] at ht
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ ht
  have hd := do_app_Opderef_REF p s l (fun _ : Unit => _) () _ ht []
  rw [List.append_nil] at hd
  have h1 := Aux.M6PartA.unary (Aux.M6PartA.evVar (env := env) (n := name) hv s) hd (by simp)
  rw [STAR_ROTATE] at ht
  have h2 := Aux.M6PartA.unary h1 (do_app_Aw8length_W8ARRAY _ _ _ _ _ ht) (by simp)
  have h3 := Aux.M6PartA.binary h2 (evaluate.eq_3 _ _ (IntLit 8)) (o := Arith Mul IntT)
    (r := Rval (NUM_v (get st).length)) (rs := s.refs) (by
      rw [hl]; change _ = some ((s.refs,s.ffi),Rval (NUM_v (LENGTH (bytes_to_bits ws)))); rw [LENGTH_bytes_to_bits]; simp [NUM_v,int_of_num]
      let vs := [Litv (IntLit 8), Litv (IntLit ↑(LENGTH ws))]
      change (if EVERY (check_type IntT) vs then
          match do_arith Mul IntT vs with
          | some (Sum.inr res) => some ((s.refs,s.ffi), Rval res)
          | some (Sum.inl exn) => some ((s.refs,s.ffi), Rerr (Rraise exn))
          | none => none
        else none) = _
      simp [vs, EVERY, check_type,do_arith,the_Litv_IntLit]) (by simp)
  refine ⟨s,_,st,s.clock,h3,?_,REFS_PRED_FRAME_same _ _ _ _⟩
  exact ⟨rfl,rfl⟩

/- HOL4: !vname loc EXC_TYPE H get_arr e env n nexp.
   EXC_TYPE e ^Conv_Subscript ==>
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   Eval env nexp (NUM n) ==>
   EvalM ro env st (App Aw8subBit [App Opderef [Var (Short vname)]; nexp])
   ((MONAD BOOL EXC_TYPE) (Marray_sub get_arr e n))
   ((λrefs. RBITARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_RBITS_Marray_sub_subscript (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List Prop) e (env : sem_env v) n nexp,
        EXC_TYPE e sub_exn_v →
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        Eval env nexp (NUM n) →
        EvalM ro env st (App Aw8subBit [App Opderef [Var (Short vname)], nexp])
          (MONAD BOOL EXC_TYPE (Marray_sub get_arr e n)) ((fun refs => STAR (RBITARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get e env n ne hn hv hc hnum s hs
  obtain ⟨m,j,po,k,he,hm⟩ := Aux.M6PartA.runPure hnum s
  change m = Litv (IntLit (int_of_num n)) at hm
  subst m
  let t := {s with refs := s.refs ++ j, ptr_eq_oracle := po}
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨ws,hs,hl⟩ := (RBITARRAY_STAR _ _ _ _).mp hs
  obtain ⟨a',b',hab',⟨x,hx⟩,hb'⟩ := hs
  have ht : STAR (STAR (REF loc x) (W8ARRAY x ws)) (STAR (H st) GC) (st2heap p s) := ⟨a',b',hab',hx,hb'⟩
  rw [Aux.M6PartA.assoc] at ht
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ ht
  have hd := do_app_Opderef_REF p s l (fun _ : Unit => _) () _ ht j
  have h1 := Aux.M6PartA.unary (Aux.M6PartA.evVar (env := env) (n := name) hv t) hd (by simp)
  rw [STAR_ROTATE] at ht
  have hg := do_app_Aw8subBit_W8ARRAY p s _ n _ _ ht j
  have hlen : LENGTH (get st) = 8 * LENGTH ws := by rw [hl,LENGTH_bytes_to_bits]
  by_cases h : n < 8 * LENGTH ws
  · rw [if_pos h] at hg
    have ho := Aux.M6PartA.binary he h1 hg (by simp)
    refine ⟨_,_,_,_,ho,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    rw [← LENGTH_bytes_to_bits] at h
    obtain ⟨y,hy,hy'⟩ := Aux.M6PartA.subOk (Aux.M6PartA.selfRel (bytes_to_bits ws)) e n h
    simp only [MONAD,Marray_sub,list_result,hl,hy]
    exact ⟨trivial,(BOOL_EQ _ _).mpr (by rw [hy'])⟩
  · rw [if_neg h] at hg
    have ho := Aux.M6PartA.binary he h1 hg (by simp)
    refine ⟨_,_,_,_,ho,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    have hy := Aux.M6PartA.subBad (get st) e n (by rwa [hlen])
    simp only [MONAD,Marray_sub,list_result,hy]
    exact ⟨trivial,hn⟩

/- HOL4: !vname loc EXC_TYPE H get_arr e rexp env n nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   Eval env nexp (NUM n) ==>
   Eval env rexp (EXC_TYPE e) ==>
   EvalM ro env st (Handle (App Aw8subBit [App Opderef [Var (Short vname)]; nexp])
              [(Pcon (SOME (Short(«Subscript»))) [], Raise rexp)])
   ((MONAD BOOL EXC_TYPE) (Marray_sub get_arr e n))
   ((λrefs. RBITARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_RBITS_Marray_sub_handle (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List Prop) e rexp (env : sem_env v) n nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        Eval env nexp (NUM n) →
        Eval env rexp (EXC_TYPE e) →
        EvalM ro env st
          (Handle (App Aw8subBit [App Opderef [Var (Short vname)], nexp]) [(Pcon (some (Short (mlit "Subscript"))) [],Raise rexp)])
          (MONAD BOOL EXC_TYPE (Marray_sub get_arr e n)) ((fun refs => STAR (RBITARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get e rexp env n ne hv hc hnum hr s hs
  have h := EvalM_RBITS_Marray_sub_subscript ro st p name loc (fun z w => z = e ∧ w = sub_exn_v) H get e env n ne ⟨rfl,rfl⟩ hv hc hnum s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := h
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    refine ⟨t,Rval [w],u,k,?_,?_,hf⟩
    · rw [evaluate.eq_5,Aux.M6PartA.fix he]
    · simpa [MONAD,heq] using hm
  · rename_i y z w heq
    obtain ⟨hu,rfl,rfl⟩ := hm
    obtain ⟨v,j,po,i,hg,hv'⟩ := Aux.M6PartA.runPure hr t
    obtain ⟨l,hl⟩ := Aux.M6PartA.catchSub hc he hg
    refine ⟨_,_,u,l,hl,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf (Aux.M6PartA.frame _ _ _ _ _ _)⟩
    simp [MONAD,heq,hu,hv']
  · contradiction

/- HOL4: !vname loc EXC_TYPE H get_arr set_arr e env n x xexp nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   EXC_TYPE e ^Conv_Subscript ==>
   (!refs x. get_arr (set_arr x refs) = x) ==>
   (!refs x. H (set_arr x refs) = H refs) ==>
   Eval env nexp (NUM n) ==>
   Eval env xexp (BOOL x) ==>
   EvalM ro env st
     (App Aw8updateBit [App Opderef [Var (Short vname)]; nexp; xexp])
   ((MONAD UNIT_TYPE EXC_TYPE) (Marray_update get_arr set_arr e n x))
   ((λrefs. RBITARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_RBITS_Marray_update_subscript (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List Prop) (set_arr : List Prop → σ → σ) e (env : sem_env v) n x xexp nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        EXC_TYPE e sub_exn_v →
        (∀ refs x, get_arr (set_arr x refs) = x) →
        (∀ refs x, H (set_arr x refs) = H refs) →
        Eval env nexp (NUM n) →
        Eval env xexp (BOOL x) →
        EvalM ro env st (App Aw8updateBit [App Opderef [Var (Short vname)], nexp, xexp])
          (MONAD UNIT_TYPE EXC_TYPE (Marray_update get_arr set_arr e n x))
          ((fun refs => STAR (RBITARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get set e env n val xe ne hv hc hn hget hH hnum hxval s hs
  obtain ⟨yv,j₁,po₁,k₁,he₁,hyv⟩ := Aux.M6PartA.runPure hxval s
  rw [BOOL_EQ] at hyv
  subst yv
  obtain ⟨m,j₂,po,k,he,hm⟩ := Aux.M6PartA.runPure hnum {s with refs := s.refs ++ j₁,ptr_eq_oracle := po₁}
  dsimp only at he
  rw [List.append_assoc] at he
  let j := j₁ ++ j₂
  change m = Litv (IntLit (int_of_num n)) at hm
  subst m
  let t := {s with refs := s.refs ++ j, ptr_eq_oracle := po}
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨ws,hs,hl⟩ := (RBITARRAY_STAR _ _ _ _).mp hs
  have hsKeep := hs
  obtain ⟨a',b',hab',⟨x,hx⟩,hb'⟩ := hs
  have ht : STAR (STAR (REF loc x) (W8ARRAY x ws)) (STAR (H st) GC) (st2heap p s) := ⟨a',b',hab',hx,hb'⟩
  rw [Aux.M6PartA.assoc] at ht
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ ht
  have hRef := ht
  have hd := do_app_Opderef_REF p s l (fun _ : Unit => _) () _ ht j
  have h1 := Aux.M6PartA.unary (Aux.M6PartA.evVar (env := env) (n := name) hv t) hd (by simp)
  rw [STAR_ROTATE] at ht
  obtain ⟨q,rfl⟩ := W8ARRAY_EXISTS_LOC _ _ _ _ ht
  obtain ⟨hlq,hlookup⟩ := Aux.M6PartA.wlookup _ _ _ _ _ ht
  have hg := Aux.M6PartA.Aw8updateBitResult (s := t) n val (hlookup j)
  have hlen : LENGTH (get st) = 8 * LENGTH ws := by rw [hl,LENGTH_bytes_to_bits]
  by_cases h : n < 8 * LENGTH ws
  · rw [if_pos h, Aux.M6PartA.luAppend _ _ hlq] at hg
    obtain ⟨i,hi⟩ := Aux.M6PartA.ternary he₁ he h1 hg (by simp)
    refine ⟨_,_,set (LUPDATE val n (get st)) st,_,hi,?_,?_⟩
    · simp [MONAD,Marray_update,Aux.M6PartA.update,hlen,h,list_result,UNIT_TYPE,UNIT_v]
    refine ⟨fun _ => ⟨_,_,rfl⟩,rfl,rfl,?_⟩
    dsimp only
    rw [hget,hH]
    rw [hl,LUPDATE_bytes_to_bits _ _ _ h]
    apply RBITARRAY_FRAME _ _ _ _ _ _ p s _ hsKeep
    intro F hF
    rw [Aux.M6PartA.assoc] at hF
    have hu := RW8ARRAY_update_st2heap l _ p s _ q ⟨hF,store_lookup_REF_st2heap _ _ _ _ _ hRef⟩ (LUPDATE (FCP_UPDATE (n % 8) val (EL (n / 8) ws)) (n / 8) ws) j
    rwa [← Aux.M6PartA.assoc] at hu
  · rw [if_neg h] at hg
    obtain ⟨i,hi⟩ := Aux.M6PartA.ternary he₁ he h1 hg (by simp)
    refine ⟨_,_,st,_,hi,?_,Aux.M6PartA.frame _ _ _ s j po⟩
    simp [MONAD,Marray_update,Aux.M6PartA.update,hlen,h,list_result,hn]

/- HOL4: !vname loc EXC_TYPE H get_arr set_arr e rexp env n x xexp nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   lookup_cons (Short «Subscript») env = SOME (0,^Stamp_Subscript) ==>
   (!refs x. get_arr (set_arr x refs) = x) ==>
   (!refs x. H (set_arr x refs) = H refs) ==>
   Eval env nexp (NUM n) ==>
   Eval env rexp (EXC_TYPE e) ==>
   Eval env xexp (BOOL x) ==>
   EvalM ro env st
     (Handle (App Aw8updateBit [App Opderef [Var (Short vname)]; nexp; xexp])
              [(Pcon (SOME (Short(«Subscript»))) [], Raise rexp)])
   ((MONAD UNIT_TYPE EXC_TYPE) (Marray_update get_arr set_arr e n x))
   ((λrefs. RBITARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_RBITS_Marray_update_handle (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List Prop) (set_arr : List Prop → σ → σ) e rexp (env : sem_env v) n x xexp nexp,
        nsLookup env.v (Short vname) = some loc →
        lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp) →
        (∀ refs x, get_arr (set_arr x refs) = x) →
        (∀ refs x, H (set_arr x refs) = H refs) →
        Eval env nexp (NUM n) →
        Eval env rexp (EXC_TYPE e) →
        Eval env xexp (BOOL x) →
        EvalM ro env st
          (Handle (App Aw8updateBit [App Opderef [Var (Short vname)], nexp, xexp])
             [(Pcon (some (Short (mlit "Subscript"))) [],Raise rexp)])
          (MONAD UNIT_TYPE EXC_TYPE (Marray_update get_arr set_arr e n x))
          ((fun refs => STAR (RBITARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get set e rexp env n val xe ne hv hc hget hH hnum hr hxval s hs
  have h := EvalM_RBITS_Marray_update_subscript ro st p name loc (fun z w => z = e ∧ w = sub_exn_v) H get set e env n val xe ne hv hc ⟨rfl,rfl⟩ hget hH hnum hxval s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := h
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    refine ⟨t,Rval [w],u,k,?_,?_,hf⟩
    · rw [evaluate.eq_5,Aux.M6PartA.fix he]
    · simpa [MONAD,heq] using hm
  · rename_i y z w heq
    obtain ⟨hu,rfl,rfl⟩ := hm
    obtain ⟨v,j,po,i,hg,hv'⟩ := Aux.M6PartA.runPure hr t
    obtain ⟨l,hl⟩ := Aux.M6PartA.catchSub hc he hg
    refine ⟨_,_,u,l,hl,?_,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf (Aux.M6PartA.frame _ _ _ _ _ _)⟩
    simp [MONAD,heq,hu,hv']
  · contradiction

/- HOL4: !vname loc EXC_TYPE H get_arr set_arr n env nexp.
   nsLookup env.v (Short vname) = SOME loc ==>
   (!refs x. get_arr (set_arr x refs) = x) ==>
   (!refs x. H (set_arr x refs) = H refs) ==>
   Eval env nexp (NUM n) ==>
   EvalM ro env st
     (App Opassign [Var (Short vname); App Aw8alloc [nexp; Lit (Word8 0w)]])
   ((MONAD UNIT_TYPE EXC_TYPE) (Marray_alloc set_arr (8 * n) F))
   ((λrefs. RBITARRAY loc (get_arr refs) * H refs),p:'ffi ffi_proj) -/
theorem EvalM_RBITS_Marray_alloc (ro : Prop) (st : σ) (p : ffi_proj φ) :
    ∀ vname loc (EXC_TYPE : β → v → Prop) (H : σ → hprop)
            (get_arr : σ → List Prop) (set_arr : List Prop → σ → σ) n (env : sem_env v) nexp,
        nsLookup env.v (Short vname) = some loc →
        (∀ refs x, get_arr (set_arr x refs) = x) →
        (∀ refs x, H (set_arr x refs) = H refs) →
        Eval env nexp (NUM n) →
        EvalM ro env st (App Opassign [Var (Short vname), App Aw8alloc [nexp, Lit (Word8 0)]])
          (MONAD UNIT_TYPE EXC_TYPE (Marray_alloc set_arr (8 * n) False)) ((fun refs => STAR (RBITARRAY loc (get_arr refs)) (H refs)),p) := by
  intro name loc E H get set n env ne hv hget hH hn s hs
  let x : word8 := 0
  have hx : ml_translator.Eval env (Lit (Word8 0)) (fun v => v = Litv (Word8 x)) := by
    intro rs o
    exact ⟨_,[],o,⟨rfl,0,0,by rw [List.append_nil];exact evaluate.eq_3 _ _ _⟩,rfl⟩
  obtain ⟨j,po,k,he⟩ := Aux.M6PartA.allocByte s env n ne _ x hn hx
  unfold REFS_PRED at hs
  dsimp only at hs
  rw [Aux.M6PartA.assoc] at hs
  obtain ⟨ws,hs,hl⟩ := (RBITARRAY_STAR _ _ _ _).mp hs
  have init := hs
  obtain ⟨a',b',hab',⟨z,hz⟩,hb'⟩ := hs
  have ht : STAR (STAR (REF loc z) (W8ARRAY z ws)) (STAR (H st) GC) (st2heap p s) := ⟨a',b',hab',hz,hb'⟩
  rw [Aux.M6PartA.assoc] at ht
  obtain ⟨l,rfl⟩ := REF_EXISTS_LOC _ _ _ _ ht
  have hlq := store2heap_IN_LENGTH _ _ _ (st2heap_REF_MEM _ _ _ _ _ ht)
  let t := {s with refs := s.refs ++ j ++ [W8array (REPLICATE n x)],ptr_eq_oracle := po}
  have hlookup := store_lookup_REF_st2heap_junk _ _ _ _ (j ++ [W8array (REPLICATE n x)]) _ ht
  rw [← List.append_assoc] at hlookup
  have hd := Aux.M6PartA.assignResult (s := t) (Loc True (LENGTH (s.refs ++ j))) hlookup
  have ho := Aux.M6PartA.binary he (Aux.M6PartA.evVar (n := name) (env := env) hv _) hd (by simp)
  refine ⟨_,_,set (REPLICATE (8 * n) False) st,_,ho,⟨by
    have hrepl (l : Nat) (y : Prop) : List.replicate l y = REPLICATE l y := by
      induction l <;> simp_all only [List.replicate_zero,List.replicate_succ,REPLICATE]
    rw [hrepl],rfl⟩,?_⟩
  refine ⟨fun _ => ⟨_,_,rfl⟩,rfl,rfl,?_⟩
  dsimp only [t]
  rw [hget,hH,List.append_assoc,Aux.M6PartA.luAppend _ _ hlq,← List.append_assoc]
  rw [hl,← bytes_to_bits_REPLICATE]
  apply RBITARRAY_FRAME _ _ _ _ _ _ p s _ init
  intro F hF
  rw [Aux.M6PartA.assoc] at hF
  have hu := RW8ARRAY_alloc_st2heap _ _ _ _ _ hF j (REPLICATE n x)
  rwa [← Aux.M6PartA.assoc] at hu

/- HOL4: !st a (r1:'b) env exp r2 y.
      Eval env exp (a r1) /\
      (case y of
       | INL (vars,exp) =>
                   (ALL_DISTINCT (pats_bindings (MAP Pvar vars)) /\
                    (!v. a r1 v ==>
                         ?name vals t.
                           v = Conv NONE vals /\
                           LENGTH vals = LENGTH vars /\
                           EvalM ro (write_list (ZIP (vars,vals)) env) st exp r2 ^H))
       | INR ps => ALL_DISTINCT (MAP (SND o SND o SND) ps) /\
                   good_cons_env ps env /\
                   (!v. a r1 v ==>
                        ?name vals t vars exp.
                          v = Conv (SOME t) vals /\
                          MEM (name,vars,exp,t) ps /\
                          LENGTH vals = LENGTH vars /\
                          EvalM ro (write_list (ZIP (vars,vals)) env) st exp r2 H))
      ==>
      EvalM ro env st (Mat exp (Mat_cases y)) r2 H -/
theorem IMP_EvalM_Mat_cases [Nonempty γ] [Nonempty δ] (ro : Prop) (H : (σ → hprop) × ffi_proj φ) :
    ∀ st (a : β → v → Prop) r1 env exp r2 y,
      Eval env exp (a r1) ∧
      (match y with
       | Sum.inl (vars, body) =>
         ALL_DISTINCT (pats_bindings (MAP Pvar vars)) ∧
         ∀ v, a r1 v → ∃ name : γ, ∃ vals, ∃ t : δ,
           v = Conv none vals ∧ LENGTH vals = LENGTH vars ∧
           EvalM ro (ml_translator.write_list (ZIP (vars, vals)) env) st body r2 H
       | Sum.inr ps =>
         ALL_DISTINCT (MAP (Prod.snd ∘ Prod.snd ∘ Prod.snd) ps) ∧ good_cons_env ps env ∧
         ∀ v, a r1 v → ∃ name vals t vars body,
           v = Conv (some t) vals ∧ MEM (name, vars, body, t) ps ∧ LENGTH vals = LENGTH vars ∧
           EvalM ro (ml_translator.write_list (ZIP (vars, vals)) env) st body r2 H) →
      EvalM ro env st (Mat exp (Mat_cases y)) r2 H := by
  rintro st a x env e b y ⟨hx,h⟩ s hs
  obtain ⟨v,j,o,k,he,hv⟩ := Aux.M6PartA.runPure hx s
  have hf := Aux.M6PartA.frame ro H st s j o
  have hp := REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf
  cases y with
  | inl p =>
    rcases p with ⟨ns,body⟩
    obtain ⟨hd,h⟩ := h
    obtain ⟨_,vs,_,rfl,hl,hm⟩ := h v hv
    obtain ⟨t,r,u,i,hg,hr,hf'⟩ := hm _ hp
    obtain ⟨l,hl'⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨he,by simp⟩ i
    refine ⟨t,r,u,l,?_,hr,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩
    have hpm : pmatch env.c (s.refs ++ j) (Pcon none (MAP Pvar ns)) (Conv none vs) [] =
        Match (REVERSE (ZIP (ns,vs))) := by
      rw [pmatch]
      simp [pmatch_list_MAP_Pvar _ _ _ _ _ hl,hl,show LENGTH (MAP Pvar ns) = LENGTH ns by simp [LENGTH,MAP]]
    rw [evaluate.eq_12,Aux.M6PartA.fix hl']
    simp only [Mat_cases,HD,MAP,List.map_cons,List.map_nil,can_pmatch_all,hpm,reduceCtorEq,
      ↓reduceIte,evaluate_match.eq_2,pat_bindings,hd]
    rw [write_list_thm] at hg
    exact hg
  | inr ps =>
    obtain ⟨hd,hc,h⟩ := h
    obtain ⟨name,vs,tag,ns,body,rfl,hm,hl,ht⟩ := h v hv
    obtain ⟨t,r,u,i,hg,hr,hf'⟩ := ht _ hp
    obtain ⟨l,hl'⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨he,by simp⟩ i
    refine ⟨t,r,u,l,?_,hr,REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hf'⟩
    obtain ⟨hsafe,hmatch⟩ := Aux.M6PartA.casesMatch {s with refs := s.refs ++ j,ptr_eq_oracle := o,clock := i}
      env ps name ns body tag vs hd hc hm hl
    rw [evaluate.eq_12,Aux.M6PartA.fix hl']
    dsimp only [HD]
    rw [if_pos hsafe,hmatch]
    exact hg

/- HOL4: !refs n. n < LENGTH refs ==> (Mem n (EL n refs)) IN (store2heap refs) -/
theorem LENGTH_Mem_IN_store2heap :
    ∀ refs n, n < LENGTH refs → IN (Mem n (EL n refs)) (store2heap refs) := by
  intro rs
  have aux (xs : store v) (i n : Nat) (h : n < xs.length) :
      store2heap_aux i xs (Mem (i+n) (EL n xs)) := by
    induction xs generalizing i n with
    | nil => simp at h
    | cons x xs ih =>
      cases n with
      | zero => exact Or.inl rfl
      | succ n =>
        apply Or.inr
        rw [show i+n.succ = i+1+n by omega]
        exact ih _ _ (by simp at h; omega)
  intro n h
  simpa using aux rs 0 n h

/- HOL4: !s refs'.
     (!F. F (st2heap p s) ==>
     (F * GC) (st2heap p (s with refs := refs'))) ==>
  ?junk. refs' = s.refs ++ junk -/
theorem REFS_PRED_FRAME_partial_frame_rule (p : ffi_proj φ) :
    ∀ s refs', (∀ F : hprop, F (st2heap p s) →
      STAR F GC (st2heap p {s with refs := refs'})) → ∃ junk, refs' = s.refs ++ junk := by
  intro s rs h
  obtain ⟨_,b,hs,rfl,_⟩ := h (fun a => a = st2heap p s) rfl
  have point (n) (hn : n < LENGTH s.refs) : n < LENGTH rs ∧ EL n rs = EL n s.refs := by
    have hm : st2heap p {s with refs := rs} (Mem n (EL n s.refs)) := by
      rw [← hs.1]
      exact Or.inl (Or.inl (LENGTH_Mem_IN_store2heap _ _ hn))
    rcases hm with h | h
    · exact ⟨store2heap_IN_LENGTH _ _ _ h,store2heap_IN_EL _ _ _ h⟩
    · exact False.elim (Mem_NOT_IN_ffi2heap _ _ _ _ h)
  clear h hs
  generalize s.refs = xs at *
  induction xs generalizing rs with
  | nil => exact ⟨rs,rfl⟩
  | cons x xs ih =>
    have ha := point 0 (by simp [LENGTH])
    cases rs with
    | nil => simp [LENGTH] at ha
    | cons y ys =>
      have hxy : y = x := ha.2
      obtain ⟨j,rfl⟩ := ih ys (fun n hn => by
        have ht := point (n+1) (by simpa [LENGTH] using hn)
        exact ⟨Nat.lt_of_succ_lt_succ ht.1,ht.2⟩)
      exact ⟨j,by rw [hxy];rfl⟩

/- HOL4: EvalSt env st exp P ((\s. emp),p) ==> Eval env exp P -/
theorem EvalSt_to_Eval (env : sem_env v) (st : σ) (exp : exp) (P : v → Prop) (p : ffi_proj Unit) :
    EvalSt env st exp P ((fun _ => emp), p) → Eval env exp P := by
  intro h rs po
  let s := build_state rs po
  obtain ⟨t,x,u,k,he,hp,hf⟩ := h s (by unfold REFS_PRED; rw [EMP_STAR_GC]; exact SAT_GC _)
  obtain ⟨rs',po',rfl⟩ := hf.1 trivial
  have hx := hf.2.2.2
  dsimp only at hx
  simp only [EMP_STAR_GC] at hx
  obtain ⟨j,rfl⟩ := REFS_PRED_FRAME_partial_frame_rule p s rs' hx
  exact ⟨x,j,po',⟨rfl,k,s.clock,he⟩,hp⟩

/- HOL4: !cons_names exp1 ename res s s2 env.
     evaluate s env [exp1] = (s2, Rval res) ==>
     evaluate s env [handle_mult cons_names exp1 ename] = (s2, Rval res) -/
theorem evaluate_handle_mult_Rval :
    ∀ cons_names exp1 ename res (s : state φ) s2 env,
      evaluate s env [exp1] = (s2, Rval res) →
      evaluate s env [handle_mult cons_names exp1 ename] = (s2, Rval res) := by
  intro ns e n r s t env h
  unfold handle_mult
  split
  · exact h
  · unfold handle_all
    rw [evaluate.eq_5, Aux.M6PartA.fix h]

/- HOL4: !cons_names exp1 ename res s s2 env.
     evaluate s env [exp1] = (s2, Rerr (Rabort res)) ==>
     evaluate s env [handle_mult cons_names exp1 ename] =
       (s2, Rerr (Rabort res)) -/
theorem evaluate_handle_mult_Rabort :
    ∀ cons_names exp1 ename res (s : state φ) s2 env,
      evaluate s env [exp1] = (s2, Rerr (Rabort res)) →
      evaluate s env [handle_mult cons_names exp1 ename] = (s2, Rerr (Rabort res)) := by
  intro ns e n r s t env h
  unfold handle_mult
  split
  · exact h
  · unfold handle_all
    rw [evaluate.eq_5, Aux.M6PartA.fix h]

/- HOL4: !exp1 ename res s s2 env.
     evaluate s env [exp1] = (s2, Rval res) ==>
     evaluate s env [handle_all exp1 ename] = (s2, Rval res) -/
theorem evaluate_handle_all_Rval :
    ∀ exp1 ename res (s : state φ) s2 env,
      evaluate s env [exp1] = (s2, Rval res) →
      evaluate s env [handle_all exp1 ename] = (s2, Rval res) := by
  intro e n r s t env h
  unfold handle_all
  rw [evaluate.eq_5, Aux.M6PartA.fix h]

/- HOL4: !exp1 ename res s s2 env.
     evaluate s env [exp1] = (s2, Rerr (Rabort res)) ==>
     evaluate s env [handle_all exp1 ename] = (s2, Rerr (Rabort res)) -/
theorem evaluate_handle_all_Rabort :
    ∀ exp1 ename res (s : state φ) s2 env,
      evaluate s env [exp1] = (s2, Rerr (Rabort res)) →
      evaluate s env [handle_all exp1 ename] = (s2, Rerr (Rabort res)) := by
  intro e n r s t env h
  unfold handle_all
  rw [evaluate.eq_5, Aux.M6PartA.fix h]

/- HOL4: evaluate s env [e] = (s', Rval [v]) ==>
  lookup_cons (Short «M_success») env = SOME (1,TypeStamp «M_success» exc_stamp 0) ==>
  evaluate s env [Con (SOME (Short «M_success»)) [e]] = (s', Rval [Conv (SOME (TypeStamp «M_success» exc_stamp 0)) [v]]) -/
theorem evaluate_Success_CONS (s s' : state φ) (env : sem_env v) (e : exp) (exc_stamp : Nat) (v : v) :
    evaluate s env [e] = (s', Rval [v]) →
      lookup_cons (Short (mlit "M_success")) env = some (1, TypeStamp (mlit "M_success") exc_stamp 0) →
      evaluate s env [Con (some (Short (mlit "M_success"))) [e]] =
        (s', Rval [Conv (some (TypeStamp (mlit "M_success") exc_stamp 0)) [v]]) := by
  intro he hc
  unfold lookup_cons at hc
  rw [evaluate.eq_6]
  simp [do_con_check, hc, LENGTH, REVERSE, he, build_conv]

/- HOL4: evaluate s env [e] = (s', Rerr v) ==>
  lookup_cons (Short «M_success») env = SOME (1,TypeStamp «M_success» exc_stamp 0) ==>
  evaluate s env [Con (SOME (Short «M_success»)) [e]] = (s', Rerr v) -/
theorem evaluate_Success_CONS_err (s s' : state φ) (env : sem_env v) (e : exp) (exc_stamp : Nat) (v : error_result v) :
    evaluate s env [e] = (s', Rerr v) →
      lookup_cons (Short (mlit "M_success")) env = some (1, TypeStamp (mlit "M_success") exc_stamp 0) →
      evaluate s env [Con (some (Short (mlit "M_success"))) [e]] =
        (s', Rerr v) := by
  intro he hc
  unfold lookup_cons at hc
  rw [evaluate.eq_6]
  simp [do_con_check, hc, LENGTH, REVERSE, he]

/- HOL4: ∀exc_stamp TYPE EXN_TYPE x exp H init_state env.
    EvalM T env init_state exp (MONAD TYPE EXN_TYPE x) H ⇒
    lookup_cons (Short «M_success») env = SOME (1, TypeStamp «M_success» exc_stamp 0) ⇒
    lookup_cons (Short «M_failure») env = SOME (1, TypeStamp «M_failure» exc_stamp 1) ⇒
    EvalSt env init_state
      (handle_all (Con (SOME (Short «M_success»)) [exp]) «M_failure»)
      (EXC_TYPE_aux exc_stamp TYPE EXN_TYPE (run x init_state)) H -/
theorem EvalM_to_EvalSt :
    ∀ exc_stamp (TYPE : α → v → Prop) (EXN_TYPE : β → v → Prop) (x : M σ α β) exp H init_state env,
        EvalM True env init_state exp (MONAD TYPE EXN_TYPE x) H →
        lookup_cons (Short (mlit "M_success")) env = some (1,TypeStamp (mlit "M_success") exc_stamp 0) →
        lookup_cons (Short (mlit "M_failure")) env = some (1,TypeStamp (mlit "M_failure") exc_stamp 1) →
        EvalSt env init_state (handle_all (Con (some (Short (mlit "M_success"))) [exp]) (mlit "M_failure"))
          (EXC_TYPE_aux exc_stamp TYPE EXN_TYPE (run x init_state)) H := by
  intro stamp T E x e H st env h h1 h2 s hs
  obtain ⟨t,r,u,k,he,hm,hf⟩ := h s hs
  simp only [MONAD] at hm
  split at hm
  · rename_i y z w heq
    have ht := evaluate_Success_CONS _ _ _ _ _ _ he h1
    refine ⟨_,_,_,_,evaluate_handle_all_Rval _ _ _ _ _ _ ht,?_,hf⟩
    rw [run,heq]
    exact ⟨_,rfl,hm.2⟩
  · rename_i y z w heq
    have ht := evaluate_Success_CONS_err _ _ _ _ _ _ he h1
    let tag := mlit "M_failure"
    refine ⟨t,Conv (some (TypeStamp tag stamp 1)) [w],u,k,?_,?_,hf⟩
    · unfold handle_all
      rw [evaluate.eq_5,Aux.M6PartA.fix ht]
      simp [MAP,can_pmatch_all,pmatch,evaluate_match.eq_2,pat_bindings,ALL_DISTINCT]
      have eq : nsAppend (alist_to_ns [(mlit "e",w)]) env.v = nsBind (mlit "e") w env.v := by cases env.v; rfl
      rw [eq,evaluate.eq_6]
      unfold lookup_cons at h2
      have hv := Aux.M6PartA.evVar (n := mlit "e") (env := write (mlit "e") w env) (x := w)
        (by simp [LOOKUP_VAR, lookup_var, Aux.M6PartA.lookupWrite]) t
      simp [do_con_check,h2,LENGTH,REVERSE,build_conv,tag]
      unfold write at hv
      rw [hv]
      rfl
    · rw [run,heq]
      exact ⟨_,rfl,hm.2⟩
  · contradiction

/- HOL4: EvalSt (write vname (Closure env xv fexp) env) st exp P H ==>
   EvalSt env st (Let (SOME vname) (Fun xv fexp) exp) P H -/
theorem EvalSt_Let_Fun (env : sem_env v) (vname xv : mlstring) (fexp exp : ast.exp) (st : σ)
    (P : v → Prop) (H : (σ → hprop) × ffi_proj Unit) :
    EvalSt (write vname (Closure env xv fexp) env) st exp P H → EvalSt env st (Let (some vname) (Fun xv fexp) exp) P H := by
  intro h s hs
  obtain ⟨t,w,u,k,he,hp,hf⟩ := h s hs
  refine ⟨t,w,u,k,?_,hp,hf⟩
  rw [evaluate.eq_13,Aux.M6PartA.fix (evaluate.eq_8 _ _ _ _)]
  exact he

/- HOL4: !funs funs0 cl_env v0 v1.
    nsAppend (FOLDR (λ(f,x,e) env'. nsBind f
      (Recclosure cl_env funs0 f) env') v1 funs) v0 =
    FOLDR (λ(f,x,e) env'. nsBind f
      (Recclosure cl_env funs0 f) env') (nsAppend v1 v0) funs -/
theorem nsAppend_build_rec_env_eq_lemma :
    ∀ (funs : List (mlstring × α × β)) funs0 cl_env (v0 v1 : «namespace» γ mlstring v),
      nsAppend (FOLDR (fun (f, _, _) env' => nsBind f (Recclosure cl_env funs0 f) env') v1 funs) v0 =
        FOLDR (fun (f, _, _) env' => nsBind f (Recclosure cl_env funs0 f) env') (nsAppend v1 v0) funs := by
  intro fs
  induction fs with
  | nil => intros; rfl
  | cons f fs ih =>
    rcases f with ⟨n, x, y⟩
    intro fs0 env v0 v1
    simp only [FOLDR, List.foldr_cons]
    unfold FOLDR at ih
    rw [← ih]
    generalize List.foldr _ _ _ = w
    cases w <;> cases v0 <;> rfl

/- HOL4: !funs cl_env v0 v1.
     nsAppend (build_rec_env funs cl_env v1) v0 =
     build_rec_env funs cl_env (nsAppend v1 v0) -/
theorem nsAppend_build_rec_env_eq :
    ∀ funs cl_env v0 v1, nsAppend (build_rec_env funs cl_env v1) v0 =
      build_rec_env funs cl_env (nsAppend v1 v0) := by
  intro fs env v0 v1
  exact nsAppend_build_rec_env_eq_lemma fs fs env v0 v1

/- HOL4: !funs env1 env0.
     merge_env <|v := (build_rec_env funs (merge_env env1 env0) env1.v);
                 c := env1.c|> env0 =
     (merge_env env1 env0) with v :=
        build_rec_env funs (merge_env env1 env0) (merge_env env1 env0).v -/
theorem merge_build_rec_env :
    ∀ funs env1 env0,
      merge_env ⟨build_rec_env funs (merge_env env1 env0) env1.v, env1.c⟩ env0 =
        {merge_env env1 env0 with v := build_rec_env funs (merge_env env1 env0) (merge_env env1 env0).v} := by
  intro fs env1 env0
  simp [merge_env, nsAppend_build_rec_env_eq]

/- HOL4: !funs env exp st P H.
  (ALL_DISTINCT (MAP (\(x,y,z). x) funs)) ==>
  EvalSt <|v := (build_rec_env funs env env.v); c := env.c|> st exp P H ==>
  EvalSt env st (Letrec funs exp) P H -/
theorem EvalSt_Letrec_Fun :
    ∀ (funs : List (mlstring × mlstring × exp)) (env : sem_env v) exp (st : σ) P H,
      ALL_DISTINCT (MAP (fun z => z.1) funs) →
      EvalSt ⟨build_rec_env funs env env.v, env.c⟩ st exp P H →
      EvalSt env st (Letrec funs exp) P H := by
  intro fs env e st P H hd h s hs
  obtain ⟨t,w,u,k,he,hp,hf⟩ := h s hs
  refine ⟨t,w,u,k,?_,hp,hf⟩
  rw [evaluate.eq_14, if_pos hd]
  exact he

/- HOL4: merge_env <| v := Bind [] []; c := Bind [] [] |> env  = env -/
theorem merge_env_bind_empty (env : sem_env v) :
    merge_env ⟨.Bind [] [], .Bind [] []⟩ env = env := by
  rcases env with ⟨⟨_,_⟩,⟨_,_⟩⟩
  rfl

/- HOL4: merge_env <|v := Bind ((vname, v)::binds) []; c := Bind [] []|> env =
  write vname v (merge_env <|v := Bind binds []; c := Bind [] []|> env) -/
theorem Bind_list_to_write (env : sem_env v) (vname : mlstring) (binds : List (mlstring × v)) (v : v) :
    merge_env ⟨.Bind ((vname, v) :: binds) [], .Bind [] []⟩ env =
      write vname v (merge_env ⟨.Bind binds [], .Bind [] []⟩ env) := by
  rcases env with ⟨⟨_,_⟩,⟨_,_⟩⟩
  rfl

/- HOL4: evaluate s1 env [Var (Short name)] = (s2, Rval [v]) ==>
  nsLookup env.v (Short name) = SOME v -/
theorem evaluate_Var_IMP (s1 s2 : state φ) (env : sem_env v) (name : mlstring) (v : v) :
    evaluate s1 env [Var (Short name)] = (s2, Rval [v]) → nsLookup env.v (Short name) = some v := by
  unfold Var
  rw [evaluate.eq_7]
  split <;> simp_all

/- HOL4: evaluate s1 env [Var (Short name)] = (s2, res) <=>
  evaluate s1 env [Var (Short name)] = (s2, res) /\ s2 = s1 -/
theorem evaluate_Var_same_state (s1 s2 : state φ) (env : sem_env v) (name : mlstring) (res : result (List v) v) :
    evaluate s1 env [Var (Short name)] = (s2, res) ↔
      evaluate s1 env [Var (Short name)] = (s2, res) ∧ s2 = s1 := by
  unfold Var
  rw [evaluate.eq_7]
  split <;> simp <;> grind

/- HOL4: !exp get_ref_exp get_ref loc_name TYPE st_name env H P st.
    Eval env get_ref_exp (TYPE (get_ref st)) ==>
    (!loc. EvalSt (write loc_name loc env) st exp P
      ((\st. REF_REL TYPE loc (get_ref st) * H st),p)) ==>
    EvalSt env st
      (Let (SOME loc_name) (App Opref [get_ref_exp]) exp) P (H,p) -/
theorem EvalSt_Opref (p : ffi_proj Unit) :
    ∀ exp get_ref_exp (get_ref : σ → α) loc_name (TYPE : α → v → Prop) (st_name : β) env H P st,
        Eval env get_ref_exp (TYPE (get_ref st)) →
        (∀ loc, EvalSt (write loc_name loc env) st exp P ((fun st => STAR (REF_REL TYPE loc (get_ref st)) (H st)),p)) →
        EvalSt env st (Let (some loc_name) (App Opref [get_ref_exp]) exp) P (H,p) := by
  intro body xe get name T _ env H P st hx h s hs
  obtain ⟨y,j,po,k,he,hy⟩ := Aux.M6PartA.runPure hx s
  have he' := Aux.M6PartA.alloc he (o := Opref) (rs := s.refs ++ j ++ [Refv y]) (y := Loc True (LENGTH (s.refs ++ j))) rfl (by simp)
  let l := Loc True (LENGTH (s.refs ++ j))
  let K := fun st => REF_REL T l (get st)
  have hk : K st (store2heap_aux (LENGTH (s.refs ++ j)) [Refv y]) := by
    unfold K l
    refine ⟨y,_,EMPTY,(SPLIT_emp2 _ _).mpr rfl,?_,rfl,hy⟩
    rw [REF_HPROP_SAT_EQ]
    rfl
  obtain ⟨t,v,u,i,ht,hv,hf⟩ := h l _ (Aux.M6PartA.freshPred (K := K) (po := po) hk hs)
  obtain ⟨m,hm⟩ := Aux.M6PartA.evLet (n := some name) (e' := body) he' ht
  exact ⟨_,_,_,_,hm,hv,Aux.M6PartA.fresh (K := K) hk hf⟩

/- HOL4: !exp get_ref loc_name TYPE st_name env H P st.
     EQ (get_ref st) [] ==>
     (!loc.
       EvalSt (write loc_name loc env) st exp P
         ((\st. RARRAY_REL TYPE loc (get_ref st) * H st),p)) ==>
     EvalSt env st
       (Let (SOME loc_name) (App Opref [App AallocEmpty [Con NONE []]]) exp)
         P (H,p) -/
theorem EvalSt_AllocEmpty (p : ffi_proj Unit) :
    ∀ exp (get_ref : σ → List α) loc_name (TYPE : α → v → Prop) (st_name : β) env H P st,
        EQ (get_ref st) [] →
        (∀ loc, EvalSt (write loc_name loc env) st exp P ((fun st => STAR (RARRAY_REL TYPE loc (get_ref st)) (H st)),p)) →
        EvalSt env st (Let (some loc_name) (App Opref [App AallocEmpty [Con none []]]) exp) P (H,p) := by
  intro body get name T _ env H P st hl h s hs
  have ha : evaluate s env [App AallocEmpty [Con none []]] =
      ({s with refs := s.refs ++ [Varray []]}, Rval [Loc True (LENGTH s.refs)]) := by
    have hc : evaluate s env [Con none []] = (s,Rval [Conv none []]) := by
      rw [evaluate.eq_6]; simp [do_con_check,REVERSE,evaluate.eq_1,build_conv]
    exact Aux.M6PartA.alloc hc rfl (by simp)
  let j : store v := []
  let m := LENGTH (s.refs ++ j)
  let l := Loc True (m+1)
  let cells := [Varray [], Refv (Loc True m)]
  let K := fun st => RARRAY_REL T l (get st)
  have he : evaluate s env [App Opref [App AallocEmpty [Con none []]]] =
      ({s with refs := s.refs ++ j ++ cells}, Rval [l]) := by
    simp [l,m,j,cells,LENGTH]
    have he' := Aux.M6PartA.alloc ha (o := Opref) (rs := (s.refs ++ [Varray []]) ++ [Refv (Loc True (LENGTH s.refs))])
      (y := Loc True (LENGTH (s.refs ++ [Varray []]))) rfl (by simp)
    simpa [LENGTH] using he'
  have hk : K st (store2heap_aux (LENGTH (s.refs ++ j)) cells) := by
    unfold EQ at hl
    unfold K
    rw [hl]
    refine ⟨[],_,EMPTY,(SPLIT_emp2 _ _).mpr rfl,?_,rfl,by simp [LIST_REL]⟩
    refine ⟨Loc True m, INSERT (Mem (m+1) (Refv (Loc True m))) EMPTY, INSERT (Mem m (Varray [])) EMPTY, ?_, (REF_HPROP_SAT_EQ _ _ _).mpr rfl, ?_⟩
    · constructor <;> funext x <;> apply propext <;> simp [UNION, INSERT, EMPTY, INTER, store2heap_aux,cells,m] <;> grind
    · rw [ARRAY_HPROP_SAT_EQ]
  obtain ⟨t,v,u,i,ht,hv,hf⟩ := h l _ (Aux.M6PartA.freshPred (K := K) (po := s.ptr_eq_oracle) hk hs)
  obtain ⟨k,hm⟩ := Aux.M6PartA.evLet (s := s) (k := s.clock) (n := some name) (e' := body) he ht
  exact ⟨_,_,_,_,hm,hv,Aux.M6PartA.fresh (K := K) hk hf⟩

/- HOL4: !exp nexp n xexp x get_farray loc_name TYPE env H P st.
     EQ (get_farray st) (REPLICATE n x) ==>
     Eval env nexp (\v. v = Litv (IntLit (&n))) ==>
     Eval env xexp (TYPE x) ==>
     (!loc.
        EvalSt (write loc_name loc env) st exp P
          ((\st. ARRAY_REL TYPE loc (get_farray st) * H st),p)) ==>
     EvalSt env st (Let (SOME loc_name) (App Aalloc [nexp; xexp]) exp) P (H,p) -/
theorem EvalSt_Alloc (p : ffi_proj Unit) :
    ∀ exp nexp n xexp x (get_farray : σ → List α) loc_name (TYPE : α → v → Prop) env H P st,
        EQ (get_farray st) (REPLICATE n x) →
        Eval env nexp (fun v => v = Litv (IntLit (int_of_num n))) →
        Eval env xexp (TYPE x) →
        (∀ loc, EvalSt (write loc_name loc env) st exp P ((fun st => STAR (ARRAY_REL TYPE loc (get_farray st)) (H st)),p)) →
        EvalSt env st (Let (some loc_name) (App Aalloc [nexp, xexp]) exp) P (H,p) := by
  intro body ne n xe x get name T env H P st hl hn hx h s hs
  obtain ⟨y,j,po,k,hy,he'⟩ := Aux.M6PartA.allocArray s env n ne xe _ hn hx
  unfold EQ at hl
  let l := Loc True (LENGTH (s.refs ++ j))
  let K := fun st => ARRAY_REL T l (get st)
  have hk : K st (store2heap_aux (LENGTH (s.refs ++ j)) [Varray (REPLICATE n y)]) := by
    unfold K l
    rw [hl]
    refine ⟨_,_,EMPTY,(SPLIT_emp2 _ _).mpr rfl,?_,rfl,Aux.M6PartA.replicateRel hy n⟩
    rw [ARRAY_HPROP_SAT_EQ]
    rfl
  obtain ⟨t,v,u,i,ht,hv,hf⟩ := h l _ (Aux.M6PartA.freshPred (K := K) (po := po) hk hs)
  obtain ⟨m,hm⟩ := Aux.M6PartA.evLet (n := some name) (e' := body) he' ht
  exact ⟨_,_,_,_,hm,hv,Aux.M6PartA.fresh (K := K) hk hf⟩

/- HOL4: !exp nexp n xexp x get_farray loc_name env H P st.
     EQ (get_farray st) (REPLICATE n x) ==>
     Eval env nexp (\v. v = Litv (IntLit (&n))) ==>
     Eval env xexp (WORD x) ==>
     (!loc.
        EvalSt (write loc_name loc env) st exp P
          ((\st. W8ARRAY loc (get_farray st) * H st),p)) ==>
     EvalSt env st (Let (SOME loc_name) (App Aw8alloc [nexp; xexp]) exp) P (H,p) -/
theorem EvalSt_W8Alloc (p : ffi_proj Unit) :
    ∀ exp nexp n xexp x (get_farray : σ → List word8) loc_name env H P st,
        EQ (get_farray st) (REPLICATE n x) →
        Eval env nexp (fun v => v = Litv (IntLit (int_of_num n))) →
        Eval env xexp (WORD (α := Fin 8) x) →
        (∀ loc, EvalSt (write loc_name loc env) st exp P ((fun st => STAR (W8ARRAY loc (get_farray st)) (H st)),p)) →
        EvalSt env st (Let (some loc_name) (App Aw8alloc [nexp, xexp]) exp) P (H,p) := by
  intro body ne n xe x get name env H P st hl hn hx h s hs
  have heq : WORD (α := Fin 8) x = (fun z => z = Litv (Word8 x)) := funext fun z => propext (WORD8_EQ _ _)
  rw [heq] at hx
  obtain ⟨j,po,k,he'⟩ := Aux.M6PartA.allocByte s env n ne xe x hn hx
  unfold EQ at hl
  let l := Loc True (LENGTH (s.refs ++ j))
  let K := fun st => W8ARRAY l (get st)
  have hk : K st (store2heap_aux (LENGTH (s.refs ++ j)) [W8array (REPLICATE n x)]) := by
    unfold K l
    rw [hl,Aux.M6PartA.wcell]
    rfl
  obtain ⟨t,v,u,i,ht,hv,hf⟩ := h l _ (Aux.M6PartA.freshPred (K := K) (po := po) hk hs)
  obtain ⟨m,hm⟩ := Aux.M6PartA.evLet (n := some name) (e' := body) he' ht
  exact ⟨_,_,_,_,hm,hv,Aux.M6PartA.fresh (K := K) hk hf⟩

/- HOL4: RW8ARRAY (Loc T (n + 1)) av (store2heap_aux n [W8array av; Refv (Loc T n)]) -/
theorem RW8ARRAY_exact (n : Nat) (av : List word8) :
    RW8ARRAY (Loc True (n + 1)) av (store2heap_aux n [W8array av, Refv (Loc True n)]) := by
  refine ⟨Loc True n, INSERT (Mem (n+1) (Refv (Loc True n))) EMPTY, INSERT (Mem n (W8array av)) EMPTY, ?_, (REF_HPROP_SAT_EQ _ _ _).mpr rfl, ?_⟩
  · constructor <;> funext x <;> apply propext <;> simp [UNION, INSERT, EMPTY, INTER, store2heap_aux] <;> grind
  · rw [Aux.M6PartA.wcell]
    rfl

/- HOL4: !exp get_ref loc_name env H P st.
     EQ (get_ref st) [] ==>
     (!loc.
       EvalSt (write loc_name loc env) st exp P
         ((\st. RW8ARRAY loc (get_ref st) * H st),p)) ==>
     EvalSt env st
       (Let (SOME loc_name)
          (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]]) exp)
       P (H,p) -/
theorem EvalSt_W8AllocEmpty (p : ffi_proj Unit) :
    ∀ exp (get_ref : σ → List word8) loc_name env H P st,
        EQ (get_ref st) [] →
        (∀ loc, EvalSt (write loc_name loc env) st exp P ((fun st => STAR (RW8ARRAY loc (get_ref st)) (H st)),p)) →
        EvalSt env st (Let (some loc_name) (App Opref [App Aw8alloc [Lit (IntLit 0), Lit (Word8 0)]]) exp) P (H,p) := by
  intro body get name env H P st hl h s hs
  have ha : evaluate s env [App Aw8alloc [Lit (IntLit 0),Lit (Word8 0)]] =
      ({s with refs := s.refs ++ [W8array []]}, Rval [Loc True (LENGTH s.refs)]) := by
    have hd : do_app (s.refs,s.ffi) Aw8alloc [Litv (IntLit 0),Litv (Word8 0)] =
        some ((s.refs ++ [W8array []],s.ffi),Rval (Loc True (LENGTH s.refs))) := by
      change (if (0 : Int) < 0 then some ((s.refs,s.ffi),Rerr (Rraise sub_exn_v))
        else some ((s.refs ++ [W8array (REPLICATE (Num (ABS (int_of_num 0))) 0)],s.ffi),Rval (Loc True (LENGTH s.refs)))) = _
      rw [if_neg (by decide),ABS_NUM_EQ]
      rfl
    exact Aux.M6PartA.binary (evaluate.eq_3 _ _ _) (evaluate.eq_3 _ _ _) hd (by simp)
  let j : store v := []
  let m := LENGTH (s.refs ++ j)
  let l := Loc True (m+1)
  let cells := [W8array [], Refv (Loc True m)]
  let K := fun st => RW8ARRAY l (get st)
  have he : evaluate s env [App Opref [App Aw8alloc [Lit (IntLit 0),Lit (Word8 0)]]] =
      ({s with refs := s.refs ++ j ++ cells}, Rval [l]) := by
    simp [l,m,j,cells,LENGTH]
    have he' := Aux.M6PartA.alloc ha (o := Opref) (rs := (s.refs ++ [W8array []]) ++ [Refv (Loc True (LENGTH s.refs))])
      (y := Loc True (LENGTH (s.refs ++ [W8array []]))) rfl (by simp)
    simpa [LENGTH] using he'
  have hk : K st (store2heap_aux (LENGTH (s.refs ++ j)) cells) := by
    unfold EQ at hl
    unfold K
    rw [hl]
    exact RW8ARRAY_exact m []
  obtain ⟨t,v,u,i,ht,hv,hf⟩ := h l _ (Aux.M6PartA.freshPred (K := K) (po := s.ptr_eq_oracle) hk hs)
  obtain ⟨k,hm⟩ := Aux.M6PartA.evLet (s := s) (k := s.clock) (n := some name) (e' := body) he ht
  exact ⟨_,_,_,_,hm,hv,Aux.M6PartA.fresh (K := K) hk hf⟩

/- HOL4: BITARRAY (Loc T l) (REPLICATE (8 * n) F)
    (store2heap_aux l [W8array (REPLICATE n 0w)]) -/
theorem BITARRAY_REPLICATE_exact (l n : Nat) :
    BITARRAY (Loc True l) (REPLICATE (8 * n) False)
      (store2heap_aux l [W8array (REPLICATE n 0)]) := by
  refine ⟨REPLICATE n 0,_,EMPTY,(SPLIT_emp2 _ _).mpr rfl,?_,rfl,(bytes_to_bits_REPLICATE n).symm⟩
  rw [Aux.M6PartA.wcell]
  rfl

/- HOL4: !exp nexp n get_farray loc_name env H P st.
     EQ (get_farray st) (REPLICATE (8 * n) F) ==>
     Eval env nexp (\v. v = Litv (IntLit (&n))) ==>
     (!loc.
        EvalSt (write loc_name loc env) st exp P
          ((\st. BITARRAY loc (get_farray st) * H st),p)) ==>
     EvalSt env st
       (Let (SOME loc_name) (App Aw8alloc [nexp; Lit (Word8 0w)]) exp) P (H,p) -/
theorem EvalSt_BitAlloc (p : ffi_proj Unit) :
    ∀ exp nexp n (get_farray : σ → List Prop) loc_name env H P st,
        EQ (get_farray st) (REPLICATE (8 * n) False) →
        Eval env nexp (fun v => v = Litv (IntLit (int_of_num n))) →
        (∀ loc, EvalSt (write loc_name loc env) st exp P ((fun st => STAR (BITARRAY loc (get_farray st)) (H st)),p)) →
        EvalSt env st (Let (some loc_name) (App Aw8alloc [nexp, Lit (Word8 0)]) exp) P (H,p) := by
  intro body ne n get name env H P st hl hn h s hs
  have hx : ml_translator.Eval env (Lit (Word8 0)) (fun v => v = Litv (Word8 0)) := by
    intro rs o
    exact ⟨_,[],o,⟨rfl,0,0,by rw [List.append_nil];exact evaluate.eq_3 _ _ _⟩,rfl⟩
  obtain ⟨j,po,k,he'⟩ := Aux.M6PartA.allocByte s env n ne _ 0 hn hx
  unfold EQ at hl
  let l := Loc True (LENGTH (s.refs ++ j))
  let K := fun st => BITARRAY l (get st)
  have hk : K st (store2heap_aux (LENGTH (s.refs ++ j)) [W8array (REPLICATE n 0)]) := by
    unfold K l
    rw [hl]
    exact BITARRAY_REPLICATE_exact _ _
  obtain ⟨t,v,u,i,ht,hv,hf⟩ := h l _ (Aux.M6PartA.freshPred (K := K) (po := po) hk hs)
  obtain ⟨m,hm⟩ := Aux.M6PartA.evLet (n := some name) (e' := body) he' ht
  exact ⟨_,_,_,_,hm,hv,Aux.M6PartA.fresh (K := K) hk hf⟩

/- HOL4: RBITARRAY (Loc T (n + 1)) []
    (store2heap_aux n [W8array []; Refv (Loc T n)]) -/
theorem RBITARRAY_empty_exact (n : Nat) :
    RBITARRAY (Loc True (n + 1)) [] (store2heap_aux n [W8array [], Refv (Loc True n)]) := by
  exact ⟨[],_,EMPTY,(SPLIT_emp2 _ _).mpr rfl,RW8ARRAY_exact n [],rfl,rfl⟩

/- HOL4: !exp get_ref loc_name env H P st.
     EQ (get_ref st) [] ==>
     (!loc.
       EvalSt (write loc_name loc env) st exp P
         ((\st. RBITARRAY loc (get_ref st) * H st),p)) ==>
     EvalSt env st
       (Let (SOME loc_name)
          (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]]) exp)
       P (H,p) -/
theorem EvalSt_BitAllocEmpty (p : ffi_proj Unit) :
    ∀ exp (get_ref : σ → List Prop) loc_name env H P st,
        EQ (get_ref st) [] →
        (∀ loc, EvalSt (write loc_name loc env) st exp P ((fun st => STAR (RBITARRAY loc (get_ref st)) (H st)),p)) →
        EvalSt env st (Let (some loc_name) (App Opref [App Aw8alloc [Lit (IntLit 0), Lit (Word8 0)]]) exp) P (H,p) := by
  intro body get name env H P st hl h s hs
  have ha : evaluate s env [App Aw8alloc [Lit (IntLit 0),Lit (Word8 0)]] =
      ({s with refs := s.refs ++ [W8array []]}, Rval [Loc True (LENGTH s.refs)]) := by
    have hd : do_app (s.refs,s.ffi) Aw8alloc [Litv (IntLit 0),Litv (Word8 0)] =
        some ((s.refs ++ [W8array []],s.ffi),Rval (Loc True (LENGTH s.refs))) := by
      change (if (0 : Int) < 0 then some ((s.refs,s.ffi),Rerr (Rraise sub_exn_v))
        else some ((s.refs ++ [W8array (REPLICATE (Num (ABS (int_of_num 0))) 0)],s.ffi),Rval (Loc True (LENGTH s.refs)))) = _
      rw [if_neg (by decide),ABS_NUM_EQ]
      rfl
    exact Aux.M6PartA.binary (evaluate.eq_3 _ _ _) (evaluate.eq_3 _ _ _) hd (by simp)
  let j : store v := []
  let m := LENGTH (s.refs ++ j)
  let l := Loc True (m+1)
  let cells := [W8array [], Refv (Loc True m)]
  let K := fun st => RBITARRAY l (get st)
  have he : evaluate s env [App Opref [App Aw8alloc [Lit (IntLit 0),Lit (Word8 0)]]] =
      ({s with refs := s.refs ++ j ++ cells}, Rval [l]) := by
    simp [l,m,j,cells,LENGTH]
    have he' := Aux.M6PartA.alloc ha (o := Opref) (rs := (s.refs ++ [W8array []]) ++ [Refv (Loc True (LENGTH s.refs))])
      (y := Loc True (LENGTH (s.refs ++ [W8array []]))) rfl (by simp)
    simpa [LENGTH] using he'
  have hk : K st (store2heap_aux (LENGTH (s.refs ++ j)) cells) := by
    unfold EQ at hl
    unfold K
    rw [hl]
    exact RBITARRAY_empty_exact m
  obtain ⟨t,v,u,i,ht,hv,hf⟩ := h l _ (Aux.M6PartA.freshPred (K := K) (po := s.ptr_eq_oracle) hk hs)
  obtain ⟨k,hm⟩ := Aux.M6PartA.evLet (s := s) (k := s.clock) (n := some name) (e' := body) he ht
  exact ⟨_,_,_,_,hm,hv,Aux.M6PartA.fresh (K := K) hk hf⟩

/- HOL4: !env vname xv x TYPE. nsLookup env.v (Short vname) = SOME xv ==>
  (Eval env (Var (Short vname)) (TYPE x) <=> TYPE x xv) -/
theorem Eval_lookup_var :
    ∀ (env : sem_env v) vname xv x (TYPE : α → v → Prop), nsLookup env.v (Short vname) = some xv →
      (Eval env (Var (Short vname)) (TYPE x) ↔ TYPE x xv) := by
  intro env n w x T h
  rw [Eval_Var_nsLookup,h]

/- HOL4: <|v := nsBind name v env1; c := env2|> =
   write name v <|v := env1; c := env2|> -/
theorem nsBind_to_write (name : mlstring) (env1 : env_val) (env2 : env_ctor) (v : v) :
    ⟨nsBind name v env1, env2⟩ = write name v ⟨env1, env2⟩ := by
  rfl

/- HOL4: nsLookup (write name1 exp env).v (Short name2) =
   if name1 = name2 then SOME exp
   else nsLookup env.v (Short name2) -/
theorem nsLookup_write_simp (env : sem_env v) (name1 name2 : mlstring) (exp : v) :
    nsLookup (write name1 exp env).v (Short name2) =
      if name1 = name2 then some exp else nsLookup env.v (Short name2) := by
  exact Aux.M6PartA.lookupWrite _ _ _ _

/- HOL4: <|v := env.v; c := env.c|> = (env : v sem_env) -/
theorem sem_env_same_components (env : sem_env v) :
    ⟨env.v, env.c⟩ = env := by
  rfl

/- HOL4: lookup_cons name2 (write name1 exp env) =
   lookup_cons name2 env -/
theorem lookup_cons_write_simp (env : sem_env v) (name1 : mlstring) (name2 : «namespace».id modN conN) (exp : v) :
    lookup_cons name2 (write name1 exp env) = lookup_cons name2 env := by
  rfl

/- HOL4: lookup_cons name2 <|v := build_rec_env exp env env.v; c := env.c|> =
   lookup_cons name2 env -/
theorem lookup_cons_build_rec_env_simp (env : sem_env v) (name2 : «namespace».id modN conN) (exp : List (mlstring × mlstring × exp)) :
    lookup_cons name2 ⟨build_rec_env exp env env.v, env.c⟩ = lookup_cons name2 env := by
  rfl

/- HOL4: <|v := nsBind name v env1; c := env2|> = write name v <|v := env1; c := env2|> ∧
  (Eval (write x v env) (Var (Short y)) p ⇔ if x = y then p v else Eval env (Var (Short y)) p) ∧
  (∀env vname xv x TYPE. nsLookup env.v (Short vname) = SOME xv ⇒ (Eval env (Var (Short vname)) (TYPE x) ⇔ TYPE x xv)) ∧
  nsLookup (write name1 exp env).v (Short name2) = (if name1 = name2 then SOME exp else nsLookup env.v (Short name2)) ∧
  <|v := env.v; c := env.c|> = env ∧ lookup_cons name2 (write name1 exp env) = lookup_cons name2 env ∧
  lookup_cons name2 <|v := build_rec_env exp env env.v; c := env.c|> = lookup_cons name2 env -/
theorem LOOKUP_ASSUM_SIMP (name : mlstring) (env1 : env_val) (env2 : env_ctor) (env : sem_env v)
    (x y name1 name2 : mlstring) (p : v → Prop) (exp : v) (con : «namespace».id modN conN)
    (funs : List (mlstring × mlstring × ast.exp)) (v : v) :
    ⟨nsBind name v env1, env2⟩ = write name v ⟨env1, env2⟩ ∧
      (Eval (write x v env) (Var (Short y)) p ↔ if x = y then p v else Eval env (Var (Short y)) p) ∧
      (∀ (env : sem_env semanticPrimitives.v) vname xv x (TYPE : α → semanticPrimitives.v → Prop),
        nsLookup env.v (Short vname) = some xv → (Eval env (Var (Short vname)) (TYPE x) ↔ TYPE x xv)) ∧
      nsLookup (write name1 exp env).v (Short name2) =
        (if name1 = name2 then some exp else nsLookup env.v (Short name2)) ∧
      ⟨env.v, env.c⟩ = env ∧ lookup_cons con (write name1 exp env) = lookup_cons con env ∧
      lookup_cons con ⟨build_rec_env funs env env.v, env.c⟩ = lookup_cons con env := by
  exact ⟨rfl,Eval_Var_SIMP _ _ _ _ _,Eval_lookup_var,nsLookup_write_simp _ _ _ _,rfl,rfl,rfl⟩

/- HOL4: (CONTAINER TRUE ⇔ T) ∧ (CONTAINER FALSE ⇔ F) -/
theorem EVAL_T_F :
    (CONTAINER TRUE ↔ True) ∧ (CONTAINER FALSE ↔ False) := by
  exact ⟨Iff.rfl,Iff.rfl⟩

/- HOL4: PRECONDITION T ⇔ T -/
theorem EVAL_PRECONDITION_T :
    PRECONDITION True ↔ True := by
  rfl

/- HOL4: H * emp = H -/
theorem H_STAR_emp (H : set (set α)) :
    STAR H emp = H := by
  funext s
  apply propext
  constructor
  · rintro ⟨a,b,h,ha,rfl⟩
    rwa [← (SPLIT_emp2 _ _).mp h]
  · exact fun h => ⟨s,EMPTY,(SPLIT_emp2 _ _).mpr rfl,h,rfl⟩

/- HOL4: (H * &T = H) /\ (&T * H = H) -/
theorem H_STAR_TRUE (H : set (set α)) :
    STAR H (cond True) = H ∧ STAR (cond True) H = H := by
  have h : @set_sep.cond α True = emp := by funext s; simp [set_sep.cond,emp]
  rw [h, H_STAR_emp, Aux.M6PartA.zero]
  exact ⟨rfl,rfl⟩

/- HOL4: PreImp T a /\ PRECONDITION T <=> a -/
theorem PreImp_PRECONDITION_T_SIMP (a : Prop) :
    PreImp True a ∧ PRECONDITION True ↔ a := by
  simp [PreImp, PRECONDITION]

/- HOL4: (if T then x else y) = x:'a -/
theorem IF_T (x y : α) :
    (if True then x else y) = x := by
  simp

/- HOL4: (if F then x else y) = y:'a -/
theorem IF_F (x y : α) :
    (if False then x else y) = y := by
  simp

/- HOL4: a ==> (a <=> T) -/
theorem IMP_EQ_T (a : Prop) :
    a → (a ↔ True) := by
  exact fun h => iff_true_intro h

/- HOL4: (\(x, y). f x y) (x, y) = (\x y. f x y) x y -/
theorem BETA_PAIR_THM (f : α → β → γ) (x : α) (y : β) :
    (fun (x, y) => f x y) (x, y) = (fun x y => f x y) x y := by
  rfl

/- HOL4: (STAR a x) s ∧ (y = GC) ⇒ (STAR a y) s -/
theorem IMP_STAR_GC (a x y : hprop) (s : heap) :
    STAR a x s ∧ y = GC → STAR a y s := by
  rintro ⟨h,rfl⟩
  exact HPROP_TO_GC_R _ _ _ h

/- HOL4: ∀  f : 'b -> 'a -> ('d, 'c) exc # 'a .
    f = ( λ x s . f x s) -/
theorem st_ex_eta_intro :
    ∀ f : β → M α δ γ, f = (fun x s => f x s) := by
  intro f
  rfl

/- HOL4: ∀  f : 'a -> ('d, 'c) exc # 'a .
    f = ( λ s . f s) -/
theorem ignore_st_ex_eta_intro :
    ∀ f : M α δ γ, f = (fun s => f s) := by
  intro f
  rfl

/- HOL4: ∀ f:'a -> ('b, 'c) exc # 'a  g . (∀ s . (f s = g s)) ⇔ (f = λ a . g a) -/
theorem remove_state_arg :
    ∀ f g : M α β γ, (∀ s, f s = g s) ↔ f = (fun a => g a) := by
  intro f g
  exact ⟨funext, fun h => congrFun h⟩

end ml_monad_translator
