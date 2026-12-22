import CakeML.Aux.M6PartD.Cells

noncomputable section
namespace Aux.M6PartD
open HOL mlstring ast «namespace» semanticPrimitives set_sep cfHeapsBase cfStore cfApp
open evaluate evaluateProps cf cfNormalise Classical Aux.M5PartD
open ml_translator hiding Eq And
variable {α β γ φ : Type} {p : ffi_proj φ} {e : sem_env v} {a b c : exp}
  {f x y : v} {H J : hprop} {Q : res → hprop} {R : v → Prop}

def chars : mlstring → HOL.string | .implode s => s

def scan (n : mlstring) : List (mlstring × α) → Option α
  | [] => none
  | (k,z)::xs => if chars k = chars n then some z else scan n xs

theorem scanEq (n : mlstring) (xs : List (mlstring × α)) :
    scan n xs = ALOOKUP xs n := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨⟨k⟩,z⟩ := h
    cases n
    simp [scan,ALOOKUP,chars,ih]

def getName (env : «namespace» modN varN α) (n : «namespace».id modN varN) :=
  match env,n with
  | .Bind xs _, .Short k => scan k xs
  | .Bind _ xs, .Long k m => (scan k xs).bind (fun u => getName u m)

theorem getEq (env : «namespace» modN varN α) (n : «namespace».id modN varN) :
    getName env n = nsLookup env n := by
  induction n generalizing env with
  | Short k => cases env; apply scanEq
  | Long k m ih =>
    cases env with
    | Bind xs ys =>
      rw [getName,nsLookup,scanEq]
      cases ALOOKUP ys k with
      | none => rfl
      | some z => exact ih z

def val (env : sem_env v) : exp → Option v
  | .Lit l => some (Litv l)
  | .Ident n => getName env.v n
  | _ => none

def vals (env : sem_env v) (xs : List exp) := xs.mapM (val env)

theorem valEq (env : sem_env v) (x : exp) : val env x = exp2v env x := by
  cases x <;> first | rfl | apply getEq

theorem valsEq (env : sem_env v) (xs : List exp) : vals env xs = exp2v_list env xs := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    unfold vals at *
    simp [List.mapM_cons,exp2v_list,valEq,ih]

theorem resultVal (hx : val e a = some x) (hq : ∀ i, H i → Q (.Val x) i) :
    htriple_valid p a e H Q := by
  rw [valEq] at hx
  intro s i k hs hi
  exact ⟨_,i,EMPTY,_,SPLIT3_of_SPLIT_emp3 _ _ _ hs,hq i hi,s.clock,s,
    exp2v_evaluate _ _ _ _ hx,rfl,rfl,rfl⟩

theorem callArgs {vs : List v} {xs : List exp} (ha : app p f vs H Q)
    (hx : vals e (a::xs) = some (f::vs)) :
    htriple_valid p (applyArgs a xs) e H Q := by
  rw [valsEq] at hx
  simp [exp2v_list, Option.bind_eq_some_iff] at hx
  obtain ⟨h1,h2⟩ := hx
  apply applyMany _ _ h2
  apply resultVal (by rw [valEq]; exact h1)
  intro i hi
  exact ⟨H,i,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hi,rfl,ha⟩

theorem call1 {x0 : exp} {vs : List v}
    (ha : app p f vs H Q) (hx : vals e (a::[x0]) = some (f::vs)) :
    htriple_valid p (App Opapp [a,x0]) e H Q :=
  callArgs (xs := [x0]) ha hx

theorem call2 {x0 x1 : exp} {vs : List v}
    (ha : app p f vs H Q) (hx : vals e (a::[x0,x1]) = some (f::vs)) :
    htriple_valid p (App Opapp [(App Opapp [a,x0]),x1]) e H Q :=
  callArgs (xs := [x0,x1]) ha hx

theorem call3 {x0 x1 x2 : exp} {vs : List v}
    (ha : app p f vs H Q) (hx : vals e (a::[x0,x1,x2]) = some (f::vs)) :
    htriple_valid p (App Opapp [(App Opapp [(App Opapp [a,x0]),x1]),x2]) e H Q :=
  callArgs (xs := [x0,x1,x2]) ha hx

theorem call4 {x0 x1 x2 x3 : exp} {vs : List v}
    (ha : app p f vs H Q) (hx : vals e (a::[x0,x1,x2,x3]) = some (f::vs)) :
    htriple_valid p (App Opapp [(App Opapp [(App Opapp [(App Opapp [a,x0]),x1]),x2]),x3]) e H Q :=
  callArgs (xs := [x0,x1,x2,x3]) ha hx

theorem call5 {x0 x1 x2 x3 x4 : exp} {vs : List v}
    (ha : app p f vs H Q) (hx : vals e (a::[x0,x1,x2,x3,x4]) = some (f::vs)) :
    htriple_valid p (App Opapp [(App Opapp [(App Opapp [(App Opapp [(App Opapp [a,x0]),x1]),x2]),x3]),x4]) e H Q :=
  callArgs (xs := [x0,x1,x2,x3,x4]) ha hx

theorem recArg {n m k : varN} {xs : List v}
    (ha : app p (Closure {e with v := nsBind m x (nsBind n
      (Recclosure e [(n,m,Fun k a)] n) e.v)} k a) (y::xs) H Q) :
    app p (Recclosure e [(n,m,Fun k a)] n) (x::y::xs) H Q := by
  refine addArg ?_ ha
  simp [do_opapp,ALL_DISTINCT,MAP,find_recfun]
  rfl

theorem moreArg {m k : varN} {xs : List v}
    (ha : app p (Closure {e with v := nsBind m x e.v} k a) (y::xs) H Q) :
    app p (Closure e m (Fun k a)) (x::y::xs) H Q :=
  addArg rfl ha

theorem lastArg {m : varN} (ha : htriple_valid p a {e with v := nsBind m x e.v} H Q) :
    app p (Closure e m a) [x] H Q := by
  rw [app]
  exact (app_basic_iff_htriple_valid _ _ _ _ _ _ _ rfl).mpr ha

theorem stepLet {n : Option varN}
    (ha : htriple_valid p a e H (POSTv fun u => STAR (set_sep.cond (R u)) J))
    (hb : ∀ z, R z → htriple_valid p b {e with v := nsOptBind n z e.v} J Q) :
    htriple_valid p (Let n a b) e H Q := by
  intro s i k hs hi
  obtain ⟨r,j,g,u,h3,hj,he⟩ := ha s i k hs hi
  cases r <;> try exact False.elim hj.2
  rename_i z
  obtain ⟨m,t,ht,hty,hx,rfl⟩ := he
  obtain ⟨_,w,hw,⟨rfl,hz⟩,hj⟩ := hj
  have eq := (SPLIT_emp1 _ _).mp hw
  subst w
  obtain ⟨r,w,d,u,hu,hw,hr⟩ := hb z hz t _ _ (joinFrame h3) hj
  refine ⟨r,w,_,u,dropFrame h3.2.2.1 hu,hw,?_⟩
  refine shiftRun (exprStable (s := t) (e := {e with v := nsOptBind n z e.v}) (a := b))
    m t.clock hty hx ?_ hr
  intro l
  have hstep := evaluate_add_to_clock_lemma l [a] {s with clock := m} t _ e ht (by simp)
  simp only [exprRun,evaluate_ck,Nat.add_comm l]
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,hstep]
  rfl

theorem branch {P : Prop} (hx : val e c = some (Boolv P))
    (ht : P → htriple_valid p a e H Q) (hf : ¬ P → htriple_valid p b e H Q) :
    htriple_valid p (ast.If c a b) e H Q := by
  rw [valEq] at hx
  by_cases h : P
  · refine validOfEval ?_ (ht h)
    intro s
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hx]
    dsimp only [HD]
    rw [show do_if (Boolv P) a b = some a by simp [do_if,h]]
  · refine validOfEval ?_ (hf h)
    intro s
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hx]
    dsimp only [HD]
    rw [show do_if (Boolv P) a b = some b by simp [do_if,h,Boolv]]

theorem pureStar {P : Prop} {i : heap} (hp : P) (hi : H i) :
    STAR (set_sep.cond P) H i :=
  ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,hp⟩,hi⟩

theorem starPure {P : Prop} {i : heap} (hi : H i) (hp : P) :
    STAR H (set_sep.cond P) i :=
  ⟨i,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hi,rfl,hp⟩

theorem evalCon {n : «namespace».id modN conN} {xs : List exp} {vs : List v} {st : stamp}
    (hx : vals e xs = some vs) (hc : getName e.c n = some (xs.length,st))
    (s : state φ) : evaluate s e [Con (some n) xs] = (s,Rval [Conv (some st) vs]) := by
  rw [valsEq] at hx
  rw [getEq] at hc
  rw [evaluate,if_pos (by simp [do_con_check,hc,LENGTH]),exp2v_list_REVERSE _ _ _ _ hx]
  simp [REVERSE,build_conv,hc]

theorem conVal {n : «namespace».id modN conN} {xs : List exp} {vs : List v} {st : stamp}
    (hx : vals e xs = some vs) (hc : getName e.c n = some (xs.length,st))
    (hq : ∀ i, H i → Q (.Val (Conv (some st) vs)) i) :
    htriple_valid p (Con (some n) xs) e H Q := by
  intro s i k hs hi
  exact ⟨_,i,EMPTY,_,splitEmpty hs,hq i hi,s.clock,s,evalCon hx hc s,rfl,rfl,rfl⟩

theorem conLet {m : Option varN} {n : «namespace».id modN conN} {xs : List exp}
    {vs : List v} {st : stamp} (hx : vals e xs = some vs)
    (hc : getName e.c n = some (xs.length,st))
    (hb : htriple_valid p b {e with v := nsOptBind m (Conv (some st) vs) e.v} H Q) :
    htriple_valid p (Let m (Con (some n) xs) b) e H Q := by
  refine stepLet (R := fun z => z = Conv (some st) vs) (J := H)
    (conVal hx hc fun i hi => pureStar rfl hi) ?_
  rintro _ rfl
  exact hb

theorem primVal {o : op} {xs : List exp} {vs : List v} {z : v}
    (hx : vals e xs = some vs)
    (ho : o ≠ Opapp ∧ o ≠ ThunkOp ForceThunk ∧ o ≠ ast.Eval ∧ o ≠ PtrEq)
    (hd : ∀ s : state φ, do_app (s.refs,s.ffi) o vs = some ((s.refs,s.ffi),Rval z)) :
    htriple_valid p (App o xs) e H (POSTv fun u => STAR (set_sep.cond (u = z)) H) := by
  rw [valsEq] at hx
  intro s i k hs hi
  exact primitive (s := s) (rs := s.refs) hx hs (pureStar rfl hi) ho (hd s)

theorem genShift (f : Nat → α) (n l : Nat) :
    GENLIST (f ∘ FUNPOW Nat.succ n) (l+1) =
    f n :: GENLIST (f ∘ FUNPOW Nat.succ (n+1)) l := by
  have shift : ∀ k x, FUNPOW Nat.succ k x = x + k := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [FUNPOW,ih]; omega
  induction l with
  | zero => simp [GENLIST,SNOC,shift]
  | succ l ih =>
    rw [GENLIST,ih,GENLIST]
    simp [SNOC,shift,Nat.add_comm,Nat.add_left_comm]

variable {s t : state φ}
theorem callEvalStep {x f : v} {m : Nat} {env : sem_env v} {body : exp}
    (hx : ∀ st : state φ, evaluate st e [b] = (st,Rval [x])) (hf : exprRun s e a m = (t,Rval [f]))
    (hop : do_opapp [f,x] = some (env,body)) (l : Nat) :
    exprRun s e (App Opapp [a,b]) (l+(m+1)) = exprRun t env body (l+t.clock) := by
  have hd := exprStable.1 _ _ _ (l+1) hf (by simp)
  rw [show m+(l+1) = l+(m+1) by omega] at hd
  unfold exprRun evaluate_ck at *
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,show REVERSE [a,b] = [b,a] from rfl,
    evaluate_cons,hx]
  simp only [List.cons_append,List.nil_append,if_true]
  rw [hd]
  dsimp only
  rw [show REVERSE [x,f] = [f,x] from rfl,hop]
  simp [dec_clock,Nat.add_comm]

theorem callPair (ha : app p f [x,y] H Q) (hx : vals e [a,b] = some [f,x])
    (hy : ∀ st : state φ, evaluate st e [c] = (st,Rval [y])) :
    htriple_valid p (App Opapp [App Opapp [a,b],c]) e H Q := by
  have h : htriple_valid p (App Opapp [a,b]) e H (POSTv fun z => SEP_EXISTS fun K =>
      STAR K (set_sep.cond (app p z [y] K Q))) := by
    refine call1 (vs := [x]) (f := f) ?_ hx
    exact ha
  intro s i k hs hi
  obtain ⟨r,j,g,u,h3,hj,he⟩ := h s i k hs hi
  cases r <;> try exact False.elim hj.2
  obtain ⟨m,t,ht,hty,hex,rfl⟩ := he
  obtain ⟨J,u,w,huw,hju,rfl,hap⟩ := hj
  have uj := (SPLIT_emp2 _ _).mp huw
  subst u
  rw [app] at hap
  obtain ⟨env,body,r,w,d,h,h3',hop,hq,he⟩ := hap _ _ _ (joinFrame h3) hju
  exact ⟨r,w,_,h,dropFrame h3.2.2.1 h3',hq,
    shiftRun (exprStable (s := t) (e := env) (a := body)) (m+1) t.clock hty hex
      (callEvalStep hy (a := App Opapp [a,b]) (m := m) ht hop) he⟩

abbrev nilTag := TypeStamp (mlit "[]") 1 0
abbrev consTag := TypeStamp (mlit "::") 1 1
abbrev nilVal := Conv (some nilTag) []
abbrev consVal (x y : v) := Conv (some consTag) [x,y]

theorem matchNil {m n : varN}
    (hx : val e c = some nilVal)
    (hl : getName e.c (Short (mlit "[]")) = some (0,nilTag))
    (hr : getName e.c (Short (mlit "::")) = some (2,consTag))
    (h : htriple_valid p a {e with v := nsAppend (alist_to_ns []) e.v} H Q) :
    htriple_valid p (Mat c [(Pcon (some (Short (mlit "[]"))) [],a),
      (Pcon (some (Short (mlit "::"))) [Pvar m,Pvar n],b)]) e H Q := by
  rw [valEq] at hx
  rw [getEq] at hl hr
  refine validOfEval ?_ h
  intro s
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hx]
  simp [HD,MAP,can_pmatch_all,pmatch,pmatch_list,hl,hr,nilVal,nilTag,consTag,
    same_type,same_ctor,LENGTH,evaluate_match,ALL_DISTINCT,pat_bindings,pats_bindings]

theorem matchCons {m n : varN}
    (hx : val e c = some (consVal x y))
    (hl : getName e.c (Short (mlit "[]")) = some (0,nilTag))
    (hr : getName e.c (Short (mlit "::")) = some (2,consTag))
    (hne : m ≠ n)
    (h : htriple_valid p b {e with v := nsAppend (alist_to_ns [(n,y),(m,x)]) e.v} H Q) :
    htriple_valid p (Mat c [(Pcon (some (Short (mlit "[]"))) [],a),
      (Pcon (some (Short (mlit "::"))) [Pvar m,Pvar n],b)]) e H Q := by
  rw [valEq] at hx
  rw [getEq] at hl hr
  refine validOfEval ?_ h
  intro s
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hx]
  simp [HD,MAP,can_pmatch_all,pmatch,pmatch_list,hl,hr,consVal,nilTag,consTag,
    same_type,same_ctor,LENGTH,evaluate_match,ALL_DISTINCT,pat_bindings,pats_bindings,Ne.symm hne]

end Aux.M6PartD
