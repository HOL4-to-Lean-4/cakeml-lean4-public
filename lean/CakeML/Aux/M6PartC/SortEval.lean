import CakeML.Aux.M6PartC.Calls
noncomputable section
open Classical HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog Aux.M5PartA
open ml_translator hiding Eq And
namespace Aux.M6PartC
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α : Type} {e : sem_env v} {a b c : exp} {x y z f : v} {P Q : v → Prop}

abbrev Stores := store v → Prop
variable {S T U : Stores}

def X (e : sem_env v) (a : exp) (S T : Stores) (P : v → Prop) :=
  ∀ rs po, S rs → ∃ x ts p, eval_rel (build_state rs po) e a (build_state ts p) x ∧ T ts ∧ P x

def Y (S T : Stores) (P : v → Prop) (x f : v) :=
  ∃ e a, do_opapp [f,x] = some (e,a) ∧ X e a S T P

theorem xLet {n : Option varN} (h : X e a S T P)
    (g : ∀ x, P x → X {e with v := nsOptBind n x e.v} b T U Q) : X e (Let n a b) S U Q := by
  intro rs po hs
  obtain ⟨x,t,p,hx,ht,hp⟩ := h rs po hs
  obtain ⟨z,u,q,⟨_,j,k,hz⟩,hu,hq⟩ := g x hp t p ht
  obtain ⟨i,hi⟩ := run hx j
  refine ⟨z,u,q,⟨rfl,i,k,?_⟩,hu,hq⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1,hi]
  exact hz

theorem xIf {p : Prop} (h : X e a S S (BOOL p))
    (yes : p → X e b S T Q) (no : ¬p → X e c S T Q) : X e (If a b c) S T Q := by
  intro rs po hs
  obtain ⟨_,t,r,hx,ht,rfl⟩ := h rs po hs
  have step : ∃ d, do_if (BOOL_v p) b c = some d ∧ X e d S T Q := by
    by_cases hp : p
    · exact ⟨b,by simp [BOOL_v,do_if,hp],yes hp⟩
    · exact ⟨c,by simp [BOOL_v,do_if,hp,Ne.symm boolNe],no hp⟩
  obtain ⟨d,hd,k⟩ := step
  obtain ⟨z,u,q,⟨_,j,l,hz⟩,hu,hq⟩ := k t r ht
  obtain ⟨i,hi⟩ := run hx j
  refine ⟨z,u,q,⟨rfl,i,l,?_⟩,hu,hq⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.1,hi]
  simp only [HD,hd,hz]

theorem xApp (g : X e a S S (Y S T P x)) (h : X e b S S (fun y => y = x)) :
    X e (App Opapp [a,b]) S T P := by
  intro rs po hs
  obtain ⟨_,t,r,hx,ht,rfl⟩ := h rs po hs
  obtain ⟨f,u,q,hf,hu,env,body,hd,k⟩ := g t r ht
  obtain ⟨z,w,p,⟨_,j,l,hz⟩,hw,hp⟩ := k u q hu
  obtain ⟨i,hi⟩ := consRun hx (run hf) (j+1)
  refine ⟨z,w,p,⟨rfl,i,l,?_⟩,hw,hp⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.1]
  simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,hi,
    if_true,hd,Nat.succ_ne_zero,if_false]
  exact hz

theorem xVar {n : «namespace».id modN varN} (hx : P x) (h : lookup e.v n = some x) :
    X e (Var n) S S P := by
  intro rs po hs
  exact ⟨x,rs,po,⟨rfl,0,0,cfNormalise.exp2v_evaluate _ _ _ _ ((lookup_eq _ _).trans h)⟩,hs,hx⟩

theorem xFun {n : varN} (h : P (Closure e n a)) : X e (Fun n a) S S P := by
  intro rs po hs
  exact ⟨_,rs,po,⟨rfl,0,0,evaluate_def.2.2.2.2.2.2.2.1 _ _ _ _⟩,hs,h⟩

theorem yFun {n : varN} (h : X {e with v := nsBind n x e.v} a S T P) :
    Y S T P x (Closure e n a) := ⟨_,_,rfl,h⟩

theorem yRec {n m : varN}
    (h : X {e with v := nsBind n x (build_rec_env [(m,n,a)] e e.v)} a S T P) :
    Y S T P x (Recclosure e [(m,n,a)] m) :=
  ⟨_,_,by simp [do_opapp,find_recfun,ALL_DISTINCT,MAP],h⟩

theorem xRec {n m : varN}
    (h : X {e with v := build_rec_env [(m,n,a)] e e.v} b S T P) :
    X e (Letrec [(m,n,a)] b) S T P := by
  intro rs po hs
  obtain ⟨x,t,p,⟨_,j,l,hx⟩,ht,hp⟩ := h rs po hs
  refine ⟨x,t,p,⟨rfl,j,l,?_⟩,ht,hp⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  simpa [ALL_DISTINCT,MAP] using hx

theorem xUnit : X e (Con none []) S S (UNIT_TYPE ()) := by
  intro rs po hs
  refine ⟨Conv none [],rs,po,⟨rfl,0,0,?_⟩,hs,rfl⟩
  simp [evaluate_def.2.2.2.2.2.1,do_con_check,REVERSE,evaluate_def.1,build_conv]

def StableStore (S : Stores) := ∀ rs more, S rs → S (rs ++ more)

theorem liftX (h : Eval e a P) (g : StableStore S) : X e a S S P := by
  intro rs po hs
  obtain ⟨z,m,q,hz,hp⟩ := h rs po
  exact ⟨z,_,q,hz,g _ _ hs,hp⟩

theorem see {n : «namespace».id modN varN} (hx : P x) (h : lookup e.v n = some x) :
    Eval e (Var n) P := varIff.mpr ⟨x,(lookup_eq _ _).trans h,hx⟩

theorem numSee {n : «namespace».id modN varN} {m : Nat} (h : lookup e.v n = some (NUM_v m)) :
    Eval e (Var n) (NUM m) := see (x := NUM_v m) rfl h


variable {A : α → v → Prop} {r : store v} {xs : List α} {m : Nat}

def heapArr (r : store v) (A : α → v → Prop) (xs : List α) : Stores :=
  fun s => ∃ vs rest, LIST_REL A xs vs ∧
    s = r ++ (Varray [] :: Refv (Loc True (r.length+2)) :: Varray vs :: rest)

theorem stableArr : StableStore (heapArr r A xs) := by
  rintro _ more ⟨vs,rest,h,rfl⟩
  exact ⟨vs,rest ++ more,h,by simp⟩

theorem elAt (r : store v) (s : store v) (x : store_v v) :
    EL r.length (r ++ x::s) = x := by induction r <;> simp [EL,HD,TL, *]

theorem updAt (r : store v) (s : store v) (x y : store_v v) :
    LUPDATE y r.length (r ++ x::s) = r ++ y::s := by induction r <;> simp [LUPDATE, *]

theorem lookupAt (r : store v) (s : store v) (x : store_v v) :
    store_lookup r.length (r ++ x::s) = some x := by simp [store_lookup,LENGTH,elAt]

theorem assignAt (r : store v) (s : store v) (x y : store_v v) (h : store_v_same_type x y) :
    store_assign r.length y (r ++ x::s) = some (r ++ y::s) := by
  simp [store_assign,LENGTH,elAt,h,updAt]

theorem xOp {o : ast.op} {es : List exp} {vs : List v}
    (reg : Regular o)
    (h : ∀ rs po, S rs → ∃ t p, Runs (build_state rs po) e es.reverse (build_state t p) vs.reverse ∧ S t)
    (g : ∀ rs, S rs → ∃ x ts, T ts ∧ P x ∧ ∀ ff : ffi.ffi_state Unit,
      do_app (rs,ff) o vs = some ((ts,ff),Rval x)) : X e (App o es) S T P := by
  intro rs po hs
  obtain ⟨t,p,ht,hst⟩ := h rs po hs
  obtain ⟨z,u,hu,hz,hd⟩ := g t hst
  obtain ⟨k,hk⟩ := ht 0
  refine ⟨z,u,p,⟨rfl,k,0,?_⟩,hu,hz⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.1]
  simp only [REVERSE,hk,if_neg reg.1,if_neg reg.2.1,if_neg reg.2.2.1,if_neg reg.2.2.2,
    List.reverse_reverse]
  simp only [build_state,hd,list_result]

theorem op1 {o : ast.op} (reg : Regular o)
    (ha : X e a S S (fun t => t = x))
    (g : ∀ rs, S rs → ∃ x' ts, T ts ∧ P x' ∧ ∀ ff : ffi.ffi_state Unit,
      do_app (rs,ff) o [x] = some ((ts,ff),Rval x')) : X e (App o [a]) S T P := by
  apply xOp reg _ g
  intro rs po hs
  obtain ⟨w,rs,po,ra,hs,eq⟩ := ha rs po hs
  subst_vars
  exact ⟨_,_,run ra,hs⟩

theorem op2 {o : ast.op} (reg : Regular o)
    (ha : X e a S S (fun t => t = x))
    (hb : X e b S S (fun t => t = y))
    (g : ∀ rs, S rs → ∃ x' ts, T ts ∧ P x' ∧ ∀ ff : ffi.ffi_state Unit,
      do_app (rs,ff) o [x,y] = some ((ts,ff),Rval x')) : X e (App o [a,b]) S T P := by
  apply xOp reg _ g
  intro rs po hs
  obtain ⟨w,rs,po,rb,hs,eq⟩ := hb rs po hs
  obtain ⟨w,rs,po,ra,hs,eq⟩ := ha rs po hs
  subst_vars
  exact ⟨_,_,consRun rb (run ra),hs⟩

theorem op3 {o : ast.op} (reg : Regular o)
    (ha : X e a S S (fun t => t = x))
    (hb : X e b S S (fun t => t = y))
    (hc : X e c S S (fun t => t = z))
    (g : ∀ rs, S rs → ∃ x' ts, T ts ∧ P x' ∧ ∀ ff : ffi.ffi_state Unit,
      do_app (rs,ff) o [x,y,z] = some ((ts,ff),Rval x')) : X e (App o [a,b,c]) S T P := by
  apply xOp reg _ g
  intro rs po hs
  obtain ⟨w,rs,po,rc,hs,eq⟩ := hc rs po hs
  obtain ⟨w,rs,po,rb,hs,eq⟩ := hb rs po hs
  obtain ⟨w,rs,po,ra,hs,eq⟩ := ha rs po hs
  subst_vars
  exact ⟨_,_,consRun rc (consRun rb (run ra)),hs⟩

theorem derefArr {n : «namespace».id modN varN}
    (h : lookup e.v n = some (Loc True (r.length+1))) :
    X e (App Opderef [Var n]) (heapArr r A xs) (heapArr r A xs)
      (fun v => v = Loc True (r.length+2)) := by
  apply op1 (by simp [Regular]) (xVar rfl h)
  rintro _ ⟨vs,t,hl,rfl⟩
  refine ⟨_,_,⟨vs,t,hl,rfl⟩,rfl,fun ff => ?_⟩
  have hlk := lookupAt (r ++ [Varray []]) (Varray vs :: t) (Refv (Loc True (r.length+2)))
  simp only [List.length_append,List.length_cons,List.length_nil,List.append_assoc,List.cons_append,List.nil_append] at hlk
  generalize hst : (r ++ Varray [] :: Refv (Loc True (r.length+2)) :: Varray vs :: t) = s at *
  change (match store_lookup (r.length+1) s with
    | some (Refv x) => some ((s,ff),Rval x)
    | _ => none) = _
  rw [hlk]

theorem arrLookup (r : store v) (vs : List v) (t : store v) :
    store_lookup (r.length+2) (r ++ Varray [] :: Refv (Loc True (r.length+2)) :: Varray vs :: t) =
      some (Varray vs) := by
  simpa using lookupAt (r ++ [Varray [],Refv (Loc True (r.length+2))]) t (Varray vs)

theorem arrRead [Nonempty α] {n : «namespace».id modN varN}
    (h : lookup e.v n = some (Loc True (r.length+1))) (hi : Eval e a (NUM m))
    (hm : m < xs.length) :
    X e (App Asub [App Opderef [Var n],a]) (heapArr r A xs) (heapArr r A xs) (A (EL m xs)) := by
  apply op2 (by simp [Regular]) (derefArr h) (liftX hi stableArr)
  rintro _ ⟨vs,t,hl,rfl⟩
  refine ⟨_,_,⟨vs,t,hl,rfl⟩,listEl hl hm,fun ff => ?_⟩
  have hlt : m < vs.length := by rw [← listLen hl]; exact hm
  have hk := arrLookup r vs t
  generalize hst : (r ++ Varray [] :: Refv (Loc True (r.length+2)) :: Varray vs :: t) = s at *
  change (match store_lookup (r.length+2) s with
    | some (Varray us) =>
      if (m : Int) < 0 then some ((s,ff),Rerr (Rraise sub_exn_v))
      else if Num (ABS (I (m : Int))) ≥ LENGTH us then some ((s,ff),Rerr (Rraise sub_exn_v))
      else some ((s,ff),Rval (EL (Num (ABS (I (m : Int)))) us))
    | _ => none) = _
  simp [hk,I,ABS,numCast,LENGTH,show ¬ (m : Int) < 0 by omega,Nat.not_le.mpr hlt]


theorem updateRel {vs : List v} {i : Nat} {x : α} {y : v} (hy : A x y) (hl : LIST_REL A xs vs) :
    LIST_REL A (LUPDATE x i xs) (LUPDATE y i vs) := by
  induction xs generalizing i vs with
  | nil => cases vs <;> simp_all [LIST_REL,LUPDATE]
  | cons u us ih =>
    cases vs with
    | nil => simp [LIST_REL] at hl
    | cons w ws =>
      rw [LIST_REL] at hl
      cases i
      · exact ⟨hy,hl.2⟩
      · exact ⟨hl.1,ih hl.2⟩

theorem arrWrite {n : «namespace».id modN varN} {u : α} {w : v}
    (h : lookup e.v n = some (Loc True (r.length+1))) (hi : Eval e a (NUM m))
    (hv : X e b (heapArr r A xs) (heapArr r A xs) (fun t => t = w)) (hw : A u w)
    (hm : m < xs.length) :
    X e (App Aupdate [App Opderef [Var n],a,b]) (heapArr r A xs)
      (heapArr r A (LUPDATE u m xs)) (UNIT_TYPE ()) := by
  apply op3 (by simp [Regular]) (derefArr h) (liftX hi stableArr) hv
  rintro _ ⟨vs,t,hl,rfl⟩
  refine ⟨Conv none [],_,⟨_,t,updateRel hw hl,rfl⟩,rfl,fun ff => ?_⟩
  have hlt : m < vs.length := by rw [← listLen hl]; exact hm
  have hk := arrLookup r vs t
  have hu := assignAt (r ++ [Varray [],Refv (Loc True (r.length+2))]) t
    (Varray vs) (Varray (LUPDATE w m vs)) (by simp [store_v_same_type])
  simp only [List.length_append,List.length_cons,List.length_nil,List.append_assoc,List.cons_append,List.nil_append] at hu
  generalize hst : (r ++ Varray [] :: Refv (Loc True (r.length+2)) :: Varray vs :: t) = s at *
  change (match store_lookup (r.length+2) s with
    | some (Varray us) =>
      if (m : Int) < 0 then some ((s,ff),Rerr (Rraise sub_exn_v))
      else if Num (ABS (I (m : Int))) ≥ LENGTH us then some ((s,ff),Rerr (Rraise sub_exn_v))
      else match store_assign (r.length+2) (Varray (LUPDATE w (Num (ABS (I (m : Int)))) us)) s with
        | none => none
        | some s' => some ((s',ff),Rval (Conv none []))
    | _ => none) = _
  simp [hk,I,ABS,numCast,LENGTH,show ¬ (m : Int) < 0 by omega,Nat.not_le.mpr hlt,hu]

theorem arrLength {n : «namespace».id modN varN}
    (h : lookup e.v n = some (Loc True (r.length+1))) :
    X e (App Alength [App Opderef [Var n]]) (heapArr r A xs) (heapArr r A xs) (NUM xs.length) := by
  apply op1 (by simp [Regular]) (derefArr h)
  rintro _ ⟨vs,t,hl,rfl⟩
  refine ⟨NUM_v xs.length,_,⟨vs,t,hl,rfl⟩,rfl,fun ff => ?_⟩
  have hk := arrLookup r vs t
  generalize hst : (r ++ Varray [] :: Refv (Loc True (r.length+2)) :: Varray vs :: t) = s at *
  change (match store_lookup (r.length+2) s with
    | some (Varray us) => some ((s,ff),Rval (Litv (IntLit (int_of_num (LENGTH us)))))
    | _ => none) = _
  rw [hk,listLen hl]
  rfl

theorem compareX {cmp : α → α → Prop} {x y : α} {xv yv cv : v} {i j k : «namespace».id modN varN}
    (hc : Arrow A (Arrow A BOOL) cmp cv) (hx : A x xv) (hy : A y yv)
    (hi : lookup e.v i = some cv) (hj : lookup e.v j = some xv) (hk : lookup e.v k = some yv) :
    X e (App Opapp [App Opapp [Var i,Var j],Var k]) (heapArr r A xs) (heapArr r A xs) (BOOL (cmp x y)) :=
  liftX (Eval_Arrow _ _ _ _ _ _ y (Eval_Arrow _ _ _ _ _ _ x (see hc hi) (see hx hj)) (see hy hk)) stableArr


def listEnv (e : sem_env v) :=
  lookup e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0) ∧
  lookup e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1)

def nilV := Conv (some (TypeStamp (mlit "[]") 1 0)) []
def consV (y z : v) := Conv (some (TypeStamp (mlit "::") 1 1)) [y,z]

theorem xNil (h : listEnv e) (hp : P nilV) :
    X e (Con (some (Short (mlit "[]"))) []) S S P := by
  intro rs po hs
  refine ⟨nilV,rs,po,⟨rfl,0,0,?_⟩,hs,hp⟩
  have ht := (lookup_eq _ _).trans h.1
  simp [evaluate_def.2.2.2.2.2.1,do_con_check,REVERSE,evaluate_def.1,build_conv,ht,nilV]

theorem xCons {i j : «namespace».id modN varN} (h : listEnv e) (hp : P (consV y z))
    (hi : lookup e.v i = some y) (hj : lookup e.v j = some z) :
    X e (Con (some (Short (mlit "::"))) [Var i,Var j]) S S P := by
  intro rs po hs
  refine ⟨_,rs,po,⟨rfl,0,0,?_⟩,hs,hp⟩
  have ht := (lookup_eq _ _).trans h.2
  simp [evaluate_def.2.2.2.2.2.1,do_con_check,REVERSE,evaluate_def.2.1,
    evaluate_def.2.2.2.2.2.2.1,build_conv,ht,consV,HD,(lookup_eq _ _).trans hi,(lookup_eq _ _).trans hj]

theorem matNil {u j k : mlstring} (h : listEnv e)
    (hv : lookup e.v (Short u) = some nilV)
    (hj : j ≠ k)
    (ht : X e a S T P) :
    X e (Mat (Var (Short u)) [(Pcon (some (Short (mlit "[]"))) [],a),
      (Pcon (some (Short (mlit "::"))) [Pvar j,Pvar k],b)]) S T P := by
  intro rs po hs
  obtain ⟨x,t,p,⟨_,l,o,hx⟩,ht,hp⟩ := ht rs po hs
  refine ⟨x,t,p,⟨rfl,l,o,?_⟩,ht,hp⟩
  have eq : nsAppend (alist_to_ns []) e.v = e.v := by cases e.v; rfl
  have ev := cfNormalise.exp2v_evaluate (Var (Short u)) e
    {(build_state rs po) with clock := l} _ ((lookup_eq _ _).trans hv)
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1,ev]
  simpa [nilV,eq,can_pmatch_all,MAP,HD,pmatch,pmatch_list,lookup_eq,h.1,h.2,same_type,same_ctor,
    LENGTH,evaluate_match_def.2,pat_bindings,pats_bindings,ALL_DISTINCT] using hx

theorem matCons {u j k : mlstring} (h : listEnv e)
    (hv : lookup e.v (Short u) = some (consV y z))
    (hj : j ≠ k)
    (ht : X {e with v := nsAppend (alist_to_ns [(k,z),(j,y)]) e.v} b S T P) :
    X e (Mat (Var (Short u)) [(Pcon (some (Short (mlit "[]"))) [],a),
      (Pcon (some (Short (mlit "::"))) [Pvar j,Pvar k],b)]) S T P := by
  intro rs po hs
  obtain ⟨x,t,p,⟨_,l,o,hx⟩,ht,hp⟩ := ht rs po hs
  refine ⟨x,t,p,⟨rfl,l,o,?_⟩,ht,hp⟩
  have eq : nsAppend (alist_to_ns []) e.v = e.v := by cases e.v; rfl
  have ev := cfNormalise.exp2v_evaluate (Var (Short u)) e
    {(build_state rs po) with clock := l} _ ((lookup_eq _ _).trans hv)
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1,ev]
  simpa [consV,can_pmatch_all,MAP,HD,pmatch,pmatch_list,lookup_eq,h.1,h.2,same_type,same_ctor,
    LENGTH,evaluate_match_def.2,pat_bindings,pats_bindings,ALL_DISTINCT,Ne.symm hj] using hx

theorem xHandle {rows : List (pat × exp)} (h : X e a S T P) : X e (Handle a rows) S T P := by
  intro rs po hs
  obtain ⟨x,t,p,⟨_,l,o,hx⟩,ht,hp⟩ := h rs po hs
  refine ⟨x,t,p,⟨rfl,l,o,?_⟩,ht,hp⟩
  rw [evaluate_def.2.2.2.2.1,hx]

def sameStore (rs : store v) : Stores := fun t => t = rs

theorem newArr (r : store v) :
    X e (App Opref [App AallocEmpty [Con none []]]) (sameStore r)
      (sameStore (r ++ [Varray [],Refv (Loc True r.length)])) (fun x => x = Loc True (r.length+1)) := by
  intro rs po hs
  cases (show rs = r from hs)
  have init (s : state Unit) :
      evaluate s e [App AallocEmpty [Con none []]] =
        ({s with refs := s.refs ++ [Varray []]}, Rval [Loc True s.refs.length]) := by
    rw [evaluate_def.2.2.2.2.2.2.2.2.1]
    simp [REVERSE,evaluate_def.2.2.2.2.2.1,do_con_check,evaluate_def.1,build_conv]
    rfl
  refine ⟨_,r ++ [Varray [],Refv (Loc True r.length)],po,⟨rfl,0,0,?_⟩,rfl,rfl⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.1]
  simp [REVERSE,init]
  have he (s : store v) (ff : ffi.ffi_state Unit) (x : v) :
      do_app (s,ff) Opref [x] = some ((s ++ [Refv x],ff),Rval (Loc True s.length)) := rfl
  simp [he,build_state,list_result]


theorem repREL {x : α} {y : v} (h : A x y) (m : Nat) :
    LIST_REL A (REPLICATE m x) (REPLICATE m y) := by
  induction m <;> simp [LIST_REL,REPLICATE,h, *]

def before (r : store v) := r ++ [Varray [],Refv (Loc True r.length)]

theorem makeArr {u : α} {i j : «namespace».id modN varN} {w : v}
    (hk : lookup e.v i = some (Loc True (r.length+1))) (hx : lookup e.v j = some w) (hw : A u w)
    (hn : X e a (sameStore (before r)) (sameStore (before r)) (NUM m)) :
    X e (App Opassign [Var i,App Aalloc [a,Var j]]) (sameStore (before r))
      (heapArr r A (REPLICATE m u)) (UNIT_TYPE ()) := by
  have alloc : X e (App Aalloc [a,Var j]) (sameStore (before r))
      (sameStore (before r ++ [Varray (REPLICATE m w)])) (fun x => x = Loc True (r.length+2)) := by
    apply op2 (by simp [Regular]) hn (xVar rfl hx)
    rintro _ rfl
    refine ⟨_,before r ++ [Varray (REPLICATE m w)],rfl,rfl,fun ff => ?_⟩
    change (if (m : Int) < 0 then some ((before r,ff),Rerr (Rraise sub_exn_v)) else
      some ((before r ++ [Varray (REPLICATE (Num (ABS (I (m : Int)))) w)],ff),
        Rval (Loc True (before r).length))) = _
    simp [before,I,ABS,numCast,show ¬ (m : Int) < 0 by omega]
  intro rs po hs
  obtain ⟨_,t,p,hh,ht,rfl⟩ := alloc rs po hs
  have hv := cfNormalise.exp2v_evaluate (Var i) e (build_state t p) _ ((lookup_eq _ _).trans hk)
  have ev : eval_rel (build_state t p) e (Var i) (build_state t p) (Loc True (r.length+1)) :=
    ⟨rfl,0,0,hv⟩
  obtain ⟨k,hk'⟩ := consRun hh (run ev) 0
  let vs := REPLICATE m w
  let ts := r ++ [Varray [],Refv (Loc True (r.length+2)),Varray vs]
  have hd (ff : ffi.ffi_state Unit) :
      do_app (t,ff) Opassign [Loc True (r.length+1),Loc True (r.length+2)] =
        some ((ts,ff),Rval (Conv none [])) := by
    change (match store_assign (r.length+1) (Refv (Loc True (r.length+2))) t with
      | some s' => some ((s',ff),Rval (Conv none [])) | none => none) = _
    have tt : t = before r ++ [Varray vs] := ht
    have hu := assignAt (r ++ [Varray []]) [Varray vs] (Refv (Loc True r.length))
      (Refv (Loc True (r.length+2))) (by simp [store_v_same_type])
    simp [tt,before,ts] at hu ⊢
    rw [hu]
  refine ⟨Conv none [],ts,p,⟨rfl,k,0,?_⟩,⟨_,[],repREL hw m,rfl⟩,rfl⟩
  rw [evaluate_def.2.2.2.2.2.2.2.2.1]
  simp [REVERSE,hk']
  simp [build_state,hd,list_result]

theorem xNumAdd {i j : Nat} (h : X e a S S (NUM i)) (g : X e b S S (NUM j)) :
    X e (App (Arith ast.Add IntT) [a,b]) S S (NUM (i+j)) := by
  apply op2 (by simp [Regular]) h g
  intro rs hs
  refine ⟨NUM_v (i+j),rs,hs,rfl,fun ff => ?_⟩
  simp [arithApp,NUM_v,do_arith,EVERY,check_type,the_Litv_IntLit]

theorem xLit (m : Nat) : X e (Lit (IntLit m)) S S (NUM m) := by
  intro rs po hs
  exact ⟨_,rs,po,⟨rfl,0,0,evaluate_def.2.2.1 _ _ _⟩,hs,rfl⟩

theorem xMono (h : X e a S T P) (g : ∀ t, T t → U t) : X e a S U P := by
  intro rs po hs
  obtain ⟨x,t,p,hx,ht,hp⟩ := h rs po hs
  exact ⟨x,t,p,hx,g _ ht,hp⟩

theorem xAnd {p q : Prop} (hp : Eval e a (BOOL p)) (hq : Eval e b (BOOL q)) :
    Eval e (Log Andalso a b) (BOOL (p ∧ q)) := by
  apply logEval hp
  rintro _ rfl
  by_cases h : p
  · left; simp [h,BOOL_v,do_log,hq]
  · right; simp [h,BOOL_v,do_log,BOOL,Ne.symm boolNe]

theorem xArg {n : «namespace».id modN varN} (h : lookup e.v n = some x) :
    X e (Var n) S S (fun t => t = x) := xVar rfl h


def successV (x : v) := Conv (some (TypeStamp (mlit "M_success") 5 0)) [x]

def successC (e : sem_env v) :=
  lookup e.c (Short (mlit "M_success")) = some (1,TypeStamp (mlit "M_success") 5 0)

theorem xSuccess (hc : successC e) (h : X e a S T P) :
    X e (Con (some (Short (mlit "M_success"))) [a]) S T
      (fun z => ∃ x, z = successV x ∧ P x) := by
  intro rs po hs
  obtain ⟨x,t,p,⟨_,l,o,hx⟩,ht,hp⟩ := h rs po hs
  refine ⟨successV x,t,p,⟨rfl,l,o,?_⟩,ht,x,rfl,hp⟩
  have he := (lookup_eq _ _).trans hc
  rw [evaluate_def.2.2.2.2.2.1]
  simp [do_con_check,REVERSE,build_conv,he,hx,successV]

theorem xResult {u : mlstring} (hc : successC e)
    (h : X e a S T (fun z => ∃ x, z = successV x ∧ P x)) :
    X e (Mat a [(Pcon (some (Short (mlit "M_success"))) [Pvar u],Var (Short u))]) S T P := by
  intro rs po hs
  obtain ⟨z,t,p,⟨_,l,o,hx⟩,ht,x,rfl,hp⟩ := h rs po hs
  refine ⟨x,t,p,⟨rfl,l,o,?_⟩,ht,hp⟩
  have he := (lookup_eq _ _).trans hc
  have hv : nsLookup (nsAppend (alist_to_ns [(u,x)]) e.v) (Short u) = some x := by
    cases e.v; simp [alist_to_ns,nsAppend,nsLookup,ALOOKUP]
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1,hx]
  simp [successV,can_pmatch_all,MAP,HD,pmatch,pmatch_list,he,same_type,same_ctor,
    LENGTH,evaluate_match_def.2,pat_bindings,pats_bindings,ALL_DISTINCT,
    evaluate_def.2.2.2.2.2.2.1,hv]

end Aux.M6PartC
