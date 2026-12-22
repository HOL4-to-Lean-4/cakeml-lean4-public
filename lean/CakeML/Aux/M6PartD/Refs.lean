import CakeML.Aux.M6PartD.Bounds
noncomputable section
namespace Aux.M6PartD
open HOL mlstring ast «namespace» semanticPrimitives set_sep cfHeapsBase cfStore cfApp
open evaluate evaluateProps cf cfNormalise Classical Aux.M5PartD
open ml_translator hiding Eq And
variable {α β γ φ : Type} {p : ffi_proj φ} {e : sem_env v} {a b c : exp}
  {f x y : v} {H J : hprop} {Q : res → hprop} {U : v → hprop}

theorem numLess (p : ffi_proj φ) (H : hprop) (n m : Nat) :
    app p mlbasicsProg.lt_v [NUM_v n,NUM_v m] H
      (POSTv fun u => STAR (set_sep.cond (u = Boolv (n < m))) H) := by
  unfold mlbasicsProg.lt_v
  apply moreArg
  apply lastArg
  refine primVal (vs := [NUM_v n,NUM_v m]) rfl (by simp) ?_
  intro s
  delta do_app
  simp [NUM_v,do_test,dest_Litv,int_cmp]

theorem newRef (x : v) (hx : val e a = some x) :
    htriple_valid p (App Opref [a]) e H (POSTv fun r => STAR (REF r x) H) := by
  rw [valEq] at hx
  intro s i k hs hi
  obtain ⟨j,hj,hnew⟩ := allocCell hs hi (Refv x)
  rw [swapStar] at hnew
  exact primitive (vs := [x]) (z := Loc True (LENGTH s.refs))
    (by simp [exp2v_list,hx]) hj hnew (by simp) rfl

theorem splitCase {I : α → hprop} (h : ∀ x, htriple_valid p a e (I x) Q) :
    htriple_valid p a e (SEP_EXISTS I) Q := by
  rintro s i k hs ⟨z,hz⟩
  exact h z s i k hs hz

theorem pureCase {P : Prop} (h : P → htriple_valid p a e H Q) :
    htriple_valid p a e (STAR (set_sep.cond P) H) Q := by
  rintro s i k hs ⟨_,m,hm,⟨rfl,hp⟩,hi⟩
  exact h hp s i k hs (fromEmp ⟨_,_,hm,rfl,hi⟩)

theorem functionLet {n k : varN}
    (h : htriple_valid p b {e with v := nsBind n (Closure e k a) e.v} H Q) :
    htriple_valid p (Let (some n) (Fun k a) b) e H Q := by
  apply validOfEval _ h
  intro s
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,evaluate]
  rfl

theorem pairMat {m n : varN} (hx : val e a = some (Conv none [x,y])) (hne : n ≠ m)
    (h : htriple_valid p b {e with v := nsAppend (alist_to_ns [(n,y),(m,x)]) e.v} H Q) :
    htriple_valid p (Mat a [(Pcon none [Pvar m,Pvar n],b)]) e H Q := by
  rw [valEq] at hx
  refine validOfEval ?_ h
  intro s
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hx]
  simp [HD,MAP,can_pmatch_all,pmatch,pmatch_list,LENGTH,evaluate_match,ALL_DISTINCT,
    pat_bindings,pats_bindings,hne]

theorem relRep {A : α → β → Prop} {x : α} {y : β} (n : Nat) (h : A x y) :
    LIST_REL A (REPLICATE n x) (REPLICATE n y) := by
  induction n with
  | zero => trivial
  | succ _ ih => exact ⟨h,ih⟩

theorem memRep {n : Nat} {x y : α} (h : y ∈ REPLICATE n x) : y = x := by
  induction n with
  | zero => contradiction
  | succ _ ih => exact (List.mem_cons.mp h).elim id ih

theorem callPure (ha : app p f [y] H Q) (hx : val e a = some f)
    (hy : ∀ st : state φ, evaluate st e [c] = (st,Rval [y])) :
    htriple_valid p (App Opapp [a,c]) e H Q := by
  have h := resultVal (p := p) (H := H) (Q := POSTv fun z => SEP_EXISTS fun K =>
      STAR K (set_sep.cond (app p z [y] K Q))) hx (fun _ hi => ⟨H,starPure hi ha⟩)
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
      (callEvalStep hy (a := a) (m := m) ht hop) he⟩

theorem ifEval {P : Prop} (hx : ∀ s : state φ, evaluate s e [c] = (s,Rval [Boolv P]))
    (ht : P → htriple_valid p a e H Q) (hf : ¬ P → htriple_valid p b e H Q) :
    htriple_valid p (ast.If c a b) e H Q := by
  by_cases h : P
  · refine validOfEval ?_ (ht h)
    intro s
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,hx]
    dsimp only [HD]
    rw [show do_if (Boolv P) a b = some a by simp [do_if,h]]
  · refine validOfEval ?_ (hf h)
    intro s
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,hx]
    dsimp only [HD]
    rw [show do_if (Boolv P) a b = some b by simp [do_if,h,Boolv]]

theorem testZero {xs : List exp} (n : Nat) (hx : vals e xs = some [NUM_v n,NUM_v 0])
    (s : state φ) : evaluate s e [App (Test Equal IntT) xs] = (s,Rval [Boolv (n = 0)]) := by
  rw [valsEq] at hx
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_list_REVERSE _ _ _ _ hx]
  have hd : do_app (s.refs,s.ffi) (Test Equal IntT) [NUM_v n,NUM_v 0] =
      some ((s.refs,s.ffi),Rval (Boolv (n = 0))) := by
    delta do_app
    simp [NUM_v,do_test,do_eq,lit_same_type,check_type]
  simp [REVERSE,hd,list_result]

theorem evalPred {xs : List exp} (n : Nat) (hx : vals e xs = some [NUM_v (n+1),NUM_v 1])
    (s : state φ) : evaluate s e [App (Arith Sub IntT) xs] = (s,Rval [NUM_v n]) := by
  rw [valsEq] at hx
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_list_REVERSE _ _ _ _ hx]
  have hd : do_app (s.refs,s.ffi) (Arith Sub IntT) [NUM_v (n+1),NUM_v 1] =
      some ((s.refs,s.ffi),Rval (NUM_v n)) := by
    delta do_app
    simp [NUM_v,do_arith,EVERY,check_type,the_Litv_IntLit]
  simp [REVERSE,hd,list_result]

end Aux.M6PartD
