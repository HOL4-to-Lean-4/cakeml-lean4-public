import CakeML.Aux.M6PartD.BuildArray

noncomputable section
namespace Aux.M6PartD
open HOL mlstring ast «namespace» semanticPrimitives set_sep cfHeapsBase cfStore cfApp
open evaluate evaluateProps cf cfNormalise Classical Aux.M5PartD ArrayProg
open ml_translator hiding Eq And
variable {α β γ φ : Type} {p : ffi_proj φ} {e : sem_env v} {a b c : exp}
  {f x y : v} {H J : hprop} {Q : res → hprop} {U : v → hprop}

theorem handleVal (ha : htriple_valid p a e H (POSTv U)) :
    htriple_valid p (Handle a [(Pany,b)]) e H (POSTv U) := by
  intro s i k hs hi
  obtain ⟨r,j,g,u,h3,hj,he⟩ := ha s i k hs hi
  cases r <;> try exact False.elim hj.2
  rename_i z
  obtain ⟨m,t,ht,hty,hx,hp⟩ := he
  refine ⟨.Val z,j,g,u,h3,hj,m,t,?_,hty,hx,hp⟩
  unfold evaluate_ck at *
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,ht]

theorem handleErr (ha : htriple_valid p a e H (POSTe (fun _ => J)))
    (hb : htriple_valid p b {e with v := nsAppend (alist_to_ns []) e.v} J Q) :
    htriple_valid p (Handle a [(Pany,b)]) e H Q := by
  intro s i k hs hi
  obtain ⟨r,j,g,u,h3,hj,he⟩ := ha s i k hs hi
  cases r <;> try exact False.elim hj.2
  rename_i z
  obtain ⟨m,t,ht,hty,hx,rfl⟩ := he
  obtain ⟨r,w,d,u,hu,hw,hr⟩ := hb t _ _ (joinFrame h3) hj
  refine ⟨r,w,_,u,dropFrame h3.2.2.1 hu,hw,?_⟩
  refine shiftRun (exprStable (s := t) (e := {e with v := nsAppend (alist_to_ns []) e.v}) (a := b))
    m t.clock hty hx ?_ hr
  intro l
  have hstep := evaluate_add_to_clock_lemma l [a] {s with clock := m} t _ e ht (by simp)
  simp only [exprRun,evaluate_ck,Nat.add_comm l]
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,hstep]
  simp [can_pmatch_all,MAP,pmatch,evaluate_match,ALL_DISTINCT,pat_bindings]

theorem letErr {n : Option varN} (ha : htriple_valid p a e H (POSTe (fun _ => J))) :
    htriple_valid p (Let n a b) e H (POSTe (fun _ => J)) := by
  intro s i k hs hi
  obtain ⟨r,j,g,u,h3,hj,he⟩ := ha s i k hs hi
  cases r <;> try exact False.elim hj.2
  rename_i z
  obtain ⟨m,t,ht,hty,hx,hp⟩ := he
  refine ⟨.Exn z,j,g,u,h3,hj,m,t,?_,hty,hx,hp⟩
  unfold evaluate_ck at *
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,ht]

theorem subErr (p : ffi_proj φ) (arr : List v) (av : v) (n : Nat) (hn : arr.length ≤ n) :
    app p Array_sub_v [av,NUM_v n] (ARRAY av arr) (POSTe fun _ => ARRAY av arr) := by
  unfold Array_sub_v
  apply moreArg
  apply lastArg
  intro s i k hs hi
  obtain ⟨l,ha,hl⟩ := readCell (x := av) (d := Varray arr) hs (withEmp hi)
  refine ⟨.Exn sub_exn_v,i,EMPTY,_,splitEmpty hs,hi,s.clock,s,?_,rfl,rfl,rfl⟩
  have hd : do_app (s.refs,s.ffi) Asub [av,NUM_v n] =
      some ((s.refs,s.ffi),Rerr (Rraise sub_exn_v)) := by
    rw [ha]
    unfold NUM_v
    delta do_app
    simp only [hl,if_neg (Int.not_lt.mpr (Int.natCast_nonneg n)),absNum (Int.natCast_nonneg n),
      Aux.M3PartC.num_nat,LENGTH,if_pos hn]
  simp only [evaluate_ck]
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,
    exp2v_list_REVERSE _ _ [av,NUM_v n] _ (by rw [← valsEq]; rfl)]
  simp [REVERSE,hd,list_result]

theorem anyIndex [Nonempty α] (xs : List α) (n : Nat) (d : α) :
    misc.any_el n xs d = if n < xs.length then EL n xs else d := by
  induction xs generalizing n with
  | nil => simp [misc.any_el]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => simp [misc.any_el,ih,EL,TL]

theorem twice (p : ffi_proj φ) (H : hprop) (n : Nat) :
    app p mlbasicsProg.times_v [NUM_v 2,NUM_v n] H
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v (n*2))) H) := by
  unfold mlbasicsProg.times_v
  apply moreArg
  apply lastArg
  refine primVal (vs := [NUM_v 2,NUM_v n]) rfl (by simp) ?_
  intro s
  delta do_app
  simp [NUM_v,do_arith,EVERY,check_type,the_Litv_IntLit,Int.mul_comm]

theorem splitRep (n m : Nat) (z : α) (h : m ≤ n) :
    REPLICATE n z = REPLICATE m z ++ REPLICATE (n-m) z := by
  induction m generalizing n with
  | zero => simp [REPLICATE]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [REPLICATE,REPLICATE,ih n (by omega)]
      simp

theorem allocateWith {xs : List v} (K : hprop) (h : app p f xs emp (POSTv U)) :
    app p f xs K (POSTv fun z => STAR K (U z)) := by
  refine app_wgframe _ _ _ _ _ K _ _ h (fun _ hi => withEmp hi) ?_
  rintro r i ⟨l,m,hs,hl,hm⟩
  cases r <;> try exact False.elim hl.2
  exact ⟨i,EMPTY,(SPLIT_emp2 _ _).mpr rfl,⟨m,l,splitRight hs,hm,hl⟩,emp,rfl⟩

theorem discardLeft {i : heap} (h : STAR H J i) :
    ∃ j g, SPLIT i (j,g) ∧ J j := by
  obtain ⟨l,m,hs,_,hm⟩ := h
  exact ⟨m,l,splitRight hs,hm⟩

theorem returnRight (hx : val e a = some x) (hq : J = Q (.Val x)) :
    htriple_valid p a e (STAR H J) Q := by
  rw [valEq] at hx
  intro s i k hs hi
  obtain ⟨j,g,hi,hj⟩ := discardLeft hi
  have sp : SPLIT3 (st2heap p s) (j,k,g) := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      funext z
      have h0 := congrFun hs.1 z
      have h1 := congrFun hs.2 z
      have h2 := congrFun hi.1 z
      have h3 := congrFun hi.2 z
      simp only [UNION,INTER,EMPTY] at h0 h1 h2 h3 ⊢
      grind only
  exact ⟨.Val x,j,g,_,sp,hq ▸ hj,s.clock,s,exp2v_evaluate _ _ _ _ hx,rfl,rfl,rfl⟩

end Aux.M6PartD
