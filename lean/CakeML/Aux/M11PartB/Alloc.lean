import CakeML.Aux.M11PartB.Runtime

open Classical
noncomputable section
namespace Aux.M11PartB

def alloc_cont : bvi.exp :=
  .If (.Op (.IntOp .Less) [.Var 1,.Var 2]) (.Var 0)
    (.Let [.Op (.MemOp .RefArray) [.Op (.IntOp (.Const 0)) [],.Op (.IntOp .Add) [.Var 2,.Var 2]]]
      (.Let [.Op (.GlobOp .SetGlobalsPtr) [.Var 0]]
        (.Op (.MemOp (.CopyWord False)) [.Op (.IntOp (.Const 0)) [],.Var 1,.Var 3,.Op (.IntOp (.Const 0)) [],.Var 6])))

theorem evaluate_allocglobals_prefix {κ φ : Type} (s : bviSem.state κ φ) p n ls k
    (hr : HOL.FLOOKUP s.refs p = some (.ValueArray (.Number (Int.ofNat (n+1))::ls)))
    (hg : s.global=some p) :
    bviSem.evaluate ([bvl_to_bvi.AllocGlobal_code.2],[.Number (Int.ofNat k)],s) =
      bviSem.evaluate ([alloc_cont],[bvlSem.Unit,.Number (Int.ofNat (ls.length+1)),
        .Number (Int.ofNat (n+k+1)),.Number (Int.ofNat (n+1)),.RefPtr True p,.Number (Int.ofNat k)],
        {s with refs := HOL.FUPDATE s.refs (p,.ValueArray (.Number (Int.ofNat (n+k+1))::ls))}) := by
  have hnum0 : HOL.Num 0=0 := num_nat 0
  let env0 := [bvlSem.Number (Int.ofNat k)]
  let env1 := .RefPtr True p :: env0
  let env2 := .Number (Int.ofNat (n+1)) :: env1
  let env3 := .Number (Int.ofNat (n+k+1)) :: env2
  let env4 := .Number (Int.ofNat (ls.length+1)) :: env3
  have hp : bviSem.evaluate ([.Op (.GlobOp .GlobalsPtr) []],env0,s) = (.Rval [.RefPtr True p],s) := by
    apply evaluate_op_same s env0 _ _ []
    · exact bviSem.evaluate.eq_1 _ _
    · simp [bviSem.do_app,bviSem.do_app_aux,hg]
  have he : bviSem.evaluate ([.Op (.MemOp .El) [.Op (.IntOp (.Const 0)) [],.Var 0]],env1,s) =
      (.Rval [.Number (Int.ofNat (n+1))],s) := by
    apply evaluate_op_same s env1 _ _ [.Number 0,.RefPtr True p]
    · apply evaluate_cons_same
      · exact evaluate_const_zero s env1
      · simp [bviSem.evaluate.eq_3,env1,env0,HOL.EL,HOL.HD]
    · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
        bviSem.bvl_to_bvi,hr,hnum0,HOL.EL,HOL.HD]
  have ha : bviSem.evaluate ([.Op (.IntOp .Add) [.Var 0,.Var 2]],env2,s) =
      (.Rval [.Number (Int.ofNat (n+k+1))],s) := by
    have hh := evaluate_add s env2 (.Var 0) (.Var 2) (n+1) k
      (by simp [bviSem.evaluate.eq_3,env2,env1,env0,HOL.EL,HOL.HD])
      (by simp [bviSem.evaluate.eq_3,env2,env1,env0,HOL.EL,HOL.HD,HOL.TL])
    simpa only [Nat.add_right_comm n 1 k] using hh
  have hl : bviSem.evaluate ([.Op (.MemOp .Length) [.Var 2]],env3,s) =
      (.Rval [.Number (Int.ofNat (ls.length+1))],s) := by
    apply evaluate_op_same s env3 _ _ [.RefPtr True p]
    · simp [bviSem.evaluate.eq_3,env3,env2,env1,env0,HOL.EL,HOL.HD,HOL.TL]
    · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,bviSem.bvl_to_bvi,hr]
  have hu : bviSem.evaluate ([.Op (.MemOp .Update) [.Var 1,.Op (.IntOp (.Const 0)) [],.Var 3]],env4,s) =
      (.Rval [bvlSem.Unit],{s with refs := HOL.FUPDATE s.refs (p,.ValueArray (.Number (Int.ofNat (n+k+1))::ls))}) := by
    apply evaluate_op_to s _ env4 _ _ [.Number (Int.ofNat (n+k+1)),.Number 0,.RefPtr True p]
    · apply evaluate_cons_same
      · simp [bviSem.evaluate.eq_3,env4,env3,env2,env1,env0,HOL.EL,HOL.HD,HOL.TL]
      · apply evaluate_cons_same
        · exact evaluate_const_zero s env4
        · simp [bviSem.evaluate.eq_3,env4,env3,env2,env1,env0,HOL.EL,HOL.HD,HOL.TL]
    · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
        bviSem.bvl_to_bvi,hr,hnum0,HOL.LUPDATE]
  simp only [bvl_to_bvi.AllocGlobal_code]
  rw [evaluate_let_same _ _ _ _ _ hp]
  change bviSem.evaluate ([.Let _ _],env1,s) = _
  rw [evaluate_let_same _ _ _ _ _ he]
  change bviSem.evaluate ([.Let _ _],env2,s) = _
  rw [evaluate_let_same _ _ _ _ _ ha]
  change bviSem.evaluate ([.Let _ _],env3,s) = _
  rw [evaluate_let_same _ _ _ _ _ hl]
  change bviSem.evaluate ([.Let _ _],env4,s) = _
  rw [evaluate_let_to _ _ _ _ _ _ hu (by simp)]
  rfl

theorem evaluate_alloc_cont_test {κ φ : Type} (s : bviSem.state κ φ) (env : List bvlSem.v) a b
    (hl : 2 < env.length) (h1 : HOL.EL 1 env = .Number (Int.ofNat a))
    (h2 : HOL.EL 2 env = .Number (Int.ofNat b)) :
    bviSem.evaluate ([.Op (.IntOp .Less) [.Var 1,.Var 2]],env,s) =
      (.Rval [bvlSem.Boolv (b<a)],s) := by
  apply evaluate_op_same s env _ _ [.Number (Int.ofNat a),.Number (Int.ofNat b)]
  · apply evaluate_cons_same <;> simp [bviSem.evaluate.eq_3,h1,h2,show 1 < env.length by omega,hl]
  · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bvlSem.do_int_app,
      bviSem.bvi_to_bvl,bviSem.bvl_to_bvi]

theorem exists_fresh {α : Type} (r : HOL.fmap Nat α) : ∃ n, ¬HOL.FDOM r n := by
  obtain ⟨xs,hxs⟩ := r.finite
  have hb (xs : List Nat) : ∀ n ∈ xs, n ≤ xs.foldr Nat.max 0 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro n hn
      rcases List.mem_cons.1 hn with rfl | hn
      · exact Nat.le_max_left _ _
      · have hh := ih n hn
        exact Nat.le_trans hh (Nat.le_max_right _ _)
  refine ⟨xs.foldr Nat.max 0+1,?_⟩
  intro h
  have hh := hb xs _ (hxs _ h)
  omega

theorem copy_array_replicate {α : Type} (src : List α) n z (h : src.length ≤ n) :
    semanticPrimitives.copy_array (src,0) (Int.ofNat src.length)
      (some (List.replicate n z,0)) = some (src++List.replicate (n-src.length) z) := by
  simpa using copy_array_prefix src [] (List.replicate n z) (by simpa using h)

theorem evaluate_alloc_cont_grow {κ φ : Type} (s : bviSem.state κ φ) p n ls k old
    (hr : HOL.FLOOKUP s.refs p = some (.ValueArray (.Number (Int.ofNat n)::ls)))
    (hn : ls.length+1 ≤ n) :
    ∃ q, ¬HOL.FDOM s.refs q ∧
      bviSem.evaluate ([alloc_cont],[bvlSem.Unit,.Number (Int.ofNat (ls.length+1)),
        .Number (Int.ofNat n),old,.RefPtr True p,.Number (Int.ofNat k)],s) =
        (.Rval [bvlSem.Unit],{s with global := some q, refs := HOL.FUPDATE s.refs (q,.ValueArray (.Number (Int.ofNat n)::ls ++ List.replicate (2*n-(ls.length+1)) (.Number 0)))}) := by
  let env := [bvlSem.Unit,.Number (Int.ofNat (ls.length+1)),.Number (Int.ofNat n),old,.RefPtr True p,.Number (Int.ofNat k)]
  let q := HOL.LEAST (fun q => ¬HOL.FDOM s.refs q)
  have hq : ¬HOL.FDOM s.refs q := (_root_.Aux.LEAST_spec _ (exists_fresh s.refs)).1
  have hp : HOL.FDOM s.refs p := by simp [HOL.FDOM,HOL.FLOOKUP] at *; simp_all
  have hqp : q≠p := by intro h; exact hq (h ▸ hp)
  let s1 := {s with refs := HOL.FUPDATE s.refs (q,.ValueArray (List.replicate (2*n) (.Number 0)))}
  let s2 := {s1 with global := some q}
  let env1 := .RefPtr True q :: env
  let env2 := bvlSem.Unit :: env1
  have hvar2 : bviSem.evaluate ([bvi.Var 2],env,s) = (.Rval [.Number (Int.ofNat n)],s) := by
    simp [bviSem.evaluate.eq_3,env,HOL.EL,HOL.HD,HOL.TL]
  have hadd := evaluate_add s env (.Var 2) (.Var 2) n n hvar2 hvar2
  have halloc : bviSem.evaluate ([.Op (.MemOp .RefArray)
      [.Op (.IntOp (.Const 0)) [],.Op (.IntOp .Add) [.Var 2,.Var 2]]],env,s) =
      (.Rval [.RefPtr True q],s1) := by
    apply evaluate_op_to s s1 env _ _ [.Number 0,.Number (Int.ofNat (n+n))]
    · exact evaluate_cons_same s env _ _ _ _ (evaluate_const_zero s env) hadd
    · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
        bviSem.bvl_to_bvi,s1,q,show HOL.Num ((n:Int)+n) = n+n from by simpa using num_nat (n+n),
        show 0 ≤ (n:Int)+n from by omega,Nat.two_mul,_root_.Aux.REPLICATE_eq]
      exact ⟨rfl,rfl⟩
  have hset : bviSem.evaluate ([.Op (.GlobOp .SetGlobalsPtr) [.Var 0]],env1,s1) =
      (.Rval [bvlSem.Unit],s2) := by
    apply evaluate_op_to s1 s2 env1 _ _ [.RefPtr True q]
    · simp [bviSem.evaluate.eq_3,env1,env,HOL.EL,HOL.HD]
    · simp [bviSem.do_app,bviSem.do_app_aux,s2]
  have hargs : bviSem.evaluate ([.Op (.IntOp (.Const 0)) [],.Var 1,.Var 3,
      .Op (.IntOp (.Const 0)) [],.Var 6],env2,s2) =
      (.Rval [.Number 0,.RefPtr True q,.Number (Int.ofNat (ls.length+1)),.Number 0,.RefPtr True p],s2) := by
    apply evaluate_cons_same
    · exact evaluate_const_zero s2 env2
    · apply evaluate_cons_same
      · simp [bviSem.evaluate.eq_3,env2,env1,env,HOL.EL,HOL.HD,HOL.TL]
      · apply evaluate_cons_same
        · simp [bviSem.evaluate.eq_3,env2,env1,env,HOL.EL,HOL.HD,HOL.TL]
        · apply evaluate_cons_same
          · exact evaluate_const_zero s2 env2
          · simp [bviSem.evaluate.eq_3,env2,env1,env,HOL.EL,HOL.HD,HOL.TL]
  have hcopy : bviSem.evaluate ([.Op (.MemOp (.CopyWord False))
      [.Op (.IntOp (.Const 0)) [],.Var 1,.Var 3,.Op (.IntOp (.Const 0)) [],.Var 6]],env2,s2) =
      (.Rval [bvlSem.Unit],{s with global := some q, refs := HOL.FUPDATE s.refs (q,.ValueArray (.Number (Int.ofNat n)::ls ++ List.replicate (2*n-(ls.length+1)) (.Number 0)))}) := by
    apply evaluate_op_to s2 _ env2 _ _ _ _ hargs
    have hc := copy_array_replicate (.Number (Int.ofNat n)::ls) (2*n) (bvlSem.Number 0) (by simp; omega)
    simp only [Int.ofNat_eq_natCast,List.length_cons,Int.natCast_add,Int.natCast_one] at hc
    have hr' := hr
    simp only [HOL.FLOOKUP,Int.ofNat_eq_natCast] at hr'
    simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
      bviSem.bvl_to_bvi,s2,s1,HOL.FLOOKUP,HOL.FUPDATE,Ne.symm hqp,hr',hc,
      fupdate_overwrite]
    funext a
    by_cases ha : a=q <;> simp [ha]
  refine ⟨q,hq,?_⟩
  simp only [alloc_cont]
  rw [evaluate_if_false]
  · change bviSem.evaluate ([.Let _ _],env,s) = _
    rw [evaluate_let_to _ _ _ _ _ _ halloc (by simp [s1])]
    change bviSem.evaluate ([.Let _ _],env1,s1) = _
    rw [evaluate_let_to _ _ _ _ _ _ hset (by simp [s2])]
    exact hcopy
  · simpa [show ¬n < ls.length+1 from by omega] using
      evaluate_alloc_cont_test s env (ls.length+1) n (by simp [env]) rfl rfl

end Aux.M11PartB
