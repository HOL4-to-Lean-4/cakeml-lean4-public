import CakeML.Aux.M7PartA.Loops
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog
variable {φ : Type} {p : ffi_proj φ} {H : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def pairPat := Pcon (some (Short (mlit "Some"))) [Pcon none [Pvar (mlit "is"),Pvar (mlit "close")]]

theorem absentPair {e : sem_env v} {a b : exp} {u : exp}
    (h0 : nsLookup e.c (Short (mlit "None")) = some (0,TypeStamp (mlit "None") 2 0))
    (h1 : nsLookup e.c (Short (mlit "Some")) = some (1,TypeStamp (mlit "Some") 2 1))
    (hx : exp2v e u = some (Conv (some (TypeStamp (mlit "None") 2 0)) []))
    (h : cf.cf p a e H Q) :
    cf.cf p (Mat u [(firstOption,a),(pairPat,b)]) e H Q := by
  rw [cf.cf]
  apply local_elim
  refine ⟨_,hx,?_⟩
  simp only [List.map_cons,List.map_nil,cf_cases]
  apply local_elim
  constructor
  · have eq : ∀ i j, v_of_pat_norest e.c firstOption i j =
        some (Conv (some (TypeStamp (mlit "None") 2 0)) []) ↔ i = [] ∧ j = [] := by
      intro i j
      cases i <;> cases j <;> simp [firstOption,v_of_pat_norest,v_of_pat,v_of_pat_list,h0]
    rw [if_pos ⟨_,_,(eq _ _).mpr ⟨rfl,rfl⟩⟩]
    intro i j hij
    obtain ⟨rfl,rfl⟩ := (eq _ _).mp hij
    refine ⟨?_,h⟩
    simp [can_pmatch_all,pairPat,pmatch,h1,same_type,same_ctor,LENGTH]
  · intro s
    simp [validate_pat,firstOption,pat_typechecks,pmatch,pmatch_list,h0,same_type,same_ctor,
      LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]

theorem presentPair {e : sem_env v} {a b : exp} {u : exp} (x y : v)
    (h0 : nsLookup e.c (Short (mlit "None")) = some (0,TypeStamp (mlit "None") 2 0))
    (h1 : nsLookup e.c (Short (mlit "Some")) = some (1,TypeStamp (mlit "Some") 2 1))
    (hx : exp2v e u = some (Conv (some (TypeStamp (mlit "Some") 2 1)) [Conv none [x,y]]))
    (h : cf.cf p b (extend_env (pat_bindings (pairPat)).reverse [x,y] e) H Q) :
    cf.cf p (Mat u [(firstOption,a),(pairPat,b)]) e H Q := by
  rw [cf.cf]
  apply local_elim
  refine ⟨_,hx,?_⟩
  simp only [List.map_cons,List.map_nil,cf_cases]
  apply local_elim
  constructor
  · rw [if_neg]
    · apply local_elim
      constructor
      · have eq : ∀ i j, v_of_pat_norest e.c (pairPat) i j =
            some (Conv (some (TypeStamp (mlit "Some") 2 1)) [Conv none [x,y]]) ↔ i = [x,y] ∧ j = [] := by
          intro i j
          rcases i with _|⟨a,_|⟨b,_|xs⟩⟩ <;> cases j <;>
            simp [pairPat,v_of_pat_norest,v_of_pat,v_of_pat_list,h1]
        rw [if_pos ⟨_,_,(eq _ _).mpr ⟨rfl,rfl⟩⟩]
        intro i j hij
        obtain ⟨rfl,rfl⟩ := (eq _ _).mp hij
        exact ⟨trivial,h⟩
      · intro s
        simp [validate_pat,pairPat,pat_typechecks,pmatch,pmatch_list,h1,same_type,same_ctor,
          LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]
        intro ha; have := congrArg keyOf ha; contradiction
    · rintro ⟨i,j,g⟩
      cases i <;> cases j <;> simp [firstOption,v_of_pat_norest,v_of_pat,v_of_pat_list,h0] at g
  · intro s
    simp [validate_pat,firstOption,pat_typechecks,pmatch,h0,same_type,same_ctor,
      LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]

theorem handleSuccess {e : sem_env v} {b : exp} {args : List (pat × exp)} {R : v → hprop}
    (h : cf.cf p b e H (POSTv R)) : cf.cf p (Handle b args) e H (POSTv R) := by
  rw [cf.cf]
  apply local_elim
  refine ⟨POSTv R,⟨h,fun _ _ => id,fun _ _ _ _ => id,fun _ _ => id⟩,?_⟩
  intro x
  cases args with
  | nil => rw [List.map_nil,cf_cases]; exact fun _ a => a.2.elim
  | cons => rw [List.map_cons,cf_cases]; exact fun _ a => a.2.elim

theorem bindUnit {e : sem_env v} {b : exp} {n : mlstring}
    (h : cf.cf p b {e with v := nsBind n (Conv none []) e.v} H Q) :
    cf.cf p (Let (some n) (Con none []) b) e H Q := by
  rw [cf.cf,if_neg (by simp [is_bound_Fun])]
  apply local_elim
  refine ⟨POSTv (fun x s => x = Conv none [] ∧ H s),⟨?_,noExit ..⟩,?_⟩
  · rw [cf.cf]
    apply local_elim
    exact ⟨[],Conv none [],trivial,rfl,rfl,fun _ a => ⟨rfl,a⟩⟩
  intro x
  apply onHeap
  rintro s ⟨rfl,a⟩
  exact ⟨_,a,h⟩

theorem returnSome {e : sem_env v} {u : exp} (x : v)
    (hc : nsLookup e.c (Short (mlit "Some")) = some (1, TypeStamp (mlit "Some") 2 1))
    (hx : exp2v e u = some x) (h : set_sep.SEP_IMP H (Q (Val (someV x)))) :
    cf.cf p (Con (some (Short (mlit "Some"))) [u]) e H Q := by
  rw [cf.cf]
  apply local_elim
  exact ⟨[x],someV x,by simp [do_con_check,hc],by simp [build_conv,hc,someV],moreArgs hx rfl,h⟩

theorem returnNone {e : sem_env v}
    (hc : nsLookup e.c (Short (mlit "None")) = some (0, TypeStamp (mlit "None") 2 0))
    (h : set_sep.SEP_IMP H (Q (Val noneV))) :
    cf.cf p (Con (some (Short (mlit "None"))) []) e H Q := by
  rw [cf.cf]
  apply local_elim
  exact ⟨[],noneV,by simp [do_con_check,hc],by simp [build_conv,hc,noneV],rfl,h⟩

def withStream (p : ffi_proj φ) (file op : v) (args : v → List v) (H : hprop) (R : v → hprop) :=
  ∃ O : v → hprop, app p TextIO_open_option_v [file] H (POSTv O) ∧
    ∀ x s, O x s → (x = noneV ∧ R noneV s) ∨
      ∃ i c J S, x = someV (Conv none [i,c]) ∧ J s ∧ app p op (args i) J (POSTv S) ∧
        ∀ y, app p c [Conv none []] (S y) (POSTv fun _ => R (someV y))

theorem use_foldChars (f y file : v) {R : v → hprop}
    (h : withStream p file TextIO_fold_chars_loop_v (fun i => [f,i,y]) H R) :
    app p TextIO_foldChars_v [f,y,file] H (POSTv R) := by
  obtain ⟨O,o,k⟩ := h
  unfold TextIO_foldChars_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply letCall o
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro x
  apply onHeap
  intro s a
  rcases k x s a with ⟨rfl,b⟩ | ⟨i,c,J,S,rfl,j,g,m⟩
  · refine ⟨_,b,?_⟩
    apply absentPair (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    exact returnNone (ctorFast rfl) (fun _ => id)
  · refine ⟨J,j,?_⟩
    apply presentPair i c (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    apply handleSuccess
    apply letCall g
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (rfl)))
    intro u
    apply bindUnit
    apply letCall (m u)
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) rfl
    intro w
    exact returnSome u (ctorFast rfl) (lookupFast rfl) (fun _ => id)

theorem use_foldLines (c0 f y file : v) {R : v → hprop}
    (h : withStream p file TextIO_fold_lines_loop_v (fun i => [c0,f,i,y]) H R) :
    app p TextIO_foldLines_v [c0,f,y,file] H (POSTv R) := by
  obtain ⟨O,o,k⟩ := h
  unfold TextIO_foldLines_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply letCall o
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro x
  apply onHeap
  intro s a
  rcases k x s a with ⟨rfl,b⟩ | ⟨i,c,J,S,rfl,j,g,m⟩
  · refine ⟨_,b,?_⟩
    apply absentPair (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    exact returnNone (ctorFast rfl) (fun _ => id)
  · refine ⟨J,j,?_⟩
    apply presentPair i c (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    apply handleSuccess
    apply letCall g
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (rfl))))
    intro u
    apply bindUnit
    apply letCall (m u)
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) rfl
    intro w
    exact returnSome u (ctorFast rfl) (lookupFast rfl) (fun _ => id)

theorem use_inputAllFrom (file : v) {R : v → hprop}
    (h : withStream p file TextIO_inputAll_v (fun i => [i]) H R) :
    app p TextIO_inputAllFrom_v [file] H (POSTv R) := by
  obtain ⟨O,o,k⟩ := h
  unfold TextIO_inputAllFrom_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply letCall o
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro x
  apply onHeap
  intro s a
  rcases k x s a with ⟨rfl,b⟩ | ⟨i,c,J,S,rfl,j,g,m⟩
  · refine ⟨_,b,?_⟩
    apply absentPair (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    exact returnNone (ctorFast rfl) (fun _ => id)
  · refine ⟨J,j,?_⟩
    apply presentPair i c (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    apply handleSuccess
    apply letCall g
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (rfl)
    intro u
    apply bindUnit
    apply letCall (m u)
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) rfl
    intro w
    exact returnSome u (ctorFast rfl) (lookupFast rfl) (fun _ => id)

theorem use_inputAllTokensFrom (c0 file f g : v) {R : v → hprop}
    (h : withStream p file TextIO_inputAllTokens_v (fun i => [c0,i,f,g]) H R) :
    app p TextIO_inputAllTokensFrom_v [c0,file,f,g] H (POSTv R) := by
  obtain ⟨O,o,k⟩ := h
  unfold TextIO_inputAllTokensFrom_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply letCall o
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro x
  apply onHeap
  intro s a
  rcases k x s a with ⟨rfl,b⟩ | ⟨i,c,J,S,rfl,j,g,m⟩
  · refine ⟨_,b,?_⟩
    apply absentPair (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    exact returnNone (ctorFast rfl) (fun _ => id)
  · refine ⟨J,j,?_⟩
    apply presentPair i c (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    apply handleSuccess
    apply letCall g
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (rfl))))
    intro u
    apply bindUnit
    apply letCall (m u)
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) rfl
    intro w
    exact returnSome u (ctorFast rfl) (lookupFast rfl) (fun _ => id)


end Aux.M7PartA
