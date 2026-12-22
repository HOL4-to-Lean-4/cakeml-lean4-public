import CakeML.Aux.M7PartA.Optional
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog
variable {φ : Type} {p : ffi_proj φ} {H : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem bindPair {e : sem_env v} {b u w : exp} {n : mlstring} (x y : v)
    (hx : exp2v e u = some x) (hy : exp2v e w = some y)
    (h : cf.cf p b {e with v := nsBind n (Conv none [x,y]) e.v} H Q) :
    cf.cf p (Let (some n) (Con none [u,w]) b) e H Q := by
  rw [cf.cf,if_neg (by simp [is_bound_Fun])]
  apply local_elim
  refine ⟨POSTv (fun z s => z = Conv none [x,y] ∧ H s),⟨?_,noExit ..⟩,?_⟩
  · rw [cf.cf]
    apply local_elim
    exact ⟨[x,y],Conv none [x,y],trivial,rfl,moreArgs hx (moreArgs hy rfl),fun _ a => ⟨rfl,a⟩⟩
  · intro z
    apply onHeap
    rintro s ⟨rfl,a⟩
    exact ⟨_,a,h⟩

def cleanup (p : ffi_proj φ) (i f op : v) :=
  ∀ J R, app p op [i] J R → app p f [Conv none []] J R

theorem makeCleanup {e : sem_env v} {b : exp} {n op : mlstring} (i g : v)
    (hi : exp2v e (Var (Short (mlit "is"))) = some i)
    (hg : exp2v e (Var (Short op)) = some g)
    (hne : mlit "" ≠ op)
    (h : ∀ f, cleanup p i f g → cf.cf p b {e with v := nsBind n f e.v} H Q) :
    cf.cf p (Let (some n) (Fun (mlit "")
      (Mat (Var (Short (mlit ""))) [(Pcon none [],
        App Opapp [Var (Short op),Var (Short (mlit "is"))])])) b) e H Q := by
  rw [cf.cf,if_pos (by simp [is_bound_Fun])]
  apply local_elim
  rintro f ⟨_,hf⟩
  apply h
  intro J R k
  apply hf _ _ _ rfl
  simp only [Fun_params,Fun_body,Option.getD]
  apply matchUnit
  · simp [exp2v,extend_env,extend_env_v]
    cases e.v <;> simp [nsBind,nsLookup,ALOOKUP]
  rw [cf.cf]
  apply local_elim
  refine ⟨_,_,?_,moreArgs ?_ rfl,k⟩
  all_goals
    have ne : mlit "" ≠ mlit "is" := by intro d; have := congrArg keyOf d; contradiction
    simp only [exp2v,Var,extend_env,extend_env_v] at *
    cases ev : e.v <;> simp_all [nsBind,nsLookup,ALOOKUP]

theorem option_file (x : v) {S R : v → hprop}
    (a : app p TextIO_openIn_v [x] H (POSTv S))
    (b : ∀ i f, cleanup p i f TextIO_closeIn_v →
      set_sep.SEP_IMP (S i) (R (someV (Conv none [i,f])))) :
    app p TextIO_open_option_v [someV x] H (POSTv R) := by
  unfold TextIO_open_option_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply fullOptionCase x (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
  apply handleSuccess
  apply letCall a
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro i
  apply makeCleanup i TextIO_closeIn_v (lookupFast rfl) (lookupFast rfl)
  · intro d; have := congrArg keyOf d; contradiction
  intro f hf
  apply bindPair i f (lookupFast rfl) (lookupFast rfl)
  exact returnSome _ (ctorFast rfl) (lookupFast rfl) (b i f hf)

theorem option_stdin {S R : v → hprop}
    (a : app p TextIO_openStdIn_v [Conv none []] H (POSTv S))
    (b : ∀ i f, cleanup p i f TextIO_consume_rest_v →
      set_sep.SEP_IMP (S i) (R (someV (Conv none [i,f])))) :
    app p TextIO_open_option_v [noneV] H (POSTv R) := by
  unfold TextIO_open_option_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply emptyOptionCase (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
  apply bindUnit
  apply letCall a
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro i
  apply makeCleanup i TextIO_consume_rest_v (lookupFast rfl) (lookupFast rfl)
  · intro d; have := congrArg keyOf d; contradiction
  intro f hf
  apply bindPair i f (lookupFast rfl) (lookupFast rfl)
  exact returnSome _ (ctorFast rfl) (lookupFast rfl) (b i f hf)


def badV := Conv (some (ExnStamp 5)) []

theorem failedOpen {e : sem_env v} {x : v} {b : exp} {n name : mlstring} {R : v → hprop}
    (h : app p TextIO_openIn_v [x] H (POSTve (fun _ _ => False) (fun y s => y = badV ∧ R noneV s)))
    (hb : nsLookup e.c (Short (mlit "BadFileName")) = some (0,ExnStamp 5))
    (hn : nsLookup e.c (Short (mlit "None")) = some (0,TypeStamp (mlit "None") 2 0))
    (hf : exp2v e (Var (Short (mlit "openIn"))) = some TextIO_openIn_v)
    (hx : exp2v e (Var (Short name)) = some x) :
    cf.cf p (Handle (Let (some n) (App Opapp [Var (Short (mlit "openIn")),Var (Short name)]) b)
      [(Pcon (some (Short (mlit "BadFileName"))) [],Con (some (Short (mlit "None"))) [])]) e H (POSTv R) := by
  rw [cf.cf]
  apply local_elim
  refine ⟨POSTve (fun _ _ => False) (fun y s => y = badV ∧ R noneV s),
    ⟨?_,fun _ _ a => False.elim a,fun _ _ _ _ => id,fun _ _ => id⟩,?_⟩
  · rw [cf.cf,if_neg (by simp [is_bound_Fun])]
    apply local_elim
    refine ⟨_,⟨?_,fun _ _ => id,fun _ _ _ _ => id,fun _ _ => id⟩,?_⟩
    · rw [cf.cf]
      apply local_elim
      exact ⟨_,_,hf,moreArgs hx rfl,h⟩
    · intro y
      apply onHeap
      exact fun _ a => False.elim a
  intro y
  simp only [List.map_cons,List.map_nil,cf_cases]
  intro s a
  obtain ⟨rfl,j⟩ := a
  refine local_elim _ (R noneV) _ ?_ s j
  constructor
  · have eq : ∀ i w, v_of_pat_norest e.c (Pcon (some (Short (mlit "BadFileName"))) []) i w =
        some badV ↔ i = [] ∧ w = [] := by
      intro i w
      cases i <;> cases w <;> simp [badV,v_of_pat_norest,v_of_pat,v_of_pat_list,hb]
    rw [if_pos ⟨_,_,(eq _ _).mpr ⟨rfl,rfl⟩⟩]
    intro i w d
    obtain ⟨rfl,rfl⟩ := (eq _ _).mp d
    exact ⟨trivial,returnNone hn (fun _ => id)⟩
  · intro t
    simp [badV,validate_pat,pat_typechecks,pmatch,pmatch_list,hb,same_type,same_ctor,LENGTH,
      pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]

theorem option_failure (x : v) {R : v → hprop}
    (a : app p TextIO_openIn_v [x] H (POSTve (fun _ _ => False) (fun y s => y = badV ∧ R noneV s))) :
    app p TextIO_open_option_v [someV x] H (POSTv R) := by
  unfold TextIO_open_option_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply fullOptionCase x (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
  exact failedOpen a (ctorFast rfl) (ctorFast rfl) (lookupFast rfl) (lookupFast rfl)

end Aux.M7PartA
