import CakeML.Aux.M7PartA.Collect
import CakeML.Aux.M7PartA.Folds
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator evaluate
variable {φ : Type} {p : ffi_proj φ} {H : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem concatList (xs : List mlstring) (x : v) (h : LIST_TYPE STRING_TYPE xs x) :
    ∃ vs, v_to_list x = some vs ∧ vs_to_string vs = some (mlstring.concat xs) := by
  induction xs generalizing x with
  | nil => rw [show x = nilV from h]; exact ⟨[],by simp [nilV,v_to_list,list_type_num],rfl⟩
  | cons a xs ih =>
    obtain ⟨y,z,rfl,hy,hz⟩ := h
    obtain ⟨vs,g,k⟩ := ih z hz
    rw [show y = Litv (StrLit a) from hy]
    refine ⟨Litv (StrLit a)::vs,?_,?_⟩
    · simp [v_to_list,list_type_num,g]
    · simp [vs_to_string,k,mlstring.concat,mlstring.strcat,FLAT,MAP,strlit]

theorem concatEval (s : state Unit) (e : sem_env v) (xs : List mlstring) (x : v) (ht : LIST_TYPE STRING_TYPE xs x)
    (h : nsLookup e.v (Short (mlit "v1")) = some x) :
    evaluate s e [App Strcat [Var (Short (mlit "v1"))]] = (s,Rval [Litv (StrLit (mlstring.concat xs))]) := by
  have rev (a : exp) : REVERSE [a] = [a] := rfl
  have harg : evaluate s e (REVERSE [Var (Short (mlit "v1"))]) =
      (s,Rval [x]) := by rw [rev,Var,evaluate.eq_7,h]
  have hx : fix_clock s (evaluate s e (REVERSE [Var (Short (mlit "v1"))])) =
      (s,Rval [x]) := by rw [harg]; simp [fix_clock]
  have hop : do_app (s.refs,s.ffi) Strcat (REVERSE [x]) =
      some ((s.refs,s.ffi), Rval (Litv (StrLit (mlstring.concat xs)))) := by
    obtain ⟨vs,hv,hs⟩ := concatList _ _ ht
    change (match v_to_list x with
      | some vs => match vs_to_string vs with
        | some str => some ((s.refs,s.ffi), (Rval (Litv (StrLit str)) : result v v))
        | _ => none
      | _ => none) = _
    simp [hv,hs]
  rw [evaluate.eq_9,hx]
  simp only [reduceCtorEq,↓reduceIte,hop]
  rfl

theorem concatArrow (e : sem_env v) : Arrow (LIST_TYPE STRING_TYPE) STRING_TYPE mlstring.concat
    (Closure e (mlit "v1") (App Strcat [Var (Short (mlit "v1"))])) := by
  intro x u hu rs po
  refine ⟨_,_,[],po,Litv (StrLit (mlstring.concat x)),rfl,⟨rfl,0,0,?_⟩,rfl⟩
  rw [List.append_nil]
  apply concatEval _ _ _ _ hu
  change nsLookup (nsBind (mlit "v1") u e.v) (Short (mlit "v1")) = _
  cases e.v <;> simp [nsBind,nsLookup,ALOOKUP]

theorem allStep (i a : v) {R : v → hprop}
    (h : app p TextIO_inputBuff_v [i] H (POSTv R))
    (k : ∀ x s, R x s → ∃ J S, J s ∧
      app p TextIO_refillBuffer_with_read_guard_v [i] J (POSTv S) ∧
      ∀ y t, S y t → ∃ d : Prop, BOOL d y ∧
        (d → ∃ K T, K t ∧ app p ListProg.reverse_v [consV x a] K (POSTv T) ∧
          ∀ z u, T z u → ∃ L, L u ∧ app p StringProg.string_concat_v [z] L Q) ∧
        (¬d → ∃ K, K t ∧ app p TextIO_inputAll_aux_v [i,consV x a] K Q)) :
    app p TextIO_inputAll_aux_v [i,a] H Q := by
  unfold TextIO_inputAll_aux_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply letCall h
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro x
  apply onHeap
  intro s hs
  obtain ⟨J,S,j,u,l⟩ := k x s hs
  refine ⟨J,j,?_⟩
  apply bindCons x a (ctorFast rfl) (lookupFast rfl) (lookupFast rfl)
  apply letCall u
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro y
  apply onHeap
  intro t ht
  obtain ⟨d,b,f,g⟩ := l y t ht
  by_cases hd : d
  · obtain ⟨K,T,w,r,m⟩ := f hd
    refine ⟨K,w,?_⟩
    rw [cf.cf]
    apply local_elim
    refine ⟨_,_,lookupFast rfl,b,fun _ => ?_,fun e => (e hd).elim⟩
    apply letCall r
    · rfl
    · exact lookupLong rfl
    · exact moreArgs (lookupFast rfl) rfl
    intro z
    apply onHeap
    intro u hu
    obtain ⟨L,o,c⟩ := m z u hu
    refine ⟨L,o,?_⟩
    rw [cf.cf]
    apply local_elim
    exact ⟨_,_,lookupLong rfl,moreArgs (lookupFast rfl) rfl,c⟩
  · obtain ⟨K,w,r⟩ := g hd
    refine ⟨K,w,?_⟩
    rw [cf.cf]
    apply local_elim
    refine ⟨_,_,lookupFast rfl,b,fun e => (hd e).elim,fun _ => ?_⟩
    rw [cf.cf]
    apply local_elim
    exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl),r⟩
end Aux.M7PartA
