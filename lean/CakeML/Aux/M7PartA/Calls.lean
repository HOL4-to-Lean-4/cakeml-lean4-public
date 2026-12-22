import CakeML.Characteristic.CfMain
import CakeML.Basis.TextIOProg

noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
variable {φ : Type} {p : ffi_proj φ} {H : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open cfNormalise ml_prog
theorem runOne {f x : mlstring} {b : exp} {e : sem_env v} {a : v}
    (hb : Fun_body b = none)
    (h : cf.cf p b (extend_env_rec [f] [Recclosure e [(f,x,b)] f] [x] [a] e) H Q) :
    app p (Recclosure e [(f,x,b)] f) [a] H Q := by
  have hp : letrec_pull_params [(f,x,b)] = [(f,[x],b)] := by
    simp [letrec_pull_params,hb]
  have t := app_rec_of_cf p f [x] b [(f,x,b)] [a] e H Q (by simp) rfl
    (by simp [MAP,ALL_DISTINCT])
  rw [hp] at t
  exact t (by simp [find_recfun]) h

def keyOf : mlstring → List Nat
  | .implode xs => xs.map ORD

def byName {α : Type} (q : mlstring) : List (mlstring × α) → Option α
  | [] => none
  | (n,x) :: xs => if keyOf n = keyOf q then some x else byName q xs

theorem byName_eq {α : Type} (q : mlstring) (l : List (mlstring × α)) :
    ALOOKUP l q = byName q l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨n,x⟩ := a
    have inj : Function.Injective (fun n : mlstring => keyOf n) := by
      rintro ⟨a⟩ ⟨b⟩ h
      have e : Function.Injective ORD := by
        rintro ⟨x⟩ ⟨y⟩ e
        exact congrArg HOL.char.mk (Fin.ext e)
      change a.map ORD = b.map ORD at h
      apply congrArg implode
      induction a generalizing b with
      | nil => cases b <;> simp_all
      | cons a t ih =>
        cases b with
        | nil => simp at h
        | cons c u =>
          simp only [List.map_cons,List.cons.injEq] at h
          rw [e h.1,ih u h.2]
    simp only [ALOOKUP,byName,ih,inj.eq_iff]

theorem lookupFast {e : sem_env v} {n : mlstring} {x : v}
    (h : byName n (match e.v with | .Bind l _ => l) = some x) :
    exp2v e (Var (Short n)) = some x := by
  unfold Var exp2v
  cases hv : e.v with
  | Bind l m => simp only [hv] at h; exact (byName_eq n l).trans h

theorem moreArgs {e : sem_env v} {a : exp} {xs : List exp} {y : v} {ys : List v}
    (h : exp2v e a = some y) (k : exp2v_list e xs = some ys) :
    exp2v_list e (a :: xs) = some (y :: ys) := by
  simp [exp2v_list,h,k]

theorem via_print (s : v) (h : app p TextIO_output_v [stdout_v,s] H Q) :
    app p TextIO_print_v [s] H Q := by
  unfold TextIO_print_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  rw [cf.cf]
  apply local_elim
  refine ⟨_,_,?_,?_,h⟩
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)

theorem via_print_err (s : v) (h : app p TextIO_output_v [stderr_v,s] H Q) :
    app p TextIO_print_err_v [s] H Q := by
  unfold TextIO_print_err_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  rw [cf.cf]
  apply local_elim
  refine ⟨_,_,?_,?_,h⟩
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)

theorem via_openIn (s : v) (h : app p TextIO_openInSetBufferSize_v [s,Litv (IntLit 4096)] H Q) :
    app p TextIO_openIn_v [s] H Q := by
  unfold TextIO_openIn_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  rw [cf.cf]
  apply local_elim
  refine ⟨_,_,?_,?_,h⟩
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (rfl) rfl)

theorem via_inputLine (s : v) (h : app p TextIO_inputLineWith_v [Litv (ast.Char (CHR 10)),s] H Q) :
    app p TextIO_inputLine_v [s] H Q := by
  unfold TextIO_inputLine_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  rw [cf.cf]
  apply local_elim
  refine ⟨_,_,?_,?_,h⟩
  · exact lookupFast rfl
  · exact moreArgs (rfl) (moreArgs (lookupFast rfl) rfl)

theorem matchUnit {e : sem_env v} {n : mlstring} {b : exp}
    (hx : exp2v e (Var (Short n)) = some (Conv none []))
    (h : cf.cf p b e H Q) :
    cf.cf p (Mat (Var (Short n)) [(Pcon none [],b)]) e H Q := by
  rw [cf.cf]
  apply local_elim
  refine ⟨_,hx,?_⟩
  simp only [List.map_cons,List.map_nil,cf_cases]
  apply local_elim
  constructor
  · rw [if_pos (show ∃ i w, v_of_pat_norest e.c (Pcon none []) i w = some (Conv none []) from
      ⟨[],[],rfl⟩)]
    intro i w he
    cases i <;> cases w <;> try contradiction
    exact ⟨trivial,h⟩
  · intro s
    refine ⟨?_,by simp [pat_without_Pref_Pas],trivial⟩
    simp [pat_typechecks,pmatch,pmatch_list]

theorem via_openStdIn (h : app p TextIO_openStdInSetBufferSize_v [Litv (IntLit 4096)] H Q) :
    app p TextIO_openStdIn_v [Conv none []] H Q := by
  unfold TextIO_openStdIn_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply matchUnit (lookupFast rfl)
  rw [cf.cf]
  apply local_elim
  exact ⟨_,_,lookupFast rfl,rfl,h⟩

theorem ctorFast {e : env_ctor} {n : mlstring} {x : Nat × stamp}
    (h : byName n (match e with | .Bind l _ => l) = some x) :
    nsLookup e (Short n) = some x := by
  cases e with
  | Bind l m => exact (byName_eq n l).trans h

theorem runMany {f x : mlstring} {b : exp} {e : sem_env v} {ys : List v}
    {ns : List mlstring} {body : exp}
    (hb : letrec_pull_params [(f,x,b)] = [(f,x::ns,body)])
    (he : naryFun ns body = b) (hl : LENGTH (x::ns) = LENGTH ys)
    (h : cf.cf p body (extend_env_rec [f] [Recclosure e [(f,x,b)] f] (x::ns) ys e) H Q) :
    app p (Recclosure e [(f,x,b)] f) ys H Q := by
  have t := app_rec_of_cf p f (x::ns) body [(f,x,b)] ys e H Q (by simp) hl
    (by simp [MAP,ALL_DISTINCT])
  rw [hb] at t
  have k : naryRecclosure e [(f,x::ns,body)] f = Recclosure e [(f,x,b)] f := by
    simp [naryRecclosure,HD,TL,he]
  simp only [MAP,List.map_cons,List.map_nil,k] at t
  exact t (by simp [find_recfun]) h

theorem noExit (R : v → hprop) (Q : res → hprop) : SEP_IMPPOSTv_inv (POSTv R) Q :=
  ⟨fun _ _ a => False.elim a.2,fun _ _ _ _ a => False.elim a.2,fun _ _ a => False.elim a.2⟩

theorem onHeap {b : exp} {e : sem_env v}
    (h : ∀ s, H s → ∃ J, J s ∧ cf.cf p b e J Q) :
    cf.cf p b e H Q := by
  rw [show cf.cf p b e = _ from cf_local p e b]
  intro s a
  obtain ⟨J,j,r⟩ := h s a
  exact local_elim _ _ _ r s j

def nilV := Conv (some (TypeStamp (mlit "[]") 1 0)) []

theorem startNil {e : sem_env v} {n : mlstring} {b : exp}
    (he : nsLookup e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0))
    (h : cf.cf p b {e with v := nsBind n nilV e.v} H Q) :
    cf.cf p (Let (some n) (Con (some (Short (mlit "[]"))) []) b) e H Q := by
  rw [cf.cf,if_neg (by simp [is_bound_Fun])]
  apply local_elim
  refine ⟨POSTv (fun x s => x = nilV ∧ H s),⟨?_,noExit ..⟩,?_⟩
  · rw [cf.cf]
    apply local_elim
    exact ⟨[],nilV,by simp [do_con_check,he],by simp [build_conv,he,nilV],rfl,
      fun _ a => ⟨rfl,a⟩⟩
  · intro x
    apply onHeap
    rintro s ⟨rfl,a⟩
    exact ⟨_,a,h⟩

theorem via_inputLines (c i : v)
    (h : app p TextIO_inputLines_aux_v [c,i,nilV] H Q) :
    app p TextIO_inputLines_v [c,i] H Q := by
  unfold TextIO_inputLines_v
  apply runMany
  · exact rfl
  · exact rfl
  · exact rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply startNil (ctorFast rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨_,_,?_,?_,h⟩
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (rfl)))


theorem via_inputLineWith (c i : v)
    (h : app p TextIO_inputUntil_2_v [i,c,nilV] H Q) :
    app p TextIO_inputLineWith_v [c,i] H Q := by
  unfold TextIO_inputLineWith_v
  apply runMany
  · exact rfl
  · exact rfl
  · exact rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply startNil (ctorFast rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨_,_,?_,?_,h⟩
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (rfl)))

theorem via_inputAllTokens (c i f g : v)
    (h : app p TextIO_inputAllTokens_aux_v [c,i,f,g,nilV] H Q) :
    app p TextIO_inputAllTokens_v [c,i,f,g] H Q := by
  unfold TextIO_inputAllTokens_v
  apply runMany
  · exact rfl
  · exact rfl
  · exact rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply startNil (ctorFast rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨_,_,?_,?_,h⟩
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (rfl)))))

theorem via_inputAll (i : v)
    (h : app p TextIO_inputAll_aux_v [i,nilV] H Q) :
    app p TextIO_inputAll_v [i] H Q := by
  unfold TextIO_inputAll_v
  apply runMany
  · exact rfl
  · exact rfl
  · exact rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply startNil (ctorFast rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨_,_,?_,?_,h⟩
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (rfl))

end Aux.M7PartA
