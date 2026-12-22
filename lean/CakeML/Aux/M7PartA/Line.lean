import CakeML.Aux.M7PartA.Names
import CakeML.Aux.M7PartA.Size
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open std_prelude
def rightPat := Pcon (some (Short (mlit "Inr"))) [Pvar (mlit "s")]
def leftPat := Pcon (some (Short (mlit "Inl"))) [Pvar (mlit "s")]
theorem rightCase {e : sem_env v} {a b : exp} {u : exp} (x : v)
    (h0 : nsLookup e.c (Short (mlit "Inr")) = some (1,TypeStamp (mlit "Inr") 4 1))
    (h1 : nsLookup e.c (Short (mlit "Inl")) = some (1,TypeStamp (mlit "Inl") 4 0))
    (hx : exp2v e u = some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [x]))
    (h : cf.cf p a (extend_env (pat_bindings rightPat).reverse [x] e) H Q) :
    cf.cf p (Mat u [(rightPat,a),(leftPat,b)]) e H Q := by
  rw [cf.cf]
  apply local_elim
  refine ⟨_,hx,?_⟩
  simp only [List.map_cons,List.map_nil,cf_cases]
  apply local_elim
  constructor
  · have eq : ∀ i j, v_of_pat_norest e.c rightPat i j =
        some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [x]) ↔ i = [x] ∧ j = [] := by
      intro i j
      rcases i with _|⟨a,_|xs⟩ <;> cases j <;>
        simp [rightPat,v_of_pat_norest,v_of_pat,v_of_pat_list,h0]
    rw [if_pos ⟨_,_,(eq _ _).mpr ⟨rfl,rfl⟩⟩]
    intro i j hij
    obtain ⟨rfl,rfl⟩ := (eq _ _).mp hij
    refine ⟨?_,h⟩
    simp [can_pmatch_all,leftPat,pmatch,h1,same_type,same_ctor,LENGTH]
  · intro s
    simp [validate_pat,rightPat,pat_typechecks,pmatch,pmatch_list,h0,same_type,same_ctor,
      LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]
theorem leftCase {e : sem_env v} {a b : exp} {u : exp} (x : v)
    (h0 : nsLookup e.c (Short (mlit "Inr")) = some (1,TypeStamp (mlit "Inr") 4 1))
    (h1 : nsLookup e.c (Short (mlit "Inl")) = some (1,TypeStamp (mlit "Inl") 4 0))
    (hx : exp2v e u = some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [x]))
    (h : cf.cf p b (extend_env (pat_bindings leftPat).reverse [x] e) H Q) :
    cf.cf p (Mat u [(rightPat,a),(leftPat,b)]) e H Q := by
  rw [cf.cf]
  apply local_elim
  refine ⟨_,hx,?_⟩
  simp only [List.map_cons,List.map_nil,cf_cases]
  apply local_elim
  constructor
  · rw [if_neg]
    · apply local_elim
      constructor
      · have eq : ∀ i j, v_of_pat_norest e.c leftPat i j =
            some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [x]) ↔ i = [x] ∧ j = [] := by
          intro i j
          rcases i with _|⟨a,_|xs⟩ <;> cases j <;>
            simp [leftPat,v_of_pat_norest,v_of_pat,v_of_pat_list,h1]
        rw [if_pos ⟨_,_,(eq _ _).mpr ⟨rfl,rfl⟩⟩]
        intro i j hij
        obtain ⟨rfl,rfl⟩ := (eq _ _).mp hij
        exact ⟨trivial,h⟩
      · intro s
        simp [validate_pat,leftPat,pat_typechecks,pmatch,pmatch_list,h1,same_type,same_ctor,
          LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]
    · rintro ⟨i,j,g⟩
      rcases i with _|⟨_,_|_⟩ <;> cases j <;> simp [rightPat,v_of_pat_norest,v_of_pat,v_of_pat_list,h0] at g
  · intro s
    simp [validate_pat,rightPat,pat_typechecks,pmatch,h0,same_type,same_ctor,
      LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]


theorem accCase {e : sem_env v} {a b u : exp} {acc : List mlstring} {av : v}
    (hc : nsLookup e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0))
    (hx : exp2v e u = some av) (ha : LIST_TYPE STRING_TYPE acc av)
    (h : acc = [] → cf.cf p a e H Q) (g : cf.cf p b e H Q) :
    cf.cf p (Mat u [(firstList,a),(Pany,b)]) e H Q := by
  rw [cf.cf]
  apply local_elim
  refine ⟨_,hx,?_⟩
  simp only [List.map_cons,List.map_nil,cf_cases]
  apply local_elim
  cases acc with
  | nil =>
    rw [show av = nilV from ha]
    constructor
    · have eq : ∀ i j, v_of_pat_norest e.c firstList i j = some nilV ↔ i = [] ∧ j = [] := by
        intro i j
        cases i <;> cases j <;> simp [firstList,nilV,v_of_pat_norest,v_of_pat,v_of_pat_list,hc]
      rw [if_pos ⟨_,_,(eq _ _).mpr ⟨rfl,rfl⟩⟩]
      intro i j hij
      obtain ⟨rfl,rfl⟩ := (eq _ _).mp hij
      refine ⟨?_,h rfl⟩
      simp [can_pmatch_all,pmatch]
    · intro s
      simp [validate_pat,firstList,nilV,pat_typechecks,pmatch,pmatch_list,hc,same_type,same_ctor,
        LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]
  | cons x xs =>
    obtain ⟨y,z,rfl,_,_⟩ := ha
    constructor
    · rw [if_neg]
      · apply local_elim
        constructor
        · rw [if_pos ⟨[],[consV y z],rfl⟩]
          intro i j hij
          cases i <;> cases j <;> simp [v_of_pat_norest,v_of_pat] at hij
          exact ⟨trivial,g⟩
        · intro s
          simp [validate_pat,pat_typechecks,pmatch,pat_without_Pref_Pas,pat_bindings,ALL_DISTINCT]
      · rintro ⟨i,j,d⟩
        cases i <;> cases j <;> simp [firstList,v_of_pat_norest,v_of_pat,v_of_pat_list,hc] at d
    · intro s
      simp [validate_pat,firstList,pat_typechecks,pmatch,hc,same_type,same_ctor,
        LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]

def glued (acc : List mlstring) := mlstring.concat (REVERSE acc)

theorem concatKnown (p : ffi_proj φ) (H : hprop) (xs : List mlstring) (a : v)
    (h : LIST_TYPE STRING_TYPE xs a) :
    app p StringProg.string_concat_v [a] H (POSTv fun u => STAR (set_sep.cond (u = STRING_v (mlstring.concat xs))) H) := by
  have hc : Arrow (LIST_TYPE STRING_TYPE) STRING_TYPE mlstring.concat StringProg.string_concat_v := concatArrow _
  apply app_weaken _ _ _ _ _ _ (arrowFrame hc h)
  intro x t z
  cases x with
  | Val y => exact Aux.M6PartD.pureStar z.1 z.2
  | _ => exact z

theorem bindRev {e : sem_env v} {xs : List exp} {u : exp} {args : List exp} {b : exp}
    {name : Option mlstring} (l : List mlstring) (a : v)
    (ha : LIST_TYPE STRING_TYPE l a) (hd : dest_opapp (App Opapp xs) = some (u,args))
    (hf : exp2v e u = some ListProg.reverse_v) (hx : exp2v_list e args = some [a])
    (k : ∀ z, LIST_TYPE STRING_TYPE (REVERSE l) z → cf.cf p b {e with v := nsOptBind name z e.v} H Q) :
    cf.cf p (Let name (App Opapp xs) b) e H Q := by
  apply letCall (Aux.M6PartD.runReverse p STRING_TYPE _ _ _ ha) hd hf hx
  intro z
  apply onHeap
  rintro t ⟨_,s,d,⟨rfl,h⟩,a⟩
  rw [(SPLIT_emp1 ..).mp d] at a
  exact ⟨_,a,k z h⟩

theorem bindMatch {e : sem_env v} {name : Option mlstring} {x b : exp} {cases : List (pat × exp)}
    (y : v)
    (ha : cf.cf p (Mat x cases) e H (POSTv fun u s => u = y ∧ H s))
    (k : cf.cf p b {e with v := nsOptBind name y e.v} H Q) :
    cf.cf p (Let name (Mat x cases) b) e H Q := by
  rw [cf.cf,if_neg (by simp [is_bound_Fun])]
  apply local_elim
  refine ⟨_,⟨ha,noExit ..⟩,?_⟩
  intro z
  apply onHeap
  rintro t ⟨rfl,h⟩
  exact ⟨_,h,k⟩

def finishLine (c : char) (part : mlstring) (acc : List mlstring) :=
  glued (implode [c] :: part :: acc)

theorem lineStep (i : v) (c : char) (acc : List mlstring) (av : v)
    (ha : LIST_TYPE STRING_TYPE acc av) {R : v → hprop}
    (one : app p TextIO_inputUntil_1_v [i,Litv (ast.Char c)] H (POSTv R))
    (k : ∀ y t, R y t → ∃ part J, J t ∧
      ((y = Conv (some (TypeStamp (mlit "Inr") 4 1)) [STRING_v part] ∧
        SEP_IMP J (Q (.Val (someV (STRING_v (glued (part::acc))))))) ∨
       (y = Conv (some (TypeStamp (mlit "Inl") 4 0)) [STRING_v part] ∧ ∃ S,
        app p TextIO_refillBuffer_with_read_guard_v [i] J (POSTv S) ∧
        ∀ z s, S z s → ∃ d L, BOOL d z ∧ L s ∧
          (d → SEP_IMP L (Q (.Val (if strlen (finishLine c part acc) = 1 then noneV
            else someV (STRING_v (finishLine c part acc)))))) ∧
          (¬d → app p TextIO_inputUntil_2_v [i,Litv (ast.Char c),consV (STRING_v part) av] L Q)))) :
    app p TextIO_inputUntil_2_v [i,Litv (ast.Char c),av] H Q := by
  unfold TextIO_inputUntil_2_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply letCall one
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  intro y
  apply onHeap
  intro t a
  obtain ⟨part,J,j,g⟩ := k y t a
  have hl : LIST_TYPE STRING_TYPE (part::acc) (consV (STRING_v part) av) := ⟨_,_,rfl,rfl,ha⟩
  rcases g with ⟨rfl,done⟩ | ⟨rfl,S,guard,more⟩
  · refine ⟨_,j,?_⟩
    apply rightCase _ (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    apply bindMatch (STRING_v (glued (part::acc)))
    · apply accCase (ctorFast rfl) (lookupFast rfl) ha
      · intro e
        apply returnVar (y := STRING_v part) (lookupFast rfl)
        intro t h
        refine ⟨?_,h⟩
        rw [e]
        cases part
        simp [glued,REVERSE,mlstring.concat,FLAT,MAP,strlit]
      apply bindCons _ _ (ctorFast rfl) (lookupFast rfl) (lookupFast rfl)
      apply bindRev _ _ hl rfl (lookupLong rfl) (moreArgs (lookupFast rfl) rfl)
      intro z hz
      rw [cf.cf]
      apply local_elim
      have hc : Arrow (LIST_TYPE STRING_TYPE) STRING_TYPE mlstring.concat StringProg.string_concat_v := concatArrow _
      exact ⟨_,_,lookupLong rfl,moreArgs (lookupFast rfl) rfl,arrowFrame hc hz⟩
    exact returnSome _ (ctorFast rfl) (lookupFast rfl) done
  · refine ⟨_,j,?_⟩
    apply leftCase _ (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    apply letCall guard
    · rfl
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) rfl
    intro z
    apply onHeap
    intro s h
    obtain ⟨d,L,hz,hL,last,again⟩ := more z s h
    refine ⟨_,hL,?_⟩
    rw [cf.cf]
    apply local_elim
    refine ⟨_,_,lookupFast rfl,hz,?_,?_⟩
    · intro e
      apply bindCons _ _ (ctorFast rfl) (lookupFast rfl) (lookupFast rfl)
      apply letCall (arrowFrame (x := c) (xv := Litv (ast.Char c)) strArrow rfl)
      · rfl
      · exact lookupLong rfl
      · exact moreArgs (lookupFast rfl) rfl
      intro u
      apply onHeap
      rintro t ⟨hu,h⟩
      refine ⟨_,h,?_⟩
      apply bindCons _ _ (ctorFast rfl) (lookupFast rfl) (lookupFast rfl)
      have hh : LIST_TYPE STRING_TYPE (implode [c]::part::acc) (consV u (consV (STRING_v part) av)) :=
        ⟨_,_,rfl,hu,hl⟩
      apply bindRev _ _ hh rfl (lookupLong rfl) (moreArgs (lookupFast rfl) rfl)
      intro w hw
      apply bindKnown _ (concatKnown p _ _ w hw)
      · rfl
      · exact lookupLong rfl
      · exact moreArgs (lookupFast rfl) rfl
      let res := finishLine c part acc
      have hs : Arrow STRING_TYPE NUM strlen StringProg.string_size_v := lengthArrow _
      apply letCall (arrowFrame (x := res) (xv := STRING_v res) hs rfl)
      · rfl
      · exact lookupLong rfl
      · exact moreArgs (lookupFast rfl) rfl
      intro y
      apply onHeap
      rintro t ⟨hy,h⟩
      rw [show y = NUM_v (strlen res) from hy]
      refine ⟨_,h,?_⟩
      apply bindKnown _ (numTest p _ (strlen res) 1)
      · rfl
      · exact lookupFast rfl
      · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
      rw [cf.cf]
      apply local_elim
      have l := last e
      refine ⟨Boolv (strlen res=1),strlen res=1,lookupFast rfl,rfl,?_,?_⟩
      · intro yes
        rw [if_pos yes] at l
        exact returnNone (ctorFast rfl) l
      · intro no
        rw [if_neg no] at l
        exact returnSome _ (ctorFast rfl) (lookupFast rfl) l
    · intro no
      apply bindCons _ _ (ctorFast rfl) (lookupFast rfl) (lookupFast rfl)
      rw [cf.cf]
      apply local_elim
      exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl)
        (moreArgs (lookupFast rfl) rfl)),again no⟩

theorem glueChar (l : List mlstring) (xs : List char) :
    glued (implode xs::l) = mlstring.strcat (glued l) (implode xs) := by
  have flat (ys : List (List char)) : FLAT (ys ++ [xs]) = FLAT ys ++ xs := by
    induction ys <;> simp_all [FLAT]
  simp [glued,REVERSE,mlstring.strcat,mlstring.concat,FLAT,MAP,strlit,flat]

theorem joinStr (x y z : mlstring) :
    mlstring.strcat (mlstring.strcat x y) z = mlstring.strcat x (mlstring.strcat y z) := by
  cases x; cases y; cases z
  simp [mlstring.strcat,mlstring.concat,FLAT,MAP,strlit]

theorem lastSize (c : char) (xs : List char) (l : List mlstring) :
    strlen (finishLine c (implode xs) l) = strlen (glued l) + xs.length + 1 := by
  rw [finishLine,glueChar,glueChar]
  cases glued l
  simp [mlstring.strcat,mlstring.concat,FLAT,MAP,strlit,strlen,LENGTH,Nat.add_assoc]
end Aux.M7PartA
