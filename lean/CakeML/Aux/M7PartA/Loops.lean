import CakeML.Aux.M7PartA.Sequences
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog
variable {φ : Type} {p : ffi_proj φ} {H : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def firstList := Pcon (some (Short (mlit "[]"))) []
def secondList := Pcon (some (Short (mlit "::"))) [Pvar (mlit "x"),Pvar (mlit "xs")]

theorem emptyListCase {e : sem_env v} {a b : exp} {u : exp}
    (h0 : nsLookup e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0))
    (h1 : nsLookup e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (hx : exp2v e u = some (Conv (some (TypeStamp (mlit "[]") 1 0)) []))
    (h : cf.cf p a e H Q) :
    cf.cf p (Mat u [(firstList,a),(secondList,b)]) e H Q := by
  rw [cf.cf]
  apply local_elim
  refine ⟨_,hx,?_⟩
  simp only [List.map_cons,List.map_nil,cf_cases]
  apply local_elim
  constructor
  · have eq : ∀ i j, v_of_pat_norest e.c firstList i j =
        some (Conv (some (TypeStamp (mlit "[]") 1 0)) []) ↔ i = [] ∧ j = [] := by
      intro i j
      cases i <;> cases j <;> simp [firstList,v_of_pat_norest,v_of_pat,v_of_pat_list,h0]
    rw [if_pos ⟨_,_,(eq _ _).mpr ⟨rfl,rfl⟩⟩]
    intro i j hij
    obtain ⟨rfl,rfl⟩ := (eq _ _).mp hij
    refine ⟨?_,h⟩
    simp [can_pmatch_all,secondList,pmatch,h1,same_type,same_ctor,LENGTH]
  · intro s
    simp [validate_pat,firstList,pat_typechecks,pmatch,pmatch_list,h0,same_type,same_ctor,
      LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]

theorem fullListCase {e : sem_env v} {a b : exp} {u : exp} (x y : v)
    (h0 : nsLookup e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0))
    (h1 : nsLookup e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (hx : exp2v e u = some (Conv (some (TypeStamp (mlit "::") 1 1)) [x,y]))
    (h : cf.cf p b (extend_env (pat_bindings (secondList)).reverse [x,y] e) H Q) :
    cf.cf p (Mat u [(firstList,a),(secondList,b)]) e H Q := by
  rw [cf.cf]
  apply local_elim
  refine ⟨_,hx,?_⟩
  simp only [List.map_cons,List.map_nil,cf_cases]
  apply local_elim
  constructor
  · rw [if_neg]
    · apply local_elim
      constructor
      · have eq : ∀ i j, v_of_pat_norest e.c (secondList) i j =
            some (Conv (some (TypeStamp (mlit "::") 1 1)) [x,y]) ↔ i = [x,y] ∧ j = [] := by
          intro i j
          rcases i with _|⟨a,_|⟨b,_|xs⟩⟩ <;> cases j <;>
            simp [secondList,v_of_pat_norest,v_of_pat,v_of_pat_list,h1]
        rw [if_pos ⟨_,_,(eq _ _).mpr ⟨rfl,rfl⟩⟩]
        intro i j hij
        obtain ⟨rfl,rfl⟩ := (eq _ _).mp hij
        exact ⟨trivial,h⟩
      · intro s
        simp [validate_pat,secondList,pat_typechecks,pmatch,pmatch_list,h1,same_type,same_ctor,
          LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]
        intro ha; have := congrArg keyOf ha; contradiction
    · rintro ⟨i,j,g⟩
      cases i <;> cases j <;> simp [firstList,v_of_pat_norest,v_of_pat,v_of_pat_list,h0] at g
  · intro s
    simp [validate_pat,firstList,pat_typechecks,pmatch,h0,same_type,same_ctor,
      LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]

def firstOption := Pcon (some (Short (mlit "None"))) []
def secondOption (name : mlstring) := Pcon (some (Short (mlit "Some"))) [Pvar name]

theorem emptyOptionCase {e : sem_env v} {a b : exp} {name : mlstring} {u : exp}
    (h0 : nsLookup e.c (Short (mlit "None")) = some (0,TypeStamp (mlit "None") 2 0))
    (h1 : nsLookup e.c (Short (mlit "Some")) = some (1,TypeStamp (mlit "Some") 2 1))
    (hx : exp2v e u = some (Conv (some (TypeStamp (mlit "None") 2 0)) []))
    (h : cf.cf p a e H Q) :
    cf.cf p (Mat u [(firstOption,a),(secondOption name,b)]) e H Q := by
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
    simp [can_pmatch_all,secondOption,pmatch,h1,same_type,same_ctor,LENGTH]
  · intro s
    simp [validate_pat,firstOption,pat_typechecks,pmatch,pmatch_list,h0,same_type,same_ctor,
      LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]

theorem fullOptionCase {e : sem_env v} {a b : exp} {name : mlstring} {u : exp} (x : v)
    (h0 : nsLookup e.c (Short (mlit "None")) = some (0,TypeStamp (mlit "None") 2 0))
    (h1 : nsLookup e.c (Short (mlit "Some")) = some (1,TypeStamp (mlit "Some") 2 1))
    (hx : exp2v e u = some (Conv (some (TypeStamp (mlit "Some") 2 1)) [x]))
    (h : cf.cf p b (extend_env (pat_bindings (secondOption name)).reverse [x] e) H Q) :
    cf.cf p (Mat u [(firstOption,a),(secondOption name,b)]) e H Q := by
  rw [cf.cf]
  apply local_elim
  refine ⟨_,hx,?_⟩
  simp only [List.map_cons,List.map_nil,cf_cases]
  apply local_elim
  constructor
  · rw [if_neg]
    · apply local_elim
      constructor
      · have eq : ∀ i j, v_of_pat_norest e.c (secondOption name) i j =
            some (Conv (some (TypeStamp (mlit "Some") 2 1)) [x]) ↔ i = [x] ∧ j = [] := by
          intro i j
          rcases i with _|⟨a,_|xs⟩ <;> cases j <;>
            simp [secondOption,v_of_pat_norest,v_of_pat,v_of_pat_list,h1]
        rw [if_pos ⟨_,_,(eq _ _).mpr ⟨rfl,rfl⟩⟩]
        intro i j hij
        obtain ⟨rfl,rfl⟩ := (eq _ _).mp hij
        exact ⟨trivial,h⟩
      · intro s
        simp [validate_pat,secondOption,pat_typechecks,pmatch,pmatch_list,h1,same_type,same_ctor,
          LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]
    · rintro ⟨i,j,g⟩
      cases i <;> cases j <;> simp [firstOption,v_of_pat_norest,v_of_pat,v_of_pat_list,h0] at g
  · intro s
    simp [validate_pat,firstOption,pat_typechecks,pmatch,h0,same_type,same_ctor,
      LENGTH,pat_without_Pref_Pas,pat_bindings,pats_bindings,ALL_DISTINCT]


theorem printNil (h : set_sep.SEP_IMP H (Q (Val (Conv none [])))) :
    app p TextIO_print_list_v [nilV] H Q := by
  unfold TextIO_print_list_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply emptyListCase (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
  rw [cf.cf]
  apply local_elim
  exact ⟨[],Conv none [],trivial,rfl,rfl,h⟩

theorem printCons (x y : v) {R : v → hprop}
    (h : app p TextIO_print_v [x] H (POSTv R))
    (k : ∀ u, app p TextIO_print_list_v [y] (R u) Q) :
    app p TextIO_print_list_v [Conv (some (TypeStamp (mlit "::") 1 1)) [x,y]] H Q := by
  unfold TextIO_print_list_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply fullListCase x y (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
  apply letCall h
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro u
  rw [cf.cf]
  apply local_elim
  exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) rfl,k u⟩

def noneV := Conv (some (TypeStamp (mlit "None") 2 0)) []
def someV (x : v) := Conv (some (TypeStamp (mlit "Some") 2 1)) [x]

theorem consumeStep (i : v) {R : v → hprop}
    (h : app p TextIO_input1_v [i] H (POSTv R))
    (k : ∀ x s, R x s →
      (x = noneV ∧ set_sep.STAR (Q (Val (Conv none []))) GC s) ∨
      ∃ y J, x = someV y ∧ J s ∧ app p TextIO_consume_rest_v [i] J Q) :
    app p TextIO_consume_rest_v [i] H Q := by
  unfold TextIO_consume_rest_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply letCall h
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro x
  apply onHeap
  intro s a
  rcases k x s a with ⟨rfl,b⟩ | ⟨y,J,rfl,j,g⟩
  · refine ⟨_,b,?_⟩
    apply emptyOptionCase (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    rw [cf.cf]
    intro t ht
    refine ⟨Q (Val (Conv none [])),GC,Q,ht,?_,fun _ _ => id⟩
    exact ⟨[],Conv none [],trivial,rfl,rfl,fun _ => id⟩
  · refine ⟨J,j,?_⟩
    apply fullOptionCase y (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    rw [cf.cf]
    apply local_elim
    exact ⟨_,_,lookupFast rfl,moreArgs (lookupFast rfl) rfl,g⟩


end Aux.M7PartA
