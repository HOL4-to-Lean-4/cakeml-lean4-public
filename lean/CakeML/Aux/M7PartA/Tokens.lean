import CakeML.Aux.M7PartA.Line
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open ml_translator hiding Eq And
open StringProg
variable {e : sem_env v} {z u a b : exp} {P R : v → Prop}
theorem evalApply {X : v → Prop}
    (hf : ml_translator.Eval e z (fun v => AppReturns X v R)) (ha : ml_translator.Eval e a X) :
    ml_translator.Eval e (App Opapp [z,a]) R :=
  Eval_Arrow (fun _ : Unit => X) (fun _ : Unit => R) (fun _ => ()) _ _ _ ()
    (by
      intro rs po
      obtain ⟨w,m,q,g,h⟩ := hf rs po
      exact ⟨w,m,q,g,fun _ => h⟩) ha

theorem mkArg {n : mlstring}
    (h : ∀ x, P x → ml_translator.Eval (write n x e) a R) :
    ml_translator.Eval e (Fun n a) (fun v => AppReturns P v R) := by
  apply Aux.M5PartA.funIff.mpr
  intro x hx rs po
  obtain ⟨w,m,q,g,j⟩ := h x hx rs po
  exact ⟨_,_,m,q,w,rfl,g,j⟩

theorem mkRec {n f : mlstring}
    (h : ∀ x, P x → ml_translator.Eval (write n x (write_rec [(f,n,a)] e e)) a R) :
    AppReturns P (Recclosure e [(f,n,a)] f) R := by
  intro x hx rs po
  obtain ⟨w,m,q,g,j⟩ := h x hx rs po
  refine ⟨_,_,m,q,w,?_,g,j⟩
  simp [do_opapp,find_recfun,ALL_DISTINCT,MAP,write,write_rec,build_rec_env]

theorem mkIf {d : Prop} (h : ml_translator.Eval e z (BOOL d))
    (hp : d → ml_translator.Eval e a P) (hn : ¬d → ml_translator.Eval e b P) :
    ml_translator.Eval e (ast.If z a b) P := by
  apply Aux.M5PartA.ifEval h
  intro y hy
  rw [show y = Boolv d from hy]
  by_cases hd : d
  · exact ⟨a,by simp [do_if,hd],hp hd⟩
  · exact ⟨b,by simp [do_if,hd,Boolv],hn hd⟩

theorem atName {n : mlstring} {x : v} (h : P x)
    (hx : nsLookup e.v (Short n) = some x) : ml_translator.Eval e (Var (Short n)) P :=
  Eval_Var_general _ _ x h _ hx

def tokSpec (f : char → Prop) (s : mlstring) (i j k : Nat) (fn : v) :=
  AppReturns (Arrow CHAR BOOL f) fn fun g =>
    AppReturns (STRING_TYPE s) g fun g =>
    AppReturns (NUM i) g fun g =>
    AppReturns (NUM j) g fun g =>
    AppReturns (NUM k) g (LIST_TYPE STRING_TYPE (tokens_alt_aux f s i j k))

theorem useTok {f : char → Prop} {s : mlstring} {i j k : Nat} {fn : v} {n : mlstring}
    {x y c d l : exp} (h : tokSpec f s i j k fn) (hf : nsLookup e.v (Short n) = some fn)
    (hx : ml_translator.Eval e x (Arrow CHAR BOOL f)) (hy : ml_translator.Eval e y (STRING_TYPE s))
    (hc : ml_translator.Eval e c (NUM i)) (hd : ml_translator.Eval e d (NUM j))
    (hl : ml_translator.Eval e l (NUM k)) :
    ml_translator.Eval e (App Opapp [App Opapp [App Opapp [App Opapp [App Opapp
      [Var (Short n),x],y],c],d],l]) (LIST_TYPE STRING_TYPE (tokens_alt_aux f s i j k)) :=
  evalApply (evalApply (evalApply (evalApply (evalApply (atName h hf) hx) hy) hc) hd) hl

theorem tokenizer (f : char → Prop) (s : mlstring) (i j k : Nat) (le : i ≤ j) (bd : j ≤ k)
    (sz : k ≤ strlen s) : tokSpec f s i j k tokens_alt_aux_v := by
  induction eq : k-j using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    unfold tokSpec tokens_alt_aux_v
    apply mkRec
    intro fv hf
    apply mkArg
    intro sv hs
    apply mkArg
    intro iv hi
    apply mkArg
    intro jv hj
    apply mkArg
    intro kv hk
    rw [tokens_alt_aux]
    apply mkIf (Eval_NUM_LESS _ _ _ j k (atName hj (by apply lookupVar; rfl)) (atName hk (by apply lookupVar; rfl)))
    · intro lt
      rw [dif_pos lt]
      apply mkIf (Eval_Arrow CHAR BOOL f _ _ _ (strsub s j) (atName hf (by apply lookupVar; rfl))
        (Eval_strsub _ _ _ s j (atName hs (by apply lookupVar; rfl)) (atName hj (by apply lookupVar; rfl)) (by omega)))
      · intro hit
        rw [if_pos hit]
        apply mkIf (Eval_NUM_EQ _ _ _ i j (atName hi (by apply lookupVar; rfl)) (atName hj (by apply lookupVar; rfl)))
        · intro same
          rw [if_pos same]
          apply useTok (ih _ (by omega) (i+1) (j+1) (by omega) (by omega) rfl)
          · exact lookupVar rfl
          · exact (atName hf (by apply lookupVar; rfl))
          · exact (atName hs (by apply lookupVar; rfl))
          · exact (Eval_NUM_ADD _ _ _ _ 1 (atName hi (by apply lookupVar; rfl)) (Eval_Val_NUM _ 1))
          · exact (Eval_NUM_ADD _ _ _ _ 1 (atName hj (by apply lookupVar; rfl)) (Eval_Val_NUM _ 1))
          · exact (atName hk (by apply lookupVar; rfl))
        · intro diff
          rw [if_neg diff]
          apply evalCons (ctorFast rfl)
          · exact Eval_substring _ _ _ _ _ _ _ (atName hs (by apply lookupVar; rfl)) (atName hi (by apply lookupVar; rfl))
              (Eval_NUM_SUB _ _ _ _ _ (atName hj (by apply lookupVar; rfl)) (atName hi (by apply lookupVar; rfl)) le) (by omega)
          apply useTok (ih _ (by omega) (j+1) (j+1) (by omega) (by omega) rfl)
          · exact lookupVar rfl
          · exact (atName hf (by apply lookupVar; rfl))
          · exact (atName hs (by apply lookupVar; rfl))
          · exact (Eval_NUM_ADD _ _ _ _ 1 (atName hj (by apply lookupVar; rfl)) (Eval_Val_NUM _ 1))
          · exact (Eval_NUM_ADD _ _ _ _ 1 (atName hj (by apply lookupVar; rfl)) (Eval_Val_NUM _ 1))
          · exact (atName hk (by apply lookupVar; rfl))
      · intro miss
        rw [if_neg miss]
        apply useTok (ih _ (by omega) i (j+1) (by omega) (by omega) rfl)
        · exact lookupVar rfl
        · exact (atName hf (by apply lookupVar; rfl))
        · exact (atName hs (by apply lookupVar; rfl))
        · exact (atName hi (by apply lookupVar; rfl))
        · exact (Eval_NUM_ADD _ _ _ _ 1 (atName hj (by apply lookupVar; rfl)) (Eval_Val_NUM _ 1))
        · exact (atName hk (by apply lookupVar; rfl))
    · intro done
      rw [dif_neg done]
      apply mkIf (Eval_NUM_EQ _ _ _ i j (atName hi (by apply lookupVar; rfl)) (atName hj (by apply lookupVar; rfl)))
      · intro same
        rw [if_pos same]
        exact evalNil _ _ (ctorFast rfl)
      · intro diff
        rw [if_neg diff]
        apply evalCons (ctorFast rfl)
        · exact Eval_substring _ _ _ _ _ _ _ (atName hs (by apply lookupVar; rfl)) (atName hi (by apply lookupVar; rfl))
            (Eval_NUM_SUB _ _ _ _ _ (atName hj (by apply lookupVar; rfl)) (atName hi (by apply lookupVar; rfl)) le) (by omega)
        exact evalNil _ _ (ctorFast rfl)

theorem tokArrow : Arrow (Arrow CHAR BOOL) (Arrow STRING_TYPE (LIST_TYPE STRING_TYPE)) mlstring.tokens tokens_v := by
  unfold tokens_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro fv f hf
  apply Eval_Fun
  intro sv s hs
  rw [tokens_alt]
  exact useTok (tokenizer f s 0 0 (strlen s) (by omega) (by omega) (by omega)) (lookupVar rfl)
    (atName hf (by apply lookupVar; rfl)) (atName hs (by apply lookupVar; rfl)) (Eval_Val_NUM _ 0) (Eval_Val_NUM _ 0)
    (Eval_strlen _ _ _ (atName hs (by apply lookupVar; rfl)))

open evaluate ml_monadBase
theorem matchMapped {α : Type} {X : α → v → Prop} {l : List α}
    (h0 : nsLookup e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0))
    (h1 : nsLookup e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (h : ml_translator.Eval e z (LIST_TYPE X l))
    (hn : l = [] → ml_translator.Eval e a P)
    (hc : ∀ x xs u w, l = x::xs → X x u → LIST_TYPE X xs w →
      ml_translator.Eval {e with v := nsAppend (alist_to_ns [(mlit "v2",w),(mlit "v3",u)]) e.v} b P) :
    ml_translator.Eval e (Mat z [(firstList,a),(Pcon (some (Short (mlit "::")))
      [Pvar (mlit "v3"),Pvar (mlit "v2")],b)]) P := by
  apply Aux.M5PartA.matEval h
  intro w hw s
  cases l with
  | nil =>
    rw [show w = nilV from hw]
    constructor
    · simp [can_pmatch_all,MAP,firstList,nilV,pmatch,pmatch_list,h0,h1,same_type,same_ctor,LENGTH]
    refine ⟨e,a,hn rfl,?_⟩
    intro j
    rw [evaluate_match]
    simp [firstList,nilV,pmatch,pmatch_list,h0,same_type,same_ctor,LENGTH,
      pat_bindings,pats_bindings,ALL_DISTINCT,alist_to_ns,nsAppend]
    cases e with | mk x y => cases x <;> rfl
  | cons x xs =>
    obtain ⟨u,w,rfl,hu,hw⟩ := hw
    constructor
    · simp [can_pmatch_all,MAP,firstList,pmatch,pmatch_list,h0,h1,same_type,same_ctor,LENGTH]
    refine ⟨_,b,hc x xs u w rfl hu hw,?_⟩
    intro j
    rw [evaluate_match]
    simp [firstList,pmatch,h0,same_type,same_ctor,LENGTH,
      pat_bindings,pats_bindings,ALL_DISTINCT]
    rw [evaluate_match]
    simp [pmatch,pmatch_list,h1,same_type,same_ctor,LENGTH,
      pat_bindings,pats_bindings,ALL_DISTINCT]
    intro eq
    have := congrArg keyOf eq
    contradiction

def maps {α : Type} (A : α → v → Prop) (g : mlstring → α) (xs : List mlstring) (fn : v) :=
  AppReturns (Arrow STRING_TYPE A g) fn fun h =>
    AppReturns (LIST_TYPE STRING_TYPE xs) h (LIST_TYPE A (MAP g xs))

theorem mapper {α : Type} (A : α → v → Prop) (g : mlstring → α) (xs : List mlstring) :
    maps A g xs ListProg.map_1_v := by
  induction xs with
  | nil =>
    unfold maps ListProg.map_1_v
    apply mkRec
    intro f hf
    apply mkArg
    intro y hy
    apply matchMapped (ctorFast rfl) (ctorFast rfl) (atName hy (by apply lookupVar; rfl))
    · intro _
      exact evalNil A _ (ctorFast rfl)
    · intros; contradiction
  | cons x xs ih =>
    unfold maps ListProg.map_1_v
    apply mkRec
    intro f hf
    apply mkArg
    intro y hy
    apply matchMapped (ctorFast rfl) (ctorFast rfl) (atName hy (by apply lookupVar; rfl))
    · intros; contradiction
    rintro z zs u w h hu hw
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    apply Eval_Let A (fun _ : Unit => LIST_TYPE A (MAP g (x::xs))) (fun _ => ()) _ _ _ _ (g x)
    refine ⟨Eval_Arrow STRING_TYPE A g _ _ _ x (atName hf (by apply lookupVar; rfl))
      (atName hu (by apply lookupVar; rfl)),?_⟩
    intro r hr
    apply evalCons (z := g x) (zs := MAP g xs) (ctorFast rfl) (atName hr (by apply lookupVar; rfl))
    exact evalApply (evalApply (atName ih (by apply lookupVar; rfl)) (atName hf (by apply lookupVar; rfl)))
      (atName hw (by apply lookupVar; rfl))

theorem firstApply {X Y : v → Prop} {f x : v} (h : AppReturns X f Y) (hx : X x) :
    app p f [x] H (POSTv fun u t => Y u ∧ H t) :=
  arrowFrame (a := fun _ : Unit => X) (b := fun _ : Unit => Y)
    (f := fun _ => ()) (x := ()) (fun _ => h) hx

theorem bothApply {X Y Z : v → Prop} {f x y : v}
    (h : AppReturns X f (fun g => AppReturns Y g Z)) (hx : X x) (hy : Y y) :
    app p f [x,y] H (POSTv fun u t => Z u ∧ H t) := by
  have first := firstApply (p := p) (H := H) h hx
  simp only [app] at first ⊢
  refine app_basic_weaken _ _ _ _ _ _ ?_ first
  intro r s g
  cases r with
  | Val u =>
    obtain ⟨a,b⟩ := g
    exact ⟨H,s,EMPTY,(SPLIT_emp2 ..).mpr rfl,b,rfl,firstApply a hy⟩
  | _ => exact g

theorem tokensStep {α : Type} (c i fv gv : v) (f : char → Prop) (A : α → v → Prop) (g : mlstring → α)
    (hf : Arrow CHAR BOOL f fv) (hg : Arrow STRING_TYPE A g gv) {S : v → hprop}
    (one : app p TextIO_inputLineWith_v [c,i] H (POSTv S))
    (k : ∀ y s, S y s →
      (y = noneV ∧ Q (.Val noneV) s) ∨
      ∃ l J, y = someV (STRING_v l) ∧ J s ∧
        ∀ u, LIST_TYPE A (MAP g (mlstring.tokens f l)) u → SEP_IMP J (Q (.Val (someV u)))) :
    app p TextIO_inputLineTokens_v [c,i,fv,gv] H Q := by
  unfold TextIO_inputLineTokens_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP,Fun_body,Fun_params,Option.getD]
  apply letCall one
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  intro y
  apply onHeap
  intro s hs
  rcases k y s hs with ⟨rfl,a⟩|⟨l,J,rfl,a,done⟩
  · refine ⟨_,a,?_⟩
    apply emptyOptionCase (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
    exact returnNone (ctorFast rfl) (fun _ h => h)
  refine ⟨J,a,?_⟩
  apply fullOptionCase _ (ctorFast rfl) (ctorFast rfl) (lookupFast rfl)
  have htok : app p tokens_v [fv,STRING_v l] J (POSTv fun u t =>
      LIST_TYPE STRING_TYPE (mlstring.tokens f l) u ∧ J t) := by
    apply bothApply (X := Arrow CHAR BOOL f) (Y := STRING_TYPE l) ?_ hf rfl
    intro x hx rs po
    obtain ⟨e,d,m,q,w,he,hd,hw⟩ := tokArrow f x hx rs po
    exact ⟨e,d,m,q,w,he,hd,hw l⟩
  apply letCall htok
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  intro u
  apply onHeap
  rintro t ⟨hu,a⟩
  refine ⟨_,a,?_⟩
  apply letCall (bothApply (p := p) (H := J) (mapper A g _) hg hu)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  intro w
  apply returnSome w (ctorFast rfl) (lookupFast rfl)
  exact fun t h => done w h.1 t h.2
end Aux.M7PartA
