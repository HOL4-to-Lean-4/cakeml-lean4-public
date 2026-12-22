import CakeML.Aux.M6PartD.Refs
import CakeML.Basis.HashtableProg
import CakeML.Basis.ArrayProof
noncomputable section
namespace Aux.M6PartD
open HOL mlstring ast «namespace» semanticPrimitives set_sep cfHeapsBase cfStore cfApp
open evaluate evaluateProps cf cfNormalise Classical Aux.M5PartD
open ml_translator hiding Eq And
variable {α β γ φ : Type} {p : ffi_proj φ} {e : sem_env v} {a b c : exp}
  {f x y : v} {H J : hprop} {Q : res → hprop} {U : v → hprop}

open MapProg HashtableProg
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem timesNat (p : ffi_proj φ) (H : hprop) (n m : Nat) :
    app p mlbasicsProg.times_v [NUM_v n,NUM_v m] H
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v (n*m))) H) := by
  unfold mlbasicsProg.times_v
  apply moreArg
  apply lastArg
  refine primVal (vs := [NUM_v n,NUM_v m]) rfl (by simp) ?_
  intro s
  delta do_app
  simp [NUM_v,do_arith,EVERY,check_type,the_Litv_IntLit]

theorem modNat (p : ffi_proj φ) (H : hprop) (n m : Nat) (hm : 0 ≠ m) :
    app p mlbasicsProg.mod_1_v [NUM_v n,NUM_v m] H
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v (n%m))) H) := by
  unfold mlbasicsProg.mod_1_v
  apply moreArg
  apply lastArg
  refine primVal (vs := [NUM_v n,NUM_v m]) rfl (by simp) ?_
  intro s
  delta do_app
  simp [NUM_v,do_arith,EVERY,check_type,the_Litv_IntLit,int_mod,Ne.symm hm]
  exact Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)

theorem readLoc (p : ffi_proj φ) (r x : v) :
    app p mlbasicsProg.deref_v [r] (REF r x) (POSTv fun u => STAR (set_sep.cond (u=x)) (REF r x)) := by
  unfold mlbasicsProg.deref_v
  refine appOp (vs := [r]) (by rw [← valsEq]; rfl) (by simp) ?_
  intro i k s hs hi
  obtain ⟨l,ha,hl⟩ := readCell (x := r) (d := Refv x) hs (withEmp hi)
  refine ⟨s.refs,i,x,hs,pureStar rfl hi,?_⟩
  rw [ha]
  delta do_app
  simp only [hl]

theorem setLoc (p : ffi_proj φ) (r x z : v) :
    app p mlbasicsProg.assign_v [r,z] (REF r x)
      (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (REF r z)) := by
  unfold mlbasicsProg.assign_v
  apply moreArg
  refine appOp (vs := [r,z]) (by rw [← valsEq]; rfl) (by simp) ?_
  intro i k s hs hi
  obtain ⟨l,j,ha,_,hw,hj,hnew⟩ := writeCell (x := r) (d := Refv x) (F := emp)
    hs (withEmp hi) (Refv z) trivial
  refine ⟨_,j,UNIT_v (),hj,pureStar rfl (fromEmp hnew),?_⟩
  rw [ha]
  delta do_app
  simp only [hw]
  rfl

theorem arrowThree {δ : Type} (p : ffi_proj φ) (H : hprop) {A : α → v → Prop} {B : β → v → Prop}
    {C : γ → v → Prop} {D : δ → v → Prop} {g : α → β → γ → δ} {u : α} {w : β} {t : γ} {z : v}
    (hg : Arrow A (Arrow B (Arrow C D)) g f) (hu : A u x) (hw : B w y) (ht : C t z) :
    app p f [x,y,z] H (POSTv fun r => STAR (set_sep.cond (D (g u w t) r)) H) := by
  have h := arrowOne p H hg hu
  simp only [app] at h ⊢
  intro i k s hs hi
  obtain ⟨env,a,r,j,d,t,sp,hop,hj,he⟩ := h i k s hs hi
  cases r <;> try exact False.elim hj.2
  obtain ⟨_,m,hm,⟨rfl,hv⟩,hj⟩ := hj
  have := (SPLIT_emp1 _ _).mp hm
  subst m
  rename_i z'
  exact ⟨env,a,.Val z',j,d,t,sp,hop,⟨H,starPure hj (arrowTwo p H hv hw ht)⟩,he⟩

theorem tableMat {u r hf cmp : v} {ps : List pat} {bs : List (varN × v)}
    (hx : val e a = some (Conv hashtable_con_stamp [u,r,hf,cmp]))
    (hc : getName e.c (Short (mlit "Hashtable")) = some (4,TypeStamp (mlit "Hashtable") 12 0))
    (len : ps.length = 4) (hd : ALL_DISTINCT (pats_bindings ps))
    (hp : ∀ s, pmatch_list e.c s ps [u,r,hf,cmp] [] = Match bs)
    (h : htriple_valid p b {e with v := nsAppend (alist_to_ns bs) e.v} H Q) :
    htriple_valid p (Mat a [(Pcon (some (Short (mlit "Hashtable"))) ps,b)]) e H Q := by
  rw [valEq] at hx
  rw [getEq] at hc
  refine validOfEval ?_ h
  intro s
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hx]
  simp [HD,MAP,can_pmatch_all,pmatch,LENGTH,evaluate_match,pat_bindings,hd,hc,hp,len,
    hashtable_con_stamp,same_type,same_ctor]

theorem everyMem {P : α → Prop} {xs : List α} : EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp_all [EVERY]

theorem preH (h : ∀ i, H i → J i) (hb : htriple_valid p a e J Q) : htriple_valid p a e H Q :=
  fun s i k hs hi => hb s i k hs (h i hi)

theorem postH {V : v → hprop} (h : htriple_valid p a e H (POSTv U))
    (h' : ∀ z i, U z i → V z i) : htriple_valid p a e H (POSTv V) := by
  intro s i k hs hi
  obtain ⟨r,j,g,t,sp,hj,he⟩ := h s i k hs hi
  refine ⟨r,j,g,t,sp,?_,he⟩
  cases r <;> try exact False.elim hj.2
  exact h' _ _ hj

theorem matMap {m n : varN}
    (hx : val e a = some (Conv (some (TypeStamp (mlit "Map") 10 0)) [x,y]))
    (hl : getName e.c (Short (mlit "Map")) = some (2,TypeStamp (mlit "Map") 10 0))
    (hne : n ≠ m)
    (h : htriple_valid p b {e with v := nsAppend (alist_to_ns [(n,y),(m,x)]) e.v} H Q) :
    htriple_valid p (Mat a [(Pcon (some (Short (mlit "Map"))) [Pvar m,Pvar n],b)]) e H Q := by
  rw [valEq] at hx
  rw [getEq] at hl
  refine validOfEval ?_ h
  intro s
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hx]
  simp [HD,MAP,can_pmatch_all,pmatch,pmatch_list,hl,same_type,same_ctor,LENGTH,
    evaluate_match,ALL_DISTINCT,pat_bindings,pats_bindings,hne]

theorem matTip 
    (hx : val e c = some (Conv (some (TypeStamp (mlit "Tip") 9 0)) []))
    (hl : getName e.c (Short (mlit "Tip")) = some (0,TypeStamp (mlit "Tip") 9 0))
    (hr : getName e.c (Short (mlit "Bin")) = some (5,TypeStamp (mlit "Bin") 9 1))
    (h : htriple_valid p a {e with v := nsAppend (alist_to_ns []) e.v} H Q) :
    htriple_valid p (Mat c [(Pcon (some (Short (mlit "Tip"))) [],a),
      (Pcon (some (Short (mlit "Bin"))) [Pvar (mlit "v5"),Pvar (mlit "v4"),Pvar (mlit "v3"),
        Pvar (mlit "v2"),Pvar (mlit "v1")],b)]) e H Q := by
  rw [valEq] at hx
  rw [getEq] at hl hr
  refine validOfEval ?_ h
  intro s
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hx]
  simp [HD,MAP,can_pmatch_all,pmatch,pmatch_list,hl,hr,same_type,same_ctor,LENGTH,
    evaluate_match,pat_bindings,pats_bindings,ALL_DISTINCT]

theorem matBin {z u w : v}
    (hx : val e c = some (Conv (some (TypeStamp (mlit "Bin") 9 1)) [x,y,z,u,w]))
    (hl : getName e.c (Short (mlit "Tip")) = some (0,TypeStamp (mlit "Tip") 9 0))
    (hr : getName e.c (Short (mlit "Bin")) = some (5,TypeStamp (mlit "Bin") 9 1))
    (h : htriple_valid p b {e with v := nsAppend (alist_to_ns [(mlit "v1",w),(mlit "v2",u),(mlit "v3",z),(mlit "v4",y),(mlit "v5",x)]) e.v} H Q) :
    htriple_valid p (Mat c [(Pcon (some (Short (mlit "Tip"))) [],a),
      (Pcon (some (Short (mlit "Bin"))) [Pvar (mlit "v5"),Pvar (mlit "v4"),Pvar (mlit "v3"),
        Pvar (mlit "v2"),Pvar (mlit "v1")],b)]) e H Q := by
  rw [valEq] at hx
  rw [getEq] at hl hr
  refine validOfEval ?_ h
  intro s
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hx]
  have hd : ALL_DISTINCT [mlit "v1",mlit "v2",mlit "v3",mlit "v4",mlit "v5"] := by
    simp [ALL_DISTINCT] <;> repeat' first | constructor | (intro h; cases h)
  simp [HD,MAP,can_pmatch_all,pmatch,pmatch_list,hl,hr,same_type,same_ctor,LENGTH,
    evaluate_match,pat_bindings,pats_bindings,hd,ALL_DISTINCT.eq_1]

variable {A : α → v → Prop} {B : β → v → Prop} {m : mlmap.map α β}

theorem nullMap (p : ffi_proj φ) (H : hprop) (h : MAP_TYPE A B m x) :
    app p null_1_v_0 [x] H (POSTv fun u => STAR (set_sep.cond (u = Boolv (mlmap.null m))) H) := by
  obtain ⟨cv,tv,rfl,_,ht⟩ := h
  unfold null_1_v_0
  apply lastArg
  refine matMap (x := cv) (y := tv) rfl rfl (by intro h; cases h) ?_
  refine call1 (f := null_1_v) (vs := [tv]) ?_ rfl
  unfold null_1_v
  apply lastArg
  unfold mlmap.null balanced_map.null
  cases eq : m.tree with
  | Tip =>
    rw [eq] at ht
    obtain rfl : tv = Conv (some (TypeStamp (mlit "Tip") 9 0)) [] := ht
    refine matTip rfl rfl rfl ?_
    refine primVal (vs := [NUM_v 0,NUM_v 0]) rfl (by simp) ?_
    intro s
    delta do_app
    simp [NUM_v,do_test,dest_Litv,int_cmp]
  | Bin n k z l r =>
    rw [eq] at ht
    obtain ⟨i,j,u,y,w,rfl,_⟩ := ht
    refine matBin (x := i) (y := j) (z := u) (u := y) (w := w) rfl rfl rfl ?_
    refine primVal (vs := [NUM_v 0,NUM_v 0]) rfl (by simp) ?_
    intro s
    delta do_app
    simp [NUM_v,do_test,dest_Litv,int_cmp]

theorem mapRead (p : ffi_proj φ) (H : hprop) {k : α} (h : MAP_TYPE A B m x) (hk : A k y) :
    app p lookup_1_v_0 [x,y] H
      (POSTv fun u => STAR (set_sep.cond (std_prelude.OPTION_TYPE B (mlmap.lookup m k) u)) H) := by
  haveI : Nonempty α := ⟨k⟩
  by_cases hb : Nonempty β
  · exact arrowTwo p H (mlmap_op_v_thms B A B).1 h hk
  rcases m with ⟨c,t⟩
  cases t with
  | Bin _ _ b _ _ => exact (hb ⟨b⟩).elim
  | Tip =>
    obtain ⟨u,w,rfl,hu,hw⟩ := h
    have ht : MAP_TYPE A NUM (mlmap.empty c) (Conv (some (TypeStamp (mlit "Map") 10 0)) [u,w]) :=
      ⟨u,w,rfl,hu,hw⟩
    have ha := arrowTwo p H (mlmap_op_v_thms NUM A NUM).1 ht hk
    exact ha

theorem negateCall (p : ffi_proj φ) (H : hprop) (P : Prop) :
    app p mlbasicsProg.not_v [Boolv P] H
      (POSTv fun u => STAR (set_sep.cond (u = Boolv (¬ P))) H) := by
  unfold mlbasicsProg.not_v
  apply lastArg
  refine primVal (vs := [Boolv P]) rfl (by simp) ?_
  intro s
  delta do_app
  by_cases hp : P <;> simp [do_arith,check_type,EVERY,the_Boolv,hp,Boolv]

theorem andCall (P R : Prop) (hx : val e a = some (Boolv P))
    (h : htriple_valid p b e H (POSTv fun z => STAR (set_sep.cond (z = Boolv R)) H)) :
    htriple_valid p (Log Andalso a b) e H
      (POSTv fun z => STAR (set_sep.cond (z = Boolv (P ∧ R))) H) := by
  rw [valEq] at hx
  by_cases hp : P
  · rw [and_iff_right hp]
    refine validOfEval ?_ h
    intro s
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hx]
    dsimp only [HD]
    rw [show do_log Andalso (Boolv P) b = some (Exp b) by simp [do_log,hp]]
  · intro s i k hs hi
    refine ⟨.Val (Boolv P),i,_,_,splitEmpty hs,pureStar (by simp [hp]) hi,s.clock,s,?_,rfl,rfl,rfl⟩
    simp only [evaluate_ck]
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hx]
    dsimp only [HD]
    rw [show do_log Andalso (Boolv P) b = some (semanticPrimitives.Val (Boolv P)) by
      simp [do_log,hp,Boolv]]

def cut [Nonempty α] (m : mlmap.map α β) (k : α) :=
  if h : Nonempty β then mlmap.delete m k else m

theorem mapCut (p : ffi_proj φ) (H : hprop) [Nonempty α] {k : α} (h : MAP_TYPE A B m x) (hk : A k y) :
    app p delete_1_v_0 [x,y] H (POSTv fun u => STAR (set_sep.cond (MAP_TYPE A B (cut m k) u)) H) := by
  unfold cut
  split
  · exact arrowTwo p H (mlmap_op_v_thms A B A).2.2.2.1 h hk
  rename_i hb
  rcases m with ⟨c,t⟩
  cases t with
  | Bin _ _ b _ _ => exact (hb ⟨b⟩).elim
  | Tip =>
    obtain ⟨u,w,rfl,hu,hw⟩ := h
    have ht : MAP_TYPE A NUM (mlmap.empty c) (Conv (some (TypeStamp (mlit "Map") 10 0)) [u,w]) :=
      ⟨u,w,rfl,hu,hw⟩
    have ha := arrowTwo p H (mlmap_op_v_thms A NUM A).2.2.2.1 ht hk
    refine weakenV ha ?_
    rintro z i ⟨l,j,hs,⟨rfl,cv,tv,rfl,hc,ht⟩,hj⟩
    exact ⟨_,_,hs,⟨rfl,_,_,rfl,hc,ht⟩,hj⟩

theorem removeEmpty {h : fmap α β} (k : α) (hb : ¬ Nonempty β) : fdomsub h k = h := by
  apply mapExt
  intro x
  apply optExt
  intro y
  exact (hb ⟨y⟩).elim

theorem unchanged [Nonempty α] (xs : List α) (i : Nat) :
    LUPDATE (EL i xs) i xs = xs := by
  induction xs generalizing i with
  | nil => simp [LUPDATE]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ n => exact congrArg (List.cons x) (ih n)

end Aux.M6PartD
