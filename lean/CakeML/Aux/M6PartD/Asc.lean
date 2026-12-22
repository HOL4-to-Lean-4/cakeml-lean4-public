import CakeML.Aux.M6PartD.Hash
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


abbrev give (P : v → Prop) (H : hprop) := POSTv fun x => STAR (set_sep.cond (P x)) H

theorem chain {P : v → Prop}
    (hb : htriple_valid p b e H (give P H))
    (ha : ∀ z, P z → htriple_valid p a e H (POSTv fun g => SEP_EXISTS fun J =>
      STAR J (set_sep.cond (app p g [z] J Q)))) :
    htriple_valid p (App Opapp [a,b]) e H Q := by
  intro s i k hs hi
  obtain ⟨r,j,g,u,h3,hj,he⟩ := hb s i k hs hi
  cases r <;> try exact False.elim hj.2
  rename_i z
  obtain ⟨m,t,ht,hty,hx,rfl⟩ := he
  obtain ⟨_,w,hw,⟨rfl,hz⟩,hj⟩ := hj
  have eq := (SPLIT_emp1 _ _).mp hw
  subst w
  obtain ⟨r,j',g',u,h3',hj',he⟩ := ha z hz t _ _ (joinFrame h3) hj
  cases r <;> try exact False.elim hj'.2
  rename_i f
  obtain ⟨n,t',ht',hty',hx',rfl⟩ := he
  obtain ⟨J,hj'⟩ := hj'
  obtain ⟨hj',hap⟩ := stripPure hj'
  rw [app] at hap
  obtain ⟨env,body,r,w,d,h,sp,hop,hq,he⟩ := hap _ _ _ (joinFrame h3') hj'
  refine ⟨r,w,_,h,dropFrame h3.2.2.1 (dropFrame h3'.2.2.1 sp),hq,?_⟩
  refine shiftRun (exprStable (s := t') (e := env) (a := body)) (m+n+1) (t.clock+t'.clock)
    (hty'.trans hty) (hx'.trans hx) ?_ ?_
  · intro l
    have hb' := evaluate_add_to_clock_lemma (n+(l+1)) [b] {s with clock := m} t _ e ht (by simp)
    have ha' := evaluate_add_to_clock_lemma (t.clock+(l+1)) [a] {t with clock := n} t' _ e ht' (by simp)
    unfold exprRun evaluate_ck
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,show REVERSE [a,b] = [b,a] from rfl,
      evaluate_cons,show l+(m+n+1) = m+(n+(l+1)) by omega,hb']
    dsimp only
    rw [show t.clock + (n+(l+1)) = n+(t.clock+(l+1)) by omega,ha']
    dsimp only
    rw [show REVERSE ([z] ++ [f]) = [f,z] from rfl,hop]
    simp [dec_clock,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    rw [show l + (t.clock + (t'.clock + 1)) - 1 = l + (t.clock + t'.clock) by omega]
  · exact he

theorem ternary {d : exp} {P R S : v → Prop}
    (hf : val e a = some f) (hb : htriple_valid p b e H (give P H))
    (hc : htriple_valid p c e H (give R H)) (hd : htriple_valid p d e H (give S H))
    (call : ∀ u w z, P u → R w → S z → app p f [u,w,z] H Q) :
    htriple_valid p (App Opapp [App Opapp [App Opapp [a,b],c],d]) e H Q := by
  refine chain hd ?_
  intro z hz
  refine chain hc ?_
  intro w hw
  refine chain hb ?_
  intro u hu
  refine resultVal hf ?_
  exact fun _ hi => ⟨H,starPure hi (call u w z hu hw hz)⟩

theorem giveVar (x : v) (hx : val e a = some x) :
    htriple_valid p a e H (give (fun z => z = x) H) :=
  resultVal hx fun _ hi => pureStar rfl hi

theorem giveFun {m : varN} :
    htriple_valid p (Fun m a) e H (give (fun z => z = Closure e m a) H) := by
  intro s i k hs hi
  exact ⟨.Val (Closure e m a),i,_,_,splitEmpty hs,pureStar rfl hi,s.clock,s,
    by simp [evaluate_ck,evaluate],rfl,rfl,rfl⟩

def addPair (env : sem_env v) : v := Closure env (mlit "v3")
  (Fun (mlit "v2") (Fun (mlit "v1") (Con (some (Short (mlit "::")))
    [Con none [Var (Short (mlit "v3")), Var (Short (mlit "v2"))], Var (Short (mlit "v1"))])))

theorem addPairCall (p : ffi_proj φ) (env : sem_env v) (H : hprop) (k u t : v)
    (hc : getName env.c (Short (mlit "::")) = some (2,consTag)) :
    app p (addPair env) [k,u,t] H (give (fun z => z = consVal (Conv none [k,u]) t) H) := by
  unfold addPair
  apply moreArg
  apply moreArg
  apply lastArg
  intro s i j hs hi
  refine ⟨.Val (consVal (Conv none [k,u]) t),i,_,_,splitEmpty hs,pureStar rfl hi,s.clock,s,?_,rfl,rfl,rfl⟩
  rw [getEq] at hc
  have hk : nsLookup (nsBind (mlit "v1") t (nsBind (mlit "v2") u (nsBind (mlit "v3") k env.v)))
      (Short (mlit "v3")) = some k := by
    simp [bindLookup,show mlit "v3" ≠ mlit "v2" from (by intro h; cases h),
      show mlit "v3" ≠ mlit "v1" from (by intro h; cases h)]
  have hu : nsLookup (nsBind (mlit "v1") t (nsBind (mlit "v2") u (nsBind (mlit "v3") k env.v)))
      (Short (mlit "v2")) = some u := by
    simp [bindLookup,show mlit "v2" ≠ mlit "v1" from (by intro h; cases h)]
  have ht : nsLookup (nsBind (mlit "v1") t (nsBind (mlit "v2") u (nsBind (mlit "v3") k env.v)))
      (Short (mlit "v1")) = some t := by simp [bindLookup]
  simp only [evaluate_ck]
  rw [evaluate,if_pos (by simp [do_con_check,hc,LENGTH])]
  simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  rw [evaluate_cons,evaluate]
  simp only [ht,List.cons_append,List.nil_append]
  rw [evaluate,if_pos (by trivial)]
  simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  rw [evaluate_cons,evaluate]
  simp only [hu,List.cons_append,List.nil_append]
  rw [evaluate]
  simp [hk,build_conv,REVERSE,hc,consVal]

variable {A : α → v → Prop} {B : β → v → Prop}
open balanced_map

theorem ascTree (p : ffi_proj φ) (H : hprop) (env : sem_env v)
    (hc : getName env.c (Short (mlit "::")) = some (2,consTag))
    {t : Tree α β} {tv : v} (ht : BALANCED_MAP_TYPE A B t tv)
    {xs : List (α × β)} {xv : v} (hx : LIST_TYPE (PAIR_TYPE A B) xs xv) :
    app p foldrwithkey_v [addPair env,xv,tv] H
      (give (LIST_TYPE (PAIR_TYPE A B) (balanced_map.toAscList t ++ xs)) H) := by
  induction t generalizing xs xv tv with
  | Tip =>
    obtain rfl : tv = Conv (some (TypeStamp (mlit "Tip") 9 0)) [] := ht
    unfold foldrwithkey_v
    apply recArg
    apply moreArg
    apply lastArg
    refine matTip rfl rfl rfl ?_
    exact resultVal (x := xv) rfl fun _ hi => pureStar hx hi
  | Bin n k v l r il ir =>
    obtain ⟨i,j,u,y,w,rfl,_,hk,hv,hl,hr⟩ := ht
    rw [treeBin,List.append_assoc,List.cons_append]
    unfold foldrwithkey_v
    apply recArg
    apply moreArg
    apply lastArg
    refine matBin (x := i) (y := j) (z := u) (u := y) (w := w) rfl rfl rfl ?_
    refine ternary (f := foldrwithkey_v)
      (R := LIST_TYPE (PAIR_TYPE A B) ((k,v)::(balanced_map.toAscList r ++ xs)))
      rfl (giveVar (addPair env) rfl) ?_ (giveVar y rfl) ?_
    · refine ternary (f := addPair env) rfl (giveVar j rfl) (giveVar u rfl)
        (call3 (ir hr hx) rfl) ?_
      intro j' u' z hj hu hz
      subst j' u'
      refine weakenV (addPairCall p env H j u z hc) ?_
      rintro b g ⟨_,_,sp,⟨rfl,rfl⟩,hg⟩
      exact ⟨_,_,sp,⟨rfl,_,_,rfl,⟨j,u,rfl,hk,hv⟩,hz⟩,hg⟩
    · rintro _ z _ rfl hz rfl
      exact il hl hz

theorem ascMap (p : ffi_proj φ) (H : hprop)
    {m : mlmap.map α β} (hm : MAP_TYPE A B m x) :
    app p toasclist_v_0 [x] H
      (give (LIST_TYPE (PAIR_TYPE A B) (mlmap.toAscList m)) H) := by
  obtain ⟨cv,tv,rfl,_,ht⟩ := hm
  unfold toasclist_v_0
  apply lastArg
  refine matMap (x := cv) (y := tv) rfl rfl (by intro h; cases h) ?_
  refine call1 (f := toasclist_v) (vs := [tv]) ?_ rfl
  unfold toasclist_v
  apply lastArg
  refine ternary (f := foldrwithkey_v) (R := fun u => u = nilVal)
    rfl giveFun (conVal (vs := []) (st := nilTag) rfl rfl fun _ hi => pureStar rfl hi)
    (giveVar tv rfl) ?_
  rintro _ _ tv' rfl rfl htv
  subst tv'
  have ha := ascTree p H
    ({ml_prog.merge_env MapProg_env_37 (ml_prog.merge_env MapProg_env_0 ml_prog.init_env)
      with v := nsBind (mlit "v4") tv (ml_prog.merge_env MapProg_env_37 (ml_prog.merge_env MapProg_env_0 ml_prog.init_env)).v})
    rfl ht (xs := []) (xv := nilVal) rfl
  rw [List.append_nil] at ha
  exact ha

theorem changeRep {S : α → v → Prop} {T : β → v → Prop} {F : α → α → α}
    {G : β → β → β} (q : α → β) (eq : ∀ a b, q (F a b) = G (q a) (q b))
    (rel : ∀ a z, S a z ↔ T (q a) z)
    (h : Arrow T (Arrow T T) G f) : Arrow S (Arrow S S) F f := by
  intro a z hz rs po
  obtain ⟨e,b,m,r,u,ho,he,hu⟩ := h (q a) z ((rel _ _).mp hz) rs po
  refine ⟨e,b,m,r,u,ho,he,?_⟩
  intro a' z' hz' rs' po'
  obtain ⟨e',b',m',r',u',ho',he',hu'⟩ := hu (q a') z' ((rel _ _).mp hz') rs' po'
  exact ⟨e',b',m',r',u',ho',he',(rel _ _).mpr (by rw [eq]; exact hu')⟩

theorem mergeArrow (A : α → v → Prop) (B : β → v → Prop) :
    Arrow (MAP_TYPE A B) (Arrow (MAP_TYPE A B) (MAP_TYPE A B)) mlmap.union union_1_v := by
  by_cases ha : Nonempty α
  · by_cases hb : Nonempty β
    · exact (mlmap_op_v_thms A B A).2.2.1
    have tip (m : mlmap.map α β) : m.tree = Tip := by
      cases m.tree with
      | Tip => rfl
      | Bin _ _ b _ _ => exact (hb ⟨b⟩).elim
    refine changeRep (fun m => mlmap.empty m.cmp) ?_ ?_ (mlmap_op_v_thms A NUM A).2.2.1
    · intro m n; simp [mlmap.empty,mlmap.union,balanced_map.union]
    · intro m z
      simp only [MAP_TYPE,tip,mlmap.empty,BALANCED_MAP_TYPE]
  · have tip (m : mlmap.map α β) : m.tree = Tip := by
      cases m.tree with
      | Tip => rfl
      | Bin _ k _ _ _ => exact (ha ⟨k⟩).elim
    let D : Nat → v → Prop := fun _ _ => False
    refine changeRep (fun _ => mlmap.empty (fun _ _ => EQUAL)) ?_ ?_
      (mlmap_op_v_thms D NUM D).2.2.1
    · intro m n; simp [mlmap.empty,mlmap.union,balanced_map.union]
    · intro m z
      simp only [MAP_TYPE,tip,mlmap.empty,BALANCED_MAP_TYPE]
      constructor
      · rintro ⟨u,w,rfl,_,hw⟩
        exact ⟨u,w,rfl,fun _ _ h => False.elim h,hw⟩
      · rintro ⟨u,w,rfl,_,hw⟩
        exact ⟨u,w,rfl,fun x => (ha ⟨x⟩).elim,hw⟩

end Aux.M6PartD
