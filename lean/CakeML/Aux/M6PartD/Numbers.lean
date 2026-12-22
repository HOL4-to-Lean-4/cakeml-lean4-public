import CakeML.Aux.M6PartD.Calls
import CakeML.Basis.MlbasicsProg

noncomputable section
namespace Aux.M6PartD
open HOL mlstring ast «namespace» semanticPrimitives set_sep cfHeapsBase cfStore cfApp
open evaluate evaluateProps cf cfNormalise Classical Aux.M5PartD mlbasicsProg
open ml_translator hiding Eq And
variable {α β γ φ : Type} {p : ffi_proj φ} {e : sem_env v} {a b c : exp}
  {f x y : v} {H J : hprop} {Q : res → hprop} {R : v → Prop}

theorem numTest (p : ffi_proj φ) (H : hprop) (n m : Nat) :
    app p eq_v [NUM_v n,NUM_v m] H (POSTv fun u => STAR (set_sep.cond (u = Boolv (n = m))) H) := by
  unfold eq_v
  apply moreArg
  apply lastArg
  refine primVal (vs := [NUM_v n,NUM_v m]) rfl (by simp) ?_
  intro s
  delta do_app
  simp [NUM_v,do_eq,lit_same_type]
  exact congrArg Boolv (propext (by omega))

theorem numInc (p : ffi_proj φ) (H : hprop) (n : Nat) :
    app p plus_v [NUM_v n,NUM_v 1] H (POSTv fun u => STAR (set_sep.cond (u = NUM_v (n+1))) H) := by
  unfold plus_v
  apply moreArg
  apply lastArg
  refine primVal (vs := [NUM_v n,NUM_v 1]) rfl (by simp) ?_
  intro s
  delta do_app
  simp [NUM_v,do_arith,EVERY,check_type,the_Litv_IntLit]

theorem numDec (p : ffi_proj φ) (H : hprop) (n : Nat) :
    app p minus_v [NUM_v (n+1),NUM_v 1] H (POSTv fun u => STAR (set_sep.cond (u = NUM_v n)) H) := by
  unfold minus_v
  apply moreArg
  apply lastArg
  refine primVal (vs := [NUM_v (n+1),NUM_v 1]) rfl (by simp) ?_
  intro s
  delta do_app
  simp [NUM_v,do_arith,EVERY,check_type,the_Litv_IntLit]

theorem frameCall {xs : List v} (K : hprop)
    (h : app p f xs H (POSTv fun u => STAR (set_sep.cond (R u)) J)) :
    app p f xs (STAR H K) (POSTv fun u => STAR (set_sep.cond (R u)) (STAR J K)) := by
  refine app_wgframe _ _ _ _ _ K _ _ h (fun _ hi => hi) ?_
  rintro r i ⟨l,m,hs,hl,hm⟩
  cases r <;> try exact False.elim hl.2
  obtain ⟨_,j,hj,⟨rfl,hz⟩,hj'⟩ := hl
  have := (SPLIT_emp1 _ _).mp hj
  subst j
  exact ⟨i,EMPTY,(SPLIT_emp2 _ _).mpr rfl,pureStar hz ⟨l,m,hs,hj',hm⟩,emp,rfl⟩

theorem swapStar (H K : hprop) : STAR H K = STAR K H := by
  funext i
  apply propext
  constructor <;> rintro ⟨l,m,hs,hl,hm⟩ <;> exact ⟨m,l,splitRight hs,hm,hl⟩

theorem frameLeft {xs : List v} (K : hprop)
    (h : app p f xs H (POSTv fun u => STAR (set_sep.cond (R u)) J)) :
    app p f xs (STAR K H) (POSTv fun u => STAR (set_sep.cond (R u)) (STAR K J)) := by
  rw [swapStar K H,swapStar K J]
  exact frameCall _ h

theorem arrowOne (p : ffi_proj φ) (H : hprop) {A : α → v → Prop} {B : β → v → Prop}
    {g : α → β} {u : α} (hg : Arrow A B g f) (hu : A u x) :
    app p f [x] H (POSTv fun z => STAR (set_sep.cond (B (g u) z)) H) := by
  have h : app p f [x] emp (POSTv fun z => set_sep.cond (B (g u) z)) := by
    rw [app]
    exact Arrow_IMP_app_basic _ _ _ _ _ hg _ _ hu
  refine app_wgframe _ _ _ _ _ H _ _ h (fun _ hi => withEmp hi) ?_
  rintro r i ⟨l,m,hs,hl,hm⟩
  cases r <;> try exact False.elim hl.2
  exact ⟨i,EMPTY,(SPLIT_emp2 _ _).mpr rfl,⟨l,m,hs,hl,hm⟩,emp,rfl⟩

theorem arrowTwo (p : ffi_proj φ) (H : hprop) {A : α → v → Prop} {B : β → v → Prop}
    {C : γ → v → Prop} {g : α → β → γ} {u : α} {w : β}
    (hg : Arrow A (Arrow B C) g f) (hu : A u x) (hw : B w y) :
    app p f [x,y] H (POSTv fun z => STAR (set_sep.cond (C (g u w) z)) H) := by
  have h := arrowOne p H hg hu
  simp only [app] at h ⊢
  intro i k s hs hi
  obtain ⟨env,a,r,j,d,t,sp,hop,hj,he⟩ := h i k s hs hi
  cases r <;> try exact False.elim hj.2
  obtain ⟨_,m,hm,⟨rfl,hv⟩,hj⟩ := hj
  have := (SPLIT_emp1 _ _).mp hm
  subst m
  rename_i z
  exact ⟨env,a,.Val z,j,d,t,sp,hop,⟨H,starPure hj (arrowOne p H hv hw)⟩,he⟩

theorem tupleVal {xs : List exp} {vs : List v} (hx : vals e xs = some vs)
    (hq : ∀ i, H i → Q (.Val (Conv none vs)) i) :
    htriple_valid p (Con none xs) e H Q := by
  rw [valsEq] at hx
  intro s i k hs hi
  refine ⟨_,i,EMPTY,_,splitEmpty hs,hq i hi,s.clock,s,?_,rfl,rfl,rfl⟩
  simp only [evaluate_ck]
  rw [evaluate,if_pos (by trivial),exp2v_list_REVERSE _ _ _ _ hx]
  simp [REVERSE,build_conv]

theorem tupleLet {m : Option varN} {xs : List exp} {vs : List v}
    (hx : vals e xs = some vs)
    (hb : htriple_valid p b {e with v := nsOptBind m (Conv none vs) e.v} H Q) :
    htriple_valid p (Let m (Con none xs) b) e H Q := by
  refine stepLet (R := fun z => z = Conv none vs) (J := H)
    (tupleVal hx fun i hi => pureStar rfl hi) ?_
  rintro _ rfl
  exact hb

theorem beforeAppend [Nonempty α] (xs ys : List α) (i : Nat) (h : i < xs.length) :
    EL i (xs ++ ys) = EL i xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem relLength {A : α → β → Prop} {xs : List α} {ys : List β} (h : LIST_REL A xs ys) :
    xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys => exact congrArg Nat.succ (ih h.2)

theorem relAt [Nonempty α] [Nonempty β] {A : α → β → Prop} {xs : List α} {ys : List β}
    (h : LIST_REL A xs ys) {n : Nat} (hn : n < xs.length) : A (EL n xs) (EL n ys) := by
  induction xs generalizing ys n with
  | nil => simp at hn
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      cases n with
      | zero => exact h.1
      | succ n => exact ih h.2 (Nat.lt_of_succ_lt_succ hn)

theorem downInd {m : Nat} {motive : Nat → Prop} (n : Nat) (bound : n ≤ m)
    (top : motive m) (step : ∀ i, i < m → motive (i+1) → motive i) : motive n := by
  generalize hd : m - n = d
  induction d generalizing n with
  | zero => rwa [show n = m by omega]
  | succ d ih => exact step n (by omega) (ih _ (by omega) (by omega))

end Aux.M6PartD
