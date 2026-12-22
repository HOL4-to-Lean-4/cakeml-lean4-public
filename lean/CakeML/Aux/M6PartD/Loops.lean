import CakeML.Aux.M6PartD.Numbers

noncomputable section
namespace Aux.M6PartD
open HOL mlstring ast «namespace» semanticPrimitives set_sep cfHeapsBase cfStore cfApp
open evaluate evaluateProps cf cfNormalise Classical Aux.M5PartD
open ml_translator hiding Eq And
variable {α β γ φ : Type} {p : ffi_proj φ} {e : sem_env v} {a b c : exp}
  {f x y : v} {H J : hprop} {Q : res → hprop} {R : v → Prop}

theorem weakenV {xs : List v} {U V : v → hprop} (h : app p f xs H (POSTv U))
    (h' : ∀ z i, U z i → V z i) : app p f xs H (POSTv V) := by
  refine app_weaken _ _ _ _ _ _ h ?_
  intro r i hi
  cases r <;> try exact False.elim hi.2
  exact h' _ _ hi

theorem stripPure {P : Prop} {i : heap} (h : STAR H (set_sep.cond P) i) : H i ∧ P := by
  obtain ⟨l,_,hs,hl,rfl,hp⟩ := h
  exact ⟨(SPLIT_emp2 _ _).mp hs ▸ hl,hp⟩

theorem dropRel {A : α → β → Prop} {xs : List α} {ys : List β} (h : LIST_REL A xs ys) (n : Nat) :
    LIST_REL A (DROP n xs) (DROP n ys) := by
  induction xs generalizing ys n with
  | nil => cases ys <;> simp_all [DROP,LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases n with
      | zero => exact h
      | succ n => exact ih h.2 n

theorem appendRel {A : α → β → Prop} {xs xs' : List α} {ys ys' : List β}
    (h : LIST_REL A xs ys) (h' : LIST_REL A xs' ys') :
    LIST_REL A (xs ++ xs') (ys ++ ys') := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | exact h' | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => exact ⟨h.1,ih h.2⟩

theorem atAppend [Nonempty α] (xs ys : List α) (z : α) :
    EL xs.length (xs ++ z::ys) = z := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem setAppend (xs ys : List α) (z w : α) :
    LUPDATE w xs.length (xs ++ z::ys) = (xs ++ [w]) ++ ys := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

theorem modifyResult {A : α → v → Prop} {xs ys : List α} {pre : List v} {av : v}
    {args : List v} (hp : LIST_REL A xs pre)
    (h : app p f args H (POSTv fun _ => SEP_EXISTS fun zs =>
      STAR (ARRAY av (pre ++ zs)) (set_sep.cond (LIST_REL A ys zs)))) :
    app p f args H (POSTv fun _ => SEP_EXISTS fun us => SEP_EXISTS fun ws =>
      STAR (ARRAY av (us ++ ws)) (STAR (set_sep.cond (LIST_REL A xs us))
        (set_sep.cond (LIST_REL A ys ws)))) := by
  refine weakenV h ?_
  rintro z i ⟨zs,l,m,hs,hl,hm⟩
  exact ⟨pre,zs,l,m,hs,hl,pureStar hp hm⟩

theorem modifyFirst {A : α → v → Prop} {ys : List α} {av : v} {args : List v}
    (h : app p f args H (POSTv fun _ => SEP_EXISTS fun us => SEP_EXISTS fun ws =>
      STAR (ARRAY av (us ++ ws)) (STAR (set_sep.cond (LIST_REL A [] us))
        (set_sep.cond (LIST_REL A ys ws))))) :
    app p f args H (POSTv fun _ => SEP_EXISTS fun ws =>
      STAR (ARRAY av ws) (set_sep.cond (LIST_REL A ys ws))) := by
  refine weakenV h ?_
  rintro z i ⟨us,ws,l,m,hs,hl,_,t,ht,⟨rfl,hr⟩,hw⟩
  cases us with
  | cons => contradiction
  | nil => exact ⟨ws,l,m,hs,hl,fromEmp ⟨_,_,ht,rfl,hw⟩⟩

theorem localRec {n m : varN}
    (hb : htriple_valid p b {e with v := nsBind n (Recclosure e [(n,m,a)] n) e.v} H Q) :
    htriple_valid p (Letrec [(n,m,a)] b) e H Q := by
  refine validOfEval ?_ hb
  intro s
  rw [evaluate,if_pos (by simp [ALL_DISTINCT,MAP])]
  rfl

theorem recOne {n m : varN}
    (ha : htriple_valid p a {e with v := nsBind m x (nsBind n
      (Recclosure e [(n,m,a)] n) e.v)} H Q) :
    app p (Recclosure e [(n,m,a)] n) [x] H Q := by
  rw [app]
  refine (app_basic_iff_htriple_valid _ _ _ _ _ _ _ ?_).mpr ha
  simp [do_opapp,ALL_DISTINCT,MAP,find_recfun]
  rfl

theorem bindVal {n : Option varN} {U : v → hprop}
    (ha : htriple_valid p a e H (POSTv U))
    (hb : ∀ z, htriple_valid p b {e with v := nsOptBind n z e.v} (U z) Q) :
    htriple_valid p (Let n a b) e H Q := by
  intro s i k hs hi
  obtain ⟨r,j,g,u,h3,hj,he⟩ := ha s i k hs hi
  cases r <;> try exact False.elim hj.2
  rename_i z
  obtain ⟨m,t,ht,hty,hx,rfl⟩ := he
  obtain ⟨r,w,d,u,hu,hw,hr⟩ := hb z t _ _ (joinFrame h3) hj
  refine ⟨r,w,_,u,dropFrame h3.2.2.1 hu,hw,?_⟩
  refine shiftRun (exprStable (s := t) (e := {e with v := nsOptBind n z e.v}) (a := b))
    m t.clock hty hx ?_ hr
  intro l
  have hstep := evaluate_add_to_clock_lemma l [a] {s with clock := m} t _ e ht (by simp)
  simp only [exprRun,evaluate_ck,Nat.add_comm l]
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,hstep]
  rfl

end Aux.M6PartD
