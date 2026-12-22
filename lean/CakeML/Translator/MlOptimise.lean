import CakeML.Translator.MlTranslator

noncomputable section
open Classical
namespace Aux.M5PartC
open HOL ast semanticPrimitives semanticPrimitivesProps evaluate evaluateProps

theorem arith_step {φ : Type} (s : state φ) (a : arith) (x y : v)
    (h : a = ast.Add ∨ a = ast.Sub) :
    do_app (s.refs,s.ffi) (Arith a IntT) [x,y] =
    if EVERY (check_type IntT) [x,y] then
      some ((s.refs,s.ffi), Rval (Litv (IntLit
        (if a = ast.Add then the_Litv_IntLit x + the_Litv_IntLit y
        else the_Litv_IntLit x - the_Litv_IntLit y))))
    else none := by
  split
  next ht =>
    apply (do_app_cases ..).mpr
    left
    refine ⟨a,IntT,Sum.inr _,rfl,ht,?_,rfl⟩
    rcases h with rfl | rfl <;> simp [do_arith,MAP]
  next ht =>
    cases he : do_app (s.refs,s.ffi) (Arith a IntT) [x,y] with
    | none => rfl
    | some z =>
      obtain ⟨p,r⟩ := z
      have he' := (do_app_cases ..).mp he
      simp at he'
      obtain ⟨_,_,⟨_,rfl⟩,hc,_⟩ := he'
      exact (ht hc).elim

theorem int_app {φ : Type} (s t : state φ) (e : sem_env v) (a : arith) (x : exp)
    (l : lit) (z : v) (ha : a = ast.Add ∨ a = ast.Sub)
    (h : evaluate s e [App (Arith a IntT) [x,Lit l]] = (t,Rval [z])) :
    ∃ i j, l = IntLit j ∧ evaluate s e [x] = (t,Rval [Litv (IntLit i)]) ∧
      z = Litv (IntLit (if a = ast.Add then i + j else i - j)) := by
  rw [full_evaluate_def.2.2.2.2.2.2.2.2.1] at h
  have rev : REVERSE [x,Lit l] = [Lit l,x] := rfl
  rw [rev, evaluate_cons, full_evaluate_def.2.2.1] at h
  cases hx : evaluate s e [x] with
  | mk u r =>
    cases r with
    | Rerr err => simp [hx] at h
    | Rval xs =>
      obtain ⟨v,rfl⟩ := evaluate_sing _ _ _ _ _ hx
      simp [hx,REVERSE,arith_step u a v (Litv l) ha] at h
      by_cases ht : EVERY (check_type IntT) [v,Litv l]
      · obtain ⟨⟨i,rfl⟩,⟨j,hj⟩,_⟩ := ht
        cases hj
        simp [EVERY,check_type,the_Litv_IntLit,list_result] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨_,_,rfl,rfl,rfl⟩
      · simp [ht] at h
end Aux.M5PartC

namespace ml_optimise
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps


mutual
/- HOL4: Definition BOTTOM_UP_OPT_def[nocompute]:
  (BOTTOM_UP_OPT f (Lit v) = f (Lit v)) /\
  (BOTTOM_UP_OPT f (Raise ex) = f (Raise ex)) /\
  (BOTTOM_UP_OPT f (Var name) = f (Var name)) /\
  (BOTTOM_UP_OPT f (Con tag xs) =
     let ys = BOTTOM_UP_OPT_LIST f (REVERSE xs) in
       f (Con tag (BOTTOM_UP_OPT_LIST f xs))) /\
  (BOTTOM_UP_OPT f (Fun name x) = f (Fun name x)) /\
  (BOTTOM_UP_OPT f (App op xs) =
     let ys = BOTTOM_UP_OPT_LIST f (REVERSE xs) in
       f (App op (BOTTOM_UP_OPT_LIST f xs))) /\
  (BOTTOM_UP_OPT f (Log l x1 x2) = f (Log l (BOTTOM_UP_OPT f x1) (BOTTOM_UP_OPT f x2))) /\
  (BOTTOM_UP_OPT f (If x1 x2 x3) = f (If (BOTTOM_UP_OPT f x1) (BOTTOM_UP_OPT f x2) (BOTTOM_UP_OPT f x3))) /\
  (BOTTOM_UP_OPT f (Mat x ys) = f (Mat (BOTTOM_UP_OPT f x) (BOTTOM_UP_OPT_PAT f ys))) /\
  (BOTTOM_UP_OPT f (Let name x1 x2) = f (Let name (BOTTOM_UP_OPT f x1) (BOTTOM_UP_OPT f x2))) /\
  (BOTTOM_UP_OPT f (Handle x ys) = Handle x ys) /\
  (BOTTOM_UP_OPT f (Letrec z1 z2) = f (Letrec z1 z2)) ∧
  (BOTTOM_UP_OPT f (Tannot x t) = Tannot (BOTTOM_UP_OPT f x) t) ∧
  (BOTTOM_UP_OPT f (Lannot x l) = Lannot (BOTTOM_UP_OPT f x) l) /\
  (BOTTOM_UP_OPT f (Open path x) = f (Open path (BOTTOM_UP_OPT f x))) /\
  (BOTTOM_UP_OPT f (Assert x sa) = Assert (BOTTOM_UP_OPT f x) sa) /\
  (BOTTOM_UP_OPT_LIST f [] = []) /\
  (BOTTOM_UP_OPT_LIST f (y::ys) =
     BOTTOM_UP_OPT f y :: BOTTOM_UP_OPT_LIST f ys) /\
  (BOTTOM_UP_OPT_PAT f [] = []) /\
  (BOTTOM_UP_OPT_PAT f ((p,y)::ys) =
     (p,BOTTOM_UP_OPT f y) :: BOTTOM_UP_OPT_PAT f ys) -/
def BOTTOM_UP_OPT (f : exp → exp) : exp → exp
  | .Con n xs => f (Con n (BOTTOM_UP_OPT_LIST f xs))
  | .App op xs => f (App op (BOTTOM_UP_OPT_LIST f xs))
  | .Log op a b => f (Log op (BOTTOM_UP_OPT f a) (BOTTOM_UP_OPT f b))
  | .If a b c => f (If (BOTTOM_UP_OPT f a) (BOTTOM_UP_OPT f b) (BOTTOM_UP_OPT f c))
  | .Mat a rs => f (Mat (BOTTOM_UP_OPT f a) (BOTTOM_UP_OPT_PAT f rs))
  | .Let n a b => f (Let n (BOTTOM_UP_OPT f a) (BOTTOM_UP_OPT f b))
  | .Handle a rs => Handle a rs
  | .Tannot a t => Tannot (BOTTOM_UP_OPT f a) t
  | .Lannot a l => Lannot (BOTTOM_UP_OPT f a) l
  | .Open p a => f (Open p (BOTTOM_UP_OPT f a))
  | .Assert a s => Assert (BOTTOM_UP_OPT f a) s
  | x => f x
/- HOL4: Definition BOTTOM_UP_OPT_def[nocompute]:
  (BOTTOM_UP_OPT f (Lit v) = f (Lit v)) /\
  (BOTTOM_UP_OPT f (Raise ex) = f (Raise ex)) /\
  (BOTTOM_UP_OPT f (Var name) = f (Var name)) /\
  (BOTTOM_UP_OPT f (Con tag xs) =
     let ys = BOTTOM_UP_OPT_LIST f (REVERSE xs) in
       f (Con tag (BOTTOM_UP_OPT_LIST f xs))) /\
  (BOTTOM_UP_OPT f (Fun name x) = f (Fun name x)) /\
  (BOTTOM_UP_OPT f (App op xs) =
     let ys = BOTTOM_UP_OPT_LIST f (REVERSE xs) in
       f (App op (BOTTOM_UP_OPT_LIST f xs))) /\
  (BOTTOM_UP_OPT f (Log l x1 x2) = f (Log l (BOTTOM_UP_OPT f x1) (BOTTOM_UP_OPT f x2))) /\
  (BOTTOM_UP_OPT f (If x1 x2 x3) = f (If (BOTTOM_UP_OPT f x1) (BOTTOM_UP_OPT f x2) (BOTTOM_UP_OPT f x3))) /\
  (BOTTOM_UP_OPT f (Mat x ys) = f (Mat (BOTTOM_UP_OPT f x) (BOTTOM_UP_OPT_PAT f ys))) /\
  (BOTTOM_UP_OPT f (Let name x1 x2) = f (Let name (BOTTOM_UP_OPT f x1) (BOTTOM_UP_OPT f x2))) /\
  (BOTTOM_UP_OPT f (Handle x ys) = Handle x ys) /\
  (BOTTOM_UP_OPT f (Letrec z1 z2) = f (Letrec z1 z2)) ∧
  (BOTTOM_UP_OPT f (Tannot x t) = Tannot (BOTTOM_UP_OPT f x) t) ∧
  (BOTTOM_UP_OPT f (Lannot x l) = Lannot (BOTTOM_UP_OPT f x) l) /\
  (BOTTOM_UP_OPT f (Open path x) = f (Open path (BOTTOM_UP_OPT f x))) /\
  (BOTTOM_UP_OPT f (Assert x sa) = Assert (BOTTOM_UP_OPT f x) sa) /\
  (BOTTOM_UP_OPT_LIST f [] = []) /\
  (BOTTOM_UP_OPT_LIST f (y::ys) =
     BOTTOM_UP_OPT f y :: BOTTOM_UP_OPT_LIST f ys) /\
  (BOTTOM_UP_OPT_PAT f [] = []) /\
  (BOTTOM_UP_OPT_PAT f ((p,y)::ys) =
     (p,BOTTOM_UP_OPT f y) :: BOTTOM_UP_OPT_PAT f ys) -/
def BOTTOM_UP_OPT_LIST (f : exp → exp) : List exp → List exp
  | [] => []
  | x::xs => BOTTOM_UP_OPT f x :: BOTTOM_UP_OPT_LIST f xs
/- HOL4: Definition BOTTOM_UP_OPT_def[nocompute]:
  (BOTTOM_UP_OPT f (Lit v) = f (Lit v)) /\
  (BOTTOM_UP_OPT f (Raise ex) = f (Raise ex)) /\
  (BOTTOM_UP_OPT f (Var name) = f (Var name)) /\
  (BOTTOM_UP_OPT f (Con tag xs) =
     let ys = BOTTOM_UP_OPT_LIST f (REVERSE xs) in
       f (Con tag (BOTTOM_UP_OPT_LIST f xs))) /\
  (BOTTOM_UP_OPT f (Fun name x) = f (Fun name x)) /\
  (BOTTOM_UP_OPT f (App op xs) =
     let ys = BOTTOM_UP_OPT_LIST f (REVERSE xs) in
       f (App op (BOTTOM_UP_OPT_LIST f xs))) /\
  (BOTTOM_UP_OPT f (Log l x1 x2) = f (Log l (BOTTOM_UP_OPT f x1) (BOTTOM_UP_OPT f x2))) /\
  (BOTTOM_UP_OPT f (If x1 x2 x3) = f (If (BOTTOM_UP_OPT f x1) (BOTTOM_UP_OPT f x2) (BOTTOM_UP_OPT f x3))) /\
  (BOTTOM_UP_OPT f (Mat x ys) = f (Mat (BOTTOM_UP_OPT f x) (BOTTOM_UP_OPT_PAT f ys))) /\
  (BOTTOM_UP_OPT f (Let name x1 x2) = f (Let name (BOTTOM_UP_OPT f x1) (BOTTOM_UP_OPT f x2))) /\
  (BOTTOM_UP_OPT f (Handle x ys) = Handle x ys) /\
  (BOTTOM_UP_OPT f (Letrec z1 z2) = f (Letrec z1 z2)) ∧
  (BOTTOM_UP_OPT f (Tannot x t) = Tannot (BOTTOM_UP_OPT f x) t) ∧
  (BOTTOM_UP_OPT f (Lannot x l) = Lannot (BOTTOM_UP_OPT f x) l) /\
  (BOTTOM_UP_OPT f (Open path x) = f (Open path (BOTTOM_UP_OPT f x))) /\
  (BOTTOM_UP_OPT f (Assert x sa) = Assert (BOTTOM_UP_OPT f x) sa) /\
  (BOTTOM_UP_OPT_LIST f [] = []) /\
  (BOTTOM_UP_OPT_LIST f (y::ys) =
     BOTTOM_UP_OPT f y :: BOTTOM_UP_OPT_LIST f ys) /\
  (BOTTOM_UP_OPT_PAT f [] = []) /\
  (BOTTOM_UP_OPT_PAT f ((p,y)::ys) =
     (p,BOTTOM_UP_OPT f y) :: BOTTOM_UP_OPT_PAT f ys) -/
def BOTTOM_UP_OPT_PAT (f : exp → exp) : List (pat × exp) → List (pat × exp)
  | [] => []
  | (p,x)::xs => (p,BOTTOM_UP_OPT f x) :: BOTTOM_UP_OPT_PAT f xs
end
/- HOL4: Definition abs2let_def:
  abs2let x =
     case x of App Opapp [Fun v exp; y] => Let (SOME v) y exp
             | rest => rest -/
def abs2let : exp → exp
  | .App .Opapp [.Fun n e,y] => Let (some n) y e
  | x => x
/- HOL4: Definition let_id_def:
  (let_id (Let (SOME v) x y) =
     if (y = Var (Short v)) then x else Let (SOME v) x y) /\
  (let_id rest = rest) -/
def let_id : exp → exp
  | .Let (some n) x y => if y = Var (Short n) then x else Let (some n) x y
  | x => x
/- HOL4: Definition dest_binop_def:
  (dest_binop (App (Arith op IntT) [x;y]) = SOME (op,x,y)) /\
  (dest_binop rest = NONE) -/
def dest_binop : exp → Option (arith × exp × exp)
  | .App (.Arith op .IntT) [x,y] => some (op,x,y)
  | _ => none
/- HOL4: Definition opt_sub_add_def:
  opt_sub_add x =
    case dest_binop x of
     | NONE => x
     | (SOME (op1,y,z)) =>
        case dest_binop y of
         | (SOME (op2,x1,Lit y1)) =>
            if z = Lit y1 then
              if (op1 = Add) /\ (op2 = Sub) then x1 else
              if (op2 = Add) /\ (op1 = Sub) then x1 else x
            else x
         | _ => x -/
def opt_sub_add (x : exp) :=
  match dest_binop x with
  | some (a,y,z) =>
    match dest_binop y with
    | some (b,t,.Lit l) =>
      if z = Lit l ∧ ((a = ast.Add ∧ b = ast.Sub) ∨ (a = ast.Sub ∧ b = ast.Add)) then t else x
    | _ => x
  | _ => x
/- HOL4: Definition OPTIMISE_def:
  OPTIMISE =
    BOTTOM_UP_OPT (opt_sub_add o let_id) o BOTTOM_UP_OPT abs2let -/
def OPTIMISE := BOTTOM_UP_OPT (opt_sub_add ∘ let_id) ∘ BOTTOM_UP_OPT abs2let

open ml_prog (eval_rel eval_list_rel eval_match_rel)

/- HOL4: (∀v f. BOTTOM_UP_OPT f (Lit v) = f (Lit v)) ∧ (∀f ex. BOTTOM_UP_OPT f (Raise ex) = f (Raise ex)) ∧
  (∀name f. BOTTOM_UP_OPT f (Var name) = f (Var name)) ∧
  (∀xs tag f. BOTTOM_UP_OPT f (Con tag xs) = f (Con tag (BOTTOM_UP_OPT_LIST f xs))) ∧
  (∀x name f. BOTTOM_UP_OPT f (Fun name x) = f (Fun name x)) ∧
  (∀xs op f. BOTTOM_UP_OPT f (App op xs) = f (App op (BOTTOM_UP_OPT_LIST f xs))) ∧
  (∀x2 x1 l f. BOTTOM_UP_OPT f (Log l x1 x2) = f (Log l (BOTTOM_UP_OPT f x1) (BOTTOM_UP_OPT f x2))) ∧
  (∀x3 x2 x1 f. BOTTOM_UP_OPT f (If x1 x2 x3) = f (If (BOTTOM_UP_OPT f x1) (BOTTOM_UP_OPT f x2) (BOTTOM_UP_OPT f x3))) ∧
  (∀ys x f. BOTTOM_UP_OPT f (Mat x ys) = f (Mat (BOTTOM_UP_OPT f x) (BOTTOM_UP_OPT_PAT f ys))) ∧
  (∀x2 x1 name f. BOTTOM_UP_OPT f (Let name x1 x2) = f (Let name (BOTTOM_UP_OPT f x1) (BOTTOM_UP_OPT f x2))) ∧
  (∀ys x f. BOTTOM_UP_OPT f (Handle x ys) = Handle x ys) ∧
  (∀z2 z1 f. BOTTOM_UP_OPT f (Letrec z1 z2) = f (Letrec z1 z2)) ∧
  (∀x t f. BOTTOM_UP_OPT f (Tannot x t) = Tannot (BOTTOM_UP_OPT f x) t) ∧
  (∀x l f. BOTTOM_UP_OPT f (Lannot x l) = Lannot (BOTTOM_UP_OPT f x) l) ∧
  (∀x path f. BOTTOM_UP_OPT f (Open path x) = f (Open path (BOTTOM_UP_OPT f x))) ∧
  (∀x sa f. BOTTOM_UP_OPT f (Assert x sa) = Assert (BOTTOM_UP_OPT f x) sa) ∧ (∀f. BOTTOM_UP_OPT_LIST f [] = []) ∧
  (∀ys y f. BOTTOM_UP_OPT_LIST f (y::ys) = BOTTOM_UP_OPT f y::BOTTOM_UP_OPT_LIST f ys) ∧
  (∀f. BOTTOM_UP_OPT_PAT f [] = []) ∧
  ∀ys y p f. BOTTOM_UP_OPT_PAT f ((p,y)::ys) = (p,BOTTOM_UP_OPT f y)::BOTTOM_UP_OPT_PAT f ys -/
theorem BOTTOM_UP_OPT_def :
    (∀ v f, BOTTOM_UP_OPT f (Lit v) = f (Lit v)) ∧ (∀ f ex, BOTTOM_UP_OPT f (Raise ex) = f (Raise ex)) ∧
      (∀ name f, BOTTOM_UP_OPT f (Var name) = f (Var name)) ∧
      (∀ xs tag f, BOTTOM_UP_OPT f (Con tag xs) = f (Con tag (BOTTOM_UP_OPT_LIST f xs))) ∧
      (∀ x name f, BOTTOM_UP_OPT f (Fun name x) = f (Fun name x)) ∧
      (∀ xs op f, BOTTOM_UP_OPT f (App op xs) = f (App op (BOTTOM_UP_OPT_LIST f xs))) ∧
      (∀ x2 x1 l f, BOTTOM_UP_OPT f (Log l x1 x2) = f (Log l (BOTTOM_UP_OPT f x1) (BOTTOM_UP_OPT f x2))) ∧
      (∀ x3 x2 x1 f, BOTTOM_UP_OPT f (If x1 x2 x3) = f (If (BOTTOM_UP_OPT f x1) (BOTTOM_UP_OPT f x2) (BOTTOM_UP_OPT f x3))) ∧
      (∀ ys x f, BOTTOM_UP_OPT f (Mat x ys) = f (Mat (BOTTOM_UP_OPT f x) (BOTTOM_UP_OPT_PAT f ys))) ∧
      (∀ x2 x1 name f, BOTTOM_UP_OPT f (Let name x1 x2) = f (Let name (BOTTOM_UP_OPT f x1) (BOTTOM_UP_OPT f x2))) ∧
      (∀ ys x f, BOTTOM_UP_OPT f (Handle x ys) = Handle x ys) ∧
      (∀ z2 z1 f, BOTTOM_UP_OPT f (Letrec z1 z2) = f (Letrec z1 z2)) ∧
      (∀ x t f, BOTTOM_UP_OPT f (Tannot x t) = Tannot (BOTTOM_UP_OPT f x) t) ∧
      (∀ x l f, BOTTOM_UP_OPT f (Lannot x l) = Lannot (BOTTOM_UP_OPT f x) l) ∧
      (∀ x path f, BOTTOM_UP_OPT f (Open path x) = f (Open path (BOTTOM_UP_OPT f x))) ∧
      (∀ x sa f, BOTTOM_UP_OPT f (Assert x sa) = Assert (BOTTOM_UP_OPT f x) sa) ∧ (∀ f, BOTTOM_UP_OPT_LIST f [] = []) ∧
      (∀ ys y f, BOTTOM_UP_OPT_LIST f (y :: ys) = BOTTOM_UP_OPT f y :: BOTTOM_UP_OPT_LIST f ys) ∧
      (∀ f, BOTTOM_UP_OPT_PAT f [] = []) ∧
      ∀ ys y p f, BOTTOM_UP_OPT_PAT f ((p,y) :: ys) = (p,BOTTOM_UP_OPT f y) :: BOTTOM_UP_OPT_PAT f ys := by
  simp [BOTTOM_UP_OPT,BOTTOM_UP_OPT_LIST,BOTTOM_UP_OPT_PAT,Var]

/- HOL4: !xs. LENGTH (BOTTOM_UP_OPT_LIST f xs) = LENGTH xs -/
theorem LENGTH_BOTTOM_UP_OPT_LIST :
    ∀ f xs, LENGTH (BOTTOM_UP_OPT_LIST f xs) = LENGTH xs := by
  intro f xs
  induction xs <;> simp_all [LENGTH,BOTTOM_UP_OPT_LIST]

/- HOL4: !xs ys. BOTTOM_UP_OPT_LIST f (xs++ys) =
            BOTTOM_UP_OPT_LIST f xs ++ BOTTOM_UP_OPT_LIST f ys -/
theorem BOTTOM_UP_OPT_LIST_APPEND :
    ∀ f xs ys, BOTTOM_UP_OPT_LIST f (xs ++ ys) = BOTTOM_UP_OPT_LIST f xs ++ BOTTOM_UP_OPT_LIST f ys := by
  intro f xs ys
  induction xs <;> simp_all [BOTTOM_UP_OPT_LIST]

/- HOL4: !xs. REVERSE (BOTTOM_UP_OPT_LIST f xs) = BOTTOM_UP_OPT_LIST f (REVERSE xs) -/
theorem REVERSE_BOTTOM_UP_OPT_LIST :
    ∀ f xs, REVERSE (BOTTOM_UP_OPT_LIST f xs) = BOTTOM_UP_OPT_LIST f (REVERSE xs) := by
  intro f xs
  induction xs <;> simp_all [BOTTOM_UP_OPT_LIST,REVERSE,BOTTOM_UP_OPT_LIST_APPEND]

/- HOL4: (dec_clock st1 with clock := c) = st1 with clock := c -/
theorem dec_clock_with_clock {φ : Type} :
    ∀ (st1 : state φ) c, {dec_clock st1 with clock := c} = {st1 with clock := c} := by
  intros; rfl

/- HOL4: MAP FST (BOTTOM_UP_OPT_PAT f ys) = MAP FST ys -/
theorem MAP_FST_BOTTOM_UP_OPT_PAT :
    ∀ f ys, MAP Prod.fst (BOTTOM_UP_OPT_PAT f ys) = MAP Prod.fst ys := by
  intro f xs
  induction xs with
  | nil => rfl
  | cons a xs ih => rcases a with ⟨a,b⟩; simp [MAP,BOTTOM_UP_OPT_PAT,ih]

/- HOL4: evaluate st1 env1 xs1 = (st2 with clock := ck2, Rval v2) /\
  evaluate (st2 with clock := ck3) env2 xs2 = (st3, Rval v3) ==>
  ? n_ck1 n_ck2 n_ck3.
  evaluate (st1 with clock := n_ck1) env1 xs1 = (st2 with clock := n_ck2, Rval v2) /\
  evaluate (st2 with clock := n_ck2) env2 xs2 = (st3 with clock := n_ck3, Rval v3) -/
theorem evaluate_two_steps_clock {φ : Type} :
    ∀ (st1 : state φ) env1 xs1 (st2 : state φ) ck2 v2 ck3 env2 xs2 st3 v3,
      evaluate st1 env1 xs1 = ({st2 with clock := ck2},Rval v2) ∧ evaluate ({st2 with clock := ck3}) env2 xs2 = (st3,Rval v3) →
      ∃ n_ck1 n_ck2 n_ck3,
        evaluate ({st1 with clock := n_ck1}) env1 xs1 = ({st2 with clock := n_ck2},Rval v2) ∧
        evaluate ({st2 with clock := n_ck2}) env2 xs2 = ({st3 with clock := n_ck3},Rval v3) := by
  rintro s e xs t i v j f ys u w ⟨h,g⟩
  obtain ⟨k,hk⟩ := evaluate_set_clock _ _ _ _ _ ⟨h,by simp⟩ j
  exact ⟨k,j,u.clock,hk,g⟩

/- HOL4: evaluate st1 env1 xs1 = (st2 with clock := ck2, Rval v2) /\
  evaluate_match (st2 with clock := ck3) env2 m2 p2 exn2 = (st3, Rval v3) ==>
  ? n_ck1 n_ck2 n_ck3.
  evaluate (st1 with clock := n_ck1) env1 xs1 = (st2 with clock := n_ck2, Rval v2) /\
  evaluate_match (st2 with clock := n_ck2) env2 m2 p2 exn2 = (st3 with clock := n_ck3, Rval v3) -/
theorem evaluate_and_match_clock {φ : Type} :
    ∀ (st1 : state φ) env1 xs1 (st2 : state φ) ck2 v2 ck3 env2 m2 p2 exn2 st3 v3,
      evaluate st1 env1 xs1 = ({st2 with clock := ck2},Rval v2) ∧
      evaluate_match ({st2 with clock := ck3}) env2 m2 p2 exn2 = (st3,Rval v3) →
      ∃ n_ck1 n_ck2 n_ck3,
        evaluate ({st1 with clock := n_ck1}) env1 xs1 = ({st2 with clock := n_ck2},Rval v2) ∧
        evaluate_match ({st2 with clock := n_ck2}) env2 m2 p2 exn2 = ({st3 with clock := n_ck3},Rval v3) := by
  rintro s e xs t i v j f a ps err u w ⟨h,g⟩
  obtain ⟨k,hk⟩ := evaluate_set_clock _ _ _ _ _ ⟨h,by simp⟩ j
  exact ⟨k,j,u.clock,hk,g⟩

/- HOL4: (!x ^s env s1 r. eval_rel ^s env x s1 r ==> eval_rel ^s env (f x) s1 r) ==>
  (!g x s s1 r env. g = f /\ eval_rel ^s env x s1 r ==> eval_rel ^s env (BOTTOM_UP_OPT f x) s1 r) /\
  (!g xs s s1 r env. g = f /\ eval_list_rel ^s env xs s1 r ==>
    eval_list_rel ^s env (BOTTOM_UP_OPT_LIST f xs) s1 r) /\
  (!g pats s s1 r v r w env. g = f /\ eval_match_rel ^s env v pats w s1 r ==>
    eval_match_rel s env v (BOTTOM_UP_OPT_PAT f pats) w s1 r) -/
theorem BOTTOM_UP_OPT_THM1 {φ α : Type} (f : exp → exp) :
    (∀ x (s : state φ) env s1 r, eval_rel s env x s1 r → eval_rel s env (f x) s1 r) →
    (∀ g x (s : state φ) s1 r env, g = f ∧ eval_rel s env x s1 r →
      eval_rel s env (BOTTOM_UP_OPT f x) s1 r) ∧
    (∀ g xs (s : state φ) s1 r env, g = f ∧ eval_list_rel s env xs s1 r →
      eval_list_rel s env (BOTTOM_UP_OPT_LIST f xs) s1 r) ∧
    (∀ g pats (s : state φ) s1 (_r : α) v r w env, g = f ∧ eval_match_rel s env v pats w s1 r →
      eval_match_rel s env v (BOTTOM_UP_OPT_PAT f pats) w s1 r) := by
  intro hf
  let G := fun x y => ∀ (s : state φ) e t z, evaluate s e [x] = (t,Rval [z]) →
    ∃ k, evaluate {s with clock := k} e [y] = (t,Rval [z])
  have wrap (x y) (hg : G x y) : G x (f y) := by
    intro s e t z he
    obtain ⟨k,hk⟩ := hg s e t z he
    have h := hf y s e {t with clock := s.clock} z ⟨rfl,k,t.clock,hk⟩
    obtain ⟨_,i,j,hj⟩ := h
    obtain ⟨r,hr⟩ := evaluate_set_clock _ _ _ _ _ ⟨hj,by simp⟩ t.clock
    exact ⟨r,hr⟩
  have lists (xs : List exp) (hg : ∀ x ∈ xs, G x (BOTTOM_UP_OPT f x)) :
      ∀ (s : state φ) e t vs, evaluate s e xs = (t,Rval vs) →
        ∃ k, evaluate {s with clock := k} e (BOTTOM_UP_OPT_LIST f xs) = (t,Rval vs) := by
    induction xs with
    | nil =>
      intro s e t vs h
      exact ⟨s.clock,h⟩
    | cons a xs ih =>
      intro s e t vs h
      rw [evaluate_cons] at h
      cases ha : evaluate s e [a] with
      | mk u r =>
        rw [ha] at h
        cases r with
        | Rerr => simp at h
        | Rval ys =>
          obtain ⟨y,rfl⟩ := evaluate_sing _ _ _ _ _ ha
          cases hb : evaluate u e xs with
          | mk w r =>
            cases r with
            | Rerr => simp [hb] at h
            | Rval zs =>
              simp only [hb,Prod.mk.injEq,result.Rval.injEq] at h
              obtain ⟨rfl,rfl⟩ := h
              obtain ⟨j,hj⟩ := ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) _ _ _ _ hb
              obtain ⟨i,hi⟩ := hg a (by simp) _ _ _ _ ha
              obtain ⟨k,hk⟩ := evaluate_set_clock _ _ _ _ _ ⟨hi,by simp⟩ j
              refine ⟨k,?_⟩
              change evaluate {s with clock := k} e _ = _ at hk
              rw [BOTTOM_UP_OPT_LIST,evaluate_cons,hk]
              simp only [hj]
  have pats (ps : List (pat × exp)) (hg : ∀ p ∈ ps, G p.2 (BOTTOM_UP_OPT f p.2)) :
      ∀ (s : state φ) e v w t z, evaluate_match s e v ps w = (t,Rval [z]) →
        ∃ k, evaluate_match {s with clock := k} e v (BOTTOM_UP_OPT_PAT f ps) w = (t,Rval [z]) := by
    induction ps with
    | nil =>
      intro s e v w t z h
      exact ⟨s.clock,h⟩
    | cons a ps ih =>
      rcases a with ⟨p,x⟩
      intro s e v w t z h
      simp only [BOTTOM_UP_OPT_PAT,full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h ⊢
      split at h
      · split at h
        · obtain ⟨k,hk⟩ := ih (fun a ha => hg a (List.mem_cons_of_mem _ ha)) _ _ _ _ _ _ h
          exact ⟨k,by simp_all only [if_pos]⟩
        · simp at h
        · obtain ⟨k,hk⟩ := hg (p,x) (by simp) _ _ _ _ h
          exact ⟨k,by simp_all only [if_pos]⟩
      · simp at h
  have first (x) (hx : G x (BOTTOM_UP_OPT f x)) (s : state φ) e t vs
      (h : evaluate s e [x] = (t,Rval vs)) (j : Nat) :
      ∃ k, evaluate {s with clock := k} e [BOTTOM_UP_OPT f x] = ({t with clock := j},Rval vs) := by
    obtain ⟨v,rfl⟩ := evaluate_sing _ _ _ _ _ h
    obtain ⟨i,hi⟩ := hx _ _ _ _ h
    obtain ⟨k,hk⟩ := evaluate_set_clock _ _ _ _ _ ⟨hi,by simp⟩ j
    exact ⟨k,hk⟩
  have good (n : Nat) (x : exp) (lt : sizeOf x < n) : G x (BOTTOM_UP_OPT f x) := by
    induction n generalizing x with
    | zero => omega
    | succ n ih =>
      cases x <;> simp only [BOTTOM_UP_OPT] <;>
        first | exact wrap _ _ (fun s _ _ _ h => ⟨s.clock,h⟩) |
          exact fun s _ _ _ h => ⟨s.clock,h⟩ | skip
      case Con tag xs =>
        simp at lt
        apply wrap
        intro s env t z h
        simp only [full_evaluate_def.2.2.2.2.2.1] at h ⊢
        rw [LENGTH_BOTTOM_UP_OPT_LIST]
        have hc : do_con_check env.c tag (LENGTH xs) := by
          apply Classical.byContradiction
          intro hn
          simp [hn] at h
        simp only [if_pos hc] at h ⊢
        cases he : evaluate s env (REVERSE xs) with
        | mk u r =>
          rw [he] at h
          cases r with
          | Rerr => simp at h
          | Rval vs =>
            have sub (x) (hx : x ∈ REVERSE xs) := ih x (by
              simp [REVERSE] at hx
              have := List.sizeOf_lt_of_mem hx
              omega)
            obtain ⟨k,hk⟩ := lists _ sub _ _ _ _ he
            refine ⟨k,?_⟩
            rw [REVERSE_BOTTOM_UP_OPT_LIST,hk]
            exact h
      case App o xs =>
        simp at lt
        apply wrap
        intro s env t z h
        simp only [full_evaluate_def.2.2.2.2.2.2.2.2.1] at h ⊢
        cases he : evaluate s env (REVERSE xs) with
        | mk u r =>
          rw [he] at h
          cases r with
          | Rerr => simp at h
          | Rval vs =>
            have sub (x) (hx : x ∈ REVERSE xs) := ih x (by
              simp [REVERSE] at hx
              have := List.sizeOf_lt_of_mem hx
              omega)
            obtain ⟨k,hk⟩ := lists _ sub _ _ _ _ he
            refine ⟨k,?_⟩
            rw [REVERSE_BOTTOM_UP_OPT_LIST,hk]
            exact h
      case Log o a b =>
        simp at lt
        apply wrap
        intro s env t z h
        simp only [full_evaluate_def.2.2.2.2.2.2.2.2.2.1] at h ⊢
        cases he : evaluate s env [a] with
        | mk u r =>
          rw [he] at h
          cases r with
          | Rerr => simp at h
          | Rval vs =>
            dsimp only at h
            unfold do_log at h
            by_cases cond1 : o = Andalso ∧ HD vs = Boolv True ∨ o = Orelse ∧ HD vs = Boolv False
            · simp only [if_pos cond1] at h
              obtain ⟨j,hj⟩ := ih b (by omega) _ _ _ _ h
              obtain ⟨k,hk⟩ := first _ (ih a (by omega)) _ _ _ _ he j
              refine ⟨k,?_⟩
              simp only [hk,do_log,cond1]
              exact hj
            · simp only [if_neg cond1] at h
              obtain ⟨k,hk⟩ := first _ (ih a (by omega)) _ _ _ _ he u.clock
              exact ⟨k,by simp only [hk,do_log,if_neg cond1]; exact h⟩
      case If a b c =>
        simp at lt
        apply wrap
        intro s env t z h
        simp only [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.1] at h ⊢
        cases he : evaluate s env [a] with
        | mk u r =>
          rw [he] at h
          cases r with
          | Rerr => simp at h
          | Rval vs =>
            dsimp only at h
            unfold do_if at h
            by_cases cond1 : HD vs = Boolv True
            · simp only [if_pos cond1] at h
              obtain ⟨j,hj⟩ := ih b (by omega) _ _ _ _ h
              obtain ⟨k,hk⟩ := first _ (ih a (by omega)) _ _ _ _ he j
              refine ⟨k,?_⟩
              simp only [hk,do_if,cond1]
              exact hj
            · simp only [if_neg cond1] at h
              by_cases cond2 : HD vs = Boolv False
              · simp only [if_pos cond2] at h
                obtain ⟨j,hj⟩ := ih c (by omega) _ _ _ _ h
                obtain ⟨k,hk⟩ := first _ (ih a (by omega)) _ _ _ _ he j
                refine ⟨k,?_⟩
                simp only [hk,do_if,if_neg cond1,if_pos cond2]
                exact hj
              · simp [cond2] at h
      case Mat a ps =>
        simp at lt
        apply wrap
        intro s env t z h
        simp only [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1] at h ⊢
        cases he : evaluate s env [a] with
        | mk u r =>
          rw [he] at h
          cases r with
          | Rerr => simp at h
          | Rval vs =>
            dsimp only at h
            split at h
            · rename_i cond1
              have sub (p) (hp : p ∈ ps) : G p.2 (BOTTOM_UP_OPT f p.2) := by
                apply ih
                have hh := List.sizeOf_lt_of_mem hp
                cases p
                simp at hh ⊢
                omega
              obtain ⟨j,hj⟩ := pats ps sub _ _ _ _ _ _ h
              obtain ⟨k,hk⟩ := first _ (ih a (by omega)) _ _ _ _ he j
              refine ⟨k,?_⟩
              simp only [hk,MAP_FST_BOTTOM_UP_OPT_PAT,if_pos cond1]
              exact hj
            · simp at h
      case Let name a b =>
        simp at lt
        apply wrap
        intro s env t z h
        simp only [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1] at h ⊢
        cases he : evaluate s env [a] with
        | mk u r =>
          rw [he] at h
          cases r with
          | Rerr => simp at h
          | Rval vs =>
            obtain ⟨j,hj⟩ := ih b (by omega) _ _ _ _ h
            obtain ⟨k,hk⟩ := first _ (ih a (by omega)) _ _ _ _ he j
            refine ⟨k,?_⟩
            simp only [hk]
            exact hj
      case Open path a =>
        simp at lt
        apply wrap
        intro s env t z h
        simp only [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h ⊢
        cases he : open_dec_env path env with
        | none => simp [he] at h
        | some u =>
          simp only [he] at h
          exact ih a (by omega) _ _ _ _ h
      case Assert a sa =>
        simp at lt
        intro s env t z h
        simp only [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h ⊢
        cases he : evaluate s env [a] with
        | mk u r =>
          rw [he] at h
          cases r with
          | Rerr => simp at h
          | Rval vs =>
            obtain ⟨k,hk⟩ := first _ (ih a (by omega)) _ _ _ _ he u.clock
            exact ⟨k,by rw [hk]; exact h⟩
      case Tannot a ty =>
        simp at lt
        intro s env t z h
        simp only [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h ⊢
        exact ih a (by omega) _ _ _ _ h
      case Lannot a l =>
        simp at lt
        intro s env t z h
        simp only [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h ⊢
        exact ih a (by omega) _ _ _ _ h
  have all (x) : G x (BOTTOM_UP_OPT f x) := good (sizeOf x+1) x (by omega)
  refine ⟨?_,?_,?_⟩
  · rintro _ x s t z e ⟨_,hc,k,j,h⟩
    obtain ⟨i,hi⟩ := all x _ _ _ _ h
    exact ⟨hc,i,j,hi⟩
  · rintro _ xs s t zs e ⟨_,hc,k,j,h⟩
    obtain ⟨i,hi⟩ := lists xs (fun x _ => all x) _ _ _ _ h
    exact ⟨hc,i,j,hi⟩
  · rintro _ ps s t _ v z w e ⟨_,hc,k,j,h⟩
    obtain ⟨i,hi⟩ := pats ps (fun a _ => all _) _ _ _ _ _ _ h
    exact ⟨hc,i,j,hi⟩

/- HOL4: (∀x s env s1 r. eval_rel s env x s1 r ⇒ eval_rel s env (f x) s1 r) ⇒
  ∀x s s1 r env. eval_rel s env x s1 r ⇒ eval_rel s env (BOTTOM_UP_OPT f x) s1 r -/
theorem BOTTOM_UP_OPT_THM {φ : Type} (f : exp → exp) :
    (∀ x (s : state φ) env s1 r, eval_rel s env x s1 r → eval_rel s env (f x) s1 r) →
      ∀ x (s : state φ) s1 r env, eval_rel s env x s1 r → eval_rel s env (BOTTOM_UP_OPT f x) s1 r := by
  intro h x s t v e he
  exact (BOTTOM_UP_OPT_THM1 (α := Unit) f h).1 f x s t v e ⟨rfl,he⟩

/- HOL4: !env s exp t res. eval_rel s env exp t res ==>
                     eval_rel s env (abs2let exp) t res -/
theorem abs2let_thm {φ : Type} :
    ∀ env (s : state φ) exp t res, eval_rel s env exp t res → eval_rel s env (abs2let exp) t res := by
  intro e s x t z h
  unfold abs2let
  split
  next n a y =>
    obtain ⟨hc,k,j,hr⟩ := h
    rw [full_evaluate_def.2.2.2.2.2.2.2.2.1] at hr
    simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] at hr
    rw [evaluate_cons] at hr
    cases hy : evaluate {s with clock := k} e [y] with
    | mk u r =>
      rw [hy] at hr
      cases r with
      | Rerr => simp at hr
      | Rval xs =>
        obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (evaluate_length.1 _ _ _ _ _ hy)
        simp [full_evaluate_def.2.2.2.2.2.2.2.1,do_opapp] at hr
        split at hr
        · simp at hr
        obtain ⟨i,hi⟩ := evaluate_set_clock _ _ _ _ _ ⟨hy,by simp⟩ (dec_clock u).clock
        refine ⟨hc,i,j,?_⟩
        change evaluate {s with clock := i} e [y] = _ at hi
        rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1,hi]
        exact hr
  · exact h

/- HOL4: !env s exp t res. eval_rel s env exp t res ==>
                     eval_rel s env (let_id exp) t res -/
theorem let_id_thm {φ : Type} :
    ∀ env (s : state φ) exp t res, eval_rel s env exp t res → eval_rel s env (let_id exp) t res := by
  intro e s x t z h
  unfold let_id
  split
  next n a b =>
    split
    next he =>
      subst b
      obtain ⟨hc,k,j,hr⟩ := h
      refine ⟨hc,k,j,?_⟩
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
      cases ha : evaluate {s with clock := k} e [a] with
      | mk u r =>
        rw [ha] at hr
        cases r with
        | Rerr => simp at hr
        | Rval xs =>
          obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (evaluate_length.1 _ _ _ _ _ ha)
          simpa [evaluate,Var,nsOptBind,namespaceProps.Aux.nsLookup_nsBind_eq,HD] using hr
    · exact h
  · exact h

/- HOL4: !x. (dest_binop x = SOME (x1,x2,x3)) <=> (x = App (Arith x1 IntT) [x2; x3]) -/
theorem dest_binop_thm :
    ∀ x1 x2 x3 x, dest_binop x = some (x1,x2,x3) ↔ x = App (Arith x1 IntT) [x2,x3] := by
  intro a b c x
  constructor
  · unfold dest_binop
    split <;> simp
  · rintro rfl
    rfl

/- HOL4: ∀env s exp t res. eval_rel s env exp t res ==>
                    eval_rel s env (opt_sub_add exp) t res -/
theorem opt_sub_add_thm {φ : Type} :
    ∀ env (s : state φ) exp t res, eval_rel s env exp t res → eval_rel s env (opt_sub_add exp) t res := by
  intro e s x t v h
  unfold opt_sub_add
  split
  next a y z ha =>
    split
    next b u l hb =>
      split
      next hc =>
        obtain ⟨rfl,hc⟩ := hc
        rw [(dest_binop_thm ..).mp ha,(dest_binop_thm ..).mp hb] at h
        obtain ⟨he,k,j,h⟩ := h
        have h1 : a = ast.Add ∨ a = ast.Sub := hc.imp And.left And.left
        have h2 : b = ast.Add ∨ b = ast.Sub := hc.symm.imp And.right And.right
        obtain ⟨m,n,rfl,hx,rfl⟩ := Aux.M5PartC.int_app _ _ _ _ _ _ _ h1 h
        obtain ⟨i,r,hl,hu,hz⟩ := Aux.M5PartC.int_app _ _ _ _ _ _ _ h2 hx
        cases hl
        rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp at hz ⊢ <;>
          subst m <;> simp <;> exact ⟨he,k,j,hu⟩
      · exact h
    · exact h
  · exact h

/- HOL4: Eval env exp P ==> Eval env (OPTIMISE exp) P -/
theorem Eval_OPTIMISE :
    ∀ env exp P, ml_translator.Eval env exp P → ml_translator.Eval env (OPTIMISE exp) P := by
  intro e a P h rs po
  obtain ⟨x,m,o,hr,hp⟩ := h rs po
  refine ⟨x,m,o,?_,hp⟩
  apply BOTTOM_UP_OPT_THM (opt_sub_add ∘ let_id)
  · exact fun _ _ _ _ _ h => opt_sub_add_thm _ _ _ _ _ (let_id_thm _ _ _ _ _ h)
  exact BOTTOM_UP_OPT_THM abs2let (fun _ _ _ _ _ h => abs2let_thm _ _ _ _ _ h) _ _ _ _ _ hr

end ml_optimise
