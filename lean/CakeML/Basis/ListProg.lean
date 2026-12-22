import CakeML.Translator.StdPrelude
import CakeML.Basis.Pure.Mllist
import CakeML.Translator.MlTranslator
import CakeML.Basis.OptionProg
import CakeML.Aux.M6PartD.Calls

noncomputable section
open Classical
namespace ListProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open OptionProg RuntimeProg std_prelude cfDiv
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: ∀l x y. AUPDATE l (x,y) = (x,y)::l -/
def AUPDATE (xs : List (α × β)) (p : α × β) := p::xs
/- HOL4: (∀aux P. AEVERY_AUX aux P [] ⇔ T) ∧
  ∀y xs x aux P.
    AEVERY_AUX aux P ((x,y)::xs) ⇔ if MEMBER x aux then AEVERY_AUX aux P xs else P (x,y) ∧ AEVERY_AUX (x::aux) P xs -/
def AEVERY_AUX (seen : List α) (p : α × β → Prop) : List (α × β) → Prop
  | [] => True
  | (k,x)::xs => if k ∈ seen then AEVERY_AUX seen p xs else p (k,x) ∧ AEVERY_AUX (k::seen) p xs
/- HOL4: AEVERY = AEVERY_AUX [] -/
def AEVERY (p : α × β → Prop) := AEVERY_AUX [] p
/- HOL4: (∀f. AMAP f [] = []) ∧ ∀y xs x f. AMAP f ((x,y)::xs) = (x,f y)::AMAP f xs -/
def AMAP (f : β → γ) (xs : List (α × β)) := xs.map fun x => (x.1,f x.2)
/- HOL4: (∀z. ADEL [] z = []) ∧ ∀z y xs x. ADEL ((x,y)::xs) z = if x = z then ADEL xs z else (x,y)::ADEL xs z -/
def ADEL (xs : List (α × β)) (k : α) := xs.filter fun x => decide (x.1 ≠ k)
/- HOL4: List_append = $++ -/
def List_append (x y : List α) := x ++ y
/- HOL4: ∀v. hd_side v ⇔ v ≠ [] ∧ ∃t h. v = h::t -/
def hd_side (x : List α) := x ≠ []
/- HOL4: ∀a0.
    last_side a0 ⇔
    ((∃x1_h_. a0 = [x1_h_]) ∨ ∃x3_t_ x2_h_. a0 = x2_h_::x3_t_) ∧
    ∀x5_v2_ x4_v1_. (a0 = [] ⇒ F) ∧ (a0 = x5_v2_::x4_v1_ ⇒ x4_v1_ ≠ [] ⇒ T ∧ last_side x4_v1_) -/
def last_side (x : List α) := x ≠ []
/- HOL4: ∀a0 a1.
    nth_side a0 a1 ⇔
    (a1 = 0 ⇒ a0 ≠ []) ∧ ∀x1_n_. a1 = SUC x1_n_ ⇒ (T ∧ 1 ≤ SUC x1_n_) ∧ nth_side (TL a0) (SUC x1_n_ − 1) -/
def nth_side (x : List α) (i : Nat) := i < x.length
/- HOL4: ∀a0 a1 a2 a3.
    mergesortn_tail_side a0 a1 a2 a3 ⇔
    ∀x1_n_.
      a2 = SUC x1_n_ ⇒
      SUC x1_n_ ≠ 1 ⇒
      SUC x1_n_ ≠ 2 ⇒
      SUC x1_n_ ≠ 3 ⇒
      (((T ∧ T) ∧ mergesortn_tail_side (¬a0) a1 (SUC x1_n_ − DIV2 (SUC x1_n_)) (DROP (DIV2 (SUC x1_n_)) a3)) ∧
       mergesortn_tail_side (¬a0) a1 (DIV2 (SUC x1_n_)) a3) ∧ DIV2 (SUC x1_n_) ≤ SUC x1_n_ -/
def mergesortn_tail_side (b : Prop) (cmp : α → α → Prop) (n : Nat) (xs : List α) : Prop :=
  if n ≤ 3 then True else
    mergesortn_tail_side (¬b) cmp (n - n/2) (xs.drop (n/2)) ∧
    mergesortn_tail_side (¬b) cmp (n/2) xs ∧ n/2 ≤ n
termination_by n
decreasing_by all_goals omega
/- HOL4: mergesortn_tail_ind (:α) ⇔
  ∀P. (∀v27 v28 v29 v30.
         (∀x1_n_.
            v29 = SUC x1_n_ ⇒
            SUC x1_n_ ≠ 1 ⇒
            SUC x1_n_ ≠ 2 ⇒
            SUC x1_n_ ≠ 3 ⇒
            P (¬v27) v28 (SUC x1_n_ − DIV2 (SUC x1_n_)) (DROP (DIV2 (SUC x1_n_)) v30) ∧
            P (¬v27) v28 (DIV2 (SUC x1_n_)) v30) ⇒
         P v27 v28 v29 v30) ⇒
      ∀v27 v28 v29 v30. P v27 v28 v29 v30 -/
def mergesortn_tail_ind (_ : HOL.itself α) :=
  ∀ P : Prop → (α → α → Prop) → Nat → List α → Prop,
  (∀ b f n l, (∀ k : Nat, n = k+1 → k+1 ≠ 1 → k+1 ≠ 2 → k+1 ≠ 3 →
    P (¬b) f (n-n/2) (l.drop (n/2)) ∧ P (¬b) f (n/2) l) → P b f n l) → ∀ b f n l, P b f n l
/- HOL4: null_v =
  Closure (merge_env empty_env (merge_env OptionProg_env_11 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def null_v : v :=
  Closure (merge_env empty_env (merge_env OptionProg_env_11 init_env)) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])])
/- HOL4: ListProg_env = write «null» null_v empty_env -/
def ListProg_env : sem_env v :=
  write (mlit "null") null_v empty_env
/- HOL4: length_aux_v =
  Recclosure (merge_env empty_env (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))
    [(«length_aux»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «length_aux»); Var (Short «v1»)];
                App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]])]))] «length_aux» -/
def length_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))) [((mlit "length_aux"),(mlit "v3"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v4"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "length_aux")), ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]])]))] (mlit "length_aux")
/- HOL4: ListProg_env_0 = write «length_aux» length_aux_v empty_env -/
def ListProg_env_0 : sem_env v :=
  write (mlit "length_aux") length_aux_v empty_env
/- HOL4: length_v =
  Closure
    (merge_env empty_env (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))
    «v1» (App Opapp [App Opapp [Var (Short «length_aux»); Var (Short «v1»)]; Lit (IntLit 0)]) -/
def length_v : v :=
  Closure (merge_env empty_env (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))) (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "length_aux")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 0)])
/- HOL4: ListProg_env_1 = write «length» length_v empty_env -/
def ListProg_env_1 : sem_env v :=
  write (mlit "length") length_v empty_env
/- HOL4: rev_v =
  Recclosure
    (merge_env empty_env
       (merge_env ListProg_env_1
          (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))
    [(«rev»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «rev»); Var (Short «v1»)];
                Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v3»)]])]))] «rev» -/
def rev_v : v :=
  Recclosure (merge_env empty_env (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))) [((mlit "rev"),(mlit "v4"), ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v3"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "rev")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]])]))] (mlit "rev")
/- HOL4: ListProg_env_2 = write «rev» rev_v empty_env -/
def ListProg_env_2 : sem_env v :=
  write (mlit "rev") rev_v empty_env
/- HOL4: map_rev'_v =
  Recclosure
    (merge_env ListProg_env_2
       (merge_env ListProg_env_1
          (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))
    [(«map_rev'»,«v4»,
      Fun «v5»
        (Fun «v3»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «map_rev'»); Var (Short «v4»)]; Var (Short «v1»)];
                   Con (SOME (Short «::»)) [App Opapp [Var (Short «v4»); Var (Short «v2»)]; Var (Short «v3»)]])])))]
    «map_rev'» -/
def map_rev'_v : v :=
  Recclosure (merge_env ListProg_env_2 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))) [((mlit "map_rev'"),(mlit "v4"), ast.Fun (mlit "v5") (ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v3"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "map_rev'")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))]])])))] (mlit "map_rev'")
/- HOL4: ListProg_env_3 = write «map_rev'» map_rev'_v ListProg_env_2 -/
def ListProg_env_3 : sem_env v :=
  write (mlit "map_rev'") map_rev'_v ListProg_env_2
/- HOL4: filter_rev'_v =
  Recclosure
    (merge_env ListProg_env_3
       (merge_env ListProg_env_1
          (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))
    [(«filter_rev'»,«v3»,
      Fun «v5»
        (Fun «v4»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App Opapp [Var (Short «v3»); Var (Short «v2»)])
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «filter_rev'»); Var (Short «v3»)]; Var (Short «v1»)];
                      Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v4»)]])
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «filter_rev'»); Var (Short «v3»)]; Var (Short «v1»)];
                      Var (Short «v4»)]))])))] «filter_rev'» -/
def filter_rev'_v : v :=
  Recclosure (merge_env ListProg_env_3 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))) [((mlit "filter_rev'"),(mlit "v3"), ast.Fun (mlit "v5") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v4"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filter_rev'")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v4"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filter_rev'")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))]))])))] (mlit "filter_rev'")
/- HOL4: ListProg_env_4 = write «filter_rev'» filter_rev'_v ListProg_env_3 -/
def ListProg_env_4 : sem_env v :=
  write (mlit "filter_rev'") filter_rev'_v ListProg_env_3
/- HOL4: flat_rev'_v =
  Recclosure
    (merge_env ListProg_env_4
       (merge_env ListProg_env_1
          (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))
    [(«flat_rev'»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «flat_rev'»); Var (Short «v1»)];
                App Opapp [App Opapp [Var (Short «rev»); Var (Short «v2»)]; Var (Short «v3»)]])]))] «flat_rev'» -/
def flat_rev'_v : v :=
  Recclosure (merge_env ListProg_env_4 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))) [((mlit "flat_rev'"),(mlit "v4"), ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v3"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "flat_rev'")), ast.Var (Short (mlit "v1"))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "rev")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))]])]))] (mlit "flat_rev'")
/- HOL4: ListProg_env_5 = write «flat_rev'» flat_rev'_v ListProg_env_4 -/
def ListProg_env_5 : sem_env v :=
  write (mlit "flat_rev'") flat_rev'_v ListProg_env_4
/- HOL4: reverse_v =
  Closure
    (merge_env empty_env
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) «v1»
    (App Opapp [App Opapp [Var (Short «rev»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]) -/
def reverse_v : v :=
  Closure (merge_env empty_env (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "rev")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "[]"))) []])
/- HOL4: ListProg_env_6 = write «rev» reverse_v empty_env -/
def ListProg_env_6 : sem_env v :=
  write (mlit "rev") reverse_v empty_env
/- HOL4: map_rev_v =
  Closure
    (merge_env ListProg_env_6
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [App Opapp [Var (Short «map_rev'»); Var (Short «v1»)]; Var (Short «v2»)];
           Con (SOME (Short «[]»)) []])) -/
def map_rev_v : v :=
  Closure (merge_env ListProg_env_6 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "map_rev'")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "[]"))) []]))
/- HOL4: ListProg_env_7 = write «mapRev» map_rev_v ListProg_env_6 -/
def ListProg_env_7 : sem_env v :=
  write (mlit "mapRev") map_rev_v ListProg_env_6
/- HOL4: filter_rev_v =
  Closure
    (merge_env ListProg_env_7
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [App Opapp [Var (Short «filter_rev'»); Var (Short «v1»)]; Var (Short «v2»)];
           Con (SOME (Short «[]»)) []])) -/
def filter_rev_v : v :=
  Closure (merge_env ListProg_env_7 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filter_rev'")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "[]"))) []]))
/- HOL4: ListProg_env_8 = write «filterRev» filter_rev_v ListProg_env_7 -/
def ListProg_env_8 : sem_env v :=
  write (mlit "filterRev") filter_rev_v ListProg_env_7
/- HOL4: flat_rev_v =
  Closure
    (merge_env ListProg_env_8
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) «v1»
    (App Opapp [App Opapp [Var (Short «flat_rev'»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]) -/
def flat_rev_v : v :=
  Closure (merge_env ListProg_env_8 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "flat_rev'")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "[]"))) []])
/- HOL4: ListProg_env_9 = write «flatRev» flat_rev_v ListProg_env_8 -/
def ListProg_env_9 : sem_env v :=
  write (mlit "flatRev") flat_rev_v ListProg_env_8
/- HOL4: list_append_v =
  Closure
    (merge_env ListProg_env_9
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) «v1»
    (Fun «v2» (App ListAppend [Var (Short «v1»); Var (Short «v2»)])) -/
def list_append_v : v :=
  Closure (merge_env ListProg_env_9 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App ListAppend [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: ListProg_env_10 = write «@» list_append_v ListProg_env_9 -/
def ListProg_env_10 : sem_env v :=
  write (mlit "@") list_append_v ListProg_env_9
/- HOL4: hd_v =
  Closure
    (merge_env ListProg_env_10
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def hd_v : v :=
  Closure (merge_env ListProg_env_10 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v2")))])
/- HOL4: ListProg_env_11 = write «hd» hd_v ListProg_env_10 -/
def ListProg_env_11 : sem_env v :=
  write (mlit "hd") hd_v ListProg_env_10
/- HOL4: tl_v =
  Closure
    (merge_env ListProg_env_11
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def tl_v : v :=
  Closure (merge_env ListProg_env_11 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: ListProg_env_12 = write «tl» tl_v ListProg_env_11 -/
def ListProg_env_12 : sem_env v :=
  write (mlit "tl") tl_v ListProg_env_11
/- HOL4: last_v =
  Recclosure
    (merge_env ListProg_env_12
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))
    [(«last»,«v»,
      Mat (Var (Short «v»))
        [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          If (App Equality [Var (Short «v1»); Con (SOME (Short «[]»)) []]) (Var (Short «v2»))
            (App Opapp [Var (Short «last»); Var (Short «v1»)]))])] «last» -/
def last_v : v :=
  Recclosure (merge_env ListProg_env_12 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) [((mlit "last"),(mlit "v"), ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App Equality [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "[]"))) []]) (ast.Var (Short (mlit "v2"))) (ast.App Opapp [ast.Var (Short (mlit "last")), ast.Var (Short (mlit "v1"))]))])] (mlit "last")
/- HOL4: ListProg_env_13 = write «last» last_v ListProg_env_12 -/
def ListProg_env_13 : sem_env v :=
  write (mlit "last") last_v ListProg_env_12
/- HOL4: getitem_v =
  Closure
    (merge_env ListProg_env_13
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
         Con (SOME (Short «Some»)) [Con NONE [Var (Short «v2»); Var (Short «v1»)]])]) -/
def getitem_v : v :=
  Closure (merge_env ListProg_env_13 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Some"))) [ast.Con none [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])])
/- HOL4: ListProg_env_14 = write «getItem» getitem_v ListProg_env_13 -/
def ListProg_env_14 : sem_env v :=
  write (mlit "getItem") getitem_v ListProg_env_13
/- HOL4: nth_v =
  Recclosure
    (merge_env ListProg_env_14
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))
    [(«nth»,«v1»,
      Fun «v2»
        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (App Opapp [Var (Short «hd»); Var (Short «v1»)])
           (App Opapp
              [App Opapp [Var (Short «nth»); App Opapp [Var (Short «tl»); Var (Short «v1»)]];
               App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]])))] «nth» -/
def nth_v : v :=
  Recclosure (merge_env ListProg_env_14 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) [((mlit "nth"),(mlit "v1"), ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 0)]) (ast.App Opapp [ast.Var (Short (mlit "hd")), ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "nth")), ast.App Opapp [ast.Var (Short (mlit "tl")), ast.Var (Short (mlit "v1"))]], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]])))] (mlit "nth")
/- HOL4: ListProg_env_15 = write «nth» nth_v ListProg_env_14 -/
def ListProg_env_15 : sem_env v :=
  write (mlit "nth") nth_v ListProg_env_14
/- HOL4: take_v =
  Recclosure
    (merge_env ListProg_env_15
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))
    [(«take»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
               (Con (SOME (Short «::»))
                  [Var (Short «v2»);
                   App Opapp
                     [App Opapp [Var (Short «take»); Var (Short «v1»)];
                      App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)]]]))]))] «take» -/
def take_v : v :=
  Recclosure (merge_env ListProg_env_15 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) [((mlit "take"),(mlit "v3"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "[]"))) []) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "take")), ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]]]))]))] (mlit "take")
/- HOL4: ListProg_env_16 = write «take» take_v ListProg_env_15 -/
def ListProg_env_16 : sem_env v :=
  write (mlit "take") take_v ListProg_env_15
/- HOL4: drop_v =
  Recclosure
    (merge_env ListProg_env_16
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))
    [(«drop»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)])
               (Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)])
               (App Opapp
                  [App Opapp [Var (Short «drop»); Var (Short «v1»)];
                   App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)]]))]))] «drop» -/
def drop_v : v :=
  Recclosure (merge_env ListProg_env_16 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) [((mlit "drop"),(mlit "v3"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "drop")), ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]]))]))] (mlit "drop")
/- HOL4: ListProg_env_17 = write «drop» drop_v ListProg_env_16 -/
def ListProg_env_17 : sem_env v :=
  write (mlit "drop") drop_v ListProg_env_16
/- HOL4: takeuntil_v =
  Recclosure
    (merge_env ListProg_env_17
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))
    [(«takeUntil»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App Opapp [Var (Short «v3»); Var (Short «v2»)]) (Con (SOME (Short «[]»)) [])
               (Con (SOME (Short «::»))
                  [Var (Short «v2»);
                   App Opapp [App Opapp [Var (Short «takeUntil»); Var (Short «v3»)]; Var (Short «v1»)]]))]))]
    «takeUntil» -/
def takeuntil_v : v :=
  Recclosure (merge_env ListProg_env_17 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) [((mlit "takeUntil"),(mlit "v3"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "[]"))) []) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "takeUntil")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]]))]))] (mlit "takeUntil")
/- HOL4: ListProg_env_18 = write «takeUntil» takeuntil_v ListProg_env_17 -/
def ListProg_env_18 : sem_env v :=
  write (mlit "takeUntil") takeuntil_v ListProg_env_17
/- HOL4: dropuntil_v =
  Recclosure
    (merge_env ListProg_env_18
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))
    [(«dropUntil»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App Opapp [Var (Short «v3»); Var (Short «v2»)])
               (Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)])
               (App Opapp [App Opapp [Var (Short «dropUntil»); Var (Short «v3»)]; Var (Short «v1»)]))]))] «dropUntil» -/
def dropuntil_v : v :=
  Recclosure (merge_env ListProg_env_18 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) [((mlit "dropUntil"),(mlit "v3"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "dropUntil")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]))]))] (mlit "dropUntil")
/- HOL4: ListProg_env_19 = write «dropUntil» dropuntil_v ListProg_env_18 -/
def ListProg_env_19 : sem_env v :=
  write (mlit "dropUntil") dropuntil_v ListProg_env_18
/- HOL4: list_compare_v =
  Recclosure
    (merge_env ListProg_env_19
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))
    [(«cmp»,«v7»,
      Fun «v8»
        (Fun «v9»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «v9»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Equal»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «Less»)) [])]);
               (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v9»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Greater»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                    Mat (App Opapp [App Opapp [Var (Short «v7»); Var (Short «v6»)]; Var (Short «v4»)])
                      [(Pcon (SOME (Short «Less»)) [],Con (SOME (Short «Less»)) []);
                       (Pcon (SOME (Short «Equal»)) [],
                        App Opapp
                          [App Opapp [App Opapp [Var (Short «cmp»); Var (Short «v7»)]; Var (Short «v5»)];
                           Var (Short «v3»)]); (Pcon (SOME (Short «Greater»)) [],Con (SOME (Short «Greater»)) [])])])])))]
    «cmp» -/
def list_compare_v : v :=
  Recclosure (merge_env ListProg_env_19 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) [((mlit "cmp"),(mlit "v7"), ast.Fun (mlit "v8") (ast.Fun (mlit "v9") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "Equal"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Con (some (Short (mlit "Less"))) [])]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "Greater"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [],ast.Con (some (Short (mlit "Less"))) []), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "cmp")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v3"))]), (ast.Pcon (some (Short (mlit "Greater"))) [],ast.Con (some (Short (mlit "Greater"))) [])])])])))] (mlit "cmp")
/- HOL4: ListProg_env_20 = write «cmp» list_compare_v ListProg_env_19 -/
def ListProg_env_20 : sem_env v :=
  write (mlit "cmp") list_compare_v ListProg_env_19
/- HOL4: flat_v =
  Recclosure
    (merge_env ListProg_env_20
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))
    [(«concat»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App ListAppend [Var (Short «v2»); App Opapp [Var (Short «concat»); Var (Short «v1»)]])])] «concat» -/
def flat_v : v :=
  Recclosure (merge_env ListProg_env_20 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) [((mlit "concat"),(mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App ListAppend [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.Var (Short (mlit "concat")), ast.Var (Short (mlit "v1"))]])])] (mlit "concat")
/- HOL4: ListProg_env_21 = write «concat» flat_v ListProg_env_20 -/
def ListProg_env_21 : sem_env v :=
  write (mlit "concat") flat_v ListProg_env_20
/- HOL4: intersperse_v =
  Recclosure
    (merge_env ListProg_env_21
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))
    [(«intersperse»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v3»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                 Con (SOME (Short «::»))
                   [Var (Short «v4»);
                    Con (SOME (Short «::»))
                      [Var (Short «v5»);
                       App Opapp
                         [App Opapp [Var (Short «intersperse»); Var (Short «v5»)];
                          Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]]])])]))] «intersperse» -/
def intersperse_v : v :=
  Recclosure (merge_env ListProg_env_21 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) [((mlit "intersperse"),(mlit "v5"), ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "intersperse")), ast.Var (Short (mlit "v5"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]]])])]))] (mlit "intersperse")
/- HOL4: ListProg_env_22 = write «intersperse» intersperse_v ListProg_env_21 -/
def ListProg_env_22 : sem_env v :=
  write (mlit "intersperse") intersperse_v ListProg_env_21
/- HOL4: map_1_v =
  Recclosure
    (merge_env ListProg_env_22
       (merge_env ListProg_env_5
          (merge_env ListProg_env_1
             (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))
    [(«map»,«v4»,
      Fun «v5»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
             Let (SOME «v1») (App Opapp [Var (Short «v4»); Var (Short «v3»)])
               (Con (SOME (Short «::»))
                  [Var (Short «v1»); App Opapp [App Opapp [Var (Short «map»); Var (Short «v4»)]; Var (Short «v2»)]]))]))]
    «map» -/
def map_1_v : v :=
  Recclosure (merge_env ListProg_env_22 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))) [((mlit "map"),(mlit "v4"), ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "map")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))]]))]))] (mlit "map")
/- HOL4: ListProg_env_23 = write «map» map_1_v ListProg_env_22 -/
def ListProg_env_23 : sem_env v :=
  write (mlit "map") map_1_v ListProg_env_22
/- HOL4: mapi_v =
  Recclosure
    (merge_env empty_env
       (merge_env ListProg_env_23
          (merge_env ListProg_env_5
             (merge_env ListProg_env_1
                (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))
    [(«mapi»,«v4»,
      Fun «v5»
        (Fun «v6»
           (Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
                Let (SOME «v1») (App Opapp [App Opapp [Var (Short «v4»); Var (Short «v5»)]; Var (Short «v3»)])
                  (Con (SOME (Short «::»))
                     [Var (Short «v1»);
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «mapi»); Var (Short «v4»)];
                            App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)]]; Var (Short «v2»)]]))])))] «mapi» -/
def mapi_v : v :=
  Recclosure (merge_env empty_env (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))) [((mlit "mapi"),(mlit "v4"), ast.Fun (mlit "v5") (ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v3"))]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "mapi")), ast.Var (Short (mlit "v4"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v2"))]]))])))] (mlit "mapi")
/- HOL4: ListProg_env_24 = write «mapi» mapi_v empty_env -/
def ListProg_env_24 : sem_env v :=
  write (mlit "mapi") mapi_v empty_env
/- HOL4: mapi_1_v =
  Closure
    (merge_env empty_env
       (merge_env ListProg_env_24
          (merge_env ListProg_env_23
             (merge_env ListProg_env_5
                (merge_env ListProg_env_1
                   (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))) «v1»
    (Fun «v2»
       (App Opapp [App Opapp [App Opapp [Var (Short «mapi»); Var (Short «v1»)]; Lit (IntLit 0)]; Var (Short «v2»)])) -/
def mapi_1_v : v :=
  Closure (merge_env empty_env (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "mapi")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v2"))]))
/- HOL4: ListProg_env_25 = write «mapi» mapi_1_v empty_env -/
def ListProg_env_25 : sem_env v :=
  write (mlit "mapi") mapi_1_v empty_env
/- HOL4: mappartial_v =
  Recclosure
    (merge_env ListProg_env_25
       (merge_env ListProg_env_24
          (merge_env ListProg_env_23
             (merge_env ListProg_env_5
                (merge_env ListProg_env_1
                   (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))
    [(«mapPartial»,«v4»,
      Fun «v5»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
             Mat (App Opapp [Var (Short «v4»); Var (Short «v3»)])
               [(Pcon (SOME (Short «None»)) [],
                 App Opapp [App Opapp [Var (Short «mapPartial»); Var (Short «v4»)]; Var (Short «v2»)]);
                (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                 Con (SOME (Short «::»))
                   [Var (Short «v1»);
                    App Opapp [App Opapp [Var (Short «mapPartial»); Var (Short «v4»)]; Var (Short «v2»)]])])]))]
    «mapPartial» -/
def mappartial_v : v :=
  Recclosure (merge_env ListProg_env_25 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))) [((mlit "mapPartial"),(mlit "v4"), ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.Mat (ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]) [(ast.Pcon (some (Short (mlit "None"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "mapPartial")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "mapPartial")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))]])])]))] (mlit "mapPartial")
/- HOL4: ListProg_env_26 = write «mapPartial» mappartial_v ListProg_env_25 -/
def ListProg_env_26 : sem_env v :=
  write (mlit "mapPartial") mappartial_v ListProg_env_25
/- HOL4: List_app_v =
  Recclosure
    (merge_env ListProg_env_26
       (merge_env ListProg_env_24
          (merge_env ListProg_env_23
             (merge_env ListProg_env_5
                (merge_env ListProg_env_1
                   (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))
    [(«app»,«f»,
      Fun «ls»
        (Mat (Var (Short «ls»))
           [(Pcon (SOME (Short «[]»)) [],Con NONE []);
            (Pcon (SOME (Short «::»)) [Pvar «x»; Pvar «xs»],
             Let NONE (App Opapp [Var (Short «f»); Var (Short «x»)])
               (App Opapp [App Opapp [Var (Short «app»); Var (Short «f»)]; Var (Short «xs»)]))]))] «app» -/
def List_app_v : v :=
  Recclosure (merge_env ListProg_env_26 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))) [((mlit "app"),(mlit "f"), ast.Fun (mlit "ls") (ast.Mat (ast.Var (Short (mlit "ls"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con none []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "x"), ast.Pvar (mlit "xs")], ast.Let none (ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "x"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "app")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "xs"))]))]))] (mlit "app")
/- HOL4: ListProg_env_27 = write «app» List_app_v ListProg_env_26 -/
def ListProg_env_27 : sem_env v :=
  write (mlit "app") List_app_v ListProg_env_26
/- HOL4: find_v =
  Recclosure
    (merge_env ListProg_env_27
       (merge_env ListProg_env_24
          (merge_env ListProg_env_23
             (merge_env ListProg_env_5
                (merge_env ListProg_env_1
                   (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))
    [(«find»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App Opapp [Var (Short «v3»); Var (Short «v2»)]) (Con (SOME (Short «Some»)) [Var (Short «v2»)])
               (App Opapp [App Opapp [Var (Short «find»); Var (Short «v3»)]; Var (Short «v1»)]))]))] «find» -/
def find_v : v :=
  Recclosure (merge_env ListProg_env_27 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))) [((mlit "find"),(mlit "v3"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v2"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "find")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]))]))] (mlit "find")
/- HOL4: ListProg_env_28 = write «find» find_v ListProg_env_27 -/
def ListProg_env_28 : sem_env v :=
  write (mlit "find") find_v ListProg_env_27
/- HOL4: filter_1_v =
  Recclosure
    (merge_env ListProg_env_28
       (merge_env ListProg_env_24
          (merge_env ListProg_env_23
             (merge_env ListProg_env_5
                (merge_env ListProg_env_1
                   (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))
    [(«filter»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App Opapp [Var (Short «v3»); Var (Short «v2»)])
               (Con (SOME (Short «::»))
                  [Var (Short «v2»); App Opapp [App Opapp [Var (Short «filter»); Var (Short «v3»)]; Var (Short «v1»)]])
               (App Opapp [App Opapp [Var (Short «filter»); Var (Short «v3»)]; Var (Short «v1»)]))]))] «filter» -/
def filter_1_v : v :=
  Recclosure (merge_env ListProg_env_28 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))) [((mlit "filter"),(mlit "v3"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filter")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "filter")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]))]))] (mlit "filter")
/- HOL4: ListProg_env_29 = write «filter» filter_1_v ListProg_env_28 -/
def ListProg_env_29 : sem_env v :=
  write (mlit "filter") filter_1_v ListProg_env_28
/- HOL4: partition_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ListProg_env_29
          (merge_env ListProg_env_24
             (merge_env ListProg_env_23
                (merge_env ListProg_env_5
                   (merge_env ListProg_env_1
                      (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))
    [(«partition_aux»,«v3»,
      Fun «v5»
        (Fun «v6»
           (Fun «v4»
              (Mat (Var (Short «v5»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Con NONE
                     [App Opapp [Var (Short «rev»); Var (Short «v6»)]; App Opapp [Var (Short «rev»); Var (Short «v4»)]]);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   If (App Opapp [Var (Short «v3»); Var (Short «v2»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «partition_aux»); Var (Short «v3»)]; Var (Short «v1»)];
                            Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v6»)]]; Var (Short «v4»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «partition_aux»); Var (Short «v3»)]; Var (Short «v1»)];
                            Var (Short «v6»)]; Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v4»)]]))]))))]
    «partition_aux» -/
def partition_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))) [((mlit "partition_aux"),(mlit "v3"), ast.Fun (mlit "v5") (ast.Fun (mlit "v6") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con none [ast.App Opapp [ast.Var (Short (mlit "rev")), ast.Var (Short (mlit "v6"))], ast.App Opapp [ast.Var (Short (mlit "rev")), ast.Var (Short (mlit "v4"))]]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "partition_aux")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v6"))]], ast.Var (Short (mlit "v4"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "partition_aux")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v6"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v4"))]]))]))))] (mlit "partition_aux")
/- HOL4: ListProg_env_30 = write «partition_aux» partition_aux_v empty_env -/
def ListProg_env_30 : sem_env v :=
  write (mlit "partition_aux") partition_aux_v empty_env
/- HOL4: partition_v =
  Closure
    (merge_env empty_env
       (merge_env ListProg_env_30
          (merge_env ListProg_env_29
             (merge_env ListProg_env_24
                (merge_env ListProg_env_23
                   (merge_env ListProg_env_5
                      (merge_env ListProg_env_1
                         (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))
    «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp [App Opapp [Var (Short «partition_aux»); Var (Short «v1»)]; Var (Short «v2»)];
              Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []])) -/
def partition_v : v :=
  Closure (merge_env empty_env (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "partition_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "[]"))) []], ast.Con (some (Short (mlit "[]"))) []]))
/- HOL4: ListProg_env_31 = write «partition» partition_v empty_env -/
def ListProg_env_31 : sem_env v :=
  write (mlit "partition") partition_v empty_env
/- HOL4: foldl_v =
  Recclosure
    (merge_env ListProg_env_31
       (merge_env ListProg_env_30
          (merge_env ListProg_env_29
             (merge_env ListProg_env_24
                (merge_env ListProg_env_23
                   (merge_env ListProg_env_5
                      (merge_env ListProg_env_1
                         (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))
    [(«foldl»,«v4»,
      Fun «v3»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «foldl»); Var (Short «v4»)];
                      App Opapp [App Opapp [Var (Short «v4»); Var (Short «v2»)]; Var (Short «v3»)]]; Var (Short «v1»)])])))]
    «foldl» -/
def foldl_v : v :=
  Recclosure (merge_env ListProg_env_31 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))) [((mlit "foldl"),(mlit "v4"), ast.Fun (mlit "v3") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v3"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldl")), ast.Var (Short (mlit "v4"))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))]], ast.Var (Short (mlit "v1"))])])))] (mlit "foldl")
/- HOL4: ListProg_env_32 = write «foldl» foldl_v ListProg_env_31 -/
def ListProg_env_32 : sem_env v :=
  write (mlit "foldl") foldl_v ListProg_env_31
/- HOL4: foldli_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ListProg_env_32
          (merge_env ListProg_env_30
             (merge_env ListProg_env_29
                (merge_env ListProg_env_24
                   (merge_env ListProg_env_23
                      (merge_env ListProg_env_5
                         (merge_env ListProg_env_1
                            (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))
    [(«foldli_aux»,«v4»,
      Fun «v3»
        (Fun «v5»
           (Fun «v6»
              (Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «foldli_aux»); Var (Short «v4»)];
                            App Opapp
                              [App Opapp [App Opapp [Var (Short «v4»); Var (Short «v5»)]; Var (Short «v2»)];
                               Var (Short «v3»)]]; App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)]];
                      Var (Short «v1»)])]))))] «foldli_aux» -/
def foldli_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))) [((mlit "foldli_aux"),(mlit "v4"), ast.Fun (mlit "v3") (ast.Fun (mlit "v5") (ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v3"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldli_aux")), ast.Var (Short (mlit "v4"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))]], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v1"))])]))))] (mlit "foldli_aux")
/- HOL4: ListProg_env_33 = write «foldli_aux» foldli_aux_v empty_env -/
def ListProg_env_33 : sem_env v :=
  write (mlit "foldli_aux") foldli_aux_v empty_env
/- HOL4: foldli_v =
  Closure
    (merge_env empty_env
       (merge_env ListProg_env_33
          (merge_env ListProg_env_32
             (merge_env ListProg_env_30
                (merge_env ListProg_env_29
                   (merge_env ListProg_env_24
                      (merge_env ListProg_env_23
                         (merge_env ListProg_env_5
                            (merge_env ListProg_env_1
                               (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))
    «v2»
    (Fun «v1»
       (Fun «v3»
          (App Opapp
             [App Opapp
                [App Opapp [App Opapp [Var (Short «foldli_aux»); Var (Short «v2»)]; Var (Short «v1»)]; Lit (IntLit 0)];
              Var (Short «v3»)]))) -/
def foldli_v : v :=
  Closure (merge_env empty_env (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))) (mlit "v2") (ast.Fun (mlit "v1") (ast.Fun (mlit "v3") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldli_aux")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v3"))])))
/- HOL4: ListProg_env_34 = write «foldli» foldli_v empty_env -/
def ListProg_env_34 : sem_env v :=
  write (mlit "foldli") foldli_v empty_env
/- HOL4: foldr_v =
  Recclosure
    (merge_env ListProg_env_34
       (merge_env ListProg_env_33
          (merge_env ListProg_env_32
             (merge_env ListProg_env_30
                (merge_env ListProg_env_29
                   (merge_env ListProg_env_24
                      (merge_env ListProg_env_23
                         (merge_env ListProg_env_5
                            (merge_env ListProg_env_1
                               (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))
    [(«foldr»,«v4»,
      Fun «v3»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp [Var (Short «v4»); Var (Short «v2»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «foldr»); Var (Short «v4»)]; Var (Short «v3»)]; Var (Short «v1»)]])])))]
    «foldr» -/
def foldr_v : v :=
  Recclosure (merge_env ListProg_env_34 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))) [((mlit "foldr"),(mlit "v4"), ast.Fun (mlit "v3") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v3"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldr")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]])])))] (mlit "foldr")
/- HOL4: ListProg_env_35 = write «foldr» foldr_v ListProg_env_34 -/
def ListProg_env_35 : sem_env v :=
  write (mlit "foldr") foldr_v ListProg_env_34
/- HOL4: foldri_v =
  Recclosure
    (merge_env ListProg_env_35
       (merge_env ListProg_env_33
          (merge_env ListProg_env_32
             (merge_env ListProg_env_30
                (merge_env ListProg_env_29
                   (merge_env ListProg_env_24
                      (merge_env ListProg_env_23
                         (merge_env ListProg_env_5
                            (merge_env ListProg_env_1
                               (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))
    [(«foldri»,«v5»,
      Fun «v4»
        (Fun «v6»
           (Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
               (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «v5»); Lit (IntLit 0)]; Var (Short «v3»)];
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «foldri»);
                            Fun «v1»
                              (App Opapp [Var (Short «v5»); App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]])];
                         Var (Short «v4»)]; Var (Short «v2»)]])])))] «foldri» -/
def foldri_v : v :=
  Recclosure (merge_env ListProg_env_35 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))) [((mlit "foldri"),(mlit "v5"), ast.Fun (mlit "v4") (ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v4"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v3"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldri")), ast.Fun (mlit "v1") (ast.App Opapp [ast.Var (Short (mlit "v5")), ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]])], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))]])])))] (mlit "foldri")
/- HOL4: ListProg_env_36 = write «foldri» foldri_v ListProg_env_35 -/
def ListProg_env_36 : sem_env v :=
  write (mlit "foldri") foldri_v ListProg_env_35
/- HOL4: exists_v =
  Recclosure
    (merge_env ListProg_env_36
       (merge_env ListProg_env_33
          (merge_env ListProg_env_32
             (merge_env ListProg_env_30
                (merge_env ListProg_env_29
                   (merge_env ListProg_env_24
                      (merge_env ListProg_env_23
                         (merge_env ListProg_env_5
                            (merge_env ListProg_env_1
                               (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))
    [(«exists»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Log Orelse (App Opapp [Var (Short «v3»); Var (Short «v2»)])
               (App Opapp [App Opapp [Var (Short «exists»); Var (Short «v3»)]; Var (Short «v1»)]))]))] «exists» -/
def exists_v : v :=
  Recclosure (merge_env ListProg_env_36 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))) [((mlit "exists"),(mlit "v3"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Log Orelse (ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "exists")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]))]))] (mlit "exists")
/- HOL4: ListProg_env_37 = write «exists» exists_v ListProg_env_36 -/
def ListProg_env_37 : sem_env v :=
  write (mlit "exists") exists_v ListProg_env_36
/- HOL4: every_v =
  Recclosure
    (merge_env ListProg_env_37
       (merge_env ListProg_env_33
          (merge_env ListProg_env_32
             (merge_env ListProg_env_30
                (merge_env ListProg_env_29
                   (merge_env ListProg_env_24
                      (merge_env ListProg_env_23
                         (merge_env ListProg_env_5
                            (merge_env ListProg_env_1
                               (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))
    [(«all»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Log Andalso (App Opapp [Var (Short «v3»); Var (Short «v2»)])
               (App Opapp [App Opapp [Var (Short «all»); Var (Short «v3»)]; Var (Short «v1»)]))]))] «all» -/
def every_v : v :=
  Recclosure (merge_env ListProg_env_37 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))) [((mlit "all"),(mlit "v3"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Log Andalso (ast.App Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "all")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]))]))] (mlit "all")
/- HOL4: ListProg_env_38 = write «all» every_v ListProg_env_37 -/
def ListProg_env_38 : sem_env v :=
  write (mlit "all") every_v ListProg_env_37
/- HOL4: snoc_v =
  Recclosure
    (merge_env ListProg_env_38
       (merge_env ListProg_env_33
          (merge_env ListProg_env_32
             (merge_env ListProg_env_30
                (merge_env ListProg_env_29
                   (merge_env ListProg_env_24
                      (merge_env ListProg_env_23
                         (merge_env ListProg_env_5
                            (merge_env ListProg_env_1
                               (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))
    [(«snoc»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [Var (Short «v2»); App Opapp [App Opapp [Var (Short «snoc»); Var (Short «v4»)]; Var (Short «v1»)]])]))]
    «snoc» -/
def snoc_v : v :=
  Recclosure (merge_env ListProg_env_38 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))) [((mlit "snoc"),(mlit "v4"), ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "snoc")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))]])]))] (mlit "snoc")
/- HOL4: ListProg_env_39 = write «snoc» snoc_v ListProg_env_38 -/
def ListProg_env_39 : sem_env v :=
  write (mlit "snoc") snoc_v ListProg_env_38
/- HOL4: genlist_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ListProg_env_39
          (merge_env ListProg_env_33
             (merge_env ListProg_env_32
                (merge_env ListProg_env_30
                   (merge_env ListProg_env_29
                      (merge_env ListProg_env_24
                         (merge_env ListProg_env_23
                            (merge_env ListProg_env_5
                               (merge_env ListProg_env_1
                                  (merge_env ListProg_env_0
                                     (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))
    [(«genlist_aux»,«v1»,
      Fun «v3»
        (Fun «v2»
           (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Var (Short «v2»))
              (App Opapp
                 [App Opapp
                    [App Opapp [Var (Short «genlist_aux»); Var (Short «v1»)];
                     App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                  Con (SOME (Short «::»))
                    [App Opapp [Var (Short «v1»); App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                     Var (Short «v2»)]]))))] «genlist_aux» -/
def genlist_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))) [((mlit "genlist_aux"),(mlit "v1"), ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v2"))) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "genlist_aux")), ast.Var (Short (mlit "v1"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.Con (some (Short (mlit "::"))) [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v2"))]]))))] (mlit "genlist_aux")
/- HOL4: ListProg_env_40 = write «genlist_aux» genlist_aux_v empty_env -/
def ListProg_env_40 : sem_env v :=
  write (mlit "genlist_aux") genlist_aux_v empty_env
/- HOL4: genlist_v =
  Closure
    (merge_env empty_env
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [App Opapp [Var (Short «genlist_aux»); Var (Short «v1»)]; Var (Short «v2»)];
           Con (SOME (Short «[]»)) []])) -/
def genlist_v : v :=
  Closure (merge_env empty_env (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "genlist_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "[]"))) []]))
/- HOL4: ListProg_env_41 = write «genlist» genlist_v empty_env -/
def ListProg_env_41 : sem_env v :=
  write (mlit "genlist") genlist_v empty_env
/- HOL4: tabulate_aux_v =
  Recclosure
    (merge_env ListProg_env_41
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))
    [(«tabulate»,«v8»,
      Fun «v7»
        (Fun «v6»
           (Fun «v5»
              (Let (SOME «v4») (App (Test (Compare Geq) IntT) [Var (Short «v8»); Var (Short «v7»)])
                 (If (Var (Short «v4»)) (App Opapp [Var (Short «rev»); Var (Short «v5»)])
                    (Let (SOME «v3») (App Opapp [Var (Short «v6»); Var (Short «v8»)])
                       (Let (SOME «v2») (App (Arith Add IntT) [Var (Short «v8»); Lit (IntLit 1)])
                          (Let (SOME «v1») (Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v5»)])
                             (App Opapp
                                [App Opapp
                                   [App Opapp [App Opapp [Var (Short «tabulate»); Var (Short «v2»)]; Var (Short «v7»)];
                                    Var (Short «v6»)]; Var (Short «v1»)])))))))))] «tabulate» -/
def tabulate_aux_v : v :=
  Recclosure (merge_env ListProg_env_41 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) [((mlit "tabulate"),(mlit "v8"), ast.Fun (mlit "v7") (ast.Fun (mlit "v6") (ast.Fun (mlit "v5") (ast.Let (some (mlit "v4")) (ast.App (ast.Test (ast.Compare ast.Geq) IntT) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7"))]) (ast.If (ast.Var (Short (mlit "v4"))) (ast.App Opapp [ast.Var (Short (mlit "rev")), ast.Var (Short (mlit "v5"))]) (ast.Let (some (mlit "v3")) (ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v8"))]) (ast.Let (some (mlit "v2")) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v8")), ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit "v1")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v5"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "tabulate")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))])))))))))] (mlit "tabulate")
/- HOL4: ListProg_env_42 = write «tabulate» tabulate_aux_v ListProg_env_41 -/
def ListProg_env_42 : sem_env v :=
  write (mlit "tabulate") tabulate_aux_v ListProg_env_41
/- HOL4: tabulate_1_v =
  Closure
    (merge_env ListProg_env_42
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) «v3»
    (Fun «v2»
       (Let (SOME «v1») (Con (SOME (Short «[]»)) [])
          (App Opapp
             [App Opapp
                [App Opapp [App Opapp [Var (Short «tabulate»); Lit (IntLit 0)]; Var (Short «v3»)]; Var (Short «v2»)];
              Var (Short «v1»)]))) -/
def tabulate_1_v : v :=
  Closure (merge_env ListProg_env_42 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) (mlit "v3") (ast.Fun (mlit "v2") (ast.Let (some (mlit "v1")) (ast.Con (some (Short (mlit "[]"))) []) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "tabulate")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])))
/- HOL4: ListProg_env_43 = write «tabulate» tabulate_1_v ListProg_env_42 -/
def ListProg_env_43 : sem_env v :=
  write (mlit "tabulate") tabulate_1_v ListProg_env_42
/- HOL4: collate_v =
  Recclosure
    (merge_env ListProg_env_43
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))
    [(«collate»,«v7»,
      Fun «v8»
        (Fun «v9»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «v9»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Equal»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «Less»)) [])]);
               (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v9»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Greater»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                    If
                      (App Equality
                         [App Opapp [App Opapp [Var (Short «v7»); Var (Short «v6»)]; Var (Short «v4»)];
                          Con (SOME (Short «Equal»)) []])
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «collate»); Var (Short «v7»)]; Var (Short «v5»)];
                          Var (Short «v3»)])
                      (App Opapp [App Opapp [Var (Short «v7»); Var (Short «v6»)]; Var (Short «v4»)]))])])))] «collate» -/
def collate_v : v :=
  Recclosure (merge_env ListProg_env_43 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) [((mlit "collate"),(mlit "v7"), ast.Fun (mlit "v8") (ast.Fun (mlit "v9") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "Equal"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Con (some (Short (mlit "Less"))) [])]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "Greater"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.If (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v4"))], ast.Con (some (Short (mlit "Equal"))) []]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "collate")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v3"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v4"))]))])])))] (mlit "collate")
/- HOL4: ListProg_env_44 = write «collate» collate_v ListProg_env_43 -/
def ListProg_env_44 : sem_env v :=
  write (mlit "collate") collate_v ListProg_env_43
/- HOL4: zip_v =
  Recclosure
    (merge_env ListProg_env_44
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))
    [(«zip»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon NONE [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v6»))
            [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
             (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v5»))
                [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                 (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con NONE [Var (Short «v4»); Var (Short «v2»)];
                     App Opapp [Var (Short «zip»); Con NONE [Var (Short «v3»); Var (Short «v1»)]]])])])])] «zip» -/
def zip_v : v :=
  Recclosure (merge_env ListProg_env_44 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) [((mlit "zip"),(mlit "v7"), ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon none [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.Con none [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.Var (Short (mlit "zip")), ast.Con none [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]]])])])])] (mlit "zip")
/- HOL4: ListProg_env_45 = write «zip» zip_v ListProg_env_44 -/
def ListProg_env_45 : sem_env v :=
  write (mlit "zip") zip_v ListProg_env_44
/- HOL4: member_v =
  Recclosure
    (merge_env ListProg_env_45
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))
    [(«member»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Log Orelse (App Equality [Var (Short «v4»); Var (Short «v2»)])
               (App Opapp [App Opapp [Var (Short «member»); Var (Short «v4»)]; Var (Short «v1»)]))]))] «member» -/
def member_v : v :=
  Recclosure (merge_env ListProg_env_45 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) [((mlit "member"),(mlit "v4"), ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Log Orelse (ast.App Equality [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "member")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))]))]))] (mlit "member")
/- HOL4: ListProg_env_46 = write «member» member_v ListProg_env_45 -/
def ListProg_env_46 : sem_env v :=
  write (mlit "member") member_v ListProg_env_45
/- HOL4: sum_v =
  Recclosure
    (merge_env ListProg_env_46
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))
    [(«sum»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App (Arith Add IntT) [Var (Short «v2»); App Opapp [Var (Short «sum»); Var (Short «v1»)]])])] «sum» -/
def sum_v : v :=
  Recclosure (merge_env ListProg_env_46 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) [((mlit "sum"),(mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.Var (Short (mlit "sum")), ast.Var (Short (mlit "v1"))]])])] (mlit "sum")
/- HOL4: ListProg_env_47 = write «sum» sum_v ListProg_env_46 -/
def ListProg_env_47 : sem_env v :=
  write (mlit "sum") sum_v ListProg_env_46
/- HOL4: unzip_v =
  Recclosure
    (merge_env ListProg_env_47
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))
    [(«unzip»,«v8»,
      Mat (Var (Short «v8»))
        [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
          Mat (Var (Short «v7»))
            [(Pcon NONE [Pvar «v5»; Pvar «v4»],
              Let (SOME «v3») (App Opapp [Var (Short «unzip»); Var (Short «v6»)])
                (Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con NONE
                       [Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v2»)];
                        Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v1»)]])]))])])] «unzip» -/
def unzip_v : v :=
  Recclosure (merge_env ListProg_env_47 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) [((mlit "unzip"),(mlit "v8"), ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con none [ast.Con (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6")], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon none [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.Let (some (mlit "v3")) (ast.App Opapp [ast.Var (Short (mlit "unzip")), ast.Var (Short (mlit "v6"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con none [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v1"))]])]))])])] (mlit "unzip")
/- HOL4: ListProg_env_48 = write «unzip» unzip_v ListProg_env_47 -/
def ListProg_env_48 : sem_env v :=
  write (mlit "unzip") unzip_v ListProg_env_47
/- HOL4: pad_right_v =
  Closure
    (merge_env ListProg_env_48
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) «v1»
    (Fun «v2»
       (Fun «v3»
          (App ListAppend
             [Var (Short «v3»);
              App Opapp
                [App Opapp [Var (Short «genlist»); App Opapp [Var (Short «const»); Var (Short «v1»)]];
                 Let (SOME «k»)
                   (App (Arith Sub IntT) [Var (Short «v2»); App Opapp [Var (Short «length»); Var (Short «v3»)]])
                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                      (Var (Short «k»)))]]))) -/
def pad_right_v : v :=
  Closure (merge_env ListProg_env_48 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App ListAppend [ast.Var (Short (mlit "v3")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "genlist")), ast.App Opapp [ast.Var (Short (mlit "const")), ast.Var (Short (mlit "v1"))]], ast.Let (some (mlit "k")) (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "v3"))]]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "k")), ast.Lit (ast.IntLit 0)]) (ast.Lit (ast.IntLit 0)) (ast.Var (Short (mlit "k"))))]])))
/- HOL4: ListProg_env_49 = write «pad_right» pad_right_v ListProg_env_48 -/
def ListProg_env_49 : sem_env v :=
  write (mlit "pad_right") pad_right_v ListProg_env_48
/- HOL4: pad_left_v =
  Closure
    (merge_env ListProg_env_49
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) «v1»
    (Fun «v2»
       (Fun «v3»
          (App ListAppend
             [App Opapp
                [App Opapp [Var (Short «genlist»); App Opapp [Var (Short «const»); Var (Short «v1»)]];
                 Let (SOME «k»)
                   (App (Arith Sub IntT) [Var (Short «v2»); App Opapp [Var (Short «length»); Var (Short «v3»)]])
                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                      (Var (Short «k»)))]; Var (Short «v3»)]))) -/
def pad_left_v : v :=
  Closure (merge_env ListProg_env_49 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App ListAppend [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "genlist")), ast.App Opapp [ast.Var (Short (mlit "const")), ast.Var (Short (mlit "v1"))]], ast.Let (some (mlit "k")) (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "v3"))]]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "k")), ast.Lit (ast.IntLit 0)]) (ast.Lit (ast.IntLit 0)) (ast.Var (Short (mlit "k"))))], ast.Var (Short (mlit "v3"))])))
/- HOL4: ListProg_env_50 = write «pad_left» pad_left_v ListProg_env_49 -/
def ListProg_env_50 : sem_env v :=
  write (mlit "pad_left") pad_left_v ListProg_env_49
/- HOL4: all_distinct_v =
  Recclosure
    (merge_env ListProg_env_50
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))
    [(«all_distinct»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Andalso
            (App (Arith Not BoolT) [App Opapp [App Opapp [Var (Short «member»); Var (Short «v2»)]; Var (Short «v1»)]])
            (App Opapp [Var (Short «all_distinct»); Var (Short «v1»)]))])] «all_distinct» -/
def all_distinct_v : v :=
  Recclosure (merge_env ListProg_env_50 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) [((mlit "all_distinct"),(mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Log Andalso (ast.App (ast.Arith ast.Not BoolT) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "member")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]]) (ast.App Opapp [ast.Var (Short (mlit "all_distinct")), ast.Var (Short (mlit "v1"))]))])] (mlit "all_distinct")
/- HOL4: ListProg_env_51 = write «all_distinct» all_distinct_v ListProg_env_50 -/
def ListProg_env_51 : sem_env v :=
  write (mlit "all_distinct") all_distinct_v ListProg_env_50
/- HOL4: isprefix_v =
  Recclosure
    (merge_env ListProg_env_51
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))
    [(«isPrefix»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v6»))
               [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                 Log Andalso (App Equality [Var (Short «v4»); Var (Short «v2»)])
                   (App Opapp [App Opapp [Var (Short «isPrefix»); Var (Short «v3»)]; Var (Short «v1»)]))])]))]
    «isPrefix» -/
def isprefix_v : v :=
  Recclosure (merge_env ListProg_env_51 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) [((mlit "isPrefix"),(mlit "v5"), ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Log Andalso (ast.App Equality [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "isPrefix")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]))])]))] (mlit "isPrefix")
/- HOL4: ListProg_env_52 = write «isPrefix» isprefix_v ListProg_env_51 -/
def ListProg_env_52 : sem_env v :=
  write (mlit "isPrefix") isprefix_v ListProg_env_51
/- HOL4: front_v =
  Recclosure
    (merge_env ListProg_env_52
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))
    [(«front»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          If (App Equality [Var (Short «v1»); Con (SOME (Short «[]»)) []]) (Con (SOME (Short «[]»)) [])
            (Con (SOME (Short «::»)) [Var (Short «v2»); App Opapp [Var (Short «front»); Var (Short «v1»)]]))])] «front» -/
def front_v : v :=
  Recclosure (merge_env ListProg_env_52 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) [((mlit "front"),(mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App Equality [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "[]"))) []]) (ast.Con (some (Short (mlit "[]"))) []) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.Var (Short (mlit "front")), ast.Var (Short (mlit "v1"))]]))])] (mlit "front")
/- HOL4: ListProg_env_53 = write «front» front_v ListProg_env_52 -/
def ListProg_env_53 : sem_env v :=
  write (mlit "front") front_v ListProg_env_52
/- HOL4: splitatpki_v =
  Recclosure
    (merge_env ListProg_env_53
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))
    [(«splitAtPki»,«v6»,
      Fun «v7»
        (Fun «v8»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «[]»)) [],
                App Opapp [App Opapp [Var (Short «v7»); Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]);
               (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                If (App Opapp [App Opapp [Var (Short «v6»); Lit (IntLit 0)]; Var (Short «v5»)])
                  (App Opapp
                     [App Opapp [Var (Short «v7»); Con (SOME (Short «[]»)) []];
                      Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v4»)]])
                  (App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «splitAtPki»);
                            App Opapp
                              [App Opapp [Var (Short «o»); Var (Short «v6»)];
                               Fun «v1» (App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)])]];
                         Fun «v3»
                           (Fun «v2»
                              (App Opapp
                                 [App Opapp
                                    [Var (Short «v7»); Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v3»)]];
                                  Var (Short «v2»)]))]; Var (Short «v4»)]))])))] «splitAtPki» -/
def splitatpki_v : v :=
  Recclosure (merge_env ListProg_env_53 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) [((mlit "splitAtPki"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v7")), ast.Con (some (Short (mlit "[]"))) []], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v5"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v7")), ast.Con (some (Short (mlit "[]"))) []], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "splitAtPki")), ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "o")), ast.Var (Short (mlit "v6"))], ast.Fun (mlit "v1") (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)])]], ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v7")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v3"))]], ast.Var (Short (mlit "v2"))]))], ast.Var (Short (mlit "v4"))]))])))] (mlit "splitAtPki")
/- HOL4: ListProg_env_54 = write «splitAtPki» splitatpki_v ListProg_env_53 -/
def ListProg_env_54 : sem_env v :=
  write (mlit "splitAtPki") splitatpki_v ListProg_env_53
/- HOL4: splitp_v =
  Recclosure
    (merge_env ListProg_env_54
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))
    [(«split»,«v6»,
      Fun «v7»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
             If (App Opapp [Var (Short «v6»); Var (Short «v5»)])
               (Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v4»)]])
               (Let (SOME «v3») (App Opapp [App Opapp [Var (Short «split»); Var (Short «v6»)]; Var (Short «v4»)])
                  (Mat (Var (Short «v3»))
                     [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                       Con NONE [Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v1»)])])))]))]
    «split» -/
def splitp_v : v :=
  Recclosure (merge_env ListProg_env_54 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) [((mlit "split"),(mlit "v6"), ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con none [ast.Con (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")], ast.If (ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5"))]) (ast.Con none [ast.Con (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]]) (ast.Let (some (mlit "v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "split")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v4"))]) (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con none [ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])])))]))] (mlit "split")
/- HOL4: ListProg_env_55 = write «split» splitp_v ListProg_env_54 -/
def ListProg_env_55 : sem_env v :=
  write (mlit "split") splitp_v ListProg_env_54
/- HOL4: lupdate_v =
  Recclosure
    (merge_env ListProg_env_55
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))
    [(«update»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)])
                  (Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v1»)])
                  (Con (SOME (Short «::»))
                     [Var (Short «v2»);
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «update»); Var (Short «v3»)];
                            App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)]]; Var (Short «v1»)]]))])))] «update» -/
def lupdate_v : v :=
  Recclosure (merge_env ListProg_env_55 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) [((mlit "update"),(mlit "v3"), ast.Fun (mlit "v4") (ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "update")), ast.Var (Short (mlit "v3"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v1"))]]))])))] (mlit "update")
/- HOL4: ListProg_env_56 = write «update» lupdate_v ListProg_env_55 -/
def ListProg_env_56 : sem_env v :=
  write (mlit "update") lupdate_v ListProg_env_55
/- HOL4: list_compare_v_0 =
  Recclosure
    (merge_env ListProg_env_56
       (merge_env ListProg_env_40
          (merge_env ListProg_env_39
             (merge_env ListProg_env_33
                (merge_env ListProg_env_32
                   (merge_env ListProg_env_30
                      (merge_env ListProg_env_29
                         (merge_env ListProg_env_24
                            (merge_env ListProg_env_23
                               (merge_env ListProg_env_5
                                  (merge_env ListProg_env_1
                                     (merge_env ListProg_env_0
                                        (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))
    [(«compare»,«v7»,
      Fun «v8»
        (Fun «v9»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «v9»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Equal»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «Less»)) [])]);
               (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v9»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Greater»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                    Mat (App Opapp [App Opapp [Var (Short «v7»); Var (Short «v6»)]; Var (Short «v4»)])
                      [(Pcon (SOME (Short «Less»)) [],Con (SOME (Short «Less»)) []);
                       (Pcon (SOME (Short «Equal»)) [],
                        App Opapp
                          [App Opapp [App Opapp [Var (Short «compare»); Var (Short «v7»)]; Var (Short «v5»)];
                           Var (Short «v3»)]); (Pcon (SOME (Short «Greater»)) [],Con (SOME (Short «Greater»)) [])])])])))]
    «compare» -/
def list_compare_v_0 : v :=
  Recclosure (merge_env ListProg_env_56 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))) [((mlit "compare"),(mlit "v7"), ast.Fun (mlit "v8") (ast.Fun (mlit "v9") (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "Equal"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Con (some (Short (mlit "Less"))) [])]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "Greater"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "Less"))) [],ast.Con (some (Short (mlit "Less"))) []), (ast.Pcon (some (Short (mlit "Equal"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "compare")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v3"))]), (ast.Pcon (some (Short (mlit "Greater"))) [],ast.Con (some (Short (mlit "Greater"))) [])])])])))] (mlit "compare")
/- HOL4: ListProg_env_57 = write «compare» list_compare_v_0 ListProg_env_56 -/
def ListProg_env_57 : sem_env v :=
  write (mlit "compare") list_compare_v_0 ListProg_env_56
/- HOL4: sort2_tail_v =
  Closure
    (merge_env empty_env
       (merge_env ListProg_env_57
          (merge_env ListProg_env_40
             (merge_env ListProg_env_39
                (merge_env ListProg_env_33
                   (merge_env ListProg_env_32
                      (merge_env ListProg_env_30
                         (merge_env ListProg_env_29
                            (merge_env ListProg_env_24
                               (merge_env ListProg_env_23
                                  (merge_env ListProg_env_5
                                     (merge_env ListProg_env_1
                                        (merge_env ListProg_env_0
                                           (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))))
    «v2»
    (Fun «v1»
       (Fun «v3»
          (Fun «v4»
             (If
                (App (Arith Not BoolT)
                   [App (Test Equal BoolT)
                      [App Opapp [App Opapp [Var (Short «v1»); Var (Short «v3»)]; Var (Short «v4»)]; Var (Short «v2»)]])
                (Con (SOME (Short «::»))
                   [Var (Short «v3»); Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]])
                (Con (SOME (Short «::»))
                   [Var (Short «v4»); Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]))))) -/
def sort2_tail_v : v :=
  Closure (merge_env empty_env (merge_env ListProg_env_57 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))) (mlit "v2") (ast.Fun (mlit "v1") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.If (ast.App (ast.Arith ast.Not BoolT) [ast.App (ast.Test ast.Equal BoolT) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))]]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v3")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "[]"))) []]]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v3")), ast.Con (some (Short (mlit "[]"))) []]])))))
/- HOL4: ListProg_env_58 = write «sort2_tail» sort2_tail_v empty_env -/
def ListProg_env_58 : sem_env v :=
  write (mlit "sort2_tail") sort2_tail_v empty_env
/- HOL4: sort3_tail_v =
  Closure
    (merge_env ListProg_env_58
       (merge_env ListProg_env_57
          (merge_env ListProg_env_40
             (merge_env ListProg_env_39
                (merge_env ListProg_env_33
                   (merge_env ListProg_env_32
                      (merge_env ListProg_env_30
                         (merge_env ListProg_env_29
                            (merge_env ListProg_env_24
                               (merge_env ListProg_env_23
                                  (merge_env ListProg_env_5
                                     (merge_env ListProg_env_1
                                        (merge_env ListProg_env_0
                                           (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))))
    «v2»
    (Fun «v1»
       (Fun «v3»
          (Fun «v4»
             (Fun «v5»
                (If
                   (App (Arith Not BoolT)
                      [App (Test Equal BoolT)
                         [App Opapp [App Opapp [Var (Short «v1»); Var (Short «v3»)]; Var (Short «v4»)];
                          Var (Short «v2»)]])
                   (If
                      (App (Arith Not BoolT)
                         [App (Test Equal BoolT)
                            [App Opapp [App Opapp [Var (Short «v1»); Var (Short «v4»)]; Var (Short «v5»)];
                             Var (Short «v2»)]])
                      (Con (SOME (Short «::»))
                         [Var (Short «v3»);
                          Con (SOME (Short «::»))
                            [Var (Short «v4»); Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]])
                      (If
                         (App (Arith Not BoolT)
                            [App (Test Equal BoolT)
                               [App Opapp [App Opapp [Var (Short «v1»); Var (Short «v3»)]; Var (Short «v5»)];
                                Var (Short «v2»)]])
                         (Con (SOME (Short «::»))
                            [Var (Short «v3»);
                             Con (SOME (Short «::»))
                               [Var (Short «v5»);
                                Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]])
                         (Con (SOME (Short «::»))
                            [Var (Short «v5»);
                             Con (SOME (Short «::»))
                               [Var (Short «v3»);
                                Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]])))
                   (If
                      (App (Arith Not BoolT)
                         [App (Test Equal BoolT)
                            [App Opapp [App Opapp [Var (Short «v1»); Var (Short «v4»)]; Var (Short «v5»)];
                             Var (Short «v2»)]])
                      (If
                         (App (Arith Not BoolT)
                            [App (Test Equal BoolT)
                               [App Opapp [App Opapp [Var (Short «v1»); Var (Short «v3»)]; Var (Short «v5»)];
                                Var (Short «v2»)]])
                         (Con (SOME (Short «::»))
                            [Var (Short «v4»);
                             Con (SOME (Short «::»))
                               [Var (Short «v3»);
                                Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]])
                         (Con (SOME (Short «::»))
                            [Var (Short «v4»);
                             Con (SOME (Short «::»))
                               [Var (Short «v5»);
                                Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]]))
                      (Con (SOME (Short «::»))
                         [Var (Short «v5»);
                          Con (SOME (Short «::»))
                            [Var (Short «v4»); Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]]))))))) -/
def sort3_tail_v : v :=
  Closure (merge_env ListProg_env_58 (merge_env ListProg_env_57 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))) (mlit "v2") (ast.Fun (mlit "v1") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.Fun (mlit "v5") (ast.If (ast.App (ast.Arith ast.Not BoolT) [ast.App (ast.Test ast.Equal BoolT) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))]]) (ast.If (ast.App (ast.Arith ast.Not BoolT) [ast.App (ast.Test ast.Equal BoolT) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))]]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v3")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Con (some (Short (mlit "[]"))) []]]]) (ast.If (ast.App (ast.Arith ast.Not BoolT) [ast.App (ast.Test ast.Equal BoolT) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))]]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v3")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "[]"))) []]]]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v3")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "[]"))) []]]]))) (ast.If (ast.App (ast.Arith ast.Not BoolT) [ast.App (ast.Test ast.Equal BoolT) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))]]) (ast.If (ast.App (ast.Arith ast.Not BoolT) [ast.App (ast.Test ast.Equal BoolT) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))]]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v3")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Con (some (Short (mlit "[]"))) []]]]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v3")), ast.Con (some (Short (mlit "[]"))) []]]])) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v3")), ast.Con (some (Short (mlit "[]"))) []]]])))))))
/- HOL4: ListProg_env_59 = write «sort3_tail» sort3_tail_v ListProg_env_58 -/
def ListProg_env_59 : sem_env v :=
  write (mlit "sort3_tail") sort3_tail_v ListProg_env_58
/- HOL4: rev_1_v =
  Recclosure
    (merge_env ListProg_env_59
       (merge_env ListProg_env_57
          (merge_env ListProg_env_40
             (merge_env ListProg_env_39
                (merge_env ListProg_env_33
                   (merge_env ListProg_env_32
                      (merge_env ListProg_env_30
                         (merge_env ListProg_env_29
                            (merge_env ListProg_env_24
                               (merge_env ListProg_env_23
                                  (merge_env ListProg_env_5
                                     (merge_env ListProg_env_1
                                        (merge_env ListProg_env_0
                                           (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))))
    [(«rev_1»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «rev_1»); Var (Short «v1»)];
                Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v3»)]])]))] «rev_1» -/
def rev_1_v : v :=
  Recclosure (merge_env ListProg_env_59 (merge_env ListProg_env_57 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))) [((mlit "rev_1"),(mlit "v4"), ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v3"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "rev_1")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]])]))] (mlit "rev_1")
/- HOL4: ListProg_env_60 = write «rev_1» rev_1_v ListProg_env_59 -/
def ListProg_env_60 : sem_env v :=
  write (mlit "rev_1") rev_1_v ListProg_env_59
/- HOL4: merge_tail_v =
  Recclosure
    (merge_env ListProg_env_60
       (merge_env ListProg_env_57
          (merge_env ListProg_env_40
             (merge_env ListProg_env_39
                (merge_env ListProg_env_33
                   (merge_env ListProg_env_32
                      (merge_env ListProg_env_30
                         (merge_env ListProg_env_29
                            (merge_env ListProg_env_24
                               (merge_env ListProg_env_23
                                  (merge_env ListProg_env_5
                                     (merge_env ListProg_env_1
                                        (merge_env ListProg_env_0
                                           (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))))
    [(«merge_tail»,«v9»,
      Fun «v10»
        (Fun «v11»
           (Fun «v7»
              (Fun «v8»
                 (Mat (Var (Short «v11»))
                    [(Pcon (SOME (Short «[]»)) [],
                      Mat (Var (Short «v7»))
                        [(Pcon (SOME (Short «[]»)) [],Var (Short «v8»));
                         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                          App Opapp
                            [App Opapp
                               [Var (Short «rev_1»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]];
                             Var (Short «v8»)])]);
                     (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                      Mat (Var (Short «v7»))
                        [(Pcon (SOME (Short «[]»)) [],
                          App Opapp
                            [App Opapp
                               [Var (Short «rev_1»); Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v5»)]];
                             Var (Short «v8»)]);
                         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                          If
                            (App (Arith Not BoolT)
                               [App (Test Equal BoolT)
                                  [App Opapp [App Opapp [Var (Short «v10»); Var (Short «v6»)]; Var (Short «v4»)];
                                   Var (Short «v9»)]])
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «merge_tail»); Var (Short «v9»)]; Var (Short «v10»)];
                                      Var (Short «v5»)]; Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]];
                                Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v8»)]])
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «merge_tail»); Var (Short «v9»)]; Var (Short «v10»)];
                                      Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v5»)]]; Var (Short «v3»)];
                                Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v8»)]]))])])))))] «merge_tail» -/
def merge_tail_v : v :=
  Recclosure (merge_env ListProg_env_60 (merge_env ListProg_env_57 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))) [((mlit "merge_tail"),(mlit "v9"), ast.Fun (mlit "v10") (ast.Fun (mlit "v11") (ast.Fun (mlit "v7") (ast.Fun (mlit "v8") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v8"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "rev_1")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v8"))])]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "rev_1")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5"))]], ast.Var (Short (mlit "v8"))]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.If (ast.App (ast.Arith ast.Not BoolT) [ast.App (ast.Test ast.Equal BoolT) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v9"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "merge_tail")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v5"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v8"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "merge_tail")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v10"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5"))]], ast.Var (Short (mlit "v3"))], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v8"))]]))])])))))] (mlit "merge_tail")
/- HOL4: ListProg_env_61 = write «merge_tail» merge_tail_v ListProg_env_60 -/
def ListProg_env_61 : sem_env v :=
  write (mlit "merge_tail") merge_tail_v ListProg_env_60
/- HOL4: div2_v =
  Closure
    (merge_env ListProg_env_61
       (merge_env ListProg_env_57
          (merge_env ListProg_env_40
             (merge_env ListProg_env_39
                (merge_env ListProg_env_33
                   (merge_env ListProg_env_32
                      (merge_env ListProg_env_30
                         (merge_env ListProg_env_29
                            (merge_env ListProg_env_24
                               (merge_env ListProg_env_23
                                  (merge_env ListProg_env_5
                                     (merge_env ListProg_env_1
                                        (merge_env ListProg_env_0
                                           (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))))
    «v1» (App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 2)]) -/
def div2_v : v :=
  Closure (merge_env ListProg_env_61 (merge_env ListProg_env_57 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))) (mlit "v1") (ast.App (ast.Arith (ast.Div RoundDown) IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 2)])
/- HOL4: ListProg_env_62 = write «div2» div2_v ListProg_env_61 -/
def ListProg_env_62 : sem_env v :=
  write (mlit "div2") div2_v ListProg_env_61
/- HOL4: drop_1_v =
  Recclosure
    (merge_env ListProg_env_62
       (merge_env ListProg_env_57
          (merge_env ListProg_env_40
             (merge_env ListProg_env_39
                (merge_env ListProg_env_33
                   (merge_env ListProg_env_32
                      (merge_env ListProg_env_30
                         (merge_env ListProg_env_29
                            (merge_env ListProg_env_24
                               (merge_env ListProg_env_23
                                  (merge_env ListProg_env_5
                                     (merge_env ListProg_env_1
                                        (merge_env ListProg_env_0
                                           (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))))
    [(«drop_1»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
               (Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)])
               (App Opapp
                  [App Opapp [Var (Short «drop_1»); App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                   Var (Short «v1»)]))]))] «drop_1» -/
def drop_1_v : v :=
  Recclosure (merge_env ListProg_env_62 (merge_env ListProg_env_57 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))) [((mlit "drop_1"),(mlit "v3"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "drop_1")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v1"))]))]))] (mlit "drop_1")
/- HOL4: ListProg_env_63 = write «drop_1» drop_1_v ListProg_env_62 -/
def ListProg_env_63 : sem_env v :=
  write (mlit "drop_1") drop_1_v ListProg_env_62
/- HOL4: mergesortn_tail_v =
  Recclosure
    (merge_env ListProg_env_63
       (merge_env ListProg_env_57
          (merge_env ListProg_env_40
             (merge_env ListProg_env_39
                (merge_env ListProg_env_33
                   (merge_env ListProg_env_32
                      (merge_env ListProg_env_30
                         (merge_env ListProg_env_29
                            (merge_env ListProg_env_24
                               (merge_env ListProg_env_23
                                  (merge_env ListProg_env_5
                                     (merge_env ListProg_env_1
                                        (merge_env ListProg_env_0
                                           (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))))
    [(«mergesortn_tail»,«v27»,
      Fun «v28»
        (Fun «v29»
           (Fun «v30»
              (If (App (Test Equal IntT) [Var (Short «v29»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
                 (If (App (Test Equal IntT) [Var (Short «v29»); Lit (IntLit 1)])
                    (Mat (Var (Short «v30»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                         Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []])])
                    (If (App (Test Equal IntT) [Var (Short «v29»); Lit (IntLit 2)])
                       (Mat (Var (Short «v30»))
                          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                           (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                            Mat (Var (Short «v5»))
                              [(Pcon (SOME (Short «[]»)) [],
                                Con (SOME (Short «::»)) [Var (Short «v6»); Con (SOME (Short «[]»)) []]);
                               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                                App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «sort2_tail»); Var (Short «v27»)]; Var (Short «v28»)];
                                      Var (Short «v6»)]; Var (Short «v4»)])])])
                       (If (App (Test Equal IntT) [Var (Short «v29»); Lit (IntLit 3)])
                          (Mat (Var (Short «v30»))
                             [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                              (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                               Mat (Var (Short «v11»))
                                 [(Pcon (SOME (Short «[]»)) [],
                                   Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]);
                                  (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                                   Mat (Var (Short «v9»))
                                     [(Pcon (SOME (Short «[]»)) [],
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «sort2_tail»); Var (Short «v27»)];
                                                Var (Short «v28»)]; Var (Short «v12»)]; Var (Short «v10»)]);
                                      (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «sort3_tail»); Var (Short «v27»)];
                                                   Var (Short «v28»)]; Var (Short «v12»)]; Var (Short «v10»)];
                                          Var (Short «v8»)])])])])
                          (If (App (Test Equal IntT) [Var (Short «v29»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
                             (If (App (Test Equal IntT) [Var (Short «v29»); Lit (IntLit 1)])
                                (Mat (Var (Short «v30»))
                                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                                    (Pcon (SOME (Short «::»)) [Pvar «v14»; Pvar «v13»],
                                     Con (SOME (Short «::»)) [Var (Short «v14»); Con (SOME (Short «[]»)) []])])
                                (If (App (Test Equal IntT) [Var (Short «v29»); Lit (IntLit 2)])
                                   (Mat (Var (Short «v30»))
                                      [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                                       (Pcon (SOME (Short «::»)) [Pvar «v18»; Pvar «v17»],
                                        Mat (Var (Short «v17»))
                                          [(Pcon (SOME (Short «[]»)) [],
                                            Con (SOME (Short «::»)) [Var (Short «v18»); Con (SOME (Short «[]»)) []]);
                                           (Pcon (SOME (Short «::»)) [Pvar «v16»; Pvar «v15»],
                                            App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [App Opapp [Var (Short «sort2_tail»); Var (Short «v27»)];
                                                     Var (Short «v28»)]; Var (Short «v18»)]; Var (Short «v16»)])])])
                                   (If (App (Test Equal IntT) [Var (Short «v29»); Lit (IntLit 3)])
                                      (Mat (Var (Short «v30»))
                                         [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                                          (Pcon (SOME (Short «::»)) [Pvar «v24»; Pvar «v23»],
                                           Mat (Var (Short «v23»))
                                             [(Pcon (SOME (Short «[]»)) [],
                                               Con (SOME (Short «::»)) [Var (Short «v24»); Con (SOME (Short «[]»)) []]);
                                              (Pcon (SOME (Short «::»)) [Pvar «v22»; Pvar «v21»],
                                               Mat (Var (Short «v21»))
                                                 [(Pcon (SOME (Short «[]»)) [],
                                                   App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp [Var (Short «sort2_tail»); Var (Short «v27»)];
                                                            Var (Short «v28»)]; Var (Short «v24»)]; Var (Short «v22»)]);
                                                  (Pcon (SOME (Short «::»)) [Pvar «v20»; Pvar «v19»],
                                                   App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp [Var (Short «sort3_tail»); Var (Short «v27»)];
                                                               Var (Short «v28»)]; Var (Short «v24»)];
                                                         Var (Short «v22»)]; Var (Short «v20»)])])])])
                                      (Let (SOME «v26») (App Opapp [Var (Short «div2»); Var (Short «v29»)])
                                         (Let (SOME «v25») (App (Arith Not BoolT) [Var (Short «v27»)])
                                            (App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp [Var (Short «merge_tail»); Var (Short «v25»)];
                                                         Var (Short «v28»)];
                                                      App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «mergesortn_tail»); Var (Short «v25»)];
                                                               Var (Short «v28»)];
                                                            App Opapp [Var (Short «div2»); Var (Short «v29»)]];
                                                         Var (Short «v30»)]];
                                                   App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp [Var (Short «mergesortn_tail»); Var (Short «v25»)];
                                                            Var (Short «v28»)];
                                                         App (Arith Sub IntT) [Var (Short «v29»); Var (Short «v26»)]];
                                                      App Opapp
                                                        [App Opapp [Var (Short «drop_1»); Var (Short «v26»)];
                                                         Var (Short «v30»)]]]; Con (SOME (Short «[]»)) []]))))))))))))))]
    «mergesortn_tail» -/
def mergesortn_tail_v : v :=
  Recclosure (merge_env ListProg_env_63 (merge_env ListProg_env_57 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))) [((mlit "mergesortn_tail"),(mlit "v27"), ast.Fun (mlit "v28") (ast.Fun (mlit "v29") (ast.Fun (mlit "v30") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v29")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "[]"))) []) (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v29")), ast.Lit (ast.IntLit 1)]) (ast.Mat (ast.Var (Short (mlit "v30"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "[]"))) []])]) (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v29")), ast.Lit (ast.IntLit 2)]) (ast.Mat (ast.Var (Short (mlit "v30"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v6")), ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sort2_tail")), ast.Var (Short (mlit "v27"))], ast.Var (Short (mlit "v28"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v4"))])])]) (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v29")), ast.Lit (ast.IntLit 3)]) (ast.Mat (ast.Var (Short (mlit "v30"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v12")), ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9")], ast.Mat (ast.Var (Short (mlit "v9"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sort2_tail")), ast.Var (Short (mlit "v27"))], ast.Var (Short (mlit "v28"))], ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v10"))]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sort3_tail")), ast.Var (Short (mlit "v27"))], ast.Var (Short (mlit "v28"))], ast.Var (Short (mlit "v12"))], ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v8"))])])])]) (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v29")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "[]"))) []) (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v29")), ast.Lit (ast.IntLit 1)]) (ast.Mat (ast.Var (Short (mlit "v30"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v14"), ast.Pvar (mlit "v13")], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v14")), ast.Con (some (Short (mlit "[]"))) []])]) (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v29")), ast.Lit (ast.IntLit 2)]) (ast.Mat (ast.Var (Short (mlit "v30"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v18"), ast.Pvar (mlit "v17")], ast.Mat (ast.Var (Short (mlit "v17"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v18")), ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v16"), ast.Pvar (mlit "v15")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sort2_tail")), ast.Var (Short (mlit "v27"))], ast.Var (Short (mlit "v28"))], ast.Var (Short (mlit "v18"))], ast.Var (Short (mlit "v16"))])])]) (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v29")), ast.Lit (ast.IntLit 3)]) (ast.Mat (ast.Var (Short (mlit "v30"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v24"), ast.Pvar (mlit "v23")], ast.Mat (ast.Var (Short (mlit "v23"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v24")), ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v22"), ast.Pvar (mlit "v21")], ast.Mat (ast.Var (Short (mlit "v21"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sort2_tail")), ast.Var (Short (mlit "v27"))], ast.Var (Short (mlit "v28"))], ast.Var (Short (mlit "v24"))], ast.Var (Short (mlit "v22"))]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v20"), ast.Pvar (mlit "v19")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sort3_tail")), ast.Var (Short (mlit "v27"))], ast.Var (Short (mlit "v28"))], ast.Var (Short (mlit "v24"))], ast.Var (Short (mlit "v22"))], ast.Var (Short (mlit "v20"))])])])]) (ast.Let (some (mlit "v26")) (ast.App Opapp [ast.Var (Short (mlit "div2")), ast.Var (Short (mlit "v29"))]) (ast.Let (some (mlit "v25")) (ast.App (ast.Arith ast.Not BoolT) [ast.Var (Short (mlit "v27"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "merge_tail")), ast.Var (Short (mlit "v25"))], ast.Var (Short (mlit "v28"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "mergesortn_tail")), ast.Var (Short (mlit "v25"))], ast.Var (Short (mlit "v28"))], ast.App Opapp [ast.Var (Short (mlit "div2")), ast.Var (Short (mlit "v29"))]], ast.Var (Short (mlit "v30"))]], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "mergesortn_tail")), ast.Var (Short (mlit "v25"))], ast.Var (Short (mlit "v28"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v29")), ast.Var (Short (mlit "v26"))]], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "drop_1")), ast.Var (Short (mlit "v26"))], ast.Var (Short (mlit "v30"))]]], ast.Con (some (Short (mlit "[]"))) []]))))))))))))))] (mlit "mergesortn_tail")
/- HOL4: ListProg_env_64 = write «mergesortn_tail» mergesortn_tail_v ListProg_env_63 -/
def ListProg_env_64 : sem_env v :=
  write (mlit "mergesortn_tail") mergesortn_tail_v ListProg_env_63
/- HOL4: mergesort_tail_v =
  Closure
    (merge_env ListProg_env_64
       (merge_env ListProg_env_57
          (merge_env ListProg_env_40
             (merge_env ListProg_env_39
                (merge_env ListProg_env_33
                   (merge_env ListProg_env_32
                      (merge_env ListProg_env_30
                         (merge_env ListProg_env_29
                            (merge_env ListProg_env_24
                               (merge_env ListProg_env_23
                                  (merge_env ListProg_env_5
                                     (merge_env ListProg_env_1
                                        (merge_env ListProg_env_0
                                           (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))))
    «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp
                [App Opapp
                   [Var (Short «mergesortn_tail»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                 Var (Short «v1»)]; App Opapp [Var (Short «length»); Var (Short «v2»)]]; Var (Short «v2»)])) -/
def mergesort_tail_v : v :=
  Closure (merge_env ListProg_env_64 (merge_env ListProg_env_57 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "mergesortn_tail")), ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]], ast.Var (Short (mlit "v1"))], ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "v2"))]], ast.Var (Short (mlit "v2"))]))
/- HOL4: ListProg_env_65 = write «mergesort_tail» mergesort_tail_v ListProg_env_64 -/
def ListProg_env_65 : sem_env v :=
  write (mlit "mergesort_tail") mergesort_tail_v ListProg_env_64
/- HOL4: sort_v =
  Closure
    (merge_env empty_env
       (merge_env ListProg_env_65
          (merge_env ListProg_env_57
             (merge_env ListProg_env_40
                (merge_env ListProg_env_39
                   (merge_env ListProg_env_33
                      (merge_env ListProg_env_32
                         (merge_env ListProg_env_30
                            (merge_env ListProg_env_29
                               (merge_env ListProg_env_24
                                  (merge_env ListProg_env_23
                                     (merge_env ListProg_env_5
                                        (merge_env ListProg_env_1
                                           (merge_env ListProg_env_0
                                              (merge_env ListProg_env (merge_env OptionProg_env_11 init_env))))))))))))))))
    «v1_x_» (App Opapp [Var (Short «mergesort_tail»); Var (Short «v1_x_»)]) -/
def sort_v : v :=
  Closure (merge_env empty_env (merge_env ListProg_env_65 (merge_env ListProg_env_57 (merge_env ListProg_env_40 (merge_env ListProg_env_39 (merge_env ListProg_env_33 (merge_env ListProg_env_32 (merge_env ListProg_env_30 (merge_env ListProg_env_29 (merge_env ListProg_env_24 (merge_env ListProg_env_23 (merge_env ListProg_env_5 (merge_env ListProg_env_1 (merge_env ListProg_env_0 (merge_env ListProg_env (merge_env OptionProg_env_11 init_env)))))))))))))))) (mlit "v1_x_") (ast.App Opapp [ast.Var (Short (mlit "mergesort_tail")), ast.Var (Short (mlit "v1_x_"))])
/- HOL4: ListProg_env_66 = write «sort» sort_v empty_env -/
def ListProg_env_66 : sem_env v :=
  write (mlit "sort") sort_v empty_env
/- HOL4: ListProg_env_67 = merge_env ListProg_env_66 ListProg_env_57 -/
def ListProg_env_67 : sem_env v :=
  merge_env ListProg_env_66 ListProg_env_57
/- HOL4: ListProg_env_68 = merge_env ListProg_env_67 ListProg_env_39 -/
def ListProg_env_68 : sem_env v :=
  merge_env ListProg_env_67 ListProg_env_39
/- HOL4: ListProg_env_69 = merge_env ListProg_env_68 ListProg_env_32 -/
def ListProg_env_69 : sem_env v :=
  merge_env ListProg_env_68 ListProg_env_32
/- HOL4: ListProg_env_70 = merge_env ListProg_env_69 ListProg_env_29 -/
def ListProg_env_70 : sem_env v :=
  merge_env ListProg_env_69 ListProg_env_29
/- HOL4: ListProg_env_71 = merge_env ListProg_env_70 ListProg_env_23 -/
def ListProg_env_71 : sem_env v :=
  merge_env ListProg_env_70 ListProg_env_23
/- HOL4: ListProg_env_72 = merge_env ListProg_env_71 ListProg_env_1 -/
def ListProg_env_72 : sem_env v :=
  merge_env ListProg_env_71 ListProg_env_1
/- HOL4: ListProg_env_73 = merge_env ListProg_env_72 ListProg_env -/
def ListProg_env_73 : sem_env v :=
  merge_env ListProg_env_72 ListProg_env
/- HOL4: ListProg_env_74 = write_mod «List» ListProg_env_73 OptionProg_env_11 -/
def ListProg_env_74 : sem_env v :=
  write_mod (mlit "List") ListProg_env_73 OptionProg_env_11
/- HOL4: alookup_v =
  Recclosure (merge_env empty_env (merge_env ListProg_env_74 init_env))
    [(«lookup»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v4»))
               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                 If (App Equality [Var (Short «v2»); Var (Short «v6»)]) (Con (SOME (Short «Some»)) [Var (Short «v1»)])
                   (App Opapp [App Opapp [Var (Short «lookup»); Var (Short «v3»)]; Var (Short «v6»)]))])]))] «lookup» -/
def alookup_v : v :=
  Recclosure (merge_env empty_env (merge_env ListProg_env_74 init_env)) [((mlit "lookup"),(mlit "v5"), ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App Equality [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v6"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "lookup")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v6"))]))])]))] (mlit "lookup")
/- HOL4: ListProg_env_75 = write «lookup» alookup_v empty_env -/
def ListProg_env_75 : sem_env v :=
  write (mlit "lookup") alookup_v empty_env
/- HOL4: aupdate_v =
  Closure (merge_env ListProg_env_75 (merge_env ListProg_env_74 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «::»)) [Con NONE [Var (Short «v2»); Var (Short «v1»)]; Var (Short «v3»)])])) -/
def aupdate_v : v :=
  Closure (merge_env ListProg_env_75 (merge_env ListProg_env_74 init_env)) (mlit "v3") (ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.Con none [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v3"))])]))
/- HOL4: ListProg_env_76 = write «update» aupdate_v ListProg_env_75 -/
def ListProg_env_76 : sem_env v :=
  write (mlit "update") aupdate_v ListProg_env_75
/- HOL4: aevery_aux_v =
  Recclosure (merge_env ListProg_env_76 (merge_env ListProg_env_74 init_env))
    [(«every»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v4»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    If (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v2»)]; Var (Short «v5»)])
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «every»); Var (Short «v5»)]; Var (Short «v6»)];
                          Var (Short «v3»)])
                      (Log Andalso (App Opapp [Var (Short «v6»); Con NONE [Var (Short «v2»); Var (Short «v1»)]])
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [Var (Short «every»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v5»)]];
                                Var (Short «v6»)]; Var (Short «v3»)])))])])))] «every» -/
def aevery_aux_v : v :=
  Recclosure (merge_env ListProg_env_76 (merge_env ListProg_env_74 init_env)) [((mlit "every"),(mlit "v5"), ast.Fun (mlit "v6") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "member"))), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v5"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "every")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v3"))]) (ast.Log Andalso (ast.App Opapp [ast.Var (Short (mlit "v6")), ast.Con none [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "every")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v5"))]], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v3"))])))])])))] (mlit "every")
/- HOL4: ListProg_env_77 = write «every» aevery_aux_v ListProg_env_76 -/
def ListProg_env_77 : sem_env v :=
  write (mlit "every") aevery_aux_v ListProg_env_76
/- HOL4: aevery_v =
  Closure (merge_env ListProg_env_77 (merge_env ListProg_env_74 init_env)) «v1_x_»
    (App Opapp [App Opapp [Var (Short «every»); Con (SOME (Short «[]»)) []]; Var (Short «v1_x_»)]) -/
def aevery_v : v :=
  Closure (merge_env ListProg_env_77 (merge_env ListProg_env_74 init_env)) (mlit "v1_x_") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "every")), ast.Con (some (Short (mlit "[]"))) []], ast.Var (Short (mlit "v1_x_"))])
/- HOL4: ListProg_env_78 = write «every» aevery_v ListProg_env_77 -/
def ListProg_env_78 : sem_env v :=
  write (mlit "every") aevery_v ListProg_env_77
/- HOL4: amap_v =
  Recclosure (merge_env ListProg_env_78 (merge_env ListProg_env_74 init_env))
    [(«map»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v4»))
               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                 Con (SOME (Short «::»))
                   [Con NONE [Var (Short «v2»); App Opapp [Var (Short «v5»); Var (Short «v1»)]];
                    App Opapp [App Opapp [Var (Short «map»); Var (Short «v5»)]; Var (Short «v3»)]])])]))] «map» -/
def amap_v : v :=
  Recclosure (merge_env ListProg_env_78 (merge_env ListProg_env_74 init_env)) [((mlit "map"),(mlit "v5"), ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v6"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "::"))) [ast.Con none [ast.Var (Short (mlit "v2")), ast.App Opapp [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v1"))]], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "map")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v3"))]])])]))] (mlit "map")
/- HOL4: ListProg_env_79 = write «map» amap_v ListProg_env_78 -/
def ListProg_env_79 : sem_env v :=
  write (mlit "map") amap_v ListProg_env_78
/- HOL4: adel_v =
  Recclosure (merge_env ListProg_env_79 (merge_env ListProg_env_74 init_env))
    [(«delete»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v4»))
               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                 If (App Equality [Var (Short «v2»); Var (Short «v6»)])
                   (App Opapp [App Opapp [Var (Short «delete»); Var (Short «v3»)]; Var (Short «v6»)])
                   (Con (SOME (Short «::»))
                      [Con NONE [Var (Short «v2»); Var (Short «v1»)];
                       App Opapp [App Opapp [Var (Short «delete»); Var (Short «v3»)]; Var (Short «v6»)]]))])]))]
    «delete» -/
def adel_v : v :=
  Recclosure (merge_env ListProg_env_79 (merge_env ListProg_env_74 init_env)) [((mlit "delete"),(mlit "v5"), ast.Fun (mlit "v6") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.If (ast.App Equality [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v6"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "delete")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v6"))]) (ast.Con (some (Short (mlit "::"))) [ast.Con none [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "delete")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v6"))]]))])]))] (mlit "delete")
/- HOL4: ListProg_env_80 = write «delete» adel_v ListProg_env_79 -/
def ListProg_env_80 : sem_env v :=
  write (mlit "delete") adel_v ListProg_env_79
/- HOL4: ListProg_env_81 = write_mod «Alist» ListProg_env_80 ListProg_env_74 -/
def ListProg_env_81 : sem_env v :=
  write_mod (mlit "Alist") ListProg_env_80 ListProg_env_74

private structure TemporaryCode where
  temp_tl_code : ast.exp
  temp_tabulate_1_code : ast.exp
  temp_sort_code : ast.exp
  temp_sort3_tail_code : ast.exp
  temp_sort2_tail_code : ast.exp
  temp_reverse_code : ast.exp
  temp_partition_code : ast.exp
  temp_pad_right_code : ast.exp
  temp_pad_left_code : ast.exp
  temp_null_code : ast.exp
  temp_mergesort_tail_code : ast.exp
  temp_mapi_1_code : ast.exp
  temp_map_rev_code : ast.exp
  temp_list_append_code : ast.exp
  temp_length_code : ast.exp
  temp_hd_code : ast.exp
  temp_getitem_code : ast.exp
  temp_genlist_code : ast.exp
  temp_foldli_code : ast.exp
  temp_flat_rev_code : ast.exp
  temp_filter_rev_code : ast.exp
  temp_div2_code : ast.exp
  temp_aupdate_code : ast.exp
  temp_aevery_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: ListProg$@temp____tl_code____ : exp -/
def temp_tl_code : ast.exp := temporaryCode.temp_tl_code
/- HOL4: ListProg$@temp____tabulate_1_code____ : exp -/
def temp_tabulate_1_code : ast.exp := temporaryCode.temp_tabulate_1_code
/- HOL4: ListProg$@temp____sort_code____ : exp -/
def temp_sort_code : ast.exp := temporaryCode.temp_sort_code
/- HOL4: ListProg$@temp____sort3_tail_code____ : exp -/
def temp_sort3_tail_code : ast.exp := temporaryCode.temp_sort3_tail_code
/- HOL4: ListProg$@temp____sort2_tail_code____ : exp -/
def temp_sort2_tail_code : ast.exp := temporaryCode.temp_sort2_tail_code
/- HOL4: ListProg$@temp____reverse_code____ : exp -/
def temp_reverse_code : ast.exp := temporaryCode.temp_reverse_code
/- HOL4: ListProg$@temp____partition_code____ : exp -/
def temp_partition_code : ast.exp := temporaryCode.temp_partition_code
/- HOL4: ListProg$@temp____pad_right_code____ : exp -/
def temp_pad_right_code : ast.exp := temporaryCode.temp_pad_right_code
/- HOL4: ListProg$@temp____pad_left_code____ : exp -/
def temp_pad_left_code : ast.exp := temporaryCode.temp_pad_left_code
/- HOL4: ListProg$@temp____null_code____ : exp -/
def temp_null_code : ast.exp := temporaryCode.temp_null_code
/- HOL4: ListProg$@temp____mergesort_tail_code____ : exp -/
def temp_mergesort_tail_code : ast.exp := temporaryCode.temp_mergesort_tail_code
/- HOL4: ListProg$@temp____mapi_1_code____ : exp -/
def temp_mapi_1_code : ast.exp := temporaryCode.temp_mapi_1_code
/- HOL4: ListProg$@temp____map_rev_code____ : exp -/
def temp_map_rev_code : ast.exp := temporaryCode.temp_map_rev_code
/- HOL4: ListProg$@temp____list_append_code____ : exp -/
def temp_list_append_code : ast.exp := temporaryCode.temp_list_append_code
/- HOL4: ListProg$@temp____length_code____ : exp -/
def temp_length_code : ast.exp := temporaryCode.temp_length_code
/- HOL4: ListProg$@temp____hd_code____ : exp -/
def temp_hd_code : ast.exp := temporaryCode.temp_hd_code
/- HOL4: ListProg$@temp____getitem_code____ : exp -/
def temp_getitem_code : ast.exp := temporaryCode.temp_getitem_code
/- HOL4: ListProg$@temp____genlist_code____ : exp -/
def temp_genlist_code : ast.exp := temporaryCode.temp_genlist_code
/- HOL4: ListProg$@temp____foldli_code____ : exp -/
def temp_foldli_code : ast.exp := temporaryCode.temp_foldli_code
/- HOL4: ListProg$@temp____flat_rev_code____ : exp -/
def temp_flat_rev_code : ast.exp := temporaryCode.temp_flat_rev_code
/- HOL4: ListProg$@temp____filter_rev_code____ : exp -/
def temp_filter_rev_code : ast.exp := temporaryCode.temp_filter_rev_code
/- HOL4: ListProg$@temp____div2_code____ : exp -/
def temp_div2_code : ast.exp := temporaryCode.temp_div2_code
/- HOL4: ListProg$@temp____aupdate_code____ : exp -/
def temp_aupdate_code : ast.exp := temporaryCode.temp_aupdate_code
/- HOL4: ListProg$@temp____aevery_code____ : exp -/
def temp_aevery_code : ast.exp := temporaryCode.temp_aevery_code


open cfApp cfHeapsBase set_sep

/- HOL4: (LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a) $++ list_append_v -/
theorem append_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) APPEND list_append_v := by
  unfold list_append_v
  generalize merge_env _ _ = env
  intro xs xv hx rs po
  let e := {env with v := nsBind (mlit "v1") xv env.v}
  let body := ast.App ListAppend [ast.Var (Short (mlit "v1")),ast.Var (Short (mlit "v2"))]
  refine ⟨e,ast.Fun (mlit "v2") body,[],po,Closure e (mlit "v2") body,rfl,?_,?_⟩
  · rw [List.append_nil]
    exact ⟨rfl,0,0,by simp [evaluate.evaluate]⟩
  intro ys yv hy rs' po'
  let f := {e with v := nsBind (mlit "v2") yv e.v}
  have ex : Eval f (ast.Var (Short (mlit "v1"))) (LIST_TYPE a xs) := by
    apply Eval_Var_general _ _ xv hx
    rw [(namespaceProps.nsLookup_nsBind (α := Unit) (β := Unit) (γ := Unit)).2 _ _ _ _
      (by intro h; cases h)]
    exact (namespaceProps.nsLookup_nsBind (δ := Unit) (ε := Unit) (ζ := Unit)).1 _ _ _
  have ey : Eval f (ast.Var (Short (mlit "v2"))) (LIST_TYPE a ys) :=
    Eval_Var_general _ _ yv hy _ ((namespaceProps.nsLookup_nsBind (δ := Unit) (ε := Unit) (ζ := Unit)).1 _ _ _)
  obtain ⟨u,m,q,he,hz⟩ := Eval_ListAppend _ _ _ _ _ _ ex ey rs' po'
  exact ⟨f,body,m,q,u,rfl,he,hz⟩

/- HOL4: mllist$nth l 0 = HD l ∧
  mllist$nth l (SUC n) = mllist$nth (TL l) n -/
theorem nth_thm [Nonempty α] (l : List α) (n : Nat) :
    mllist.nth l 0 = HD l ∧ mllist.nth l (n + 1) = mllist.nth (TL l) n := by
  exact ⟨rfl, rfl⟩

/- HOL4: MAP f xs =
    case xs of
    | [] => []
    | (y::ys) => let z = f y in z :: MAP f ys -/
theorem MAP_let (f : α → β) (xs : List α) :
    MAP f xs = match xs with
      | [] => []
      | y :: ys => let z := f y
                   z :: MAP f ys := by
  cases xs <;> rfl

/- HOL4: ∀P. (∀f xs. (∀y ys z. xs = y::ys ∧ z = f y ⇒ P f ys) ⇒ P f xs) ⇒
       ∀f xs. P f xs -/
theorem MAP_ind : ∀ P : (α → β) → List α → Prop,
    (∀ f xs, (∀ y ys z, xs = y :: ys ∧ z = f y → P f ys) → P f xs) →
    ∀ f xs, P f xs := by
  intro P step f xs
  induction xs with
  | nil => exact step f [] (by simp)
  | cons x xs ih =>
    apply step
    rintro y ys z ⟨h, _⟩
    cases h
    exact ih

/- HOL4: ∀f fv A heap_inv n m nv mv acc accv ls.
    NUM n nv /\ NUM m mv /\ LIST_TYPE A acc accv /\
    ls = REVERSE acc ++ GENLIST (f o FUNPOW SUC n) (m - n) /\
    (!i iv. NUM i iv /\ n <= i /\ i < m ==>
            app p fv [iv] heap_inv (POSTv v. &(A (f i) v) * heap_inv))
    ==>
    app (p:'ffi ffi_proj) ^(fetch_v "tabulate" st) [nv;mv;fv;accv] heap_inv
      (POSTv lv. &LIST_TYPE A ls lv * heap_inv) -/
end ListProg

namespace Aux.M6PartD
open HOL mlstring ast «namespace» semanticPrimitives cfApp cfHeapsBase set_sep cfStore ListProg
open ml_translator hiding Eq And
variable {α φ : Type}
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem reverseAcc (p : ffi_proj φ) (A : α → v → Prop) (H : hprop)
    (xs ys : List α) (x y : v) (hx : LIST_TYPE A xs x) (hy : LIST_TYPE A ys y) :
    app p rev_v [x,y] H (POSTv fun z => STAR (set_sep.cond (LIST_TYPE A (xs.reverse ++ ys) z)) H) := by
  induction xs generalizing x ys y with
  | nil =>
    obtain rfl : x = nilVal := hx
    unfold rev_v
    apply recArg
    apply lastArg
    refine matchNil rfl rfl rfl ?_
    exact resultVal (x := y) rfl fun _ hi => pureStar hy hi
  | cons a xs ih =>
    obtain ⟨u,w,rfl,hu,hw⟩ := hx
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    unfold rev_v
    apply recArg
    apply lastArg
    refine matchCons (x := u) (y := w) rfl rfl rfl (by intro h; cases h) ?_
    refine callPair (ih (a::ys) w (consVal u y) hw ⟨u,y,rfl,hu,hy⟩) rfl ?_
    exact evalCon (vs := [u,y]) (st := consTag) rfl rfl

theorem runReverse (p : ffi_proj φ) (A : α → v → Prop) (H : hprop)
    (xs : List α) (x : v) (hx : LIST_TYPE A xs x) :
    app p reverse_v [x] H (POSTv fun z => STAR (set_sep.cond (LIST_TYPE A xs.reverse z)) H) := by
  have h := reverseAcc p A H xs [] x nilVal hx rfl
  rw [List.append_nil] at h
  unfold reverse_v
  apply lastArg
  refine callPair h rfl ?_
  exact evalCon (vs := []) (st := nilTag) rfl rfl

end Aux.M6PartD

namespace ListProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open OptionProg RuntimeProg std_prelude cfDiv cfApp cfHeapsBase set_sep Aux.M6PartD
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

theorem tabulate_aux_inv_spec (p : ffi_proj φ) :
    ∀ (f : Nat → α) fv (A : α → v → Prop) heap_inv n m nv mv acc accv ls,
      NUM n nv ∧ NUM m mv ∧ LIST_TYPE A acc accv ∧
      ls = REVERSE acc ++ GENLIST (f ∘ FUNPOW Nat.succ n) (m - n) ∧
      (∀ i iv, NUM i iv ∧ n ≤ i ∧ i < m →
        app p fv [iv] heap_inv (POSTv fun u => STAR (set_sep.cond (A (f i) u)) heap_inv)) →
      app p tabulate_aux_v [nv, mv, fv, accv] heap_inv
        (POSTv fun lv => STAR (set_sep.cond (LIST_TYPE A ls lv)) heap_inv) := by
  rintro f fv A H n m nv mv acc accv _ ⟨hn,hm,ha,rfl,hf⟩
  obtain rfl : nv = NUM_v n := hn
  obtain rfl : mv = NUM_v m := hm
  generalize hd : m - n = d
  induction d using Nat.strongRecOn generalizing acc accv n with
  | ind d ih =>
    unfold tabulate_aux_v
    apply recArg
    apply moreArg
    apply moreArg
    apply lastArg
    refine stepLet (R := fun z => z = Boolv (m ≤ n)) (J := H) ?_ ?_
    · refine primVal (vs := [NUM_v n, NUM_v m]) rfl (by simp) ?_
      intro s
      delta do_app
      simp [NUM_v,do_test,dest_Litv,int_cmp]
    rintro _ rfl
    refine branch (P := m ≤ n) rfl ?_ ?_
    · intro h
      rw [show d = 0 by omega, GENLIST, List.append_nil]
      exact call1 (runReverse p A H acc accv ha) rfl
    intro h
    refine stepLet (J := H) (R := A (f n))
      (call1 (hf n (NUM_v n) ⟨rfl,Nat.le_refl _,by omega⟩) rfl) ?_
    intro z hz
    refine stepLet (J := H) (R := fun u => u = NUM_v (n+1)) ?_ ?_
    · refine primVal (vs := [NUM_v n, NUM_v 1]) rfl (by simp) ?_
      intro s
      delta do_app
      simp [NUM_v,do_arith,EVERY,check_type,the_Litv_IntLit,dest_Litv]
    rintro _ rfl
    refine conLet (vs := [z,accv]) (st := consTag) rfl rfl ?_
    have recCall := ih (m-(n+1)) (by omega) (n+1) (f n::acc) (consVal z accv)
      ⟨z,accv,rfl,hz,ha⟩ (fun i v hv => hf i v ⟨hv.1,by omega,hv.2.2⟩) rfl
    rw [show d = m-(n+1)+1 by omega,genShift]
    simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append] at recCall
    exact call4 recCall rfl

/- HOL4: !f fv A heap_inv n nv ls.
    NUM n nv /\ ls = GENLIST f n /\
    (!i iv. NUM i iv /\ i < n ==> app p fv [iv] heap_inv (POSTv v. &(A (f i) v) * heap_inv))
    ==>
    app (p:'ffi ffi_proj) ^(fetch_v "tabulate" st) [nv; fv] heap_inv (POSTv lv. &LIST_TYPE A ls lv * heap_inv) -/
theorem tabulate_inv_spec (p : ffi_proj φ) :
    ∀ (f : Nat → α) fv (A : α → v → Prop) heap_inv n nv ls,
      NUM n nv ∧ ls = GENLIST f n ∧
      (∀ i iv, NUM i iv ∧ i < n →
        app p fv [iv] heap_inv (POSTv fun u => STAR (set_sep.cond (A (f i) u)) heap_inv)) →
      app p tabulate_1_v [nv, fv] heap_inv
        (POSTv fun lv => STAR (set_sep.cond (LIST_TYPE A ls lv)) heap_inv) := by
  rintro f fv A H n nv _ ⟨hn,rfl,hf⟩
  unfold tabulate_1_v
  apply moreArg
  apply lastArg
  refine conLet (st := TypeStamp (mlit "[]") 1 0) (vs := []) rfl rfl ?_
  refine call4 (tabulate_aux_inv_spec p f fv A H 0 n (NUM_v 0) nv []
    (Conv (some (TypeStamp (mlit "[]") 1 0)) []) _ ⟨rfl,hn,rfl,?_,?_⟩) ?_
  · simp [REVERSE,show f ∘ FUNPOW Nat.succ 0 = f from rfl]
  · exact fun i u h => hf i u ⟨h.1,h.2.2⟩
  · rfl

/- HOL4: ∀P. (∀v. (∀x4 x3 x2 x1. v = (x4::x3,x2::x1) ⇒ P (x3,x1)) ⇒ P v) ⇒ ∀v. P v -/
theorem ZIP_ind : ∀ P : List α × List β → Prop,
    (∀ u, (∀ x4 x3 x2 x1, u = (x4 :: x3, x2 :: x1) → P (x3, x1)) → P u) → ∀ u, P u := by
  rintro P step ⟨xs, ys⟩
  induction xs generalizing ys with
  | nil => exact step _ (by simp)
  | cons x xs ih =>
    apply step
    intro a as b bs h
    cases h
    exact ih bs

/- HOL4: ZIP x =
    case x of
    | (x::xs,y::ys) => (x,y) :: ZIP (xs,ys)
    | _ => [] -/
theorem ZIP_eq (x : List α × List β) :
    ZIP x = match x with
      | (a :: xs, b :: ys) => (a, b) :: ZIP (xs, ys)
      | _ => [] := by
  rcases x with ⟨xs, ys⟩
  cases xs <;> cases ys <;> simp [ZIP]

/- HOL4: !xs.
    UNZIP xs =
      case xs of
        [] => ([], [])
      | (y,z)::xs =>
          let (ys,zs) = UNZIP xs in
            (y::ys, z::zs) -/
theorem UNZIP_eq : ∀ xs : List (α × β),
    UNZIP xs = match xs with
      | [] => ([], [])
      | (y, z) :: ys =>
        let (us, vs) := UNZIP ys
        (y :: us, z :: vs) := by
  intro xs
  cases xs <;> rfl

/- HOL4: ∀P. (∀v. (∀x4 x3. v = x4::x3 ⇒ ∀x2 x1. x4 = (x2,x1) ⇒ P x3) ⇒ P v) ⇒ ∀v. P v -/
theorem UNZIP_ind : ∀ P : List (α × β) → Prop,
    (∀ u, (∀ x4 x3, u = x4 :: x3 → ∀ x2 x1, x4 = (x2, x1) → P x3) → P u) → ∀ u, P u := by
  intro P step xs
  induction xs with
  | nil => exact step _ (by simp)
  | cons x xs ih =>
    apply step
    intro a as h b c _
    cases h
    exact ih

/- HOL4: SPLITP P [] = ([],[]) ∧
  SPLITP P (x::l) =
  if P x then ([],x::l) else
    let (l',l'') = SPLITP P l in
      (x::l',l'') -/
theorem SPLITP_alt (P : α → Prop) (x : α) (l : List α) :
    SPLITP P [] = ([], []) ∧ SPLITP P (x :: l) =
      if P x then ([], x :: l) else
        let (l', l'') := SPLITP P l
        (x :: l', l'') := by
  exact ⟨rfl, rfl⟩

/- HOL4: ∀P. (∀e n. P e n []) ∧ (∀e n x xs. (∀e n. P e n xs) ⇒ P e n (x::xs)) ⇒ ∀e n xs. P e n xs -/
theorem LUPDATE_ind : ∀ P : α → β → List γ → Prop,
    (∀ e n, P e n []) ∧ (∀ e n x xs, (∀ e' n', P e' n' xs) → P e n (x :: xs)) →
    ∀ e n xs, P e n xs := by
  rintro P ⟨base, step⟩ e n xs
  induction xs generalizing e n with
  | nil => exact base e n
  | cons x xs ih => exact step e n x xs ih

/- HOL4: LUPDATE e n xs =
    case xs of
    | [] => []
    | y::ys => if n = 0 then e :: ys else y :: LUPDATE e (n-1) ys -/
theorem LUPDATE_eq (e : α) (n : Nat) (xs : List α) :
    LUPDATE e n xs = match xs with
      | [] => []
      | y :: ys => if n = 0 then e :: ys else y :: LUPDATE e (n - 1) ys := by
  cases xs <;> cases n <;> rfl

/- HOL4: mergesortn_tail_ind (:'a) -/
theorem mergesortn_tail_ind_thm : mergesortn_tail_ind (HOL.itself.the_value : HOL.itself α) := by
  intro P step b f n l
  induction n using Nat.strongRecOn generalizing b l with
  | ind n ih =>
    apply step
    intro k h h1 h2 h3
    exact ⟨ih _ (by omega) _ _, ih _ (by omega) _ _⟩

/- HOL4: !w x y z. mergesortn_tail_side w x y z -/
theorem mergesortn_tail_side_thm : ∀ w (x : α → α → Prop) y z, mergesortn_tail_side w x y z := by
  intro b f n l
  induction n using Nat.strongRecOn generalizing b l with
  | ind n ih =>
    rw [mergesortn_tail_side]
    split
    · trivial
    · exact ⟨ih _ (by omega) _ _, ih _ (by omega) _ _, by omega⟩

end ListProg
