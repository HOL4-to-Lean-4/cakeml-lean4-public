import CakeML.Semantics.Ast
import CakeML.Translator.MlTranslator
import CakeML.Basis.ListProg
import CakeML.Basis.Pure.Mlvector

noncomputable section
open Classical
namespace VectorProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open ListProg regexp_compiler
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: Vector_fromList = Vector -/
def Vector_fromList (xs : List α) := regexp_compiler.Vector xs
/- HOL4: Vector_length = length -/
def Vector_length (x : vector α) := length x
/- HOL4: Vector_sub = sub -/
def Vector_sub [Nonempty α] (x : vector α) := sub x
/- HOL4: Vector_subvector = subvector -/
def Vector_subvector (x : vector α) := mlvector.subvector x
/- HOL4: ∀v1 v2 v3. vector_subvector_side v1 v2 v3 ⇔ v2 + v3 ≤ length v1 -/
def vector_subvector_side (x : vector α) (i n : Nat) := i+n ≤ length x
/- HOL4: ∀v1 v2. vector_sub_side v1 v2 ⇔ v2 < length v1 -/
def vector_sub_side (x : vector α) (i : Nat) := i < length x
/- HOL4: ∀a0 a1 a2 a3.
    foldr_aux_side a0 a1 a2 a3 ⇔
    ∀x1_n_.
      a3 = SUC x1_n_ ⇒
      ((T ∧ SUC x1_n_ < 1 + length a2 ∧ 0 < length a2) ∧
       foldr_aux_side a0 (a0 (sub a2 (SUC x1_n_ − 1)) a1) a2 (SUC x1_n_ − 1)) ∧ 1 ≤ SUC x1_n_ -/
def foldr_aux_side (_ : α → β → β) (_ : β) (x : vector α) (n : Nat) := n ≤ length x
/- HOL4: ∀v2 v1 v3. foldr_1_side v2 v1 v3 ⇔ foldr_aux_side v2 v1 v3 (length v3) -/
def foldr_1_side (f : α → β → β) (a : β) (x : vector α) := foldr_aux_side f a x (length x)
/- HOL4: ∀a0 a1 a2 a3.
    foldri_aux_side a0 a1 a2 a3 ⇔
    ∀x1_n_.
      a3 = SUC x1_n_ ⇒
      ((T ∧ SUC x1_n_ < 1 + length a2 ∧ 0 < length a2) ∧
       foldri_aux_side a0 (a0 (SUC x1_n_ − 1) (sub a2 (SUC x1_n_ − 1)) a1) a2 (SUC x1_n_ − 1)) ∧ 1 ≤ SUC x1_n_ -/
def foldri_aux_side (_ : Nat → α → β → β) (_ : β) (x : vector α) (n : Nat) := n ≤ length x
/- HOL4: ∀v2 v1 v3. foldri_1_side v2 v1 v3 ⇔ foldri_aux_side v2 v1 v3 (length v3) -/
def foldri_1_side (f : Nat → α → β → β) (a : β) (x : vector α) := foldri_aux_side f a x (length x)
/- HOL4: ∀a0 a1 a2 a3 a4.
    foldl_aux_side a0 a1 a2 a3 a4 ⇔
    ∀x1_n_.
      a4 = SUC x1_n_ ⇒
      ((T ∧ a3 < length a2) ∧ foldl_aux_side a0 (a0 a1 (sub a2 a3)) a2 (a3 + 1) (SUC x1_n_ − 1)) ∧ 1 ≤ SUC x1_n_ -/
def foldl_aux_side (_ : β → α → β) (_ : β) (x : vector α) (i n : Nat) := n = 0 ∨ i+n ≤ length x
/- HOL4: ∀v2 v1 v3. foldl_1_side v2 v1 v3 ⇔ foldl_aux_side v2 v1 v3 0 (length v3) -/
def foldl_1_side (f : β → α → β) (a : β) (x : vector α) := foldl_aux_side f a x 0 (length x)
/- HOL4: ∀a0 a1 a2 a3 a4.
    foldli_aux_side a0 a1 a2 a3 a4 ⇔
    ∀x1_n_.
      a4 = SUC x1_n_ ⇒
      ((T ∧ a3 < length a2) ∧ foldli_aux_side a0 (a0 a3 (sub a2 a3) a1) a2 (a3 + 1) (SUC x1_n_ − 1)) ∧ 1 ≤ SUC x1_n_ -/
def foldli_aux_side (_ : Nat → α → β → β) (_ : β) (x : vector α) (i n : Nat) := n = 0 ∨ i+n ≤ length x
/- HOL4: ∀v2 v1 v3. foldli_1_side v2 v1 v3 ⇔ foldli_aux_side v2 v1 v3 0 (length v3) -/
def foldli_1_side (f : Nat → α → β → β) (a : β) (x : vector α) := foldli_aux_side f a x 0 (length x)
/- HOL4: ∀a0 a1 a2 a3.
    find_aux_side a0 a1 a2 a3 ⇔
    ∀x1_n_.
      a3 = SUC x1_n_ ⇒
      a2 < length a1 ∧ (a0 (sub a1 a2) ⇒ a2 < length a1) ∧
      (¬a0 (sub a1 a2) ⇒ (T ∧ find_aux_side a0 a1 (a2 + 1) (SUC x1_n_ − 1)) ∧ 1 ≤ SUC x1_n_) -/
def find_aux_side [Nonempty α] (p : α → Prop) (x : vector α) (i : Nat) : Nat → Prop
  | 0 => True
  | k+1 => i < length x ∧ (¬p (sub x i) → find_aux_side p x (i+1) k)
/- HOL4: ∀v1 v2. find_1_side v1 v2 ⇔ find_aux_side v1 v2 0 (length v2) -/
def find_1_side [Nonempty α] (p : α → Prop) (x : vector α) := find_aux_side p x 0 (length x)
/- HOL4: ∀a0 a1 a2 a3.
    findi_aux_side a0 a1 a2 a3 ⇔
    ∀x1_n_.
      a3 = SUC x1_n_ ⇒
      a2 < length a1 ∧ (a0 a2 (sub a1 a2) ⇒ a2 < length a1) ∧
      (¬a0 a2 (sub a1 a2) ⇒ (T ∧ findi_aux_side a0 a1 (a2 + 1) (SUC x1_n_ − 1)) ∧ 1 ≤ SUC x1_n_) -/
def findi_aux_side [Nonempty α] (p : Nat → α → Prop) (x : vector α) (i : Nat) : Nat → Prop
  | 0 => True
  | k+1 => i < length x ∧ (¬p i (sub x i) → findi_aux_side p x (i+1) k)
/- HOL4: ∀v1 v2. findi_side v1 v2 ⇔ findi_aux_side v1 v2 0 (length v2) -/
def findi_side [Nonempty α] (p : Nat → α → Prop) (x : vector α) := findi_aux_side p x 0 (length x)
/- HOL4: ∀a0 a1 a2 a3.
    all_aux_side a0 a1 a2 a3 ⇔
    ∀x1_n_.
      a3 = SUC x1_n_ ⇒
      a2 < length a1 ∧ (a0 (sub a1 a2) ⇒ (T ∧ all_aux_side a0 a1 (a2 + 1) (SUC x1_n_ − 1)) ∧ 1 ≤ SUC x1_n_) -/
def all_aux_side [Nonempty α] (p : α → Prop) (x : vector α) (i : Nat) : Nat → Prop
  | 0 => True
  | k+1 => i < length x ∧ (p (sub x i) → all_aux_side p x (i+1) k)
/- HOL4: ∀v1 v2. all_1_side v1 v2 ⇔ all_aux_side v1 v2 0 (length v2) -/
def all_1_side [Nonempty α] (p : α → Prop) (x : vector α) := all_aux_side p x 0 (length x)
/- HOL4: ∀a0 a1 a2 a3.
    exists_aux_side a0 a1 a2 a3 ⇔
    ∀x1_n_.
      a3 = SUC x1_n_ ⇒
      a2 < length a1 ∧ (¬a0 (sub a1 a2) ⇒ (T ∧ exists_aux_side a0 a1 (a2 + 1) (SUC x1_n_ − 1)) ∧ 1 ≤ SUC x1_n_) -/
def exists_aux_side [Nonempty α] (p : α → Prop) (x : vector α) (i : Nat) : Nat → Prop
  | 0 => True
  | k+1 => i < length x ∧ (¬p (sub x i) → exists_aux_side p x (i+1) k)
/- HOL4: ∀v1 v2. exists_1_side v1 v2 ⇔ exists_aux_side v1 v2 0 (length v2) -/
def exists_1_side [Nonempty α] (p : α → Prop) (x : vector α) := exists_aux_side p x 0 (length x)
/- HOL4: ∀a0 a1 a2 a3 a4 a5.
    collate_aux_side a0 a1 a2 a3 a4 a5 ⇔
    ∀x1_n_.
      a5 = SUC x1_n_ ⇒
      (a3 < length a2 ∧ a3 < length a1) ∧
      (a0 (sub a1 a3) (sub a2 a3) = Equal ⇒ (T ∧ collate_aux_side a0 a1 a2 (a3 + 1) a4 (SUC x1_n_ − 1)) ∧ 1 ≤ SUC x1_n_) ∧
      (a0 (sub a1 a3) (sub a2 a3) ≠ Equal ⇒ a3 < length a2 ∧ a3 < length a1) -/
def collate_aux_side [Nonempty α] [Nonempty β] (f : α → β → ordering) (x : vector α) (y : vector β) (i : Nat) (o : ordering) : Nat → Prop
  | 0 => True
  | k+1 => i < length y ∧ i < length x ∧ (f (sub x i) (sub y i) = EQUAL → collate_aux_side f x y (i+1) o k)
/- HOL4: ∀v1 v2 v3.
    collate_1_side v1 v2 v3 ⇔
    (length v2 < length v3 ⇒ collate_aux_side v1 v2 v3 0 Less (length v2)) ∧
    (¬(length v2 < length v3) ⇒
     (length v3 < length v2 ⇒ collate_aux_side v1 v2 v3 0 Greater (length v3)) ∧
     (¬(length v3 < length v2) ⇒ collate_aux_side v1 v2 v3 0 Equal (length v3))) -/
def collate_1_side [Nonempty α] [Nonempty β] (f : α → β → ordering) (x : vector α) (y : vector β) :=
  if length x < length y then collate_aux_side f x y 0 LESS (length x)
  else if length y < length x then collate_aux_side f x y 0 GREATER (length y)
  else collate_aux_side f x y 0 EQUAL (length y)
/- HOL4: vector_fromlist_v =
  Closure (merge_env empty_env (merge_env ListProg_env_81 init_env)) «v1» (App VfromList [Var (Short «v1»)]) -/
def vector_fromlist_v : v :=
  Closure (merge_env empty_env (merge_env ListProg_env_81 init_env)) (mlit "v1") (ast.App VfromList [ast.Var (Short (mlit "v1"))])
/- HOL4: VectorProg_env = write «fromList» vector_fromlist_v empty_env -/
def VectorProg_env : sem_env v :=
  write (mlit "fromList") vector_fromlist_v empty_env
/- HOL4: vector_length_v =
  Closure (merge_env VectorProg_env (merge_env ListProg_env_81 init_env)) «v1» (App Vlength [Var (Short «v1»)]) -/
def vector_length_v : v :=
  Closure (merge_env VectorProg_env (merge_env ListProg_env_81 init_env)) (mlit "v1") (ast.App Vlength [ast.Var (Short (mlit "v1"))])
/- HOL4: VectorProg_env_0 = write «length» vector_length_v VectorProg_env -/
def VectorProg_env_0 : sem_env v :=
  write (mlit "length") vector_length_v VectorProg_env
/- HOL4: vector_sub_v =
  Closure (merge_env VectorProg_env_0 (merge_env ListProg_env_81 init_env)) «v1»
    (Fun «v2» (App Vsub [Var (Short «v1»); Var (Short «v2»)])) -/
def vector_sub_v : v :=
  Closure (merge_env VectorProg_env_0 (merge_env ListProg_env_81 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Vsub [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: VectorProg_env_1 = write «sub» vector_sub_v VectorProg_env_0 -/
def VectorProg_env_1 : sem_env v :=
  write (mlit "sub") vector_sub_v VectorProg_env_0
/- HOL4: vector_subvector_v =
  Closure (merge_env VectorProg_env_1 (merge_env ListProg_env_81 init_env)) «v1»
    (Fun «v2» (Fun «v3» (App CopyVecVec [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)]))) -/
def vector_subvector_v : v :=
  Closure (merge_env VectorProg_env_1 (merge_env ListProg_env_81 init_env)) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App CopyVecVec [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))])))
/- HOL4: VectorProg_env_2 = write «subvector» vector_subvector_v VectorProg_env_1 -/
def VectorProg_env_2 : sem_env v :=
  write (mlit "subvector") vector_subvector_v VectorProg_env_1
/- HOL4: tabulate_1_v =
  Closure (merge_env VectorProg_env_2 (merge_env ListProg_env_81 init_env)) «v2»
    (Fun «v1»
       (App VfromList [App Opapp [App Opapp [Var (Long «List» (Short «genlist»)); Var (Short «v1»)]; Var (Short «v2»)]])) -/
def tabulate_1_v : v :=
  Closure (merge_env VectorProg_env_2 (merge_env ListProg_env_81 init_env)) (mlit "v2") (ast.Fun (mlit "v1") (ast.App VfromList [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "genlist"))), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]]))
/- HOL4: VectorProg_env_3 = write «tabulate» tabulate_1_v VectorProg_env_2 -/
def VectorProg_env_3 : sem_env v :=
  write (mlit "tabulate") tabulate_1_v VectorProg_env_2
/- HOL4: tolist_aux_v =
  Recclosure (merge_env empty_env (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))
    [(«tolist_aux»,«v2»,
      Fun «v1»
        (If (App (Test (Compare Leq) IntT) [App Vlength [Var (Short «v2»)]; Var (Short «v1»)])
           (Con (SOME (Short «[]»)) [])
           (Con (SOME (Short «::»))
              [App Vsub [Var (Short «v2»); Var (Short «v1»)];
               App Opapp
                 [App Opapp [Var (Short «tolist_aux»); Var (Short «v2»)];
                  App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]]])))] «tolist_aux» -/
def tolist_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))) [((mlit "tolist_aux"),(mlit "v2"), ast.Fun (mlit "v1") (ast.If (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.App Vlength [ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]) (ast.Con (some (Short (mlit "[]"))) []) (ast.Con (some (Short (mlit "::"))) [ast.App Vsub [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "tolist_aux")), ast.Var (Short (mlit "v2"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]]])))] (mlit "tolist_aux")
/- HOL4: VectorProg_env_4 = write «tolist_aux» tolist_aux_v empty_env -/
def VectorProg_env_4 : sem_env v :=
  write (mlit "tolist_aux") tolist_aux_v empty_env
/- HOL4: tolist_v =
  Closure
    (merge_env empty_env (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))))
    «v1» (App Opapp [App Opapp [Var (Short «tolist_aux»); Var (Short «v1»)]; Lit (IntLit 0)]) -/
def tolist_v : v :=
  Closure (merge_env empty_env (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))) (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "tolist_aux")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 0)])
/- HOL4: VectorProg_env_5 = write «toList» tolist_v empty_env -/
def VectorProg_env_5 : sem_env v :=
  write (mlit "toList") tolist_v empty_env
/- HOL4: update_1_v =
  Closure
    (merge_env VectorProg_env_5
       (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))) «v2»
    (Fun «v1»
       (Fun «v3»
          (App VfromList
             [App Opapp
                [App Opapp [App Opapp [Var (Long «List» (Short «update»)); Var (Short «v3»)]; Var (Short «v1»)];
                 App Opapp [Var (Short «toList»); Var (Short «v2»)]]]))) -/
def update_1_v : v :=
  Closure (merge_env VectorProg_env_5 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))) (mlit "v2") (ast.Fun (mlit "v1") (ast.Fun (mlit "v3") (ast.App VfromList [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "update"))), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))], ast.App Opapp [ast.Var (Short (mlit "toList")), ast.Var (Short (mlit "v2"))]]])))
/- HOL4: VectorProg_env_6 = write «update» update_1_v VectorProg_env_5 -/
def VectorProg_env_6 : sem_env v :=
  write (mlit "update") update_1_v VectorProg_env_5
/- HOL4: concat_1_v =
  Closure
    (merge_env VectorProg_env_6
       (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))) «v1»
    (App VfromList
       [App Opapp
          [Var (Long «List» (Short «concat»));
           App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «toList»)]; Var (Short «v1»)]]]) -/
def concat_1_v : v :=
  Closure (merge_env VectorProg_env_6 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))) (mlit "v1") (ast.App VfromList [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "concat"))), ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "map"))), ast.Var (Short (mlit "toList"))], ast.Var (Short (mlit "v1"))]]])
/- HOL4: VectorProg_env_7 = write «concat» concat_1_v VectorProg_env_6 -/
def VectorProg_env_7 : sem_env v :=
  write (mlit "concat") concat_1_v VectorProg_env_6
/- HOL4: map_1_v =
  Closure
    (merge_env VectorProg_env_7
       (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))) «v2»
    (Fun «v1»
       (App VfromList
          [App Opapp
             [App Opapp [Var (Long «List» (Short «map»)); Var (Short «v1»)];
              App Opapp [Var (Short «toList»); Var (Short «v2»)]]])) -/
def map_1_v : v :=
  Closure (merge_env VectorProg_env_7 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))) (mlit "v2") (ast.Fun (mlit "v1") (ast.App VfromList [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "map"))), ast.Var (Short (mlit "v1"))], ast.App Opapp [ast.Var (Short (mlit "toList")), ast.Var (Short (mlit "v2"))]]]))
/- HOL4: VectorProg_env_8 = write «map» map_1_v VectorProg_env_7 -/
def VectorProg_env_8 : sem_env v :=
  write (mlit "map") map_1_v VectorProg_env_7
/- HOL4: mapi_1_v =
  Closure
    (merge_env VectorProg_env_8
       (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))) «v2»
    (Fun «v1»
       (App VfromList
          [App Opapp
             [App Opapp [Var (Long «List» (Short «mapi»)); Var (Short «v1»)];
              App Opapp [Var (Short «toList»); Var (Short «v2»)]]])) -/
def mapi_1_v : v :=
  Closure (merge_env VectorProg_env_8 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))) (mlit "v2") (ast.Fun (mlit "v1") (ast.App VfromList [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "mapi"))), ast.Var (Short (mlit "v1"))], ast.App Opapp [ast.Var (Short (mlit "toList")), ast.Var (Short (mlit "v2"))]]]))
/- HOL4: VectorProg_env_9 = write «mapi» mapi_1_v VectorProg_env_8 -/
def VectorProg_env_9 : sem_env v :=
  write (mlit "mapi") mapi_1_v VectorProg_env_8
/- HOL4: foldli_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env VectorProg_env_9
          (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))
    [(«foldli_aux»,«v2»,
      Fun «v1»
        (Fun «v5»
           (Fun «v3»
              (Fun «v4»
                 (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Var (Short «v1»))
                    (App Opapp
                       [App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «foldli_aux»); Var (Short «v2»)];
                                 App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «v2»); Var (Short «v3»)];
                                       App Vsub [Var (Short «v5»); Var (Short «v3»)]]; Var (Short «v1»)]];
                              Var (Short «v5»)]; App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                        App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)]]))))))] «foldli_aux» -/
def foldli_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))))) [((mlit "foldli_aux"),(mlit "v2"), ast.Fun (mlit "v1") (ast.Fun (mlit "v5") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v1"))) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldli_aux")), ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))], ast.App Vsub [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v3"))]], ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v5"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]]))))))] (mlit "foldli_aux")
/- HOL4: VectorProg_env_10 = write «foldli_aux» foldli_aux_v empty_env -/
def VectorProg_env_10 : sem_env v :=
  write (mlit "foldli_aux") foldli_aux_v empty_env
/- HOL4: foldli_1_v =
  Closure
    (merge_env empty_env
       (merge_env VectorProg_env_10
          (merge_env VectorProg_env_9
             (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))) «v2»
    (Fun «v1»
       (Fun «v3»
          (App Opapp
             [App Opapp
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «foldli_aux»); Var (Short «v2»)]; Var (Short «v1»)];
                    Var (Short «v3»)]; Lit (IntLit 0)]; App Vlength [Var (Short «v3»)]]))) -/
def foldli_1_v : v :=
  Closure (merge_env empty_env (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))) (mlit "v2") (ast.Fun (mlit "v1") (ast.Fun (mlit "v3") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldli_aux")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v3"))], ast.Lit (ast.IntLit 0)], ast.App Vlength [ast.Var (Short (mlit "v3"))]])))
/- HOL4: VectorProg_env_11 = write «foldli» foldli_1_v empty_env -/
def VectorProg_env_11 : sem_env v :=
  write (mlit "foldli") foldli_1_v empty_env
/- HOL4: foldl_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env VectorProg_env_11
          (merge_env VectorProg_env_10
             (merge_env VectorProg_env_9
                (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))
    [(«foldl_aux»,«v2»,
      Fun «v1»
        (Fun «v5»
           (Fun «v3»
              (Fun «v4»
                 (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Var (Short «v1»))
                    (App Opapp
                       [App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «foldl_aux»); Var (Short «v2»)];
                                 App Opapp
                                   [App Opapp [Var (Short «v2»); Var (Short «v1»)];
                                    App Vsub [Var (Short «v5»); Var (Short «v3»)]]]; Var (Short «v5»)];
                           App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                        App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)]]))))))] «foldl_aux» -/
def foldl_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))))))) [((mlit "foldl_aux"),(mlit "v2"), ast.Fun (mlit "v1") (ast.Fun (mlit "v5") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v1"))) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldl_aux")), ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))], ast.App Vsub [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v3"))]]], ast.Var (Short (mlit "v5"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]]))))))] (mlit "foldl_aux")
/- HOL4: VectorProg_env_12 = write «foldl_aux» foldl_aux_v empty_env -/
def VectorProg_env_12 : sem_env v :=
  write (mlit "foldl_aux") foldl_aux_v empty_env
/- HOL4: foldl_1_v =
  Closure
    (merge_env empty_env
       (merge_env VectorProg_env_12
          (merge_env VectorProg_env_11
             (merge_env VectorProg_env_10
                (merge_env VectorProg_env_9
                   (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))))))))
    «v2»
    (Fun «v1»
       (Fun «v3»
          (App Opapp
             [App Opapp
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «foldl_aux»); Var (Short «v2»)]; Var (Short «v1»)];
                    Var (Short «v3»)]; Lit (IntLit 0)]; App Vlength [Var (Short «v3»)]]))) -/
def foldl_1_v : v :=
  Closure (merge_env empty_env (merge_env VectorProg_env_12 (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))) (mlit "v2") (ast.Fun (mlit "v1") (ast.Fun (mlit "v3") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldl_aux")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v3"))], ast.Lit (ast.IntLit 0)], ast.App Vlength [ast.Var (Short (mlit "v3"))]])))
/- HOL4: VectorProg_env_13 = write «foldl» foldl_1_v empty_env -/
def VectorProg_env_13 : sem_env v :=
  write (mlit "foldl") foldl_1_v empty_env
/- HOL4: foldri_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env VectorProg_env_13
          (merge_env VectorProg_env_12
             (merge_env VectorProg_env_11
                (merge_env VectorProg_env_10
                   (merge_env VectorProg_env_9
                      (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))))
    [(«foldri_aux»,«v2»,
      Fun «v1»
        (Fun «v4»
           (Fun «v3»
              (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Var (Short «v1»))
                 (App Opapp
                    [App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «foldri_aux»); Var (Short «v2»)];
                           App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «v2»); App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                                 App Vsub [Var (Short «v4»); App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]]];
                              Var (Short «v1»)]]; Var (Short «v4»)];
                     App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]])))))] «foldri_aux» -/
def foldri_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env VectorProg_env_13 (merge_env VectorProg_env_12 (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))))))))) [((mlit "foldri_aux"),(mlit "v2"), ast.Fun (mlit "v1") (ast.Fun (mlit "v4") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v1"))) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldri_aux")), ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v2")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.App Vsub [ast.Var (Short (mlit "v4")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]]], ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v4"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]])))))] (mlit "foldri_aux")
/- HOL4: VectorProg_env_14 = write «foldri_aux» foldri_aux_v empty_env -/
def VectorProg_env_14 : sem_env v :=
  write (mlit "foldri_aux") foldri_aux_v empty_env
/- HOL4: foldri_1_v =
  Closure
    (merge_env empty_env
       (merge_env VectorProg_env_14
          (merge_env VectorProg_env_13
             (merge_env VectorProg_env_12
                (merge_env VectorProg_env_11
                   (merge_env VectorProg_env_10
                      (merge_env VectorProg_env_9
                         (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))))))))))
    «v2»
    (Fun «v1»
       (Fun «v3»
          (App Opapp
             [App Opapp
                [App Opapp [App Opapp [Var (Short «foldri_aux»); Var (Short «v2»)]; Var (Short «v1»)]; Var (Short «v3»)];
              App Vlength [Var (Short «v3»)]]))) -/
def foldri_1_v : v :=
  Closure (merge_env empty_env (merge_env VectorProg_env_14 (merge_env VectorProg_env_13 (merge_env VectorProg_env_12 (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))))) (mlit "v2") (ast.Fun (mlit "v1") (ast.Fun (mlit "v3") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldri_aux")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v3"))], ast.App Vlength [ast.Var (Short (mlit "v3"))]])))
/- HOL4: VectorProg_env_15 = write «foldri» foldri_1_v empty_env -/
def VectorProg_env_15 : sem_env v :=
  write (mlit "foldri") foldri_1_v empty_env
/- HOL4: foldr_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env VectorProg_env_15
          (merge_env VectorProg_env_14
             (merge_env VectorProg_env_13
                (merge_env VectorProg_env_12
                   (merge_env VectorProg_env_11
                      (merge_env VectorProg_env_10
                         (merge_env VectorProg_env_9
                            (merge_env VectorProg_env_4
                               (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))))))
    [(«foldr_aux»,«v2»,
      Fun «v1»
        (Fun «v4»
           (Fun «v3»
              (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Var (Short «v1»))
                 (App Opapp
                    [App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «foldr_aux»); Var (Short «v2»)];
                           App Opapp
                             [App Opapp
                                [Var (Short «v2»);
                                 App Vsub [Var (Short «v4»); App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]]];
                              Var (Short «v1»)]]; Var (Short «v4»)];
                     App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]])))))] «foldr_aux» -/
def foldr_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env VectorProg_env_15 (merge_env VectorProg_env_14 (merge_env VectorProg_env_13 (merge_env VectorProg_env_12 (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))))))))))) [((mlit "foldr_aux"),(mlit "v2"), ast.Fun (mlit "v1") (ast.Fun (mlit "v4") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v1"))) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldr_aux")), ast.Var (Short (mlit "v2"))], ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v2")), ast.App Vsub [ast.Var (Short (mlit "v4")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]]], ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v4"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]])))))] (mlit "foldr_aux")
/- HOL4: VectorProg_env_16 = write «foldr_aux» foldr_aux_v empty_env -/
def VectorProg_env_16 : sem_env v :=
  write (mlit "foldr_aux") foldr_aux_v empty_env
/- HOL4: foldr_1_v =
  Closure
    (merge_env empty_env
       (merge_env VectorProg_env_16
          (merge_env VectorProg_env_15
             (merge_env VectorProg_env_14
                (merge_env VectorProg_env_13
                   (merge_env VectorProg_env_12
                      (merge_env VectorProg_env_11
                         (merge_env VectorProg_env_10
                            (merge_env VectorProg_env_9
                               (merge_env VectorProg_env_4
                                  (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))))))) «v2»
    (Fun «v1»
       (Fun «v3»
          (App Opapp
             [App Opapp
                [App Opapp [App Opapp [Var (Short «foldr_aux»); Var (Short «v2»)]; Var (Short «v1»)]; Var (Short «v3»)];
              App Vlength [Var (Short «v3»)]]))) -/
def foldr_1_v : v :=
  Closure (merge_env empty_env (merge_env VectorProg_env_16 (merge_env VectorProg_env_15 (merge_env VectorProg_env_14 (merge_env VectorProg_env_13 (merge_env VectorProg_env_12 (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))))))) (mlit "v2") (ast.Fun (mlit "v1") (ast.Fun (mlit "v3") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldr_aux")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v3"))], ast.App Vlength [ast.Var (Short (mlit "v3"))]])))
/- HOL4: VectorProg_env_17 = write «foldr» foldr_1_v empty_env -/
def VectorProg_env_17 : sem_env v :=
  write (mlit "foldr") foldr_1_v empty_env
/- HOL4: findi_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env VectorProg_env_17
          (merge_env VectorProg_env_16
             (merge_env VectorProg_env_15
                (merge_env VectorProg_env_14
                   (merge_env VectorProg_env_13
                      (merge_env VectorProg_env_12
                         (merge_env VectorProg_env_11
                            (merge_env VectorProg_env_10
                               (merge_env VectorProg_env_9
                                  (merge_env VectorProg_env_4
                                     (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))))))))
    [(«findi_aux»,«v1»,
      Fun «v4»
        (Fun «v2»
           (Fun «v3»
              (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Con (SOME (Short «None»)) [])
                 (If
                    (App Opapp
                       [App Opapp [Var (Short «v1»); Var (Short «v2»)]; App Vsub [Var (Short «v4»); Var (Short «v2»)]])
                    (Con (SOME (Short «Some»))
                       [Con NONE [Var (Short «v2»); App Vsub [Var (Short «v4»); Var (Short «v2»)]]])
                    (App Opapp
                       [App Opapp
                          [App Opapp [App Opapp [Var (Short «findi_aux»); Var (Short «v1»)]; Var (Short «v4»)];
                           App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                        App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]]))))))] «findi_aux» -/
def findi_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env VectorProg_env_17 (merge_env VectorProg_env_16 (merge_env VectorProg_env_15 (merge_env VectorProg_env_14 (merge_env VectorProg_env_13 (merge_env VectorProg_env_12 (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))))))))))))) [((mlit "findi_aux"),(mlit "v1"), ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "None"))) []) (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))], ast.App Vsub [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]]) (ast.Con (some (Short (mlit "Some"))) [ast.Con none [ast.Var (Short (mlit "v2")), ast.App Vsub [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "findi_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]]))))))] (mlit "findi_aux")
/- HOL4: VectorProg_env_18 = write «findi_aux» findi_aux_v empty_env -/
def VectorProg_env_18 : sem_env v :=
  write (mlit "findi_aux") findi_aux_v empty_env
/- HOL4: findi_v =
  Closure
    (merge_env empty_env
       (merge_env VectorProg_env_18
          (merge_env VectorProg_env_17
             (merge_env VectorProg_env_16
                (merge_env VectorProg_env_15
                   (merge_env VectorProg_env_14
                      (merge_env VectorProg_env_13
                         (merge_env VectorProg_env_12
                            (merge_env VectorProg_env_11
                               (merge_env VectorProg_env_10
                                  (merge_env VectorProg_env_9
                                     (merge_env VectorProg_env_4
                                        (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))))))))))))))
    «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp [App Opapp [Var (Short «findi_aux»); Var (Short «v1»)]; Var (Short «v2»)]; Lit (IntLit 0)];
           App Vlength [Var (Short «v2»)]])) -/
def findi_v : v :=
  Closure (merge_env empty_env (merge_env VectorProg_env_18 (merge_env VectorProg_env_17 (merge_env VectorProg_env_16 (merge_env VectorProg_env_15 (merge_env VectorProg_env_14 (merge_env VectorProg_env_13 (merge_env VectorProg_env_12 (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "findi_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 0)], ast.App Vlength [ast.Var (Short (mlit "v2"))]]))
/- HOL4: VectorProg_env_19 = write «findi» findi_v empty_env -/
def VectorProg_env_19 : sem_env v :=
  write (mlit "findi") findi_v empty_env
/- HOL4: find_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env VectorProg_env_19
          (merge_env VectorProg_env_18
             (merge_env VectorProg_env_17
                (merge_env VectorProg_env_16
                   (merge_env VectorProg_env_15
                      (merge_env VectorProg_env_14
                         (merge_env VectorProg_env_13
                            (merge_env VectorProg_env_12
                               (merge_env VectorProg_env_11
                                  (merge_env VectorProg_env_10
                                     (merge_env VectorProg_env_9
                                        (merge_env VectorProg_env_4
                                           (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))))))))))
    [(«find_aux»,«v1»,
      Fun «v4»
        (Fun «v2»
           (Fun «v3»
              (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Con (SOME (Short «None»)) [])
                 (If (App Opapp [Var (Short «v1»); App Vsub [Var (Short «v4»); Var (Short «v2»)]])
                    (Con (SOME (Short «Some»)) [App Vsub [Var (Short «v4»); Var (Short «v2»)]])
                    (App Opapp
                       [App Opapp
                          [App Opapp [App Opapp [Var (Short «find_aux»); Var (Short «v1»)]; Var (Short «v4»)];
                           App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                        App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]]))))))] «find_aux» -/
def find_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env VectorProg_env_19 (merge_env VectorProg_env_18 (merge_env VectorProg_env_17 (merge_env VectorProg_env_16 (merge_env VectorProg_env_15 (merge_env VectorProg_env_14 (merge_env VectorProg_env_13 (merge_env VectorProg_env_12 (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))))))))))))))) [((mlit "find_aux"),(mlit "v1"), ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "None"))) []) (ast.If (ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App Vsub [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]]) (ast.Con (some (Short (mlit "Some"))) [ast.App Vsub [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "find_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]]))))))] (mlit "find_aux")
/- HOL4: VectorProg_env_20 = write «find_aux» find_aux_v empty_env -/
def VectorProg_env_20 : sem_env v :=
  write (mlit "find_aux") find_aux_v empty_env
/- HOL4: find_1_v =
  Closure
    (merge_env empty_env
       (merge_env VectorProg_env_20
          (merge_env VectorProg_env_19
             (merge_env VectorProg_env_18
                (merge_env VectorProg_env_17
                   (merge_env VectorProg_env_16
                      (merge_env VectorProg_env_15
                         (merge_env VectorProg_env_14
                            (merge_env VectorProg_env_13
                               (merge_env VectorProg_env_12
                                  (merge_env VectorProg_env_11
                                     (merge_env VectorProg_env_10
                                        (merge_env VectorProg_env_9
                                           (merge_env VectorProg_env_4
                                              (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))))))))))))))))
    «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp [App Opapp [Var (Short «find_aux»); Var (Short «v1»)]; Var (Short «v2»)]; Lit (IntLit 0)];
           App Vlength [Var (Short «v2»)]])) -/
def find_1_v : v :=
  Closure (merge_env empty_env (merge_env VectorProg_env_20 (merge_env VectorProg_env_19 (merge_env VectorProg_env_18 (merge_env VectorProg_env_17 (merge_env VectorProg_env_16 (merge_env VectorProg_env_15 (merge_env VectorProg_env_14 (merge_env VectorProg_env_13 (merge_env VectorProg_env_12 (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "find_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 0)], ast.App Vlength [ast.Var (Short (mlit "v2"))]]))
/- HOL4: VectorProg_env_21 = write «find» find_1_v empty_env -/
def VectorProg_env_21 : sem_env v :=
  write (mlit "find") find_1_v empty_env
/- HOL4: exists_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env VectorProg_env_21
          (merge_env VectorProg_env_20
             (merge_env VectorProg_env_19
                (merge_env VectorProg_env_18
                   (merge_env VectorProg_env_17
                      (merge_env VectorProg_env_16
                         (merge_env VectorProg_env_15
                            (merge_env VectorProg_env_14
                               (merge_env VectorProg_env_13
                                  (merge_env VectorProg_env_12
                                     (merge_env VectorProg_env_11
                                        (merge_env VectorProg_env_10
                                           (merge_env VectorProg_env_9
                                              (merge_env VectorProg_env_4
                                                 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))))))))))))
    [(«exists_aux»,«v1»,
      Fun «v4»
        (Fun «v2»
           (Fun «v3»
              (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
                 (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                 (If (App Opapp [Var (Short «v1»); App Vsub [Var (Short «v4»); Var (Short «v2»)]])
                    (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                    (App Opapp
                       [App Opapp
                          [App Opapp [App Opapp [Var (Short «exists_aux»); Var (Short «v1»)]; Var (Short «v4»)];
                           App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                        App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]]))))))] «exists_aux» -/
def exists_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env VectorProg_env_21 (merge_env VectorProg_env_20 (merge_env VectorProg_env_19 (merge_env VectorProg_env_18 (merge_env VectorProg_env_17 (merge_env VectorProg_env_16 (merge_env VectorProg_env_15 (merge_env VectorProg_env_14 (merge_env VectorProg_env_13 (merge_env VectorProg_env_12 (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))))))))))))))))) [((mlit "exists_aux"),(mlit "v1"), ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.If (ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App Vsub [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "exists_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]]))))))] (mlit "exists_aux")
/- HOL4: VectorProg_env_22 = write «exists_aux» exists_aux_v empty_env -/
def VectorProg_env_22 : sem_env v :=
  write (mlit "exists_aux") exists_aux_v empty_env
/- HOL4: exists_1_v =
  Closure
    (merge_env empty_env
       (merge_env VectorProg_env_22
          (merge_env VectorProg_env_21
             (merge_env VectorProg_env_20
                (merge_env VectorProg_env_19
                   (merge_env VectorProg_env_18
                      (merge_env VectorProg_env_17
                         (merge_env VectorProg_env_16
                            (merge_env VectorProg_env_15
                               (merge_env VectorProg_env_14
                                  (merge_env VectorProg_env_13
                                     (merge_env VectorProg_env_12
                                        (merge_env VectorProg_env_11
                                           (merge_env VectorProg_env_10
                                              (merge_env VectorProg_env_9
                                                 (merge_env VectorProg_env_4
                                                    (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))))))))))))))))))
    «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp [App Opapp [Var (Short «exists_aux»); Var (Short «v1»)]; Var (Short «v2»)]; Lit (IntLit 0)];
           App Vlength [Var (Short «v2»)]])) -/
def exists_1_v : v :=
  Closure (merge_env empty_env (merge_env VectorProg_env_22 (merge_env VectorProg_env_21 (merge_env VectorProg_env_20 (merge_env VectorProg_env_19 (merge_env VectorProg_env_18 (merge_env VectorProg_env_17 (merge_env VectorProg_env_16 (merge_env VectorProg_env_15 (merge_env VectorProg_env_14 (merge_env VectorProg_env_13 (merge_env VectorProg_env_12 (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))))))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "exists_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 0)], ast.App Vlength [ast.Var (Short (mlit "v2"))]]))
/- HOL4: VectorProg_env_23 = write «exists» exists_1_v empty_env -/
def VectorProg_env_23 : sem_env v :=
  write (mlit "exists") exists_1_v empty_env
/- HOL4: all_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env VectorProg_env_23
          (merge_env VectorProg_env_22
             (merge_env VectorProg_env_21
                (merge_env VectorProg_env_20
                   (merge_env VectorProg_env_19
                      (merge_env VectorProg_env_18
                         (merge_env VectorProg_env_17
                            (merge_env VectorProg_env_16
                               (merge_env VectorProg_env_15
                                  (merge_env VectorProg_env_14
                                     (merge_env VectorProg_env_13
                                        (merge_env VectorProg_env_12
                                           (merge_env VectorProg_env_11
                                              (merge_env VectorProg_env_10
                                                 (merge_env VectorProg_env_9
                                                    (merge_env VectorProg_env_4
                                                       (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))))))))))))))
    [(«all_aux»,«v1»,
      Fun «v4»
        (Fun «v2»
           (Fun «v3»
              (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
                 (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                 (If (App Opapp [Var (Short «v1»); App Vsub [Var (Short «v4»); Var (Short «v2»)]])
                    (App Opapp
                       [App Opapp
                          [App Opapp [App Opapp [Var (Short «all_aux»); Var (Short «v1»)]; Var (Short «v4»)];
                           App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                        App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]])
                    (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))))))] «all_aux» -/
def all_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env VectorProg_env_23 (merge_env VectorProg_env_22 (merge_env VectorProg_env_21 (merge_env VectorProg_env_20 (merge_env VectorProg_env_19 (merge_env VectorProg_env_18 (merge_env VectorProg_env_17 (merge_env VectorProg_env_16 (merge_env VectorProg_env_15 (merge_env VectorProg_env_14 (merge_env VectorProg_env_13 (merge_env VectorProg_env_12 (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))))))))))))))))))) [((mlit "all_aux"),(mlit "v1"), ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 0)]) (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]) (ast.If (ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App Vsub [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "all_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]]) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]))))))] (mlit "all_aux")
/- HOL4: VectorProg_env_24 = write «all_aux» all_aux_v empty_env -/
def VectorProg_env_24 : sem_env v :=
  write (mlit "all_aux") all_aux_v empty_env
/- HOL4: all_1_v =
  Closure
    (merge_env empty_env
       (merge_env VectorProg_env_24
          (merge_env VectorProg_env_23
             (merge_env VectorProg_env_22
                (merge_env VectorProg_env_21
                   (merge_env VectorProg_env_20
                      (merge_env VectorProg_env_19
                         (merge_env VectorProg_env_18
                            (merge_env VectorProg_env_17
                               (merge_env VectorProg_env_16
                                  (merge_env VectorProg_env_15
                                     (merge_env VectorProg_env_14
                                        (merge_env VectorProg_env_13
                                           (merge_env VectorProg_env_12
                                              (merge_env VectorProg_env_11
                                                 (merge_env VectorProg_env_10
                                                    (merge_env VectorProg_env_9
                                                       (merge_env VectorProg_env_4
                                                          (merge_env VectorProg_env_3
                                                             (merge_env ListProg_env_81 init_env))))))))))))))))))))
    «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [App Opapp [App Opapp [Var (Short «all_aux»); Var (Short «v1»)]; Var (Short «v2»)]; Lit (IntLit 0)];
           App Vlength [Var (Short «v2»)]])) -/
def all_1_v : v :=
  Closure (merge_env empty_env (merge_env VectorProg_env_24 (merge_env VectorProg_env_23 (merge_env VectorProg_env_22 (merge_env VectorProg_env_21 (merge_env VectorProg_env_20 (merge_env VectorProg_env_19 (merge_env VectorProg_env_18 (merge_env VectorProg_env_17 (merge_env VectorProg_env_16 (merge_env VectorProg_env_15 (merge_env VectorProg_env_14 (merge_env VectorProg_env_13 (merge_env VectorProg_env_12 (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))))))))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "all_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Lit (ast.IntLit 0)], ast.App Vlength [ast.Var (Short (mlit "v2"))]]))
/- HOL4: VectorProg_env_25 = write «all» all_1_v empty_env -/
def VectorProg_env_25 : sem_env v :=
  write (mlit "all") all_1_v empty_env
/- HOL4: collate_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env VectorProg_env_25
          (merge_env VectorProg_env_24
             (merge_env VectorProg_env_23
                (merge_env VectorProg_env_22
                   (merge_env VectorProg_env_21
                      (merge_env VectorProg_env_20
                         (merge_env VectorProg_env_19
                            (merge_env VectorProg_env_18
                               (merge_env VectorProg_env_17
                                  (merge_env VectorProg_env_16
                                     (merge_env VectorProg_env_15
                                        (merge_env VectorProg_env_14
                                           (merge_env VectorProg_env_13
                                              (merge_env VectorProg_env_12
                                                 (merge_env VectorProg_env_11
                                                    (merge_env VectorProg_env_10
                                                       (merge_env VectorProg_env_9
                                                          (merge_env VectorProg_env_4
                                                             (merge_env VectorProg_env_3
                                                                (merge_env ListProg_env_81 init_env)))))))))))))))))))))
    [(«collate_aux»,«v1»,
      Fun «v5»
        (Fun «v6»
           (Fun «v2»
              (Fun «v3»
                 (Fun «v4»
                    (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Var (Short «v3»))
                       (If
                          (App Equality
                             [App Opapp
                                [App Opapp [Var (Short «v1»); App Vsub [Var (Short «v5»); Var (Short «v2»)]];
                                 App Vsub [Var (Short «v6»); Var (Short «v2»)]]; Con (SOME (Short «Equal»)) []])
                          (App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «collate_aux»); Var (Short «v1»)]; Var (Short «v5»)];
                                       Var (Short «v6»)]; App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                                 Var (Short «v3»)]; App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)]])
                          (App Opapp
                             [App Opapp [Var (Short «v1»); App Vsub [Var (Short «v5»); Var (Short «v2»)]];
                              App Vsub [Var (Short «v6»); Var (Short «v2»)]]))))))))] «collate_aux» -/
def collate_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env VectorProg_env_25 (merge_env VectorProg_env_24 (merge_env VectorProg_env_23 (merge_env VectorProg_env_22 (merge_env VectorProg_env_21 (merge_env VectorProg_env_20 (merge_env VectorProg_env_19 (merge_env VectorProg_env_18 (merge_env VectorProg_env_17 (merge_env VectorProg_env_16 (merge_env VectorProg_env_15 (merge_env VectorProg_env_14 (merge_env VectorProg_env_13 (merge_env VectorProg_env_12 (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env))))))))))))))))))))) [((mlit "collate_aux"),(mlit "v1"), ast.Fun (mlit "v5") (ast.Fun (mlit "v6") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v3"))) (ast.If (ast.App Equality [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App Vsub [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))]], ast.App Vsub [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v2"))]], ast.Con (some (Short (mlit "Equal"))) []]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "collate_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v6"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v3"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v1")), ast.App Vsub [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))]], ast.App Vsub [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v2"))]]))))))))] (mlit "collate_aux")
/- HOL4: VectorProg_env_26 = write «collate_aux» collate_aux_v empty_env -/
def VectorProg_env_26 : sem_env v :=
  write (mlit "collate_aux") collate_aux_v empty_env
/- HOL4: collate_1_v =
  Closure
    (merge_env empty_env
       (merge_env VectorProg_env_26
          (merge_env VectorProg_env_25
             (merge_env VectorProg_env_24
                (merge_env VectorProg_env_23
                   (merge_env VectorProg_env_22
                      (merge_env VectorProg_env_21
                         (merge_env VectorProg_env_20
                            (merge_env VectorProg_env_19
                               (merge_env VectorProg_env_18
                                  (merge_env VectorProg_env_17
                                     (merge_env VectorProg_env_16
                                        (merge_env VectorProg_env_15
                                           (merge_env VectorProg_env_14
                                              (merge_env VectorProg_env_13
                                                 (merge_env VectorProg_env_12
                                                    (merge_env VectorProg_env_11
                                                       (merge_env VectorProg_env_10
                                                          (merge_env VectorProg_env_9
                                                             (merge_env VectorProg_env_4
                                                                (merge_env VectorProg_env_3
                                                                   (merge_env ListProg_env_81 init_env))))))))))))))))))))))
    «v1»
    (Fun «v2»
       (Fun «v3»
          (If (App (Test (Compare Lt) IntT) [App Vlength [Var (Short «v2»)]; App Vlength [Var (Short «v3»)]])
             (App Opapp
                [App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [App Opapp [Var (Short «collate_aux»); Var (Short «v1»)]; Var (Short «v2»)];
                          Var (Short «v3»)]; Lit (IntLit 0)]; Con (SOME (Short «Less»)) []];
                 App Vlength [Var (Short «v2»)]])
             (If (App (Test (Compare Lt) IntT) [App Vlength [Var (Short «v3»)]; App Vlength [Var (Short «v2»)]])
                (App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp
                            [App Opapp [App Opapp [Var (Short «collate_aux»); Var (Short «v1»)]; Var (Short «v2»)];
                             Var (Short «v3»)]; Lit (IntLit 0)]; Con (SOME (Short «Greater»)) []];
                    App Vlength [Var (Short «v3»)]])
                (App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp
                            [App Opapp [App Opapp [Var (Short «collate_aux»); Var (Short «v1»)]; Var (Short «v2»)];
                             Var (Short «v3»)]; Lit (IntLit 0)]; Con (SOME (Short «Equal»)) []];
                    App Vlength [Var (Short «v3»)]]))))) -/
def collate_1_v : v :=
  Closure (merge_env empty_env (merge_env VectorProg_env_26 (merge_env VectorProg_env_25 (merge_env VectorProg_env_24 (merge_env VectorProg_env_23 (merge_env VectorProg_env_22 (merge_env VectorProg_env_21 (merge_env VectorProg_env_20 (merge_env VectorProg_env_19 (merge_env VectorProg_env_18 (merge_env VectorProg_env_17 (merge_env VectorProg_env_16 (merge_env VectorProg_env_15 (merge_env VectorProg_env_14 (merge_env VectorProg_env_13 (merge_env VectorProg_env_12 (merge_env VectorProg_env_11 (merge_env VectorProg_env_10 (merge_env VectorProg_env_9 (merge_env VectorProg_env_4 (merge_env VectorProg_env_3 (merge_env ListProg_env_81 init_env)))))))))))))))))))))) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App Vlength [ast.Var (Short (mlit "v2"))], ast.App Vlength [ast.Var (Short (mlit "v3"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "collate_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.Lit (ast.IntLit 0)], ast.Con (some (Short (mlit "Less"))) []], ast.App Vlength [ast.Var (Short (mlit "v2"))]]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App Vlength [ast.Var (Short (mlit "v3"))], ast.App Vlength [ast.Var (Short (mlit "v2"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "collate_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.Lit (ast.IntLit 0)], ast.Con (some (Short (mlit "Greater"))) []], ast.App Vlength [ast.Var (Short (mlit "v3"))]]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "collate_aux")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.Lit (ast.IntLit 0)], ast.Con (some (Short (mlit "Equal"))) []], ast.App Vlength [ast.Var (Short (mlit "v3"))]])))))
/- HOL4: VectorProg_env_27 = write «collate» collate_1_v empty_env -/
def VectorProg_env_27 : sem_env v :=
  write (mlit "collate") collate_1_v empty_env
/- HOL4: VectorProg_env_28 = merge_env VectorProg_env_27 VectorProg_env_25 -/
def VectorProg_env_28 : sem_env v :=
  merge_env VectorProg_env_27 VectorProg_env_25
/- HOL4: VectorProg_env_29 = merge_env VectorProg_env_28 VectorProg_env_23 -/
def VectorProg_env_29 : sem_env v :=
  merge_env VectorProg_env_28 VectorProg_env_23
/- HOL4: VectorProg_env_30 = merge_env VectorProg_env_29 VectorProg_env_21 -/
def VectorProg_env_30 : sem_env v :=
  merge_env VectorProg_env_29 VectorProg_env_21
/- HOL4: VectorProg_env_31 = merge_env VectorProg_env_30 VectorProg_env_19 -/
def VectorProg_env_31 : sem_env v :=
  merge_env VectorProg_env_30 VectorProg_env_19
/- HOL4: VectorProg_env_32 = merge_env VectorProg_env_31 VectorProg_env_17 -/
def VectorProg_env_32 : sem_env v :=
  merge_env VectorProg_env_31 VectorProg_env_17
/- HOL4: VectorProg_env_33 = merge_env VectorProg_env_32 VectorProg_env_15 -/
def VectorProg_env_33 : sem_env v :=
  merge_env VectorProg_env_32 VectorProg_env_15
/- HOL4: VectorProg_env_34 = merge_env VectorProg_env_33 VectorProg_env_13 -/
def VectorProg_env_34 : sem_env v :=
  merge_env VectorProg_env_33 VectorProg_env_13
/- HOL4: VectorProg_env_35 = merge_env VectorProg_env_34 VectorProg_env_11 -/
def VectorProg_env_35 : sem_env v :=
  merge_env VectorProg_env_34 VectorProg_env_11
/- HOL4: VectorProg_env_36 = merge_env VectorProg_env_35 VectorProg_env_9 -/
def VectorProg_env_36 : sem_env v :=
  merge_env VectorProg_env_35 VectorProg_env_9
/- HOL4: VectorProg_env_37 = merge_env VectorProg_env_36 VectorProg_env_3 -/
def VectorProg_env_37 : sem_env v :=
  merge_env VectorProg_env_36 VectorProg_env_3
/- HOL4: VectorProg_env_38 = write_mod «Vector» VectorProg_env_37 ListProg_env_81 -/
def VectorProg_env_38 : sem_env v :=
  write_mod (mlit "Vector") VectorProg_env_37 ListProg_env_81

private structure TemporaryCode where
  temp_vector_subvector_code : ast.exp
  temp_vector_sub_code : ast.exp
  temp_vector_length_code : ast.exp
  temp_vector_fromlist_code : ast.exp
  temp_update_1_code : ast.exp
  temp_tolist_code : ast.exp
  temp_tabulate_1_code : ast.exp
  temp_mapi_1_code : ast.exp
  temp_map_1_code : ast.exp
  temp_foldri_1_code : ast.exp
  temp_foldr_1_code : ast.exp
  temp_foldli_1_code : ast.exp
  temp_foldl_1_code : ast.exp
  temp_findi_code : ast.exp
  temp_find_1_code : ast.exp
  temp_exists_1_code : ast.exp
  temp_concat_1_code : ast.exp
  temp_collate_1_code : ast.exp
  temp_all_1_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: VectorProg$@temp____vector_subvector_code____ : exp -/
def temp_vector_subvector_code : ast.exp := temporaryCode.temp_vector_subvector_code
/- HOL4: VectorProg$@temp____vector_sub_code____ : exp -/
def temp_vector_sub_code : ast.exp := temporaryCode.temp_vector_sub_code
/- HOL4: VectorProg$@temp____vector_length_code____ : exp -/
def temp_vector_length_code : ast.exp := temporaryCode.temp_vector_length_code
/- HOL4: VectorProg$@temp____vector_fromlist_code____ : exp -/
def temp_vector_fromlist_code : ast.exp := temporaryCode.temp_vector_fromlist_code
/- HOL4: VectorProg$@temp____update_1_code____ : exp -/
def temp_update_1_code : ast.exp := temporaryCode.temp_update_1_code
/- HOL4: VectorProg$@temp____tolist_code____ : exp -/
def temp_tolist_code : ast.exp := temporaryCode.temp_tolist_code
/- HOL4: VectorProg$@temp____tabulate_1_code____ : exp -/
def temp_tabulate_1_code : ast.exp := temporaryCode.temp_tabulate_1_code
/- HOL4: VectorProg$@temp____mapi_1_code____ : exp -/
def temp_mapi_1_code : ast.exp := temporaryCode.temp_mapi_1_code
/- HOL4: VectorProg$@temp____map_1_code____ : exp -/
def temp_map_1_code : ast.exp := temporaryCode.temp_map_1_code
/- HOL4: VectorProg$@temp____foldri_1_code____ : exp -/
def temp_foldri_1_code : ast.exp := temporaryCode.temp_foldri_1_code
/- HOL4: VectorProg$@temp____foldr_1_code____ : exp -/
def temp_foldr_1_code : ast.exp := temporaryCode.temp_foldr_1_code
/- HOL4: VectorProg$@temp____foldli_1_code____ : exp -/
def temp_foldli_1_code : ast.exp := temporaryCode.temp_foldli_1_code
/- HOL4: VectorProg$@temp____foldl_1_code____ : exp -/
def temp_foldl_1_code : ast.exp := temporaryCode.temp_foldl_1_code
/- HOL4: VectorProg$@temp____findi_code____ : exp -/
def temp_findi_code : ast.exp := temporaryCode.temp_findi_code
/- HOL4: VectorProg$@temp____find_1_code____ : exp -/
def temp_find_1_code : ast.exp := temporaryCode.temp_find_1_code
/- HOL4: VectorProg$@temp____exists_1_code____ : exp -/
def temp_exists_1_code : ast.exp := temporaryCode.temp_exists_1_code
/- HOL4: VectorProg$@temp____concat_1_code____ : exp -/
def temp_concat_1_code : ast.exp := temporaryCode.temp_concat_1_code
/- HOL4: VectorProg$@temp____collate_1_code____ : exp -/
def temp_collate_1_code : ast.exp := temporaryCode.temp_collate_1_code
/- HOL4: VectorProg$@temp____all_1_code____ : exp -/
def temp_all_1_code : ast.exp := temporaryCode.temp_all_1_code


/- HOL4: !f e vec n len. n + len = length vec ==> foldli_aux_side f e vec n len -/
theorem foldli_aux_side_thm :
    ∀ (f : Nat → α → β → β) e (vec : vector α) n len,
      n + len = length vec → foldli_aux_side f e vec n len := by
  intros f e v i n h
  exact Or.inr (Nat.le_of_eq h)

/- HOL4: !f e vec n len. n + len = length vec ==> foldl_aux_side f e vec n len -/
theorem foldl_aux_side_thm :
    ∀ (f : β → α → β) e (vec : vector α) n len,
      n + len = length vec → foldl_aux_side f e vec n len := by
  intros f e v i n h
  exact Or.inr (Nat.le_of_eq h)

/- HOL4: !f e vec len. len <= length vec ==> foldri_aux_side f e vec len -/
theorem foldri_aux_side_thm :
    ∀ (f : Nat → α → β → β) e (vec : vector α) len,
      len ≤ length vec → foldri_aux_side f e vec len := by
  exact fun _ _ _ _ h => h

/- HOL4: !f e vec len. len <= length vec ==> foldr_aux_side f e vec len -/
theorem foldr_aux_side_thm :
    ∀ (f : α → β → β) e (vec : vector α) len,
      len ≤ length vec → foldr_aux_side f e vec len := by
  exact fun _ _ _ _ h => h

/- HOL4: !f vec n len. n + len = length vec ==> findi_aux_side f vec n len -/
theorem findi_aux_side_thm [Nonempty α] :
    ∀ (f : Nat → α → Prop) (vec : vector α) n len,
      n + len = length vec → findi_aux_side f vec n len := by
  intro f x j k h
  induction k generalizing j with
  | zero => simp [findi_aux_side]
  | succ k ih =>
    rw [findi_aux_side]
    exact ⟨by omega, fun _ => ih (j+1) (by omega)⟩

/- HOL4: !f vec n len. n + len = length vec ==> find_aux_side f vec n len -/
theorem find_aux_side_thm [Nonempty α] :
    ∀ (f : α → Prop) (vec : vector α) n len,
      n + len = length vec → find_aux_side f vec n len := by
  intro f x j k h
  induction k generalizing j with
  | zero => simp [find_aux_side]
  | succ k ih =>
    rw [find_aux_side]
    exact ⟨by omega, fun _ => ih (j+1) (by omega)⟩

/- HOL4: !f vec n len. n + len = length vec ==> exists_aux_side f vec n len -/
theorem exists_aux_side_thm [Nonempty α] :
    ∀ (f : α → Prop) (vec : vector α) n len,
      n + len = length vec → exists_aux_side f vec n len := by
  intro f x j k h
  induction k generalizing j with
  | zero => simp [exists_aux_side]
  | succ k ih =>
    rw [exists_aux_side]
    exact ⟨by omega, fun _ => ih (j+1) (by omega)⟩

/- HOL4: !f vec n len. n + len = length vec ==> all_aux_side f vec n len -/
theorem all_aux_side_thm [Nonempty α] :
    ∀ (f : α → Prop) (vec : vector α) n len,
      n + len = length vec → all_aux_side f vec n len := by
  intro f x j k h
  induction k generalizing j with
  | zero => simp [all_aux_side]
  | succ k ih =>
    rw [all_aux_side]
    exact ⟨by omega, fun _ => ih (j+1) (by omega)⟩

/- HOL4: !f vec1 vec2 n ord len. n + len =
    (if length vec1 < length vec2
      then length vec1
    else length vec2) ==>
        collate_aux_side f vec1 vec2 n ord len -/
theorem collate_aux_side_thm [Nonempty α] [Nonempty β] :
    ∀ (f : α → β → ordering) (vec1 : vector α) (vec2 : vector β) n ord len,
      n + len = (if length vec1 < length vec2 then length vec1 else length vec2) →
      collate_aux_side f vec1 vec2 n ord len := by
  intro f x y j o k h
  induction k generalizing j with
  | zero => simp [collate_aux_side]
  | succ k ih =>
    rw [collate_aux_side]
    exact ⟨by split at h <;> omega, by split at h <;> omega, fun _ => ih (j+1) (by omega)⟩

end VectorProg
