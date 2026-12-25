import CakeML.Compiler.Backend.ClosLang

open Classical
noncomputable section
namespace clos_ticks
open HOL closLang
set_option maxHeartbeats 4000000

mutual
/- HOL4: Definition remove_ticks_sing_def:
  (remove_ticks_sing (Var t v) = (Var t v)) /\
  (remove_ticks_sing (If t x1 x2 x3) =
     (If t ( (remove_ticks_sing (x1)))
           ( (remove_ticks_sing (x2)))
           ( (remove_ticks_sing (x3))))) /\
  (remove_ticks_sing (Let t xs x2) =
     (Let t (remove_ticks_list xs) ( (remove_ticks_sing (x2))))) /\
  (remove_ticks_sing (Raise t x1) =
     (Raise t ( (remove_ticks_sing (x1))))) /\
  (remove_ticks_sing (Handle t x1 x2) =
     (Handle t ( (remove_ticks_sing (x1)))
               ( (remove_ticks_sing (x2))))) /\
  (remove_ticks_sing (Op t op xs) =
     (Op t op (remove_ticks_list xs))) /\
  (remove_ticks_sing (Tick t x1) = remove_ticks_sing (x1)) /\
  (remove_ticks_sing (Call t ticks dest xs) =
     (Call t 0 dest (remove_ticks_list xs))) /\
  (remove_ticks_sing (App t loc_opt x1 xs) =
     (App t loc_opt ( (remove_ticks_sing (x1))) (remove_ticks_list xs))) /\
  (remove_ticks_sing (Letrec t loc_opt vs fns x1) =
     let new_fns = remove_ticks_let fns in
     (Letrec t loc_opt vs new_fns ( (remove_ticks_sing (x1))))) /\
  (remove_ticks_sing (Fn t loc_opt vs num_args x1) =
     (Fn t loc_opt vs num_args ( (remove_ticks_sing (x1))))) ∧
  (remove_ticks_list [] = []) /\
  (remove_ticks_list ((x:closLang$exp)::xs) =
     remove_ticks_sing x :: remove_ticks_list xs) ∧
  (remove_ticks_let [] = []) /\
  (remove_ticks_let ((num_args, x)::xs) =
   (num_args, remove_ticks_sing x) :: remove_ticks_let xs) -/
def remove_ticks_sing : exp → exp
  | .Var t a => .Var t a
  | .If t x y z => .If t (remove_ticks_sing x) (remove_ticks_sing y) (remove_ticks_sing z)
  | .Let t xs y =>
    let a := remove_ticks_list xs
    let b := remove_ticks_sing y
    .Let t a b
  | .Raise t x => .Raise t (remove_ticks_sing x)
  | .Tick t x => remove_ticks_sing x
  | .Handle t x y => .Handle t (remove_ticks_sing x) (remove_ticks_sing y)
  | .Op t o xs => .Op t o (remove_ticks_list xs)
  | .Call t k l xs => .Call t 0 l (remove_ticks_list xs)
  | .App t l x xs => .App t l (remove_ticks_sing x) (remove_ticks_list xs)
  | .Letrec t l w fs x => .Letrec t l w (remove_ticks_let fs) (remove_ticks_sing x)
  | .Fn t l w a x => .Fn t l w a (remove_ticks_sing x)
/- HOL4: remove_ticks_list [] = [] -/
def remove_ticks_list : List exp → List exp
  | [] => []
  | x::xs => remove_ticks_sing x :: remove_ticks_list xs
/- HOL4: remove_ticks_let [] = [] -/
def remove_ticks_let : List (Nat × exp) → List (Nat × exp)
  | [] => []
  | (a,x)::xs => (a,remove_ticks_sing x)::remove_ticks_let xs
end
/- HOL4: Definition remove_ticks_def:
  (remove_ticks [] = []) /\
  (remove_ticks ((x:closLang$exp)::y::xs) =
     HD (remove_ticks [x]) :: remove_ticks (y::xs)) /\
  (remove_ticks [Var t v] = [Var t v]) /\
  (remove_ticks [If t x1 x2 x3] =
     [If t (HD (remove_ticks [x1]))
           (HD (remove_ticks [x2]))
           (HD (remove_ticks [x3]))]) /\
  (remove_ticks [Let t xs x2] =
     [Let t (remove_ticks xs) (HD (remove_ticks [x2]))]) /\
  (remove_ticks [Raise t x1] =
     [Raise t (HD (remove_ticks [x1]))]) /\
  (remove_ticks [Handle t x1 x2] =
     [Handle t (HD (remove_ticks [x1]))
               (HD (remove_ticks [x2]))]) /\
  (remove_ticks [Op t op xs] =
     [Op t op (remove_ticks xs)]) /\
  (remove_ticks [Tick t x1] = remove_ticks [x1]) /\
  (remove_ticks [Call t ticks dest xs] =
     [Call t 0 dest (remove_ticks xs)]) /\
  (remove_ticks [App t loc_opt x1 xs] =
     [App t loc_opt (HD (remove_ticks [x1])) (remove_ticks xs)]) /\
  (remove_ticks [Letrec t loc_opt vs fns x1] =
     let new_fns = MAP (\(num_args, x). (num_args, HD (remove_ticks [x]))) fns in
     [Letrec t loc_opt vs new_fns (HD (remove_ticks [x1]))]) /\
  (remove_ticks [Fn t loc_opt vs num_args x1] =
     [Fn t loc_opt vs num_args (HD (remove_ticks [x1]))]) -/
def remove_ticks : List exp → List exp
  | [] => []
  | [x] => [remove_ticks_sing x]
  | x::y::xs => remove_ticks_sing x :: remove_ticks (y::xs)

/- HOL4: Definition compile_inc_def:
  compile_inc (e, xs) = (remove_ticks e, []) -/
def compile_inc {α β : Type} (a : List exp × α) : List exp × List β := (remove_ticks a.1,[])

/- HOL4: !(es:closLang$exp list). LENGTH (remove_ticks es) = LENGTH es -/
theorem LENGTH_remove_ticks :
    ∀ (es : List exp), List.length (remove_ticks es) = List.length es := by
  intro xs
  induction xs using remove_ticks.induct <;> simp [remove_ticks, *]

/- HOL4: (∀e. remove_ticks [e] = [remove_ticks_sing e]) ∧
  (∀es. remove_ticks es = remove_ticks_list es) ∧
  (∀fns.
    remove_ticks_let fns =
    MAP (λ(num_args, x). (num_args, HD (remove_ticks [x]))) fns
  ) -/
theorem remove_ticks_sing_eq :
    (∀ e, remove_ticks [e] = [remove_ticks_sing e]) ∧
      (∀ es, remove_ticks es = remove_ticks_list es) ∧
      (∀ fns,
      remove_ticks_let fns =
      List.map (fun (num_args, x) => (num_args, HD (remove_ticks [x]))) fns
      ) := by
  refine ⟨by intros; rfl, ?_, ?_⟩
  · intro xs
    induction xs using remove_ticks.induct <;> simp [remove_ticks, remove_ticks_list, *]
  · intro fs
    induction fs with
    | nil => rfl
    | cons p fs ih => cases p; simp [remove_ticks_let, ih, remove_ticks, HD]

end clos_ticks
