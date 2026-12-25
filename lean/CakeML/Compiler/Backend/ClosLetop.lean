import CakeML.Compiler.Backend.ClosLang

open Classical
noncomputable section
namespace clos_letop
open HOL closLang
set_option maxHeartbeats 4000000

/- HOL4: Definition var_list_def:
  (var_list n [] [] = T) /\
  (var_list n (Var t m :: xs) (y::ys) = ((m = n) /\ var_list (n+1) xs ys)) /\
  (var_list _ _ _ = F) -/
def var_list {α : Type} (n : Nat) : List exp → List α → Prop
  | [],[] => True
  | .Var _ m::xs,_::ys => m = n ∧ var_list (n+1) xs ys
  | _,_ => False
/- HOL4: Definition dest_op_def:
  (dest_op (Op t op xs) args = (if var_list 0 xs args then SOME op else NONE)) /\
  (dest_op _ _ = NONE) -/
def dest_op {α : Type} : exp → List α → Option op
  | .Op _ o xs,args => if var_list 0 xs args then some o else none
  | _,_ => none

mutual
/- HOL4: Definition let_op_sing_def:
  (let_op_sing (Var t v) = (Var t v)) /\
  (let_op_sing (If t x1 x2 x3) =
     (If t ( (let_op_sing (x1)))
           ( (let_op_sing (x2)))
           ( (let_op_sing (x3))))) /\
  (let_op_sing (Let t xs x2) =
     let xs = let_op_list xs in
     let x2 =  (let_op_sing (x2)) in
       case dest_op x2 xs of
       | SOME op => (Op t op xs)
       | NONE => (Let t xs x2)) /\
  (let_op_sing (Raise t x1) =
     (Raise t ( (let_op_sing (x1))))) /\
  (let_op_sing (Handle t x1 x2) =
     (Handle t ( (let_op_sing (x1)))
              ( (let_op_sing (x2))))) /\
  (let_op_sing (Op t op xs) =
     (Op t op (let_op_list xs))) /\
  (let_op_sing (Tick t x) = (Tick t ( (let_op_sing (x))))) /\
  (let_op_sing (Call t ticks dest xs) = (Call t ticks dest (let_op_list xs))) /\
  (let_op_sing (App t loc_opt x1 xs) = (App t loc_opt ( (let_op_sing (x1))) (let_op_list xs))) /\
  (let_op_sing (Letrec t loc_opt vs fns x1) =
     let new_fns = let_op_let fns in
     (Letrec t loc_opt vs new_fns ( (let_op_sing (x1))))) /\
  (let_op_sing (Fn t loc_opt vs num_args x1) = (Fn t loc_opt vs num_args ( (let_op_sing (x1))))) ∧
  (let_op_list [] = []) /\
  (let_op_list ((x:closLang$exp)::xs) =
   let_op_sing x :: let_op_list xs) ∧
  (let_op_let [] = []) /\
  (let_op_let ((num_args,x:closLang$exp)::xs) =
   (num_args, let_op_sing x) :: let_op_let xs) -/
def let_op_sing : exp → exp
  | .Var t a => .Var t a
  | .If t x y z => .If t (let_op_sing x) (let_op_sing y) (let_op_sing z)
  | .Let t xs y =>
    let a := let_op_list xs
    let b := let_op_sing y
    match dest_op b a with
    | some o => .Op t o a
    | none => .Let t a b
  | .Raise t x => .Raise t (let_op_sing x)
  | .Tick t x => .Tick t (let_op_sing x)
  | .Handle t x y => .Handle t (let_op_sing x) (let_op_sing y)
  | .Op t o xs => .Op t o (let_op_list xs)
  | .Call t k l xs => .Call t k l (let_op_list xs)
  | .App t l x xs => .App t l (let_op_sing x) (let_op_list xs)
  | .Letrec t l w fs x => .Letrec t l w (let_op_let fs) (let_op_sing x)
  | .Fn t l w a x => .Fn t l w a (let_op_sing x)
/- HOL4: let_op_list [] = [] -/
def let_op_list : List exp → List exp
  | [] => []
  | x::xs => let_op_sing x :: let_op_list xs
/- HOL4: let_op_let [] = [] -/
def let_op_let : List (Nat × exp) → List (Nat × exp)
  | [] => []
  | (a,x)::xs => (a,let_op_sing x)::let_op_let xs
end
/- HOL4: Definition let_op_def:
  (let_op [] = []) /\
  (let_op ((x:closLang$exp)::y::xs) =
     HD (let_op [x]) :: let_op (y::xs)) /\
  (let_op [Var t v] = [Var t v]) /\
  (let_op [If t x1 x2 x3] =
     [If t (HD (let_op [x1]))
           (HD (let_op [x2]))
           (HD (let_op [x3]))]) /\
  (let_op [Let t xs x2] =
     let xs = let_op xs in
     let x2 = HD (let_op [x2]) in
       case dest_op x2 xs of
       | SOME op => [Op t op xs]
       | NONE => [Let t xs x2]) /\
  (let_op [Raise t x1] =
     [Raise t (HD (let_op [x1]))]) /\
  (let_op [Handle t x1 x2] =
     [Handle t (HD (let_op [x1]))
              (HD (let_op [x2]))]) /\
  (let_op [Op t op xs] =
     [Op t op (let_op xs)]) /\
  (let_op [Tick t x] = [Tick t (HD (let_op [x]))]) /\
  (let_op [Call t ticks dest xs] = [Call t ticks dest (let_op xs)]) /\
  (let_op [App t loc_opt x1 xs] = [App t loc_opt (HD (let_op [x1])) (let_op xs)]) /\
  (let_op [Letrec t loc_opt vs fns x1] =
     let new_fns = MAP (\(num_args, x). (num_args, HD (let_op [x]))) fns in
     [Letrec t loc_opt vs new_fns (HD (let_op [x1]))]) /\
  (let_op [Fn t loc_opt vs num_args x1] = [Fn t loc_opt vs num_args (HD (let_op [x1]))]) -/
def let_op : List exp → List exp
  | [] => []
  | [x] => [let_op_sing x]
  | x::y::xs => let_op_sing x :: let_op (y::xs)

/- HOL4: Definition compile_inc_def:
  compile_inc (e, xs) = (let_op e, []) -/
def compile_inc {α β : Type} (a : List exp × α) : List exp × List β := (let_op a.1,[])

/- HOL4: !xs. LENGTH (let_op xs) = LENGTH xs -/
theorem LENGTH_let_op :
    ∀ xs, List.length (let_op xs) = List.length xs := by
  intro xs
  induction xs using let_op.induct <;> simp [let_op, *]

/- HOL4: (∀e. let_op [e] = [let_op_sing e]) ∧
  (∀es. let_op es = let_op_list es) ∧
  (∀fns.
    let_op_let fns =
    MAP (λ(num_args, x). (num_args, HD (let_op [x]))) fns
  ) -/
theorem let_op_sing_eq :
    (∀ e, let_op [e] = [let_op_sing e]) ∧
      (∀ es, let_op es = let_op_list es) ∧
      (∀ fns,
      let_op_let fns =
      List.map (fun (num_args, x) => (num_args, HD (let_op [x]))) fns
      ) := by
  refine ⟨by intros; rfl, ?_, ?_⟩
  · intro xs
    induction xs using let_op.induct <;> simp [let_op, let_op_list, *]
  · intro fs
    induction fs with
    | nil => rfl
    | cons p fs ih => cases p; simp [let_op_let, ih, let_op, HD]

end clos_letop
