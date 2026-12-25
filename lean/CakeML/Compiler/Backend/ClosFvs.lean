import CakeML.Compiler.Backend.ClosLang

open Classical
noncomputable section
namespace clos_fvs
open HOL closLang
set_option maxHeartbeats 4000000

mutual
/- HOL4: Definition remove_fvs_sing_def:
  (remove_fvs_sing fvs (Var t v) =
    if v < fvs then Var t v
    else Op t (MemOp El) []) /\
  (remove_fvs_sing fvs (If t x1 x2 x3) =
     If t (remove_fvs_sing fvs x1)
          (remove_fvs_sing fvs x2)
          (remove_fvs_sing fvs x3)) /\
  (remove_fvs_sing fvs (Let t xs x2) =
     let xs = remove_fvs_list fvs xs in
     let n = LENGTH xs in
     let x2 = remove_fvs_sing (fvs+n) x2 in
       Let t xs x2) /\
  (remove_fvs_sing fvs (Raise t x1) =
     Raise t (remove_fvs_sing fvs x1)) /\
  (remove_fvs_sing fvs (Handle t x1 x2) =
     Handle t (remove_fvs_sing fvs x1)
              (remove_fvs_sing (fvs+1) x2)) /\
  (remove_fvs_sing fvs (Op t op xs) =
     Op t op (remove_fvs_list fvs xs)) /\
  (remove_fvs_sing fvs (Tick t x) = Tick t (remove_fvs_sing fvs x)) /\
  (remove_fvs_sing fvs (Call t ticks dest xs) =
    Call t ticks dest (remove_fvs_list fvs xs)) /\
  (remove_fvs_sing fvs (App t loc_opt x1 xs) =
    App t loc_opt (remove_fvs_sing fvs x1) (remove_fvs_list fvs xs)) /\
  (remove_fvs_sing fvs (Letrec t loc_opt vs fns x1) =
     let m = LENGTH fns in
     let new_fvs = case vs of NONE => fvs | SOME x => LENGTH x in
     let new_fns = remove_fvs_let m new_fvs fns in
     Letrec t loc_opt vs new_fns (remove_fvs_sing (m + fvs) x1)) /\
  (remove_fvs_sing fvs (Fn t loc_opt vs num_args x1) =
    let fvs = case vs of NONE => fvs | SOME x => LENGTH x in
    Fn t loc_opt vs num_args (remove_fvs_sing (num_args+fvs) x1)) ∧
  (remove_fvs_list fvs [] = []) /\
  (remove_fvs_list fvs ((x:closLang$exp)::xs) =
     remove_fvs_sing fvs x :: remove_fvs_list fvs xs) ∧
  (remove_fvs_let m fvs [] = []) /\
  (remove_fvs_let m new_fvs ((num_args,x)::xs) =
     (num_args, remove_fvs_sing (num_args+m+new_fvs) x)::remove_fvs_let m new_fvs xs) -/
def remove_fvs_sing (v : Nat) : exp → exp
  | .Var t a => if a < v then .Var t a else .Op t (.MemOp .El) []
  | .If t x y z => .If t (remove_fvs_sing v x) (remove_fvs_sing v y) (remove_fvs_sing v z)
  | .Let t xs y =>
    let a := remove_fvs_list v xs
    let b := remove_fvs_sing (v+a.length) y
    .Let t a b
  | .Raise t x => .Raise t (remove_fvs_sing v x)
  | .Tick t x => .Tick t (remove_fvs_sing v x)
  | .Handle t x y => .Handle t (remove_fvs_sing v x) (remove_fvs_sing (v+1) y)
  | .Op t o xs => .Op t o (remove_fvs_list v xs)
  | .Call t k l xs => .Call t k l (remove_fvs_list v xs)
  | .App t l x xs => .App t l (remove_fvs_sing v x) (remove_fvs_list v xs)
  | .Letrec t l w fs x => .Letrec t l w (remove_fvs_let fs.length ((w.map List.length).getD v) fs) (remove_fvs_sing (fs.length+v) x)
  | .Fn t l w a x => .Fn t l w a (remove_fvs_sing (a+(w.map List.length).getD v) x)
/- HOL4: remove_fvs_list fvs [] = [] -/
def remove_fvs_list (v : Nat) : List exp → List exp
  | [] => []
  | x::xs => remove_fvs_sing v x :: remove_fvs_list v xs
/- HOL4: remove_fvs_let m fvs [] = [] -/
def remove_fvs_let (m : Nat) (v : Nat) : List (Nat × exp) → List (Nat × exp)
  | [] => []
  | (a,x)::xs => (a,remove_fvs_sing (a+m+v) x)::remove_fvs_let m v xs
end
/- HOL4: Definition remove_fvs_def:
  (remove_fvs fvs [] = []) /\
  (remove_fvs fvs ((x:closLang$exp)::y::xs) =
     HD (remove_fvs fvs [x]) :: remove_fvs fvs (y::xs)) /\
  (remove_fvs fvs [Var t v] =
    if v < fvs then [Var t v]
    else [Op t (MemOp El) []]) /\
  (remove_fvs fvs [If t x1 x2 x3] =
     [If t (HD (remove_fvs fvs [x1]))
           (HD (remove_fvs fvs [x2]))
           (HD (remove_fvs fvs [x3]))]) /\
  (remove_fvs fvs [Let t xs x2] =
     let xs = remove_fvs fvs xs in
     let n = LENGTH xs in
     let x2 = HD (remove_fvs (fvs+n) [x2]) in
       [Let t xs x2]) /\
  (remove_fvs fvs [Raise t x1] =
     [Raise t (HD (remove_fvs fvs [x1]))]) /\
  (remove_fvs fvs [Handle t x1 x2] =
     [Handle t (HD (remove_fvs fvs [x1]))
              (HD (remove_fvs (fvs+1) [x2]))]) /\
  (remove_fvs fvs [Op t op xs] =
     [Op t op (remove_fvs fvs xs)]) /\
  (remove_fvs fvs [Tick t x] = [Tick t (HD (remove_fvs fvs [x]))]) /\
  (remove_fvs fvs [Call t ticks dest xs] = [Call t ticks dest (remove_fvs fvs xs)]) /\
  (remove_fvs fvs [App t loc_opt x1 xs] = [App t loc_opt (HD (remove_fvs fvs [x1])) (remove_fvs fvs xs)]) /\
  (remove_fvs fvs [Letrec t loc_opt vs fns x1] =
     let m = LENGTH fns in
     let new_fvs = case vs of NONE => fvs | SOME x => LENGTH x in
     let new_fns =
       MAP (\(num_args, x).
         (num_args, HD (remove_fvs (num_args+m+new_fvs) [x]))) fns in
     [Letrec t loc_opt vs new_fns (HD (remove_fvs (m + fvs) [x1]))]) /\
  (remove_fvs fvs [Fn t loc_opt vs num_args x1] =
    let fvs = case vs of NONE => fvs | SOME x => LENGTH x in
    [Fn t loc_opt vs num_args (HD (remove_fvs (num_args+fvs) [x1]))]) -/
def remove_fvs (v : Nat) : List exp → List exp
  | [] => []
  | [x] => [remove_fvs_sing v x]
  | x::y::xs => remove_fvs_sing v x :: remove_fvs v (y::xs)
/- HOL4: Definition compile_def:
  compile exps = remove_fvs 0 exps -/
def compile := remove_fvs 0
/- HOL4: Definition compile_inc_def:
  compile_inc (e, xs) = (compile e, []) -/
def compile_inc {α β : Type} (a : List exp × α) : List exp × List β := (compile a.1,[])

/- HOL4: (∀fvs e. remove_fvs fvs [e] = [remove_fvs_sing fvs e]) ∧
  (∀fvs es. remove_fvs fvs es = remove_fvs_list fvs es) ∧
  (∀m new_fvs fns.
    remove_fvs_let m new_fvs fns =
    MAP (λ(num_args, x). (num_args, HD (remove_fvs (num_args+m+new_fvs) [x]))) fns
  ) -/
theorem remove_fvs_sing_eq :
    (∀ fvs e, remove_fvs fvs [e] = [remove_fvs_sing fvs e]) ∧
      (∀ fvs es, remove_fvs fvs es = remove_fvs_list fvs es) ∧
      (∀ m new_fvs fns,
      remove_fvs_let m new_fvs fns =
      List.map (fun (num_args, x) => (num_args, HD (remove_fvs (num_args+m+new_fvs) [x]))) fns
      ) := by
  refine ⟨by intros; rfl, ?_, ?_⟩
  · intro v xs
    induction xs using remove_fvs.induct <;> simp [remove_fvs, remove_fvs_list, *]
  · intro m v fs
    induction fs with
    | nil => rfl
    | cons p fs ih => cases p; simp [remove_fvs_let, ih, remove_fvs, HD]

/- HOL4: compile exps = remove_fvs_list 0 exps -/
theorem compile_eq :
    ∀ exps, compile exps = remove_fvs_list 0 exps := by
  exact remove_fvs_sing_eq.2.1 0

/- HOL4: !fvs xs. LENGTH (remove_fvs fvs xs) = LENGTH xs -/
theorem LENGTH_remove_fvs :
    ∀ fvs xs, List.length (remove_fvs fvs xs) = List.length xs := by
  intro v xs
  induction xs using remove_fvs.induct <;> simp [remove_fvs, *]

end clos_fvs
