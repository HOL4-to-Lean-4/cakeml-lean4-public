import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DbVars

open Classical
noncomputable section
namespace clos_call
open HOL closLang db_vars backend_common
set_option maxHeartbeats 4000000

mutual
/- HOL4: Definition free_sing_def:
  (free_sing (Var t v) = (Var t v, Var v)) /\
  (free_sing (If t x1 x2 x3) =
     let (c1,l1) = free_sing x1 in
     let (c2,l2) = free_sing x2 in
     let (c3,l3) = free_sing x3 in
       (If t c1 c2 c3,mk_Union l1 (mk_Union l2 l3))) /\
  (free_sing (Let t xs x2) =
     let (c1,l1) = free_list xs in
     let (c2,l2) = free_sing x2 in
       (Let t c1 c2,mk_Union l1 (Shift (LENGTH xs) l2))) /\
  (free_sing (Raise t x1) =
     let (c1,l1) = free_sing x1 in
       (Raise t c1,l1)) /\
  (free_sing (Tick t x1) =
     let (c1,l1) = free_sing x1 in
       (Tick t c1,l1)) /\
  (free_sing (Op t op xs) =
     let (c1,l1) = free_list xs in
       (Op t op c1,l1)) /\
  (free_sing (App t loc_opt x1 xs2) =
     let (c1,l1) = free_sing x1 in
     let (c2,l2) = free_list xs2 in
       (App t loc_opt c1 c2,mk_Union l1 l2)) /\
  (free_sing (Fn t loc _ num_args x1) =
     let (c1,l1) = free_sing x1 in
     let l2 = Shift num_args l1 in
       (Fn t loc (SOME (vars_to_list l2)) num_args c1,l2)) /\
  (free_sing (Letrec t loc _ fns x1) =
     let m = LENGTH fns in
     let res = MAP (\(n,x). let (c,l) = free_sing x in
                              ((n,c),Shift (n + m) l)) fns in
     let c1 = MAP FST res in
     let l1 = list_mk_Union (MAP SND res) in
     let (c2,l2) = free_sing x1 in
       (Letrec t loc (SOME (vars_to_list l1)) c1 c2,
        mk_Union l1 (Shift (LENGTH fns) l2))) /\
  (free_sing (Handle t x1 x2) =
     let (c1,l1) = free_sing x1 in
     let (c2,l2) = free_sing x2 in
       (Handle t c1 c2,mk_Union l1 (Shift 1 l2))) /\
  (free_sing (Call t ticks dest xs) =
     let (c1,l1) = free_list xs in
       (Call t ticks dest c1,l1)) ∧

  (free_list [] = ([],Empty)) /\
  (free_list ((x:closLang$exp)::xs) =
     let (c1,l1) = free_sing x in
     let (c2,l2) = free_list xs in
       (c1 :: c2,mk_Union l1 l2)) -/
def free_sing : exp → exp × db_var_set
  | .Var t v => (.Var t v, .Var v)
  | .If t x y z =>
    let (a,i) := free_sing x
    let (b,j) := free_sing y
    let (c,k) := free_sing z
    (.If t a b c, mk_Union i (mk_Union j k))
  | .Let t xs y =>
    let (b,j) := free_sing y
    let m := xs.length
    let (a,i) := free_list xs
    (.Let t a b, mk_Union i (Shift m j))
  | .Raise t x =>
    let (a,i) := free_sing x
    (.Raise t a,i)
  | .Tick t x =>
    let (a,i) := free_sing x
    (.Tick t a,i)
  | .Op t o xs =>
    let (a,i) := free_list xs
    (.Op t o a,i)
  | .App t l x xs =>
    let (a,i) := free_sing x
    let (b,j) := free_list xs
    (.App t l a b,mk_Union i j)
  | .Fn t l _ n x =>
    let (a,i) := free_sing x
    let j := Shift n i
    (.Fn t l (some (vars_to_list j)) n a,j)
  | .Letrec t l _ fs x =>
    let (a,i) := free_sing x
    let r := Aux.free_letrec fs.length fs
    let j := list_mk_Union (r.map Prod.snd)
    (.Letrec t l (some (vars_to_list j)) (r.map Prod.fst) a,mk_Union j (Shift fs.length i))
  | .Handle t x y =>
    let (a,i) := free_sing x
    let (b,j) := free_sing y
    (.Handle t a b,mk_Union i (Shift 1 j))
  | .Call t k l xs =>
    let (a,i) := free_list xs
    (.Call t k l a,i)
/- HOL4: free_list [] = ([],Empty) -/
def free_list : List exp → List exp × db_var_set
  | [] => ([],.Empty)
  | x::xs =>
    let (a,i) := free_sing x
    let (b,j) := free_list xs
    (a::b,mk_Union i j)
/- HOL4: Aux.free_letrec m [] = [] -/
def Aux.free_letrec (m : Nat) : List (Nat × exp) → List ((Nat × exp) × db_var_set)
  | [] => []
  | (n,x)::xs =>
    let (a,i) := free_sing x
    ((n,a),Shift (n+m) i)::Aux.free_letrec m xs
end
/- HOL4: Definition free_def:
  (free [] = ([],Empty)) /\
  (free ((x:closLang$exp)::y::xs) =
     let (c1,l1) = free [x] in
     let (c2,l2) = free (y::xs) in
       (c1 ++ c2,mk_Union l1 l2)) /\
  (free [Var t v] = ([Var t v], Var v)) /\
  (free [If t x1 x2 x3] =
     let (c1,l1) = free [x1] in
     let (c2,l2) = free [x2] in
     let (c3,l3) = free [x3] in
       ([If t (HD c1) (HD c2) (HD c3)],mk_Union l1 (mk_Union l2 l3))) /\
  (free [Let t xs x2] =
     let (c1,l1) = free xs in
     let (c2,l2) = free [x2] in
       ([Let t c1 (HD c2)],mk_Union l1 (Shift (LENGTH xs) l2))) /\
  (free [Raise t x1] =
     let (c1,l1) = free [x1] in
       ([Raise t (HD c1)],l1)) /\
  (free [Tick t x1] =
     let (c1,l1) = free [x1] in
       ([Tick t (HD c1)],l1)) /\
  (free [Op t op xs] =
     let (c1,l1) = free xs in
       ([Op t op c1],l1)) /\
  (free [App t loc_opt x1 xs2] =
     let (c1,l1) = free [x1] in
     let (c2,l2) = free xs2 in
       ([App t loc_opt (HD c1) c2],mk_Union l1 l2)) /\
  (free [Fn t loc _ num_args x1] =
     let (c1,l1) = free [x1] in
     let l2 = Shift num_args l1 in
       ([Fn t loc (SOME (vars_to_list l2)) num_args (HD c1)],l2)) /\
  (free [Letrec t loc _ fns x1] =
     let m = LENGTH fns in
     let res = MAP (\(n,x). let (c,l) = free [x] in
                              ((n,HD c),Shift (n + m) l)) fns in
     let c1 = MAP FST res in
     let l1 = list_mk_Union (MAP SND res) in
     let (c2,l2) = free [x1] in
       ([Letrec t loc (SOME (vars_to_list l1)) c1 (HD c2)],
        mk_Union l1 (Shift (LENGTH fns) l2))) /\
  (free [Handle t x1 x2] =
     let (c1,l1) = free [x1] in
     let (c2,l2) = free [x2] in
       ([Handle t (HD c1) (HD c2)],mk_Union l1 (Shift 1 l2))) /\
  (free [Call t ticks dest xs] =
     let (c1,l1) = free xs in
       ([Call t ticks dest c1],l1)) -/
def free : List exp → List exp × db_var_set
  | [] => ([],Empty)
  | [x] =>
    let (a,s) := free_sing x
    ([a],s)
  | x::y::xs =>
    let (a,s) := free_sing x
    let (bs,t) := free (y::xs)
    (a::bs,mk_Union s t)
/- HOL4: Definition closed_def:
  closed x = isEmpty (db_to_set (SND (free [x]))) -/
def closed (x : exp) := sptree.isEmpty (db_to_set (free [x]).2)
/- HOL4: Definition insert_each_def:
  (insert_each p 0 g = g) /\
  (insert_each p (SUC n) (g1,g2) = insert_each (p+2) n (insert p () g1,g2)) -/
def insert_each {α : Type} (p : Nat) : Nat → num_set × α → num_set × α
  | 0,g => g
  | n+1,(s,a) => insert_each (p+2) n (sptree.insert p () s,a)
/- HOL4: Definition code_list_def:
  (code_list loc [] g = g) /\
  (code_list loc ((n,p)::xs) (g1,g2) =
     code_list (loc+2n) xs (g1,(loc+1,n,p)::g2)) -/
def code_list {α β γ : Type} (loc : Nat) : List (α × β) → γ × List (Nat × α × β) → γ × List (Nat × α × β)
  | [],g => g
  | (n,p)::xs,(a,b) => code_list (loc+2) xs (a,(loc+1,n,p)::b)
/- HOL4: Definition GENLIST_Var_def:
  GENLIST_Var t (i:num) n =
    if n = 0 then [] else
      GENLIST_Var t (i+1) (n-1:num) ++ [Var t (n-1)] -/
def GENLIST_Var (t : tra) (i : Nat) : Nat → List exp
  | 0 => []
  | n+1 => GENLIST_Var t (i+1) n ++ [Var t n]
/- HOL4: Definition calls_list_def:
  (calls_list t (i:num) loc [] = []) /\
  (calls_list t i loc ((n,_)::xs) =
     (n,Call t 0 (loc+1) (GENLIST_Var t 1 n))::
          calls_list t (i+1) (loc+2n) xs) -/
def calls_list {α : Type} (t : tra) (i loc : Nat) : List (Nat × α) → List (Nat × exp)
  | [] => []
  | (n,_)::xs => (n,Call t 0 (loc+1) (GENLIST_Var t 1 n))::calls_list t (i+1) (loc+2) xs

abbrev Aux.G := num_set × List (Nat × Nat × exp)
mutual
/- HOL4: Definition calls_sing_def:
  (calls_sing (Var t v) g =
     (Var t v,g)) /\
  (calls_sing (If t x1 x2 x3) g =
     let (e1,g) = calls_sing x1 g in
     let (e2,g) = calls_sing x2 g in
     let (e3,g) = calls_sing x3 g in
       (If t e1 e2 e3,g)) /\
  (calls_sing (Let t xs x2) g =
     let (e1,g) = calls_sing_list xs g in
     let (e2,g) = calls_sing x2 g in
       (Let t e1 e2,g)) /\
  (calls_sing (Raise t x1) g =
     let (e1,g) = calls_sing x1 g in
       (Raise t e1,g)) /\
  (calls_sing (Tick t x1) g =
     let (e1,g) = calls_sing x1 g in
       (Tick t e1,g)) /\
  (calls_sing (Handle t x1 x2) g =
     let (e1,g) = calls_sing x1 g in
     let (e2,g) = calls_sing x2 g in
       (Handle t e1 e2,g)) /\
  (calls_sing (Call t ticks dest xs) g =
     let (xs,g) = calls_sing_list xs g in
       (Call t ticks dest xs,g)) /\
  (calls_sing (Op t op xs) g =
     let (e1,g) = calls_sing_list xs g in
       (Op t op e1,g)) /\
  (calls_sing (App t loc_opt x xs) g =
     let (es,g) = calls_sing_list xs g in
     let (e1,g) = calls_sing x g in
     let loc = (case loc_opt of SOME loc => loc | NONE => 0) in
       if IS_SOME loc_opt /\ IS_SOME (lookup loc (FST g)) then
         if pure x then (Call t (LENGTH es) (loc+1) es,g) else
           (Let (t§0) (SNOC e1 es)
              (Call (t§1) (LENGTH es) (loc+1) (GENLIST_Var None 2 (LENGTH es))),g)
       else (App t loc_opt e1 es,g)) /\
  (calls_sing (Fn t loc_opt ws num_args x1) g =
     (* loc_opt ought to be SOME loc, with loc being EVEN *)
     let loc = (case loc_opt of SOME loc => loc | NONE => 0) in
     let new_g = insert_each loc 1 g in
     let (e1,new_g) = calls_sing x1 new_g in
     let new_g = (FST new_g,(loc+1,num_args,e1)::SND new_g) in
       (* Closedness is checked on the transformed program because
          the calls function can sometimes remove free variables. *)
       if closed (Fn t loc_opt ws num_args e1) then
         (Fn t loc_opt ws num_args
             (Call None 0 (loc+1) (GENLIST_Var None 1 num_args)),new_g)
       else
         let (e1,g) = calls_sing x1 g in
           (Fn t loc_opt ws num_args e1,g)) /\
  (calls_sing (Letrec t loc_opt ws fns x1) g =
     let loc = (case loc_opt of SOME loc => loc | NONE => 0) in
     let new_g = insert_each loc (LENGTH fns) g in
     let (fns1,new_g) = calls_sing_list (MAP SND fns) new_g in
       if EVERY2 (\(n,_) p. closed (Fn «» NONE NONE n p)) fns fns1 then
         let new_g = code_list loc (ZIP (MAP FST fns,fns1)) new_g in
         let (e1,g) = calls_sing x1 new_g in
           (Letrec t loc_opt ws (calls_list None 1 loc fns) e1,g)
       else
         let (fns1,g) = calls_sing_list (MAP SND fns) g in
         let (e1,g) = calls_sing x1 g in
           (Letrec t loc_opt ws (ZIP (MAP FST fns,fns1)) e1,g)) ∧

  (calls_sing_list [] g = ([],g)) /\
  (calls_sing_list ((x:closLang$exp)::xs) g =
     let (e1,g) = calls_sing x g in
     let (e2,g) = calls_sing_list xs g in
       (e1 :: e2,g)) -/
def calls_sing : exp → Aux.G → exp × Aux.G
  | .Var t v,g => (.Var t v,g)
  | .If t x y z,g =>
    let (a,g) := calls_sing x g
    let (b,g) := calls_sing y g
    let (c,g) := calls_sing z g
    (.If t a b c,g)
  | .Let t xs x,g =>
    let (a,g) := calls_sing_list xs g
    let (b,g) := calls_sing x g
    (.Let t a b,g)
  | .Raise t x,g =>
    let (a,g) := calls_sing x g
    (.Raise t a,g)
  | .Tick t x,g =>
    let (a,g) := calls_sing x g
    (.Tick t a,g)
  | .Handle t x y,g =>
    let (a,g) := calls_sing x g
    let (b,g) := calls_sing y g
    (.Handle t a b,g)
  | .Call t k l xs,g =>
    let (a,g) := calls_sing_list xs g
    (.Call t k l a,g)
  | .Op t o xs,g =>
    let (a,g) := calls_sing_list xs g
    (.Op t o a,g)
  | .App t p x xs,g =>
    let (es,g) := calls_sing_list xs g
    let (a,g) := calls_sing x g
    let l := p.getD 0
    if IS_SOME p ∧ IS_SOME (sptree.lookup l g.1) then
      if closLang.pure x then (.Call t es.length (l+1) es,g) else
      (.Let (t § 0) (es ++ [a]) (.Call (t § 1) es.length (l+1) (GENLIST_Var .None 2 es.length)),g)
    else (.App t p a es,g)
  | .Fn t p w n x,g =>
    let l := p.getD 0
    let (a,h) := calls_sing x (insert_each l 1 g)
    if closed (.Fn t p w n a) then
      (.Fn t p w n (.Call .None 0 (l+1) (GENLIST_Var .None 1 n)),h.1,(l+1,n,a)::h.2)
    else
      let (b,g) := calls_sing x g
      (.Fn t p w n b,g)
  | .Letrec t p w fs x,g =>
    let l := p.getD 0
    let (ys,h) := Aux.calls_fns fs (insert_each l fs.length g)
    if LIST_REL (fun z b => closed (.Fn (mlstring.mlit "") none none z.1 b)) fs ys then
      let (a,g) := calls_sing x (code_list l (ZIP (fs.map Prod.fst,ys)) h)
      (.Letrec t p w (calls_list .None 1 l fs) a,g)
    else
      let (zs,g) := Aux.calls_fns fs g
      let (a,g) := calls_sing x g
      (.Letrec t p w (ZIP (fs.map Prod.fst,zs)) a,g)
/- HOL4: calls_sing_list [] g = ([],g) -/
def calls_sing_list : List exp → Aux.G → List exp × Aux.G
  | [],g => ([],g)
  | x::xs,g =>
    let (a,g) := calls_sing x g
    let (b,g) := calls_sing_list xs g
    (a::b,g)
/- HOL4: calls_sing_list (MAP SND fns) g -/
def Aux.calls_fns : List (Nat × exp) → Aux.G → List exp × Aux.G
  | [],g => ([],g)
  | (_,x)::xs,g =>
    let (a,g) := calls_sing x g
    let (b,g) := Aux.calls_fns xs g
    (a::b,g)
end
/- HOL4: Definition calls_def:
  (calls [] g = ([],g)) /\
  (calls ((x:closLang$exp)::y::xs) g =
     let (e1,g) = calls [x] g in
     let (e2,g) = calls (y::xs) g in
       (e1 ++ e2,g)) /\
  (calls [Var t v] g =
     ([Var t v],g)) /\
  (calls [If t x1 x2 x3] g =
     let (e1,g) = calls [x1] g in
     let (e2,g) = calls [x2] g in
     let (e3,g) = calls [x3] g in
     let e1 = HD e1 in
     let e2 = HD e2 in
     let e3 = HD e3 in
       ([If t e1 e2 e3],g)) /\
  (calls [Let t xs x2] g =
     let (e1,g) = calls xs g in
     let (e2,g) = calls [x2] g in
     let e2 = HD e2 in
       ([Let t e1 e2],g)) /\
  (calls [Raise t x1] g =
     let (e1,g) = calls [x1] g in
     let e1 = HD e1 in
       ([Raise t e1],g)) /\
  (calls [Tick t x1] g =
     let (e1,g) = calls [x1] g in
     let e1 = HD e1 in
       ([Tick t e1],g)) /\
  (calls [Handle t x1 x2] g =
     let (e1,g) = calls [x1] g in
     let (e2,g) = calls [x2] g in
     let e1 = HD e1 in
     let e2 = HD e2 in
       ([Handle t e1 e2],g)) /\
  (calls [Call t ticks dest xs] g =
     let (xs,g) = calls xs g in
       ([Call t ticks dest xs],g)) /\
  (calls [Op t op xs] g =
     let (e1,g) = calls xs g in
       ([Op t op e1],g)) /\
  (calls [App t loc_opt x xs] g =
     let (es,g) = calls xs g in
     let (e1,g) = calls [x] g in
     let e1 = HD e1 in
     let loc = (case loc_opt of SOME loc => loc | NONE => 0) in
       if IS_SOME loc_opt /\ IS_SOME (lookup loc (FST g)) then
         if pure x then ([Call t (LENGTH es) (loc+1) es],g) else
           ([Let (t§0) (SNOC e1 es)
              (Call (t§1) (LENGTH es) (loc+1) (GENLIST_Var None 2 (LENGTH es)))],g)
       else ([App t loc_opt e1 es],g)) /\
  (calls [Fn t loc_opt ws num_args x1] g =
     (* loc_opt ought to be SOME loc, with loc being EVEN *)
     let loc = (case loc_opt of SOME loc => loc | NONE => 0) in
     let new_g = insert_each loc 1 g in
     let (e1,new_g) = calls [x1] new_g in
     let new_g = (FST new_g,(loc+1,num_args,HD e1)::SND new_g) in
       (* Closedness is checked on the transformed program because
          the calls function can sometimes remove free variables. *)
       if closed (Fn t loc_opt ws num_args (HD e1)) then
         ([Fn t loc_opt ws num_args
             (Call None 0 (loc+1) (GENLIST_Var None 1 num_args))],new_g)
       else
         let (e1,g) = calls [x1] g in
           ([Fn t loc_opt ws num_args (HD e1)],g)) /\
  (calls [Letrec t loc_opt ws fns x1] g =
     let loc = (case loc_opt of SOME loc => loc | NONE => 0) in
     let new_g = insert_each loc (LENGTH fns) g in
     let (fns1,new_g) = calls (MAP SND fns) new_g in
       if EVERY2 (\(n,_) p. closed (Fn «» NONE NONE n p)) fns fns1 then
         let new_g = code_list loc (ZIP (MAP FST fns,fns1)) new_g in
         let (e1,g) = calls [x1] new_g in
           ([Letrec t loc_opt ws (calls_list None 1 loc fns) (HD e1)],g)
       else
         let (fns1,g) = calls (MAP SND fns) g in
         let (e1,g) = calls [x1] g in
           ([Letrec t loc_opt ws (ZIP (MAP FST fns,fns1)) (HD e1)],g)) -/
def calls : List exp → Aux.G → List exp × Aux.G
  | [],g => ([],g)
  | [x],g =>
    let (a,g) := calls_sing x g
    ([a],g)
  | x::y::xs,g =>
    let (a,g) := calls_sing x g
    let (bs,g) := calls (y::xs) g
    (a::bs,g)
/- HOL4: Definition compile_def:
  compile F x = (x,(LN,[])) /\
  compile T x = let (xs,g) = calls x (LN,[]) in (xs,g) -/
def compile (d : Prop) (x : List exp) := if d then calls x (LN,[]) else (x,(LN,[]))
/- HOL4: Definition compile_inc_def:
  compile_inc d (e,xs) =
    let (ea, d1, new_code) = calls e (d,[]) in
      (d1, ea, add_metadata empty_metadata new_code) -/
def compile_inc {α : Type} (d : num_set) (p : List exp × α) :=
  let (ea,d1,code) := calls p.1 (d,[])
  (d1,ea,add_metadata empty_metadata code)
/- HOL4: Definition cond_call_compile_inc_def:
  cond_call_compile_inc do_it = if do_it then compile_inc else CURRY I -/
def cond_call_compile_inc (b : Prop) (d : num_set) (p : List exp × List (Nat × Nat × exp × metadata)) :=
  if b then compile_inc d p else (d,p)

/- HOL4: (∀e. free [e] = (λ(e,vs). ([e],vs)) $ free_sing e) ∧
  (∀es. free es = free_list es) -/
theorem free_sing_eq :
    (∀ e, free [e] = (fun (x,vs) => ([x],vs)) (free_sing e)) ∧
    (∀ es, free es = free_list es) := by
  constructor
  · intro e
    rfl
  · intro es
    induction es with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil =>
        by_cases hs : (free_sing x).2 = db_vars.Empty <;> simp [free, free_list, mk_Union, hs]
      | cons y ys => simp [free, free_list, ih]

/- HOL4: !xs ys l. (free xs = (ys,l)) ==> (LENGTH ys = LENGTH xs) -/
theorem free_LENGTH :
    ∀ xs ys l, free xs = (ys,l) → LENGTH ys = LENGTH xs := by
  intro xs ys l h
  rw [free_sing_eq.2 xs] at h
  have hfl : ∀ zs : List exp, LENGTH (free_list zs).1 = LENGTH zs := by
    intro zs
    induction zs with
    | nil => rfl
    | cons z zs ih => simp [free_list, ih]
  have hfst := congrArg Prod.fst h
  have hlen := congrArg (fun q : List exp => LENGTH q) hfst
  dsimp at hlen
  rw [hfl xs] at hlen
  exact hlen.symm

/- HOL4: (free [x] = (ys,l)) ==> ?y. ys = [y] -/
theorem free_SING :
    ∀ x ys l, free [x] = (ys,l) → ∃ y, ys = [y] := by
  intro x ys l h
  simp [free] at h
  exact ⟨(free_sing x).1, h.1.symm⟩

/- HOL4: LENGTH (FST (free fns)) = LENGTH fns -/
theorem LENGTH_FST_free :
    ∀ fns, LENGTH (free fns).1 = LENGTH fns := by
  intro fns
  exact free_LENGTH fns (free fns).1 (free fns).2 rfl

/- HOL4: [HD (FST (free [x1]))] = FST (free [x1]) -/
theorem HD_FST_free :
    ∀ x1, [HD (free [x1]).1] = (free [x1]).1 := by
  intro x1
  simp [free, HD]

/- HOL4: FST (free (x::xs)) = HD (FST (free [x])) :: FST (free xs) -/
theorem free_CONS :
    ∀ x xs, (free (x::xs)).1 = HD (free [x]).1 :: (free xs).1 := by
  intro x xs
  cases xs with
  | nil => simp [free, HD]
  | cons y ys => simp [free, HD]

/- HOL4: closed x = isEmpty (db_to_set (SND (free_sing x))) -/
theorem closed_eq :
    ∀ x, closed x ↔ sptree.isEmpty (db_to_set (free_sing x).2) := by
  intro x
  rfl

/- HOL4: !xs i x. i < LENGTH xs /\ (x = EL i xs) ==> MEM x xs -/
theorem EL_MEM_LEMMA {α : Type} [Nonempty α] :
    ∀ (xs : List α) i x, i < LENGTH xs ∧ x = EL i xs → MEM x xs := by
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro i x h
    cases i with
    | zero => rw [h.2]; simp [EL, HD]
    | succ i =>
      simp [EL, TL, LENGTH] at h
      apply List.mem_cons_of_mem a
      apply ih i x
      exact ⟨h.1, h.2⟩

/- HOL4: (∀e g. calls [e] g = (λ(e,rest). ([e], rest)) $ calls_sing e g) ∧
  (∀es g. calls es g = calls_sing_list es g) -/
theorem calls_sing_eq :
    (∀ e g, calls [e] g = (fun (x,rest) => ([x],rest)) (calls_sing e g)) ∧
    (∀ es g, calls es g = calls_sing_list es g) := by
  constructor
  · intro e g
    cases e <;> rfl
  · intro es g
    induction es generalizing g with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys => simp [calls, calls_sing_list, ih]

/- HOL4: compile F x = (x,(LN,[])) ∧
  compile T x = let (xs,g) = calls_sing_list x (LN,[]) in (xs,g) -/
theorem compile_eq :
    ∀ x, compile False x = (x,(LN,[])) ∧
      compile True x = (let (xs,g) := calls_sing_list x (LN,[])
                        (xs,g)) := by
  intro x
  simp [compile, calls_sing_eq.2]

/- HOL4: compile_inc d (e,xs) =
    let (ea, d1, new_code) = calls_sing_list e (d,[]) in
      (d1, ea, add_metadata empty_metadata new_code) -/
theorem compile_inc_eq {α : Type} (d : num_set) (e : List exp) (xs : α) :
    compile_inc d (e,xs) =
      (let (ea,d1,new_code) := calls_sing_list e (d,[])
       (d1,ea,add_metadata empty_metadata new_code)) := by
  simp [compile_inc, calls_sing_eq.2]

/- HOL4: ∀xs g0 ys g. calls xs g0 = (ys,g) ⇒ LENGTH ys = LENGTH xs -/
theorem calls_length :
    ∀ xs g0 ys g, calls xs g0 = (ys,g) → LENGTH ys = LENGTH xs := by
  intro xs g0 ys g h
  rw [calls_sing_eq.2 xs g0] at h
  have hlen : ∀ zs : List exp, ∀ g', LENGTH (calls_sing_list zs g').1 = LENGTH zs := by
    intro zs
    induction zs with
    | nil => intro g'; rfl
    | cons z zs ih => simp [calls_sing_list, ih]
  have hh := congrArg Prod.fst h
  dsimp at hh
  have hll := hlen xs g0
  have hxy := congrArg (fun q : List exp => LENGTH q) hh
  dsimp at hxy
  rw [hll] at hxy
  exact hxy.symm

/- HOL4: ∀x g0 ys g. calls [x] g0 = (ys,g) ⇒ ?y. ys = [y] -/
theorem calls_sing_thm :
    ∀ x g0 ys g, calls [x] g0 = (ys,g) → ∃ y, ys = [y] := by
  intro x g0 ys g h
  simp [calls] at h
  exact ⟨(calls_sing x g0).1, h.1.symm⟩

/- HOL4: compile x y = (a,b) ⇒ LENGTH y = LENGTH a -/
theorem compile_LENGTH :
    ∀ x y a b, compile x y = (a,b) → LENGTH y = LENGTH a := by
  intro x y a b h
  by_cases hx : x
  · simp [compile, hx] at h
    exact (calls_length y (LN,[]) a b h).symm
  · simp [compile, hx] at h
    exact congrArg LENGTH h.1

/- HOL4: clos_call$compile x [] = (a,g,b) ⇒ a =[] ∧ g = LN ∧ b = [] -/
theorem compile_nil :
    ∀ x a g b, compile x [] = (a,g,b) → a = [] ∧ g = LN ∧ b = [] := by
  intro x a g b h
  simp [compile, calls] at h
  rcases h with ⟨ha, hg, hb⟩
  exact ⟨ha, hg.symm, hb⟩

end clos_call
