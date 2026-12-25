import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DbVars

open Classical
noncomputable section
namespace clos_annotate
open HOL closLang db_vars backend_common
set_option maxHeartbeats 4000000

/- HOL4: Definition const_0_def:
  const_0 t = Op t (IntOp (Const 0)) [] -/
def const_0 (t : tra) := Op t (IntOp (Const 0)) []
/- HOL4: Definition no_overlap_def:
  (no_overlap 0 l <=> T) ∧
  (no_overlap (SUC n) l <=>
     if has_var n l then F else no_overlap n l) -/
def no_overlap : Nat → db_var_set → Prop
  | 0,_ => True
  | n+1,l => if has_var n l then False else no_overlap n l

mutual
/- HOL4: Definition alt_free_sing_def:
  (alt_free_sing (Var t v) = (Var t v, Var v)) /\
  (alt_free_sing (If t x1 x2 x3) =
     let (c1,l1) = alt_free_sing x1 in
     let (c2,l2) = alt_free_sing x2 in
     let (c3,l3) = alt_free_sing x3 in
       (If t c1 c2 c3,mk_Union l1 (mk_Union l2 l3))) /\
  (alt_free_sing (Let t xs x2) =
     let m = LENGTH xs in
     let (c2,l2) = alt_free_sing x2 in
       if no_overlap m l2 /\ EVERY pure xs then
         (Let t (REPLICATE m (const_0 t)) c2, Shift m l2)
       else
         let (c1,l1) = alt_free_list xs in
           (Let t c1 c2,mk_Union l1 (Shift (LENGTH xs) l2))) /\
  (alt_free_sing (Raise t x1) =
     let (c1,l1) = alt_free_sing x1 in
       (Raise t c1,l1)) /\
  (alt_free_sing (Tick t x1) =
     let (c1,l1) = alt_free_sing x1 in
       (Tick t c1,l1)) /\
  (alt_free_sing (Op t op xs) =
     let (c1,l1) = alt_free_list xs in
       (Op t op c1,l1)) /\
  (alt_free_sing (App t loc_opt x1 xs2) =
     let (c1,l1) = alt_free_sing x1 in
     let (c2,l2) = alt_free_list xs2 in
       (App t loc_opt c1 c2,mk_Union l1 l2)) /\
  (alt_free_sing (Fn t loc _ num_args x1) =
     let (c1,l1) = alt_free_sing x1 in
     let l2 = Shift num_args l1 in
       (Fn t loc (SOME (vars_to_list l2)) num_args c1,l2)) /\
  (alt_free_sing (Letrec t loc _ fns x1) =
     let m = LENGTH fns in
     let (c2,l2) = alt_free_sing x1 in
   (*  if no_overlap m l2 then
         ([Let t (REPLICATE m (const_0 t)) (HD c2)], Shift m l2)
       else  *)
     let res = alt_free_letrec m fns in
     let c1 = MAP FST res in
     let l1 = list_mk_Union (MAP SND res) in
       (Letrec t loc (SOME (vars_to_list l1)) c1 c2,
        mk_Union l1 (Shift (LENGTH fns) l2))) /\
  (alt_free_sing (Handle t x1 x2) =
     let (c1,l1) = alt_free_sing x1 in
     let (c2,l2) = alt_free_sing x2 in
       (Handle t c1 c2,mk_Union l1 (Shift 1 l2))) /\
  (alt_free_sing (Call t ticks dest xs) =
     let (c1,l1) = alt_free_list xs in
       (Call t ticks dest c1,l1)) ∧

  (alt_free_list [] = ([],Empty)) ∧
  (alt_free_list ((x:closLang$exp)::xs) =
     let (c1,l1) = alt_free_sing x in
     let (c2,l2) = alt_free_list xs in
       (c1 :: c2,mk_Union l1 l2)) ∧

  (alt_free_letrec m [] = []) ∧
  (alt_free_letrec m ((n,x)::rest) =
     let (c,l) = alt_free_sing x in
       ((n,c),Shift (n + m) l) :: alt_free_letrec m rest) -/
def alt_free_sing : exp → exp × db_var_set
  | .Var t v => (.Var t v, .Var v)
  | .If t x y z =>
    let (a,i) := alt_free_sing x
    let (b,j) := alt_free_sing y
    let (c,k) := alt_free_sing z
    (.If t a b c, mk_Union i (mk_Union j k))
  | .Let t xs y =>
    let (b,j) := alt_free_sing y
    let m := xs.length
    if no_overlap m j ∧ EVERY closLang.pure xs then
      (.Let t (List.replicate m (const_0 t)) b, Shift m j)
    else
      let (a,i) := alt_free_list xs
      (.Let t a b, mk_Union i (Shift m j))
  | .Raise t x =>
    let (a,i) := alt_free_sing x
    (.Raise t a,i)
  | .Tick t x =>
    let (a,i) := alt_free_sing x
    (.Tick t a,i)
  | .Op t o xs =>
    let (a,i) := alt_free_list xs
    (.Op t o a,i)
  | .App t l x xs =>
    let (a,i) := alt_free_sing x
    let (b,j) := alt_free_list xs
    (.App t l a b,mk_Union i j)
  | .Fn t l _ n x =>
    let (a,i) := alt_free_sing x
    let j := Shift n i
    (.Fn t l (some (vars_to_list j)) n a,j)
  | .Letrec t l _ fs x =>
    let (a,i) := alt_free_sing x
    let r := alt_free_letrec fs.length fs
    let j := list_mk_Union (r.map Prod.snd)
    (.Letrec t l (some (vars_to_list j)) (r.map Prod.fst) a,mk_Union j (Shift fs.length i))
  | .Handle t x y =>
    let (a,i) := alt_free_sing x
    let (b,j) := alt_free_sing y
    (.Handle t a b,mk_Union i (Shift 1 j))
  | .Call t k l xs =>
    let (a,i) := alt_free_list xs
    (.Call t k l a,i)
/- HOL4: alt_free_list [] = ([],Empty) -/
def alt_free_list : List exp → List exp × db_var_set
  | [] => ([],.Empty)
  | x::xs =>
    let (a,i) := alt_free_sing x
    let (b,j) := alt_free_list xs
    (a::b,mk_Union i j)
/- HOL4: alt_free_letrec m [] = [] -/
def alt_free_letrec (m : Nat) : List (Nat × exp) → List ((Nat × exp) × db_var_set)
  | [] => []
  | (n,x)::xs =>
    let (a,i) := alt_free_sing x
    ((n,a),Shift (n+m) i)::alt_free_letrec m xs
end
/- HOL4: Definition alt_free_def:
  (alt_free [] = ([],Empty)) /\
  (alt_free ((x:closLang$exp)::y::xs) =
     let (c1,l1) = alt_free [x] in
     let (c2,l2) = alt_free (y::xs) in
       (c1 ++ c2,mk_Union l1 l2)) /\
  (alt_free [Var t v] = ([Var t v], Var v)) /\
  (alt_free [If t x1 x2 x3] =
     let (c1,l1) = alt_free [x1] in
     let (c2,l2) = alt_free [x2] in
     let (c3,l3) = alt_free [x3] in
       ([If t (HD c1) (HD c2) (HD c3)],mk_Union l1 (mk_Union l2 l3))) /\
  (alt_free [Let t xs x2] =
     let m = LENGTH xs in
     let (c2,l2) = alt_free [x2] in
       if no_overlap m l2 /\ EVERY pure xs then
         ([Let t (REPLICATE m (const_0 t)) (HD c2)], Shift m l2)
       else
         let (c1,l1) = alt_free xs in
           ([Let t c1 (HD c2)],mk_Union l1 (Shift (LENGTH xs) l2))) /\
  (alt_free [Raise t x1] =
     let (c1,l1) = alt_free [x1] in
       ([Raise t (HD c1)],l1)) /\
  (alt_free [Tick t x1] =
     let (c1,l1) = alt_free [x1] in
       ([Tick t (HD c1)],l1)) /\
  (alt_free [Op t op xs] =
     let (c1,l1) = alt_free xs in
       ([Op t op c1],l1)) /\
  (alt_free [App t loc_opt x1 xs2] =
     let (c1,l1) = alt_free [x1] in
     let (c2,l2) = alt_free xs2 in
       ([App t loc_opt (HD c1) c2],mk_Union l1 l2)) /\
  (alt_free [Fn t loc _ num_args x1] =
     let (c1,l1) = alt_free [x1] in
     let l2 = Shift num_args l1 in
       ([Fn t loc (SOME (vars_to_list l2)) num_args (HD c1)],l2)) /\
  (alt_free [Letrec t loc _ fns x1] =
     let m = LENGTH fns in
     let (c2,l2) = alt_free [x1] in
   (*  if no_overlap m l2 then
         ([Let t (REPLICATE m (const_0 t)) (HD c2)], Shift m l2)
       else  *)
     let res = MAP (\(n,x). let (c,l) = alt_free [x] in
                              ((n,HD c),Shift (n + m) l)) fns in
     let c1 = MAP FST res in
     let l1 = list_mk_Union (MAP SND res) in
       ([Letrec t loc (SOME (vars_to_list l1)) c1 (HD c2)],
        mk_Union l1 (Shift (LENGTH fns) l2))) /\
  (alt_free [Handle t x1 x2] =
     let (c1,l1) = alt_free [x1] in
     let (c2,l2) = alt_free [x2] in
       ([Handle t (HD c1) (HD c2)],mk_Union l1 (Shift 1 l2))) /\
  (alt_free [Call t ticks dest xs] =
     let (c1,l1) = alt_free xs in
       ([Call t ticks dest c1],l1)) -/
def alt_free : List exp → List exp × db_var_set
  | [] => ([],Empty)
  | [x] =>
    let (a,s) := alt_free_sing x
    ([a],s)
  | x::y::xs =>
    let (a,s) := alt_free_sing x
    let (bs,t) := alt_free (y::xs)
    (a::bs,mk_Union s t)
/- HOL4: Definition get_var_def:
  get_var m l i v =
    if v < l then v else l + zlookup i (v - l) -/
def get_var {α : Type} (_m : α) (l : Nat) (i : num_map Nat) (v : Nat) :=
  if v < l then v else l + misc.zlookup i (v-l)
/- HOL4: Definition shifted_env_def:
  (shifted_env n [] = LN) /\
  (shifted_env n (x::xs) = insert x (n:num) (shifted_env (n+1) xs)) -/
def shifted_env (n : Nat) : List Nat → num_map Nat
  | [] => LN
  | x::xs => sptree.insert x n (shifted_env (n+1) xs)

mutual
/- HOL4: Definition shift_sing_def:
  (shift_sing (Var t v) m l i =
     Var t (get_var m l i v)) /\
  (shift_sing (If t x1 x2 x3) m l i =
     let c1 = shift_sing x1 m l i in
     let c2 = shift_sing x2 m l i in
     let c3 = shift_sing x3 m l i in
       (If t c1 c2 c3)) /\
  (shift_sing (Let t xs x2) m l i =
     let c1 = shift_list xs m l i in
     let c2 = shift_sing x2 m (l + LENGTH xs) i in
       (Let t c1 c2)) /\
  (shift_sing (Raise t x1) m l i =
     let (c1) = shift_sing x1 m l i in
       (Raise t c1)) /\
  (shift_sing (Tick t x1) m l i =
     let c1 = shift_sing x1 m l i in
       (Tick t c1)) /\
  (shift_sing (Op t op xs) m l i =
     let c1 = shift_list xs m l i in
       (Op t op c1)) /\
  (shift_sing (App t loc_opt x1 xs2) m l i =
     let c1 = shift_sing x1 m l i in
     let c2 = shift_list xs2 m l i in
       (App t loc_opt c1 c2)) /\
  (shift_sing (Fn t loc vs_opt num_args x1) m l i =
     let k = m + l in
     let vs = case vs_opt of NONE => [] | SOME vs => vs in
     let live = FILTER (\n. n < k) vs in
     let vars = MAP (get_var m l i) live in
     let c1 = shift_sing x1 k num_args (shifted_env 0 live) in
       (Fn t loc (SOME vars) num_args c1)) /\
  (shift_sing (Letrec t loc vsopt fns x1) m l i =
     let vs = case vsopt of NONE => [] | SOME x => x in
     let k = m + l in
     let live = FILTER (\n. n < k) vs in
     let vars = MAP (get_var m l i) live in
     let new_i = shifted_env 0 live in
     let fns_len = LENGTH fns in
     let cs = shift_letrec fns_len k new_i fns in
     let c1 = shift_sing x1 m (l + LENGTH fns) i in
       (Letrec t loc (SOME vars) cs c1)) /\
  (shift_sing (Handle t x1 x2) m l i =
     let c1 = shift_sing x1 m l i in
     let c2 = shift_sing x2 m (l+1) i in
       (Handle t c1 c2)) /\
  (shift_sing (Call t ticks dest xs) m l i =
     let c1 = shift_list xs m l i in
       (Call t ticks dest c1)) ∧

  (shift_list [] (m:num) (l:num) (i:num num_map) = []) /\
  (shift_list ((x:closLang$exp)::xs) m l i =
     let c1 = shift_sing x m l i in
     let c2 = shift_list xs m l i in
       (c1 :: c2:closLang$exp list)) ∧

  (shift_letrec fns_len k new_i [] = []) ∧
  (shift_letrec fns_len k new_i ((n,x)::rest) =
     let c = shift_sing x k (n + fns_len) new_i in
       (n,c) :: shift_letrec fns_len k new_i rest) -/
def shift_sing : exp → Nat → Nat → num_map Nat → exp
  | .Var t v,m,l,i => .Var t (get_var m l i v)
  | .If t x y z,m,l,i => .If t (shift_sing x m l i) (shift_sing y m l i) (shift_sing z m l i)
  | .Let t xs y,m,l,i => .Let t (shift_list xs m l i) (shift_sing y m (l+xs.length) i)
  | .Raise t x,m,l,i => .Raise t (shift_sing x m l i)
  | .Tick t x,m,l,i => .Tick t (shift_sing x m l i)
  | .Op t o xs,m,l,i => .Op t o (shift_list xs m l i)
  | .App t p x xs,m,l,i => .App t p (shift_sing x m l i) (shift_list xs m l i)
  | .Fn t p vs n x,m,l,i =>
    let live := FILTER (fun a => a < m+l) (vs.getD [])
    .Fn t p (some (live.map (get_var m l i))) n (shift_sing x (m+l) n (shifted_env 0 live))
  | .Letrec t p vs fs x,m,l,i =>
    let live := FILTER (fun a => a < m+l) (vs.getD [])
    .Letrec t p (some (live.map (get_var m l i))) (shift_letrec fs.length (m+l) (shifted_env 0 live) fs)
      (shift_sing x m (l+fs.length) i)
  | .Handle t x y,m,l,i => .Handle t (shift_sing x m l i) (shift_sing y m (l+1) i)
  | .Call t k d xs,m,l,i => .Call t k d (shift_list xs m l i)
/- HOL4: shift_list [] m l i = [] -/
def shift_list : List exp → Nat → Nat → num_map Nat → List exp
  | [],_,_,_ => []
  | x::xs,m,l,i => shift_sing x m l i :: shift_list xs m l i
/- HOL4: shift_letrec fns_len k new_i [] = [] -/
def shift_letrec (len k : Nat) (i : num_map Nat) : List (Nat × exp) → List (Nat × exp)
  | [] => []
  | (n,x)::xs => (n,shift_sing x k (n+len) i)::shift_letrec len k i xs
end
/- HOL4: Definition shift_def:
  (shift [] (m:num) (l:num) (i:num num_map) = []) /\
  (shift ((x:closLang$exp)::y::xs) m l i =
     let c1 = shift [x] m l i in
     let c2 = shift (y::xs) m l i in
       (c1 ++ c2:closLang$exp list)) /\
  (shift [Var t v] m l i =
     [Var t (get_var m l i v)]) /\
  (shift [If t x1 x2 x3] m l i =
     let c1 = shift [x1] m l i in
     let c2 = shift [x2] m l i in
     let c3 = shift [x3] m l i in
       ([If t (HD c1) (HD c2) (HD c3)])) /\
  (shift [Let t xs x2] m l i =
     let c1 = shift xs m l i in
     let c2 = shift [x2] m (l + LENGTH xs) i in
       ([Let t c1 (HD c2)])) /\
  (shift [Raise t x1] m l i =
     let (c1) = shift [x1] m l i in
       ([Raise t (HD c1)])) /\
  (shift [Tick t x1] m l i =
     let c1 = shift [x1] m l i in
       ([Tick t (HD c1)])) /\
  (shift [Op t op xs] m l i =
     let c1 = shift xs m l i in
       ([Op t op c1])) /\
  (shift [App t loc_opt x1 xs2] m l i =
     let c1 = shift [x1] m l i in
     let c2 = shift xs2 m l i in
       ([App t loc_opt (HD c1) c2])) /\
  (shift [Fn t loc vs_opt num_args x1] m l i =
     let k = m + l in
     let vs = case vs_opt of NONE => [] | SOME vs => vs in
     let live = FILTER (\n. n < k) vs in
     let vars = MAP (get_var m l i) live in
     let c1 = shift [x1] k num_args (shifted_env 0 live) in
       ([Fn t loc (SOME vars) num_args (HD c1)])) /\
  (shift [Letrec t loc vsopt fns x1] m l i =
     let vs = case vsopt of NONE => [] | SOME x => x in
     let k = m + l in
     let live = FILTER (\n. n < k) vs in
     let vars = MAP (get_var m l i) live in
     let new_i = shifted_env 0 live in
     let fns_len = LENGTH fns in
     let cs = MAP (\(n,x). let c = shift [x] k (n + fns_len) new_i in
                             (n,HD c)) fns in
     let c1 = shift [x1] m (l + LENGTH fns) i in
       ([Letrec t loc (SOME vars) cs (HD c1)])) /\
  (shift [Handle t x1 x2] m l i =
     let c1 = shift [x1] m l i in
     let c2 = shift [x2] m (l+1) i in
       ([Handle t (HD c1) (HD c2)])) /\
  (shift [Call t ticks dest xs] m l i =
     let c1 = shift xs m l i in
       ([Call t ticks dest c1])) -/
def shift : List exp → Nat → Nat → num_map Nat → List exp
  | [],_,_,_ => []
  | [x],m,l,i => [shift_sing x m l i]
  | x::y::xs,m,l,i => shift_sing x m l i :: shift (y::xs) m l i
/- HOL4: Definition annotate_def:
  annotate arity xs = shift (FST (alt_free xs)) 0 arity LN -/
def annotate (arity : Nat) (xs : List exp) := shift (alt_free xs).1 0 arity LN
/- HOL4: Definition compile_def:
  compile prog =
    MAP (λ(n,args,exp,md). (n,args, HD (annotate args [exp]), md)) prog -/
def compile {α β : Type} (prog : List (α × Nat × exp × β)) :=
  prog.map fun (n,args,x,md) => (n,args,HD (annotate args [x]),md)
/- HOL4: Definition compile_inc_def:
  compile_inc (e,aux) =
    (annotate 0 e,clos_annotate$compile aux) -/
def compile_inc {α β : Type} (p : List exp × List (α × Nat × exp × β)) :=
  (annotate 0 p.1,compile p.2)
/- HOL4: Definition annotate_sing_def:
  annotate_sing arity x = shift_sing (FST (alt_free_sing x)) 0 arity LN -/
def annotate_sing (arity : Nat) (x : exp) := shift_sing (alt_free_sing x).1 0 arity LN
/- HOL4: Definition annotate_list_def:
  annotate_list arity xs = shift_list (FST (alt_free_list xs)) 0 arity LN -/
def annotate_list (arity : Nat) (xs : List exp) := shift_list (alt_free_list xs).1 0 arity LN

/- HOL4: (∀e. alt_free [e] = (λ(e,dbs). [e], dbs) $ alt_free_sing e) ∧
  (∀es. alt_free es = alt_free_list es) ∧
  (∀m fns. EVERY (λ(n,e). alt_free [e] = (λ(e,dbs). [e], dbs) $ alt_free_sing e) fns ∧
           alt_free_letrec m fns =
           MAP (λ(n,x). let (c,l) = alt_free_sing x in
                          ((n,c),Shift (n + m) l)) fns) -/
theorem alt_free_sing_eq :
    (∀ e, alt_free [e] = (fun (x,d) => ([x],d)) (alt_free_sing e)) ∧
    (∀ es, alt_free es = alt_free_list es) ∧
    ∀ m (fns : List (Nat × exp)),
      EVERY (fun (_,e) => alt_free [e] = (fun (x,d) => ([x],d)) (alt_free_sing e)) fns ∧
      alt_free_letrec m fns =
        MAP (fun (n,x) => let (c,l) := alt_free_sing x
                          ((n,c),Shift (n + m) l)) fns := by
  have sing : ∀ e, alt_free [e] = (fun (x,d) => ([x],d)) (alt_free_sing e) := by
    intro e
    rfl
  refine ⟨sing, ?_, ?_⟩
  · intro es
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases es with
      | nil => simp [alt_free, alt_free_list, mk_Union_Empty]
      | cons e' es => simpa [alt_free, alt_free_list] using congrArg (fun p : List exp × db_var_set =>
          ((alt_free_sing e).1::p.1,mk_Union (alt_free_sing e).2 p.2)) ih
  · intro m fns
    induction fns with
    | nil => simp [EVERY, alt_free_letrec]
    | cons p ps ih =>
      rcases p with ⟨n,e⟩
      simpa [EVERY, sing, alt_free_letrec] using ih

/- HOL4: !xs. (case alt_free xs of (ys,s1) => (LENGTH xs = LENGTH ys)) -/
theorem alt_free_LENGTH_LEMMA :
    ∀ xs, match alt_free xs with | (ys,_) => LENGTH xs = LENGTH ys := by
  intro xs
  rw [alt_free_sing_eq.2.1]
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [alt_free_list] using congrArg Nat.succ ih

/- HOL4: !xs ys l. (alt_free xs = (ys,l)) ==> (LENGTH ys = LENGTH xs) -/
theorem alt_free_LENGTH :
    ∀xs ys l, alt_free xs = (ys,l) → LENGTH ys = LENGTH xs := by
  intro xs ys l h
  have hh := alt_free_LENGTH_LEMMA xs
  rw [h] at hh
  exact hh.symm

/- HOL4: (alt_free [x] = (ys,l)) ==> ?y. ys = [y] -/
theorem alt_free_SING (x : exp) (ys : List exp) (l : db_var_set) :
    alt_free [x] = (ys,l) → ∃y, ys = [y] := by
  intro h
  exact ⟨(alt_free_sing x).1, (congrArg Prod.fst h).symm⟩

/- HOL4: LENGTH (FST (alt_free fns)) = LENGTH fns -/
theorem LENGTH_FST_alt_free (fns : List exp) :
    LENGTH (Prod.fst (alt_free fns)) = LENGTH fns := by
  exact (alt_free_LENGTH_LEMMA fns).symm

/- HOL4: [HD (FST (alt_free [x1]))] = FST (alt_free [x1]) -/
theorem HD_FST_alt_free (x1 : exp) :
    [HD (Prod.fst (alt_free [x1]))] = Prod.fst (alt_free [x1]) := by
  simp [alt_free, HD]

/- HOL4: FST (alt_free (x::xs)) = HD (FST (alt_free [x])) :: FST (alt_free xs) -/
theorem alt_free_CONS (x : exp) (xs : List exp) :
    Prod.fst (alt_free (x::xs)) = HD (Prod.fst (alt_free [x]))::Prod.fst (alt_free xs) := by
  cases xs <;> simp [alt_free, HD]

/- HOL4: (∀e m l i. shift [e] m l i = [shift_sing e m l i]) ∧
  (∀es m l i. shift es m l i = shift_list es m l i) ∧
  (∀fns_len k new_i fns.
     EVERY (λ(n,e). shift [e] k (n + fns_len) new_i =
                    [shift_sing e k (n + fns_len) new_i]) fns ∧
     shift_letrec fns_len k new_i fns =
       MAP (λ(n,x). let c = shift_sing x k (n + fns_len) new_i in
                      (n,c)) fns) -/
theorem shift_sing_eq :
    (∀ e m l i, shift [e] m l i = [shift_sing e m l i]) ∧
    (∀ es m l i, shift es m l i = shift_list es m l i) ∧
    ∀ (fns_len k : Nat) new_i (fns : List (Nat × exp)),
      EVERY (fun (n,e) => shift [e] k (n + fns_len) new_i = [shift_sing e k (n + fns_len) new_i]) fns ∧
      shift_letrec fns_len k new_i fns =
        MAP (fun (n,x) => let c := shift_sing x k (n + fns_len) new_i
                          (n,c)) fns := by
  refine ⟨by intros; rfl, ?_, ?_⟩
  · intro es m l i
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases es with
      | nil => rfl
      | cons y ys => simpa [shift, shift_list] using congrArg (List.cons (shift_sing e m l i)) ih
  · intro len k i fs
    induction fs with
    | nil => simp [EVERY, shift_letrec]
    | cons p ps ih =>
      rcases p with ⟨n,e⟩
      simpa [EVERY, shift, shift_letrec] using ih

/- HOL4: !xs m l i. LENGTH (shift xs m l i) = LENGTH xs -/
theorem shift_LENGTH_LEMMA :
    ∀xs m l i, LENGTH (shift xs m l i) = LENGTH xs := by
  intro xs m l i
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simpa [shift] using congrArg Nat.succ ih

/- HOL4: !ys. (shift [x] m l i = ys) ==> ?y. ys = [y] -/
theorem shift_SING (x : exp) (m l : Nat) (i : num_map Nat) :
    ∃y, shift [x] m l i = [y] := by
  exact ⟨shift_sing x m l i,rfl⟩

/- HOL4: shift ((x:closLang$exp)::xs) m l i =
      let c1 = shift [x] m l i in
      let c2 = shift xs m l i in
        (HD c1 :: c2:closLang$exp list) -/
theorem shift_CONS (x : exp) (m l : Nat) (i : num_map Nat) (xs : List exp) :
    shift (x::xs) m l i =
      (let c1 := shift [x] m l i
       let c2 := shift xs m l i
       HD c1 :: c2) := by
  cases xs <;> rfl

/- HOL4: LENGTH (shift [x] m l i) = 1 ∧
  [HD (shift [x] m l i)] = shift [x] m l i -/
theorem HD_shift (x : exp) (m l : Nat) (i : num_map Nat) :
    LENGTH (shift [x] m l i) = 1 ∧ [HD (shift [x] m l i)] = shift [x] m l i := by
  exact ⟨rfl,rfl⟩

/- HOL4: annotate arity [e] = [annotate_sing arity e] ∧
  annotate arity es = annotate_list arity es -/
theorem annotate_sing_eq (arity : Nat) (e : exp) (es : List exp) :
    annotate arity [e] = [annotate_sing arity e] ∧ annotate arity es = annotate_list arity es := by
  constructor
  · rfl
  · simp only [annotate, annotate_list, alt_free_sing_eq.2.1, shift_sing_eq.2.1]

/- HOL4: compile prog =
    MAP (λ(n,args,exp,md). (n,args, annotate_sing args exp, md)) prog -/
theorem compile_eq {α β : Type} (prog : List (α × Nat × exp × β)) :
    compile prog = MAP (fun (n,args,exp,md) => (n,args,annotate_sing args exp,md)) prog := by
  rfl

/- HOL4: compile_inc (e,aux) =
    (annotate_list 0 e, clos_annotate$compile aux) -/
theorem compile_inc_eq {α β : Type} (e : List exp) (aux : List (α × Nat × exp × β)) :
    compile_inc (e,aux) = (annotate_list 0 e,compile aux) := by
  simp only [compile_inc, (annotate_sing_eq 0 (exp.Var tra.None 0) e).2]

end clos_annotate
