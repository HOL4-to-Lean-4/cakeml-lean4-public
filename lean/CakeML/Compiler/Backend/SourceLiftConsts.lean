import CakeML.Prelude.SemanticsSizes
import CakeML.Semantics.Ast
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.SourceDce
import CakeML.Misc.Misc

noncomputable section
open Classical
namespace source_lift_consts
open HOL ast mlstring «namespace»

set_option maxHeartbeats 3000000
abbrev Names := fmap mlstring Unit
abbrev Ren := fmap mlstring mlstring
abbrev IdN := «namespace».id modN varN
abbrev Funs := List (varN × varN × exp)
abbrev Rows := List (pat × exp)
abbrev St := Nat × List dec × Names
/- HOL4: Definition str_empty_def:
  str_empty = (FEMPTY : mlstring |-> unit)
End -/
def str_empty : Names := FEMPTY
/- HOL4: Overload constant_prefix[local] = “strlit "constant_"” -/
abbrev constant_prefix := mlit "constant_"
/- HOL4: Definition bump_def:
  bump new_name n =
    if isPrefix constant_prefix new_name then
      MAX n (strlen new_name + 1)
    else n
End -/
def bump (s : mlstring) (n : Nat) :=
  if isPrefix constant_prefix s then max n (strlen s + 1) else n
/- HOL4: Definition bump_all_def:
  bump_all [] n = n ∧
  bump_all (x::xs) n = bump_all xs (bump x n)
End -/
def bump_all : List mlstring → Nat → Nat
  | [], n => n
  | x :: xs, n => bump_all xs (bump x n)
/- HOL4: Definition bump_pat_def:
  bump_pat n Pany = (n:num) ∧
  bump_pat n (Pvar vname) = bump vname n ∧
  bump_pat n (Plit l) = n ∧
  bump_pat n (Pref p) = bump_pat n p ∧
  bump_pat n (Pas p x) = bump_pat (bump x n) p ∧
  bump_pat n (Ptannot p y) = bump_pat n p ∧
  bump_pat n (Pcon _ ps) = bump_pats n ps ∧
  bump_pats n [] = n ∧
  bump_pats n (p::ps) = bump_pats (bump_pat n p) ps
End -/
mutual
def bump_pat (n : Nat) : pat → Nat
  | Pvar x => bump x n
  | Pref p | Ptannot p _ => bump_pat n p
  | Pas p x => bump_pat (bump x n) p
  | Pcon _ ps => bump_pats n ps
  | _ => n
def bump_pats (n : Nat) : List pat → Nat
  | [] => n
  | p::ps => bump_pats (bump_pat n p) ps
end
/- HOL4: Definition delete_all_def:
  delete_all [] s = s ∧
  delete_all (n::ns) s = fdomsub (delete_all ns s) (n:mlstring)
End -/
def delete_all {α : Type} : List mlstring → fmap mlstring α → fmap mlstring α
  | [], s => s
  | n :: ns, s => fdomsub (delete_all ns s) n
/- HOL4: Datatype:
  lift_tree = Lift exp (mlstring |-> unit) bool (lift_tree list)
End -/
inductive lift_tree where
  | Lift : exp → Names → Prop → List lift_tree → lift_tree
  deriving Nonempty
export lift_tree (Lift)
/- HOL4: Definition tree_exp_def:
  tree_exp (Lift e fvs value children) = e
End -/
def tree_exp : lift_tree → exp
  | Lift e _ _ _ => e
/- HOL4: Definition tree_fvs_def:
  tree_fvs (Lift e fvs value children) = fvs
End -/
def tree_fvs : lift_tree → Names
  | Lift _ s _ _ => s
/- HOL4: Definition tree_value_def:
  tree_value (Lift e fvs value children) = value
End -/
def tree_value : lift_tree → Prop
  | Lift _ _ b _ => b
/- HOL4: Definition bind_all_def:
  bind_all [] bound = bound ∧
  bind_all (x::xs) bound = bind_all xs (bound |+ ((x:mlstring),()))
End -/
def bind_all : List mlstring → Names → Names
  | [], b => b
  | x :: xs, b => bind_all xs (FUPDATE b (x,()))
/- HOL4: Definition maps_disjoint_def:
  maps_disjoint fvs bound ⇔ str_empty = DRESTRICT fvs (FDOM bound)
End -/
def maps_disjoint {α : Type} (s : Names) (b : fmap mlstring α) := str_empty = DRESTRICT s (FDOM b)
/- HOL4: Definition max_list_def:
  (max_list [] = 0) ∧
  (max_list (x::xs) = MAX x (max_list xs))
End -/
def max_list : List Nat → Nat
  | [] => 0
  | x :: xs => max x (max_list xs)
/- HOL4: Definition is_Fun_def:
  is_Fun (Fun _ _) = T ∧
  is_Fun _ = F
End -/
def is_Fun : exp → Prop
  | Fun _ _ => True
  | _ => False
/- HOL4: Definition annotate_exp_def:
  (annotate_exp (t:mlstring list) (ast$Lit l) =
     (Lift (Lit l) str_empty T [],0,str_empty)) ∧
  (annotate_exp t (Con cn es) =
     let (es1,n,fvs) = annotate_exps t es in
       (Lift (Con cn es) fvs (EVERY tree_value es1) es1,n,fvs)) ∧
  (annotate_exp t (Fun x e) =
     let (e1,n,fvs1) = annotate_exp t e in
     let fvs = fdomsub fvs1 x in
       (Lift (Fun x e) fvs T [e1],bump x n,fvs)) ∧
  (annotate_exp t (ast$Letrec funs e) =
     let names = MAP FST funs in
     let (funs1,n,fvs1) = annotate_funs t funs in
     let group_fvs = delete_all names fvs1 in
     let (e1,n',fvs) = annotate_exp t e in
       (Lift (Letrec funs e) group_fvs F (e1::funs1),
        bump_all names (MAX n n'),
        delete_all names (FUNION fvs fvs1))) ∧
  (annotate_exp t (Var x) =
     let fvs = case x of
               | Short vname => str_empty |+ (vname,())
               | _ => str_empty in
     let n = case x of Short vname => bump vname 0 | _ => 0 in
       (Lift (Var x) fvs F [],n,fvs)) ∧
  (annotate_exp t (ast$App op es) =
     let (es1,n,fvs) = annotate_exps t es in
       (Lift (App op es) fvs F es1,n,fvs)) ∧
  (annotate_exp t (Log lop e1 e2) =
     let (a,n1,fvs1) = annotate_exp t e1 in
     let (b,n2,fvs2) = annotate_exp t e2 in
     let fvs = FUNION fvs1 fvs2 in
       (Lift (Log lop e1 e2) fvs F [a;b],MAX n1 n2,fvs)) ∧
  (annotate_exp t (If e1 e2 e3) =
     let (a,n1,fvs1) = annotate_exp t e1 in
     let (b,n2,fvs2) = annotate_exp t e2 in
     let (c,n3,fvs3) = annotate_exp t e3 in
     let fvs = FUNION fvs1 (FUNION fvs2 fvs3) in
       (Lift (If e1 e2 e3) fvs F [a;b;c],MAX n1 (MAX n2 n3),fvs)) ∧
  (annotate_exp t (Let name e1 e2) =
     let (a,n1,fvs1) = annotate_exp t e1 in
     let (b,n2,fvs2) = annotate_exp t e2 in
     let fvs = FUNION fvs1
       (case name of NONE => fvs2 | SOME x => fdomsub fvs2 x) in
     let n = case name of NONE => MAX n1 n2 | SOME x => bump x (MAX n1 n2) in
       (Lift (Let name e1 e2) fvs F [a;b],n,fvs)) ∧
  (annotate_exp t (Raise e) =
     let (a,n,fvs) = annotate_exp t e in
       (Lift (Raise e) fvs F [a],n,fvs)) ∧
  (annotate_exp t (Mat e pes) =
     let (a,n,fvs) = annotate_exp t e in
     let (bs,n',fvs1) = annotate_pes t pes in
     let fvs = FUNION fvs fvs1 in
       (Lift (Mat e pes) fvs F (a::bs),MAX n n',fvs)) ∧
  (annotate_exp t (Handle e pes) =
     let (a,n,fvs) = annotate_exp t e in
     let (bs,n',fvs1) = annotate_pes t pes in
     let fvs = FUNION fvs fvs1 in
       (Lift (Handle e pes) fvs F (a::bs),MAX n n',fvs)) ∧
  (annotate_exp t (Tannot e _) = annotate_exp t e) ∧
  (annotate_exp t (Lannot e _) = annotate_exp t e) ∧
  (annotate_exp t (Assert e sa) =
     let (a,n,fvs) = annotate_exp t e in
       (Lift (Assert e sa) fvs F [a],n,fvs)) ∧
  (annotate_exp t (Open path e) =
     (Lift (Open path e) str_empty F [],0,str_empty)) ∧
  (annotate_exps t [] = ([],0,str_empty)) ∧
  (annotate_exps t (e::es) =
     let (e,n,fvs) = annotate_exp t e in
       if NULL es then ([e],n,fvs) else
         let (es,n',fvs1) = annotate_exps t es in
           (e::es,MAX n n',FUNION fvs fvs1)) ∧
  (annotate_pes t [] = ([],0,str_empty)) ∧
  (annotate_pes t ((p,e)::pes) =
     let (a,n,fvs) = annotate_exp t e in
     let fvs' = delete_all (pat_bindings p) fvs in
     let (bs,n',fvs1) = annotate_pes t pes in
       (a::bs,MAX (bump_pat n p) n',FUNION fvs' fvs1)) ∧
  (annotate_funs t [] = ([],0,str_empty)) ∧
  (annotate_funs t ((f,x,e)::funs) =
     let (a,n,fvs) = annotate_exp t e in
     let fvs' = fdomsub fvs x in
     let (bs,n',fvs1) = annotate_funs t funs in
       (a::bs,MAX (bump f (bump x n)) n',FUNION fvs' fvs1)) -/
mutual
def annotate_exp (t : List mlstring) : exp → lift_tree × Nat × Names
  | Lit l => (Lift (Lit l) str_empty True [],0,str_empty)
  | Con c es =>
    let (xs,n,s) := annotate_exps t es
    (Lift (Con c es) s (EVERY tree_value xs) xs,n,s)
  | Fun x e =>
    let (a,n,s) := annotate_exp t e
    let u := fdomsub s x
    (Lift (Fun x e) u True [a],bump x n,u)
  | Letrec fs e =>
    let ns := fs.map Prod.fst
    let (xs,n,s) := annotate_funs t fs
    let (a,m,u) := annotate_exp t e
    (Lift (Letrec fs e) (delete_all ns s) False (a::xs),bump_all ns (max n m),delete_all ns (FUNION u s))
  | Ident i =>
    let (s,n) := match i with
      | Short x => (FUPDATE str_empty (x,()),bump x 0)
      | _ => (str_empty,0)
    (Lift (Ident i) s False [],n,s)
  | App o es =>
    let (xs,n,s) := annotate_exps t es
    (Lift (App o es) s False xs,n,s)
  | Log l x y =>
    let (a,n,s) := annotate_exp t x
    let (b,m,u) := annotate_exp t y
    let f := FUNION s u
    (Lift (Log l x y) f False [a,b],max n m,f)
  | If x y z =>
    let (a,n,s) := annotate_exp t x
    let (b,m,u) := annotate_exp t y
    let (c,k,w) := annotate_exp t z
    let f := FUNION s (FUNION u w)
    (Lift (If x y z) f False [a,b,c],max n (max m k),f)
  | Let o x y =>
    let (a,n,s) := annotate_exp t x
    let (b,m,u) := annotate_exp t y
    let f := FUNION s (match o with | none => u | some v => fdomsub u v)
    let k := match o with | none => max n m | some v => bump v (max n m)
    (Lift (Let o x y) f False [a,b],k,f)
  | Raise e =>
    let (a,n,s) := annotate_exp t e
    (Lift (Raise e) s False [a],n,s)
  | Mat e ps =>
    let (a,n,s) := annotate_exp t e
    let (bs,m,u) := annotate_pes t ps
    let f := FUNION s u
    (Lift (Mat e ps) f False (a::bs),max n m,f)
  | Handle e ps =>
    let (a,n,s) := annotate_exp t e
    let (bs,m,u) := annotate_pes t ps
    let f := FUNION s u
    (Lift (Handle e ps) f False (a::bs),max n m,f)
  | Tannot e _ | Lannot e _ => annotate_exp t e
  | Assert e sa =>
    let (a,n,s) := annotate_exp t e
    (Lift (Assert e sa) s False [a],n,s)
  | Open p e => (Lift (Open p e) str_empty False [],0,str_empty)
def annotate_exps (t : List mlstring) : List exp → List lift_tree × Nat × Names
  | [] => ([],0,str_empty)
  | e::es =>
    let (a,n,s) := annotate_exp t e
    if es = [] then ([a],n,s) else
    let (xs,m,u) := annotate_exps t es
    (a::xs,max n m,FUNION s u)
def annotate_pes (t : List mlstring) : Rows → List lift_tree × Nat × Names
  | [] => ([],0,str_empty)
  | (p,e)::ps =>
    let (a,n,s) := annotate_exp t e
    let (xs,m,u) := annotate_pes t ps
    (a::xs,max (bump_pat n p) m,FUNION (delete_all (pat_bindings p) s) u)
def annotate_funs (t : List mlstring) : Funs → List lift_tree × Nat × Names
  | [] => ([],0,str_empty)
  | (f,x,e)::fs =>
    let (a,n,s) := annotate_exp t e
    let (xs,m,u) := annotate_funs t fs
    (a::xs,max (bump f (bump x n)) m,FUNION (fdomsub s x) u)
end
/- HOL4: Definition is_trivial_def:
  is_trivial (Con _ es) = NULL es ∧
  is_trivial (Lit l) =
    (case l of
     | IntLit i => -2**31 < i ∧ i < 2**31
     | Char c => T
     | Word8 b => T
     | _ => F) ∧
   is_trivial _ = F
End -/
def is_trivial : exp → Prop
  | Con _ es => es = []
  | Lit (IntLit i) => -(2^31) < i ∧ i < 2^31
  | Lit (.Char _) | Lit (Word8 _) => True
  | _ => False
/- HOL4: Definition make_name_def:
  make_name n =
    constant_prefix ^ implode (REPLICATE n #"_")
End -/
def make_name (n : Nat) := strcat constant_prefix (implode (List.replicate n (chr '_')))
/- HOL4: Definition is_shift_name_def:
  is_shift_name (Short (s:mlstring)) = MEM s [«<<»; «>>»; «~>>»] ∧
  is_shift_name (Long (m:mlstring) x) = is_shift_name x
End -/
def is_shift_name : IdN → Prop
  | Short s => s ∈ [mlit "<<",mlit ">>",mlit "~>>"]
  | Long _ i => is_shift_name i
/- HOL4: Definition is_word64_lit_def:
  is_word64_lit (Lit l) = (case l of Word64 _ => T | _ => F) ∧
  is_word64_lit _ = F
End -/
def is_word64_lit : exp → Prop
  | Lit (Word64 _) => True
  | _ => False
/- HOL4: Definition is_shift_call_def:
  is_shift_call (App op es) =
    (op = Opapp ∧ case es of [Var f; _] => is_shift_name f | _ => F) ∧
  is_shift_call _ = F
End -/
def is_shift_call : exp → Prop
  | App Opapp [Ident f,_] => is_shift_name f
  | _ => False
/- HOL4: Definition is_lit_shift_def:
  is_lit_shift op es ⇔
    case es of
    | [e1; e2] =>
        is_word64_lit e2 ∧
        (MEM op [Arith (Shift Lsl) (WordT W64); Arith (Shift Lsr) (WordT W64);
                 Arith (Shift Asr) (WordT W64); Arith (Shift Ror) (WordT W64)] ∨
         op = Opapp ∧ is_shift_call e1)
    | _ => F
End -/
def is_lit_shift (o : op) : List exp → Prop
  | [x,y] => is_word64_lit y ∧
    (o ∈ [Arith (Shift Lsl) (WordT W64),Arith (Shift Lsr) (WordT W64),
          Arith (Shift Asr) (WordT W64),Arith (Shift Ror) (WordT W64)] ∨ o = Opapp ∧ is_shift_call x)
  | _ => False
/- HOL4: Definition allow_lift_def:
  allow_lift op (es:exp list) ⇔
    op ≠ Equality ∧ ¬is_lit_shift op es
    (* TODO: make also flag Opapp of Var (Short "=") *)
End -/
def allow_lift (o : op) (es : List exp) := o ≠ Equality ∧ ¬ is_lit_shift o es
/- HOL4: Definition choose_name_def:
  choose_name (bound:mlstring |-> unit) x (n,ds,used) =
    if FLOOKUP used x = NONE ∧ FLOOKUP bound x = NONE then
      (x,(n,ds,used |+ (x,())))
    else
      let y = make_name n in
        (y,(n+1,ds,used |+ (x,()) |+ (y,())))
End -/
def choose_name {α : Type} (b : Names) (x : varN) (st : Nat × α × Names) :=
  let (n,ds,u) := st
  if FLOOKUP u x = none ∧ FLOOKUP b x = none then (x,n,ds,FUPDATE u (x,())) else
  let y := make_name n
  (y,n+1,ds,FUPDATE (FUPDATE u (x,())) (y,()))
/- HOL4: Definition choose_names_def:
  choose_names bound [] st = ([],st) ∧
  choose_names bound (x::xs) st =
    let (y,st) = choose_name bound x st in
    let (ys,st) = choose_names bound xs st in
      (y::ys,st)
End -/
def choose_names {α : Type} (b : Names) : List varN → Nat × α × Names → List varN × Nat × α × Names
  | [],s => ([],s)
  | x::xs,s =>
    let (y,t) := choose_name b x s
    let (ys,u) := choose_names b xs t
    (y::ys,u)
/- HOL4: Definition emit_dec_def:
  emit_dec d (n,ds,used) = (n,d::ds,used)
End -/
def emit_dec {α β γ : Type} (d : α) (s : β × List α × γ) := (s.1,d::s.2.1,s.2.2)
/- HOL4: Definition emit_value_def:
  emit_value e (n,ds,used) =
    let x = make_name n in
      (Var (Short x),
       (n+1,Dlet NoLocs (Pvar x) e::ds,used |+ (x,())))
End -/
def emit_value (e : exp) (st : St) : exp × St :=
  let (n,ds,u) := st
  let x := make_name n
  (Ident (Short x),n+1,Dlet NoLocs (Pvar x) e::ds,FUPDATE u (x,()))
/- HOL4: Definition rename_var_def:
  rename_var ren (Short (x:mlstring)) =
    (case FLOOKUP ren x of NONE => Short x | SOME y => Short y) ∧
  rename_var ren (Long (m:mlstring) x) = Long m x
End -/
def rename_var (r : Ren) : IdN → IdN
  | Short x => Short ((FLOOKUP r x).getD x)
  | Long m i => Long m i
/- HOL4: Datatype:
  lift_mode = KeepValue | LiftValues | LiftFunctions
End -/
inductive lift_mode where
  | KeepValue | LiftValues | LiftFunctions
  deriving Nonempty
export lift_mode (KeepValue LiftValues LiftFunctions)
/- HOL4: Definition lift_exp_def:
  (lift_exp mode bound ren st (Lift e fvs value children) =
     if value ∧ (mode = LiftValues ∨ (mode = LiftFunctions ∧ is_Fun e)) ∧
        maps_disjoint fvs bound ∧ ¬is_trivial e then
       let (e,st) = lower_exp LiftFunctions bound ren st (Lift e fvs value children) in
         emit_value e st
     else lower_exp mode bound ren st (Lift e fvs value children)) ∧
  (lower_exp mode bound ren st (Lift (Con cn es) fvs value children) =
     let (es,st) = lift_exps mode bound ren st children in
       (Con cn es,st)) ∧
  (lower_exp mode bound ren st (Lift (Fun x e) fvs value [body]) =
     let bound = bound |+ (x,()) in
     let ren = fdomsub ren x in
     let (e,st) =
       if is_Fun (tree_exp body) then lower_exp LiftValues bound ren st body
       else lift_exp LiftValues bound ren st body in
       (Fun x e,st)) ∧
  (lower_exp mode bound ren st
     (Lift (ast$Letrec funs e) fvs value (body::children)) =
     let names = MAP FST funs in
       if mode ≠ KeepValue ∧ maps_disjoint fvs bound then
         let (names1,st) = choose_names bound names st in
         let ren = ren |++ ZIP (names,names1) in
         let bound = delete_all names bound in
         (* Recursive names become declaration-level only after the group is
            emitted. Keep them local while processing its bodies, so nested
            closures cannot become forward references to the group. *)
         let (funs1,st) = lift_funs (bind_all names bound) ren st
           (ZIP (names1,MAP (FST o SND) funs)) children in
         let st = emit_dec (Dletrec NoLocs funs1) st in
           lift_exp mode bound ren st body
       else
         let bound = bind_all names bound in
         let ren = delete_all names ren in
         let (funs1,st) = lift_funs bound ren st
           (MAP (λ(f,x,e). (f,x)) funs) children in
         let (e,st) = lift_exp mode bound ren st body in
           (Letrec funs1 e,st)) ∧
  (lower_exp mode bound ren st (Lift (Var v) fvs value children) =
     (Var (rename_var ren v),st)) ∧
  (lower_exp mode bound ren st (Lift (ast$App op es) fvs value children) =
     let mode = if allow_lift op es then mode else KeepValue in
     let (es,st) = lift_exps mode bound ren st children in
       (App op es,st)) ∧
  (lower_exp mode bound ren st (Lift (Log lop e1 e2) fvs value [a;b]) =
     let (e1,st) = lift_exp mode bound ren st a in
     let (e2,st) = lift_exp mode bound ren st b in
       (Log lop e1 e2,st)) ∧
  (lower_exp mode bound ren st (Lift (If e1 e2 e3) fvs value [a;b;c]) =
     let (e1,st) = lift_exp mode bound ren st a in
     let (e2,st) = lift_exp mode bound ren st b in
     let (e3,st) = lift_exp mode bound ren st c in
       (If e1 e2 e3,st)) ∧
  (lower_exp mode bound ren st (Lift (Let (SOME x) e1 e2) fvs value [a;b]) =
     let rhs = tree_exp a in
     let rhs_fvs = tree_fvs a in
       if mode ≠ KeepValue ∧ is_Fun rhs ∧ maps_disjoint rhs_fvs bound then
         let (e1,st) = lower_exp mode bound ren st a in
         let (y,st) = choose_name bound x st in
         let st = emit_dec (Dlet NoLocs (Pvar y) e1) st in
           lift_exp mode (fdomsub bound x) (ren |+ (x,y)) st b
       else
         let (e1,st) = lift_exp mode bound ren st a in
         let (e2,st) = lift_exp mode (bound |+ (x,())) (fdomsub ren x) st b in
           (Let (SOME x) e1 e2,st)) ∧
  (lower_exp mode bound ren st (Lift (Let NONE e1 e2) fvs value [a;b]) =
     let (e1,st) = lift_exp mode bound ren st a in
     let (e2,st) = lift_exp mode bound ren st b in
       (Let NONE e1 e2,st)) ∧
  (lower_exp mode bound ren st (Lift (Raise e) fvs value [a]) =
     let (e,st) = lift_exp mode bound ren st a in
       (Raise e,st)) ∧
  (lower_exp mode bound ren st (Lift (Assert e sa) fvs value [a]) =
     lift_exp mode bound ren st a) ∧
  (lower_exp mode bound ren st (Lift (Mat e pes) fvs value (a::bs)) =
     let (e,st) = lift_exp mode bound ren st a in
     let (pes,st) = lift_pes mode bound ren st (MAP FST pes) bs in
       (Mat e pes,st)) ∧
  (lower_exp mode bound ren st (Lift (Handle e pes) fvs value (a::bs)) =
     let (e,st) = lift_exp mode bound ren st a in
     let (pes,st) = lift_pes mode bound ren st (MAP FST pes) bs in
       (Handle e pes,st)) ∧
  (lower_exp mode bound ren st (Lift e fvs value children) = (e,st)) ∧
  (lift_exps mode bound ren st [] = ([],st)) ∧
  (lift_exps mode bound ren st (a::bs) =
     let (e,st) = lift_exp mode bound ren st a in
     let (es,st) = lift_exps mode bound ren st bs in
       (e::es,st)) ∧
  (lift_pes mode bound ren st [] children = ([],st)) ∧
  (lift_pes mode bound ren st (p::ps) [] = ([],st)) ∧
  (lift_pes mode bound ren st (p::ps) (a::bs) =
     let names = pat_bindings p in
     let (e,st) = lift_exp mode (bind_all names bound) (delete_all names ren) st a in
     let (pes,st) = lift_pes mode bound ren st ps bs in
       ((p,e)::pes,st)) ∧
  (lift_funs bound ren st [] children = ([],st)) ∧
  (lift_funs bound ren st (f::fs) [] = ([],st)) ∧
  (lift_funs bound ren st ((f,x)::fs) (a::bs) =
     let bound1 = bound |+ (x,()) in
     let ren1 = fdomsub ren x in
     let (e,st) = if is_Fun (tree_exp a) then lower_exp LiftValues bound1 ren1 st a
                 else lift_exp LiftValues bound1 ren1 st a in
     let (funs,st) = lift_funs bound ren st fs bs in
       ((f,x,e)::funs,st)) -/
mutual
def lift_exp (m : lift_mode) (b : Names) (r : Ren) (s : St) : lift_tree → exp × St
  | Lift e f v cs =>
    if v ∧ (m = LiftValues ∨ (m = LiftFunctions ∧ is_Fun e)) ∧ maps_disjoint f b ∧ ¬ is_trivial e then
      let (x,t) := lower_exp LiftFunctions b r s (Lift e f v cs)
      emit_value x t
    else lower_exp m b r s (Lift e f v cs)
termination_by a => 2 * sizeOf a + 1
decreasing_by all_goals omega
def lower_exp (m : lift_mode) (b : Names) (r : Ren) (s : St) : lift_tree → exp × St
  | Lift (Con c _) _ _ cs =>
    let (xs,t) := lift_exps m b r s cs
    (Con c xs,t)
  | Lift (Fun x _) _ _ [a] =>
    let b' := FUPDATE b (x,())
    let r' := fdomsub r x
    let (e,t) := if is_Fun (tree_exp a) then lower_exp LiftValues b' r' s a else lift_exp LiftValues b' r' s a
    (Fun x e,t)
  | Lift (Letrec fs _) f _ (a::cs) =>
    let ns := fs.map Prod.fst
    if m ≠ KeepValue ∧ maps_disjoint f b then
      let (ys,t) := choose_names b ns s
      let r' := FUPDATE_LIST r (ZIP (ns,ys))
      let b' := delete_all ns b
      let (gs,u) := lift_funs (bind_all ns b') r' t (ZIP (ys,fs.map fun z => z.2.1)) cs
      lift_exp m b' r' (emit_dec (Dletrec NoLocs gs) u) a
    else
      let b' := bind_all ns b
      let r' := delete_all ns r
      let (gs,t) := lift_funs b' r' s (fs.map fun z => (z.1,z.2.1)) cs
      let (e,u) := lift_exp m b' r' t a
      (Letrec gs e,u)
  | Lift (Ident i) _ _ _ => (Ident (rename_var r i),s)
  | Lift (App o es) _ _ cs =>
    let (xs,t) := lift_exps (if allow_lift o es then m else KeepValue) b r s cs
    (App o xs,t)
  | Lift (Log l _ _) _ _ [a,c] =>
    let (x,t) := lift_exp m b r s a
    let (y,u) := lift_exp m b r t c
    (Log l x y,u)
  | Lift (If _ _ _) _ _ [a,c,d] =>
    let (x,t) := lift_exp m b r s a
    let (y,u) := lift_exp m b r t c
    let (z,w) := lift_exp m b r u d
    (If x y z,w)
  | Lift (Let (some x) _ _) _ _ [a,c] =>
    if m ≠ KeepValue ∧ is_Fun (tree_exp a) ∧ maps_disjoint (tree_fvs a) b then
      let (e,t) := lower_exp m b r s a
      let (y,u) := choose_name b x t
      lift_exp m (fdomsub b x) (FUPDATE r (x,y)) (emit_dec (Dlet NoLocs (Pvar y) e) u) c
    else
      let (e,t) := lift_exp m b r s a
      let (g,u) := lift_exp m (FUPDATE b (x,())) (fdomsub r x) t c
      (Let (some x) e g,u)
  | Lift (Let none _ _) _ _ [a,c] =>
    let (x,t) := lift_exp m b r s a
    let (y,u) := lift_exp m b r t c
    (Let none x y,u)
  | Lift (Raise _) _ _ [a] =>
    let (x,t) := lift_exp m b r s a
    (Raise x,t)
  | Lift (Assert _ _) _ _ [a] => lift_exp m b r s a
  | Lift (Mat _ ps) _ _ (a::cs) =>
    let (x,t) := lift_exp m b r s a
    let (ys,u) := lift_pes m b r t (ps.map Prod.fst) cs
    (Mat x ys,u)
  | Lift (Handle _ ps) _ _ (a::cs) =>
    let (x,t) := lift_exp m b r s a
    let (ys,u) := lift_pes m b r t (ps.map Prod.fst) cs
    (Handle x ys,u)
  | Lift e _ _ _ => (e,s)
termination_by a => 2 * sizeOf a
decreasing_by all_goals simp <;> omega
def lift_exps (m : lift_mode) (b : Names) (r : Ren) (s : St) : List lift_tree → List exp × St
  | [] => ([],s)
  | a::cs =>
    let (x,t) := lift_exp m b r s a
    let (ys,u) := lift_exps m b r t cs
    (x::ys,u)
termination_by cs => 2 * sizeOf cs
decreasing_by all_goals simp <;> omega
def lift_pes (m : lift_mode) (b : Names) (r : Ren) (s : St) : List pat → List lift_tree → Rows × St
  | p::ps,a::cs =>
    let ns := pat_bindings p
    let (x,t) := lift_exp m (bind_all ns b) (delete_all ns r) s a
    let (ys,u) := lift_pes m b r t ps cs
    ((p,x)::ys,u)
  | _,_ => ([],s)
termination_by _ cs => 2 * sizeOf cs
decreasing_by all_goals simp <;> omega
def lift_funs (b : Names) (r : Ren) (s : St) : List (varN × varN) → List lift_tree → Funs × St
  | (f,x)::fs,a::cs =>
    let b' := FUPDATE b (x,())
    let r' := fdomsub r x
    let (e,t) := if is_Fun (tree_exp a) then lower_exp LiftValues b' r' s a else lift_exp LiftValues b' r' s a
    let (ys,u) := lift_funs b r t fs cs
    ((f,x,e)::ys,u)
  | _,_ => ([],s)
termination_by _ cs => 2 * sizeOf cs
decreasing_by all_goals simp <;> omega
end
/- HOL4: Definition make_local_def:
  make_local ds d = if NULL ds then d else Dlocal (REVERSE ds) [d]
End -/
def make_local (ds : List dec) (d : dec) := if ds = [] then d else Dlocal ds.reverse [d]
/- HOL4: Definition compile_dec_def:
  compile_dec (Dlet l p e) =
    (if ¬source_dce$no_Open e then Dlet l p e else
     let (a,n,fvs) = annotate_exp [] e in
     let st = (bump_pat n p,[],bind_all (pat_bindings p) fvs) in
     let (e,n,ds,used) = lower_exp KeepValue str_empty FEMPTY st a in
       make_local ds (Dlet l p e)) ∧
  compile_dec (Dletrec l funs) =
    (if ¬EVERY (λ(f,x,e). source_dce$no_Open e) funs then Dletrec l funs else
     let names = MAP FST funs in
     let (trees,n,fvs) = annotate_funs [] funs in
     let st = (n,[],bind_all names fvs) in
     let (funs,n,ds,used) = lift_funs (bind_all names str_empty) FEMPTY st
       (MAP (λ(f,x,e). (f,x)) funs) trees in
       make_local ds (Dletrec l funs)) ∧
  compile_dec (Dtype l tds) = Dtype l tds ∧
  compile_dec (Dtabbrev l x y z) = Dtabbrev l x y z ∧
  compile_dec (Dexn l x y) = Dexn l x y ∧
  compile_dec (Denv v) = Denv v ∧
  compile_dec (Dopen l path) = Dopen l path ∧
  compile_dec (Dmod m ds) = Dmod m (compile_decs ds) ∧
  compile_dec (Dlocal xs ys) = Dlocal (compile_decs xs) (compile_decs ys) ∧
  compile_decs [] = [] ∧
  compile_decs (d::ds) = compile_dec d :: compile_decs ds -/
mutual
def compile_dec : dec → dec
  | Dlet l p e =>
    if ¬ source_dce.no_Open e then Dlet l p e else
    let (a,n,f) := annotate_exp [] e
    let s := (bump_pat n p,[],bind_all (pat_bindings p) f)
    let (x,_,ds,_) := lower_exp KeepValue str_empty FEMPTY s a
    make_local ds (Dlet l p x)
  | Dletrec l fs =>
    if ¬ EVERY (fun z => source_dce.no_Open z.2.2) fs then Dletrec l fs else
    let ns := fs.map Prod.fst
    let (cs,n,f) := annotate_funs [] fs
    let s := (n,[],bind_all ns f)
    let (gs,_,ds,_) := lift_funs (bind_all ns str_empty) FEMPTY s (fs.map fun z => (z.1,z.2.1)) cs
    make_local ds (Dletrec l gs)
  | Dmod m ds => Dmod m (compile_decs ds)
  | Dlocal ls ds => Dlocal (compile_decs ls) (compile_decs ds)
  | d => d
def compile_decs : List dec → List dec
  | [] => []
  | d::ds => compile_dec d :: compile_decs ds
end
/- HOL4: Definition map_eq_def:
  map_eq (map1:'a |-> 'b) (map2:'a |-> 'b) ⇔ map1 = map2
End -/
def map_eq {α β : Type} (a b : fmap α β) := a = b


/- HOL4: ∀a0 a1 a2 a3 f. lift_tree_CASE (Lift a0 a1 a2 a3) f = f a0 a1 a2 a3 -/
abbrev lift_tree_CASE {α : Type} (x : lift_tree) :=
  @lift_tree.casesOn (fun _ => α) x

/- HOL4: ∀a0 a1 a2 a3.
    lift_tree_size (Lift a0 a1 a2 a3) =
    1 + (exp_size a0 + (fmap_size (λk. 0) (λv. 1 + one_size v) a1 + (bool_size a2 + list_size lift_tree_size a3))) -/
mutual
def lift_tree_size : lift_tree → Nat
  | .Lift a0 a1 a2 a3 => 1 + (exp_size a0 + (fmap_size (fun k => 0) (fun v => 1 + one_size v) a1 + (bool_size a2 + lift_tree_list_size a3)))
def lift_tree_list_size : List lift_tree → Nat
  | [] => 0
  | x::xs => 1 + lift_tree_size x + lift_tree_list_size xs
end

/- HOL4: ∀x v0 v1 v2.
    (case x of KeepValue => v0 | LiftValues => v1 | LiftFunctions => v2) =
    (λm. if m < 1 then v0 else if m = 1 then v1 else v2) (lift_mode2num x) -/
abbrev lift_mode_CASE {α : Type} (x : lift_mode) :=
  @lift_mode.casesOn (fun _ => α) x

/- HOL4: ∀x. lift_mode_size x = 0 -/
def lift_mode_size : lift_mode → Nat
  | _ => 0

/- HOL4: lift_mode2num KeepValue = 0 ∧ lift_mode2num LiftValues = 1 ∧ lift_mode2num LiftFunctions = 2 -/
def lift_mode2num : lift_mode → Nat
  | .KeepValue => 0
  | .LiftValues => 1
  | .LiftFunctions => 2

/- HOL4: source_lift_consts$num2lift_mode beyond the enumerated range -/
opaque num2lift_mode_unspec : Nat → lift_mode := fun _ => .KeepValue

/- HOL4: num2lift_mode 0 = KeepValue ∧
  num2lift_mode 1 = LiftValues ∧
  num2lift_mode 2 = LiftFunctions -/
def num2lift_mode : Nat → lift_mode
  | 0 => .KeepValue
  | 1 => .LiftValues
  | 2 => .LiftFunctions
  | n => num2lift_mode_unspec n

/- HOL4: source_lift_consts$lift_tree_CONS representation type -/
private abbrev lift_tree_repr :=
  (exp × Names × Prop × List lift_tree)

/- HOL4: source_lift_consts$lift_tree_CONS -/
opaque lift_tree_CONS : lift_tree_repr → lift_tree := fun
    | (x0, x1, x2, x3) => .Lift x0 x1 x2 x3
/- HOL4: annotate_exp t x = (e,n,fv1) ∧
  annotate_exps t xs = (es,n',fv2) ⇒
  ∃fvs.
    annotate_exps t (x::xs) = (e::es, MAX n n', fvs) ∧
    map_eq fvs (FUNION fv1 fv2) -/
theorem annotate_exps_CONS :
    ∀ t x e n fv1 xs es n' fv2,
    annotate_exp t x = (e,n,fv1) ∧
      annotate_exps t xs = (es,n',fv2) →
      ∃ fvs,
        annotate_exps t (x::xs) = (e::es, max n n', fvs) ∧
        map_eq fvs (FUNION fv1 fv2) := by
  rintro t x e n a xs es m b ⟨h,g⟩
  rw [annotate_exps,h]
  cases xs with
  | nil =>
    rw [annotate_exps] at g
    cases g
    refine ⟨a,by simp,?_⟩
    unfold map_eq
    cases a with
    | mk l f =>
      simp [FUNION,str_empty,FEMPTY]; funext x; cases l x <;> rfl
  | cons y ys => exact ⟨_,by simp [g],rfl⟩

/- HOL4: map_eq a b ∧
  map_eq b c ⇒
  map_eq a c -/
theorem map_eq_trans {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (a b c : fmap α β), map_eq a b ∧
      map_eq b c →
      map_eq a c := by
  exact fun _ _ _ h => Eq.trans h.1 h.2

/- HOL4: map_eq a a' ∧
  map_eq b b' ∧
  map_eq a' b' ⇒
  map_eq a b -/
theorem map_eq_cong {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (a a' b b' : fmap α β), map_eq a a' ∧
      map_eq b b' ∧
      map_eq a' b' →
      map_eq a b := by
  unfold map_eq; intros; grind

/- HOL4: ∀xs' xn xfvs.
  annotate_exps t xs = (xs',xn,xfvs) ∧
  annotate_exps t ys = (ys',yn,yfvs) ⇒
  ∃fvs.
    annotate_exps t (xs ++ ys) = (xs'++ys', MAX xn yn, fvs) ∧
    map_eq fvs (FUNION xfvs yfvs) -/
theorem annotate_exps_APPEND :
    ∀ t xs ys ys' yn yfvs, ∀ xs' xn xfvs,
      annotate_exps t xs = (xs',xn,xfvs) ∧
      annotate_exps t ys = (ys',yn,yfvs) →
      ∃ fvs,
        annotate_exps t (xs ++ ys) = (xs'++ys', max xn yn, fvs) ∧
        map_eq fvs (FUNION xfvs yfvs) := by
  intro t xs ys ys' yn yf xs' xn xf
  induction xs generalizing xs' xn xf with
  | nil =>
    rintro ⟨h,g⟩
    rw [annotate_exps] at h; cases h
    exact ⟨yf,by simpa using g,rfl⟩
  | cons x xs ih =>
    rintro ⟨h,g⟩
    generalize ha : annotate_exp t x = a
    generalize hb : annotate_exps t xs = b
    obtain ⟨e,n,s⟩ := a; obtain ⟨es,m,u⟩ := b
    obtain ⟨_,q,rfl⟩ := annotate_exps_CONS t x e n s xs es m u ⟨ha,hb⟩
    rw [q] at h; cases h
    obtain ⟨_,r,rfl⟩ := ih _ _ _ ⟨hb,g⟩
    obtain ⟨_,v,rfl⟩ := annotate_exps_CONS t x e n s (xs++ys) _ _ _ ⟨ha,r⟩
    refine ⟨_, by simpa [Nat.max_assoc] using v, ?_⟩
    simp [map_eq,FUNION]
    funext k; cases s.look k <;> rfl

/- HOL4: FUNION (f1 : 'a |-> unit) (f2 : 'a |-> unit) =
  FUNION f2 f1 -/
theorem FUNION_UNIT_COMM {α : Type} [Nonempty α] :
    ∀ (f1 f2 : fmap α Unit), FUNION f1 f2 =
      FUNION f2 f1 := by
  intro a b
  simp [FUNION]
  funext k
  cases a.look k <;> cases b.look k <;> rfl

/- HOL4: ∀es t es' n fvs.
  annotate_exps t es = (es',n,fvs) ⇒
  ∃fvs'.
    annotate_exps t (REVERSE es) = (REVERSE es', n, fvs') ∧
    map_eq fvs fvs' -/
theorem annotate_exps_REVERSE :
    ∀ es t es' n fvs,
      annotate_exps t es = (es',n,fvs) →
      ∃ fvs',
        annotate_exps t (REVERSE es) = (REVERSE es', n, fvs') ∧
        map_eq fvs fvs' := by
  intro es t
  induction es with
  | nil =>
    intro es' n f h; rw [annotate_exps] at h; cases h; exact ⟨_,rfl,rfl⟩
  | cons x xs ih =>
    intro es' n f h
    generalize ha : annotate_exp t x = a
    generalize hb : annotate_exps t xs = b
    obtain ⟨e,k,s⟩ := a; obtain ⟨es,m,u⟩ := b
    obtain ⟨_,q,rfl⟩ := annotate_exps_CONS t x e k s xs es m u ⟨ha,hb⟩
    rw [q] at h; cases h
    obtain ⟨_,r,rfl⟩ := ih _ _ _ hb
    have v : annotate_exps t [x] = ([e],k,s) := by rw [annotate_exps,ha]; rfl
    obtain ⟨_,w,rfl⟩ := annotate_exps_APPEND t _ _ _ _ _ _ _ _ ⟨r,v⟩
    refine ⟨_,?_,FUNION_UNIT_COMM s u⟩
    simpa [REVERSE,Nat.max_comm] using w

end source_lift_consts
