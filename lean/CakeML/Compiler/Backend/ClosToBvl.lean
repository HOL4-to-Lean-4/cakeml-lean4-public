import CakeML.Compiler.Backend.ClosMti
import CakeML.Compiler.Backend.ClosCall
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.ClosNumber
import CakeML.Compiler.Backend.ClosAnnotate
import CakeML.Compiler.Backend.BvlJump
import CakeML.Compiler.Backend.ClosLang

open Classical
noncomputable section
namespace clos_to_bvl
open HOL backend_common mlstring bvl
open closLang (const_part const op Con clos_prog)
set_option maxHeartbeats 4000000

/- HOL4: Overload PRIME[local] = “999983:num” -/
abbrev PRIME := 999983
/- HOL4: Definition part_hash_def:
  part_hash (Int i) = Num (ABS i) MOD PRIME ∧
  part_hash (Str s) =
    (mlstring$strlen s + 3 * SUM (MAP ORD (mlstring$explode s))) MOD PRIME ∧
  part_hash (W64 w) = (17 + w2n w) MOD PRIME ∧
  part_hash (Con t ns) = (18 + 5 * t + 7 * SUM ns) MOD PRIME -/
def part_hash : const_part → Nat
  | .Int i => i.natAbs % PRIME
  | .Str s => (strlen s + 3 * ((mlstring.explode s).map ORD).sum) % PRIME
  | .W64 w => (17 + w2n w) % PRIME
  | .Con t ns => (18+5*t+7*ns.sum) % PRIME

abbrev Aux.Table := spt (List (const_part × Nat))
/- HOL4: Definition add_part_def:
  add_part n p aux acc =
    let h = part_hash p in
      case lookup h aux of
      | NONE => (n+1n,n,insert h [(p,n)] aux,p::acc)
      | SOME bucket =>
          case ALOOKUP bucket p of
          | NONE => (n+1n,n,insert h ((p,n)::bucket) aux,p::acc)
          | SOME k => (n,k,aux,acc) -/
def add_part (n : Nat) (p : const_part) (tbl : Aux.Table) (acc : List const_part) :=
  let h := part_hash p
  let b := (sptree.lookup h tbl).getD []
  match ALOOKUP b p with
  | none => (n+1,n,sptree.insert h ((p,n)::b) tbl,p::acc)
  | some k => (n,k,tbl,acc)
mutual
/- HOL4: Definition add_parts_def:
  add_parts (ConstInt i) n aux acc = add_part n (Int i) aux acc ∧
  add_parts (ConstStr s) n aux acc = add_part n (Str s) aux acc ∧
  add_parts (ConstWord64 w) n aux acc = add_part n (W64 w) aux acc ∧
  add_parts (ConstCons t cs) n aux acc =
    (let (n, rs, aux, acc) = add_parts_list cs n aux acc in
       add_part n (Con (clos_tag_shift t) rs) aux acc) ∧
  add_parts_list [] n aux acc = (n,[],aux,acc) ∧
  add_parts_list (c::cs) n aux acc =
    let (n,r,aux,acc) = add_parts c n aux acc in
    let (n,rs,aux,acc) = add_parts_list cs n aux acc in
      (n,r::rs,aux,acc) -/
def add_parts : const → Nat → Aux.Table → List const_part → Nat × Nat × Aux.Table × List const_part
  | .ConstInt i,n,a,b => add_part n (.Int i) a b
  | .ConstStr s,n,a,b => add_part n (.Str s) a b
  | .ConstWord64 w,n,a,b => add_part n (.W64 w) a b
  | .ConstCons t cs,n,a,b =>
    let (n,rs,a,b) := add_parts_list cs n a b
    add_part n (.Con (clos_tag_shift t) rs) a b
/- HOL4: add_parts_list [] n aux acc = (n,[],aux,acc) -/
def add_parts_list : List const → Nat → Aux.Table → List const_part → Nat × List Nat × Aux.Table × List const_part
  | [],n,a,b => (n,[],a,b)
  | c::cs,n,a,b =>
    let (n,r,a,b) := add_parts c n a b
    let (n,rs,a,b) := add_parts_list cs n a b
    (n,r::rs,a,b)
end
/- HOL4: Definition compile_const_def:
  compile_const (ConstInt i) = IntOp (Const i) ∧
  compile_const (ConstStr s) = BlockOp (Build [Str s]) ∧
  compile_const (ConstWord64 w) = BlockOp (Build [W64 w]) ∧
  compile_const (ConstCons t cs) =
    if NULL cs then BlockOp (Cons (clos_tag_shift t)) else
      let (n, rs, aux, acc) = add_parts_list cs 0 LN [] in
        BlockOp (Build (REVERSE ((Con (clos_tag_shift t) rs)::acc))) -/
def compile_const : const → op
  | .ConstInt i => .IntOp (.Const i)
  | .ConstStr s => .BlockOp (.Build [.Str s])
  | .ConstWord64 w => .BlockOp (.Build [.W64 w])
  | .ConstCons t [] => .BlockOp (.Cons (clos_tag_shift t))
  | .ConstCons t cs =>
    let (_,rs,_,acc) := add_parts_list cs 0 LN []
    .BlockOp (.Build ((Con (clos_tag_shift t) rs)::acc).reverse)
/- HOL4: Definition max_app_limit_def:
  max_app_limit = 1000n -/
def max_app_limit := 1000
/- HOL4: Definition num_added_globals_def:
  num_added_globals = 1n -/
def num_added_globals := 1
/- HOL4: Definition partial_app_label_table_loc_def:
  partial_app_label_table_loc = 0n -/
def partial_app_label_table_loc := 0
/- HOL4: Definition compile_op_def[simp]:
  compile_op (BlockOp (Cons tag)) = BlockOp (Cons (clos_tag_shift tag)) ∧
  compile_op (BlockOp (ConsExtend tag)) = BlockOp (ConsExtend (clos_tag_shift tag)) ∧
  compile_op (BlockOp (TagEq tag)) = BlockOp (TagEq (clos_tag_shift tag)) ∧
  compile_op (BlockOp (TagLenEq tag a)) = BlockOp (TagLenEq (clos_tag_shift tag) a) ∧
  compile_op (BlockOp (FromList tag)) = BlockOp (FromList (clos_tag_shift tag)) ∧
  compile_op (MemOp LengthByteVec) = MemOp LengthByte ∧
  compile_op (MemOp DerefByteVec) = MemOp DerefByte ∧
  compile_op (GlobOp (SetGlobal n)) = GlobOp (SetGlobal (n + num_added_globals)) ∧
  compile_op (GlobOp (Global n)) = GlobOp (Global (n + num_added_globals)) ∧
  compile_op (BlockOp (Constant c)) = compile_const c ∧
  compile_op x = x -/
def compile_op : op → op
  | .BlockOp (.Cons t) => .BlockOp (.Cons (clos_tag_shift t))
  | .BlockOp (.ConsExtend t) => .BlockOp (.ConsExtend (clos_tag_shift t))
  | .BlockOp (.TagEq t) => .BlockOp (.TagEq (clos_tag_shift t))
  | .BlockOp (.TagLenEq t n) => .BlockOp (.TagLenEq (clos_tag_shift t) n)
  | .BlockOp (.FromList t) => .BlockOp (.FromList (clos_tag_shift t))
  | .MemOp .LengthByteVec => .MemOp .LengthByte
  | .MemOp .DerefByteVec => .MemOp .DerefByte
  | .GlobOp (.SetGlobal n) => .GlobOp (.SetGlobal (n+num_added_globals))
  | .GlobOp (.Global n) => .GlobOp (.Global (n+num_added_globals))
  | .BlockOp (.Constant c) => compile_const c
  | x => x
/- HOL4: Definition mk_const_def[simp]:
  mk_const n : bvl$exp = Op (IntOp (Const (&n))) [] -/
def mk_const (n : Nat) := Op (.IntOp (.Const (Int.ofNat n))) []
/- HOL4: Definition mk_label_def[simp]:
  mk_label n : bvl$exp = Op (Label n) [] -/
def mk_label (n : Nat) := Op (.Label n) []
/- HOL4: Definition mk_el_def[simp]:
  mk_el b i : bvl$exp = Op (MemOp El) [i; b] -/
def mk_el (b i : exp) := Op (.MemOp .El) [i,b]
/- HOL4: Definition free_let_def:
  free_let cl n = (GENLIST (\n. mk_elem_at cl (n+2)) n) -/
def free_let (cl : exp) (n : Nat) := GENLIST (fun i => mk_elem_at cl (i+2)) n
/- HOL4: Definition code_for_recc_case_def:
  code_for_recc_case n num_args (c:bvl$exp) =
    (num_args + 1,
     Let [mk_elem_at (Var num_args) 2]
      (Let (GENLIST (\a. Var (a + 1)) num_args ++ GENLIST (\i. mk_elem_at (Var 0) i) n) c)) -/
def code_for_recc_case (n a : Nat) (c : exp) :=
  (a+1,Let [mk_elem_at (Var a) 2] (Let (GENLIST (fun i => Var (i+1)) a ++ GENLIST (mk_elem_at (Var 0)) n) c))

abbrev Aux.Code := List (Nat × Nat × exp)
/- HOL4: Definition build_aux_def:
  (build_aux i [] aux = (i:num,aux)) /\
  (build_aux i ((x:num#bvl$exp)::xs) aux = build_aux (i+2) xs ((i,x) :: aux)) -/
def build_aux (i : Nat) : List (Nat × exp) → Aux.Code → Nat × Aux.Code
  | [],a => (i,a)
  | x::xs,a => build_aux (i+2) xs ((i,x)::a)
/- HOL4: Definition recc_Let0_def:
  recc_Let0 n num_args i =
    Let [Op (BlockOp (Cons closure_tag)) [Var 0; mk_const (num_args-1); mk_label n]]
      (Let [Op (MemOp Update) [Var 0; mk_const i; Var 1]] (Var 1 : bvl$exp)) -/
def recc_Let0 (n a i : Nat) :=
  Let [Op (.BlockOp (.Cons closure_tag)) [Var 0,mk_const (a-1),mk_label n]]
    (Let [Op (.MemOp .Update) [Var 0,mk_const i,Var 1]] (Var 1))
/- HOL4: Definition recc_Let_def:
  recc_Let n num_args i =
    Let [mk_elem_at (Var 0) 2]
     (Let [Op (BlockOp (Cons closure_tag)) [Var 0; mk_const (num_args-1); mk_label n]]
       (Let [Op (MemOp Update) [Var 0; mk_const i; Var 1]]
         (Var 1 : bvl$exp))) -/
def recc_Let (n a i : Nat) := Let [mk_elem_at (Var 0) 2] (recc_Let0 n a i)
/- HOL4: Definition recc_Lets_def:
  recc_Lets n nargs k rest =
    if k = 0:num then rest else
      let k = k - 1 in
        Let [recc_Let (n + 2*k) (HD nargs) k] (recc_Lets n (TL nargs) k rest) -/
def recc_Lets (n : Nat) (ns : List Nat) : Nat → exp → exp
  | 0,r => r
  | k+1,r => Let [recc_Let (n+2*k) (HD ns) k] (recc_Lets n (TL ns) k r)
/- HOL4: Definition build_recc_lets_def:
  build_recc_lets (nargs:num list) vs n1 fns_l (c3:bvl$exp) =
    Let [Let [Op (MemOp Ref) (REVERSE (MAP (K (mk_const 0)) nargs ++ MAP Var vs))]
           (recc_Let0 (n1 + (2 * (fns_l - 1))) (HD (REVERSE nargs)) (fns_l - 1))]
      (recc_Lets n1 (TL (REVERSE nargs)) (fns_l - 1) c3) -/
def build_recc_lets (ns vs : List Nat) (n m : Nat) (c : exp) :=
  Let [Let [Op (.MemOp .Ref) (ns.map (fun _ => mk_const 0) ++ vs.map Var).reverse]
    (recc_Let0 (n+2*(m-1)) (HD ns.reverse) (m-1))]
    (recc_Lets n (TL ns.reverse) (m-1) c)
/- HOL4: Definition num_stubs_def:
  num_stubs max_app =
    (* generic apps *)         max_app
    (* partial apps *)       + max_app * (max_app - 1) DIV 2
    + 1 (* code to install a jump table in global 0 *)
    + 1 (* location for force_thunk stub *) -/
def num_stubs (m : Nat) := m + m*(m-1)/2 + 1 + 1
/- HOL4: Definition generic_app_fn_location_def:
  generic_app_fn_location n = n -/
def generic_app_fn_location {α : Type} (n : α) := n
/- HOL4: Definition partial_app_fn_location_def:
  partial_app_fn_location (max_app:num) tot prev =
    max_app + tot * (tot - 1) DIV 2 + prev -/
def partial_app_fn_location (m t p : Nat) := m + t*(t-1)/2 + p
/- HOL4: Definition partial_app_fn_location_code_def:
  partial_app_fn_location_code max_app tot_exp prev_exp : bvl$exp =
    mk_el (mk_el (Op (GlobOp (Global 0)) []) tot_exp) prev_exp -/
def partial_app_fn_location_code {α : Type} (_m : α) (t p : exp) := mk_el (mk_el (Op (.GlobOp (.Global 0)) []) t) p
/- HOL4: Definition mk_cl_call_def:
  mk_cl_call cl args =
    If (Op (BlockOp (EqualConst (closLang$Int (& (LENGTH args - 1))))) [mk_elem_at cl 1])
       (Call (LENGTH args - 1) NONE (args ++ [cl] ++ [mk_elem_at cl 0]))
       (Call 0 (SOME (generic_app_fn_location (LENGTH args - 1))) (args ++ [cl])) -/
def mk_cl_call (cl : exp) (args : List exp) :=
  let n := args.length-1
  If (Op (.BlockOp (.EqualConst (.Int (Int.ofNat n)))) [mk_elem_at cl 1])
    (Call n none (args ++ [cl,mk_elem_at cl 0]))
    (Call 0 (some (generic_app_fn_location n)) (args++[cl]))
/- HOL4: Definition generate_generic_app_def:
  generate_generic_app max_app n =
    Let [Op (IntOp (Smallnum SmallSub)) [mk_const (n+1); mk_elem_at (Var (n+1)) 1]] (* The number of arguments remaining - 1 *)
        (If (Op (IntOp (Smallnum SmallLess)) [mk_const 0; Var 0])
            (* Over application; exact applications never get here, so the
               closure expects fewer than n+1 arguments *)
            (Jump (mk_elem_at (Var (n+2)) 1)
              (GENLIST (\num_args.
                 Let [Call num_args
                           NONE
                           (GENLIST (\arg. Var (arg + 2 + n - num_args)) (num_args + 1) ++
                            [Var (n + 3)] ++
                            [mk_elem_at (Var (n + 3)) 0])]
                   (mk_cl_call (Var 0) (GENLIST (\n. Var (n + 3)) (n - num_args))))
               n))
            (* Partial application *)
            (mk_tick n
            (If (Op (BlockOp (TagEq closure_tag)) [Var (n+2)])
                (* Partial application of a normal closure *)
                (Op (BlockOp (Cons partial_app_tag))
                    (REVERSE
                      (partial_app_fn_location_code max_app
                         (mk_elem_at (Var (n+2)) 1)
                         (mk_const n) ::
                       Var 0 ::
                       Var (n + 2) ::
                       GENLIST (\n. Var (n + 1)) (n + 1))))
                (* Partial application of a partially applied closure *)
                (Let [Op (IntOp (Smallnum SmallSub)) [mk_const 3; Op (BlockOp LengthBlock) [Var (n+2)]]] (* The number of previous args *)
                  (Op (BlockOp (ConsExtend partial_app_tag))
                    (REVERSE
                      (Var (n + 3) ::
                       mk_const 3 ::
                       Var 0 ::
                       Op (IntOp (Smallnum SmallAdd)) [Var 0; mk_const (n+4)] ::
                       partial_app_fn_location_code max_app
                         (Op (IntOp (Smallnum SmallAdd))
                            [Var 0; Op (IntOp (Smallnum SmallAdd)) [mk_const (n + 1); Var 1]])
                         (Op (IntOp (Smallnum SmallAdd)) [Var 0; mk_const n]) ::
                       Var 1 ::
                       mk_elem_at (Var (n+3)) 2 ::
                       GENLIST (\this_arg. Var (this_arg + 2)) (n + 1)))))))) -/
def generate_generic_app {α : Type} (m : α) (n : Nat) :=
  let add := fun a b => Op (.IntOp (.Smallnum .SmallAdd)) [a,b]
  let sub := fun a b => Op (.IntOp (.Smallnum .SmallSub)) [a,b]
  let over := bvl_jump.Jump (mk_elem_at (Var (n+2)) 1) (GENLIST (fun a =>
    Let [Call a none (GENLIST (fun i => Var (i+2+n-a)) (a+1) ++ [Var (n+3),mk_elem_at (Var (n+3)) 0])]
      (mk_cl_call (Var 0) (GENLIST (fun i => Var (i+3)) (n-a)))) n)
  let normal := Op (.BlockOp (.Cons partial_app_tag))
    (partial_app_fn_location_code m (mk_elem_at (Var (n+2)) 1) (mk_const n) ::
      Var 0 :: Var (n+2) :: GENLIST (fun i => Var (i+1)) (n+1)).reverse
  let extend := Let [sub (mk_const 3) (Op (.BlockOp .LengthBlock) [Var (n+2)])]
    (Op (.BlockOp (.ConsExtend partial_app_tag))
      (Var (n+3) :: mk_const 3 :: Var 0 :: add (Var 0) (mk_const (n+4)) ::
       partial_app_fn_location_code m (add (Var 0) (add (mk_const (n+1)) (Var 1))) (add (Var 0) (mk_const n)) ::
       Var 1 :: mk_elem_at (Var (n+3)) 2 :: GENLIST (fun i => Var (i+2)) (n+1)).reverse)
  Let [sub (mk_const (n+1)) (mk_elem_at (Var (n+1)) 1)]
    (If (Op (.IntOp (.Smallnum .SmallLess)) [mk_const 0,Var 0]) over
      (mk_tick n (If (Op (.BlockOp (.TagEq closure_tag)) [Var (n+2)]) normal extend)))
/- HOL4: Definition generate_partial_app_closure_fn_def:
  generate_partial_app_closure_fn total_args prev_args =
    Let [mk_elem_at (Var (total_args - prev_args)) 2]
      (Call 0
        NONE
        (GENLIST (\this_arg. Var (this_arg + 1)) (total_args - prev_args) ++
         GENLIST (\prev_arg.
           mk_elem_at (Var (total_args - prev_args + 1)) (prev_arg + 3)) (prev_args + 1) ++
         [Var 0] ++
         [mk_elem_at (Var 0) 0])) -/
def generate_partial_app_closure_fn (t p : Nat) :=
  Let [mk_elem_at (Var (t-p)) 2]
    (Call 0 none (GENLIST (fun i => Var (i+1)) (t-p) ++
      GENLIST (fun i => mk_elem_at (Var (t-p+1)) (i+3)) (p+1) ++ [Var 0,mk_elem_at (Var 0) 0]))
/- HOL4: Definition check_closure_def:
  check_closure v e =
    If (Op (BlockOp (TagEq closure_tag)) [Var v]) (Bool T)
      (If (Op (BlockOp (TagEq partial_app_tag)) [Var v]) (Bool T) e) -/
def check_closure (v : Nat) (e : exp) :=
  If (Op (.BlockOp (.TagEq closure_tag)) [Var v]) (bvl.Bool True)
    (If (Op (.BlockOp (.TagEq partial_app_tag)) [Var v]) (bvl.Bool True) e)
/- HOL4: Definition init_code_def:
  init_code max_app =
    sptree$fromList
      (GENLIST (\n. (n + 2, generate_generic_app max_app n)) max_app ++
       FLAT
         (GENLIST
           (\tot.
             GENLIST
               (\prev. (tot - prev + 1, generate_partial_app_closure_fn tot prev))
               tot)
           max_app)) -/
def init_code (m : Nat) :=
  sptree.fromList (GENLIST (fun n => (n+2,generate_generic_app m n)) m ++
    (GENLIST (fun t => GENLIST (fun p => (t-p+1,generate_partial_app_closure_fn t p)) t) m).flatten)
/- HOL4: Definition init_globals_def:
  init_globals max_app start_loc =
    Let [Op (GlobOp AllocGlobal) [Op (IntOp (Const 1)) []]]
    (Let
      [Op (GlobOp (SetGlobal partial_app_label_table_loc))
        [Op (BlockOp (Cons tuple_tag))
          (REVERSE
            (GENLIST
              (\tot.
                Op (BlockOp (Cons tuple_tag))
                  (REVERSE
                    (GENLIST
                      (\prev. mk_label (partial_app_fn_location max_app tot prev))
                      tot)))
              max_app))]]
      (* Expect the real start of the program in code location 3 *)
      (Call 0 (SOME start_loc) [])) -/
def init_globals (m start : Nat) :=
  let tup := fun xs => Op (.BlockOp (.Cons tuple_tag)) (List.reverse xs)
  Let [Op (.GlobOp .AllocGlobal) [mk_const 1]]
    (Let [Op (.GlobOp (.SetGlobal partial_app_label_table_loc))
      [tup (GENLIST (fun t => tup (GENLIST (fun p => mk_label (partial_app_fn_location m t p)) t)) m)]]
      (Call 0 (some start) []))
/- HOL4: Definition force_thunk_code_def:
  force_thunk_code =
    If (Op (BlockOp (EqualConst (Int 0))) [mk_elem_at (Var 1) 1])
      (Let [Call 0 NONE [mk_unit; Var 1; mk_elem_at (Var 1) 0]]
        (Let [Op (ThunkOp (UpdateThunk Evaluated)) [Var 0; Var 1]] (Var 1)))
      (Let [Call 0 (SOME 0) [mk_unit; Var 1]]
        (Let [Op (ThunkOp (UpdateThunk Evaluated)) [Var 0; Var 1]] (Var 1)))
       : bvl$exp -/
def force_thunk_code :=
  let update := fun x => Let [x] (Let [Op (.ThunkOp (.UpdateThunk .Evaluated)) [Var 0,Var 1]] (Var 1))
  If (Op (.BlockOp (.EqualConst (.Int 0))) [mk_elem_at (Var 1) 1])
    (update (Call 0 none [mk_unit,Var 1,mk_elem_at (Var 1) 0]))
    (update (Call 0 (some 0) [mk_unit,Var 1]))

mutual
/- HOL4: Definition compile_exp_sing_def:
  (compile_exp_sing max_app (Var t v) aux = ((Var v):bvl$exp, aux)) /\
  (compile_exp_sing max_app (If t x1 x2 x3) aux =
     let (c1,aux1) = compile_exp_sing max_app x1 aux in
     let (c2,aux2) = compile_exp_sing max_app x2 aux1 in
     let (c3,aux3) = compile_exp_sing max_app x3 aux2 in
       (If c1 c2 c3,aux3)) /\
  (compile_exp_sing max_app (Let t xs x2) aux =
     let (c1,aux1) = compile_exp_list max_app xs aux in
     let (c2,aux2) = compile_exp_sing max_app x2 aux1 in
       (Let c1 c2, aux2)) /\
  (compile_exp_sing max_app (Raise t x1) aux =
     let (c1,aux1) = compile_exp_sing max_app x1 aux in
       (Raise c1, aux1)) /\
  (compile_exp_sing max_app (Tick t x1) aux =
     let (c1,aux1) = compile_exp_sing max_app x1 aux in
       (Tick c1, aux1)) /\
  (compile_exp_sing max_app (Op t op xs) aux =
     let (c1,aux1) = compile_exp_list max_app xs aux in
     (if op = Install then Call 0 NONE [Op Install c1]
      else if op = ThunkOp ForceThunk then Let c1 (Force (num_stubs max_app - 2) 0)
      else Op (compile_op op) c1
     ,aux1)) /\
  (compile_exp_sing max_app (App t loc_opt x1 xs2) aux =
     let (c1,aux1) = compile_exp_sing max_app x1 aux in
     let (c2,aux2) = compile_exp_list max_app xs2 aux1 in
       ((case loc_opt of
         | NONE =>
             Let (c2++[c1]) (mk_cl_call (Var (LENGTH c2)) (GENLIST Var (LENGTH c2)))
         | SOME loc =>
             (Call (LENGTH c2 - 1) (SOME (loc + (num_stubs max_app))) (c2 ++ [c1]))),
        aux2)) /\
  (compile_exp_sing max_app (Fn t loc_opt vs_opt num_args x1) aux =
     let loc = case loc_opt of NONE => 0 | SOME n => n in
     let vs = case vs_opt of NONE => [] | SOME vs => vs in
     let (c1,aux1) = compile_exp_sing max_app x1 aux in
     let c2 =
       Let (GENLIST Var num_args ++ free_let (Var num_args) (LENGTH vs)) c1
     in
       (Op (BlockOp (Cons closure_tag))
           (REVERSE (mk_label (loc + num_stubs max_app) :: mk_const (num_args - 1) :: MAP Var vs)),
        (loc + (num_stubs max_app),num_args+1,c2) :: aux1)) /\
  (compile_exp_sing max_app (Letrec t loc_opt vsopt fns x1) aux =
     let loc = case loc_opt of NONE => 0 | SOME n => n in
     let vs = case vsopt of NONE => [] | SOME x => x in
     case fns of
     | [] => compile_exp_sing max_app x1 aux
     | [(num_args, exp)] =>
         let (c1,aux1) = compile_exp_sing max_app exp aux in
         let c3 = Let (GENLIST Var num_args ++ [Var num_args] ++ free_let (Var num_args) (LENGTH vs)) c1 in
         let (c2,aux2) = compile_exp_sing max_app x1 ((loc + (num_stubs max_app),num_args+1,c3)::aux1) in
         let c4 =
           Op (BlockOp (Cons closure_tag))
              (REVERSE (mk_label (loc + (num_stubs max_app)) :: mk_const (num_args - 1) :: MAP Var vs))
         in
           (bvl$Let [c4] c2, aux2)
     | _ =>
         let fns_l = LENGTH fns in
         let l = fns_l + LENGTH vs in
         let (cs,aux1) = compile_exp_list max_app (MAP SND fns) aux in
         let cs1 = MAP2 (code_for_recc_case l) (MAP FST fns) cs in
         let (n2,aux2) = build_aux (loc + (num_stubs max_app)) cs1 aux1 in
         let (c3,aux3) = compile_exp_sing max_app x1 aux2 in
         let c4 = build_recc_lets (MAP FST fns) vs (loc + (num_stubs max_app)) fns_l c3 in
           (c4,aux3)) /\
  (compile_exp_sing max_app (Handle t x1 x2) aux =
     let (c1,aux1) = compile_exp_sing max_app x1 aux in
     let (c2,aux2) = compile_exp_sing max_app x2 aux1 in
       (Handle c1 c2, aux2)) /\
  (compile_exp_sing max_app (Call t ticks dest xs) aux =
     let (c1,aux1) = compile_exp_list max_app xs aux in
       (Call ticks (SOME (dest + (num_stubs max_app))) c1,aux1)) ∧

  (compile_exp_list max_app [] aux = ([],aux)) /\
  (compile_exp_list max_app ((x:closLang$exp)::xs) aux =
     let (c1,aux1) = compile_exp_sing max_app x aux in
     let (c2,aux2) = compile_exp_list max_app xs aux1 in
       (c1 :: c2, aux2)) -/
def compile_exp_sing (m : Nat) : closLang.exp → Aux.Code → exp × Aux.Code
  | .Var _ v,a => (.Var v,a)
  | .If _ x y z,a =>
    let (x,a) := compile_exp_sing m x a
    let (y,a) := compile_exp_sing m y a
    let (z,a) := compile_exp_sing m z a
    (.If x y z,a)
  | .Let _ xs y,a =>
    let (xs,a) := compile_exp_list m xs a
    let (y,a) := compile_exp_sing m y a
    (.Let xs y,a)
  | .Raise _ x,a =>
    let (x,a) := compile_exp_sing m x a
    (.Raise x,a)
  | .Tick _ x,a =>
    let (x,a) := compile_exp_sing m x a
    (.Tick x,a)
  | .Op _ o xs,a =>
    let (xs,a) := compile_exp_list m xs a
    (if o = .Install then Call 0 none [Op .Install xs]
     else if o = .ThunkOp .ForceThunk then Let xs (Force (num_stubs m-2) 0)
     else Op (compile_op o) xs,a)
  | .App _ p x xs,a =>
    let (x,a) := compile_exp_sing m x a
    let (xs,a) := compile_exp_list m xs a
    match p with
    | none => (.Let (xs++[x]) (mk_cl_call (Var xs.length) (GENLIST Var xs.length)),a)
    | some l => (.Call (xs.length-1) (some (l+num_stubs m)) (xs++[x]),a)
  | .Fn _ p w n x,a =>
    let l := p.getD 0 + num_stubs m
    let vs := w.getD []
    let (x,a) := compile_exp_sing m x a
    let b := Let (GENLIST Var n ++ free_let (Var n) vs.length) x
    (.Op (.BlockOp (.Cons closure_tag)) (mk_label l::mk_const (n-1)::vs.map Var).reverse,(l,n+1,b)::a)
  | .Letrec _ p w fs x,a =>
    let l := p.getD 0 + num_stubs m
    let vs := w.getD []
    match fs with
    | [] => compile_exp_sing m x a
    | [(n,y)] =>
      let (y,a) := compile_exp_sing m y a
      let b := Let (GENLIST Var n ++ [Var n] ++ free_let (Var n) vs.length) y
      let (x,a) := compile_exp_sing m x ((l,n+1,b)::a)
      (.Let [Op (.BlockOp (.Cons closure_tag)) (mk_label l::mk_const (n-1)::vs.map Var).reverse] x,a)
    | a₁::a₂::rest =>
      let (ys,a) := Aux.compileFns m (a₁::a₂::rest) a
      let ns := fs.map Prod.fst
      let (_,a) := build_aux l (MAP2 (code_for_recc_case (fs.length+vs.length)) ns ys) a
      let (x,a) := compile_exp_sing m x a
      (build_recc_lets ns vs l fs.length x,a)
  | .Handle _ x y,a =>
    let (x,a) := compile_exp_sing m x a
    let (y,a) := compile_exp_sing m y a
    (.Handle x y,a)
  | .Call _ k d xs,a =>
    let (xs,a) := compile_exp_list m xs a
    (.Call k (some (d+num_stubs m)) xs,a)
/- HOL4: compile_exp_list max_app [] aux = ([],aux) -/
def compile_exp_list (m : Nat) : List closLang.exp → Aux.Code → List exp × Aux.Code
  | [],a => ([],a)
  | x::xs,a =>
    let (x,a) := compile_exp_sing m x a
    let (xs,a) := compile_exp_list m xs a
    (x::xs,a)
/- HOL4: compile_exp_list max_app (MAP SND fns) aux -/
def Aux.compileFns (m : Nat) : List (Nat × closLang.exp) → Aux.Code → List exp × Aux.Code
  | [],a => ([],a)
  | (_,x)::xs,a =>
    let (x,a) := compile_exp_sing m x a
    let (xs,a) := Aux.compileFns m xs a
    (x::xs,a)
end
/- HOL4: Definition compile_exps_def:
  (compile_exps max_app [] aux = ([],aux)) /\
  (compile_exps max_app ((x:closLang$exp)::y::xs) aux =
     let (c1,aux1) = compile_exps max_app [x] aux in
     let (c2,aux2) = compile_exps max_app (y::xs) aux1 in
       (c1 ++ c2, aux2)) /\
  (compile_exps max_app [Var t v] aux = ([(Var v):bvl$exp], aux)) /\
  (compile_exps max_app [If t x1 x2 x3] aux =
     let (c1,aux1) = compile_exps max_app [x1] aux in
     let (c2,aux2) = compile_exps max_app [x2] aux1 in
     let (c3,aux3) = compile_exps max_app [x3] aux2 in
       ([If (HD c1) (HD c2) (HD c3)],aux3)) /\
  (compile_exps max_app [Let t xs x2] aux =
     let (c1,aux1) = compile_exps max_app xs aux in
     let (c2,aux2) = compile_exps max_app [x2] aux1 in
       ([Let c1 (HD c2)], aux2)) /\
  (compile_exps max_app [Raise t x1] aux =
     let (c1,aux1) = compile_exps max_app [x1] aux in
       ([Raise (HD c1)], aux1)) /\
  (compile_exps max_app [Tick t x1] aux =
     let (c1,aux1) = compile_exps max_app [x1] aux in
       ([Tick (HD c1)], aux1)) /\
  (compile_exps max_app [Op t op xs] aux =
     let (c1,aux1) = compile_exps max_app xs aux in
     ([if op = Install then
         Call 0 NONE [Op Install c1]
       else if op = ThunkOp ForceThunk then
         Let c1 (Force (num_stubs max_app - 2) 0)
       else
         Op (compile_op op) c1]
     ,aux1)) /\
  (compile_exps max_app [App t loc_opt x1 xs2] aux =
     let (c1,aux1) = compile_exps max_app [x1] aux in
     let (c2,aux2) = compile_exps max_app xs2 aux1 in
       ([case loc_opt of
         | NONE =>
             Let (c2++c1) (mk_cl_call (Var (LENGTH c2)) (GENLIST Var (LENGTH c2)))
         | SOME loc =>
             (Call (LENGTH c2 - 1) (SOME (loc + (num_stubs max_app))) (c2 ++ c1))],
        aux2)) /\
  (compile_exps max_app [Fn t loc_opt vs_opt num_args x1] aux =
     let loc = case loc_opt of NONE => 0 | SOME n => n in
     let vs = case vs_opt of NONE => [] | SOME vs => vs in
     let (c1,aux1) = compile_exps max_app [x1] aux in
     let c2 =
       Let (GENLIST Var num_args ++ free_let (Var num_args) (LENGTH vs))
           (HD c1)
     in
       ([Op (BlockOp (Cons closure_tag))
            (REVERSE (mk_label (loc + num_stubs max_app) :: mk_const (num_args - 1) :: MAP Var vs))],
        (loc + (num_stubs max_app),num_args+1,c2) :: aux1)) /\
  (compile_exps max_app [Letrec t loc_opt vsopt fns x1] aux =
     let loc = case loc_opt of NONE => 0 | SOME n => n in
     let vs = case vsopt of NONE => [] | SOME x => x in
     case fns of
     | [] => compile_exps max_app [x1] aux
     | [(num_args, exp)] =>
         let (c1,aux1) = compile_exps max_app [exp] aux in
         let c3 = Let (GENLIST Var num_args ++ [Var num_args] ++ free_let (Var num_args) (LENGTH vs)) (HD c1) in
         let (c2,aux2) = compile_exps max_app [x1] ((loc + (num_stubs max_app),num_args+1,c3)::aux1) in
         let c4 =
           Op (BlockOp (Cons closure_tag))
              (REVERSE (mk_label (loc + (num_stubs max_app)) :: mk_const (num_args - 1) :: MAP Var vs))
         in
           ([Let [c4] (HD c2)], aux2)
     | _ =>
         let fns_l = LENGTH fns in
         let l = fns_l + LENGTH vs in
         let (cs,aux1) = compile_exps max_app (MAP SND fns) aux in
         let cs1 = MAP2 (code_for_recc_case l) (MAP FST fns) cs in
         let (n2,aux2) = build_aux (loc + (num_stubs max_app)) cs1 aux1 in
         let (c3,aux3) = compile_exps max_app [x1] aux2 in
         let c4 = build_recc_lets (MAP FST fns) vs (loc + (num_stubs max_app)) fns_l (HD c3) in
           ([c4],aux3)) /\
  (compile_exps max_app [Handle t x1 x2] aux =
     let (c1,aux1) = compile_exps max_app [x1] aux in
     let (c2,aux2) = compile_exps max_app [x2] aux1 in
       ([Handle (HD c1) (HD c2)], aux2)) /\
  (compile_exps max_app [Call t ticks dest xs] aux =
     let (c1,aux1) = compile_exps max_app xs aux in
       ([Call ticks (SOME (dest + (num_stubs max_app))) c1],aux1)) -/
def compile_exps (m : Nat) : List closLang.exp → Aux.Code → List exp × Aux.Code
  | [],a => ([],a)
  | [x],a =>
    let (e,a) := compile_exp_sing m x a
    ([e],a)
  | x::y::xs,a =>
    let (e,a) := compile_exp_sing m x a
    let (es,a) := compile_exps m (y::xs) a
    (e::es,a)
/- HOL4: Definition add_src_names_def:
  add_src_names n [] l = l ∧
  add_src_names n (x::xs) l =
    add_src_names (n+2) xs (insert n (mlstring$concat [x; implode "_clos"]) (insert (n+1) x l)) -/
def add_src_names (n : Nat) : List mlstring → spt mlstring → spt mlstring
  | [],l => l
  | x::xs,l => add_src_names (n+2) xs (sptree.insert n (mlstring.concat [x,mlit "_clos"]) (sptree.insert (n+1) x l))
mutual
/- HOL4: Definition get_src_names_sing_def:
  get_src_names_sing (closLang$If _ x y z) l =
    get_src_names_sing x (get_src_names_sing y (get_src_names_sing z l)) ∧
  get_src_names_sing (closLang$Var _ _) l = l ∧
  get_src_names_sing (closLang$Let _ xs x) l =
    get_src_names_list xs (get_src_names_sing x l) ∧
  get_src_names_sing (Raise _ x) l = get_src_names_sing x l ∧
  get_src_names_sing (Handle _ x y) l = get_src_names_sing x (get_src_names_sing y l) ∧
  get_src_names_sing (Tick _ x) l = get_src_names_sing x l ∧
  get_src_names_sing (Call _ _ _ xs) l = get_src_names_list xs l ∧
  get_src_names_sing (Op _ _ xs) l = get_src_names_list xs l ∧
  get_src_names_sing (App _ _ x xs) l =
    get_src_names_list xs (get_src_names_sing x l) ∧
  get_src_names_sing (Fn name loc_opt _ _ x) l =
    (let l1 = get_src_names_sing x l in
       case loc_opt of NONE => l1
                       | SOME n => add_src_names n [name] l1) ∧
  get_src_names_sing (Letrec names loc_opt _ funs x) l =
    (let l0 = get_src_names_list (MAP SND funs) l in
     let l1 = get_src_names_sing x l0 in
       case loc_opt of NONE => l1
                       | SOME n => add_src_names n names l1) ∧

  get_src_names_list [] l = l ∧
  get_src_names_list (x::xs) l = get_src_names_list xs (get_src_names_sing x l) -/
def get_src_names_sing : closLang.exp → spt mlstring → spt mlstring
  | .If _ x y z,l => get_src_names_sing x (get_src_names_sing y (get_src_names_sing z l))
  | .Var ..,l => l
  | .Let _ xs x,l | .App _ _ x xs,l => get_src_names_list xs (get_src_names_sing x l)
  | .Raise _ x,l | .Tick _ x,l => get_src_names_sing x l
  | .Handle _ x y,l => get_src_names_sing x (get_src_names_sing y l)
  | .Call _ _ _ xs,l | .Op _ _ xs,l => get_src_names_list xs l
  | .Fn t p _ _ x,l =>
    let l := get_src_names_sing x l
    match p with
    | none => l
    | some n => add_src_names n [t] l
  | .Letrec t p _ fs x,l =>
    let l := get_src_names_sing x (Aux.names fs l)
    match p with
    | none => l
    | some n => add_src_names n t l
/- HOL4: get_src_names_list [] l = l -/
def get_src_names_list : List closLang.exp → spt mlstring → spt mlstring
  | [],l => l
  | x::xs,l => get_src_names_list xs (get_src_names_sing x l)
/- HOL4: get_src_names_list (MAP SND funs) l -/
def Aux.names : List (Nat × closLang.exp) → spt mlstring → spt mlstring
  | [],l => l
  | (_,x)::xs,l => Aux.names xs (get_src_names_sing x l)
end
/- HOL4: Definition get_src_names_def:
  get_src_names [] l = l ∧
  get_src_names (x::y::xs) l = get_src_names (y::xs) (get_src_names [x] l) ∧
  get_src_names [closLang$If _ x y z] l =
    get_src_names [x] (get_src_names [y] (get_src_names [z] l)) ∧
  get_src_names [closLang$Var _ _] l = l ∧
  get_src_names [closLang$Let _ xs x] l = get_src_names (x::xs) l ∧
  get_src_names [Raise _ x] l = get_src_names [x] l ∧
  get_src_names [Handle _ x y] l = get_src_names [x] (get_src_names [y] l) ∧
  get_src_names [Tick _ x] l = get_src_names [x] l ∧
  get_src_names [Call _ _ _ xs] l = get_src_names xs l ∧
  get_src_names [Op _ _ xs] l = get_src_names xs l ∧
  get_src_names [App _ _ x xs] l = get_src_names (x::xs) l ∧
  get_src_names [Fn name loc_opt _ _ x] l =
    (let l1 = get_src_names [x] l in
       case loc_opt of NONE => l1
                       | SOME n => add_src_names n [name] l1) ∧
  get_src_names [Letrec names loc_opt _ funs x] l =
    (let l0 = get_src_names (MAP SND funs) l in
     let l1 = get_src_names [x] l0 in
       case loc_opt of NONE => l1
                       | SOME n => add_src_names n names l1) -/
def get_src_names : List closLang.exp → spt mlstring → spt mlstring
  | [],l => l
  | [x],l => get_src_names_sing x l
  | x::y::xs,l => get_src_names (y::xs) (get_src_names_sing x l)

abbrev Aux.Prog := List (Nat × Nat × closLang.exp × metadata)
abbrev Aux.Target := List (Nat × Nat × exp × metadata)
/- HOL4: Definition compile_prog_def:
  compile_prog max_app prog =
    let src_names = get_src_names (MAP (FST o SND o SND) prog) LN in
    let (new_exps, aux) = compile_exps max_app (MAP (FST o SND o SND) prog) [] in
      MAP2 (λ(loc,args,_,md) exp.
        (loc + num_stubs max_app, args, exp,
         [HOL4 proof text removed]
           [HOL4 proof text removed]
                       lookup_any loc src_names «unknown_clos_fun»
                     else name) annots)) prog new_exps ++
      MAP (λ(n,args,exp).
        (n,args,exp,Metadata
          (lookup_any (n - num_stubs max_app) src_names «unknown_clos_fun») [])) aux -/
def compile_prog (m : Nat) (p : Aux.Prog) : Aux.Target :=
  let xs := p.map fun z => z.2.2.1
  let names := get_src_names xs LN
  let name := fun n => misc.lookup_any n names (mlit "unknown_clos_fun")
  let (ys,a) := compile_exps m xs []
  MAP2 (fun (l,n,_,md) e =>
    let .Metadata s ann := md
    (l+num_stubs m,n,e,Metadata (if s = mlit "" then name l else s) ann)) p ys ++
    a.map (fun (l,n,e) => (l,n,e,Metadata (name (l-num_stubs m)) []))
/- HOL4: Datatype:
  config = <| next_loc : num
            ; start : num
            ; do_mti : bool
            ; known_conf : clos_known$config option
            ; do_call : bool
            ; call_state : num_set # (num, num # closLang$exp) alist
            ; max_app : num
            |> -/
structure config where
  next_loc : Nat
  start : Nat
  do_mti : Prop
  known_conf : Option clos_known.config
  do_call : Prop
  call_state : num_set × List (Nat × Nat × closLang.exp)
  max_app : Nat
/- HOL4: Datatype:
  config = <| next_loc : num
            ; start : num
            ; do_mti : bool
            ; known_conf : clos_known$config option
            ; do_call : bool
            ; call_state : num_set # (num, num # closLang$exp) alist
            ; max_app : num
            |> -/
def config_CASE  {α : Type} (x : config) (f : (Nat) → (Nat) → (Prop) → (Option clos_known.config) → (Prop) → (num_set × List (Nat × Nat × closLang.exp)) → (Nat) → α) :=
  f x.next_loc x.start x.do_mti x.known_conf x.do_call x.call_state x.max_app
/- HOL4: Datatype:
  config = <| next_loc : num
            ; start : num
            ; do_mti : bool
            ; known_conf : clos_known$config option
            ; do_call : bool
            ; call_state : num_set # (num, num # closLang$exp) alist
            ; max_app : num
            |> -/
def config.next_loc_fupd  (f : (Nat) → Nat) (x : config) := { x with next_loc := f x.next_loc }
/- HOL4: Datatype:
  config = <| next_loc : num
            ; start : num
            ; do_mti : bool
            ; known_conf : clos_known$config option
            ; do_call : bool
            ; call_state : num_set # (num, num # closLang$exp) alist
            ; max_app : num
            |> -/
def config.start_fupd  (f : (Nat) → Nat) (x : config) := { x with start := f x.start }
/- HOL4: Datatype:
  config = <| next_loc : num
            ; start : num
            ; do_mti : bool
            ; known_conf : clos_known$config option
            ; do_call : bool
            ; call_state : num_set # (num, num # closLang$exp) alist
            ; max_app : num
            |> -/
def config.do_mti_fupd  (f : (Prop) → Prop) (x : config) := { x with do_mti := f x.do_mti }
/- HOL4: Datatype:
  config = <| next_loc : num
            ; start : num
            ; do_mti : bool
            ; known_conf : clos_known$config option
            ; do_call : bool
            ; call_state : num_set # (num, num # closLang$exp) alist
            ; max_app : num
            |> -/
def config.known_conf_fupd  (f : (Option clos_known.config) → Option clos_known.config) (x : config) := { x with known_conf := f x.known_conf }
/- HOL4: Datatype:
  config = <| next_loc : num
            ; start : num
            ; do_mti : bool
            ; known_conf : clos_known$config option
            ; do_call : bool
            ; call_state : num_set # (num, num # closLang$exp) alist
            ; max_app : num
            |> -/
def config.do_call_fupd  (f : (Prop) → Prop) (x : config) := { x with do_call := f x.do_call }
/- HOL4: Datatype:
  config = <| next_loc : num
            ; start : num
            ; do_mti : bool
            ; known_conf : clos_known$config option
            ; do_call : bool
            ; call_state : num_set # (num, num # closLang$exp) alist
            ; max_app : num
            |> -/
def config.call_state_fupd  (f : (num_set × List (Nat × Nat × closLang.exp)) → num_set × List (Nat × Nat × closLang.exp)) (x : config) := { x with call_state := f x.call_state }
/- HOL4: Datatype:
  config = <| next_loc : num
            ; start : num
            ; do_mti : bool
            ; known_conf : clos_known$config option
            ; do_call : bool
            ; call_state : num_set # (num, num # closLang$exp) alist
            ; max_app : num
            |> -/
def config.max_app_fupd  (f : (Nat) → Nat) (x : config) := { x with max_app := f x.max_app }
/- HOL4: Datatype:
  config = <| next_loc : num
            ; start : num
            ; do_mti : bool
            ; known_conf : clos_known$config option
            ; do_call : bool
            ; call_state : num_set # (num, num # closLang$exp) alist
            ; max_app : num
            |> -/
def config_size (c : config) := 1+c.next_loc+c.start+option_size clos_known.config_size c.known_conf+
  pair_size (sptree.spt_size one_size) (list_size (pair_size id (pair_size id closLang.exp_size))) c.call_state + c.max_app
/- HOL4: Definition default_config_def:
  default_config = <|
    next_loc := 0;
    start := 1;
    do_mti := T;
    known_conf := SOME (clos_known$default_config 10);
    do_call := T;
    call_state := (LN,[]);
    max_app := 10 |> -/
def default_config : config := ⟨0,1,True,some (clos_known.default_config 10),True,(LN,[]),10⟩
instance : Inhabited config := ⟨default_config⟩
/- HOL4: Definition code_split_def:
  (code_split [] xs ys = (xs,ys)) /\
  (code_split (z::zs) xs ys = code_split zs (z::ys) xs) -/
def code_split {α : Type} : List α → List α → List α → List α × List α
  | [],xs,ys => (xs,ys)
  | z::zs,xs,ys => code_split zs (z::ys) xs
/- HOL4: Definition code_merge_def:
  code_merge xs ys =
    case (xs,ys) of
    | ([],[]) => []
    | ([],_) => ys
    | (_,[]) => xs
    | (x1::xs1,y1::ys1) =>
        if FST x1 < (FST y1):num then
          x1::code_merge xs1 ys
        else
          y1::code_merge xs ys1 -/
def code_merge {α : Type} : List (Nat × α) → List (Nat × α) → List (Nat × α)
  | [],ys => ys
  | xs,[] => xs
  | x::xs,y::ys =>
    if x.1 < y.1 then x::code_merge xs (y::ys) else y::code_merge (x::xs) ys
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals simp <;> omega
namespace Aux
theorem split_bound {α : Type} (xs ys zs : List α) :
    max (code_split xs ys zs).1.length (code_split xs ys zs).2.length ≤
      xs.length + max ys.length zs.length := by
  induction xs generalizing ys zs with
  | nil => simp [code_split]
  | cons x xs ih =>
    rw [code_split]
    have h := ih (x::zs) ys
    simp only [List.length_cons] at h ⊢
    omega
end Aux
/- HOL4: Definition code_sort_def:
  (code_sort [] = []) /\
  (code_sort [x] = [x]) /\
  (code_sort (x::y::xs) =
     let (xs,ys) = code_split xs [x] [y] in
       code_merge (code_sort xs) (code_sort ys)) -/
def code_sort {α : Type} : List (Nat × α) → List (Nat × α)
  | [] => []
  | [x] => [x]
  | x::y::xs =>
    let p := code_split xs [x] [y]
    code_merge (code_sort p.1) (code_sort p.2)
termination_by xs => xs.length
decreasing_by
  all_goals
    have h := Aux.split_bound xs [x] [y]
    simp only [List.length_cons, List.length_nil] at h ⊢
    omega
/- HOL4: Definition chain_exps_def:
  (chain_exps i [] = [(i, 0n, Op None (IntOp (Const 0)) [], Metadata «dec» [])]) ∧
  (chain_exps i [e] = [(i, 0n, e, Metadata «dec» [])]) ∧
  (chain_exps i (e::es) =
    (i, 0,
     closLang$Let None [e] (closLang$Call None 0 (i + 1n) []), Metadata «dec» []) :: chain_exps (i + 1) es) -/
def chain_exps (i : Nat) : List closLang.exp → Aux.Prog
  | [] => [(i,0,.Op .None (.IntOp (.Const 0)) [],Metadata (mlit "dec") [])]
  | [e] => [(i,0,e,Metadata (mlit "dec") [])]
  | e::y::xs => (i,0,.Let .None [e] (.Call .None 0 (i+1) []),Metadata (mlit "dec") []) :: chain_exps (i+1) (y::xs)
/- HOL4: Definition compile_common_def:
  compile_common c es =
    let es = clos_mti$compile c.do_mti c.max_app es in
    (* Add space for functions to call the expressions *)
    let loc = c.next_loc + MAX 1 (LENGTH es) in
    (* Alignment padding *)
    let loc = if loc MOD 2 = 0 then loc else loc + 1 in
    let (n,es) = renumber_code_locs_list loc es in
    let (kc, es) = clos_known$compile c.known_conf es in
    let (es,g,aux) = clos_call$compile c.do_call es in
    let prog = chain_exps c.next_loc es ++ add_metadata empty_metadata aux in
    let prog = clos_annotate$compile prog in
      (c with <| start := c.next_loc; next_loc := n; known_conf := kc;
                 call_state := (g,aux) |>,
       prog) -/
def compile_common (c : config) (es : List closLang.exp) :=
  let es := clos_mti.compile c.do_mti c.max_app es
  let l := c.next_loc + max 1 es.length
  let (n,es) := clos_number.renumber_code_locs_list (if l%2 = 0 then l else l+1) es
  let (kc,es) := clos_known.compile c.known_conf es
  let (es,g,a) := clos_call.compile c.do_call es
  let p := clos_annotate.compile (chain_exps c.next_loc es ++ add_metadata empty_metadata a)
  ({ c with start := c.next_loc, next_loc := n, known_conf := kc, call_state := (g,a) },p)
/- HOL4: Definition compile_def:
  compile c0 es =
    let (c, prog) = compile_common c0 es in
    let n = num_stubs c.max_app in
    let init_stubs = MAP (λ(loc,args,x). (loc, args, x,
                            Metadata (implode "bvl_stub") [Stub]))
                        (toAList (init_code c.max_app)) in
    let init_globs = [(n - 1, 0n, init_globals c.max_app (n + c.start),
                       Metadata (implode "bvl_init") [Stub])] in
    let force_stub = [(n - 2, 2n, force_thunk_code,
                       Metadata (implode "bvl_force") [Stub])] in
    let comp_progs = compile_prog c.max_app prog in
    let prog' = init_stubs ++ force_stub ++ init_globs ++ comp_progs in
    let c = c with start := n - 1 in
      (c, code_sort prog') -/
def compile (c : config) (es : List closLang.exp) :=
  let (c,p) := compile_common c es
  let n := num_stubs c.max_app
  let stubs := (sptree.toAList (init_code c.max_app)).map fun ((l,a,x) : Nat × Nat × exp) => (l,a,x,Metadata (mlit "bvl_stub") [.Stub])
  let init := (n-1,0,init_globals c.max_app (n+c.start),Metadata (mlit "bvl_init") [.Stub])
  let force := (n-2,2,force_thunk_code,Metadata (mlit "bvl_force") [.Stub])
  ({ c with start := n-1 },code_sort (stubs ++ [force,init] ++ compile_prog c.max_app p))
/- HOL4: Definition extract_name_def:
  extract_name [] = (0,[]) /\
  extract_name (x :: xs) =
    case (some n. ?t. x = Op t (IntOp (Const (& n))) []) of
    | NONE => (0,x::xs)
    | SOME n => (n, if xs = [] then [x] else xs) -/
def extract_name : List closLang.exp → Nat × List closLang.exp
  | [] => (0,[])
  | x::xs =>
    match option_some (fun n => ∃ t, x = .Op t (.IntOp (.Const (Int.ofNat n))) []) with
    | none => (0,x::xs)
    | some n => (n,if xs = [] then [x] else xs)
/- HOL4: Definition compile_inc_def:
  compile_inc max_app (es,prog) =
    let (n,real_es) = extract_name es in
        clos_to_bvl$compile_prog max_app
          (clos_to_bvl$chain_exps n real_es ++ prog)
    : (num # num # exp # metadata) list -/
def compile_inc (m : Nat) (p : clos_prog) :=
  let (n,xs) := extract_name p.1
  compile_prog m (chain_exps n xs ++ p.2)
/- HOL4: Definition clos_to_bvl_compile_inc_def:
  clos_to_bvl_compile_inc c p =
    let p = clos_mti$cond_mti_compile_inc c.do_mti c.max_app p in
    let (n, p) = ignore_table clos_number$compile_inc c.next_loc p in
    let c = c with <| next_loc := n |> in
    let spt = option_val_approx_spt c.known_conf in
    let (spt, p) = known_compile_inc (known_static_conf c.known_conf) spt p in
    let c = c with <| known_conf := option_upd_val_spt spt c.known_conf |> in
    let (c', p) = clos_call$cond_call_compile_inc c.do_call (FST c.call_state) p in
    let c = c with <| call_state := (c', []) |> in
    let p = clos_annotate$compile_inc p in
    let p = clos_to_bvl$compile_inc c.max_app p in
      (c, p) -/
def clos_to_bvl_compile_inc (c : config) (p : clos_prog) :=
  let p := clos_mti.cond_mti_compile_inc c.do_mti c.max_app p
  let (n,p) := clos_number.ignore_table clos_number.compile_inc c.next_loc p
  let c := { c with next_loc := n }
  let s := clos_known.option_val_approx_spt c.known_conf
  let (s,p) := clos_known.known_compile_inc (clos_known.known_static_conf c.known_conf) s p
  let c := { c with known_conf := clos_known.option_upd_val_spt s c.known_conf }
  let (g,p) := clos_call.cond_call_compile_inc c.do_call c.call_state.1 p
  let c := { c with call_state := (g,[]) }
  (c,compile_inc c.max_app (clos_annotate.compile_inc p))

/- HOL4: partial_app_tag ≠ closure_tag -/
theorem partial_app_tag_neq_closure_tag :
    partial_app_tag ≠ closure_tag := by decide

/- HOL4: clos_tag_shift nil_tag = nil_tag -/
theorem clos_tag_shift_nil_tag :
    clos_tag_shift nil_tag = nil_tag := by rfl

/- HOL4: clos_tag_shift cons_tag = cons_tag -/
theorem clos_tag_shift_cons_tag :
    clos_tag_shift cons_tag = cons_tag := by rfl

/- HOL4: clos_tag_shift n1 = clos_tag_shift n2 ⇒ n1 = n2 -/
theorem clos_tag_shift_inj (n1 n2 : Nat) :
    clos_tag_shift n1 = clos_tag_shift n2 → n1 = n2 := by
  unfold clos_tag_shift
  split <;> split <;> omega

/- HOL4: ∀op.
  compile_op op =
    pmatch op of
        BlockOp (Cons tag) => BlockOp (Cons (clos_tag_shift tag))
      | BlockOp (ConsExtend tag) => BlockOp (ConsExtend (clos_tag_shift tag))
      | BlockOp (TagEq tag) => BlockOp (TagEq (clos_tag_shift tag))
      | BlockOp (TagLenEq tag a) => BlockOp (TagLenEq (clos_tag_shift tag) a)
      | BlockOp (FromList tag) => BlockOp (FromList (clos_tag_shift tag))
      | MemOp LengthByteVec => MemOp LengthByte
      | MemOp DerefByteVec => MemOp DerefByte
      | GlobOp (SetGlobal n) => GlobOp (SetGlobal (n + num_added_globals))
      | GlobOp (Global n) => GlobOp (Global (n + num_added_globals))
      | BlockOp (Constant c) => compile_const c
      | x => x -/
theorem compile_op_pmatch :
    ∀ op, compile_op op =
      match op with
      | .BlockOp (.Cons t) => .BlockOp (.Cons (clos_tag_shift t))
      | .BlockOp (.ConsExtend t) => .BlockOp (.ConsExtend (clos_tag_shift t))
      | .BlockOp (.TagEq t) => .BlockOp (.TagEq (clos_tag_shift t))
      | .BlockOp (.TagLenEq t n) => .BlockOp (.TagLenEq (clos_tag_shift t) n)
      | .BlockOp (.FromList t) => .BlockOp (.FromList (clos_tag_shift t))
      | .MemOp .LengthByteVec => .MemOp .LengthByte
      | .MemOp .DerefByteVec => .MemOp .DerefByte
      | .GlobOp (.SetGlobal n) => .GlobOp (.SetGlobal (n+num_added_globals))
      | .GlobOp (.Global n) => .GlobOp (.Global (n+num_added_globals))
      | .BlockOp (.Constant c) => compile_const c
      | x => x := by
  intro op
  rfl

/- HOL4: !l n aux n1 t.
      (build_aux n l aux = (n1,t)) ==> (n1 = n + 2 * LENGTH l) -/
theorem build_aux_LENGTH :
    ∀l n aux n1 t, build_aux n l aux = (n1,t) → n1 = n + 2 * LENGTH l := by
  intro l
  induction l with
  | nil => intro n aux n1 t h; cases h; simp
  | cons x xs ih =>
    intro n aux n1 t h
    have hh := ih (n+2) ((n,x)::aux) n1 t h
    change n1 = n + 2 + 2 * xs.length at hh
    simp only [LENGTH, List.length_cons]
    omega

/- HOL4: !xs n aux n1 aux1.
      (build_aux n xs aux = (n1,aux1)) <=>
      ?aux2. (build_aux n xs [] = (n1,aux2)) /\ (aux1 = aux2 ++ aux) -/
theorem build_aux_MOVE :
    ∀xs n aux n1 aux1, build_aux n xs aux = (n1,aux1) ↔ ∃aux2, build_aux n xs [] = (n1,aux2) ∧ aux1 = aux2 ++ aux := by
  have app : ∀xs n a b, build_aux n xs (a++b) =
      ((build_aux n xs a).1,(build_aux n xs a).2++b) := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons x xs ih => intro n a b; exact ih (n+2) ((n,x)::a) b
  intro xs n aux n1 aux1
  have hh := app xs n [] aux
  cases he : build_aux n xs [] with
  | mk k a =>
    simp only [he, List.nil_append, Prod.fst, Prod.snd] at hh
    rw [hh]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨a,⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨a',⟨rfl,rfl⟩,rfl⟩; exact ⟨rfl,rfl⟩

/- HOL4: !k n aux. ?aux1. SND (build_aux n k aux) = aux1 ++ aux -/
theorem build_aux_acc :
    ∀k n aux, ∃aux1, Prod.snd (build_aux n k aux) = aux1 ++ aux := by
  intro k n aux
  obtain ⟨a,_,ha⟩ := (build_aux_MOVE k n aux (build_aux n k aux).1 (build_aux n k aux).2).mp rfl
  exact ⟨a,ha⟩

/- HOL4: !c n aux n7 aux7.
       (build_aux n c aux = (n7,aux7)) ==>
       !k. k < LENGTH c ==> ?d. MEM (n + 2*k,d) aux7 -/
theorem build_aux_MEM :
    ∀c n aux n7 aux7, build_aux n c aux = (n7,aux7) → ∀k, k < LENGTH c → ∃d, MEM (n + 2 * k,d) aux7 := by
  intro c
  induction c with
  | nil => simp
  | cons x xs ih =>
    intro n aux n7 aux7 h k hk
    cases k with
    | zero =>
      obtain ⟨a,ha⟩ := build_aux_acc xs (n+2) ((n,x)::aux)
      rw [show build_aux (n+2) xs ((n,x)::aux) = (n7,aux7) from h] at ha
      simp only [Prod.snd] at ha
      exact ⟨x,by simp [ha]⟩
    | succ k =>
      obtain ⟨d,hd⟩ := ih (n+2) ((n,x)::aux) n7 aux7 h k (by simpa using hk)
      exact ⟨d,by simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd⟩

/- HOL4: !xs x n aux.
      build_aux n (xs ++ [x]) aux =
        let (n1,aux1) = build_aux n xs aux in
          (n1+2,(n1,x)::aux1) -/
theorem build_aux_APPEND1 :
    ∀ xs x n aux, build_aux n (xs ++ [x]) aux =
      (let (n1,aux1) := build_aux n xs aux
       (n1 + 2,(n1,x)::aux1)) := by
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons y ys ih => intro x n aux; exact ih x (n+2) ((n,y)::aux)

/- HOL4: (∀n e l. compile_exps n [e] l = (λ(a,b). ([a], b)) (compile_exp_sing n e l)) ∧
  (∀n es l. compile_exps n es l = compile_exp_list n es l) -/
theorem compile_exp_sing_eq :
    (∀n e l, compile_exps n [e] l = (fun (a,b) => ([a],b)) (compile_exp_sing n e l)) ∧
      ∀n es l, compile_exps n es l = compile_exp_list n es l := by
  refine ⟨by intros; rfl, ?_⟩
  intro n es
  induction es with
  | nil => intros; rfl
  | cons x xs ih =>
    intro l
    cases xs with
    | nil => rfl
    | cons y ys => simp [compile_exps, compile_exp_list, ih]

/- HOL4: (∀e l. get_src_names [e] l = get_src_names_sing e l) ∧
  (∀es l. get_src_names es l = get_src_names_list es l) -/
theorem get_src_names_sing_eq :
    (∀e l, get_src_names [e] l = get_src_names_sing e l) ∧ ∀es l, get_src_names es l = get_src_names_list es l := by
  refine ⟨by intros; rfl, ?_⟩
  intro es
  induction es with
  | nil => intros; rfl
  | cons x xs ih =>
    intro l
    cases xs with
    | nil => rfl
    | cons y ys => exact ih _

/- HOL4: ∀max_app prog.
    compile_prog max_app prog =
    (let
       src_names = get_src_names (MAP (FST ∘ SND ∘ SND) prog) LN;
       (new_exps,aux) = compile_exp_list max_app (MAP (FST ∘ SND ∘ SND) prog) []
     in
       MAP2
         (λ(loc,args,_0,md) exp.
            (loc + num_stubs max_app,args,exp,
             case md of
               Metadata name annots =>
                 Metadata (if name = «» then lookup_any loc src_names «unknown_clos_fun» else name) annots)) prog
         new_exps ++
       MAP (λ(n,args,exp). (n,args,exp,Metadata (lookup_any (n − num_stubs max_app) src_names «unknown_clos_fun») []))
         aux) -/
theorem compile_prog_eq :
    ∀ max_app (prog : Aux.Prog), compile_prog max_app prog =
      (let src_names := get_src_names (prog.map fun p => p.2.2.1) LN
       let (new_exps,aux) := compile_exp_list max_app (prog.map fun p => p.2.2.1) []
       MAP2 (fun (loc,args,_,md) e =>
         let .Metadata name annots := md
         (loc + num_stubs max_app,args,e,
           Metadata (if name = mlit "" then misc.lookup_any loc src_names (mlit "unknown_clos_fun")
                     else name) annots)) prog new_exps ++
       MAP (fun (n,args,e) =>
         (n,args,e,Metadata (misc.lookup_any (n - num_stubs max_app) src_names
           (mlit "unknown_clos_fun")) [])) aux) := by
  intro m p
  simp only [compile_prog, compile_exp_sing_eq.2]

/- HOL4: !f x. (\(a,b). f a b) x = f (FST x) (SND x) -/
theorem pair_lem1 {α β γ : Type} :
    ∀ (f : α → β → γ) (x : α × β), (fun (a,b) => f a b) x = f x.1 x.2 := by
  intros
  rfl

/- HOL4: !x y z. (x,y) = z ⇔ x = FST z ∧ y = SND z -/
theorem pair_lem2 {α β : Type} :
    ∀ (x : α) (y : β) (z : α × β), (x,y) = z ↔ x = z.1 ∧ y = z.2 := by
  intro x y z
  cases z
  simp

/- HOL4: !max_app xs aux.
      let (c,aux1) = compile_exps max_app xs aux in
        (LENGTH c = LENGTH xs) /\ ?ys. aux1 = ys ++ aux -/
theorem compile_exps_acc :
    ∀ max_app xs aux,
      let (c,aux1) := compile_exps max_app xs aux
      LENGTH c = LENGTH xs ∧ ∃ ys, aux1 = ys ++ aux := by
  intro m xs aux
  have trans : ∀ a b c : Aux.Code,
      (∃ ys, b = ys ++ a) → (∃ ys, c = ys ++ b) → ∃ ys, c = ys ++ a := by
    rintro a b c ⟨ys,rfl⟩ ⟨zs,rfl⟩
    exact ⟨zs ++ ys, (List.append_assoc _ _ _).symm⟩
  have cons : ∀ (a b : Aux.Code) z,
      (∃ ys, b = ys ++ a) → ∃ ys, z::b = ys ++ a := by
    rintro a b z ⟨ys,rfl⟩
    exact ⟨z::ys,rfl⟩
  have build : ∀ i xs a, ∃ ys, (build_aux i xs a).2 = ys ++ a := by
    intro i xs
    induction xs generalizing i with
    | nil => intro a; exact ⟨[],rfl⟩
    | cons x xs ih =>
      intro a
      obtain ⟨ys,h⟩ := ih (i+2) ((i,x)::a)
      exact ⟨ys ++ [(i,x)], by simpa [build_aux,List.append_assoc] using h⟩
  have acc := compile_exp_sing.mutual_induct m
    (fun x a => ∃ ys, (compile_exp_sing m x a).2 = ys ++ a)
    (fun xs a => ∃ ys, (Aux.compileFns m xs a).2 = ys ++ a)
    (fun xs a => ∃ ys, (compile_exp_list m xs a).2 = ys ++ a)
  have acc' : (∀ x a, ∃ ys, (compile_exp_sing m x a).2 = ys ++ a) ∧
      (∀ xs a, ∃ ys, (Aux.compileFns m xs a).2 = ys ++ a) ∧
      (∀ xs a, ∃ ys, (compile_exp_list m xs a).2 = ys ++ a) := by
    apply acc
    all_goals clear acc
    all_goals intros
    case case11 a p w x a1 l vs n y z a2 he b z' a3 hx ihf ihx =>
      have hfa : ∃ ys, a2 = ys ++ a1 := by simpa only [he] using ihf
      have hxa : ∃ ys, a3 = ys ++ (l,n+1,b)::a2 := by simpa only [hx] using ihx
      have ht := trans a1 ((l,n+1,b)::a2) a3 (cons a1 a2 _ hfa) hxa
      dsimp only [l,vs,b] at hx
      simpa only [compile_exp_sing, he, hx] using ht
    case case12 a p w x a1 l vs aa ab rest es a2 he n a3 z a4 hx ns hb ihf ihx =>
      have hba := build l (MAP2 (code_for_recc_case ((aa::ab::rest).length+vs.length)) ns es) a2
      rw [hb] at hba
      have hfa : ∃ ys, a2 = ys ++ a1 := by simpa only [he] using ihf
      have hxa : ∃ ys, a4 = ys ++ a3 := by simpa only [hx] using ihx
      dsimp only [l,vs,ns] at hb
      simpa only [compile_exp_sing, he, hb, hx] using
        trans a1 a3 a4 (trans a1 a2 a3 hfa hba) hxa
    all_goals simp only [compile_exp_sing,compile_exp_list,Aux.compileFns, *]
    all_goals try simp_all only [Prod.snd]
    all_goals first
      | exact ⟨[],rfl⟩
      | assumption
      | (solve | apply cons; assumption)
      | (solve | apply trans <;> first
          | assumption
          | (solve | apply cons; assumption)
          | (solve | apply trans <;> assumption))
  have len : ∀ xs a, (compile_exp_list m xs a).1.length = xs.length := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons x xs ih => intro a; simp [compile_exp_list,ih]
  rw [compile_exp_sing_eq.2]
  exact ⟨len xs aux,acc'.2.2 xs aux⟩

/- HOL4: (compile_exps max_app xs aux = (c,aux1)) ==> (LENGTH c = LENGTH xs) -/
theorem compile_exps_LENGTH (max_app : Nat) (xs : List closLang.exp) (aux : Aux.Code) (c : List exp) (aux1 : Aux.Code) :
    compile_exps max_app xs aux = (c,aux1) → LENGTH c = LENGTH xs := by
  have len : ∀xs a, (compile_exp_list max_app xs a).1.length = xs.length := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons x xs ih => intro a; simp [compile_exp_list, ih]
  intro h
  have hh := len xs aux
  rw [← compile_exp_sing_eq.2, h] at hh
  exact hh

/- HOL4: (compile_exps max_app [x] aux = (c,aux1)) ==> ?d. c = [d] -/
theorem compile_exps_SING (max_app : Nat) (x : closLang.exp) (aux : Aux.Code) (c : List exp) (aux1 : Aux.Code) :
    compile_exps max_app [x] aux = (c,aux1) → ∃d, c = [d] := by
  intro h
  exact ⟨(compile_exp_sing max_app x aux).1,(congrArg Prod.fst h).symm⟩

/- HOL4: !max_app xs x aux.
      compile_exps max_app (x::xs) aux =
      (let (c1,aux1) = compile_exps max_app [x] aux in
       let (c2,aux2) = compile_exps max_app xs aux1 in
         (c1 ++ c2,aux2)) -/
theorem compile_exps_CONS :
    ∀max_app xs x aux,
      compile_exps max_app (x::xs) aux =
      (let (c1,aux1) := compile_exps max_app [x] aux
       let (c2,aux2) := compile_exps max_app xs aux1
       (c1 ++ c2,aux2)) := by
  intro m xs x a
  cases xs <;> simp [compile_exps]

/- HOL4: !xs x aux max_app.
      compile_exps max_app (SNOC x xs) aux =
      (let (c1,aux1) = compile_exps max_app xs aux in
       let (c2,aux2) = compile_exps max_app [x] aux1 in
         (c1 ++ c2,aux2)) -/
theorem compile_exps_SNOC :
    ∀xs x aux max_app,
      compile_exps max_app (SNOC x xs) aux =
      (let (c1,aux1) := compile_exps max_app xs aux
       let (c2,aux2) := compile_exps max_app [x] aux1
       (c1 ++ c2,aux2)) := by
  intro xs
  induction xs with
  | nil => intros; simp [SNOC, compile_exps]
  | cons y ys ih =>
    intro x aux m
    simp only [SNOC, compile_exp_sing_eq.2] at ih ⊢
    simp [compile_exp_list, ih]

/- HOL4: !ts1 ts2 ts3 xs ys.
      (xs,ys) = code_split ts1 ts2 ts3 /\ ts2 <> [] /\ ts3 <> [] ==>
      xs <> [] /\ ys <> [] -/
theorem code_split_NULL {α : Type} :
    ∀ (ts1 : List α) ts2 ts3 xs ys, (xs,ys) = code_split ts1 ts2 ts3 ∧ ts2 ≠ [] ∧ ts3 ≠ [] → xs ≠ [] ∧ ys ≠ [] := by
  intro ts1
  induction ts1 with
  | nil => intro ts2 ts3 xs ys h; cases h.1; exact h.2
  | cons z zs ih =>
    intro ts2 ts3 xs ys h
    exact ih (z::ts3) ts2 xs ys ⟨h.1,List.cons_ne_nil _ _,h.2.1⟩

/- HOL4: !ts1 ts2 ts3 xs ys.
      (xs,ys) = code_split ts1 ts2 ts3 ==>
      LENGTH xs + LENGTH ys = LENGTH ts1 + LENGTH ts2 + LENGTH ts3 -/
theorem code_split_LENGTH {α : Type} :
    ∀ (ts1 : List α) ts2 ts3 xs ys, (xs,ys) = code_split ts1 ts2 ts3 → LENGTH xs + LENGTH ys = LENGTH ts1 + LENGTH ts2 + LENGTH ts3 := by
  intro ts1
  induction ts1 with
  | nil => intro ts2 ts3 xs ys h; cases h; simp [code_split]
  | cons z zs ih =>
    intro ts2 ts3 xs ys h
    have hh := ih (z::ts3) ts2 xs ys h
    simp only [LENGTH, List.length_cons] at hh ⊢
    omega

/- HOL4: extract_name xs =
    case xs of
    | [] => (0,xs)
    | (x::xs) =>
      pmatch x of
        (Op t (IntOp (Const i)) []) =>
          (if i < 0 then (0,x::xs) else
            (Num (ABS i), if xs = [] then [x] else xs))
      | _ => (0,x::xs) -/
theorem extract_name_pmatch (xs : List closLang.exp) :
    extract_name xs =
      match xs with
      | [] => (0,xs)
      | x::ys =>
        match x with
        | .Op _ (.IntOp (.Const i)) [] =>
          if i < 0 then (0,x::ys) else (i.natAbs, if ys = [] then [x] else ys)
        | _ => (0,x::ys) := by
  have unique (P : Nat → Prop) (k : Nat) (h : ∀ n, P n ↔ n = k) :
      option_some P = some k := by
    have he : ∃ n, P n := ⟨k, (h k).mpr rfl⟩
    rw [option_some, dif_pos he]
    congr 1
    exact (h _).mp (Classical.epsilon_spec he)
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases x <;> try simp [extract_name, option_some]
    rename_i t op args
    cases op <;> try simp [extract_name, option_some]
    rename_i iop
    cases iop <;> try simp [extract_name, option_some]
    rename_i i
    cases args with
    | cons a args => simp [extract_name, option_some]
    | nil =>
      cases i with
      | ofNat n =>
        have hh := unique (fun x : Nat => (n : Int) = (x : Int)) n (by
          intro x
          constructor <;> intro h <;> omega)
        simpa [extract_name, option_some] using congrArg
          (fun z : Option Nat => match z with
            | none => (0, closLang.exp.Op t (.IntOp (.Const (n : Int))) [] :: xs)
            | some k => (k, if xs = [] then [closLang.exp.Op t (.IntOp (.Const (n : Int))) []] else xs)) hh
      | negSucc n => simp [extract_name, option_some]

end clos_to_bvl
