import CakeML.Candle.Prover.Compute.ComputeExec

noncomputable section
open Classical
namespace compute
open HOL mlstring holSyntax compute_syntax compute_eval ml_monadBase
open holKernel (Sequent thm failwith mk_eq dest_eq dest_const handle_Clash)
open compute_exec (exec build_funs to_ce cv2term)

/- HOL4: Overload return[local] = “st_ex_return” -/
local instance : Monad holKernel.M where
  pure := st_ex_return
  bind := st_ex_bind

set_option maxHeartbeats 1500000

/- HOL4: Definition compute_thms_def:
  compute_thms = MAP (Sequent []) [
    (* COND_TRUE  *) _COND _TRUE _M _N === _M;
    (* COND_FALSE *) _COND _FALSE _M _N === _N;
    (* IF_TRUE    *) _IF _TRUE _X _Y === _X;
    (* IF_FALSE   *) _IF _FALSE _X _Y === _Y;
    (* NUMERAL    *) _NUMERAL _N === _N;
    (* BIT0       *) _BIT0 _N === _ADD _N _N;
    (* BIT1       *) _BIT1 _N === _SUC (_ADD _N _N);
    (* ADD        *) _ADD (_NUMERAL _0) _N === _N;
    (* ADD        *) _ADD (_SUC _M) _N === _SUC (_ADD _M _N);
    (* SUB        *) _SUB (_NUMERAL _0) _N === _NUMERAL _0;
    (* SUB        *) _SUB _M (_NUMERAL _0) === _M;
    (* SUB        *) _SUB (_SUC _M) (_SUC _N) === _SUB _M _N;
    (* MUL        *) _MUL (_NUMERAL _0) _N === _NUMERAL _0;
    (* MUL        *) _MUL (_SUC _M) _N === _ADD _N (_MUL _M _N);
    (* DIV        *) _DIV _M _N ===
                     _COND (_N === _NUMERAL _0) (_NUMERAL _0)
                           (_COND (_LESS _M _N) (_NUMERAL _0)
                                  (_SUC (_DIV (_SUB _M _N) _N)));
    (* MOD        *) _MOD _M _N ===
                     _COND (_N === _NUMERAL _0) _M
                           (_COND (_LESS _M _N) _M
                                  (_MOD (_SUB _M _N) _N));
    (* LESS       *) _LESS _M (_NUMERAL _0) === _FALSE;
    (* LESS       *) _LESS (_NUMERAL _0) (_SUC _N) === _TRUE;
    (* LESS       *) _LESS (_SUC _M) (_SUC _N) === _LESS _M _N;
    (* EQ         *) (_NUMERAL _0 === _NUMERAL _0) === _TRUE;
    (* EQ         *) (_NUMERAL _0 === _SUC _N) === _FALSE;
    (* EQ         *) (_SUC _M === _NUMERAL _0) === _FALSE;
    (* EQ         *) (_SUC _M === _SUC _N) === (_M === _N);
    (* CEXP_ADD   *) _CEXP_ADD (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_ADD _M _N);
    (* CEXP_ADD   *) _CEXP_ADD (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                     _CEXP_NUM _M;
    (* CEXP_ADD   *) _CEXP_ADD (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                     _CEXP_NUM _N;
    (* CEXP_ADD   *) _CEXP_ADD (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                     _CEXP_NUM (_NUMERAL _0);
    (* CEXP_SUB   *) _CEXP_SUB (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_SUB _M _N);
    (* CEXP_SUB   *) _CEXP_SUB (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                     _CEXP_NUM _M;
    (* CEXP_SUB   *) _CEXP_SUB (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_NUMERAL _0);
    (* CEXP_SUB   *) _CEXP_SUB (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                     _CEXP_NUM (_NUMERAL _0);
    (* CEXP_MUL   *) _CEXP_MUL (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_MUL _M _N);
    (* CEXP_MUL   *) _CEXP_MUL (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                     _CEXP_NUM (_NUMERAL _0);
    (* CEXP_MUL   *) _CEXP_MUL (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_NUMERAL _0);
    (* CEXP_MUL   *) _CEXP_MUL (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                     _CEXP_NUM (_NUMERAL _0);
    (* CEXP_DIV   *) _CEXP_DIV (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_DIV _M _N);
    (* CEXP_DIV   *) _CEXP_DIV (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                     _CEXP_NUM (_NUMERAL _0);
    (* CEXP_DIV   *) _CEXP_DIV (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_NUMERAL _0);
    (* CEXP_DIV   *) _CEXP_DIV (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                     _CEXP_NUM (_NUMERAL _0);
    (* CEXP_MOD   *) _CEXP_MOD (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_MOD _M _N);
    (* CEXP_MOD   *) _CEXP_MOD (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                     _CEXP_NUM _M;
    (* CEXP_MOD   *) _CEXP_MOD (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_NUMERAL _0);
    (* CEXP_MOD   *) _CEXP_MOD (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                     _CEXP_NUM (_NUMERAL _0);
    (* CEXP_LESS  *) _CEXP_LESS (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_COND (_LESS _M _N) (_SUC (_NUMERAL _0))
                                                    (_NUMERAL _0));
    (* CEXP_LESS  *) _CEXP_LESS (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                     _CEXP_NUM (_NUMERAL _0);
    (* CEXP_LESS  *) _CEXP_LESS (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_NUMERAL _0);
    (* CEXP_LESS  *) _CEXP_LESS (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                     _CEXP_NUM (_NUMERAL _0);
    (* CEXP_IF    *) _CEXP_IF (_CEXP_NUM (_SUC _M)) _P1 _Q1 === _P1;
    (* CEXP_IF    *) _CEXP_IF (_CEXP_PAIR _P2 _Q2) _P1 _Q1 === _Q1;
    (* CEXP_IF    *) _CEXP_IF (_CEXP_NUM (_NUMERAL _0)) _P1 _Q1 === _Q1;
    (* CEXP_FST   *) _CEXP_FST (_CEXP_PAIR _P1 _Q1) === _P1;
    (* CEXP_FST   *) _CEXP_FST (_CEXP_NUM _M) === _CEXP_NUM (_NUMERAL _0);
    (* CEXP_SND   *) _CEXP_SND (_CEXP_PAIR _P1 _Q1) === _Q1;
    (* CEXP_SND   *) _CEXP_SND (_CEXP_NUM _M) === _CEXP_NUM (_NUMERAL _0);
    (* CEXP_ISPAIR*) _CEXP_ISPAIR (_CEXP_PAIR _P1 _Q1) ===
                     _CEXP_NUM (_SUC (_NUMERAL _0));
    (* CEXP_ISPAIR*) _CEXP_ISPAIR (_CEXP_NUM _M) ===
                     _CEXP_NUM (_NUMERAL _0);
    (* CEXP_EQ    *) _CEXP_EQ _P1 _Q1 ===
                     _CEXP_NUM (_COND (_P1 === _Q1)
                                      (_SUC (_NUMERAL _0))
                                      (_NUMERAL _0));
    (* PAIR_EQ1   *) (_CEXP_PAIR _P1 _Q1 === _CEXP_PAIR _P2 _Q2) ===
                     (_IF (_P1 === _P2) (_Q1 === _Q2) _FALSE);
    (* PAIR_EQ2   *) (_CEXP_NUM _M === _CEXP_NUM _N) === (_M === _N);
    (* PAIR_EQ3   *) (_CEXP_NUM _M === _CEXP_PAIR _P1 _Q1) === _FALSE;
    (* PAIR_EQ4   *) (_CEXP_PAIR _P1 _Q1 === _CEXP_NUM _N) === _FALSE;
    (* LET        *) (_LET _F _P1 === Comb _F _P1)
  ] -/
def compute_thms : List thm := List.map (Sequent []) [
  _COND _TRUE _M _N === _M,
  _COND _FALSE _M _N === _N,
  _IF _TRUE _X _Y === _X,
  _IF _FALSE _X _Y === _Y,
  _NUMERAL _N === _N,
  _BIT0 _N === _ADD _N _N,
  _BIT1 _N === _SUC (_ADD _N _N),
  _ADD (_NUMERAL _0) _N === _N,
  _ADD (_SUC _M) _N === _SUC (_ADD _M _N),
  _SUB (_NUMERAL _0) _N === _NUMERAL _0,
  _SUB _M (_NUMERAL _0) === _M,
  _SUB (_SUC _M) (_SUC _N) === _SUB _M _N,
  _MUL (_NUMERAL _0) _N === _NUMERAL _0,
  _MUL (_SUC _M) _N === _ADD _N (_MUL _M _N),
  _DIV _M _N === _COND (_N === _NUMERAL _0) (_NUMERAL _0) (_COND (_LESS _M _N) (_NUMERAL _0) (_SUC (_DIV (_SUB _M _N) _N))),
  _MOD _M _N === _COND (_N === _NUMERAL _0) _M (_COND (_LESS _M _N) _M (_MOD (_SUB _M _N) _N)),
  _LESS _M (_NUMERAL _0) === _FALSE,
  _LESS (_NUMERAL _0) (_SUC _N) === _TRUE,
  _LESS (_SUC _M) (_SUC _N) === _LESS _M _N,
  (_NUMERAL _0 === _NUMERAL _0) === _TRUE,
  (_NUMERAL _0 === _SUC _N) === _FALSE,
  (_SUC _M === _NUMERAL _0) === _FALSE,
  (_SUC _M === _SUC _N) === (_M === _N),
  _CEXP_ADD (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_ADD _M _N),
  _CEXP_ADD (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM _M,
  _CEXP_ADD (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM _N,
  _CEXP_ADD (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_SUB (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_SUB _M _N),
  _CEXP_SUB (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM _M,
  _CEXP_SUB (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_SUB (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_MUL (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_MUL _M _N),
  _CEXP_MUL (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_MUL (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_MUL (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_DIV (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_DIV _M _N),
  _CEXP_DIV (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_DIV (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_DIV (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_MOD (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_MOD _M _N),
  _CEXP_MOD (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM _M,
  _CEXP_MOD (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_MOD (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_LESS (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_COND (_LESS _M _N) (_SUC (_NUMERAL _0)) (_NUMERAL _0)),
  _CEXP_LESS (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_LESS (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_LESS (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_IF (_CEXP_NUM (_SUC _M)) _P1 _Q1 === _P1,
  _CEXP_IF (_CEXP_PAIR _P2 _Q2) _P1 _Q1 === _Q1,
  _CEXP_IF (_CEXP_NUM (_NUMERAL _0)) _P1 _Q1 === _Q1,
  _CEXP_FST (_CEXP_PAIR _P1 _Q1) === _P1,
  _CEXP_FST (_CEXP_NUM _M) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_SND (_CEXP_PAIR _P1 _Q1) === _Q1,
  _CEXP_SND (_CEXP_NUM _M) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_ISPAIR (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM (_SUC (_NUMERAL _0)),
  _CEXP_ISPAIR (_CEXP_NUM _M) === _CEXP_NUM (_NUMERAL _0),
  _CEXP_EQ _P1 _Q1 === _CEXP_NUM (_COND (_P1 === _Q1) (_SUC (_NUMERAL _0)) (_NUMERAL _0)),
  (_CEXP_PAIR _P1 _Q1 === _CEXP_PAIR _P2 _Q2) === (_IF (_P1 === _P2) (_Q1 === _Q2) _FALSE),
  (_CEXP_NUM _M === _CEXP_NUM _N) === (_M === _N),
  (_CEXP_NUM _M === _CEXP_PAIR _P1 _Q1) === _FALSE,
  (_CEXP_PAIR _P1 _Q1 === _CEXP_NUM _N) === _FALSE,
  (_LET _F _P1 === Comb _F _P1)]

/- HOL4: Definition compute_init_def:
  compute_init ths ⇔ ths = compute_thms -/
def compute_init (ths : List thm) := ths = compute_thms

/- HOL4: Definition compute_add_def:
  compute_add ths tm =
    if ¬ (compute_init ths) then
      failwith «compute_add: wrong theorems provided for initialization»
    else
    do (l,r) <- dest_binary _ADD_TM tm;
       x <- dest_numeral l;
       y <- dest_numeral r;
       res <<- num2bit (x + y);
       c <- mk_eq (tm,_NUMERAL res);
       return (Sequent [] c)
    od ++ failwith «compute_add» -/
def compute_add (ths : List thm) (tm : term) : holKernel.M thm :=
  if ¬ compute_init ths then
    failwith (mlit "compute_add: wrong theorems provided for initialization")
  else otherwise ((do
    let (l,r) ← dest_binary _ADD_TM tm
    let x ← dest_numeral l
    let y ← dest_numeral r
    let res := num2bit (x+y)
    return Sequent [] (← mk_eq (tm,_NUMERAL res))) : holKernel.M thm) (failwith (mlit "compute_add"))

/- HOL4: Definition const_list_def:
  const_list (Var n) = [] ∧
  const_list (Num n) = [] ∧
  const_list (Pair x y) = const_list x ++ const_list y ∧
  const_list (Uop uop x) = const_list x ∧
  const_list (Binop bop x y) = const_list x ++ const_list y ∧
  const_list (If x y z) = const_list x ++ const_list y ++ const_list z ∧
  const_list (Let s x y) = const_list x ++ const_list y ∧
  const_list (App s xs) = (s,LENGTH xs)::FLAT (MAP const_list xs) -/
def const_list : compute_exp → List (mlstring × Nat)
  | .Var n => []
  | .Num _ => []
  | .Pair x y | .Binop _ x y => const_list x ++ const_list y
  | .Uop _ x => const_list x
  | .If x y z => const_list x ++ const_list y ++ const_list z
  | .Let s x y => const_list x ++ const_list y
  | .App s xs => (s,xs.length) :: (xs.map const_list).flatten

/- HOL4: Definition var_list_def:
  var_list (Var n) = [n] ∧
  var_list (Num n) = [] ∧
  var_list (Pair x y) = var_list x ++ var_list y ∧
  var_list (Uop uop x) = var_list x ∧
  var_list (Binop bop x y) = var_list x ++ var_list y ∧
  var_list (If x y z) = var_list x ++ var_list y ++ var_list z ∧
  var_list (Let s x y) = var_list x ++ FILTER (λn. n ≠ s) (var_list y) ∧
  var_list (App s xs) = FLAT (MAP var_list xs) -/
def var_list : compute_exp → List mlstring
  | .Var n => [n]
  | .Num _ => []
  | .Pair x y | .Binop _ x y => var_list x ++ var_list y
  | .Uop _ x => var_list x
  | .If x y z => var_list x ++ var_list y ++ var_list z
  | .Let s x y => var_list x ++ FILTER (fun a => a ≠ s) (var_list y)
  | .App s xs => (xs.map var_list).flatten

/- HOL4: Definition check_var_def:
  check_var (Var s ty) =
    (if ty = Cexp then return s else
      failwith («Kernel.compute: ill-typed variable: » ^ s)) ∧
  check_var _ =
    failwith «Kernel.compute: non-variable argument on lhs of equation» -/
def check_var : term → holKernel.M mlstring
  | .Var s ty =>
    if ty = Cexp then pure s
    else failwith (strcat (mlit "Kernel.compute: ill-typed variable: ") s)
  | _ => failwith (mlit "Kernel.compute: non-variable argument on lhs of equation")

/- HOL4: Definition check_eqn_def:
  check_eqn (Sequent h c) =
      do
        if h = [] then return () else
          failwith «Kernel.compute: non-empty hypotheses in equation»;
        (ls,r) <- dest_eq c;
        (f,vs) <- case list_dest_comb [] ls of
                  | f::vs =>
                      if ALL_DISTINCT vs then return (f,vs)
                      else failwith «Kernel.compute: variables not distinct»
                  | _ => failwith «»;
        (nm,ty) <- dest_const f ++
                failwith «Kernel.compute: not a constant being applied on lhs»;
        args <- map check_var vs;
        case dest_cexp r of
        | NONE => failwith «Kernel.compute: rhs is not a cexp»
        | SOME cv =>
            do
              if EVERY (λv. MEM v args) (var_list cv) then return () else
                failwith «Kernel.compute: rhs contains free variable»;
              return (nm,args,cv)
            od
      od -/
def check_eqn : thm → holKernel.M (mlstring × List mlstring × compute_exp)
  | Sequent h c => do
    if h ≠ [] then failwith (mlit "Kernel.compute: non-empty hypotheses in equation") else
    let (ls,r) ← dest_eq c
    match list_dest_comb [] ls with
    | [] => failwith (mlit "")
    | f::vs =>
      if ¬ ALL_DISTINCT vs then failwith (mlit "Kernel.compute: variables not distinct") else
      let (nm,_) ← otherwise (dest_const f)
        (failwith (mlit "Kernel.compute: not a constant being applied on lhs"))
      let args ← compute_eval.map check_var vs
      match dest_cexp r with
      | none => failwith (mlit "Kernel.compute: rhs is not a cexp")
      | some cv =>
        if EVERY (fun v => v ∈ args) (var_list cv) then return (nm,args,cv)
        else failwith (mlit "Kernel.compute: rhs contains free variable")

/- HOL4: Definition compute_default_clock:
  compute_default_clock = 1000000000 -/
def compute_default_clock : Nat := 1000000000

/- HOL4: Definition check_consts_def:
  check_consts ars fn rhs =
    if EVERY (λ(c,n). MEM (c,n) ars) (const_list rhs) then return () else
    failwith («Kernel.compute: rhs of » ^ fn ^ « has a constant » ^
              «with no equation associated to it.») -/
def check_consts (ars : List (mlstring × Nat)) (fn : mlstring) (rhs : compute_exp) : holKernel.M Unit :=
  if EVERY (fun p => p ∈ ars) (const_list rhs) then pure ()
  else failwith (strcat (strcat (mlit "Kernel.compute: rhs of ") fn)
    (mlit " has a constant with no equation associated to it."))

/- HOL4: Definition check_cexp_closed_def:
  check_cexp_closed bvs (Var n) = MEM n bvs ∧
  check_cexp_closed bvs (Num n) = T ∧
  check_cexp_closed bvs (Pair p q) =
    EVERY (check_cexp_closed bvs) [p;q] ∧
  check_cexp_closed bvs (Uop uop p) =
    check_cexp_closed bvs p ∧
  check_cexp_closed bvs (Binop bop p q) =
    EVERY (check_cexp_closed bvs) [p;q] ∧
  check_cexp_closed bvs (If p q r) =
    EVERY (check_cexp_closed bvs) [p;q;r] ∧
  check_cexp_closed bvs (Let s p q) =
    (check_cexp_closed bvs p ∧ check_cexp_closed (s::bvs) q) ∧
  check_cexp_closed bvs (App f cs) =
    EVERY (check_cexp_closed bvs) cs -/
def check_cexp_closed (bvs : List mlstring) : compute_exp → Prop
  | .Var n => n ∈ bvs
  | .Num _ => True
  | .Pair p q | .Binop _ p q => check_cexp_closed bvs p ∧ check_cexp_closed bvs q
  | .Uop _ p => check_cexp_closed bvs p
  | .If p q r => check_cexp_closed bvs p ∧ check_cexp_closed bvs q ∧ check_cexp_closed bvs r
  | .Let s p q => check_cexp_closed bvs p ∧ check_cexp_closed (s::bvs) q
  | .App _ cs => ∀ c ∈ cs, check_cexp_closed bvs c

/- HOL4: Definition compute_def:
  compute (ths,ceqs) tm =
    flip handle_Clash (λe. failwith «impossible» ) $
    if ¬compute_init ths then
      failwith «Kernel.compute: wrong theorems provided for initialization»
    else
    case dest_cexp tm of
    | NONE => failwith «Kernel.compute: term is not a compute_exp»
    | SOME cexp =>
        do
          if check_cexp_closed [] cexp then return () else
            failwith «Kernel.compute: free variables in starting expression»;
          ceqs <- map check_eqn ceqs;
          if ALL_DISTINCT (MAP FST ceqs) then return () else
            failwith «Kernel.compute: non-distinct function names in equations»;
          ars <<- MAP (λ(f,(n,r)). (f,LENGTH n)) ceqs;
          check_consts ars «starting cexpr» cexp;
          map (λ(f,(n,r)). check_consts ars f r) ceqs;
          res <- exec (build_funs ceqs) [] compute_default_clock (to_ce ceqs [] cexp);
          c <- mk_eq (tm, cv2term res);
          return (Sequent [] c)
        od -/
def compute (inputs : List thm × List thm) (tm : term) : holKernel.M thm :=
  handle_Clash (do
    if ¬ compute_init inputs.1 then
      failwith (mlit "Kernel.compute: wrong theorems provided for initialization")
    else
      match dest_cexp tm with
      | none => failwith (mlit "Kernel.compute: term is not a compute_exp")
      | some e =>
        if ¬ check_cexp_closed [] e then
          failwith (mlit "Kernel.compute: free variables in starting expression")
        else
          let eqs ← compute_eval.map check_eqn inputs.2
          if ¬ ALL_DISTINCT (eqs.map Prod.fst) then
            failwith (mlit "Kernel.compute: non-distinct function names in equations")
          else
            let ars := eqs.map (fun (f,ns,_) => (f,ns.length))
            check_consts ars (mlit "starting cexpr") e
            let _ ← compute_eval.map (fun (f,_,r) => check_consts ars f r) eqs
            let res ← exec (build_funs eqs) [] compute_default_clock (to_ce eqs [] e)
            return Sequent [] (← mk_eq (tm, cv2term res)))
    (fun _ => failwith (mlit "impossible"))

/- HOL4: compute_thms = [
    Sequent [] (_COND _TRUE _M _N === _M);
    Sequent [] (_COND _FALSE _M _N === _N);
    Sequent [] (_IF _TRUE _X _Y === _X);
    Sequent [] (_IF _FALSE _X _Y === _Y);
    Sequent [] (_NUMERAL _N === _N);
    Sequent [] (_BIT0 _N === _ADD _N _N);
    Sequent [] (_BIT1 _N === _SUC (_ADD _N _N));
    Sequent [] (_ADD (_NUMERAL _0) _N === _N);
    Sequent [] (_ADD (_SUC _M) _N === _SUC (_ADD _M _N));
    Sequent [] (_SUB (_NUMERAL _0) _N === _NUMERAL _0);
    Sequent [] (_SUB _M (_NUMERAL _0) === _M);
    Sequent [] (_SUB (_SUC _M) (_SUC _N) === _SUB _M _N);
    Sequent [] (_MUL (_NUMERAL _0) _N === _NUMERAL _0);
    Sequent [] (_MUL (_SUC _M) _N === _ADD _N (_MUL _M _N));
    Sequent [] (_DIV _M _N ===
                     _COND (_N === _NUMERAL _0) (_NUMERAL _0)
                           (_COND (_LESS _M _N) (_NUMERAL _0)
                                  (_SUC (_DIV (_SUB _M _N) _N))));
    Sequent [] (_MOD _M _N ===
                     _COND (_N === _NUMERAL _0) _M
                           (_COND (_LESS _M _N) _M
                                  (_MOD (_SUB _M _N) _N)));
    Sequent [] (_LESS _M (_NUMERAL _0) === _FALSE);
    Sequent [] (_LESS (_NUMERAL _0) (_SUC _N) === _TRUE);
    Sequent [] (_LESS (_SUC _M) (_SUC _N) === _LESS _M _N);
    Sequent [] ((_NUMERAL _0 === _NUMERAL _0) === _TRUE);
    Sequent [] ((_NUMERAL _0 === _SUC _N) === _FALSE);
    Sequent [] ((_SUC _M === _NUMERAL _0) === _FALSE);
    Sequent [] ((_SUC _M === _SUC _N) === (_M === _N));
    Sequent [] (_CEXP_ADD (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_ADD _M _N));
    Sequent [] (_CEXP_ADD (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                     _CEXP_NUM _M);
    Sequent [] (_CEXP_ADD (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                     _CEXP_NUM _N);
    Sequent [] (_CEXP_ADD (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                     _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_SUB (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_SUB _M _N));
    Sequent [] (_CEXP_SUB (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                     _CEXP_NUM _M);
    Sequent [] (_CEXP_SUB (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_SUB (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                     _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_MUL (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_MUL _M _N));
    Sequent [] (_CEXP_MUL (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                     _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_MUL (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_MUL (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                     _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_DIV (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_DIV _M _N));
    Sequent [] (_CEXP_DIV (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                     _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_DIV (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_DIV (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                     _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_MOD (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_MOD _M _N));
    Sequent [] (_CEXP_MOD (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                     _CEXP_NUM _M);
    Sequent [] (_CEXP_MOD (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_MOD (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                     _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_LESS (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_COND (_LESS _M _N) (_SUC (_NUMERAL _0))
                                                    (_NUMERAL _0)));
    Sequent [] (_CEXP_LESS (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                     _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_LESS (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                     _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_LESS (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                     _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_IF (_CEXP_NUM (_SUC _M)) _P1 _Q1 === _P1);
    Sequent [] (_CEXP_IF (_CEXP_PAIR _P2 _Q2) _P1 _Q1 === _Q1);
    Sequent [] (_CEXP_IF (_CEXP_NUM (_NUMERAL _0)) _P1 _Q1 === _Q1);
    Sequent [] (_CEXP_FST (_CEXP_PAIR _P1 _Q1) === _P1);
    Sequent [] (_CEXP_FST (_CEXP_NUM _M) === _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_SND (_CEXP_PAIR _P1 _Q1) === _Q1);
    Sequent [] (_CEXP_SND (_CEXP_NUM _M) === _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_ISPAIR (_CEXP_PAIR _P1 _Q1) ===
                     _CEXP_NUM (_SUC (_NUMERAL _0)));
    Sequent [] (_CEXP_ISPAIR (_CEXP_NUM _M) ===
                     _CEXP_NUM (_NUMERAL _0));
    Sequent [] (_CEXP_EQ _P1 _Q1 ===
                     _CEXP_NUM (_COND (_P1 === _Q1)
                                      (_SUC (_NUMERAL _0))
                                      (_NUMERAL _0)));
    Sequent [] ((_CEXP_PAIR _P1 _Q1 === _CEXP_PAIR _P2 _Q2) ===
                     (_IF (_P1 === _P2) (_Q1 === _Q2) _FALSE));
    Sequent [] ((_CEXP_NUM _M === _CEXP_NUM _N) === (_M === _N));
    Sequent [] ((_CEXP_NUM _M === _CEXP_PAIR _P1 _Q1) === _FALSE);
    Sequent [] ((_CEXP_PAIR _P1 _Q1 === _CEXP_NUM _N) === _FALSE);
    Sequent [] ((_LET _F _P1 === Comb _F _P1))
  ] -/
theorem compute_thms_def :
    compute_thms = [
      Sequent [] (_COND _TRUE _M _N === _M),
      Sequent [] (_COND _FALSE _M _N === _N),
      Sequent [] (_IF _TRUE _X _Y === _X),
      Sequent [] (_IF _FALSE _X _Y === _Y),
      Sequent [] (_NUMERAL _N === _N),
      Sequent [] (_BIT0 _N === _ADD _N _N),
      Sequent [] (_BIT1 _N === _SUC (_ADD _N _N)),
      Sequent [] (_ADD (_NUMERAL _0) _N === _N),
      Sequent [] (_ADD (_SUC _M) _N === _SUC (_ADD _M _N)),
      Sequent [] (_SUB (_NUMERAL _0) _N === _NUMERAL _0),
      Sequent [] (_SUB _M (_NUMERAL _0) === _M),
      Sequent [] (_SUB (_SUC _M) (_SUC _N) === _SUB _M _N),
      Sequent [] (_MUL (_NUMERAL _0) _N === _NUMERAL _0),
      Sequent [] (_MUL (_SUC _M) _N === _ADD _N (_MUL _M _N)),
      Sequent [] (_DIV _M _N === _COND (_N === _NUMERAL _0) (_NUMERAL _0) (_COND (_LESS _M _N) (_NUMERAL _0) (_SUC (_DIV (_SUB _M _N) _N)))),
      Sequent [] (_MOD _M _N === _COND (_N === _NUMERAL _0) _M (_COND (_LESS _M _N) _M (_MOD (_SUB _M _N) _N))),
      Sequent [] (_LESS _M (_NUMERAL _0) === _FALSE),
      Sequent [] (_LESS (_NUMERAL _0) (_SUC _N) === _TRUE),
      Sequent [] (_LESS (_SUC _M) (_SUC _N) === _LESS _M _N),
      Sequent [] ((_NUMERAL _0 === _NUMERAL _0) === _TRUE),
      Sequent [] ((_NUMERAL _0 === _SUC _N) === _FALSE),
      Sequent [] ((_SUC _M === _NUMERAL _0) === _FALSE),
      Sequent [] ((_SUC _M === _SUC _N) === (_M === _N)),
      Sequent [] (_CEXP_ADD (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_ADD _M _N)),
      Sequent [] (_CEXP_ADD (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM _M),
      Sequent [] (_CEXP_ADD (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM _N),
      Sequent [] (_CEXP_ADD (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_SUB (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_SUB _M _N)),
      Sequent [] (_CEXP_SUB (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM _M),
      Sequent [] (_CEXP_SUB (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_SUB (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_MUL (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_MUL _M _N)),
      Sequent [] (_CEXP_MUL (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_MUL (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_MUL (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_DIV (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_DIV _M _N)),
      Sequent [] (_CEXP_DIV (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_DIV (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_DIV (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_MOD (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_MOD _M _N)),
      Sequent [] (_CEXP_MOD (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM _M),
      Sequent [] (_CEXP_MOD (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_MOD (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_LESS (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_COND (_LESS _M _N) (_SUC (_NUMERAL _0)) (_NUMERAL _0))),
      Sequent [] (_CEXP_LESS (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_LESS (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_LESS (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_IF (_CEXP_NUM (_SUC _M)) _P1 _Q1 === _P1),
      Sequent [] (_CEXP_IF (_CEXP_PAIR _P2 _Q2) _P1 _Q1 === _Q1),
      Sequent [] (_CEXP_IF (_CEXP_NUM (_NUMERAL _0)) _P1 _Q1 === _Q1),
      Sequent [] (_CEXP_FST (_CEXP_PAIR _P1 _Q1) === _P1),
      Sequent [] (_CEXP_FST (_CEXP_NUM _M) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_SND (_CEXP_PAIR _P1 _Q1) === _Q1),
      Sequent [] (_CEXP_SND (_CEXP_NUM _M) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_ISPAIR (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM (_SUC (_NUMERAL _0))),
      Sequent [] (_CEXP_ISPAIR (_CEXP_NUM _M) === _CEXP_NUM (_NUMERAL _0)),
      Sequent [] (_CEXP_EQ _P1 _Q1 === _CEXP_NUM (_COND (_P1 === _Q1) (_SUC (_NUMERAL _0)) (_NUMERAL _0))),
      Sequent [] ((_CEXP_PAIR _P1 _Q1 === _CEXP_PAIR _P2 _Q2) === (_IF (_P1 === _P2) (_Q1 === _Q2) _FALSE)),
      Sequent [] ((_CEXP_NUM _M === _CEXP_NUM _N) === (_M === _N)),
      Sequent [] ((_CEXP_NUM _M === _CEXP_PAIR _P1 _Q1) === _FALSE),
      Sequent [] ((_CEXP_PAIR _P1 _Q1 === _CEXP_NUM _N) === _FALSE),
      Sequent [] ((_LET _F _P1 === Comb _F _P1))] := by rfl

end compute
