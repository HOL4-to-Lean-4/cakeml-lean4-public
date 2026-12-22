import CakeML.Semantics.SemanticPrimitives
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.SemanticsSizes

noncomputable section
open Classical

namespace smallStep
open HOL ast ffi misc «namespace» semanticPrimitives

/- HOL4: ctxt_frame =
    Craise unit
  | Chandle unit ((pat # exp) list)
  | Capp op (v list) unit (exp list)
  | Cforce num
  | Clog lop unit exp
  | Cif unit exp exp
  | Cmat_check unit ((pat # exp) list) v
  | Cmat unit ((pat # exp) list) v
  | Clet (varN option) unit exp
  | Ccon (((modN, conN)id)option) (v list) unit (exp list)
  | Ctannot unit ast_t
  | Clannot unit locs
  | Cassert unit shape_assert -/
inductive ctxt_frame where
  | Craise : Unit → ctxt_frame
  | Chandle : Unit → List (pat × exp) → ctxt_frame
  | Capp : ast.op → List v → Unit → List exp → ctxt_frame
  | Cforce : Nat → ctxt_frame
  | Clog : lop → Unit → exp → ctxt_frame
  | Cif : Unit → exp → exp → ctxt_frame
  | Cmat_check : Unit → List (pat × exp) → v → ctxt_frame
  | Cmat : Unit → List (pat × exp) → v → ctxt_frame
  | Clet : Option varN → Unit → exp → ctxt_frame
  | Ccon : Option («namespace».id modN conN) → List v → Unit → List exp → ctxt_frame
  | Ctannot : Unit → ast_t → ctxt_frame
  | Clannot : Unit → ast.locs → ctxt_frame
  | Cassert : Unit → shape_assert → ctxt_frame

export ctxt_frame (Craise Chandle Capp Cforce Clog Cif Cmat_check Cmat Clet Ccon Ctannot Clannot Cassert)

/- HOL4: Type ctxt = ``: ctxt_frame # v sem_env`` -/
abbrev ctxt := ctxt_frame × sem_env v

/- HOL4: exp_val_exn = Exp exp | Val v | Exn v -/
inductive exp_val_exn where
  | Exp : exp → exp_val_exn
  | Val : v → exp_val_exn
  | Exn : v → exp_val_exn

export exp_val_exn (Exp Val Exn)

/- HOL4: Type small_store = ``: v store # 'ffi ffi_state # (num -> num -> bool)`` -/
abbrev small_store (φ : Type) := store v × ffi_state φ × (Nat → Nat → Prop)

/- HOL4: Type small_state = ``: v sem_env # 'ffi small_store # exp_val_exn # ctxt list`` -/
abbrev small_state (φ : Type) := sem_env v × small_store φ × exp_val_exn × List ctxt

/- HOL4: e_step_result =
     Estep ('ffi small_state)
   | Eabort abort
   | Estuck -/
inductive e_step_result (φ : Type) where
  | Estep : small_state φ → e_step_result φ
  | Eabort : abort → e_step_result φ
  | Estuck : e_step_result φ

export e_step_result (Estep Eabort Estuck)

/- HOL4: (push: v sem_env -> 'ffi small_store ->
        exp -> ctxt_frame ->(ctxt_frame#v sem_env)list -> 'ffi e_step_result)
   env s e c' cs = (Estep (env, s, Exp e, ((c',env)::cs))) -/
def push (env : sem_env v) (s : small_store φ) (e : exp) (frame : ctxt_frame) (cs : List ctxt) : e_step_result φ :=
  .Estep (env, s, .Exp e, (frame, env) :: cs)

/- HOL4: ((return:(v)sem_env ->'ffi small_store -> v ->(ctxt)list -> 'ffi e_step_result) env s v c=  (Estep (env, s, Val v, c))) -/
def «return» (env : sem_env v) (s : small_store φ) (val : v) (c : List ctxt) : e_step_result φ :=
  .Estep (env, s, .Val val, c)

/- HOL4: (application:op ->(v)sem_env ->'ffi small_store -> (v)list ->(ctxt)list -> 'ffi e_step_result) op env s vs c=
   if op = Opapp then
      (case do_opapp vs of
          SOME (env,e) => Estep (env, s, Exp e, c)
        | NONE => Eabort Rtype_error)
   else if op = ThunkOp ForceThunk then (
        case vs of
        | [Loc b n] => (
            case dest_thunk [Loc b n] (FST s) of
            | BadRef => Eabort Rtype_error
            | NotThunk => Eabort Rtype_error
            | IsThunk Evaluated v => Estep (env, s, Val v, c)
            | IsThunk NotEvaluated f =>
                Estep (env, s, Val f,
                       (Capp Opapp [Conv NONE []] () [], env)::(Cforce n, env)::c))
        | _ => Eabort Rtype_error)
   else if op = PtrEq then
       (case vs of
          [v1; v2] =>
            (case do_eq v1 v2 of
               Eq_type_error => Eabort Rtype_error
             | Eq_val b =>
                 let po = SND (SND s) in
                 return env
                   (FST s, FST (SND s), (0 =+ shift_seq 1 (po 0)) po)
                   (Boolv (b ∧ po 0 0)) c)
        | _ => Eabort Rtype_error)
   else
      (case do_app (FST s, FST (SND s)) op vs of
          SOME ((refs',ffi'),r) =>
          let s' = (refs',ffi',SND (SND s)) in
          (case r of
              Rerr (Rraise v) => Estep (env,s', Exn v, c)
            | Rerr (Rabort a) => Eabort a
            | Rval v => return env s' v c
          )
        | NONE => Eabort Rtype_error) -/
def application (op : ast.op) (env : sem_env v) (s : small_store φ) (vs : List v) (c : List ctxt) : e_step_result φ :=
  match op with
  | .Opapp => match do_opapp vs with
    | some (env', e) => .Estep (env', s, .Exp e, c)
    | none => .Eabort Rtype_error
  | .ThunkOp .ForceThunk => match vs with
    | [.Loc b n] => match dest_thunk [.Loc b n] s.1 with
      | .IsThunk .Evaluated val => .Estep (env, s, .Val val, c)
      | .IsThunk .NotEvaluated f => .Estep (env, s, .Val f, (.Capp Opapp [Conv none []] () [], env) :: (.Cforce n, env) :: c)
      | _ => .Eabort Rtype_error
    | _ => .Eabort Rtype_error
  | .PtrEq => match vs with
    | [x, y] => match do_eq x y with
      | .Eq_type_error => .Eabort Rtype_error
      | .Eq_val b =>
        let po := s.2.2
        «return» env (s.1, s.2.1, UPDATE 0 (shift_seq 1 (po 0)) po) (Boolv (b ∧ po 0 0)) c
    | _ => .Eabort Rtype_error
  | _ => match do_app (s.1, s.2.1) op vs with
    | none => .Eabort Rtype_error
    | some ((refs, ff), r) =>
      let s' := (refs, ff, s.2.2)
      match r with
      | .Rerr (.Rraise val) => .Estep (env, s', .Exn val, c)
      | .Rerr (.Rabort a) => .Eabort a
      | .Rval val => «return» env s' val c

/- HOL4: ((continue:'ffi small_store -> v ->(ctxt_frame#(v)sem_env)list -> 'ffi e_step_result) s v cs=
   ((case cs of
      [] => Estuck
    | (Craise () , env) :: c => Estep (env, s, Exn v, c)
    | (Chandle ()  pes, env) :: c =>
        return env s v c
    | (Capp op vs ()  [], env) :: c =>
        application op env s (v::vs) c
    | (Capp op vs ()  (e::es), env) :: c =>
        push env s e (Capp op (v::vs) ()  es) c
    | (Cforce n, env) :: c => (
        case dest_thunk [v] (FST s) of
        | BadRef => Eabort Rtype_error
        | NotThunk => (
            case store_assign n (Thunk Evaluated v) (FST s) of
            | SOME s' => return env (s', SND s) v c
            | NONE => Eabort Rtype_error)
        | IsThunk v3 v4 => Eabort Rtype_error)
    | (Clog l ()  e, env) :: c =>
        (case do_log l v e of
            SOME (Exp e) => Estep (env, s, Exp e, c)
          | SOME (Val v) => return env s v c
          | NONE => Eabort Rtype_error
        )
    | (Cif ()  e1 e2, env) :: c =>
        (case do_if v e1 e2 of
            SOME e => Estep (env, s, Exp e, c)
          | NONE => Eabort Rtype_error
        )
    | (Cmat_check ()  pes err_v, env) :: c =>
        if can_pmatch_all env.c (FST s) (MAP FST pes) v then
          Estep (env, s, Val v, ((Cmat ()  pes err_v,env)::c))
        else
          Eabort Rtype_error
    | (Cmat ()  [] err_v, env) :: c =>
        Estep (env, s, Exn err_v, c)
    | (Cmat ()  ((p,e)::pes) err_v, env) :: c =>
        if ALL_DISTINCT (pat_bindings p) then
          (case pmatch env.c (FST s) p v [] of
              Match_type_error => Eabort Rtype_error
            | No_match => Estep (env, s, Val v, ((Cmat ()  pes err_v,env)::c))
            | Match env' => Estep (( env with<| v := (nsAppend (alist_to_ns env') env.v) |>), s, Exp e, c)
          )
        else
          Eabort Rtype_error
    | (Clet n ()  e, env) :: c =>
        Estep (( env with<| v := (nsOptBind n v env.v) |>), s, Exp e, c)
    | (Ccon n vs ()  [], env) :: c =>
        if do_con_check env.c n (LENGTH vs +( 1 : num)) then
           (case build_conv env.c n (v::vs) of
               NONE => Eabort Rtype_error
             | SOME v => return env s v c
           )
        else
          Eabort Rtype_error
    | (Ccon n vs ()  (e::es), env) :: c =>
        if do_con_check env.c n (((LENGTH vs +( 1 : num)) +( 1 : num)) + LENGTH es) then
          push env s e (Ccon n (v::vs) ()  es) c
        else
          Eabort Rtype_error
    | (Ctannot ()  t, env) :: c =>
        return env s v c
    | (Clannot ()  l, env) :: c =>
        return env s v c
    | (Cassert ()  sa, env) :: c =>
        if check_shape env.c sa v then
          return env s v c
        else
          Eabort Rtype_error
  ))) -/
def «continue» (s : small_store φ) (val : v) : List ctxt → e_step_result φ
  | [] => .Estuck
  | (frame, env) :: c => match frame with
    | .Craise () => .Estep (env, s, .Exn val, c)
    | .Chandle () _ => «return» env s val c
    | .Capp op vs () [] => application op env s (val :: vs) c
    | .Capp op vs () (e :: es) => push env s e (.Capp op (val :: vs) () es) c
    | .Cforce n => match dest_thunk [val] s.1 with
      | .NotThunk => match store_assign n (.Thunk .Evaluated val) s.1 with
        | some refs => «return» env (refs, s.2) val c
        | none => .Eabort Rtype_error
      | _ => .Eabort Rtype_error
    | .Clog l () e => match do_log l val e with
      | some (.Exp e') => .Estep (env, s, .Exp e', c)
      | some (.Val v') => «return» env s v' c
      | none => .Eabort Rtype_error
    | .Cif () e1 e2 => match do_if val e1 e2 with
      | some e => .Estep (env, s, .Exp e, c)
      | none => .Eabort Rtype_error
    | .Cmat_check () pes err =>
      if can_pmatch_all env.c s.1 (pes.map Prod.fst) val then
        .Estep (env, s, .Val val, (.Cmat () pes err, env) :: c)
      else .Eabort Rtype_error
    | .Cmat () [] err => .Estep (env, s, .Exn err, c)
    | .Cmat () ((p, e) :: pes) err =>
      if ALL_DISTINCT (pat_bindings p) then
        match pmatch env.c s.1 p val [] with
        | .Match_type_error => .Eabort Rtype_error
        | .No_match => .Estep (env, s, .Val val, (.Cmat () pes err, env) :: c)
        | .Match bs => .Estep ({env with v := nsAppend (alist_to_ns bs) env.v}, s, .Exp e, c)
      else .Eabort Rtype_error
    | .Clet n () e => .Estep ({env with v := nsOptBind n val env.v}, s, .Exp e, c)
    | .Ccon n vs () [] =>
      if do_con_check env.c n (vs.length + 1) then
        match build_conv env.c n (val :: vs) with
        | none => .Eabort Rtype_error
        | some v' => «return» env s v' c
      else .Eabort Rtype_error
    | .Ccon n vs () (e :: es) =>
      if do_con_check env.c n (vs.length + 1 + 1 + es.length) then push env s e (.Ccon n (val :: vs) () es) c
      else .Eabort Rtype_error
    | .Ctannot () _ | .Clannot () _ => «return» env s val c
    | .Cassert () sa => if check_shape env.c sa val then «return» env s val c else .Eabort Rtype_error

/- HOL4: ((e_step:(v)sem_env#('ffi small_store)#exp_val_exn#(ctxt)list -> 'ffi e_step_result) (env, s, ev, c)=
   ((case ev of
      Val v  =>
        continue s v c
    | Exp e =>
        (case e of
            Lit l => return env s (Litv l) c
          | Raise e =>
              push env s e (Craise () ) c
          | Handle e pes =>
              push env s e (Chandle ()  pes) c
          | Con n es =>
              if do_con_check env.c n (LENGTH es) then
                (case REVERSE es of
                    [] =>
                      (case build_conv env.c n [] of
                          NONE => Eabort Rtype_error
                        | SOME v => return env s v c
                      )
                  | e::es =>
                      push env s e (Ccon n [] ()  es) c
                )
              else
                Eabort Rtype_error
          | Var n =>
              (case nsLookup env.v n of
                  NONE => Eabort Rtype_error
                | SOME v =>
                    return env s v c
              )
          | Fun n e => return env s (Closure env n e) c
          | App op es =>
              (case REVERSE es of
                  [] => application op env s [] c
                | (e::es) => push env s e (Capp op [] ()  es) c
              )
          | Log l e1 e2 => push env s e1 (Clog l ()  e2) c
          | If e1 e2 e3 => push env s e1 (Cif ()  e2 e3) c
          | Mat e pes => push env s e (Cmat_check ()  pes bind_exn_v) c
          | Let n e1 e2 => push env s e1 (Clet n ()  e2) c
          | Letrec funs e =>
              if ~ (ALL_DISTINCT (MAP (\ (x,y,z) .  x) funs)) then
                Eabort Rtype_error
              else
                Estep (( env with<| v := (build_rec_env funs env env.v) |>),
                       s, Exp e, c)
          | Tannot e t => push env s e (Ctannot ()  t) c
          | Lannot e l => push env s e (Clannot ()  l) c
          | Assert e sa => push env s e (Cassert ()  sa) c
          | Open path e =>
              (case open_dec_env path env of
                 NONE => Eabort Rtype_error
               | SOME opened => Estep (extend_dec_env opened env, s, Exp e, c))
        )
    | Exn v =>
       case c of
       | [] => Estuck
       | (Chandle () pes, env') :: c =>
            Estep (env, s, Val v, (Cmat_check () pes v, env') :: c)
       | _ :: c => Estep (env, s, Exn v, c)
  ))) -/
def e_step : small_state φ → e_step_result φ
  | (env, s, .Val val, c) => «continue» s val c
  | (env, s, .Exn val, c) => match c with
    | [] => .Estuck
    | (.Chandle () pes, env') :: rest => .Estep (env, s, .Val val, (.Cmat_check () pes val, env') :: rest)
    | _ :: rest => .Estep (env, s, .Exn val, rest)
  | (env, s, .Exp expr, c) => match expr with
    | .Lit l => «return» env s (Litv l) c
    | .Raise e => push env s e (.Craise ()) c
    | .Handle e pes => push env s e (.Chandle () pes) c
    | .Con n es =>
      if do_con_check env.c n es.length then
        match es.reverse with
        | [] => match build_conv env.c n [] with
          | none => .Eabort Rtype_error
          | some val => «return» env s val c
        | e :: rest => push env s e (.Ccon n [] () rest) c
      else .Eabort Rtype_error
    | .Ident n => match nsLookup env.v n with
      | none => .Eabort Rtype_error
      | some val => «return» env s val c
    | .Fun n e => «return» env s (.Closure env n e) c
    | .App op es => match es.reverse with
      | [] => application op env s [] c
      | e :: rest => push env s e (.Capp op [] () rest) c
    | .Log l e1 e2 => push env s e1 (.Clog l () e2) c
    | .If e1 e2 e3 => push env s e1 (.Cif () e2 e3) c
    | .Mat e pes => push env s e (.Cmat_check () pes bind_exn_v) c
    | .Let n e1 e2 => push env s e1 (.Clet n () e2) c
    | .Letrec funs e =>
      if ALL_DISTINCT (funs.map Prod.fst) then
        .Estep ({env with v := build_rec_env funs env env.v}, s, .Exp e, c)
      else .Eabort Rtype_error
    | .Tannot e t => push env s e (.Ctannot () t) c
    | .Lannot e l => push env s e (.Clannot () l) c
    | .Assert e sa => push env s e (.Cassert () sa) c
    | .Open path e => match open_dec_env path env with
      | none => .Eabort Rtype_error
      | some opened => .Estep (extend_dec_env opened env, s, .Exp e, c)

/- HOL4: ((e_step_reln:(v)sem_env#('ffi small_store)#exp_val_exn#(ctxt)list ->(v)sem_env#('ffi small_store)#exp_val_exn#(ctxt)list -> bool) st1 st2=
   (e_step st1 = Estep st2)) -/
def e_step_reln (st1 st2 : small_state φ) : Prop := e_step st1 = .Estep st2

/- HOL4: ((small_eval:(v)sem_env ->'ffi small_store -> exp ->(ctxt)list ->('ffi small_store)#((v),(v))result -> bool) env s e c (s', Rval v)=
   (? env'. (RTC (e_step_reln)) (env,s,Exp e,c) (env',s',Val v,[])))
/\
((small_eval:(v)sem_env ->'ffi small_store -> exp ->(ctxt)list ->('ffi small_store)#(v,v)result -> bool) env s e c (s', Rerr (Rraise v))=
   (? env'. (RTC (e_step_reln)) (env,s,Exp e,c) (env',s',Exn v,[])))
/\
((small_eval:(v)sem_env ->'ffi small_store -> exp ->(ctxt)list ->('ffi small_store)#(v,v)result -> bool) env s e c (s', Rerr (Rabort a))=
   (? env' e' c'.
    (RTC (e_step_reln)) (env,s,Exp e,c) (env',s',e',c') /\
    (e_step (env',s',e',c') = Eabort a))) -/
def small_eval (env : sem_env v) (s : small_store φ) (e : exp) (c : List ctxt) :
    small_store φ × result v v → Prop
  | (s', .Rval val) => ∃ env', RTC e_step_reln (env, s, .Exp e, c) (env', s', .Val val, [])
  | (s', .Rerr (.Rraise val)) => ∃ env', RTC e_step_reln (env, s, .Exp e, c) (env', s', .Exn val, [])
  | (s', .Rerr (.Rabort a)) => ∃ env' e' c', RTC e_step_reln (env, s, .Exp e, c) (env', s', e', c') ∧
      e_step (env', s', e', c') = .Eabort a

/- HOL4: ((e_diverges:(v)sem_env ->'ffi small_store -> exp -> bool) env s e =
   (! env' s' e' c'.
    (RTC (e_step_reln)) (env,s,Exp e,[]) (env',s',e',c')
    ==>
(? env'' s'' e'' c''.
      e_step_reln (env',s',e',c') (env'',s'',e'',c'')))) -/
def e_diverges (env : sem_env v) (s : small_store φ) (e : exp) : Prop :=
  ∀ st', RTC e_step_reln (env, s, .Exp e, []) st' → ∃ st'', e_step_reln st' st''

/- HOL4: decl_ctxt_frame =
    Cdmod modN (v sem_env) (dec list)
  | CdlocalL (v sem_env) (dec list) (dec list) 
  | CdlocalG (v sem_env) (v sem_env) (dec list)
  -/
inductive decl_ctxt_frame where
  | Cdmod : modN → sem_env v → List dec → decl_ctxt_frame
  | CdlocalL : sem_env v → List dec → List dec → decl_ctxt_frame
  | CdlocalG : sem_env v → sem_env v → List dec → decl_ctxt_frame

export decl_ctxt_frame (Cdmod CdlocalL CdlocalG)

/- HOL4: Type decl_ctxt = ``: decl_ctxt_frame list`` -/
abbrev decl_ctxt := List decl_ctxt_frame

/- HOL4: decl_eval =
    Decl dec 
  | ExpVal (v sem_env) exp_val_exn (ctxt list) locs pat 
  | Env (v sem_env)
  -/
inductive decl_eval where
  | Decl : dec → decl_eval
  | ExpVal : sem_env v → exp_val_exn → List ctxt → ast.locs → pat → decl_eval
  | Env : sem_env v → decl_eval

export decl_eval (Decl ExpVal Env)

/- HOL4: Type small_decl_state = ``: 'ffi state # decl_eval # decl_ctxt`` -/
abbrev small_decl_state (φ : Type) := state φ × decl_eval × decl_ctxt

/- HOL4: decl_step_result =
    Dstep ('ffi small_decl_state)
  | Dabort abort
  | Ddone
  | Draise v -/
inductive decl_step_result (φ : Type) where
  | Dstep : small_decl_state φ → decl_step_result φ
  | Dabort : abort → decl_step_result φ
  | Ddone : decl_step_result φ
  | Draise : v → decl_step_result φ

export decl_step_result (Dstep Dabort Ddone Draise)

/- HOL4: ((empty_dec_env:'v sem_env)=  (<| v := nsEmpty ; c := nsEmpty |>)) -/
def empty_dec_env : sem_env α := ⟨nsEmpty, nsEmpty⟩

/- HOL4: ((lift_dec_env:mlstring -> 'v sem_env -> 'v sem_env) mn env=  (<| v := (nsLift mn env.v) ; c := (nsLift mn env.c) |>)) -/
def lift_dec_env (mn : modN) (env : sem_env α) : sem_env α := ⟨nsLift mn env.v, nsLift mn env.c⟩

/- HOL4: ((collapse_env:(v)sem_env ->(decl_ctxt_frame)list ->(v)sem_env) base c=
   ((case c of
    [] => base
  | Cdmod mn env ds :: cs => extend_dec_env env (collapse_env base cs)
  | CdlocalL lenv lds gds :: cs =>
      extend_dec_env lenv (collapse_env base cs)
  | CdlocalG lenv genv gds :: cs =>
      extend_dec_env (extend_dec_env genv lenv) (collapse_env base cs)
 ))) -/
def collapse_env (base : sem_env v) : decl_ctxt → sem_env v
  | [] => base
  | .Cdmod _ env _ :: cs | .CdlocalL env _ _ :: cs => extend_dec_env env (collapse_env base cs)
  | .CdlocalG lenv genv _ :: cs => extend_dec_env (extend_dec_env genv lenv) (collapse_env base cs)

/- HOL4: ((decl_continue:(v)sem_env -> 'ffi state ->(decl_ctxt_frame)list -> 'ffi decl_step_result) env' st c=
   ((case c of
    [] => Ddone
  | Cdmod mn env [] :: cs =>
      Dstep (st, Env (lift_dec_env mn (extend_dec_env env' env)), cs)
  | Cdmod mn env (d::ds) :: cs =>
      Dstep (st, Decl d, (Cdmod mn (extend_dec_env env' env) ds :: cs))
  | CdlocalL lenv [] gds :: cs =>
      Dstep (st, Env empty_dec_env,
             (CdlocalG (extend_dec_env env' lenv) empty_dec_env gds :: cs))
  | CdlocalL lenv (ld::lds) gds :: cs =>
      Dstep (st, Decl ld, (CdlocalL (extend_dec_env env' lenv) lds gds :: cs))
  | CdlocalG lenv genv [] :: cs => Dstep (st, Env (extend_dec_env env' genv), cs)
  | CdlocalG lenv genv (gd::gds) :: cs =>
      Dstep (st, Decl gd, (CdlocalG lenv (extend_dec_env env' genv) gds :: cs))
  ))) -/
def decl_continue (env' : sem_env v) (st : state φ) : decl_ctxt → decl_step_result φ
  | [] => .Ddone
  | .Cdmod mn env [] :: cs => .Dstep (st, .Env (lift_dec_env mn (extend_dec_env env' env)), cs)
  | .Cdmod mn env (d :: ds) :: cs => .Dstep (st, .Decl d, .Cdmod mn (extend_dec_env env' env) ds :: cs)
  | .CdlocalL lenv [] gds :: cs =>
    .Dstep (st, .Env empty_dec_env, .CdlocalG (extend_dec_env env' lenv) empty_dec_env gds :: cs)
  | .CdlocalL lenv (ld :: lds) gds :: cs =>
    .Dstep (st, .Decl ld, .CdlocalL (extend_dec_env env' lenv) lds gds :: cs)
  | .CdlocalG _ genv [] :: cs => .Dstep (st, .Env (extend_dec_env env' genv), cs)
  | .CdlocalG lenv genv (gd :: gds) :: cs =>
    .Dstep (st, .Decl gd, .CdlocalG lenv (extend_dec_env env' genv) gds :: cs)

/- HOL4: ((decl_step:(v)sem_env -> 'ffi state#decl_eval#(decl_ctxt_frame)list -> 'ffi decl_step_result) benv (st, dev, c)=
   ((case dev of
    Decl d =>
      (case d of
        Dlet locs p e =>
          if ALL_DISTINCT (pat_bindings p) ∧
             check_exp_constructors (collapse_env benv c).c e
          then
            Dstep (st, ExpVal (collapse_env benv c) (Exp e) [] locs p, c)
          else Dabort Rtype_error
      | Dletrec locs funs =>
          if ALL_DISTINCT (MAP (\ (x,y,z) .  x) funs) ∧
             EVERY (\ (x,y,z) .
               check_exp_constructors (collapse_env benv c).c z) funs
          then
            Dstep (st,
              Env <| v := (build_rec_env funs (collapse_env benv c) nsEmpty); c := nsEmpty |>,
              c)
          else Dabort Rtype_error
      | Dtype locs tds =>
          if EVERY check_dup_ctors tds then
            Dstep (
              ( st with<| next_type_stamp := (st.next_type_stamp + LENGTH tds) |>),
              Env <| v := nsEmpty; c := (build_tdefs st.next_type_stamp tds) |>,
              c)
          else Dabort Rtype_error
      | Dtabbrev locs tvs n t => Dstep (st, Env empty_dec_env, c)
      | Dexn locs cn ts =>
          Dstep (
            ( st with<| next_exn_stamp := (st.next_exn_stamp +( 1 : num)) |>),
            Env <| v := nsEmpty; c := (nsSing cn (LENGTH ts, ExnStamp st.next_exn_stamp)) |>,
            c)
      | Dopen locs path =>
          (case open_dec_env path (collapse_env benv c) of
             NONE => Dabort Rtype_error
           | SOME opened => Dstep (st,Env opened,c))
      | Dmod mn ds =>
          Dstep (st, Env empty_dec_env, (Cdmod mn empty_dec_env ds :: c))
      | Dlocal lds gds =>
          Dstep (st, Env empty_dec_env, (CdlocalL empty_dec_env lds gds :: c))
      | Denv n =>
          (case declare_env st.eval_state (collapse_env benv c) of
            SOME (x, es') =>
             Dstep (( st with<| eval_state := es' |>),
              Env <| v := (nsSing n x) ; c := nsEmpty |>, c)
          | NONE => Dabort Rtype_error
          )
      )

  | Env env => decl_continue env st c

  | ExpVal env ev ec locs p =>
      (case (ev, ec) of
        (Val v, []) =>
          if ALL_DISTINCT (pat_bindings p) then
            (case pmatch (collapse_env benv c).c st.refs p v [] of
              Match new_vals =>
                Dstep (st, Env <| v := (alist_to_ns new_vals); c := nsEmpty |>, c)
            | No_match => Draise bind_exn_v
            | Match_type_error => Dabort Rtype_error
            )
          else Dabort Rtype_error
      | (Exn v, []) => Draise v
      | _ =>
        (case e_step (env, (st.refs, st.ffi, st.ptr_eq_oracle), ev, ec) of
          Estep (env', (refs', ffi', po'), ev', ec') =>
            Dstep (( st with<| refs := refs' ; ffi := ffi'; ptr_eq_oracle := po'; |>),
              ExpVal env' ev' ec' locs p, c)
        | Eabort a => Dabort a
        | Estuck => Ddone 
        )
      )
  ))) -/
def decl_step (benv : sem_env v) : small_decl_state φ → decl_step_result φ
  | (st, .Env env, c) => decl_continue env st c
  | (st, .Decl d, c) =>
    let env := collapse_env benv c
    match d with
    | .Dlet loc p e =>
      if ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e then
        .Dstep (st, .ExpVal env (.Exp e) [] loc p, c)
      else .Dabort Rtype_error
    | .Dletrec _ funs =>
      if ALL_DISTINCT (funs.map Prod.fst) ∧ EVERY (fun f => check_exp_constructors env.c f.2.2) funs then
        .Dstep (st, .Env ⟨build_rec_env funs env nsEmpty, nsEmpty⟩, c)
      else .Dabort Rtype_error
    | .Dtype _ tds =>
      if EVERY check_dup_ctors tds then
        .Dstep ({st with next_type_stamp := st.next_type_stamp + tds.length},
          .Env ⟨nsEmpty, build_tdefs st.next_type_stamp tds⟩, c)
      else .Dabort Rtype_error
    | .Dtabbrev .. => .Dstep (st, .Env empty_dec_env, c)
    | .Dexn _ cn ts =>
      .Dstep ({st with next_exn_stamp := st.next_exn_stamp + 1},
        .Env ⟨nsEmpty, nsSing cn (ts.length, ExnStamp st.next_exn_stamp)⟩, c)
    | .Dopen _ path => match open_dec_env path env with
      | none => .Dabort Rtype_error
      | some opened => .Dstep (st, .Env opened, c)
    | .Dmod mn ds => .Dstep (st, .Env empty_dec_env, .Cdmod mn empty_dec_env ds :: c)
    | .Dlocal lds gds => .Dstep (st, .Env empty_dec_env, .CdlocalL empty_dec_env lds gds :: c)
    | .Denv n => match declare_env st.eval_state env with
      | some (x, es') => .Dstep ({st with eval_state := es'}, .Env ⟨nsSing n x, nsEmpty⟩, c)
      | none => .Dabort Rtype_error
  | (st, .ExpVal env ev ec loc p, c) =>
    match ev, ec with
    | .Val val, [] =>
      if ALL_DISTINCT (pat_bindings p) then
        match pmatch (collapse_env benv c).c st.refs p val [] with
        | .Match bs => .Dstep (st, .Env ⟨alist_to_ns bs, nsEmpty⟩, c)
        | .No_match => .Draise bind_exn_v
        | .Match_type_error => .Dabort Rtype_error
      else .Dabort Rtype_error
    | .Exn val, [] => .Draise val
    | _, _ => match e_step (env, (st.refs, st.ffi, st.ptr_eq_oracle), ev, ec) with
      | .Estep (env', (refs', ff', po'), ev', ec') =>
        .Dstep ({st with refs := refs', ffi := ff', ptr_eq_oracle := po'}, .ExpVal env' ev' ec' loc p, c)
      | .Eabort a => .Dabort a
      | .Estuck => .Ddone

/- HOL4: ((decl_step_reln:(v)sem_env -> 'ffi state#decl_eval#decl_ctxt -> 'ffi state#decl_eval#decl_ctxt -> bool) env st1 st2=
   (decl_step env st1 = Dstep st2)) -/
def decl_step_reln (env : sem_env v) (a b : small_decl_state φ) := decl_step env a = .Dstep b

/- HOL4: ((small_eval_dec:(v)sem_env -> 'ffi state#decl_eval#decl_ctxt -> 'ffi state#(((v)sem_env),(v))result -> bool) env dst (st, Rval e)=
   ((RTC (decl_step_reln env)) dst (st, Env e, [])))
/\
((small_eval_dec:(v)sem_env -> 'ffi state#decl_eval#decl_ctxt -> 'ffi state#(((v)sem_env),(v))result -> bool) env dst (st, Rerr (Rraise v))=
   (? dev' dcs'.
    (RTC (decl_step_reln env)) dst (st, dev', dcs') /\
    (decl_step env (st, dev', dcs') = Draise v)))
/\
((small_eval_dec:(v)sem_env -> 'ffi state#decl_eval#decl_ctxt -> 'ffi state#(((v)sem_env),(v))result -> bool) env dst (st, Rerr (Rabort v))=
   (? dev' dcs'.
    (RTC (decl_step_reln env)) dst (st, dev', dcs') /\
    (decl_step env (st, dev', dcs') = Dabort v))) -/
def small_eval_dec (env : sem_env v) (dst : small_decl_state φ) : state φ × result (sem_env v) v → Prop
  | (st, .Rval e) => RTC (decl_step_reln env) dst (st, .Env e, [])
  | (st, .Rerr (.Rraise val)) => ∃ dev cs, RTC (decl_step_reln env) dst (st, dev, cs) ∧
      decl_step env (st, dev, cs) = .Draise val
  | (st, .Rerr (.Rabort a)) => ∃ dev cs, RTC (decl_step_reln env) dst (st, dev, cs) ∧
      decl_step env (st, dev, cs) = .Dabort a

/- HOL4: ((small_decl_diverges:(v)sem_env -> 'ffi state#decl_eval#decl_ctxt -> bool) env a=
   (! b.
    (RTC (decl_step_reln env)) a b
    ==>
  (? c.  decl_step_reln env b c))) -/
def small_decl_diverges (env : sem_env v) (a : small_decl_state φ) : Prop :=
  ∀ b, RTC (decl_step_reln env) a b → ∃ c, decl_step_reln env b c

open mlstring

/- HOL4: (∀a0. ctxt_frame_size (Craise a0) = 1 + one_size a0) ∧
  (∀a0 a1. ctxt_frame_size (Chandle a0 a1) = 1 + (one_size a0 + list_size (pair_size pat_size exp_size) a1)) ∧
  (∀a0 a1 a2 a3.
     ctxt_frame_size (Capp a0 a1 a2 a3) =
     1 + (op_size a0 + (list_size v_size a1 + (one_size a2 + list_size exp_size a3)))) ∧
  (∀a0. ctxt_frame_size (Cforce a0) = 1 + a0) ∧
  (∀a0 a1 a2. ctxt_frame_size (Clog a0 a1 a2) = 1 + (lop_size a0 + (one_size a1 + exp_size a2))) ∧
  (∀a0 a1 a2. ctxt_frame_size (Cif a0 a1 a2) = 1 + (one_size a0 + (exp_size a1 + exp_size a2))) ∧
  (∀a0 a1 a2.
     ctxt_frame_size (Cmat_check a0 a1 a2) =
     1 + (one_size a0 + (list_size (pair_size pat_size exp_size) a1 + v_size a2))) ∧
  (∀a0 a1 a2.
     ctxt_frame_size (Cmat a0 a1 a2) = 1 + (one_size a0 + (list_size (pair_size pat_size exp_size) a1 + v_size a2))) ∧
  (∀a0 a1 a2. ctxt_frame_size (Clet a0 a1 a2) = 1 + (option_size mlstring_size a0 + (one_size a1 + exp_size a2))) ∧
  (∀a0 a1 a2 a3.
     ctxt_frame_size (Ccon a0 a1 a2 a3) =
     1 +
     (option_size (id_size mlstring_size mlstring_size) a0 +
      (list_size v_size a1 + (one_size a2 + list_size exp_size a3)))) ∧
  (∀a0 a1. ctxt_frame_size (Ctannot a0 a1) = 1 + (one_size a0 + ast_t_size a1)) ∧
  (∀a0 a1. ctxt_frame_size (Clannot a0 a1) = 1 + (one_size a0 + locs_size a1)) ∧
  ∀a0 a1. ctxt_frame_size (Cassert a0 a1) = 1 + (one_size a0 + shape_assert_size a1) -/
def ctxt_frame_size : ctxt_frame → Nat
  | .Craise a0 => 1 + one_size a0
  | .Chandle a0 a1 => 1 + (one_size a0 + list_size (pair_size pat_size exp_size) a1)
  | .Capp a0 a1 a2 a3 => 1 + (op_size a0 + (list_size v_size a1 + (one_size a2 + list_size exp_size a3)))
  | .Cforce a0 => 1 + a0
  | .Clog a0 a1 a2 => 1 + (lop_size a0 + (one_size a1 + exp_size a2))
  | .Cif a0 a1 a2 => 1 + (one_size a0 + (exp_size a1 + exp_size a2))
  | .Cmat_check a0 a1 a2 => 1 + (one_size a0 + (list_size (pair_size pat_size exp_size) a1 + v_size a2))
  | .Cmat a0 a1 a2 => 1 + (one_size a0 + (list_size (pair_size pat_size exp_size) a1 + v_size a2))
  | .Clet a0 a1 a2 => 1 + (option_size mlstring_size a0 + (one_size a1 + exp_size a2))
  | .Ccon a0 a1 a2 a3 => 1 + (option_size (id_size mlstring_size mlstring_size) a0 + (list_size v_size a1 + (one_size a2 + list_size exp_size a3)))
  | .Ctannot a0 a1 => 1 + (one_size a0 + ast_t_size a1)
  | .Clannot a0 a1 => 1 + (one_size a0 + locs_size a1)
  | .Cassert a0 a1 => 1 + (one_size a0 + shape_assert_size a1)

/- HOL4: (∀a0. exp_val_exn_size (Exp a0) = 1 + exp_size a0) ∧ (∀a0. exp_val_exn_size (Val a0) = 1 + v_size a0) ∧
  ∀a0. exp_val_exn_size (Exn a0) = 1 + v_size a0 -/
def exp_val_exn_size : exp_val_exn → Nat
  | .Exp a0 => 1 + exp_size a0
  | .Val a0 => 1 + v_size a0
  | .Exn a0 => 1 + v_size a0

/- HOL4: (∀f0 a0.
     e_step_result_size f0 (Estep a0) =
     1 +
     pair_size (sem_env_size v_size)
       (pair_size (pair_size (list_size (store_v_size v_size)) (pair_size (ffi_state_size f0) (λv. 0)))
          (pair_size exp_val_exn_size (list_size (pair_size ctxt_frame_size (sem_env_size v_size))))) a0) ∧
  (∀f0 a0. e_step_result_size f0 (Eabort a0) = 1 + abort_size a0) ∧ ∀f0. e_step_result_size f0 Estuck = 0 -/
def e_step_result_size (f0 : φ → Nat) : e_step_result φ → Nat
  | .Estep a0 => 1 + pair_size (sem_env_size v_size) (pair_size (pair_size (list_size (store_v_size v_size)) (pair_size (ffi_state_size f0) (fun _ => 0))) (pair_size exp_val_exn_size (list_size (pair_size ctxt_frame_size (sem_env_size v_size))))) a0
  | .Eabort a0 => 1 + abort_size a0
  | .Estuck => 0

/- HOL4: (∀a0 a1 a2.
     decl_ctxt_frame_size (Cdmod a0 a1 a2) = 1 + (mlstring_size a0 + (sem_env_size v_size a1 + list_size dec_size a2))) ∧
  (∀a0 a1 a2.
     decl_ctxt_frame_size (CdlocalL a0 a1 a2) =
     1 + (sem_env_size v_size a0 + (list_size dec_size a1 + list_size dec_size a2))) ∧
  ∀a0 a1 a2.
    decl_ctxt_frame_size (CdlocalG a0 a1 a2) =
    1 + (sem_env_size v_size a0 + (sem_env_size v_size a1 + list_size dec_size a2)) -/
def decl_ctxt_frame_size : decl_ctxt_frame → Nat
  | .Cdmod a0 a1 a2 => 1 + (mlstring_size a0 + (sem_env_size v_size a1 + list_size dec_size a2))
  | .CdlocalL a0 a1 a2 => 1 + (sem_env_size v_size a0 + (list_size dec_size a1 + list_size dec_size a2))
  | .CdlocalG a0 a1 a2 => 1 + (sem_env_size v_size a0 + (sem_env_size v_size a1 + list_size dec_size a2))

/- HOL4: (∀a0. decl_eval_size (Decl a0) = 1 + dec_size a0) ∧
  (∀a0 a1 a2 a3 a4.
     decl_eval_size (ExpVal a0 a1 a2 a3 a4) =
     1 +
     (sem_env_size v_size a0 +
      (exp_val_exn_size a1 +
       (list_size (pair_size ctxt_frame_size (sem_env_size v_size)) a2 + (locs_size a3 + pat_size a4))))) ∧
  ∀a0. decl_eval_size (Env a0) = 1 + sem_env_size v_size a0 -/
def decl_eval_size : decl_eval → Nat
  | .Decl a0 => 1 + dec_size a0
  | .ExpVal a0 a1 a2 a3 a4 => 1 + (sem_env_size v_size a0 + (exp_val_exn_size a1 + (list_size (pair_size ctxt_frame_size (sem_env_size v_size)) a2 + (locs_size a3 + pat_size a4))))
  | .Env a0 => 1 + sem_env_size v_size a0

/- HOL4: (∀f0 a0.
     decl_step_result_size f0 (Dstep a0) =
     1 + pair_size (state_size f0) (pair_size decl_eval_size (list_size decl_ctxt_frame_size)) a0) ∧
  (∀f0 a0. decl_step_result_size f0 (Dabort a0) = 1 + abort_size a0) ∧ (∀f0. decl_step_result_size f0 Ddone = 0) ∧
  ∀f0 a0. decl_step_result_size f0 (Draise a0) = 1 + v_size a0 -/
def decl_step_result_size (f0 : φ → Nat) : decl_step_result φ → Nat
  | .Dstep a0 => 1 + pair_size (state_size f0) (pair_size decl_eval_size (list_size decl_ctxt_frame_size)) a0
  | .Dabort a0 => 1 + abort_size a0
  | .Ddone => 0
  | .Draise a0 => 1 + v_size a0

/- HOL4: (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11.
     ctxt_frame_CASE (Craise a0) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = f a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11.
     ctxt_frame_CASE (Chandle a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = f0 a0 a1) ∧
  (∀a0 a1 a2 a3 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11.
     ctxt_frame_CASE (Capp a0 a1 a2 a3) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = f1 a0 a1 a2 a3) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11.
     ctxt_frame_CASE (Cforce a0) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = f2 a0) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11.
     ctxt_frame_CASE (Clog a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = f3 a0 a1 a2) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11.
     ctxt_frame_CASE (Cif a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = f4 a0 a1 a2) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11.
     ctxt_frame_CASE (Cmat_check a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = f5 a0 a1 a2) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11.
     ctxt_frame_CASE (Cmat a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = f6 a0 a1 a2) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11.
     ctxt_frame_CASE (Clet a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = f7 a0 a1 a2) ∧
  (∀a0 a1 a2 a3 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11.
     ctxt_frame_CASE (Ccon a0 a1 a2 a3) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = f8 a0 a1 a2 a3) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11.
     ctxt_frame_CASE (Ctannot a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = f9 a0 a1) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11.
     ctxt_frame_CASE (Clannot a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = f10 a0 a1) ∧
  ∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11.
    ctxt_frame_CASE (Cassert a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = f11 a0 a1 -/
def ctxt_frame_CASE (value : ctxt_frame)
    (f0 : Unit → α)
    (f1 : Unit → List (pat × exp) → α)
    (f2 : ast.op → List v → Unit → List exp → α)
    (f3 : Nat → α)
    (f4 : lop → Unit → exp → α)
    (f5 : Unit → exp → exp → α)
    (f6 : Unit → List (pat × exp) → v → α)
    (f7 : Unit → List (pat × exp) → v → α)
    (f8 : Option varN → Unit → exp → α)
    (f9 : Option («namespace».id modN conN) → List v → Unit → List exp → α)
    (f10 : Unit → ast_t → α)
    (f11 : Unit → ast.locs → α)
    (f12 : Unit → shape_assert → α) : α :=
  match value with
  | .Craise x0 => f0 x0
  | .Chandle x0 x1 => f1 x0 x1
  | .Capp x0 x1 x2 x3 => f2 x0 x1 x2 x3
  | .Cforce x0 => f3 x0
  | .Clog x0 x1 x2 => f4 x0 x1 x2
  | .Cif x0 x1 x2 => f5 x0 x1 x2
  | .Cmat_check x0 x1 x2 => f6 x0 x1 x2
  | .Cmat x0 x1 x2 => f7 x0 x1 x2
  | .Clet x0 x1 x2 => f8 x0 x1 x2
  | .Ccon x0 x1 x2 x3 => f9 x0 x1 x2 x3
  | .Ctannot x0 x1 => f10 x0 x1
  | .Clannot x0 x1 => f11 x0 x1
  | .Cassert x0 x1 => f12 x0 x1

/- HOL4: (∀a. ctxt_frame_ABS (ctxt_frame_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ctxt_frame_REP (ctxt_frame_ABS r) = r -/
private abbrev ctxt_frame_repr :=
  Unit ⊕
  (Unit × List (pat × exp)) ⊕
  (ast.op × List v × Unit × List exp) ⊕
  Nat ⊕
  (lop × Unit × exp) ⊕
  (Unit × exp × exp) ⊕
  (Unit × List (pat × exp) × v) ⊕
  (Unit × List (pat × exp) × v) ⊕
  (Option varN × Unit × exp) ⊕
  (Option («namespace».id modN conN) × List v × Unit × List exp) ⊕
  (Unit × ast_t) ⊕
  (Unit × ast.locs) ⊕
  (Unit × shape_assert)

/- HOL4: ctxt_frame_ABS (ctxt_frame_REP a) = a ∧ ctxt_frame_REP (ctxt_frame_ABS r) = r -/
opaque ctxt_frame_bij : HOL.Aux.DatatypeBijection (ctxt_frame_repr) (ctxt_frame) := {
  abs := fun
    | .inl x0 => .Craise x0
    | .inr (.inl (x0, x1)) => .Chandle x0 x1
    | .inr (.inr (.inl (x0, x1, x2, x3))) => .Capp x0 x1 x2 x3
    | .inr (.inr (.inr (.inl x0))) => .Cforce x0
    | .inr (.inr (.inr (.inr (.inl (x0, x1, x2))))) => .Clog x0 x1 x2
    | .inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2)))))) => .Cif x0 x1 x2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2))))))) => .Cmat_check x0 x1 x2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2)))))))) => .Cmat x0 x1 x2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2))))))))) => .Clet x0 x1 x2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2, x3)))))))))) => .Ccon x0 x1 x2 x3
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1))))))))))) => .Ctannot x0 x1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1)))))))))))) => .Clannot x0 x1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (x0, x1)))))))))))) => .Cassert x0 x1
  rep := fun
    | .Craise x0 => .inl x0
    | .Chandle x0 x1 => .inr (.inl (x0, x1))
    | .Capp x0 x1 x2 x3 => .inr (.inr (.inl (x0, x1, x2, x3)))
    | .Cforce x0 => .inr (.inr (.inr (.inl x0)))
    | .Clog x0 x1 x2 => .inr (.inr (.inr (.inr (.inl (x0, x1, x2)))))
    | .Cif x0 x1 x2 => .inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2))))))
    | .Cmat_check x0 x1 x2 => .inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2)))))))
    | .Cmat x0 x1 x2 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2))))))))
    | .Clet x0 x1 x2 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2)))))))))
    | .Ccon x0 x1 x2 x3 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2, x3))))))))))
    | .Ctannot x0 x1 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1)))))))))))
    | .Clannot x0 x1 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1))))))))))))
    | .Cassert x0 x1 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (x0, x1))))))))))))
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with x0 | ⟨x0, x1⟩ | ⟨x0, x1, x2, x3⟩ | x0 | ⟨x0, x1, x2⟩ | ⟨x0, x1, x2⟩ | ⟨x0, x1, x2⟩ | ⟨x0, x1, x2⟩ | ⟨x0, x1, x2⟩ | ⟨x0, x1, x2, x3⟩ | ⟨x0, x1⟩ | ⟨x0, x1⟩ | ⟨x0, x1⟩ <;> rfl
}

/- HOL4: ctxt_frame_ABS (ctxt_frame_REP a) = a -/
def ctxt_frame_ABS := (ctxt_frame_bij).abs

/- HOL4: ctxt_frame_REP (ctxt_frame_ABS r) = r -/
def ctxt_frame_REP := (ctxt_frame_bij).rep

/- HOL4: ctxt_frame_CONS = ctxt_frame_ABS -/
abbrev ctxt_frame_CONS := ctxt_frame_ABS

/- HOL4: (∀a0 f f0 f1. exp_val_exn_CASE (Exp a0) f f0 f1 = f a0) ∧ (∀a0 f f0 f1. exp_val_exn_CASE (Val a0) f f0 f1 = f0 a0) ∧
  ∀a0 f f0 f1. exp_val_exn_CASE (Exn a0) f f0 f1 = f1 a0 -/
def exp_val_exn_CASE (value : exp_val_exn)
    (f0 : exp → α)
    (f1 : v → α)
    (f2 : v → α) : α :=
  match value with
  | .Exp x0 => f0 x0
  | .Val x0 => f1 x0
  | .Exn x0 => f2 x0

/- HOL4: (∀a. exp_val_exn_ABS (exp_val_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ exp_val_exn_REP (exp_val_exn_ABS r) = r -/
private abbrev exp_val_exn_repr :=
  exp ⊕
  v ⊕
  v

/- HOL4: exp_val_exn_ABS (exp_val_exn_REP a) = a ∧ exp_val_exn_REP (exp_val_exn_ABS r) = r -/
opaque exp_val_exn_bij : HOL.Aux.DatatypeBijection (exp_val_exn_repr) (exp_val_exn) := {
  abs := fun
    | .inl x0 => .Exp x0
    | .inr (.inl x0) => .Val x0
    | .inr (.inr x0) => .Exn x0
  rep := fun
    | .Exp x0 => .inl x0
    | .Val x0 => .inr (.inl x0)
    | .Exn x0 => .inr (.inr x0)
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with x0 | x0 | x0 <;> rfl
}

/- HOL4: exp_val_exn_ABS (exp_val_exn_REP a) = a -/
def exp_val_exn_ABS := (exp_val_exn_bij).abs

/- HOL4: exp_val_exn_REP (exp_val_exn_ABS r) = r -/
def exp_val_exn_REP := (exp_val_exn_bij).rep

/- HOL4: exp_val_exn_CONS = exp_val_exn_ABS -/
abbrev exp_val_exn_CONS := exp_val_exn_ABS

/- HOL4: (∀a0 f f0 v. e_step_result_CASE (Estep a0) f f0 v = f a0) ∧
  (∀a0 f f0 v. e_step_result_CASE (Eabort a0) f f0 v = f0 a0) ∧ ∀f f0 v. e_step_result_CASE Estuck f f0 v = v -/
def e_step_result_CASE {φ : Type} (value : e_step_result φ)
    (f0 : small_state φ → α)
    (f1 : abort → α)
    (f2 : α) : α :=
  match value with
  | .Estep x0 => f0 x0
  | .Eabort x0 => f1 x0
  | .Estuck => f2

/- HOL4: (∀a. e_step_result_ABS (e_step_result_REP a) = a) ∧ ∀r. (λx. T) r ⇔ e_step_result_REP (e_step_result_ABS r) = r -/
private abbrev e_step_result_repr (φ : Type) :=
  small_state φ ⊕
  abort ⊕
  Unit

/- HOL4: e_step_result_ABS (e_step_result_REP a) = a ∧ e_step_result_REP (e_step_result_ABS r) = r -/
opaque e_step_result_bij {φ : Type} : HOL.Aux.DatatypeBijection (e_step_result_repr φ) (e_step_result φ) := {
  abs := fun
    | .inl x0 => .Estep x0
    | .inr (.inl x0) => .Eabort x0
    | .inr (.inr ()) => .Estuck
  rep := fun
    | .Estep x0 => .inl x0
    | .Eabort x0 => .inr (.inl x0)
    | .Estuck => .inr (.inr ())
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with x0 | x0 | ⟨⟩ <;> rfl
}

/- HOL4: e_step_result_ABS (e_step_result_REP a) = a -/
def e_step_result_ABS {φ : Type} := (e_step_result_bij (φ := φ)).abs

/- HOL4: e_step_result_REP (e_step_result_ABS r) = r -/
def e_step_result_REP {φ : Type} := (e_step_result_bij (φ := φ)).rep

/- HOL4: e_step_result_CONS = e_step_result_ABS -/
abbrev e_step_result_CONS {φ : Type} := e_step_result_ABS (φ := φ)

/- HOL4: (∀a0 a1 a2 f f0 f1. decl_ctxt_frame_CASE (Cdmod a0 a1 a2) f f0 f1 = f a0 a1 a2) ∧
  (∀a0 a1 a2 f f0 f1. decl_ctxt_frame_CASE (CdlocalL a0 a1 a2) f f0 f1 = f0 a0 a1 a2) ∧
  ∀a0 a1 a2 f f0 f1. decl_ctxt_frame_CASE (CdlocalG a0 a1 a2) f f0 f1 = f1 a0 a1 a2 -/
def decl_ctxt_frame_CASE (value : decl_ctxt_frame)
    (f0 : modN → sem_env v → List dec → α)
    (f1 : sem_env v → List dec → List dec → α)
    (f2 : sem_env v → sem_env v → List dec → α) : α :=
  match value with
  | .Cdmod x0 x1 x2 => f0 x0 x1 x2
  | .CdlocalL x0 x1 x2 => f1 x0 x1 x2
  | .CdlocalG x0 x1 x2 => f2 x0 x1 x2

/- HOL4: (∀a. decl_ctxt_frame_ABS (decl_ctxt_frame_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ decl_ctxt_frame_REP (decl_ctxt_frame_ABS r) = r -/
private abbrev decl_ctxt_frame_repr :=
  (modN × sem_env v × List dec) ⊕
  (sem_env v × List dec × List dec) ⊕
  (sem_env v × sem_env v × List dec)

/- HOL4: decl_ctxt_frame_ABS (decl_ctxt_frame_REP a) = a ∧ decl_ctxt_frame_REP (decl_ctxt_frame_ABS r) = r -/
opaque decl_ctxt_frame_bij : HOL.Aux.DatatypeBijection (decl_ctxt_frame_repr) (decl_ctxt_frame) := {
  abs := fun
    | .inl (x0, x1, x2) => .Cdmod x0 x1 x2
    | .inr (.inl (x0, x1, x2)) => .CdlocalL x0 x1 x2
    | .inr (.inr (x0, x1, x2)) => .CdlocalG x0 x1 x2
  rep := fun
    | .Cdmod x0 x1 x2 => .inl (x0, x1, x2)
    | .CdlocalL x0 x1 x2 => .inr (.inl (x0, x1, x2))
    | .CdlocalG x0 x1 x2 => .inr (.inr (x0, x1, x2))
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨x0, x1, x2⟩ | ⟨x0, x1, x2⟩ | ⟨x0, x1, x2⟩ <;> rfl
}

/- HOL4: decl_ctxt_frame_ABS (decl_ctxt_frame_REP a) = a -/
def decl_ctxt_frame_ABS := (decl_ctxt_frame_bij).abs

/- HOL4: decl_ctxt_frame_REP (decl_ctxt_frame_ABS r) = r -/
def decl_ctxt_frame_REP := (decl_ctxt_frame_bij).rep

/- HOL4: decl_ctxt_frame_CONS = decl_ctxt_frame_ABS -/
abbrev decl_ctxt_frame_CONS := decl_ctxt_frame_ABS

/- HOL4: (∀a0 f f0 f1. decl_eval_CASE (Decl a0) f f0 f1 = f a0) ∧
  (∀a0 a1 a2 a3 a4 f f0 f1. decl_eval_CASE (ExpVal a0 a1 a2 a3 a4) f f0 f1 = f0 a0 a1 a2 a3 a4) ∧
  ∀a0 f f0 f1. decl_eval_CASE (Env a0) f f0 f1 = f1 a0 -/
def decl_eval_CASE (value : decl_eval)
    (f0 : dec → α)
    (f1 : sem_env v → exp_val_exn → List ctxt → ast.locs → pat → α)
    (f2 : sem_env v → α) : α :=
  match value with
  | .Decl x0 => f0 x0
  | .ExpVal x0 x1 x2 x3 x4 => f1 x0 x1 x2 x3 x4
  | .Env x0 => f2 x0

/- HOL4: (∀a. decl_eval_ABS (decl_eval_REP a) = a) ∧ ∀r. (λx. T) r ⇔ decl_eval_REP (decl_eval_ABS r) = r -/
private abbrev decl_eval_repr :=
  dec ⊕
  (sem_env v × exp_val_exn × List ctxt × ast.locs × pat) ⊕
  sem_env v

/- HOL4: decl_eval_ABS (decl_eval_REP a) = a ∧ decl_eval_REP (decl_eval_ABS r) = r -/
opaque decl_eval_bij : HOL.Aux.DatatypeBijection (decl_eval_repr) (decl_eval) := {
  abs := fun
    | .inl x0 => .Decl x0
    | .inr (.inl (x0, x1, x2, x3, x4)) => .ExpVal x0 x1 x2 x3 x4
    | .inr (.inr x0) => .Env x0
  rep := fun
    | .Decl x0 => .inl x0
    | .ExpVal x0 x1 x2 x3 x4 => .inr (.inl (x0, x1, x2, x3, x4))
    | .Env x0 => .inr (.inr x0)
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with x0 | ⟨x0, x1, x2, x3, x4⟩ | x0 <;> rfl
}

/- HOL4: decl_eval_ABS (decl_eval_REP a) = a -/
def decl_eval_ABS := (decl_eval_bij).abs

/- HOL4: decl_eval_REP (decl_eval_ABS r) = r -/
def decl_eval_REP := (decl_eval_bij).rep

/- HOL4: decl_eval_CONS = decl_eval_ABS -/
abbrev decl_eval_CONS := decl_eval_ABS

/- HOL4: (∀a0 f f0 v f1. decl_step_result_CASE (Dstep a0) f f0 v f1 = f a0) ∧
  (∀a0 f f0 v f1. decl_step_result_CASE (Dabort a0) f f0 v f1 = f0 a0) ∧
  (∀f f0 v f1. decl_step_result_CASE Ddone f f0 v f1 = v) ∧
  ∀a0 f f0 v f1. decl_step_result_CASE (Draise a0) f f0 v f1 = f1 a0 -/
def decl_step_result_CASE {φ : Type} (value : decl_step_result φ)
    (f0 : small_decl_state φ → α)
    (f1 : abort → α)
    (f2 : α)
    (f3 : v → α) : α :=
  match value with
  | .Dstep x0 => f0 x0
  | .Dabort x0 => f1 x0
  | .Ddone => f2
  | .Draise x0 => f3 x0

/- HOL4: (∀a. decl_step_result_ABS (decl_step_result_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ decl_step_result_REP (decl_step_result_ABS r) = r -/
private abbrev decl_step_result_repr (φ : Type) :=
  small_decl_state φ ⊕
  abort ⊕
  Unit ⊕
  v

/- HOL4: decl_step_result_ABS (decl_step_result_REP a) = a ∧ decl_step_result_REP (decl_step_result_ABS r) = r -/
opaque decl_step_result_bij {φ : Type} : HOL.Aux.DatatypeBijection (decl_step_result_repr φ) (decl_step_result φ) := {
  abs := fun
    | .inl x0 => .Dstep x0
    | .inr (.inl x0) => .Dabort x0
    | .inr (.inr (.inl ())) => .Ddone
    | .inr (.inr (.inr x0)) => .Draise x0
  rep := fun
    | .Dstep x0 => .inl x0
    | .Dabort x0 => .inr (.inl x0)
    | .Ddone => .inr (.inr (.inl ()))
    | .Draise x0 => .inr (.inr (.inr x0))
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with x0 | x0 | ⟨⟩ | x0 <;> rfl
}

/- HOL4: decl_step_result_ABS (decl_step_result_REP a) = a -/
def decl_step_result_ABS {φ : Type} := (decl_step_result_bij (φ := φ)).abs

/- HOL4: decl_step_result_REP (decl_step_result_ABS r) = r -/
def decl_step_result_REP {φ : Type} := (decl_step_result_bij (φ := φ)).rep

/- HOL4: decl_step_result_CONS = decl_step_result_ABS -/
abbrev decl_step_result_CONS {φ : Type} := decl_step_result_ABS (φ := φ)

end smallStep
