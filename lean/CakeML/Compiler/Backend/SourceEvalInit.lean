import CakeML.Semantics.Ast
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
namespace source_eval_init
open HOL ast mlstring «namespace»

/- HOL4: Definition rename_def:
  rename (n:mlstring) =
    case explode n of
    | #"$"::_ => implode (#"$" :: explode n)
    | _ => n
End -/
def rename (n : mlstring) :=
  if (explode n).head? = some (chr '$') then implode (chr '$' :: explode n) else n
/- HOL4: Definition rename_id_def:
  rename_id (Short n) = Short (rename n) ∧
  rename_id (Long m id) = Long m (rename_id id)
End -/
def rename_id {α : Type} : «namespace».id α varN → «namespace».id α varN
  | Short n => Short (rename n)
  | Long m i => Long m (rename_id i)
/- HOL4: Definition compile_pat_def:
  compile_pat Pany = Pany ∧
  compile_pat (Pvar n) = Pvar (rename n) ∧
  compile_pat (Plit l) = Plit l ∧
  compile_pat (Pcon cn ps) = Pcon cn (MAP compile_pat ps) ∧
  compile_pat (Pref p) = Pref (compile_pat p) ∧
  compile_pat (Pas p n) = Pas (compile_pat p) (rename n) ∧
  compile_pat (Ptannot p t) = Ptannot (compile_pat p) t
End -/
def compile_pat : pat → pat
  | Pvar n => Pvar (rename n)
  | Pcon c ps => Pcon c (ps.map compile_pat)
  | Pref p => Pref (compile_pat p)
  | Pas p n => Pas (compile_pat p) (rename n)
  | Ptannot p t => Ptannot (compile_pat p) t
  | p => p
/- HOL4: Definition compile_exp_def:
  compile_exp (Raise e) = Raise (compile_exp e) ∧
  compile_exp (Handle e pes) =
    Handle (compile_exp e) (MAP (λ(p,e). (compile_pat p, compile_exp e)) pes) ∧
  compile_exp (Lit l) = Lit l ∧
  compile_exp (Con cn es) = Con cn (MAP compile_exp es) ∧
  compile_exp (Var id) = Var (rename_id id) ∧
  compile_exp (Fun n e) = Fun (rename n) (compile_exp e) ∧
  compile_exp (App op es) =
    (if op = Eval then
       (case es of
        | [e] => App Opapp [Var (Short «$init»); compile_exp e]
        | [e1; e2] =>
            App Opapp [Var (Short «$eval»);
                       Con NONE [compile_exp e1; compile_exp e2]]
        | _ => App op (MAP compile_exp es))
     else App op (MAP compile_exp es)) ∧
  compile_exp (Log lop e1 e2) = Log lop (compile_exp e1) (compile_exp e2) ∧
  compile_exp (If e1 e2 e3) =
    If (compile_exp e1) (compile_exp e2) (compile_exp e3) ∧
  compile_exp (Mat e pes) =
    Mat (compile_exp e) (MAP (λ(p,e). (compile_pat p, compile_exp e)) pes) ∧
  compile_exp (Let xo e1 e2) =
    Let (OPTION_MAP rename xo) (compile_exp e1) (compile_exp e2) ∧
  compile_exp (Letrec funs e) =
    Letrec (MAP (λ(f,x,e). (rename f, rename x, compile_exp e)) funs)
           (compile_exp e) ∧
  compile_exp (Tannot e t) = compile_exp e ∧
  compile_exp (Lannot e l) = compile_exp e ∧
  compile_exp (Open path e) = Open path (compile_exp e) ∧
  compile_exp (Assert e sa) = Assert (compile_exp e) sa -/
def compile_exp : exp → exp
  | Raise e => Raise (compile_exp e)
  | Handle e ps => Handle (compile_exp e) (ps.map fun row => (compile_pat row.1,compile_exp row.2))
  | Lit l => Lit l
  | Con c es => Con c (es.map compile_exp)
  | Ident i => Ident (rename_id i)
  | Fun n e => Fun (rename n) (compile_exp e)
  | App o es =>
    if o = Eval then
      match es with
      | [e] => App Opapp [Ident (Short (mlit "$init")),compile_exp e]
      | [x,y] => App Opapp [Ident (Short (mlit "$eval")),Con none [compile_exp x,compile_exp y]]
      | args => App o (args.map compile_exp)
    else App o (es.map compile_exp)
  | Log l x y => Log l (compile_exp x) (compile_exp y)
  | If x y z => If (compile_exp x) (compile_exp y) (compile_exp z)
  | Mat e ps => Mat (compile_exp e) (ps.map fun row => (compile_pat row.1,compile_exp row.2))
  | Let n x y => Let (n.map rename) (compile_exp x) (compile_exp y)
  | Letrec fs e =>
    Letrec (fs.map fun fn => (rename fn.1,rename fn.2.1,compile_exp fn.2.2)) (compile_exp e)
  | Tannot e _ | Lannot e _ => compile_exp e
  | Open p e => Open p (compile_exp e)
  | Assert e s => Assert (compile_exp e) s
termination_by e => sizeOf e
decreasing_by
  all_goals first
    | decreasing_tactic
    | have h := List.sizeOf_lt_of_mem (by assumption)
      first | cases row | rcases fn with ⟨_, _, _⟩
      simp at h ⊢
      omega
/- HOL4: Definition compile_dec_def:
  compile_dec (Dlet locs p e) = Dlet locs (compile_pat p) (compile_exp e) ∧
  compile_dec (Dletrec locs funs) =
    Dletrec locs (MAP (λ(f,x,e). (rename f, rename x, compile_exp e)) funs) ∧
  compile_dec (Dtype locs tds) = Dtype locs tds ∧
  compile_dec (Dtabbrev locs tvs tn t) = Dtabbrev locs tvs tn t ∧
  compile_dec (Dexn locs cn ts) = Dexn locs cn ts ∧
  compile_dec (Dmod mn ds) = Dmod mn (MAP compile_dec ds) ∧
  compile_dec (Dlocal lds ds) =
    Dlocal (MAP compile_dec lds) (MAP compile_dec ds) ∧
  compile_dec (Denv n) = Denv (rename n) ∧
  compile_dec (Dopen locs path) = Dopen locs path
End -/
def compile_dec : dec → dec
  | Dlet l p e => Dlet l (compile_pat p) (compile_exp e)
  | Dletrec l fs => Dletrec l (fs.map fun (f,x,e) => (rename f,rename x,compile_exp e))
  | Dmod m ds => Dmod m (ds.map compile_dec)
  | Dlocal ls ds => Dlocal (ls.map compile_dec) (ds.map compile_dec)
  | Denv n => Denv (rename n)
  | d => d
/- HOL4: Definition init_body_def:
  init_body =
    Mat (Var (Short «x»))
      [(Pcon NONE [Pvar «s»; Pvar «c»],
        Let NONE (App Opassign [Var (Short «pending»); Lit (IntLit 0)])
          (Let NONE (App Opassign [Var (Short «state»); Var (Short «s»)])
             (App Opassign [Var (Short «compiler»); Var (Short «c»)])))]
End -/
def init_body : exp :=
    Mat (Ident (Short (mlit "x")))
      [(Pcon none [Pvar (mlit "s"), Pvar (mlit "c")],
        Let none (App Opassign [Ident (Short (mlit "pending")), Lit (IntLit 0)])
          (Let none (App Opassign [Ident (Short (mlit "state")), Ident (Short (mlit "s"))])
             (App Opassign [Ident (Short (mlit "compiler")), Ident (Short (mlit "c"))])))]
/- HOL4: Definition eval_fail_def:
  eval_fail =
    Con NONE [Var (Short «env»); Lit (StrLit «Compiler error»)]
End -/
def eval_fail : exp :=
    Con none [Ident (Short (mlit "env")), Lit (StrLit (mlit "Compiler error"))]
/- HOL4: Definition eval_body_def:
  eval_body =
    Mat (Var (Short «x»))
      [(Pcon NONE [Pvar «env»; Pvar «decs»],
        Mat (App Opderef [Var (Short «pending»)])
          [(Plit (IntLit 0),
            Let (SOME «st») (App Opderef [Var (Short «state»)])
              (Mat (Handle
                      (Con NONE
                         [Lit (IntLit 0);
                          App Opapp [App Opderef [Var (Short «compiler»)];
                                     Con NONE [App Env_id [Var (Short «env»)];
                                               Var (Short «st»);
                                               Var (Short «decs»)]]])
                      [(Pany, Con NONE [Lit (IntLit 1);
                                        Con NONE [Lit (IntLit 0);
                                                  Lit (IntLit 0);
                                                  Lit (IntLit 0)]])])
                 [(Pcon NONE [Plit (IntLit 0);
                              Pcon NONE [Pvar «st2»; Pvar «bs»; Pvar «ws»]],
                   Let NONE
                     (App Opassign [Var (Short «state»); Var (Short «st2»)])
                     (Con NONE
                        [App Eval [Var (Short «env»); Var (Short «st»);
                                   Var (Short «decs»); Var (Short «st2»);
                                   Var (Short «bs»); Var (Short «ws»)];
                         Lit (StrLit «»)]));
                  (Pany, eval_fail)]));
           (Pany, eval_fail)])]
End -/
def eval_body : exp :=
    Mat (Ident (Short (mlit "x")))
      [(Pcon none [Pvar (mlit "env"), Pvar (mlit "decs")],
        Mat (App Opderef [Ident (Short (mlit "pending"))])
          [(Plit (IntLit 0),
            Let (some (mlit "st")) (App Opderef [Ident (Short (mlit "state"))])
              (Mat (Handle
                      (Con none
                         [Lit (IntLit 0),
                          App Opapp [App Opderef [Ident (Short (mlit "compiler"))],
                                     Con none [App Env_id [Ident (Short (mlit "env"))],
                                               Ident (Short (mlit "st")),
                                               Ident (Short (mlit "decs"))]]])
                      [(Pany, Con none [Lit (IntLit 1),
                                        Con none [Lit (IntLit 0),
                                                  Lit (IntLit 0),
                                                  Lit (IntLit 0)]])])
                 [(Pcon none [Plit (IntLit 0),
                              Pcon none [Pvar (mlit "st2"), Pvar (mlit "bs"), Pvar (mlit "ws")]],
                   Let none
                     (App Opassign [Ident (Short (mlit "state")), Ident (Short (mlit "st2"))])
                     (Con none
                        [App Eval [Ident (Short (mlit "env")), Ident (Short (mlit "st")),
                                   Ident (Short (mlit "decs")), Ident (Short (mlit "st2")),
                                   Ident (Short (mlit "bs")), Ident (Short (mlit "ws"))],
                         Lit (StrLit (mlit ""))])),
                  (Pany, eval_fail)])),
           (Pany, eval_fail)])]
/- HOL4: Definition prelude_def:
  prelude =
    Dlocal
      [Dlet NoLocs (Pvar «pending») (App Opref [Lit (IntLit 1)]);
       Dlet NoLocs (Pvar «state») (App Opref [Lit (IntLit 0)]);
       Dlet NoLocs (Pvar «compiler») (App Opref [Lit (IntLit 0)])]
      [Dlet NoLocs (Pcon NONE [Pvar «$init»; Pvar «$eval»])
         (Con NONE [Fun «x» init_body; Fun «x» eval_body])]
End -/
def prelude : dec :=
    Dlocal
      [Dlet NoLocs (Pvar (mlit "pending")) (App Opref [Lit (IntLit 1)]),
       Dlet NoLocs (Pvar (mlit "state")) (App Opref [Lit (IntLit 0)]),
       Dlet NoLocs (Pvar (mlit "compiler")) (App Opref [Lit (IntLit 0)])]
      [Dlet NoLocs (Pcon none [Pvar (mlit "$init"), Pvar (mlit "$eval")])
         (Con none [Fun (mlit "x") init_body, Fun (mlit "x") eval_body])]
/- HOL4: Definition compile_decs_def:
  compile_decs (p:dec list) = prelude :: MAP compile_dec p
End -/
def compile_decs (p : List dec) := prelude :: p.map compile_dec
/- HOL4: Definition inc_compile_decs_def:
  inc_compile_decs (p:dec list) = MAP compile_dec p
End -/
def inc_compile_decs (p : List dec) := p.map compile_dec

end source_eval_init
