-- Translation of CakeML `basis/SocketIOProgScript.sml` (milestone 7).
import CakeML.Basis.SexpProg
import CakeML.Basis.MarshallingProg

noncomputable section
open Classical
namespace SocketIOProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open TextIOProg hiding IllegalArgument_exn
open SexpProg
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {φ : Type}

/- HOL4: ∀v. SocketError_exn v ⇔ v = Conv (SOME (ExnStamp 9)) [] -/
def SocketError_exn (v : v) : Prop :=
  v = (Conv (some (ExnStamp 9)) [])
/- HOL4: ∀v. IllegalArgument_exn v ⇔ v = Conv (SOME (ExnStamp 10)) [] -/
def IllegalArgument_exn (v : v) : Prop :=
  v = (Conv (some (ExnStamp 10)) [])
/- HOL4: SocketIOProg_env = write_cons «Socket» (2,TypeStamp «Socket» 20 0) empty_env -/
def SocketIOProg_env : sem_env v :=
  write_cons (mlit "Socket") (2, TypeStamp (mlit "Socket") 20 0) empty_env
/- HOL4: SocketIO_get_sock_v =
  Recclosure (merge_env SocketIOProg_env (merge_env empty_env (merge_env SexpProg_env_37 init_env)))
    [(«get_sock»,«s»,Mat (Var (Short «s»)) [(Pcon (SOME (Short «Socket»)) [Pvar «d»; Pvar «b»],Var (Short «d»))])]
    «get_sock» -/
def SocketIO_get_sock_v : v :=
  Recclosure (merge_env SocketIOProg_env (merge_env empty_env (merge_env SexpProg_env_37 init_env))) [((mlit "get_sock"), (mlit "s"), ast.Mat (ast.Var (Short (mlit "s"))) [(ast.Pcon (some (Short (mlit "Socket"))) [ast.Pvar (mlit "d"), ast.Pvar (mlit "b")], ast.Var (Short (mlit "d")))])] (mlit "get_sock")
/- HOL4: SocketIOProg_env_0 = write «get_sock» SocketIO_get_sock_v SocketIOProg_env -/
def SocketIOProg_env_0 : sem_env v :=
  write (mlit "get_sock") SocketIO_get_sock_v SocketIOProg_env
/- HOL4: SocketIO_get_buff_v =
  Recclosure (merge_env SocketIOProg_env_0 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))
    [(«get_buff»,«s»,Mat (Var (Short «s»)) [(Pcon (SOME (Short «Socket»)) [Pvar «d»; Pvar «b»],Var (Short «b»))])]
    «get_buff» -/
def SocketIO_get_buff_v : v :=
  Recclosure (merge_env SocketIOProg_env_0 (merge_env empty_env (merge_env SexpProg_env_37 init_env))) [((mlit "get_buff"), (mlit "s"), ast.Mat (ast.Var (Short (mlit "s"))) [(ast.Pcon (some (Short (mlit "Socket"))) [ast.Pvar (mlit "d"), ast.Pvar (mlit "b")], ast.Var (Short (mlit "b")))])] (mlit "get_buff")
/- HOL4: SocketIOProg_env_1 = write «get_buff» SocketIO_get_buff_v SocketIOProg_env_0 -/
def SocketIOProg_env_1 : sem_env v :=
  write (mlit "get_buff") SocketIO_get_buff_v SocketIOProg_env_0
/- HOL4: SocketIO_get_cap_v =
  Recclosure (merge_env SocketIOProg_env_1 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))
    [(«get_cap»,«s»,
      Mat (Var (Short «s»))
        [(Pcon (SOME (Short «Socket»)) [Pvar «d»; Pvar «b»],
          Let (SOME « v0») (App Opapp [Var (Long «Word8Array» (Short «length»)); Var (Short «b»)])
            (App Opapp [App Opapp [Var (Short «-»); Var (Short « v0»)]; Lit (IntLit 4)]))])] «get_cap» -/
def SocketIO_get_cap_v : v :=
  Recclosure (merge_env SocketIOProg_env_1 (merge_env empty_env (merge_env SexpProg_env_37 init_env))) [((mlit "get_cap"), (mlit "s"), ast.Mat (ast.Var (Short (mlit "s"))) [(ast.Pcon (some (Short (mlit "Socket"))) [ast.Pvar (mlit "d"), ast.Pvar (mlit "b")], ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "length"))), ast.Var (Short (mlit "b"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 4)]))])] (mlit "get_cap")
/- HOL4: SocketIOProg_env_2 = write «get_cap» SocketIO_get_cap_v SocketIOProg_env_1 -/
def SocketIOProg_env_2 : sem_env v :=
  write (mlit "get_cap") SocketIO_get_cap_v SocketIOProg_env_1
/- HOL4: SocketIO_n2w8_v =
  Recclosure (merge_env SocketIOProg_env_2 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))
    [(«n2w8»,«n»,
      Fun «bytes»
        (Fun «off»
           (Letrec
              [(«n2w8_aux»,«i»,
                Fun «n»
                  (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «<»); Var (Short «i»)]; Lit (IntLit 0)])
                     (If (Var (Short « v0»)) (Con NONE [])
                        (Let (SOME « v2») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Var (Short «n»)])
                           (Let (SOME « v1»)
                              (App Opapp [App Opapp [Var (Short «+»); Var (Short «off»)]; Var (Short «i»)])
                              (Let NONE
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Long «Word8Array» (Short «update»)); Var (Short «bytes»)];
                                        Var (Short « v1»)]; Var (Short « v2»)])
                                 (Let (SOME « v4»)
                                    (App Opapp [App Opapp [Var (Short «div»); Var (Short «n»)]; Lit (IntLit 256)])
                                    (Let (SOME « v3»)
                                       (App Opapp [App Opapp [Var (Short «-»); Var (Short «i»)]; Lit (IntLit 1)])
                                       (App Opapp
                                          [App Opapp [Var (Short «n2w8_aux»); Var (Short « v3»)]; Var (Short « v4»)])))))))))]
              (App Opapp [App Opapp [Var (Short «n2w8_aux»); Lit (IntLit 7)]; Var (Short «n»)]))))] «n2w8» -/
def SocketIO_n2w8_v : v :=
  Recclosure (merge_env SocketIOProg_env_2 (merge_env empty_env (merge_env SexpProg_env_37 init_env))) [((mlit "n2w8"), (mlit "n"), ast.Fun (mlit "bytes") (ast.Fun (mlit "off") (ast.Letrec [((mlit "n2w8_aux"), (mlit "i"), ast.Fun (mlit "n") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<")), ast.Var (Short (mlit "i"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con none []) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "off"))], ast.Var (Short (mlit "i"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "div")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 256)]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "i"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "n2w8_aux")), ast.Var (Short (mlit " v3"))], ast.Var (Short (mlit " v4"))])))))))))] (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "n2w8_aux")), ast.Lit (ast.IntLit 7)], ast.Var (Short (mlit "n"))]))))] (mlit "n2w8")
/- HOL4: SocketIOProg_env_3 = write «n2w8» SocketIO_n2w8_v SocketIOProg_env_2 -/
def SocketIOProg_env_3 : sem_env v :=
  write (mlit "n2w8") SocketIO_n2w8_v SocketIOProg_env_2
/- HOL4: SocketIO_w82n_v =
  Recclosure (merge_env SocketIOProg_env_3 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))
    [(«w82n»,«bytes»,
      Fun «off»
        (Letrec
           [(«w82n_aux»,«i»,
             Fun «acc»
               (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «i»)]; Lit (IntLit 8)])
                  (If (Var (Short « v0»)) (Var (Short «acc»))
                     (Let (SOME « v3») (App Opapp [App Opapp [Var (Short «+»); Var (Short «off»)]; Var (Short «i»)])
                        (Let (SOME « v4»)
                           (App Opapp
                              [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «bytes»)];
                               Var (Short « v3»)])
                           (Let (SOME « v5») (App Opapp [Var (Long «Word8» (Short «toInt»)); Var (Short « v4»)])
                              (Let (SOME « v2»)
                                 (App Opapp [App Opapp [Var (Short «*»); Var (Short «acc»)]; Lit (IntLit 256)])
                                 (Let (SOME « v6»)
                                    (App Opapp [App Opapp [Var (Short «+»); Var (Short « v2»)]; Var (Short « v5»)])
                                    (Let (SOME « v1»)
                                       (App Opapp [App Opapp [Var (Short «+»); Var (Short «i»)]; Lit (IntLit 1)])
                                       (App Opapp
                                          [App Opapp [Var (Short «w82n_aux»); Var (Short « v1»)]; Var (Short « v6»)]))))))))))]
           (App Opapp [App Opapp [Var (Short «w82n_aux»); Lit (IntLit 0)]; Lit (IntLit 0)])))] «w82n» -/
def SocketIO_w82n_v : v :=
  Recclosure (merge_env SocketIOProg_env_3 (merge_env empty_env (merge_env SexpProg_env_37 init_env))) [((mlit "w82n"), (mlit "bytes"), ast.Fun (mlit "off") (ast.Letrec [((mlit "w82n_aux"), (mlit "i"), ast.Fun (mlit "acc") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "i"))], ast.Lit (ast.IntLit 8)]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Var (Short (mlit "acc"))) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "off"))], ast.Var (Short (mlit "i"))]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v3"))]) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "toInt"))), ast.Var (Short (mlit " v4"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "*")), ast.Var (Short (mlit "acc"))], ast.Lit (ast.IntLit 256)]) (ast.Let (some (mlit " v6")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit " v5"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "i"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "w82n_aux")), ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit " v6"))]))))))))))] (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "w82n_aux")), ast.Lit (ast.IntLit 0)], ast.Lit (ast.IntLit 0)])))] (mlit "w82n")
/- HOL4: SocketIOProg_env_4 = write «w82n» SocketIO_w82n_v SocketIOProg_env_3 -/
def SocketIOProg_env_4 : sem_env v :=
  write (mlit "w82n") SocketIO_w82n_v SocketIOProg_env_3
/- HOL4: SocketIO_n2w4_v =
  Recclosure (merge_env SocketIOProg_env_4 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))
    [(«n2w4»,«n»,
      Fun «bytes»
        (Fun «off»
           (Letrec
              [(«n2w4_aux»,«i»,
                Fun «n»
                  (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «<»); Var (Short «i»)]; Lit (IntLit 0)])
                     (If (Var (Short « v0»)) (Con NONE [])
                        (Let (SOME « v2») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Var (Short «n»)])
                           (Let (SOME « v1»)
                              (App Opapp [App Opapp [Var (Short «+»); Var (Short «off»)]; Var (Short «i»)])
                              (Let NONE
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Long «Word8Array» (Short «update»)); Var (Short «bytes»)];
                                        Var (Short « v1»)]; Var (Short « v2»)])
                                 (Let (SOME « v4»)
                                    (App Opapp [App Opapp [Var (Short «div»); Var (Short «n»)]; Lit (IntLit 256)])
                                    (Let (SOME « v3»)
                                       (App Opapp [App Opapp [Var (Short «-»); Var (Short «i»)]; Lit (IntLit 1)])
                                       (App Opapp
                                          [App Opapp [Var (Short «n2w4_aux»); Var (Short « v3»)]; Var (Short « v4»)])))))))))]
              (App Opapp [App Opapp [Var (Short «n2w4_aux»); Lit (IntLit 3)]; Var (Short «n»)]))))] «n2w4» -/
def SocketIO_n2w4_v : v :=
  Recclosure (merge_env SocketIOProg_env_4 (merge_env empty_env (merge_env SexpProg_env_37 init_env))) [((mlit "n2w4"), (mlit "n"), ast.Fun (mlit "bytes") (ast.Fun (mlit "off") (ast.Letrec [((mlit "n2w4_aux"), (mlit "i"), ast.Fun (mlit "n") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<")), ast.Var (Short (mlit "i"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con none []) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "off"))], ast.Var (Short (mlit "i"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "div")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 256)]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "i"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "n2w4_aux")), ast.Var (Short (mlit " v3"))], ast.Var (Short (mlit " v4"))])))))))))] (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "n2w4_aux")), ast.Lit (ast.IntLit 3)], ast.Var (Short (mlit "n"))]))))] (mlit "n2w4")
/- HOL4: SocketIOProg_env_5 = write «n2w4» SocketIO_n2w4_v SocketIOProg_env_4 -/
def SocketIOProg_env_5 : sem_env v :=
  write (mlit "n2w4") SocketIO_n2w4_v SocketIOProg_env_4
/- HOL4: SocketIO_int_string8_v =
  Recclosure (merge_env SocketIOProg_env_5 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))
    [(«int_string8»,«n»,
      Let (SOME « v0») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
        (Let (SOME «b»)
           (App Opapp [App Opapp [Var (Long «Word8Array» (Short «array»)); Lit (IntLit 8)]; Var (Short « v0»)])
           (Let NONE
              (App Opapp [App Opapp [App Opapp [Var (Short «n2w8»); Var (Short «n»)]; Var (Short «b»)]; Lit (IntLit 0)])
              (App Opapp
                 [App Opapp [App Opapp [Var (Long «Word8Array» (Short «substring»)); Var (Short «b»)]; Lit (IntLit 0)];
                  Lit (IntLit 8)]))))] «int_string8» -/
def SocketIO_int_string8_v : v :=
  Recclosure (merge_env SocketIOProg_env_5 (merge_env empty_env (merge_env SexpProg_env_37 init_env))) [((mlit "int_string8"), (mlit "n"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "array"))), ast.Lit (ast.IntLit 8)], ast.Var (Short (mlit " v0"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "n2w8")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 0)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "substring"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 0)], ast.Lit (ast.IntLit 8)]))))] (mlit "int_string8")
/- HOL4: SocketIOProg_env_6 = write «int_string8» SocketIO_int_string8_v SocketIOProg_env_5 -/
def SocketIOProg_env_6 : sem_env v :=
  write (mlit "int_string8") SocketIO_int_string8_v SocketIOProg_env_5
/- HOL4: SocketIO_int_string2_v =
  Recclosure (merge_env SocketIOProg_env_6 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))
    [(«int_string2»,«n»,
      Let (SOME « v0») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
        (Let (SOME «b»)
           (App Opapp [App Opapp [Var (Long «Word8Array» (Short «array»)); Lit (IntLit 2)]; Var (Short « v0»)])
           (Let NONE
              (App Opapp
                 [App Opapp [App Opapp [Var (Long «Marshalling» (Short «n2w2»)); Var (Short «n»)]; Var (Short «b»)];
                  Lit (IntLit 0)])
              (App Opapp
                 [App Opapp [App Opapp [Var (Long «Word8Array» (Short «substring»)); Var (Short «b»)]; Lit (IntLit 0)];
                  Lit (IntLit 2)]))))] «int_string2» -/
def SocketIO_int_string2_v : v :=
  Recclosure (merge_env SocketIOProg_env_6 (merge_env empty_env (merge_env SexpProg_env_37 init_env))) [((mlit "int_string2"), (mlit "n"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "array"))), ast.Lit (ast.IntLit 2)], ast.Var (Short (mlit " v0"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "n2w2"))), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 0)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "substring"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 0)], ast.Lit (ast.IntLit 2)]))))] (mlit "int_string2")
/- HOL4: SocketIOProg_env_7 = write «int_string2» SocketIO_int_string2_v SocketIOProg_env_6 -/
def SocketIOProg_env_7 : sem_env v :=
  write (mlit "int_string2") SocketIO_int_string2_v SocketIOProg_env_6
/- HOL4: SocketIO_status_v =
  Recclosure (merge_env SocketIOProg_env_7 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))
    [(«status»,«b»,
      Let (SOME « v0») (App Opapp [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «b»)]; Lit (IntLit 0)])
        (App Opapp [Var (Long «Word8» (Short «toInt»)); Var (Short « v0»)]))] «status» -/
def SocketIO_status_v : v :=
  Recclosure (merge_env SocketIOProg_env_7 (merge_env empty_env (merge_env SexpProg_env_37 init_env))) [((mlit "status"), (mlit "b"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 0)]) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "toInt"))), ast.Var (Short (mlit " v0"))]))] (mlit "status")
/- HOL4: SocketIOProg_env_8 = write «status» SocketIO_status_v SocketIOProg_env_7 -/
def SocketIOProg_env_8 : sem_env v :=
  write (mlit "status") SocketIO_status_v SocketIOProg_env_7
/- HOL4: SocketIO_new_buffer_v =
  Recclosure (merge_env SocketIOProg_env_8 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))
    [(«new_buffer»,«bsize»,
      Let (SOME « v3») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
        (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «+»); Var (Short «bsize»)]; Lit (IntLit 4)])
           (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «max»); Var (Short « v0»)]; Lit (IntLit 1028)])
              (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «min»); Lit (IntLit 65539)]; Var (Short « v1»)])
                 (App Opapp [App Opapp [Var (Long «Word8Array» (Short «array»)); Var (Short « v2»)]; Var (Short « v3»)])))))]
    «new_buffer» -/
def SocketIO_new_buffer_v : v :=
  Recclosure (merge_env SocketIOProg_env_8 (merge_env empty_env (merge_env SexpProg_env_37 init_env))) [((mlit "new_buffer"), (mlit "bsize"), ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "bsize"))], ast.Lit (ast.IntLit 4)]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "max")), ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 1028)]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "min")), ast.Lit (ast.IntLit 65539)], ast.Var (Short (mlit " v1"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "array"))), ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit " v3"))])))))] (mlit "new_buffer")
/- HOL4: SocketIOProg_env_9 = write «new_buffer» SocketIO_new_buffer_v SocketIOProg_env_8 -/
def SocketIOProg_env_9 : sem_env v :=
  write (mlit "new_buffer") SocketIO_new_buffer_v SocketIOProg_env_8
/- HOL4: SocketIOProg_env_10 = write_cons «SocketError» (LENGTH [],ExnStamp 9) empty_env -/
def SocketIOProg_env_10 : sem_env v :=
  write_cons (mlit "SocketError") ((LENGTH ([] : List ast_t)), ExnStamp 9) empty_env
/- HOL4: SocketIOProg_env_11 = write_cons «IllegalArgument» (LENGTH [],ExnStamp 10) SocketIOProg_env_10 -/
def SocketIOProg_env_11 : sem_env v :=
  write_cons (mlit "IllegalArgument") ((LENGTH ([] : List ast_t)), ExnStamp 10) SocketIOProg_env_10
/- HOL4: SocketIO_sendi_v =
  Recclosure
    (merge_env empty_env
       (merge_env SocketIOProg_env_11
          (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))
    [(«sendi»,«fd»,
      Fun «b»
        (Fun «n»
           (Fun «i»
              (Let (SOME «a»)
                 (App Opapp
                    [App Opapp [App Opapp [Var (Long «Marshalling» (Short «n2w2»)); Var (Short «n»)]; Var (Short «b»)];
                     Lit (IntLit 0)])
                 (Let (SOME «a»)
                    (App Opapp
                       [App Opapp
                          [App Opapp [Var (Long «Marshalling» (Short «n2w2»)); Var (Short «i»)]; Var (Short «b»)];
                        Lit (IntLit 2)])
                    (Let (SOME «a») (App (FFI «unix_socket_write») [Var (Short «fd»); Var (Short «b»)])
                       (Let (SOME « v0») (App Opapp [Var (Short «status»); Var (Short «b»)])
                          (Let (SOME « v1»)
                             (App Opapp [App Opapp [Var (Short «<>»); Var (Short « v0»)]; Lit (IntLit 0)])
                             (If (Var (Short « v1»))
                                (Let (SOME « v2») (Con (SOME (Short «SocketError»)) []) (Raise (Var (Short « v2»))))
                                (Let (SOME «nw»)
                                   (App Opapp
                                      [App Opapp [Var (Long «Marshalling» (Short «w22n»)); Var (Short «b»)];
                                       Lit (IntLit 1)])
                                   (Let (SOME « v3»)
                                      (App Opapp [App Opapp [Var (Short «=»); Var (Short «nw»)]; Lit (IntLit 0)])
                                      (If (Var (Short « v3»))
                                         (App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «sendi»); Var (Short «fd»)]; Var (Short «b»)];
                                                Var (Short «n»)]; Var (Short «i»)]) (Var (Short «nw»))))))))))))))]
    «sendi» -/
def SocketIO_sendi_v : v :=
  Recclosure (merge_env empty_env (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))) [((mlit "sendi"), (mlit "fd"), ast.Fun (mlit "b") (ast.Fun (mlit "n") (ast.Fun (mlit "i") (ast.Let (some (mlit "a")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "n2w2"))), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "a")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "n2w2"))), ast.Var (Short (mlit "i"))], ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 2)]) (ast.Let (some (mlit "a")) (ast.App (ast.FFI (mlit "unix_socket_write")) [ast.Var (Short (mlit "fd")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "status")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<>")), ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v1"))) (ast.Let (some (mlit " v2")) (ast.Con (some (Short (mlit "SocketError"))) []) (ast.Raise (ast.Var (Short (mlit " v2"))))) (ast.Let (some (mlit "nw")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "w22n"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "nw"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v3"))) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "sendi")), ast.Var (Short (mlit "fd"))], ast.Var (Short (mlit "b"))], ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "i"))]) (ast.Var (Short (mlit "nw")))))))))))))))] (mlit "sendi")
/- HOL4: SocketIOProg_env_12 = write «sendi» SocketIO_sendi_v empty_env -/
def SocketIOProg_env_12 : sem_env v :=
  write (mlit "sendi") SocketIO_sendi_v empty_env
/- HOL4: SocketIO_send_all_v =
  Recclosure
    (merge_env SocketIOProg_env_12
       (merge_env SocketIOProg_env_11
          (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))
    [(«send_all»,«fd»,
      Fun «b»
        (Fun «n»
           (Fun «i»
              (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Lit (IntLit 0)])
                 (If (Var (Short « v0»)) (Con NONE [])
                    (Let (SOME «nw»)
                       (App Opapp
                          [App Opapp
                             [App Opapp [App Opapp [Var (Short «sendi»); Var (Short «fd»)]; Var (Short «b»)];
                              Var (Short «n»)]; Var (Short «i»)])
                       (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «<»); Var (Short «nw»)]; Var (Short «n»)])
                          (If (Var (Short « v1»))
                             (Let (SOME « v3»)
                                (App Opapp [App Opapp [Var (Short «+»); Var (Short «i»)]; Var (Short «nw»)])
                                (Let (SOME « v2»)
                                   (App Opapp [App Opapp [Var (Short «-»); Var (Short «n»)]; Var (Short «nw»)])
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «send_all»); Var (Short «fd»)]; Var (Short «b»)];
                                          Var (Short « v2»)]; Var (Short « v3»)]))) (Con NONE [])))))))))] «send_all» -/
def SocketIO_send_all_v : v :=
  Recclosure (merge_env SocketIOProg_env_12 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))) [((mlit "send_all"), (mlit "fd"), ast.Fun (mlit "b") (ast.Fun (mlit "n") (ast.Fun (mlit "i") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con none []) (ast.Let (some (mlit "nw")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "sendi")), ast.Var (Short (mlit "fd"))], ast.Var (Short (mlit "b"))], ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "i"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<")), ast.Var (Short (mlit "nw"))], ast.Var (Short (mlit "n"))]) (ast.If (ast.Var (Short (mlit " v1"))) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "i"))], ast.Var (Short (mlit "nw"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "nw"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "send_all")), ast.Var (Short (mlit "fd"))], ast.Var (Short (mlit "b"))], ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit " v3"))]))) (ast.Con none [])))))))))] (mlit "send_all")
/- HOL4: SocketIOProg_env_13 = write «send_all» SocketIO_send_all_v SocketIOProg_env_12 -/
def SocketIOProg_env_13 : sem_env v :=
  write (mlit "send_all") SocketIO_send_all_v SocketIOProg_env_12
/- HOL4: SocketIO_send_aux_v =
  Recclosure
    (merge_env SocketIOProg_env_13
       (merge_env SocketIOProg_env_11
          (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))
    [(«send_aux»,«sock»,
      Fun «s»
        (Fun «i»
           (Fun «z»
              (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «<=»); Var (Short «z»)]; Var (Short «i»)])
                 (If (Var (Short « v0»)) (Con NONE [])
                    (Let (SOME «b») (App Opapp [Var (Short «get_buff»); Var (Short «sock»)])
                       (Let (SOME «cap») (App Opapp [Var (Short «get_cap»); Var (Short «sock»)])
                          (Let (SOME «left») (App Opapp [App Opapp [Var (Short «-»); Var (Short «z»)]; Var (Short «i»)])
                             (Let (SOME « v1»)
                                (App Opapp [App Opapp [Var (Short «<=»); Var (Short «left»)]; Var (Short «cap»)])
                                (Let (SOME «n») (If (Var (Short « v1»)) (Var (Short «left»)) (Var (Short «cap»)))
                                   (Let NONE
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Long «Word8Array» (Short «copyVec»)); Var (Short «s»)];
                                                   Var (Short «i»)]; Var (Short «n»)]; Var (Short «b»)]; Lit (IntLit 4)])
                                      (Let (SOME « v2») (App Opapp [Var (Short «get_sock»); Var (Short «sock»)])
                                         (Let NONE
                                            (App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp [Var (Short «send_all»); Var (Short « v2»)];
                                                      Var (Short «b»)]; Var (Short «n»)]; Lit (IntLit 0)])
                                            (Let (SOME « v3»)
                                               (App Opapp
                                                  [App Opapp [Var (Short «+»); Var (Short «i»)]; Var (Short «n»)])
                                               (App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp [Var (Short «send_aux»); Var (Short «sock»)];
                                                         Var (Short «s»)]; Var (Short « v3»)]; Var (Short «z»)])))))))))))))))]
    «send_aux» -/
def SocketIO_send_aux_v : v :=
  Recclosure (merge_env SocketIOProg_env_13 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))) [((mlit "send_aux"), (mlit "sock"), ast.Fun (mlit "s") (ast.Fun (mlit "i") (ast.Fun (mlit "z") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<=")), ast.Var (Short (mlit "z"))], ast.Var (Short (mlit "i"))]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con none []) (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_buff")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit "cap")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_cap")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit "left")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "z"))], ast.Var (Short (mlit "i"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<=")), ast.Var (Short (mlit "left"))], ast.Var (Short (mlit "cap"))]) (ast.Let (some (mlit "n")) (ast.If (ast.Var (Short (mlit " v1"))) (ast.Var (Short (mlit "left"))) (ast.Var (Short (mlit "cap")))) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "copyVec"))), ast.Var (Short (mlit "s"))], ast.Var (Short (mlit "i"))], ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 4)]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_sock")), ast.Var (Short (mlit "sock"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "send_all")), ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit "b"))], ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "i"))], ast.Var (Short (mlit "n"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "send_aux")), ast.Var (Short (mlit "sock"))], ast.Var (Short (mlit "s"))], ast.Var (Short (mlit " v3"))], ast.Var (Short (mlit "z"))])))))))))))))))] (mlit "send_aux")
/- HOL4: SocketIOProg_env_14 = write «send_aux» SocketIO_send_aux_v SocketIOProg_env_13 -/
def SocketIOProg_env_14 : sem_env v :=
  write (mlit "send_aux") SocketIO_send_aux_v SocketIOProg_env_13
/- HOL4: SocketIO_load_frame_v =
  Recclosure
    (merge_env SocketIOProg_env_14
       (merge_env SocketIOProg_env_11
          (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))
    [(«load_frame»,«sock»,
      Fun «frame»
        (Let (SOME «b») (App Opapp [Var (Short «get_buff»); Var (Short «sock»)])
           (Let (SOME «n») (App Opapp [Var (Long «String» (Short «size»)); Var (Short «frame»)])
              (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «<=»); Var (Short «n»)]; Lit (IntLit 0)])
                 (Let (SOME « v4»)
                    (Log Orelse (Var (Short « v0»))
                       (Let (SOME « v3») (App Opapp [Var (Short «get_cap»); Var (Short «sock»)])
                          (App Opapp [App Opapp [Var (Short «<»); Var (Short « v3»)]; Var (Short «n»)])))
                    (If (Var (Short « v4»))
                       (Let (SOME « v5») (Con (SOME (Short «IllegalArgument»)) []) (Raise (Var (Short « v5»))))
                       (Let NONE
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Long «Marshalling» (Short «n2w2»)); Var (Short «n»)]; Var (Short «b»)];
                              Lit (IntLit 0)])
                          (Let NONE
                             (App Opapp
                                [App Opapp
                                   [App Opapp [Var (Long «Marshalling» (Short «n2w2»)); Lit (IntLit 0)];
                                    Var (Short «b»)]; Lit (IntLit 2)])
                             (Let NONE
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Long «Word8Array» (Short «copyVec»)); Var (Short «frame»)];
                                             Lit (IntLit 0)]; Var (Short «n»)]; Var (Short «b»)]; Lit (IntLit 4)])
                                (Var (Short «n»)))))))))))] «load_frame» -/
def SocketIO_load_frame_v : v :=
  Recclosure (merge_env SocketIOProg_env_14 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))) [((mlit "load_frame"), (mlit "sock"), ast.Fun (mlit "frame") (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_buff")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit "n")) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "size"))), ast.Var (Short (mlit "frame"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<=")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v4")) (ast.Log ast.Orelse (ast.Var (Short (mlit " v0"))) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_cap")), ast.Var (Short (mlit "sock"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<")), ast.Var (Short (mlit " v3"))], ast.Var (Short (mlit "n"))]))) (ast.If (ast.Var (Short (mlit " v4"))) (ast.Let (some (mlit " v5")) (ast.Con (some (Short (mlit "IllegalArgument"))) []) (ast.Raise (ast.Var (Short (mlit " v5"))))) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "n2w2"))), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 0)]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "n2w2"))), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 2)]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "copyVec"))), ast.Var (Short (mlit "frame"))], ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 4)]) (ast.Var (Short (mlit "n"))))))))))))] (mlit "load_frame")
/- HOL4: SocketIOProg_env_15 = write «load_frame» SocketIO_load_frame_v SocketIOProg_env_14 -/
def SocketIOProg_env_15 : sem_env v :=
  write (mlit "load_frame") SocketIO_load_frame_v SocketIOProg_env_14
/- HOL4: SocketIO_revents_aux_v =
  Recclosure
    (merge_env SocketIOProg_env_15
       (merge_env SocketIOProg_env_11
          (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))
    [(«revents_aux»,«b»,
      Fun «nfds»
        (Fun «i»
           (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «i»)]; Var (Short «nfds»)])
              (If (Var (Short « v0»)) (Con (SOME (Short «[]»)) [])
                 (Let (SOME « v4») (App Opapp [App Opapp [Var (Short «+»); Var (Short «i»)]; Lit (IntLit 1)])
                    (Let (SOME « v5»)
                       (App Opapp
                          [App Opapp [App Opapp [Var (Short «revents_aux»); Var (Short «b»)]; Var (Short «nfds»)];
                           Var (Short « v4»)])
                       (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «*»); Lit (IntLit 2)]; Var (Short «i»)])
                          (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «+»); Lit (IntLit 8)]; Var (Short « v1»)])
                             (Let (SOME « v3»)
                                (App Opapp
                                   [App Opapp [Var (Long «Marshalling» (Short «w22n»)); Var (Short «b»)];
                                    Var (Short « v2»)]) (Con (SOME (Short «::»)) [Var (Short « v3»); Var (Short « v5»)]))))))))))]
    «revents_aux» -/
def SocketIO_revents_aux_v : v :=
  Recclosure (merge_env SocketIOProg_env_15 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))) [((mlit "revents_aux"), (mlit "b"), ast.Fun (mlit "nfds") (ast.Fun (mlit "i") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "i"))], ast.Var (Short (mlit "nfds"))]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con (some (Short (mlit "[]"))) []) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "i"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "revents_aux")), ast.Var (Short (mlit "b"))], ast.Var (Short (mlit "nfds"))], ast.Var (Short (mlit " v4"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "*")), ast.Lit (ast.IntLit 2)], ast.Var (Short (mlit "i"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Lit (ast.IntLit 8)], ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "w22n"))), ast.Var (Short (mlit "b"))], ast.Var (Short (mlit " v2"))]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit " v3")), ast.Var (Short (mlit " v5"))]))))))))))] (mlit "revents_aux")
/- HOL4: SocketIOProg_env_16 = write «revents_aux» SocketIO_revents_aux_v SocketIOProg_env_15 -/
def SocketIOProg_env_16 : sem_env v :=
  write (mlit "revents_aux") SocketIO_revents_aux_v SocketIOProg_env_15
/- HOL4: SocketIO_interface_query_v =
  Recclosure
    (merge_env SocketIOProg_env_16
       (merge_env SocketIOProg_env_11
          (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))
    [(«interface_query»,«ffi»,
      Fun «sock»
        (Fun «name»
           (Let (SOME «b») (App Opapp [Var (Short «get_buff»); Var (Short «sock»)])
              (Let (SOME « v2») (App Opapp [Var (Long «Char» (Short «chr»)); Lit (IntLit 0)])
                 (Let (SOME « v3») (App Opapp [Var (Long «String» (Short «str»)); Var (Short « v2»)])
                    (Let (SOME « v0») (App Opapp [Var (Short «get_sock»); Var (Short «sock»)])
                       (Let (SOME « v1»)
                          (App Opapp [App Opapp [Var (Short «^»); Var (Short « v0»)]; Var (Short «name»)])
                          (Let (SOME « v4»)
                             (App Opapp [App Opapp [Var (Short «^»); Var (Short « v1»)]; Var (Short « v3»)])
                             (Let NONE (App Opapp [App Opapp [Var (Short «ffi»); Var (Short « v4»)]; Var (Short «b»)])
                                (Let (SOME « v5») (App Opapp [Var (Short «status»); Var (Short «b»)])
                                   (Let (SOME « v6»)
                                      (App Opapp [App Opapp [Var (Short «=»); Var (Short « v5»)]; Lit (IntLit 0)])
                                      (If (Var (Short « v6»))
                                         (App Opapp [App Opapp [Var (Short «w82n»); Var (Short «b»)]; Lit (IntLit 1)])
                                         (Let (SOME « v7») (Con (SOME (Short «SocketError»)) [])
                                            (Raise (Var (Short « v7»))))))))))))))))] «interface_query» -/
def SocketIO_interface_query_v : v :=
  Recclosure (merge_env SocketIOProg_env_16 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))) [((mlit "interface_query"), (mlit "ffi"), ast.Fun (mlit "sock") (ast.Fun (mlit "name") (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_buff")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.Var (Long (mlit "Char") (Short (mlit "chr"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "str"))), ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_sock")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "^")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit "name"))]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "^")), ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit " v3"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "ffi")), ast.Var (Short (mlit " v4"))], ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.Var (Short (mlit "status")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v6")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v5"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v6"))) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "w82n")), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v7")) (ast.Con (some (Short (mlit "SocketError"))) []) (ast.Raise (ast.Var (Short (mlit " v7")))))))))))))))))] (mlit "interface_query")
/- HOL4: SocketIOProg_env_17 = write «interface_query» SocketIO_interface_query_v SocketIOProg_env_16 -/
def SocketIOProg_env_17 : sem_env v :=
  write (mlit "interface_query") SocketIO_interface_query_v SocketIOProg_env_16
/- HOL4: SocketIO_set_kernel_buffer_v =
  Recclosure
    (merge_env SocketIOProg_env_17
       (merge_env SocketIOProg_env_11
          (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))
    [(«set_kernel_buffer»,«sock»,
      Fun «size»
        (Fun «which»
           (Let (SOME «b») (App Opapp [Var (Short «get_buff»); Var (Short «sock»)])
              (Let (SOME « v3») (App Opapp [Var (Long «Char» (Short «chr»)); Var (Short «which»)])
                 (Let (SOME « v4») (App Opapp [Var (Long «String» (Short «str»)); Var (Short « v3»)])
                    (Let (SOME « v1») (App Opapp [Var (Short «int_string8»); Var (Short «size»)])
                       (Let (SOME « v0») (App Opapp [Var (Short «get_sock»); Var (Short «sock»)])
                          (Let (SOME « v2»)
                             (App Opapp [App Opapp [Var (Short «^»); Var (Short « v0»)]; Var (Short « v1»)])
                             (Let (SOME «c»)
                                (App Opapp [App Opapp [Var (Short «^»); Var (Short « v2»)]; Var (Short « v4»)])
                                (Let NONE (App (FFI «set_socket_buffer_size») [Var (Short «c»); Var (Short «b»)])
                                   (Let (SOME « v5») (App Opapp [Var (Short «status»); Var (Short «b»)])
                                      (Let (SOME « v6»)
                                         (App Opapp [App Opapp [Var (Short «=»); Var (Short « v5»)]; Lit (IntLit 0)])
                                         (If (Var (Short « v6»))
                                            (App Opapp [App Opapp [Var (Short «w82n»); Var (Short «b»)]; Lit (IntLit 1)])
                                            (Let (SOME « v7») (Con (SOME (Short «SocketError»)) [])
                                               (Raise (Var (Short « v7»)))))))))))))))))] «set_kernel_buffer» -/
def SocketIO_set_kernel_buffer_v : v :=
  Recclosure (merge_env SocketIOProg_env_17 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))) [((mlit "set_kernel_buffer"), (mlit "sock"), ast.Fun (mlit "size") (ast.Fun (mlit "which") (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_buff")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.Var (Long (mlit "Char") (Short (mlit "chr"))), ast.Var (Short (mlit "which"))]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "str"))), ast.Var (Short (mlit " v3"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "int_string8")), ast.Var (Short (mlit "size"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_sock")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "^")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit "c")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "^")), ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit " v4"))]) (ast.Let none (ast.App (ast.FFI (mlit "set_socket_buffer_size")) [ast.Var (Short (mlit "c")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.Var (Short (mlit "status")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v6")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v5"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v6"))) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "w82n")), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v7")) (ast.Con (some (Short (mlit "SocketError"))) []) (ast.Raise (ast.Var (Short (mlit " v7"))))))))))))))))))] (mlit "set_kernel_buffer")
/- HOL4: SocketIOProg_env_18 = write «set_kernel_buffer» SocketIO_set_kernel_buffer_v SocketIOProg_env_17 -/
def SocketIOProg_env_18 : sem_env v :=
  write (mlit "set_kernel_buffer") SocketIO_set_kernel_buffer_v SocketIOProg_env_17
/- HOL4: SocketIO_listenSetBufferSize_v =
  Recclosure
    (merge_env empty_env
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«listenSetBufferSize»,«path»,
      Fun «bsize»
        (Let (SOME «b») (App Opapp [Var (Short «new_buffer»); Var (Short «bsize»)])
           (Let (SOME « v0») (App Opapp [Var (Long «Char» (Short «chr»)); Lit (IntLit 0)])
              (Let (SOME « v1») (App Opapp [Var (Long «String» (Short «str»)); Var (Short « v0»)])
                 (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «^»); Var (Short «path»)]; Var (Short « v1»)])
                    (Let NONE (App (FFI «unix_socket_listen») [Var (Short « v2»); Var (Short «b»)])
                       (Let (SOME « v3») (App Opapp [Var (Short «status»); Var (Short «b»)])
                          (Let (SOME « v4») (App Opapp [App Opapp [Var (Short «=»); Var (Short « v3»)]; Lit (IntLit 0)])
                             (If (Var (Short « v4»))
                                (Let (SOME « v5»)
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Long «Word8Array» (Short «substring»)); Var (Short «b»)];
                                          Lit (IntLit 1)]; Lit (IntLit 8)])
                                   (Con (SOME (Short «Socket»)) [Var (Short « v5»); Var (Short «b»)]))
                                (Let (SOME « v6») (Con (SOME (Short «SocketError»)) []) (Raise (Var (Short « v6»)))))))))))))]
    «listenSetBufferSize» -/
def SocketIO_listenSetBufferSize_v : v :=
  Recclosure (merge_env empty_env (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "listenSetBufferSize"), (mlit "path"), ast.Fun (mlit "bsize") (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.Var (Short (mlit "new_buffer")), ast.Var (Short (mlit "bsize"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "Char") (Short (mlit "chr"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "str"))), ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "^")), ast.Var (Short (mlit "path"))], ast.Var (Short (mlit " v1"))]) (ast.Let none (ast.App (ast.FFI (mlit "unix_socket_listen")) [ast.Var (Short (mlit " v2")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "status")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v3"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v4"))) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "substring"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 1)], ast.Lit (ast.IntLit 8)]) (ast.Con (some (Short (mlit "Socket"))) [ast.Var (Short (mlit " v5")), ast.Var (Short (mlit "b"))])) (ast.Let (some (mlit " v6")) (ast.Con (some (Short (mlit "SocketError"))) []) (ast.Raise (ast.Var (Short (mlit " v6"))))))))))))))] (mlit "listenSetBufferSize")
/- HOL4: SocketIOProg_env_19 = write «listenSetBufferSize» SocketIO_listenSetBufferSize_v empty_env -/
def SocketIOProg_env_19 : sem_env v :=
  write (mlit "listenSetBufferSize") SocketIO_listenSetBufferSize_v empty_env
/- HOL4: SocketIO_listen_v =
  Recclosure
    (merge_env SocketIOProg_env_19
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«listen»,«path»,App Opapp [App Opapp [Var (Short «listenSetBufferSize»); Var (Short «path»)]; Lit (IntLit 65535)])]
    «listen» -/
def SocketIO_listen_v : v :=
  Recclosure (merge_env SocketIOProg_env_19 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "listen"), (mlit "path"), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "listenSetBufferSize")), ast.Var (Short (mlit "path"))], ast.Lit (ast.IntLit 65535)])] (mlit "listen")
/- HOL4: SocketIOProg_env_20 = write «listen» SocketIO_listen_v SocketIOProg_env_19 -/
def SocketIOProg_env_20 : sem_env v :=
  write (mlit "listen") SocketIO_listen_v SocketIOProg_env_19
/- HOL4: SocketIO_accept_v =
  Recclosure
    (merge_env SocketIOProg_env_20
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«accept»,«sock»,
      Let (SOME «b») (App Opapp [Var (Short «get_buff»); Var (Short «sock»)])
        (Let (SOME « v0») (App Opapp [Var (Short «get_sock»); Var (Short «sock»)])
           (Let NONE (App (FFI «unix_socket_accept») [Var (Short « v0»); Var (Short «b»)])
              (Let (SOME « v1») (App Opapp [Var (Short «status»); Var (Short «b»)])
                 (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «=»); Var (Short « v1»)]; Lit (IntLit 0)])
                    (If (Var (Short « v2»))
                       (Let (SOME « v4») (App Opapp [Var (Short «get_cap»); Var (Short «sock»)])
                          (Let (SOME « v5») (App Opapp [Var (Short «new_buffer»); Var (Short « v4»)])
                             (Let (SOME « v3»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Long «Word8Array» (Short «substring»)); Var (Short «b»)];
                                       Lit (IntLit 1)]; Lit (IntLit 8)])
                                (Con (SOME (Short «Socket»)) [Var (Short « v3»); Var (Short « v5»)]))))
                       (Let (SOME « v6») (Con (SOME (Short «SocketError»)) []) (Raise (Var (Short « v6»))))))))))]
    «accept» -/
def SocketIO_accept_v : v :=
  Recclosure (merge_env SocketIOProg_env_20 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "accept"), (mlit "sock"), ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_buff")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_sock")), ast.Var (Short (mlit "sock"))]) (ast.Let none (ast.App (ast.FFI (mlit "unix_socket_accept")) [ast.Var (Short (mlit " v0")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "status")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v1"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_cap")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.Var (Short (mlit "new_buffer")), ast.Var (Short (mlit " v4"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "substring"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 1)], ast.Lit (ast.IntLit 8)]) (ast.Con (some (Short (mlit "Socket"))) [ast.Var (Short (mlit " v3")), ast.Var (Short (mlit " v5"))])))) (ast.Let (some (mlit " v6")) (ast.Con (some (Short (mlit "SocketError"))) []) (ast.Raise (ast.Var (Short (mlit " v6")))))))))))] (mlit "accept")
/- HOL4: SocketIOProg_env_21 = write «accept» SocketIO_accept_v SocketIOProg_env_20 -/
def SocketIOProg_env_21 : sem_env v :=
  write (mlit "accept") SocketIO_accept_v SocketIOProg_env_20
/- HOL4: SocketIO_recv_v =
  Recclosure
    (merge_env SocketIOProg_env_21
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«recv»,«sock»,
      Fun «n»
        (Let (SOME «b») (App Opapp [Var (Short «get_buff»); Var (Short «sock»)])
           (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «<=»); Var (Short «n»)]; Lit (IntLit 0)])
              (Let (SOME « v4»)
                 (Log Orelse (Var (Short « v0»))
                    (Let (SOME « v3») (App Opapp [Var (Short «get_cap»); Var (Short «sock»)])
                       (App Opapp [App Opapp [Var (Short «<»); Var (Short « v3»)]; Var (Short «n»)])))
                 (If (Var (Short « v4»))
                    (Let (SOME « v5») (Con (SOME (Short «IllegalArgument»)) []) (Raise (Var (Short « v5»))))
                    (Let NONE
                       (App Opapp
                          [App Opapp
                             [App Opapp [Var (Long «Marshalling» (Short «n2w2»)); Var (Short «n»)]; Var (Short «b»)];
                           Lit (IntLit 0)])
                       (Let (SOME « v6») (App Opapp [Var (Short «get_sock»); Var (Short «sock»)])
                          (Let NONE (App (FFI «unix_socket_read») [Var (Short « v6»); Var (Short «b»)])
                             (Let (SOME «s») (App Opapp [Var (Short «status»); Var (Short «b»)])
                                (Let (SOME « v7»)
                                   (App Opapp [App Opapp [Var (Short «=»); Var (Short «s»)]; Lit (IntLit 0)])
                                   (If (Var (Short « v7»))
                                      (Let (SOME « v8»)
                                         (App Opapp
                                            [App Opapp [Var (Long «Marshalling» (Short «w22n»)); Var (Short «b»)];
                                             Lit (IntLit 1)])
                                         (App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Long «Word8Array» (Short «substring»)); Var (Short «b»)];
                                                Lit (IntLit 4)]; Var (Short « v8»)]))
                                      (Let (SOME « v9»)
                                         (App Opapp [App Opapp [Var (Short «=»); Var (Short «s»)]; Lit (IntLit 2)])
                                         (If (Var (Short « v9»)) (Lit (StrLit «»))
                                            (Let (SOME « v10») (Con (SOME (Short «SocketError»)) [])
                                               (Raise (Var (Short « v10»)))))))))))))))))] «recv» -/
def SocketIO_recv_v : v :=
  Recclosure (merge_env SocketIOProg_env_21 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "recv"), (mlit "sock"), ast.Fun (mlit "n") (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_buff")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<=")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v4")) (ast.Log ast.Orelse (ast.Var (Short (mlit " v0"))) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_cap")), ast.Var (Short (mlit "sock"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<")), ast.Var (Short (mlit " v3"))], ast.Var (Short (mlit "n"))]))) (ast.If (ast.Var (Short (mlit " v4"))) (ast.Let (some (mlit " v5")) (ast.Con (some (Short (mlit "IllegalArgument"))) []) (ast.Raise (ast.Var (Short (mlit " v5"))))) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "n2w2"))), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v6")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_sock")), ast.Var (Short (mlit "sock"))]) (ast.Let none (ast.App (ast.FFI (mlit "unix_socket_read")) [ast.Var (Short (mlit " v6")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit "s")) (ast.App ast.Opapp [ast.Var (Short (mlit "status")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v7")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "s"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v7"))) (ast.Let (some (mlit " v8")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "w22n"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "substring"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 4)], ast.Var (Short (mlit " v8"))])) (ast.Let (some (mlit " v9")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "s"))], ast.Lit (ast.IntLit 2)]) (ast.If (ast.Var (Short (mlit " v9"))) (ast.Lit (ast.StrLit (mlit ""))) (ast.Let (some (mlit " v10")) (ast.Con (some (Short (mlit "SocketError"))) []) (ast.Raise (ast.Var (Short (mlit " v10"))))))))))))))))))] (mlit "recv")
/- HOL4: SocketIOProg_env_22 = write «recv» SocketIO_recv_v SocketIOProg_env_21 -/
def SocketIOProg_env_22 : sem_env v :=
  write (mlit "recv") SocketIO_recv_v SocketIOProg_env_21
/- HOL4: SocketIO_send_v =
  Recclosure
    (merge_env SocketIOProg_env_22
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«send»,«sock»,
      Fun «s»
        (Let (SOME « v0») (App Opapp [Var (Long «String» (Short «size»)); Var (Short «s»)])
           (App Opapp
              [App Opapp
                 [App Opapp [App Opapp [Var (Short «send_aux»); Var (Short «sock»)]; Var (Short «s»)]; Lit (IntLit 0)];
               Var (Short « v0»)])))] «send» -/
def SocketIO_send_v : v :=
  Recclosure (merge_env SocketIOProg_env_22 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "send"), (mlit "sock"), ast.Fun (mlit "s") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "size"))), ast.Var (Short (mlit "s"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "send_aux")), ast.Var (Short (mlit "sock"))], ast.Var (Short (mlit "s"))], ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit " v0"))])))] (mlit "send")
/- HOL4: SocketIOProg_env_23 = write «send» SocketIO_send_v SocketIOProg_env_22 -/
def SocketIOProg_env_23 : sem_env v :=
  write (mlit "send") SocketIO_send_v SocketIOProg_env_22
/- HOL4: SocketIO_close_v =
  Recclosure
    (merge_env SocketIOProg_env_23
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«close»,«sock»,
      Let (SOME «b») (App Opapp [Var (Short «get_buff»); Var (Short «sock»)])
        (Let (SOME « v0») (App Opapp [Var (Short «get_sock»); Var (Short «sock»)])
           (Let NONE (App (FFI «raw_socket_close») [Var (Short « v0»); Var (Short «b»)])
              (Let (SOME « v1») (App Opapp [Var (Short «status»); Var (Short «b»)])
                 (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «=»); Var (Short « v1»)]; Lit (IntLit 0)])
                    (If (Var (Short « v2»)) (Con NONE [])
                       (Let (SOME « v3») (Con (SOME (Short «SocketError»)) []) (Raise (Var (Short « v3»))))))))))]
    «close» -/
def SocketIO_close_v : v :=
  Recclosure (merge_env SocketIOProg_env_23 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "close"), (mlit "sock"), ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_buff")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_sock")), ast.Var (Short (mlit "sock"))]) (ast.Let none (ast.App (ast.FFI (mlit "raw_socket_close")) [ast.Var (Short (mlit " v0")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "status")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v1"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Con none []) (ast.Let (some (mlit " v3")) (ast.Con (some (Short (mlit "SocketError"))) []) (ast.Raise (ast.Var (Short (mlit " v3")))))))))))] (mlit "close")
/- HOL4: SocketIOProg_env_24 = write «close» SocketIO_close_v SocketIOProg_env_23 -/
def SocketIOProg_env_24 : sem_env v :=
  write (mlit "close") SocketIO_close_v SocketIOProg_env_23
/- HOL4: SocketIO_rawSocketSetBufferSize_v =
  Recclosure
    (merge_env SocketIOProg_env_24
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«rawSocketSetBufferSize»,«bsize»,
      Let (SOME «b») (App Opapp [Var (Short «new_buffer»); Var (Short «bsize»)])
        (Let NONE (App (FFI «raw_socket_create») [Lit (StrLit «»); Var (Short «b»)])
           (Let (SOME « v0») (App Opapp [Var (Short «status»); Var (Short «b»)])
              (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «=»); Var (Short « v0»)]; Lit (IntLit 0)])
                 (If (Var (Short « v1»))
                    (Let (SOME « v2»)
                       (App Opapp
                          [App Opapp
                             [App Opapp [Var (Long «Word8Array» (Short «substring»)); Var (Short «b»)]; Lit (IntLit 1)];
                           Lit (IntLit 8)]) (Con (SOME (Short «Socket»)) [Var (Short « v2»); Var (Short «b»)]))
                    (Let (SOME « v3») (Con (SOME (Short «SocketError»)) []) (Raise (Var (Short « v3»)))))))))]
    «rawSocketSetBufferSize» -/
def SocketIO_rawSocketSetBufferSize_v : v :=
  Recclosure (merge_env SocketIOProg_env_24 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "rawSocketSetBufferSize"), (mlit "bsize"), ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.Var (Short (mlit "new_buffer")), ast.Var (Short (mlit "bsize"))]) (ast.Let none (ast.App (ast.FFI (mlit "raw_socket_create")) [ast.Lit (ast.StrLit (mlit "")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "status")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v1"))) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "substring"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 1)], ast.Lit (ast.IntLit 8)]) (ast.Con (some (Short (mlit "Socket"))) [ast.Var (Short (mlit " v2")), ast.Var (Short (mlit "b"))])) (ast.Let (some (mlit " v3")) (ast.Con (some (Short (mlit "SocketError"))) []) (ast.Raise (ast.Var (Short (mlit " v3"))))))))))] (mlit "rawSocketSetBufferSize")
/- HOL4: SocketIOProg_env_25 = write «rawSocketSetBufferSize» SocketIO_rawSocketSetBufferSize_v SocketIOProg_env_24 -/
def SocketIOProg_env_25 : sem_env v :=
  write (mlit "rawSocketSetBufferSize") SocketIO_rawSocketSetBufferSize_v SocketIOProg_env_24
/- HOL4: SocketIO_rawSocket_v =
  Recclosure
    (merge_env SocketIOProg_env_25
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«rawSocket»,«»,
      Mat (Var (Short «»)) [(Pcon NONE [],App Opapp [Var (Short «rawSocketSetBufferSize»); Lit (IntLit 65535)])])]
    «rawSocket» -/
def SocketIO_rawSocket_v : v :=
  Recclosure (merge_env SocketIOProg_env_25 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "rawSocket"), (mlit ""), ast.Mat (ast.Var (Short (mlit ""))) [(ast.Pcon none [], ast.App ast.Opapp [ast.Var (Short (mlit "rawSocketSetBufferSize")), ast.Lit (ast.IntLit 65535)])])] (mlit "rawSocket")
/- HOL4: SocketIOProg_env_26 = write «rawSocket» SocketIO_rawSocket_v SocketIOProg_env_25 -/
def SocketIOProg_env_26 : sem_env v :=
  write (mlit "rawSocket") SocketIO_rawSocket_v SocketIOProg_env_25
/- HOL4: SocketIO_ifIndex_v =
  Recclosure
    (merge_env SocketIOProg_env_26
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«ifIndex»,«sock»,
      Fun «name»
        (Let (SOME « v1»)
           (Fun «c»
              (Let (SOME « v0») (Fun «b» (App (FFI «get_interface_index») [Var (Short «c»); Var (Short «b»)]))
                 (Var (Short « v0»))))
           (App Opapp
              [App Opapp [App Opapp [Var (Short «interface_query»); Var (Short « v1»)]; Var (Short «sock»)];
               Var (Short «name»)])))] «ifIndex» -/
def SocketIO_ifIndex_v : v :=
  Recclosure (merge_env SocketIOProg_env_26 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "ifIndex"), (mlit "sock"), ast.Fun (mlit "name") (ast.Let (some (mlit " v1")) (ast.Fun (mlit "c") (ast.Let (some (mlit " v0")) (ast.Fun (mlit "b") (ast.App (ast.FFI (mlit "get_interface_index")) [ast.Var (Short (mlit "c")), ast.Var (Short (mlit "b"))])) (ast.Var (Short (mlit " v0"))))) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "interface_query")), ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit "sock"))], ast.Var (Short (mlit "name"))])))] (mlit "ifIndex")
/- HOL4: SocketIOProg_env_27 = write «ifIndex» SocketIO_ifIndex_v SocketIOProg_env_26 -/
def SocketIOProg_env_27 : sem_env v :=
  write (mlit "ifIndex") SocketIO_ifIndex_v SocketIOProg_env_26
/- HOL4: SocketIO_ifMtu_v =
  Recclosure
    (merge_env SocketIOProg_env_27
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«ifMtu»,«sock»,
      Fun «name»
        (Let (SOME « v1»)
           (Fun «c»
              (Let (SOME « v0») (Fun «b» (App (FFI «get_interface_mtu») [Var (Short «c»); Var (Short «b»)]))
                 (Var (Short « v0»))))
           (App Opapp
              [App Opapp [App Opapp [Var (Short «interface_query»); Var (Short « v1»)]; Var (Short «sock»)];
               Var (Short «name»)])))] «ifMtu» -/
def SocketIO_ifMtu_v : v :=
  Recclosure (merge_env SocketIOProg_env_27 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "ifMtu"), (mlit "sock"), ast.Fun (mlit "name") (ast.Let (some (mlit " v1")) (ast.Fun (mlit "c") (ast.Let (some (mlit " v0")) (ast.Fun (mlit "b") (ast.App (ast.FFI (mlit "get_interface_mtu")) [ast.Var (Short (mlit "c")), ast.Var (Short (mlit "b"))])) (ast.Var (Short (mlit " v0"))))) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "interface_query")), ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit "sock"))], ast.Var (Short (mlit "name"))])))] (mlit "ifMtu")
/- HOL4: SocketIOProg_env_28 = write «ifMtu» SocketIO_ifMtu_v SocketIOProg_env_27 -/
def SocketIOProg_env_28 : sem_env v :=
  write (mlit "ifMtu") SocketIO_ifMtu_v SocketIOProg_env_27
/- HOL4: SocketIO_rawBind_v =
  Recclosure
    (merge_env SocketIOProg_env_28
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«rawBind»,«sock»,
      Fun «index»
        (Let (SOME «b») (App Opapp [Var (Short «get_buff»); Var (Short «sock»)])
           (Let (SOME « v1») (App Opapp [Var (Short «int_string8»); Var (Short «index»)])
              (Let (SOME « v0») (App Opapp [Var (Short «get_sock»); Var (Short «sock»)])
                 (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «^»); Var (Short « v0»)]; Var (Short « v1»)])
                    (Let NONE (App (FFI «raw_socket_bind») [Var (Short « v2»); Var (Short «b»)])
                       (Let (SOME « v3») (App Opapp [Var (Short «status»); Var (Short «b»)])
                          (Let (SOME « v4») (App Opapp [App Opapp [Var (Short «=»); Var (Short « v3»)]; Lit (IntLit 0)])
                             (If (Var (Short « v4»)) (Con NONE [])
                                (Let (SOME « v5») (Con (SOME (Short «SocketError»)) []) (Raise (Var (Short « v5»)))))))))))))]
    «rawBind» -/
def SocketIO_rawBind_v : v :=
  Recclosure (merge_env SocketIOProg_env_28 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "rawBind"), (mlit "sock"), ast.Fun (mlit "index") (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_buff")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "int_string8")), ast.Var (Short (mlit "index"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_sock")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "^")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.Let none (ast.App (ast.FFI (mlit "raw_socket_bind")) [ast.Var (Short (mlit " v2")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "status")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v3"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v4"))) (ast.Con none []) (ast.Let (some (mlit " v5")) (ast.Con (some (Short (mlit "SocketError"))) []) (ast.Raise (ast.Var (Short (mlit " v5"))))))))))))))] (mlit "rawBind")
/- HOL4: SocketIOProg_env_29 = write «rawBind» SocketIO_rawBind_v SocketIOProg_env_28 -/
def SocketIOProg_env_29 : sem_env v :=
  write (mlit "rawBind") SocketIO_rawBind_v SocketIOProg_env_28
/- HOL4: SocketIO_rawRecv_v =
  Recclosure
    (merge_env SocketIOProg_env_29
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«rawRecv»,«sock»,
      Fun «n»
        (Let (SOME «b») (App Opapp [Var (Short «get_buff»); Var (Short «sock»)])
           (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «<=»); Var (Short «n»)]; Lit (IntLit 0)])
              (Let (SOME « v4»)
                 (Log Orelse (Var (Short « v0»))
                    (Let (SOME « v3») (App Opapp [Var (Short «get_cap»); Var (Short «sock»)])
                       (App Opapp [App Opapp [Var (Short «<»); Var (Short « v3»)]; Var (Short «n»)])))
                 (If (Var (Short « v4»))
                    (Let (SOME « v5») (Con (SOME (Short «IllegalArgument»)) []) (Raise (Var (Short « v5»))))
                    (Let NONE
                       (App Opapp
                          [App Opapp
                             [App Opapp [Var (Long «Marshalling» (Short «n2w2»)); Var (Short «n»)]; Var (Short «b»)];
                           Lit (IntLit 0)])
                       (Let (SOME « v6») (App Opapp [Var (Short «get_sock»); Var (Short «sock»)])
                          (Let NONE (App (FFI «raw_socket_recv») [Var (Short « v6»); Var (Short «b»)])
                             (Let (SOME «s») (App Opapp [Var (Short «status»); Var (Short «b»)])
                                (Let (SOME « v7»)
                                   (App Opapp [App Opapp [Var (Short «=»); Var (Short «s»)]; Lit (IntLit 0)])
                                   (If (Var (Short « v7»))
                                      (Let (SOME « v8»)
                                         (App Opapp
                                            [App Opapp [Var (Long «Marshalling» (Short «w22n»)); Var (Short «b»)];
                                             Lit (IntLit 1)])
                                         (Let (SOME « v9»)
                                            (App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Long «Word8Array» (Short «substring»)); Var (Short «b»)];
                                                   Lit (IntLit 4)]; Var (Short « v8»)])
                                            (Con (SOME (Short «Some»)) [Var (Short « v9»)])))
                                      (Let (SOME « v10»)
                                         (App Opapp [App Opapp [Var (Short «=»); Var (Short «s»)]; Lit (IntLit 2)])
                                         (If (Var (Short « v10»)) (Con (SOME (Short «None»)) [])
                                            (Let (SOME « v11») (Con (SOME (Short «SocketError»)) [])
                                               (Raise (Var (Short « v11»)))))))))))))))))] «rawRecv» -/
def SocketIO_rawRecv_v : v :=
  Recclosure (merge_env SocketIOProg_env_29 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "rawRecv"), (mlit "sock"), ast.Fun (mlit "n") (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_buff")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<=")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v4")) (ast.Log ast.Orelse (ast.Var (Short (mlit " v0"))) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_cap")), ast.Var (Short (mlit "sock"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<")), ast.Var (Short (mlit " v3"))], ast.Var (Short (mlit "n"))]))) (ast.If (ast.Var (Short (mlit " v4"))) (ast.Let (some (mlit " v5")) (ast.Con (some (Short (mlit "IllegalArgument"))) []) (ast.Raise (ast.Var (Short (mlit " v5"))))) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "n2w2"))), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v6")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_sock")), ast.Var (Short (mlit "sock"))]) (ast.Let none (ast.App (ast.FFI (mlit "raw_socket_recv")) [ast.Var (Short (mlit " v6")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit "s")) (ast.App ast.Opapp [ast.Var (Short (mlit "status")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v7")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "s"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v7"))) (ast.Let (some (mlit " v8")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "w22n"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v9")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "substring"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 4)], ast.Var (Short (mlit " v8"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit " v9"))]))) (ast.Let (some (mlit " v10")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "s"))], ast.Lit (ast.IntLit 2)]) (ast.If (ast.Var (Short (mlit " v10"))) (ast.Con (some (Short (mlit "None"))) []) (ast.Let (some (mlit " v11")) (ast.Con (some (Short (mlit "SocketError"))) []) (ast.Raise (ast.Var (Short (mlit " v11"))))))))))))))))))] (mlit "rawRecv")
/- HOL4: SocketIOProg_env_30 = write «rawRecv» SocketIO_rawRecv_v SocketIOProg_env_29 -/
def SocketIOProg_env_30 : sem_env v :=
  write (mlit "rawRecv") SocketIO_rawRecv_v SocketIOProg_env_29
/- HOL4: SocketIO_rawSend_v =
  Recclosure
    (merge_env SocketIOProg_env_30
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«rawSend»,«sock»,
      Fun «frame»
        (Let (SOME «n») (App Opapp [App Opapp [Var (Short «load_frame»); Var (Short «sock»)]; Var (Short «frame»)])
           (Let (SOME «b») (App Opapp [Var (Short «get_buff»); Var (Short «sock»)])
              (Let (SOME « v0») (App Opapp [Var (Short «get_sock»); Var (Short «sock»)])
                 (Let NONE (App (FFI «raw_socket_send») [Var (Short « v0»); Var (Short «b»)])
                    (Let (SOME « v1») (App Opapp [Var (Short «status»); Var (Short «b»)])
                       (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «=»); Var (Short « v1»)]; Lit (IntLit 0)])
                          (Let (SOME « v6»)
                             (Log Andalso (Var (Short « v2»))
                                (Let (SOME « v5»)
                                   (App Opapp
                                      [App Opapp [Var (Long «Marshalling» (Short «w22n»)); Var (Short «b»)];
                                       Lit (IntLit 1)])
                                   (App Opapp [App Opapp [Var (Short «=»); Var (Short « v5»)]; Var (Short «n»)])))
                             (If (Var (Short « v6»)) (Con NONE [])
                                (Let (SOME « v7») (Con (SOME (Short «SocketError»)) []) (Raise (Var (Short « v7»)))))))))))))]
    «rawSend» -/
def SocketIO_rawSend_v : v :=
  Recclosure (merge_env SocketIOProg_env_30 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "rawSend"), (mlit "sock"), ast.Fun (mlit "frame") (ast.Let (some (mlit "n")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "load_frame")), ast.Var (Short (mlit "sock"))], ast.Var (Short (mlit "frame"))]) (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_buff")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_sock")), ast.Var (Short (mlit "sock"))]) (ast.Let none (ast.App (ast.FFI (mlit "raw_socket_send")) [ast.Var (Short (mlit " v0")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "status")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v1"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v6")) (ast.Log ast.Andalso (ast.Var (Short (mlit " v2"))) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "w22n"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v5"))], ast.Var (Short (mlit "n"))]))) (ast.If (ast.Var (Short (mlit " v6"))) (ast.Con none []) (ast.Let (some (mlit " v7")) (ast.Con (some (Short (mlit "SocketError"))) []) (ast.Raise (ast.Var (Short (mlit " v7"))))))))))))))] (mlit "rawSend")
/- HOL4: SocketIOProg_env_31 = write «rawSend» SocketIO_rawSend_v SocketIOProg_env_30 -/
def SocketIOProg_env_31 : sem_env v :=
  write (mlit "rawSend") SocketIO_rawSend_v SocketIOProg_env_30
/- HOL4: SocketIO_rawSendTo_v =
  Recclosure
    (merge_env SocketIOProg_env_31
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«rawSendTo»,«sock»,
      Fun «index»
        (Fun «frame»
           (Let (SOME «n») (App Opapp [App Opapp [Var (Short «load_frame»); Var (Short «sock»)]; Var (Short «frame»)])
              (Let (SOME «b») (App Opapp [Var (Short «get_buff»); Var (Short «sock»)])
                 (Let (SOME « v1») (App Opapp [Var (Short «int_string8»); Var (Short «index»)])
                    (Let (SOME « v0») (App Opapp [Var (Short «get_sock»); Var (Short «sock»)])
                       (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «^»); Var (Short « v0»)]; Var (Short « v1»)])
                          (Let NONE (App (FFI «raw_socket_sendto») [Var (Short « v2»); Var (Short «b»)])
                             (Let (SOME « v3») (App Opapp [Var (Short «status»); Var (Short «b»)])
                                (Let (SOME « v4»)
                                   (App Opapp [App Opapp [Var (Short «=»); Var (Short « v3»)]; Lit (IntLit 0)])
                                   (Let (SOME « v8»)
                                      (Log Andalso (Var (Short « v4»))
                                         (Let (SOME « v7»)
                                            (App Opapp
                                               [App Opapp [Var (Long «Marshalling» (Short «w22n»)); Var (Short «b»)];
                                                Lit (IntLit 1)])
                                            (App Opapp [App Opapp [Var (Short «=»); Var (Short « v7»)]; Var (Short «n»)])))
                                      (If (Var (Short « v8»)) (Con NONE [])
                                         (Let (SOME « v9») (Con (SOME (Short «SocketError»)) [])
                                            (Raise (Var (Short « v9»))))))))))))))))] «rawSendTo» -/
def SocketIO_rawSendTo_v : v :=
  Recclosure (merge_env SocketIOProg_env_31 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "rawSendTo"), (mlit "sock"), ast.Fun (mlit "index") (ast.Fun (mlit "frame") (ast.Let (some (mlit "n")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "load_frame")), ast.Var (Short (mlit "sock"))], ast.Var (Short (mlit "frame"))]) (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_buff")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "int_string8")), ast.Var (Short (mlit "index"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_sock")), ast.Var (Short (mlit "sock"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "^")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.Let none (ast.App (ast.FFI (mlit "raw_socket_sendto")) [ast.Var (Short (mlit " v2")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "status")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v3"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v8")) (ast.Log ast.Andalso (ast.Var (Short (mlit " v4"))) (ast.Let (some (mlit " v7")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "w22n"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v7"))], ast.Var (Short (mlit "n"))]))) (ast.If (ast.Var (Short (mlit " v8"))) (ast.Con none []) (ast.Let (some (mlit " v9")) (ast.Con (some (Short (mlit "SocketError"))) []) (ast.Raise (ast.Var (Short (mlit " v9")))))))))))))))))] (mlit "rawSendTo")
/- HOL4: SocketIOProg_env_32 = write «rawSendTo» SocketIO_rawSendTo_v SocketIOProg_env_31 -/
def SocketIOProg_env_32 : sem_env v :=
  write (mlit "rawSendTo") SocketIO_rawSendTo_v SocketIOProg_env_31
/- HOL4: SocketIO_setRecvBufferSize_v =
  Recclosure
    (merge_env SocketIOProg_env_32
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«setRecvBufferSize»,«sock»,
      Fun «size»
        (App Opapp
           [App Opapp [App Opapp [Var (Short «set_kernel_buffer»); Var (Short «sock»)]; Var (Short «size»)];
            Lit (IntLit 0)]))] «setRecvBufferSize» -/
def SocketIO_setRecvBufferSize_v : v :=
  Recclosure (merge_env SocketIOProg_env_32 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "setRecvBufferSize"), (mlit "sock"), ast.Fun (mlit "size") (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "set_kernel_buffer")), ast.Var (Short (mlit "sock"))], ast.Var (Short (mlit "size"))], ast.Lit (ast.IntLit 0)]))] (mlit "setRecvBufferSize")
/- HOL4: SocketIOProg_env_33 = write «setRecvBufferSize» SocketIO_setRecvBufferSize_v SocketIOProg_env_32 -/
def SocketIOProg_env_33 : sem_env v :=
  write (mlit "setRecvBufferSize") SocketIO_setRecvBufferSize_v SocketIOProg_env_32
/- HOL4: SocketIO_setSendBufferSize_v =
  Recclosure
    (merge_env SocketIOProg_env_33
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«setSendBufferSize»,«sock»,
      Fun «size»
        (App Opapp
           [App Opapp [App Opapp [Var (Short «set_kernel_buffer»); Var (Short «sock»)]; Var (Short «size»)];
            Lit (IntLit 1)]))] «setSendBufferSize» -/
def SocketIO_setSendBufferSize_v : v :=
  Recclosure (merge_env SocketIOProg_env_33 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "setSendBufferSize"), (mlit "sock"), ast.Fun (mlit "size") (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "set_kernel_buffer")), ast.Var (Short (mlit "sock"))], ast.Var (Short (mlit "size"))], ast.Lit (ast.IntLit 1)]))] (mlit "setSendBufferSize")
/- HOL4: SocketIOProg_env_34 = write «setSendBufferSize» SocketIO_setSendBufferSize_v SocketIOProg_env_33 -/
def SocketIOProg_env_34 : sem_env v :=
  write (mlit "setSendBufferSize") SocketIO_setSendBufferSize_v SocketIOProg_env_33
/- HOL4: SocketIOProg_env_35 = write «pollIn» (Litv (IntLit 1)) SocketIOProg_env_34 -/
def SocketIOProg_env_35 : sem_env v :=
  write (mlit "pollIn") (Litv (ast.IntLit 1)) SocketIOProg_env_34
/- HOL4: SocketIOProg_env_36 = write «pollOut» (Litv (IntLit 4)) SocketIOProg_env_35 -/
def SocketIOProg_env_36 : sem_env v :=
  write (mlit "pollOut") (Litv (ast.IntLit 4)) SocketIOProg_env_35
/- HOL4: SocketIOProg_env_37 = write «pollErr» (Litv (IntLit 8)) SocketIOProg_env_36 -/
def SocketIOProg_env_37 : sem_env v :=
  write (mlit "pollErr") (Litv (ast.IntLit 8)) SocketIOProg_env_36
/- HOL4: SocketIOProg_env_38 = write «pollHup» (Litv (IntLit 16)) SocketIOProg_env_37 -/
def SocketIOProg_env_38 : sem_env v :=
  write (mlit "pollHup") (Litv (ast.IntLit 16)) SocketIOProg_env_37
/- HOL4: SocketIOProg_env_39 = write «pollNval» (Litv (IntLit 32)) SocketIOProg_env_38 -/
def SocketIOProg_env_39 : sem_env v :=
  write (mlit "pollNval") (Litv (ast.IntLit 32)) SocketIOProg_env_38
/- HOL4: SocketIO_poll_v =
  Recclosure
    (merge_env SocketIOProg_env_39
       (merge_env SocketIOProg_env_18
          (merge_env SocketIOProg_env_11
             (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env))))))
    [(«poll»,«socks»,
      Fun «timeout»
        (Let (SOME «nfds») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «socks»)])
           (Let (SOME « v2») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
              (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «*»); Lit (IntLit 2)]; Var (Short «nfds»)])
                 (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «+»); Lit (IntLit 8)]; Var (Short « v0»)])
                    (Let (SOME «b»)
                       (App Opapp
                          [App Opapp [Var (Long «Word8Array» (Short «array»)); Var (Short « v1»)]; Var (Short « v2»)])
                       (Let (SOME « v5»)
                          (Fun «»
                             (Mat (Var (Short «»))
                                [(Pcon NONE [Pvar «sock»; Pvar «ev»],
                                  Let (SOME « v4») (App Opapp [Var (Short «int_string2»); Var (Short «ev»)])
                                    (Let (SOME « v3») (App Opapp [Var (Short «get_sock»); Var (Short «sock»)])
                                       (App Opapp [App Opapp [Var (Short «^»); Var (Short « v3»)]; Var (Short « v4»)])))]))
                          (Let (SOME « v6»)
                             (App Opapp
                                [App Opapp [Var (Long «List» (Short «map»)); Var (Short « v5»)]; Var (Short «socks»)])
                             (Let (SOME «c») (App Opapp [Var (Long «String» (Short «concat»)); Var (Short « v6»)])
                                (Let NONE
                                   (App Opapp
                                      [App Opapp [App Opapp [Var (Short «n2w4»); Var (Short «nfds»)]; Var (Short «b»)];
                                       Lit (IntLit 0)])
                                   (Let NONE
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «n2w4»); Var (Short «timeout»)]; Var (Short «b»)];
                                          Lit (IntLit 4)])
                                      (Let NONE (App (FFI «raw_socket_poll») [Var (Short «c»); Var (Short «b»)])
                                         (Let (SOME «s») (App Opapp [Var (Short «status»); Var (Short «b»)])
                                            (Let (SOME « v7»)
                                               (App Opapp [App Opapp [Var (Short «=»); Var (Short «s»)]; Lit (IntLit 0)])
                                               (If (Var (Short « v7»))
                                                  (Let (SOME « v8»)
                                                     (App Opapp
                                                        [App Opapp
                                                           [App Opapp [Var (Short «revents_aux»); Var (Short «b»)];
                                                            Var (Short «nfds»)]; Lit (IntLit 0)])
                                                     (Con (SOME (Short «Some»)) [Var (Short « v8»)]))
                                                  (Let (SOME « v9»)
                                                     (App Opapp
                                                        [App Opapp [Var (Short «=»); Var (Short «s»)]; Lit (IntLit 2)])
                                                     (If (Var (Short « v9»)) (Con (SOME (Short «None»)) [])
                                                        (Let (SOME « v10») (Con (SOME (Short «SocketError»)) [])
                                                           (Raise (Var (Short « v10»)))))))))))))))))))))] «poll» -/
def SocketIO_poll_v : v :=
  Recclosure (merge_env SocketIOProg_env_39 (merge_env SocketIOProg_env_18 (merge_env SocketIOProg_env_11 (merge_env SocketIOProg_env_9 (merge_env empty_env (merge_env SexpProg_env_37 init_env)))))) [((mlit "poll"), (mlit "socks"), ast.Fun (mlit "timeout") (ast.Let (some (mlit "nfds")) (ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "length"))), ast.Var (Short (mlit "socks"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "*")), ast.Lit (ast.IntLit 2)], ast.Var (Short (mlit "nfds"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Lit (ast.IntLit 8)], ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "array"))), ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v5")) (ast.Fun (mlit "") (ast.Mat (ast.Var (Short (mlit ""))) [(ast.Pcon none [ast.Pvar (mlit "sock"), ast.Pvar (mlit "ev")], ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.Var (Short (mlit "int_string2")), ast.Var (Short (mlit "ev"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_sock")), ast.Var (Short (mlit "sock"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "^")), ast.Var (Short (mlit " v3"))], ast.Var (Short (mlit " v4"))])))])) (ast.Let (some (mlit " v6")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "map"))), ast.Var (Short (mlit " v5"))], ast.Var (Short (mlit "socks"))]) (ast.Let (some (mlit "c")) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "concat"))), ast.Var (Short (mlit " v6"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "n2w4")), ast.Var (Short (mlit "nfds"))], ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 0)]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "n2w4")), ast.Var (Short (mlit "timeout"))], ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 4)]) (ast.Let none (ast.App (ast.FFI (mlit "raw_socket_poll")) [ast.Var (Short (mlit "c")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit "s")) (ast.App ast.Opapp [ast.Var (Short (mlit "status")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v7")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "s"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v7"))) (ast.Let (some (mlit " v8")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "revents_aux")), ast.Var (Short (mlit "b"))], ast.Var (Short (mlit "nfds"))], ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit " v8"))])) (ast.Let (some (mlit " v9")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "s"))], ast.Lit (ast.IntLit 2)]) (ast.If (ast.Var (Short (mlit " v9"))) (ast.Con (some (Short (mlit "None"))) []) (ast.Let (some (mlit " v10")) (ast.Con (some (Short (mlit "SocketError"))) []) (ast.Raise (ast.Var (Short (mlit " v10"))))))))))))))))))))))] (mlit "poll")
/- HOL4: SocketIOProg_env_40 = write «poll» SocketIO_poll_v SocketIOProg_env_39 -/
def SocketIOProg_env_40 : sem_env v :=
  write (mlit "poll") SocketIO_poll_v SocketIOProg_env_39
/- HOL4: SocketIOProg_env_41 = merge_env SocketIOProg_env_40 SocketIOProg_env_11 -/
def SocketIOProg_env_41 : sem_env v :=
  merge_env SocketIOProg_env_40 SocketIOProg_env_11
/- HOL4: SocketIOProg_env_42 = merge_env SocketIOProg_env_41 empty_env -/
def SocketIOProg_env_42 : sem_env v :=
  merge_env SocketIOProg_env_41 empty_env
/- HOL4: SocketIOProg_env_43 = write_mod «SocketIO» SocketIOProg_env_42 SexpProg_env_37 -/
def SocketIOProg_env_43 : sem_env v :=
  write_mod (mlit "SocketIO") SocketIOProg_env_42 SexpProg_env_37
/- HOL4: ∀ffi po.
    SocketIOProg_st (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 21; next_exn_stamp := 9; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def SocketIOProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 21, next_exn_stamp := 9, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    SocketIOProg_st_0 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 21; next_exn_stamp := 10; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def SocketIOProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 21, next_exn_stamp := 10, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    SocketIOProg_st_1 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 21; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def SocketIOProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 21, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    SocketIOProg_st_2 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 21; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def SocketIOProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 21, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    SocketIOProg_st_3 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 21; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def SocketIOProg_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 21, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    SocketIOProg_st_4 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 21; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def SocketIOProg_st_4 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 21, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    SocketIOProg_st_5 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 21; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def SocketIOProg_st_5 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 21, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    SocketIOProg_st_6 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 21; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def SocketIOProg_st_6 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 21, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

end SocketIOProg

