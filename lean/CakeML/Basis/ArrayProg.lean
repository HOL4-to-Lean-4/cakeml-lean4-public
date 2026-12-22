import CakeML.Basis.Word8ArrayProg

noncomputable section
open Classical
namespace ArrayProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open Word8ArrayProg 
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}


/- HOL4: Array_array_v =
  Closure (merge_env empty_env (merge_env Word8ArrayProg_env_13 init_env)) «x»
    (Fun «y» (App Aalloc [Var (Short «x»); Var (Short «y»)])) -/
def Array_array_v : v :=
  Closure (merge_env empty_env (merge_env Word8ArrayProg_env_13 init_env)) (mlit "x") (ast.Fun (mlit "y") (ast.App Aalloc [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: ArrayProg_env = write «array» Array_array_v empty_env -/
def ArrayProg_env : sem_env v :=
  write (mlit "array") Array_array_v empty_env
/- HOL4: Array_arrayEmpty_v =
  Closure (merge_env ArrayProg_env (merge_env Word8ArrayProg_env_13 init_env)) «x» (App AallocEmpty [Var (Short «x»)]) -/
def Array_arrayEmpty_v : v :=
  Closure (merge_env ArrayProg_env (merge_env Word8ArrayProg_env_13 init_env)) (mlit "x") (ast.App AallocEmpty [ast.Var (Short (mlit "x"))])
/- HOL4: ArrayProg_env_0 = write «arrayEmpty» Array_arrayEmpty_v ArrayProg_env -/
def ArrayProg_env_0 : sem_env v :=
  write (mlit "arrayEmpty") Array_arrayEmpty_v ArrayProg_env
/- HOL4: Array_sub_v =
  Closure (merge_env ArrayProg_env_0 (merge_env Word8ArrayProg_env_13 init_env)) «x»
    (Fun «y» (App Asub [Var (Short «x»); Var (Short «y»)])) -/
def Array_sub_v : v :=
  Closure (merge_env ArrayProg_env_0 (merge_env Word8ArrayProg_env_13 init_env)) (mlit "x") (ast.Fun (mlit "y") (ast.App Asub [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: ArrayProg_env_1 = write «sub» Array_sub_v ArrayProg_env_0 -/
def ArrayProg_env_1 : sem_env v :=
  write (mlit "sub") Array_sub_v ArrayProg_env_0
/- HOL4: Array_length_v =
  Closure (merge_env ArrayProg_env_1 (merge_env Word8ArrayProg_env_13 init_env)) «x» (App Alength [Var (Short «x»)]) -/
def Array_length_v : v :=
  Closure (merge_env ArrayProg_env_1 (merge_env Word8ArrayProg_env_13 init_env)) (mlit "x") (ast.App Alength [ast.Var (Short (mlit "x"))])
/- HOL4: ArrayProg_env_2 = write «length» Array_length_v ArrayProg_env_1 -/
def ArrayProg_env_2 : sem_env v :=
  write (mlit "length") Array_length_v ArrayProg_env_1
/- HOL4: Array_update_v =
  Closure (merge_env ArrayProg_env_2 (merge_env Word8ArrayProg_env_13 init_env)) «x»
    (Fun «y» (Fun «z» (App Aupdate [Var (Short «x»); Var (Short «y»); Var (Short «z»)]))) -/
def Array_update_v : v :=
  Closure (merge_env ArrayProg_env_2 (merge_env Word8ArrayProg_env_13 init_env)) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "z") (ast.App Aupdate [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "z"))])))
/- HOL4: ArrayProg_env_3 = write «update» Array_update_v ArrayProg_env_2 -/
def ArrayProg_env_3 : sem_env v :=
  write (mlit "update") Array_update_v ArrayProg_env_2
/- HOL4: Array_copySlice_v =
  Closure (merge_env ArrayProg_env_3 (merge_env Word8ArrayProg_env_13 init_env)) «src»
    (Fun «srcoff»
       (Fun «len»
          (Fun «dst»
             (Fun «dstoff»
                (App CopyArrArr
                   [Var (Short «src»); Var (Short «srcoff»); Var (Short «len»); Var (Short «dst»); Var (Short «dstoff»)]))))) -/
def Array_copySlice_v : v :=
  Closure (merge_env ArrayProg_env_3 (merge_env Word8ArrayProg_env_13 init_env)) (mlit "src") (ast.Fun (mlit "srcoff") (ast.Fun (mlit "len") (ast.Fun (mlit "dst") (ast.Fun (mlit "dstoff") (ast.App CopyArrArr [ast.Var (Short (mlit "src")), ast.Var (Short (mlit "srcoff")), ast.Var (Short (mlit "len")), ast.Var (Short (mlit "dst")), ast.Var (Short (mlit "dstoff"))])))))
/- HOL4: ArrayProg_env_4 = write «copySlice» Array_copySlice_v ArrayProg_env_3 -/
def ArrayProg_env_4 : sem_env v :=
  write (mlit "copySlice") Array_copySlice_v ArrayProg_env_3
/- HOL4: Array_copyVecSlice_v =
  Closure (merge_env ArrayProg_env_4 (merge_env Word8ArrayProg_env_13 init_env)) «src»
    (Fun «srcoff»
       (Fun «len»
          (Fun «dst»
             (Fun «dstoff»
                (App CopyVecArr
                   [Var (Short «src»); Var (Short «srcoff»); Var (Short «len»); Var (Short «dst»); Var (Short «dstoff»)]))))) -/
def Array_copyVecSlice_v : v :=
  Closure (merge_env ArrayProg_env_4 (merge_env Word8ArrayProg_env_13 init_env)) (mlit "src") (ast.Fun (mlit "srcoff") (ast.Fun (mlit "len") (ast.Fun (mlit "dst") (ast.Fun (mlit "dstoff") (ast.App CopyVecArr [ast.Var (Short (mlit "src")), ast.Var (Short (mlit "srcoff")), ast.Var (Short (mlit "len")), ast.Var (Short (mlit "dst")), ast.Var (Short (mlit "dstoff"))])))))
/- HOL4: ArrayProg_env_5 = write «copyVecSlice» Array_copyVecSlice_v ArrayProg_env_4 -/
def ArrayProg_env_5 : sem_env v :=
  write (mlit "copyVecSlice") Array_copyVecSlice_v ArrayProg_env_4
/- HOL4: Array_subvector_v =
  Closure (merge_env ArrayProg_env_5 (merge_env Word8ArrayProg_env_13 init_env)) «src»
    (Fun «srcoff» (Fun «len» (App CopyArrVec [Var (Short «src»); Var (Short «srcoff»); Var (Short «len»)]))) -/
def Array_subvector_v : v :=
  Closure (merge_env ArrayProg_env_5 (merge_env Word8ArrayProg_env_13 init_env)) (mlit "src") (ast.Fun (mlit "srcoff") (ast.Fun (mlit "len") (ast.App CopyArrVec [ast.Var (Short (mlit "src")), ast.Var (Short (mlit "srcoff")), ast.Var (Short (mlit "len"))])))
/- HOL4: ArrayProg_env_6 = write «subvector» Array_subvector_v ArrayProg_env_5 -/
def ArrayProg_env_6 : sem_env v :=
  write (mlit "subvector") Array_subvector_v ArrayProg_env_5
/- HOL4: Array_fromList_v =
  Recclosure (merge_env ArrayProg_env_6 (merge_env Word8ArrayProg_env_13 init_env))
    [(«fromList»,«l»,
      Letrec
        [(«f»,«arr»,
          Fun «l»
            (Fun «i»
               (Mat (Var (Short «l»))
                  [(Pcon (SOME (Short «[]»)) [],Var (Short «arr»));
                   (Pcon (SOME (Short «::»)) [Pvar «h»; Pvar «t»],
                    Let NONE
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «update»); Var (Short «arr»)]; Var (Short «i»)];
                          Var (Short «h»)])
                      (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «+»); Var (Short «i»)]; Lit (IntLit 1)])
                         (App Opapp
                            [App Opapp [App Opapp [Var (Short «f»); Var (Short «arr»)]; Var (Short «t»)];
                             Var (Short « v0»)])))])))]
        (Mat (Var (Short «l»))
           [(Pcon (SOME (Short «[]»)) [],
             Let (SOME « v1») (Con NONE []) (App Opapp [Var (Short «arrayEmpty»); Var (Short « v1»)]));
            (Pcon (SOME (Short «::»)) [Pvar «h»; Pvar «t»],
             Let (SOME « v2») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «l»)])
               (Let (SOME « v3») (App Opapp [App Opapp [Var (Short «array»); Var (Short « v2»)]; Var (Short «h»)])
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «f»); Var (Short « v3»)]; Var (Short «t»)]; Lit (IntLit 1)])))]))]
    «fromList» -/
def Array_fromList_v : v :=
  Recclosure (merge_env ArrayProg_env_6 (merge_env Word8ArrayProg_env_13 init_env)) [((mlit "fromList"),(mlit "l"), ast.Letrec [((mlit "f"),(mlit "arr"), ast.Fun (mlit "l") (ast.Fun (mlit "i") (ast.Mat (ast.Var (Short (mlit "l"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "arr"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "h"), ast.Pvar (mlit "t")], ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "update")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "i"))], ast.Var (Short (mlit "h"))]) (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "i"))], ast.Lit (ast.IntLit 1)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "t"))], ast.Var (Short (mlit " v0"))])))])))] (ast.Mat (ast.Var (Short (mlit "l"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Let (some (mlit " v1")) (ast.Con none []) (ast.App Opapp [ast.Var (Short (mlit "arrayEmpty")), ast.Var (Short (mlit " v1"))])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "h"), ast.Pvar (mlit "t")], ast.Let (some (mlit " v2")) (ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "length"))), ast.Var (Short (mlit "l"))]) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "array")), ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit "h"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit " v3"))], ast.Var (Short (mlit "t"))], ast.Lit (ast.IntLit 1)])))]))] (mlit "fromList")
/- HOL4: ArrayProg_env_7 = write «fromList» Array_fromList_v ArrayProg_env_6 -/
def ArrayProg_env_7 : sem_env v :=
  write (mlit "fromList") Array_fromList_v ArrayProg_env_6
/- HOL4: Array_tabulate_v =
  Recclosure (merge_env ArrayProg_env_7 (merge_env Word8ArrayProg_env_13 init_env))
    [(«tabulate»,«n»,
      Fun «f»
        (Letrec
           [(«u»,«arr»,
             Fun «x»
               (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «x»)]; Var (Short «n»)])
                  (If (Var (Short « v0»)) (Var (Short «arr»))
                     (Let (SOME « v1») (App Opapp [Var (Short «f»); Var (Short «x»)])
                        (Let NONE
                           (App Opapp
                              [App Opapp [App Opapp [Var (Short «update»); Var (Short «arr»)]; Var (Short «x»)];
                               Var (Short « v1»)])
                           (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «+»); Var (Short «x»)]; Lit (IntLit 1)])
                              (App Opapp [App Opapp [Var (Short «u»); Var (Short «arr»)]; Var (Short « v2»)])))))))]
           (Let (SOME « v3») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Lit (IntLit 0)])
              (If (Var (Short « v3»))
                 (Let (SOME « v4») (Con NONE []) (App Opapp [Var (Short «arrayEmpty»); Var (Short « v4»)]))
                 (Let (SOME « v5») (App Opapp [Var (Short «f»); Lit (IntLit 0)])
                    (Let (SOME « v6») (App Opapp [App Opapp [Var (Short «array»); Var (Short «n»)]; Var (Short « v5»)])
                       (App Opapp [App Opapp [Var (Short «u»); Var (Short « v6»)]; Lit (IntLit 1)])))))))] «tabulate» -/
def Array_tabulate_v : v :=
  Recclosure (merge_env ArrayProg_env_7 (merge_env Word8ArrayProg_env_13 init_env)) [((mlit "tabulate"),(mlit "n"), ast.Fun (mlit "f") (ast.Letrec [((mlit "u"),(mlit "arr"), ast.Fun (mlit "x") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "x"))], ast.Var (Short (mlit "n"))]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Var (Short (mlit "arr"))) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "x"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "update")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "x"))], ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "x"))], ast.Lit (ast.IntLit 1)]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "u")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v2"))])))))))] (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v3"))) (ast.Let (some (mlit " v4")) (ast.Con none []) (ast.App Opapp [ast.Var (Short (mlit "arrayEmpty")), ast.Var (Short (mlit " v4"))])) (ast.Let (some (mlit " v5")) (ast.App Opapp [ast.Var (Short (mlit "f")), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v6")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "array")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit " v5"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "u")), ast.Var (Short (mlit " v6"))], ast.Lit (ast.IntLit 1)])))))))] (mlit "tabulate")
/- HOL4: ArrayProg_env_8 = write «tabulate» Array_tabulate_v ArrayProg_env_7 -/
def ArrayProg_env_8 : sem_env v :=
  write (mlit "tabulate") Array_tabulate_v ArrayProg_env_7
/- HOL4: Array_copy_v =
  Recclosure (merge_env ArrayProg_env_8 (merge_env Word8ArrayProg_env_13 init_env))
    [(«copy»,«src»,
      Fun «dst»
        (Fun «di»
           (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «src»)])
              (App Opapp
                 [App Opapp
                    [App Opapp
                       [App Opapp [App Opapp [Var (Short «copySlice»); Var (Short «src»)]; Lit (IntLit 0)];
                        Var (Short « v0»)]; Var (Short «dst»)]; Var (Short «di»)]))))] «copy» -/
def Array_copy_v : v :=
  Recclosure (merge_env ArrayProg_env_8 (merge_env Word8ArrayProg_env_13 init_env)) [((mlit "copy"),(mlit "src"), ast.Fun (mlit "dst") (ast.Fun (mlit "di") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "src"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "copySlice")), ast.Var (Short (mlit "src"))], ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit "dst"))], ast.Var (Short (mlit "di"))]))))] (mlit "copy")
/- HOL4: ArrayProg_env_9 = write «copy» Array_copy_v ArrayProg_env_8 -/
def ArrayProg_env_9 : sem_env v :=
  write (mlit "copy") Array_copy_v ArrayProg_env_8
/- HOL4: Array_copyVec_v =
  Recclosure (merge_env ArrayProg_env_9 (merge_env Word8ArrayProg_env_13 init_env))
    [(«copyVec»,«src»,
      Fun «dst»
        (Fun «di»
           (Let (SOME « v0») (App Opapp [Var (Long «Vector» (Short «length»)); Var (Short «src»)])
              (App Opapp
                 [App Opapp
                    [App Opapp
                       [App Opapp [App Opapp [Var (Short «copyVecSlice»); Var (Short «src»)]; Lit (IntLit 0)];
                        Var (Short « v0»)]; Var (Short «dst»)]; Var (Short «di»)]))))] «copyVec» -/
def Array_copyVec_v : v :=
  Recclosure (merge_env ArrayProg_env_9 (merge_env Word8ArrayProg_env_13 init_env)) [((mlit "copyVec"),(mlit "src"), ast.Fun (mlit "dst") (ast.Fun (mlit "di") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Long (mlit "Vector") (Short (mlit "length"))), ast.Var (Short (mlit "src"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "copyVecSlice")), ast.Var (Short (mlit "src"))], ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit "dst"))], ast.Var (Short (mlit "di"))]))))] (mlit "copyVec")
/- HOL4: ArrayProg_env_10 = write «copyVec» Array_copyVec_v ArrayProg_env_9 -/
def ArrayProg_env_10 : sem_env v :=
  write (mlit "copyVec") Array_copyVec_v ArrayProg_env_9
/- HOL4: Array_app_aux_v =
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))
    [(«app_aux»,«f»,
      Fun «arr»
        (Fun «max»
           (Fun «n»
              (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Var (Short «max»)])
                 (If (Var (Short « v0»)) (Con NONE [])
                    (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «sub»); Var (Short «arr»)]; Var (Short «n»)])
                       (Let NONE (App Opapp [Var (Short «f»); Var (Short « v1»)])
                          (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «+»); Var (Short «n»)]; Lit (IntLit 1)])
                             (App Opapp
                                [App Opapp
                                   [App Opapp [App Opapp [Var (Short «app_aux»); Var (Short «f»)]; Var (Short «arr»)];
                                    Var (Short «max»)]; Var (Short « v2»)])))))))))] «app_aux» -/
def Array_app_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))) [((mlit "app_aux"),(mlit "f"), ast.Fun (mlit "arr") (ast.Fun (mlit "max") (ast.Fun (mlit "n") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "max"))]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con none []) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))]) (ast.Let none (ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "app_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "max"))], ast.Var (Short (mlit " v2"))])))))))))] (mlit "app_aux")
/- HOL4: ArrayProg_env_11 = write «app_aux» Array_app_aux_v empty_env -/
def ArrayProg_env_11 : sem_env v :=
  write (mlit "app_aux") Array_app_aux_v empty_env
/- HOL4: Array_app_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))
    [(«app»,«f»,
      Fun «arr»
        (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «arr»)])
           (App Opapp
              [App Opapp
                 [App Opapp [App Opapp [Var (Short «app_aux»); Var (Short «f»)]; Var (Short «arr»)]; Var (Short « v0»)];
               Lit (IntLit 0)])))] «app» -/
def Array_app_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))) [((mlit "app"),(mlit "f"), ast.Fun (mlit "arr") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "arr"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "app_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 0)])))] (mlit "app")
/- HOL4: ArrayProg_env_12 = write «app» Array_app_v empty_env -/
def ArrayProg_env_12 : sem_env v :=
  write (mlit "app") Array_app_v empty_env
/- HOL4: Array_appi_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_12
          (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))
    [(«appi_aux»,«f»,
      Fun «arr»
        (Fun «max»
           (Fun «n»
              (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Var (Short «max»)])
                 (If (Var (Short « v0»)) (Con NONE [])
                    (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «sub»); Var (Short «arr»)]; Var (Short «n»)])
                       (Let NONE (App Opapp [App Opapp [Var (Short «f»); Var (Short «n»)]; Var (Short « v1»)])
                          (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «+»); Var (Short «n»)]; Lit (IntLit 1)])
                             (App Opapp
                                [App Opapp
                                   [App Opapp [App Opapp [Var (Short «appi_aux»); Var (Short «f»)]; Var (Short «arr»)];
                                    Var (Short «max»)]; Var (Short « v2»)])))))))))] «appi_aux» -/
def Array_appi_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))) [((mlit "appi_aux"),(mlit "f"), ast.Fun (mlit "arr") (ast.Fun (mlit "max") (ast.Fun (mlit "n") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "max"))]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con none []) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "appi_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "max"))], ast.Var (Short (mlit " v2"))])))))))))] (mlit "appi_aux")
/- HOL4: ArrayProg_env_13 = write «appi_aux» Array_appi_aux_v empty_env -/
def ArrayProg_env_13 : sem_env v :=
  write (mlit "appi_aux") Array_appi_aux_v empty_env
/- HOL4: Array_appi_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_13
          (merge_env ArrayProg_env_12
             (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))
    [(«appi»,«f»,
      Fun «arr»
        (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «arr»)])
           (App Opapp
              [App Opapp
                 [App Opapp [App Opapp [Var (Short «appi_aux»); Var (Short «f»)]; Var (Short «arr»)]; Var (Short « v0»)];
               Lit (IntLit 0)])))] «appi» -/
def Array_appi_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))) [((mlit "appi"),(mlit "f"), ast.Fun (mlit "arr") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "arr"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "appi_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 0)])))] (mlit "appi")
/- HOL4: ArrayProg_env_14 = write «appi» Array_appi_v empty_env -/
def ArrayProg_env_14 : sem_env v :=
  write (mlit "appi") Array_appi_v empty_env
/- HOL4: Array_modify_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_14
          (merge_env ArrayProg_env_13
             (merge_env ArrayProg_env_12
                (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))
    [(«modify_aux»,«f»,
      Fun «arr»
        (Fun «max»
           (Fun «n»
              (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Var (Short «max»)])
                 (If (Var (Short « v0»)) (Con NONE [])
                    (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «sub»); Var (Short «arr»)]; Var (Short «n»)])
                       (Let (SOME « v2») (App Opapp [Var (Short «f»); Var (Short « v1»)])
                          (Let NONE
                             (App Opapp
                                [App Opapp [App Opapp [Var (Short «update»); Var (Short «arr»)]; Var (Short «n»)];
                                 Var (Short « v2»)])
                             (Let (SOME « v3»)
                                (App Opapp [App Opapp [Var (Short «+»); Var (Short «n»)]; Lit (IntLit 1)])
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «modify_aux»); Var (Short «f»)]; Var (Short «arr»)];
                                       Var (Short «max»)]; Var (Short « v3»)]))))))))))] «modify_aux» -/
def Array_modify_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))) [((mlit "modify_aux"),(mlit "f"), ast.Fun (mlit "arr") (ast.Fun (mlit "max") (ast.Fun (mlit "n") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "max"))]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con none []) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit " v1"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "update")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "modify_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "max"))], ast.Var (Short (mlit " v3"))]))))))))))] (mlit "modify_aux")
/- HOL4: ArrayProg_env_15 = write «modify_aux» Array_modify_aux_v empty_env -/
def ArrayProg_env_15 : sem_env v :=
  write (mlit "modify_aux") Array_modify_aux_v empty_env
/- HOL4: Array_modify_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_15
          (merge_env ArrayProg_env_14
             (merge_env ArrayProg_env_13
                (merge_env ArrayProg_env_12
                   (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))))
    [(«modify»,«f»,
      Fun «arr»
        (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «arr»)])
           (App Opapp
              [App Opapp
                 [App Opapp [App Opapp [Var (Short «modify_aux»); Var (Short «f»)]; Var (Short «arr»)];
                  Var (Short « v0»)]; Lit (IntLit 0)])))] «modify» -/
def Array_modify_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))) [((mlit "modify"),(mlit "f"), ast.Fun (mlit "arr") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "arr"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "modify_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 0)])))] (mlit "modify")
/- HOL4: ArrayProg_env_16 = write «modify» Array_modify_v empty_env -/
def ArrayProg_env_16 : sem_env v :=
  write (mlit "modify") Array_modify_v empty_env
/- HOL4: Array_modifyi_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_16
          (merge_env ArrayProg_env_15
             (merge_env ArrayProg_env_14
                (merge_env ArrayProg_env_13
                   (merge_env ArrayProg_env_12
                      (merge_env ArrayProg_env_11
                         (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))
    [(«modifyi_aux»,«f»,
      Fun «arr»
        (Fun «max»
           (Fun «n»
              (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Var (Short «max»)])
                 (If (Var (Short « v0»)) (Con NONE [])
                    (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «sub»); Var (Short «arr»)]; Var (Short «n»)])
                       (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «f»); Var (Short «n»)]; Var (Short « v1»)])
                          (Let NONE
                             (App Opapp
                                [App Opapp [App Opapp [Var (Short «update»); Var (Short «arr»)]; Var (Short «n»)];
                                 Var (Short « v2»)])
                             (Let (SOME « v3»)
                                (App Opapp [App Opapp [Var (Short «+»); Var (Short «n»)]; Lit (IntLit 1)])
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «modifyi_aux»); Var (Short «f»)]; Var (Short «arr»)];
                                       Var (Short «max»)]; Var (Short « v3»)]))))))))))] «modifyi_aux» -/
def Array_modifyi_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))))) [((mlit "modifyi_aux"),(mlit "f"), ast.Fun (mlit "arr") (ast.Fun (mlit "max") (ast.Fun (mlit "n") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "max"))]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con none []) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit " v1"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "update")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "modifyi_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "max"))], ast.Var (Short (mlit " v3"))]))))))))))] (mlit "modifyi_aux")
/- HOL4: ArrayProg_env_17 = write «modifyi_aux» Array_modifyi_aux_v empty_env -/
def ArrayProg_env_17 : sem_env v :=
  write (mlit "modifyi_aux") Array_modifyi_aux_v empty_env
/- HOL4: Array_modifyi_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_17
          (merge_env ArrayProg_env_16
             (merge_env ArrayProg_env_15
                (merge_env ArrayProg_env_14
                   (merge_env ArrayProg_env_13
                      (merge_env ArrayProg_env_12
                         (merge_env ArrayProg_env_11
                            (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))))))
    [(«modifyi»,«f»,
      Fun «arr»
        (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «arr»)])
           (App Opapp
              [App Opapp
                 [App Opapp [App Opapp [Var (Short «modifyi_aux»); Var (Short «f»)]; Var (Short «arr»)];
                  Var (Short « v0»)]; Lit (IntLit 0)])))] «modifyi» -/
def Array_modifyi_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))) [((mlit "modifyi"),(mlit "f"), ast.Fun (mlit "arr") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "arr"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "modifyi_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 0)])))] (mlit "modifyi")
/- HOL4: ArrayProg_env_18 = write «modifyi» Array_modifyi_v empty_env -/
def ArrayProg_env_18 : sem_env v :=
  write (mlit "modifyi") Array_modifyi_v empty_env
/- HOL4: Array_foldli_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_18
          (merge_env ArrayProg_env_17
             (merge_env ArrayProg_env_16
                (merge_env ArrayProg_env_15
                   (merge_env ArrayProg_env_14
                      (merge_env ArrayProg_env_13
                         (merge_env ArrayProg_env_12
                            (merge_env ArrayProg_env_11
                               (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))))
    [(«foldli_aux»,«f»,
      Fun «init»
        (Fun «arr»
           (Fun «max»
              (Fun «n»
                 (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Var (Short «max»)])
                    (If (Var (Short « v0»)) (Var (Short «init»))
                       (Let (SOME « v3») (App Opapp [App Opapp [Var (Short «+»); Var (Short «n»)]; Lit (IntLit 1)])
                          (Let (SOME « v1»)
                             (App Opapp [App Opapp [Var (Short «sub»); Var (Short «arr»)]; Var (Short «n»)])
                             (Let (SOME « v2»)
                                (App Opapp
                                   [App Opapp [App Opapp [Var (Short «f»); Var (Short «n»)]; Var (Short « v1»)];
                                    Var (Short «init»)])
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «foldli_aux»); Var (Short «f»)]; Var (Short « v2»)];
                                          Var (Short «arr»)]; Var (Short «max»)]; Var (Short « v3»)]))))))))))]
    «foldli_aux» -/
def Array_foldli_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))))))) [((mlit "foldli_aux"),(mlit "f"), ast.Fun (mlit "init") (ast.Fun (mlit "arr") (ast.Fun (mlit "max") (ast.Fun (mlit "n") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "max"))]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Var (Short (mlit "init"))) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit "init"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldli_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "max"))], ast.Var (Short (mlit " v3"))]))))))))))] (mlit "foldli_aux")
/- HOL4: ArrayProg_env_19 = write «foldli_aux» Array_foldli_aux_v empty_env -/
def ArrayProg_env_19 : sem_env v :=
  write (mlit "foldli_aux") Array_foldli_aux_v empty_env
/- HOL4: Array_foldli_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_19
          (merge_env ArrayProg_env_18
             (merge_env ArrayProg_env_17
                (merge_env ArrayProg_env_16
                   (merge_env ArrayProg_env_15
                      (merge_env ArrayProg_env_14
                         (merge_env ArrayProg_env_13
                            (merge_env ArrayProg_env_12
                               (merge_env ArrayProg_env_11
                                  (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))))))))
    [(«foldli»,«f»,
      Fun «init»
        (Fun «arr»
           (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «arr»)])
              (App Opapp
                 [App Opapp
                    [App Opapp
                       [App Opapp [App Opapp [Var (Short «foldli_aux»); Var (Short «f»)]; Var (Short «init»)];
                        Var (Short «arr»)]; Var (Short « v0»)]; Lit (IntLit 0)]))))] «foldli» -/
def Array_foldli_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))))) [((mlit "foldli"),(mlit "f"), ast.Fun (mlit "init") (ast.Fun (mlit "arr") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "arr"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldli_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "init"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 0)]))))] (mlit "foldli")
/- HOL4: ArrayProg_env_20 = write «foldli» Array_foldli_v empty_env -/
def ArrayProg_env_20 : sem_env v :=
  write (mlit "foldli") Array_foldli_v empty_env
/- HOL4: Array_foldl_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_20
          (merge_env ArrayProg_env_19
             (merge_env ArrayProg_env_18
                (merge_env ArrayProg_env_17
                   (merge_env ArrayProg_env_16
                      (merge_env ArrayProg_env_15
                         (merge_env ArrayProg_env_14
                            (merge_env ArrayProg_env_13
                               (merge_env ArrayProg_env_12
                                  (merge_env ArrayProg_env_11
                                     (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))))))
    [(«foldl_aux»,«f»,
      Fun «init»
        (Fun «arr»
           (Fun «max»
              (Fun «n»
                 (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Var (Short «max»)])
                    (If (Var (Short « v0»)) (Var (Short «init»))
                       (Let (SOME « v3») (App Opapp [App Opapp [Var (Short «+»); Var (Short «n»)]; Lit (IntLit 1)])
                          (Let (SOME « v1»)
                             (App Opapp [App Opapp [Var (Short «sub»); Var (Short «arr»)]; Var (Short «n»)])
                             (Let (SOME « v2»)
                                (App Opapp [App Opapp [Var (Short «f»); Var (Short « v1»)]; Var (Short «init»)])
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «foldl_aux»); Var (Short «f»)]; Var (Short « v2»)];
                                          Var (Short «arr»)]; Var (Short «max»)]; Var (Short « v3»)]))))))))))]
    «foldl_aux» -/
def Array_foldl_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))))))))) [((mlit "foldl_aux"),(mlit "f"), ast.Fun (mlit "init") (ast.Fun (mlit "arr") (ast.Fun (mlit "max") (ast.Fun (mlit "n") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "max"))]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Var (Short (mlit "init"))) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit "init"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldl_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "max"))], ast.Var (Short (mlit " v3"))]))))))))))] (mlit "foldl_aux")
/- HOL4: ArrayProg_env_21 = write «foldl_aux» Array_foldl_aux_v empty_env -/
def ArrayProg_env_21 : sem_env v :=
  write (mlit "foldl_aux") Array_foldl_aux_v empty_env
/- HOL4: Array_foldl_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_21
          (merge_env ArrayProg_env_20
             (merge_env ArrayProg_env_19
                (merge_env ArrayProg_env_18
                   (merge_env ArrayProg_env_17
                      (merge_env ArrayProg_env_16
                         (merge_env ArrayProg_env_15
                            (merge_env ArrayProg_env_14
                               (merge_env ArrayProg_env_13
                                  (merge_env ArrayProg_env_12
                                     (merge_env ArrayProg_env_11
                                        (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))))))))))
    [(«foldl»,«f»,
      Fun «init»
        (Fun «arr»
           (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «arr»)])
              (App Opapp
                 [App Opapp
                    [App Opapp
                       [App Opapp [App Opapp [Var (Short «foldl_aux»); Var (Short «f»)]; Var (Short «init»)];
                        Var (Short «arr»)]; Var (Short « v0»)]; Lit (IntLit 0)]))))] «foldl» -/
def Array_foldl_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))))))) [((mlit "foldl"),(mlit "f"), ast.Fun (mlit "init") (ast.Fun (mlit "arr") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "arr"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldl_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "init"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 0)]))))] (mlit "foldl")
/- HOL4: ArrayProg_env_22 = write «foldl» Array_foldl_v empty_env -/
def ArrayProg_env_22 : sem_env v :=
  write (mlit "foldl") Array_foldl_v empty_env
/- HOL4: Array_foldri_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_22
          (merge_env ArrayProg_env_21
             (merge_env ArrayProg_env_20
                (merge_env ArrayProg_env_19
                   (merge_env ArrayProg_env_18
                      (merge_env ArrayProg_env_17
                         (merge_env ArrayProg_env_16
                            (merge_env ArrayProg_env_15
                               (merge_env ArrayProg_env_14
                                  (merge_env ArrayProg_env_13
                                     (merge_env ArrayProg_env_12
                                        (merge_env ArrayProg_env_11
                                           (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))))))))
    [(«foldri_aux»,«f»,
      Fun «init»
        (Fun «arr»
           (Fun «n»
              (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Lit (IntLit 0)])
                 (If (Var (Short « v0»)) (Var (Short «init»))
                    (Let (SOME « v5») (App Opapp [App Opapp [Var (Short «-»); Var (Short «n»)]; Lit (IntLit 1)])
                       (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «-»); Var (Short «n»)]; Lit (IntLit 1)])
                          (Let (SOME « v3»)
                             (App Opapp [App Opapp [Var (Short «sub»); Var (Short «arr»)]; Var (Short « v2»)])
                             (Let (SOME « v1»)
                                (App Opapp [App Opapp [Var (Short «-»); Var (Short «n»)]; Lit (IntLit 1)])
                                (Let (SOME « v4»)
                                   (App Opapp
                                      [App Opapp [App Opapp [Var (Short «f»); Var (Short « v1»)]; Var (Short « v3»)];
                                       Var (Short «init»)])
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «foldri_aux»); Var (Short «f»)]; Var (Short « v4»)];
                                          Var (Short «arr»)]; Var (Short « v5»)])))))))))))] «foldri_aux» -/
def Array_foldri_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))))))))))) [((mlit "foldri_aux"),(mlit "f"), ast.Fun (mlit "init") (ast.Fun (mlit "arr") (ast.Fun (mlit "n") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Var (Short (mlit "init"))) (ast.Let (some (mlit " v5")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v4")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit " v3"))], ast.Var (Short (mlit "init"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldri_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit " v4"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v5"))])))))))))))] (mlit "foldri_aux")
/- HOL4: ArrayProg_env_23 = write «foldri_aux» Array_foldri_aux_v empty_env -/
def ArrayProg_env_23 : sem_env v :=
  write (mlit "foldri_aux") Array_foldri_aux_v empty_env
/- HOL4: Array_foldri_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_23
          (merge_env ArrayProg_env_22
             (merge_env ArrayProg_env_21
                (merge_env ArrayProg_env_20
                   (merge_env ArrayProg_env_19
                      (merge_env ArrayProg_env_18
                         (merge_env ArrayProg_env_17
                            (merge_env ArrayProg_env_16
                               (merge_env ArrayProg_env_15
                                  (merge_env ArrayProg_env_14
                                     (merge_env ArrayProg_env_13
                                        (merge_env ArrayProg_env_12
                                           (merge_env ArrayProg_env_11
                                              (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))))))))))))
    [(«foldri»,«f»,
      Fun «init»
        (Fun «arr»
           (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «arr»)])
              (App Opapp
                 [App Opapp
                    [App Opapp [App Opapp [Var (Short «foldri_aux»); Var (Short «f»)]; Var (Short «init»)];
                     Var (Short «arr»)]; Var (Short « v0»)]))))] «foldri» -/
def Array_foldri_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_23 (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))))))))) [((mlit "foldri"),(mlit "f"), ast.Fun (mlit "init") (ast.Fun (mlit "arr") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "arr"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldri_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "init"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v0"))]))))] (mlit "foldri")
/- HOL4: ArrayProg_env_24 = write «foldri» Array_foldri_v empty_env -/
def ArrayProg_env_24 : sem_env v :=
  write (mlit "foldri") Array_foldri_v empty_env
/- HOL4: Array_foldr_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_24
          (merge_env ArrayProg_env_23
             (merge_env ArrayProg_env_22
                (merge_env ArrayProg_env_21
                   (merge_env ArrayProg_env_20
                      (merge_env ArrayProg_env_19
                         (merge_env ArrayProg_env_18
                            (merge_env ArrayProg_env_17
                               (merge_env ArrayProg_env_16
                                  (merge_env ArrayProg_env_15
                                     (merge_env ArrayProg_env_14
                                        (merge_env ArrayProg_env_13
                                           (merge_env ArrayProg_env_12
                                              (merge_env ArrayProg_env_11
                                                 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))))))))))
    [(«foldr_aux»,«f»,
      Fun «init»
        (Fun «arr»
           (Fun «n»
              (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Lit (IntLit 0)])
                 (If (Var (Short « v0»)) (Var (Short «init»))
                    (Let (SOME « v4») (App Opapp [App Opapp [Var (Short «-»); Var (Short «n»)]; Lit (IntLit 1)])
                       (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «-»); Var (Short «n»)]; Lit (IntLit 1)])
                          (Let (SOME « v2»)
                             (App Opapp [App Opapp [Var (Short «sub»); Var (Short «arr»)]; Var (Short « v1»)])
                             (Let (SOME « v3»)
                                (App Opapp [App Opapp [Var (Short «f»); Var (Short « v2»)]; Var (Short «init»)])
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «foldr_aux»); Var (Short «f»)]; Var (Short « v3»)];
                                       Var (Short «arr»)]; Var (Short « v4»)]))))))))))] «foldr_aux» -/
def Array_foldr_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_24 (merge_env ArrayProg_env_23 (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))))))))))))) [((mlit "foldr_aux"),(mlit "f"), ast.Fun (mlit "init") (ast.Fun (mlit "arr") (ast.Fun (mlit "n") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Var (Short (mlit "init"))) (ast.Let (some (mlit " v4")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit "init"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldr_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit " v3"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v4"))]))))))))))] (mlit "foldr_aux")
/- HOL4: ArrayProg_env_25 = write «foldr_aux» Array_foldr_aux_v empty_env -/
def ArrayProg_env_25 : sem_env v :=
  write (mlit "foldr_aux") Array_foldr_aux_v empty_env
/- HOL4: Array_foldr_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_25
          (merge_env ArrayProg_env_24
             (merge_env ArrayProg_env_23
                (merge_env ArrayProg_env_22
                   (merge_env ArrayProg_env_21
                      (merge_env ArrayProg_env_20
                         (merge_env ArrayProg_env_19
                            (merge_env ArrayProg_env_18
                               (merge_env ArrayProg_env_17
                                  (merge_env ArrayProg_env_16
                                     (merge_env ArrayProg_env_15
                                        (merge_env ArrayProg_env_14
                                           (merge_env ArrayProg_env_13
                                              (merge_env ArrayProg_env_12
                                                 (merge_env ArrayProg_env_11
                                                    (merge_env ArrayProg_env_10
                                                       (merge_env Word8ArrayProg_env_13 init_env))))))))))))))))))
    [(«foldr»,«f»,
      Fun «init»
        (Fun «arr»
           (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «arr»)])
              (App Opapp
                 [App Opapp
                    [App Opapp [App Opapp [Var (Short «foldr_aux»); Var (Short «f»)]; Var (Short «init»)];
                     Var (Short «arr»)]; Var (Short « v0»)]))))] «foldr» -/
def Array_foldr_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_25 (merge_env ArrayProg_env_24 (merge_env ArrayProg_env_23 (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))))))))))) [((mlit "foldr"),(mlit "f"), ast.Fun (mlit "init") (ast.Fun (mlit "arr") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "arr"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "foldr_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "init"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v0"))]))))] (mlit "foldr")
/- HOL4: ArrayProg_env_26 = write «foldr» Array_foldr_v empty_env -/
def ArrayProg_env_26 : sem_env v :=
  write (mlit "foldr") Array_foldr_v empty_env
/- HOL4: Array_find_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_26
          (merge_env ArrayProg_env_25
             (merge_env ArrayProg_env_24
                (merge_env ArrayProg_env_23
                   (merge_env ArrayProg_env_22
                      (merge_env ArrayProg_env_21
                         (merge_env ArrayProg_env_20
                            (merge_env ArrayProg_env_19
                               (merge_env ArrayProg_env_18
                                  (merge_env ArrayProg_env_17
                                     (merge_env ArrayProg_env_16
                                        (merge_env ArrayProg_env_15
                                           (merge_env ArrayProg_env_14
                                              (merge_env ArrayProg_env_13
                                                 (merge_env ArrayProg_env_12
                                                    (merge_env ArrayProg_env_11
                                                       (merge_env ArrayProg_env_10
                                                          (merge_env Word8ArrayProg_env_13 init_env)))))))))))))))))))
    [(«find_aux»,«f»,
      Fun «arr»
        (Fun «max»
           (Fun «n»
              (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Var (Short «max»)])
                 (If (Var (Short « v0»)) (Con (SOME (Short «None»)) [])
                    (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «sub»); Var (Short «arr»)]; Var (Short «n»)])
                       (Let (SOME « v2») (App Opapp [Var (Short «f»); Var (Short « v1»)])
                          (If (Var (Short « v2»))
                             (Let (SOME « v3»)
                                (App Opapp [App Opapp [Var (Short «sub»); Var (Short «arr»)]; Var (Short «n»)])
                                (Con (SOME (Short «Some»)) [Var (Short « v3»)]))
                             (Let (SOME « v4»)
                                (App Opapp [App Opapp [Var (Short «+»); Var (Short «n»)]; Lit (IntLit 1)])
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «find_aux»); Var (Short «f»)]; Var (Short «arr»)];
                                       Var (Short «max»)]; Var (Short « v4»)]))))))))))] «find_aux» -/
def Array_find_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_26 (merge_env ArrayProg_env_25 (merge_env ArrayProg_env_24 (merge_env ArrayProg_env_23 (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))))))))))))))) [((mlit "find_aux"),(mlit "f"), ast.Fun (mlit "arr") (ast.Fun (mlit "max") (ast.Fun (mlit "n") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "max"))]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con (some (Short (mlit "None"))) []) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit " v1"))]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit " v3"))])) (ast.Let (some (mlit " v4")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "find_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "max"))], ast.Var (Short (mlit " v4"))]))))))))))] (mlit "find_aux")
/- HOL4: ArrayProg_env_27 = write «find_aux» Array_find_aux_v empty_env -/
def ArrayProg_env_27 : sem_env v :=
  write (mlit "find_aux") Array_find_aux_v empty_env
/- HOL4: Array_find_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_27
          (merge_env ArrayProg_env_26
             (merge_env ArrayProg_env_25
                (merge_env ArrayProg_env_24
                   (merge_env ArrayProg_env_23
                      (merge_env ArrayProg_env_22
                         (merge_env ArrayProg_env_21
                            (merge_env ArrayProg_env_20
                               (merge_env ArrayProg_env_19
                                  (merge_env ArrayProg_env_18
                                     (merge_env ArrayProg_env_17
                                        (merge_env ArrayProg_env_16
                                           (merge_env ArrayProg_env_15
                                              (merge_env ArrayProg_env_14
                                                 (merge_env ArrayProg_env_13
                                                    (merge_env ArrayProg_env_12
                                                       (merge_env ArrayProg_env_11
                                                          (merge_env ArrayProg_env_10
                                                             (merge_env Word8ArrayProg_env_13 init_env))))))))))))))))))))
    [(«find»,«f»,
      Fun «arr»
        (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «arr»)])
           (App Opapp
              [App Opapp
                 [App Opapp [App Opapp [Var (Short «find_aux»); Var (Short «f»)]; Var (Short «arr»)]; Var (Short « v0»)];
               Lit (IntLit 0)])))] «find» -/
def Array_find_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_27 (merge_env ArrayProg_env_26 (merge_env ArrayProg_env_25 (merge_env ArrayProg_env_24 (merge_env ArrayProg_env_23 (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))))))))))))) [((mlit "find"),(mlit "f"), ast.Fun (mlit "arr") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "arr"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "find_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 0)])))] (mlit "find")
/- HOL4: ArrayProg_env_28 = write «find» Array_find_v empty_env -/
def ArrayProg_env_28 : sem_env v :=
  write (mlit "find") Array_find_v empty_env
/- HOL4: Array_findi_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_28
          (merge_env ArrayProg_env_27
             (merge_env ArrayProg_env_26
                (merge_env ArrayProg_env_25
                   (merge_env ArrayProg_env_24
                      (merge_env ArrayProg_env_23
                         (merge_env ArrayProg_env_22
                            (merge_env ArrayProg_env_21
                               (merge_env ArrayProg_env_20
                                  (merge_env ArrayProg_env_19
                                     (merge_env ArrayProg_env_18
                                        (merge_env ArrayProg_env_17
                                           (merge_env ArrayProg_env_16
                                              (merge_env ArrayProg_env_15
                                                 (merge_env ArrayProg_env_14
                                                    (merge_env ArrayProg_env_13
                                                       (merge_env ArrayProg_env_12
                                                          (merge_env ArrayProg_env_11
                                                             (merge_env ArrayProg_env_10
                                                                (merge_env Word8ArrayProg_env_13 init_env)))))))))))))))))))))
    [(«findi_aux»,«f»,
      Fun «arr»
        (Fun «max»
           (Fun «n»
              (Let (SOME «a») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Var (Short «max»)])
                 (If (Var (Short «a»)) (Con (SOME (Short «None»)) [])
                    (Let (SOME «b») (App Opapp [App Opapp [Var (Short «sub»); Var (Short «arr»)]; Var (Short «n»)])
                       (Let (SOME «c») (App Opapp [App Opapp [Var (Short «f»); Var (Short «n»)]; Var (Short «b»)])
                          (If (Var (Short «c»))
                             (Let (SOME «d»)
                                (App Opapp [App Opapp [Var (Short «sub»); Var (Short «arr»)]; Var (Short «n»)])
                                (Con (SOME (Short «Some»)) [Con NONE [Var (Short «n»); Var (Short «d»)]]))
                             (Let (SOME «e») (App Opapp [App Opapp [Var (Short «+»); Var (Short «n»)]; Lit (IntLit 1)])
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «findi_aux»); Var (Short «f»)]; Var (Short «arr»)];
                                       Var (Short «max»)]; Var (Short «e»)]))))))))))] «findi_aux» -/
def Array_findi_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_28 (merge_env ArrayProg_env_27 (merge_env ArrayProg_env_26 (merge_env ArrayProg_env_25 (merge_env ArrayProg_env_24 (merge_env ArrayProg_env_23 (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))))))))))))))))) [((mlit "findi_aux"),(mlit "f"), ast.Fun (mlit "arr") (ast.Fun (mlit "max") (ast.Fun (mlit "n") (ast.Let (some (mlit "a")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "max"))]) (ast.If (ast.Var (Short (mlit "a"))) (ast.Con (some (Short (mlit "None"))) []) (ast.Let (some (mlit "b")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit "c")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "b"))]) (ast.If (ast.Var (Short (mlit "c"))) (ast.Let (some (mlit "d")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Con none [ast.Var (Short (mlit "n")), ast.Var (Short (mlit "d"))]])) (ast.Let (some (mlit "e")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "findi_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "max"))], ast.Var (Short (mlit "e"))]))))))))))] (mlit "findi_aux")
/- HOL4: ArrayProg_env_29 = write «findi_aux» Array_findi_aux_v empty_env -/
def ArrayProg_env_29 : sem_env v :=
  write (mlit "findi_aux") Array_findi_aux_v empty_env
/- HOL4: Array_findi_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_29
          (merge_env ArrayProg_env_28
             (merge_env ArrayProg_env_27
                (merge_env ArrayProg_env_26
                   (merge_env ArrayProg_env_25
                      (merge_env ArrayProg_env_24
                         (merge_env ArrayProg_env_23
                            (merge_env ArrayProg_env_22
                               (merge_env ArrayProg_env_21
                                  (merge_env ArrayProg_env_20
                                     (merge_env ArrayProg_env_19
                                        (merge_env ArrayProg_env_18
                                           (merge_env ArrayProg_env_17
                                              (merge_env ArrayProg_env_16
                                                 (merge_env ArrayProg_env_15
                                                    (merge_env ArrayProg_env_14
                                                       (merge_env ArrayProg_env_13
                                                          (merge_env ArrayProg_env_12
                                                             (merge_env ArrayProg_env_11
                                                                (merge_env ArrayProg_env_10
                                                                   (merge_env Word8ArrayProg_env_13 init_env))))))))))))))))))))))
    [(«findi»,«f»,
      Fun «arr»
        (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «arr»)])
           (App Opapp
              [App Opapp
                 [App Opapp [App Opapp [Var (Short «findi_aux»); Var (Short «f»)]; Var (Short «arr»)];
                  Var (Short « v0»)]; Lit (IntLit 0)])))] «findi» -/
def Array_findi_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_29 (merge_env ArrayProg_env_28 (merge_env ArrayProg_env_27 (merge_env ArrayProg_env_26 (merge_env ArrayProg_env_25 (merge_env ArrayProg_env_24 (merge_env ArrayProg_env_23 (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))))))))))))))) [((mlit "findi"),(mlit "f"), ast.Fun (mlit "arr") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "arr"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "findi_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 0)])))] (mlit "findi")
/- HOL4: ArrayProg_env_30 = write «findi» Array_findi_v empty_env -/
def ArrayProg_env_30 : sem_env v :=
  write (mlit "findi") Array_findi_v empty_env
/- HOL4: Array_exists_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_30
          (merge_env ArrayProg_env_29
             (merge_env ArrayProg_env_28
                (merge_env ArrayProg_env_27
                   (merge_env ArrayProg_env_26
                      (merge_env ArrayProg_env_25
                         (merge_env ArrayProg_env_24
                            (merge_env ArrayProg_env_23
                               (merge_env ArrayProg_env_22
                                  (merge_env ArrayProg_env_21
                                     (merge_env ArrayProg_env_20
                                        (merge_env ArrayProg_env_19
                                           (merge_env ArrayProg_env_18
                                              (merge_env ArrayProg_env_17
                                                 (merge_env ArrayProg_env_16
                                                    (merge_env ArrayProg_env_15
                                                       (merge_env ArrayProg_env_14
                                                          (merge_env ArrayProg_env_13
                                                             (merge_env ArrayProg_env_12
                                                                (merge_env ArrayProg_env_11
                                                                   (merge_env ArrayProg_env_10
                                                                      (merge_env Word8ArrayProg_env_13 init_env)))))))))))))))))))))))
    [(«exists_aux»,«f»,
      Fun «arr»
        (Fun «max»
           (Fun «n»
              (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Var (Short «max»)])
                 (If (Var (Short « v0»)) (Con (SOME (Short «False»)) [])
                    (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «sub»); Var (Short «arr»)]; Var (Short «n»)])
                       (Let (SOME « v2») (App Opapp [Var (Short «f»); Var (Short « v1»)])
                          (If (Var (Short « v2»)) (Con (SOME (Short «True»)) [])
                             (Let (SOME « v3»)
                                (App Opapp [App Opapp [Var (Short «+»); Var (Short «n»)]; Lit (IntLit 1)])
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «exists_aux»); Var (Short «f»)]; Var (Short «arr»)];
                                       Var (Short «max»)]; Var (Short « v3»)]))))))))))] «exists_aux» -/
def Array_exists_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_30 (merge_env ArrayProg_env_29 (merge_env ArrayProg_env_28 (merge_env ArrayProg_env_27 (merge_env ArrayProg_env_26 (merge_env ArrayProg_env_25 (merge_env ArrayProg_env_24 (merge_env ArrayProg_env_23 (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))))))))))))))))))) [((mlit "exists_aux"),(mlit "f"), ast.Fun (mlit "arr") (ast.Fun (mlit "max") (ast.Fun (mlit "n") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "max"))]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con (some (Short (mlit "False"))) []) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit " v1"))]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Con (some (Short (mlit "True"))) []) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "exists_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "max"))], ast.Var (Short (mlit " v3"))]))))))))))] (mlit "exists_aux")
/- HOL4: ArrayProg_env_31 = write «exists_aux» Array_exists_aux_v empty_env -/
def ArrayProg_env_31 : sem_env v :=
  write (mlit "exists_aux") Array_exists_aux_v empty_env
/- HOL4: Array_exists_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_31
          (merge_env ArrayProg_env_30
             (merge_env ArrayProg_env_29
                (merge_env ArrayProg_env_28
                   (merge_env ArrayProg_env_27
                      (merge_env ArrayProg_env_26
                         (merge_env ArrayProg_env_25
                            (merge_env ArrayProg_env_24
                               (merge_env ArrayProg_env_23
                                  (merge_env ArrayProg_env_22
                                     (merge_env ArrayProg_env_21
                                        (merge_env ArrayProg_env_20
                                           (merge_env ArrayProg_env_19
                                              (merge_env ArrayProg_env_18
                                                 (merge_env ArrayProg_env_17
                                                    (merge_env ArrayProg_env_16
                                                       (merge_env ArrayProg_env_15
                                                          (merge_env ArrayProg_env_14
                                                             (merge_env ArrayProg_env_13
                                                                (merge_env ArrayProg_env_12
                                                                   (merge_env ArrayProg_env_11
                                                                      (merge_env ArrayProg_env_10
                                                                         (merge_env Word8ArrayProg_env_13 init_env))))))))))))))))))))))))
    [(«exists»,«f»,
      Fun «arr»
        (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «arr»)])
           (App Opapp
              [App Opapp
                 [App Opapp [App Opapp [Var (Short «exists_aux»); Var (Short «f»)]; Var (Short «arr»)];
                  Var (Short « v0»)]; Lit (IntLit 0)])))] «exists» -/
def Array_exists_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_31 (merge_env ArrayProg_env_30 (merge_env ArrayProg_env_29 (merge_env ArrayProg_env_28 (merge_env ArrayProg_env_27 (merge_env ArrayProg_env_26 (merge_env ArrayProg_env_25 (merge_env ArrayProg_env_24 (merge_env ArrayProg_env_23 (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))))))))))))))))) [((mlit "exists"),(mlit "f"), ast.Fun (mlit "arr") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "arr"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "exists_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 0)])))] (mlit "exists")
/- HOL4: ArrayProg_env_32 = write «exists» Array_exists_v empty_env -/
def ArrayProg_env_32 : sem_env v :=
  write (mlit "exists") Array_exists_v empty_env
/- HOL4: Array_all_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_32
          (merge_env ArrayProg_env_31
             (merge_env ArrayProg_env_30
                (merge_env ArrayProg_env_29
                   (merge_env ArrayProg_env_28
                      (merge_env ArrayProg_env_27
                         (merge_env ArrayProg_env_26
                            (merge_env ArrayProg_env_25
                               (merge_env ArrayProg_env_24
                                  (merge_env ArrayProg_env_23
                                     (merge_env ArrayProg_env_22
                                        (merge_env ArrayProg_env_21
                                           (merge_env ArrayProg_env_20
                                              (merge_env ArrayProg_env_19
                                                 (merge_env ArrayProg_env_18
                                                    (merge_env ArrayProg_env_17
                                                       (merge_env ArrayProg_env_16
                                                          (merge_env ArrayProg_env_15
                                                             (merge_env ArrayProg_env_14
                                                                (merge_env ArrayProg_env_13
                                                                   (merge_env ArrayProg_env_12
                                                                      (merge_env ArrayProg_env_11
                                                                         (merge_env ArrayProg_env_10
                                                                            (merge_env Word8ArrayProg_env_13 init_env)))))))))))))))))))))))))
    [(«all_aux»,«f»,
      Fun «arr»
        (Fun «max»
           (Fun «n»
              (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Var (Short «max»)])
                 (If (Var (Short « v0»)) (Con (SOME (Short «True»)) [])
                    (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «sub»); Var (Short «arr»)]; Var (Short «n»)])
                       (Let (SOME « v2») (App Opapp [Var (Short «f»); Var (Short « v1»)])
                          (If (Var (Short « v2»))
                             (Let (SOME « v3»)
                                (App Opapp [App Opapp [Var (Short «+»); Var (Short «n»)]; Lit (IntLit 1)])
                                (App Opapp
                                   [App Opapp
                                      [App Opapp [App Opapp [Var (Short «all_aux»); Var (Short «f»)]; Var (Short «arr»)];
                                       Var (Short «max»)]; Var (Short « v3»)])) (Con (SOME (Short «False»)) [])))))))))]
    «all_aux» -/
def Array_all_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_32 (merge_env ArrayProg_env_31 (merge_env ArrayProg_env_30 (merge_env ArrayProg_env_29 (merge_env ArrayProg_env_28 (merge_env ArrayProg_env_27 (merge_env ArrayProg_env_26 (merge_env ArrayProg_env_25 (merge_env ArrayProg_env_24 (merge_env ArrayProg_env_23 (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))))))))))))))))))))) [((mlit "all_aux"),(mlit "f"), ast.Fun (mlit "arr") (ast.Fun (mlit "max") (ast.Fun (mlit "n") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "max"))]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con (some (Short (mlit "True"))) []) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit " v1"))]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "all_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "max"))], ast.Var (Short (mlit " v3"))])) (ast.Con (some (Short (mlit "False"))) [])))))))))] (mlit "all_aux")
/- HOL4: ArrayProg_env_33 = write «all_aux» Array_all_aux_v empty_env -/
def ArrayProg_env_33 : sem_env v :=
  write (mlit "all_aux") Array_all_aux_v empty_env
/- HOL4: Array_all_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_33
          (merge_env ArrayProg_env_32
             (merge_env ArrayProg_env_31
                (merge_env ArrayProg_env_30
                   (merge_env ArrayProg_env_29
                      (merge_env ArrayProg_env_28
                         (merge_env ArrayProg_env_27
                            (merge_env ArrayProg_env_26
                               (merge_env ArrayProg_env_25
                                  (merge_env ArrayProg_env_24
                                     (merge_env ArrayProg_env_23
                                        (merge_env ArrayProg_env_22
                                           (merge_env ArrayProg_env_21
                                              (merge_env ArrayProg_env_20
                                                 (merge_env ArrayProg_env_19
                                                    (merge_env ArrayProg_env_18
                                                       (merge_env ArrayProg_env_17
                                                          (merge_env ArrayProg_env_16
                                                             (merge_env ArrayProg_env_15
                                                                (merge_env ArrayProg_env_14
                                                                   (merge_env ArrayProg_env_13
                                                                      (merge_env ArrayProg_env_12
                                                                         (merge_env ArrayProg_env_11
                                                                            (merge_env ArrayProg_env_10
                                                                               (merge_env Word8ArrayProg_env_13 init_env))))))))))))))))))))))))))
    [(«all»,«f»,
      Fun «arr»
        (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «arr»)])
           (App Opapp
              [App Opapp
                 [App Opapp [App Opapp [Var (Short «all_aux»); Var (Short «f»)]; Var (Short «arr»)]; Var (Short « v0»)];
               Lit (IntLit 0)])))] «all» -/
def Array_all_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_33 (merge_env ArrayProg_env_32 (merge_env ArrayProg_env_31 (merge_env ArrayProg_env_30 (merge_env ArrayProg_env_29 (merge_env ArrayProg_env_28 (merge_env ArrayProg_env_27 (merge_env ArrayProg_env_26 (merge_env ArrayProg_env_25 (merge_env ArrayProg_env_24 (merge_env ArrayProg_env_23 (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))))))))))))))))))) [((mlit "all"),(mlit "f"), ast.Fun (mlit "arr") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "arr"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "all_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 0)])))] (mlit "all")
/- HOL4: ArrayProg_env_34 = write «all» Array_all_v empty_env -/
def ArrayProg_env_34 : sem_env v :=
  write (mlit "all") Array_all_v empty_env
/- HOL4: Array_collate_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_34
          (merge_env ArrayProg_env_33
             (merge_env ArrayProg_env_32
                (merge_env ArrayProg_env_31
                   (merge_env ArrayProg_env_30
                      (merge_env ArrayProg_env_29
                         (merge_env ArrayProg_env_28
                            (merge_env ArrayProg_env_27
                               (merge_env ArrayProg_env_26
                                  (merge_env ArrayProg_env_25
                                     (merge_env ArrayProg_env_24
                                        (merge_env ArrayProg_env_23
                                           (merge_env ArrayProg_env_22
                                              (merge_env ArrayProg_env_21
                                                 (merge_env ArrayProg_env_20
                                                    (merge_env ArrayProg_env_19
                                                       (merge_env ArrayProg_env_18
                                                          (merge_env ArrayProg_env_17
                                                             (merge_env ArrayProg_env_16
                                                                (merge_env ArrayProg_env_15
                                                                   (merge_env ArrayProg_env_14
                                                                      (merge_env ArrayProg_env_13
                                                                         (merge_env ArrayProg_env_12
                                                                            (merge_env ArrayProg_env_11
                                                                               (merge_env ArrayProg_env_10
                                                                                  (merge_env Word8ArrayProg_env_13
                                                                                     init_env)))))))))))))))))))))))))))
    [(«collate_aux»,«f»,
      Fun «a1»
        (Fun «a2»
           (Fun «max»
              (Fun «ord»
                 (Fun «n»
                    (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Var (Short «max»)])
                       (If (Var (Short « v0»)) (Var (Short «ord»))
                          (Let (SOME « v4») (Con (SOME (Short «Equal»)) [])
                             (Let (SOME « v2»)
                                (App Opapp [App Opapp [Var (Short «sub»); Var (Short «a2»)]; Var (Short «n»)])
                                (Let (SOME « v1»)
                                   (App Opapp [App Opapp [Var (Short «sub»); Var (Short «a1»)]; Var (Short «n»)])
                                   (Let (SOME « v3»)
                                      (App Opapp [App Opapp [Var (Short «f»); Var (Short « v1»)]; Var (Short « v2»)])
                                      (Let (SOME « v5»)
                                         (App Opapp [App Opapp [Var (Short «=»); Var (Short « v3»)]; Var (Short « v4»)])
                                         (If (Var (Short « v5»))
                                            (Let (SOME « v6»)
                                               (App Opapp [App Opapp [Var (Short «+»); Var (Short «n»)]; Lit (IntLit 1)])
                                               (App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp [Var (Short «collate_aux»); Var (Short «f»)];
                                                               Var (Short «a1»)]; Var (Short «a2»)]; Var (Short «max»)];
                                                      Var (Short «ord»)]; Var (Short « v6»)]))
                                            (Let (SOME « v8»)
                                               (App Opapp
                                                  [App Opapp [Var (Short «sub»); Var (Short «a2»)]; Var (Short «n»)])
                                               (Let (SOME « v7»)
                                                  (App Opapp
                                                     [App Opapp [Var (Short «sub»); Var (Short «a1»)]; Var (Short «n»)])
                                                  (App Opapp
                                                     [App Opapp [Var (Short «f»); Var (Short « v7»)]; Var (Short « v8»)]))))))))))))))))]
    «collate_aux» -/
def Array_collate_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_34 (merge_env ArrayProg_env_33 (merge_env ArrayProg_env_32 (merge_env ArrayProg_env_31 (merge_env ArrayProg_env_30 (merge_env ArrayProg_env_29 (merge_env ArrayProg_env_28 (merge_env ArrayProg_env_27 (merge_env ArrayProg_env_26 (merge_env ArrayProg_env_25 (merge_env ArrayProg_env_24 (merge_env ArrayProg_env_23 (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env))))))))))))))))))))))))))) [((mlit "collate_aux"),(mlit "f"), ast.Fun (mlit "a1") (ast.Fun (mlit "a2") (ast.Fun (mlit "max") (ast.Fun (mlit "ord") (ast.Fun (mlit "n") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "max"))]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Var (Short (mlit "ord"))) (ast.Let (some (mlit " v4")) (ast.Con (some (Short (mlit "Equal"))) []) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "a2"))], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "a1"))], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v5")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v3"))], ast.Var (Short (mlit " v4"))]) (ast.If (ast.Var (Short (mlit " v5"))) (ast.Let (some (mlit " v6")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "collate_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "a1"))], ast.Var (Short (mlit "a2"))], ast.Var (Short (mlit "max"))], ast.Var (Short (mlit "ord"))], ast.Var (Short (mlit " v6"))])) (ast.Let (some (mlit " v8")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "a2"))], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v7")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "a1"))], ast.Var (Short (mlit "n"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit " v7"))], ast.Var (Short (mlit " v8"))]))))))))))))))))] (mlit "collate_aux")
/- HOL4: ArrayProg_env_35 = write «collate_aux» Array_collate_aux_v empty_env -/
def ArrayProg_env_35 : sem_env v :=
  write (mlit "collate_aux") Array_collate_aux_v empty_env
/- HOL4: Array_collate_v =
  Recclosure
    (merge_env empty_env
       (merge_env ArrayProg_env_35
          (merge_env ArrayProg_env_34
             (merge_env ArrayProg_env_33
                (merge_env ArrayProg_env_32
                   (merge_env ArrayProg_env_31
                      (merge_env ArrayProg_env_30
                         (merge_env ArrayProg_env_29
                            (merge_env ArrayProg_env_28
                               (merge_env ArrayProg_env_27
                                  (merge_env ArrayProg_env_26
                                     (merge_env ArrayProg_env_25
                                        (merge_env ArrayProg_env_24
                                           (merge_env ArrayProg_env_23
                                              (merge_env ArrayProg_env_22
                                                 (merge_env ArrayProg_env_21
                                                    (merge_env ArrayProg_env_20
                                                       (merge_env ArrayProg_env_19
                                                          (merge_env ArrayProg_env_18
                                                             (merge_env ArrayProg_env_17
                                                                (merge_env ArrayProg_env_16
                                                                   (merge_env ArrayProg_env_15
                                                                      (merge_env ArrayProg_env_14
                                                                         (merge_env ArrayProg_env_13
                                                                            (merge_env ArrayProg_env_12
                                                                               (merge_env ArrayProg_env_11
                                                                                  (merge_env ArrayProg_env_10
                                                                                     (merge_env Word8ArrayProg_env_13
                                                                                        init_env))))))))))))))))))))))))))))
    [(«collate»,«f»,
      Fun «a1»
        (Fun «a2»
           (Let (SOME « v1») (App Opapp [Var (Short «length»); Var (Short «a2»)])
              (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «a1»)])
                 (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «<»); Var (Short « v0»)]; Var (Short « v1»)])
                    (If (Var (Short « v2»))
                       (Let (SOME « v4») (Con (SOME (Short «Less»)) [])
                          (Let (SOME « v3») (App Opapp [Var (Short «length»); Var (Short «a1»)])
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «collate_aux»); Var (Short «f»)]; Var (Short «a1»)];
                                          Var (Short «a2»)]; Var (Short « v3»)]; Var (Short « v4»)]; Lit (IntLit 0)])))
                       (Let (SOME « v6») (App Opapp [Var (Short «length»); Var (Short «a1»)])
                          (Let (SOME « v5») (App Opapp [Var (Short «length»); Var (Short «a2»)])
                             (Let (SOME « v7»)
                                (App Opapp [App Opapp [Var (Short «<»); Var (Short « v5»)]; Var (Short « v6»)])
                                (If (Var (Short « v7»))
                                   (Let (SOME « v9») (Con (SOME (Short «Greater»)) [])
                                      (Let (SOME « v8») (App Opapp [Var (Short «length»); Var (Short «a2»)])
                                         (App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp [Var (Short «collate_aux»); Var (Short «f»)];
                                                         Var (Short «a1»)]; Var (Short «a2»)]; Var (Short « v8»)];
                                                Var (Short « v9»)]; Lit (IntLit 0)])))
                                   (Let (SOME « v11») (Con (SOME (Short «Equal»)) [])
                                      (Let (SOME « v10») (App Opapp [Var (Short «length»); Var (Short «a2»)])
                                         (App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp [Var (Short «collate_aux»); Var (Short «f»)];
                                                         Var (Short «a1»)]; Var (Short «a2»)]; Var (Short « v10»)];
                                                Var (Short « v11»)]; Lit (IntLit 0)])))))))))))))] «collate» -/
def Array_collate_v : v :=
  Recclosure (merge_env empty_env (merge_env ArrayProg_env_35 (merge_env ArrayProg_env_34 (merge_env ArrayProg_env_33 (merge_env ArrayProg_env_32 (merge_env ArrayProg_env_31 (merge_env ArrayProg_env_30 (merge_env ArrayProg_env_29 (merge_env ArrayProg_env_28 (merge_env ArrayProg_env_27 (merge_env ArrayProg_env_26 (merge_env ArrayProg_env_25 (merge_env ArrayProg_env_24 (merge_env ArrayProg_env_23 (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))))))))))))))))))))) [((mlit "collate"),(mlit "f"), ast.Fun (mlit "a1") (ast.Fun (mlit "a2") (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "a2"))]) (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "a1"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "<")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Let (some (mlit " v4")) (ast.Con (some (Short (mlit "Less"))) []) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "a1"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "collate_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "a1"))], ast.Var (Short (mlit "a2"))], ast.Var (Short (mlit " v3"))], ast.Var (Short (mlit " v4"))], ast.Lit (ast.IntLit 0)]))) (ast.Let (some (mlit " v6")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "a1"))]) (ast.Let (some (mlit " v5")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "a2"))]) (ast.Let (some (mlit " v7")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "<")), ast.Var (Short (mlit " v5"))], ast.Var (Short (mlit " v6"))]) (ast.If (ast.Var (Short (mlit " v7"))) (ast.Let (some (mlit " v9")) (ast.Con (some (Short (mlit "Greater"))) []) (ast.Let (some (mlit " v8")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "a2"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "collate_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "a1"))], ast.Var (Short (mlit "a2"))], ast.Var (Short (mlit " v8"))], ast.Var (Short (mlit " v9"))], ast.Lit (ast.IntLit 0)]))) (ast.Let (some (mlit " v11")) (ast.Con (some (Short (mlit "Equal"))) []) (ast.Let (some (mlit " v10")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "a2"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "collate_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "a1"))], ast.Var (Short (mlit "a2"))], ast.Var (Short (mlit " v10"))], ast.Var (Short (mlit " v11"))], ast.Lit (ast.IntLit 0)])))))))))))))] (mlit "collate")
/- HOL4: ArrayProg_env_36 = write «collate» Array_collate_v empty_env -/
def ArrayProg_env_36 : sem_env v :=
  write (mlit "collate") Array_collate_v empty_env
/- HOL4: Array_lookup_v =
  Closure
    (merge_env ArrayProg_env_36
       (merge_env ArrayProg_env_35
          (merge_env ArrayProg_env_34
             (merge_env ArrayProg_env_33
                (merge_env ArrayProg_env_32
                   (merge_env ArrayProg_env_31
                      (merge_env ArrayProg_env_30
                         (merge_env ArrayProg_env_29
                            (merge_env ArrayProg_env_28
                               (merge_env ArrayProg_env_27
                                  (merge_env ArrayProg_env_26
                                     (merge_env ArrayProg_env_25
                                        (merge_env ArrayProg_env_24
                                           (merge_env ArrayProg_env_23
                                              (merge_env ArrayProg_env_22
                                                 (merge_env ArrayProg_env_21
                                                    (merge_env ArrayProg_env_20
                                                       (merge_env ArrayProg_env_19
                                                          (merge_env ArrayProg_env_18
                                                             (merge_env ArrayProg_env_17
                                                                (merge_env ArrayProg_env_16
                                                                   (merge_env ArrayProg_env_15
                                                                      (merge_env ArrayProg_env_14
                                                                         (merge_env ArrayProg_env_13
                                                                            (merge_env ArrayProg_env_12
                                                                               (merge_env ArrayProg_env_11
                                                                                  (merge_env ArrayProg_env_10
                                                                                     (merge_env Word8ArrayProg_env_13
                                                                                        init_env))))))))))))))))))))))))))))
    «arr»
    (Fun «default»
       (Fun «n»
          (Handle (App Opapp [App Opapp [Var (Short «sub»); Var (Short «arr»)]; Var (Short «n»)])
             [(Pany,Var (Short «default»))]))) -/
def Array_lookup_v : v :=
  Closure (merge_env ArrayProg_env_36 (merge_env ArrayProg_env_35 (merge_env ArrayProg_env_34 (merge_env ArrayProg_env_33 (merge_env ArrayProg_env_32 (merge_env ArrayProg_env_31 (merge_env ArrayProg_env_30 (merge_env ArrayProg_env_29 (merge_env ArrayProg_env_28 (merge_env ArrayProg_env_27 (merge_env ArrayProg_env_26 (merge_env ArrayProg_env_25 (merge_env ArrayProg_env_24 (merge_env ArrayProg_env_23 (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))))))))))))))))))))) (mlit "arr") (ast.Fun (mlit "default") (ast.Fun (mlit "n") (ast.Handle (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))]) [(ast.Pany,ast.Var (Short (mlit "default")))])))
/- HOL4: ArrayProg_env_37 = write «lookup» Array_lookup_v ArrayProg_env_36 -/
def ArrayProg_env_37 : sem_env v :=
  write (mlit "lookup") Array_lookup_v ArrayProg_env_36
/- HOL4: Array_updateResize_v =
  Closure
    (merge_env ArrayProg_env_37
       (merge_env ArrayProg_env_35
          (merge_env ArrayProg_env_34
             (merge_env ArrayProg_env_33
                (merge_env ArrayProg_env_32
                   (merge_env ArrayProg_env_31
                      (merge_env ArrayProg_env_30
                         (merge_env ArrayProg_env_29
                            (merge_env ArrayProg_env_28
                               (merge_env ArrayProg_env_27
                                  (merge_env ArrayProg_env_26
                                     (merge_env ArrayProg_env_25
                                        (merge_env ArrayProg_env_24
                                           (merge_env ArrayProg_env_23
                                              (merge_env ArrayProg_env_22
                                                 (merge_env ArrayProg_env_21
                                                    (merge_env ArrayProg_env_20
                                                       (merge_env ArrayProg_env_19
                                                          (merge_env ArrayProg_env_18
                                                             (merge_env ArrayProg_env_17
                                                                (merge_env ArrayProg_env_16
                                                                   (merge_env ArrayProg_env_15
                                                                      (merge_env ArrayProg_env_14
                                                                         (merge_env ArrayProg_env_13
                                                                            (merge_env ArrayProg_env_12
                                                                               (merge_env ArrayProg_env_11
                                                                                  (merge_env ArrayProg_env_10
                                                                                     (merge_env Word8ArrayProg_env_13
                                                                                        init_env))))))))))))))))))))))))))))
    «arr»
    (Fun «default»
       (Fun «n»
          (Fun «v»
             (Handle
                (Let NONE
                   (App Opapp
                      [App Opapp [App Opapp [Var (Short «update»); Var (Short «arr»)]; Var (Short «n»)];
                       Var (Short «v»)]) (Var (Short «arr»)))
                [(Pany,
                  Let (SOME « v0») (App Opapp [App Opapp [Var (Short «*»); Lit (IntLit 2)]; Var (Short «n»)])
                    (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «+»); Var (Short « v0»)]; Lit (IntLit 1)])
                       (Let (SOME «arr'»)
                          (App Opapp [App Opapp [Var (Short «array»); Var (Short « v1»)]; Var (Short «default»)])
                          (Let NONE
                             (App Opapp
                                [App Opapp [App Opapp [Var (Short «copy»); Var (Short «arr»)]; Var (Short «arr'»)];
                                 Lit (IntLit 0)])
                             (Let NONE
                                (App Opapp
                                   [App Opapp [App Opapp [Var (Short «update»); Var (Short «arr'»)]; Var (Short «n»)];
                                    Var (Short «v»)]) (Var (Short «arr'»)))))))])))) -/
def Array_updateResize_v : v :=
  Closure (merge_env ArrayProg_env_37 (merge_env ArrayProg_env_35 (merge_env ArrayProg_env_34 (merge_env ArrayProg_env_33 (merge_env ArrayProg_env_32 (merge_env ArrayProg_env_31 (merge_env ArrayProg_env_30 (merge_env ArrayProg_env_29 (merge_env ArrayProg_env_28 (merge_env ArrayProg_env_27 (merge_env ArrayProg_env_26 (merge_env ArrayProg_env_25 (merge_env ArrayProg_env_24 (merge_env ArrayProg_env_23 (merge_env ArrayProg_env_22 (merge_env ArrayProg_env_21 (merge_env ArrayProg_env_20 (merge_env ArrayProg_env_19 (merge_env ArrayProg_env_18 (merge_env ArrayProg_env_17 (merge_env ArrayProg_env_16 (merge_env ArrayProg_env_15 (merge_env ArrayProg_env_14 (merge_env ArrayProg_env_13 (merge_env ArrayProg_env_12 (merge_env ArrayProg_env_11 (merge_env ArrayProg_env_10 (merge_env Word8ArrayProg_env_13 init_env)))))))))))))))))))))))))))) (mlit "arr") (ast.Fun (mlit "default") (ast.Fun (mlit "n") (ast.Fun (mlit "v") (ast.Handle (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "update")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "v"))]) (ast.Var (Short (mlit "arr")))) [(ast.Pany, ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "*")), ast.Lit (ast.IntLit 2)], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit "arr'")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "array")), ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit "default"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "copy")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "arr'"))], ast.Lit (ast.IntLit 0)]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "update")), ast.Var (Short (mlit "arr'"))], ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "v"))]) (ast.Var (Short (mlit "arr'"))))))))]))))
/- HOL4: ArrayProg_env_38 = write «updateResize» Array_updateResize_v ArrayProg_env_37 -/
def ArrayProg_env_38 : sem_env v :=
  write (mlit "updateResize") Array_updateResize_v ArrayProg_env_37
/- HOL4: ArrayProg_env_39 = merge_env ArrayProg_env_38 ArrayProg_env_34 -/
def ArrayProg_env_39 : sem_env v :=
  merge_env ArrayProg_env_38 ArrayProg_env_34
/- HOL4: ArrayProg_env_40 = merge_env ArrayProg_env_39 ArrayProg_env_32 -/
def ArrayProg_env_40 : sem_env v :=
  merge_env ArrayProg_env_39 ArrayProg_env_32
/- HOL4: ArrayProg_env_41 = merge_env ArrayProg_env_40 ArrayProg_env_30 -/
def ArrayProg_env_41 : sem_env v :=
  merge_env ArrayProg_env_40 ArrayProg_env_30
/- HOL4: ArrayProg_env_42 = merge_env ArrayProg_env_41 ArrayProg_env_28 -/
def ArrayProg_env_42 : sem_env v :=
  merge_env ArrayProg_env_41 ArrayProg_env_28
/- HOL4: ArrayProg_env_43 = merge_env ArrayProg_env_42 ArrayProg_env_26 -/
def ArrayProg_env_43 : sem_env v :=
  merge_env ArrayProg_env_42 ArrayProg_env_26
/- HOL4: ArrayProg_env_44 = merge_env ArrayProg_env_43 ArrayProg_env_24 -/
def ArrayProg_env_44 : sem_env v :=
  merge_env ArrayProg_env_43 ArrayProg_env_24
/- HOL4: ArrayProg_env_45 = merge_env ArrayProg_env_44 ArrayProg_env_22 -/
def ArrayProg_env_45 : sem_env v :=
  merge_env ArrayProg_env_44 ArrayProg_env_22
/- HOL4: ArrayProg_env_46 = merge_env ArrayProg_env_45 ArrayProg_env_20 -/
def ArrayProg_env_46 : sem_env v :=
  merge_env ArrayProg_env_45 ArrayProg_env_20
/- HOL4: ArrayProg_env_47 = merge_env ArrayProg_env_46 ArrayProg_env_18 -/
def ArrayProg_env_47 : sem_env v :=
  merge_env ArrayProg_env_46 ArrayProg_env_18
/- HOL4: ArrayProg_env_48 = merge_env ArrayProg_env_47 ArrayProg_env_16 -/
def ArrayProg_env_48 : sem_env v :=
  merge_env ArrayProg_env_47 ArrayProg_env_16
/- HOL4: ArrayProg_env_49 = merge_env ArrayProg_env_48 ArrayProg_env_14 -/
def ArrayProg_env_49 : sem_env v :=
  merge_env ArrayProg_env_48 ArrayProg_env_14
/- HOL4: ArrayProg_env_50 = merge_env ArrayProg_env_49 ArrayProg_env_12 -/
def ArrayProg_env_50 : sem_env v :=
  merge_env ArrayProg_env_49 ArrayProg_env_12
/- HOL4: ArrayProg_env_51 = merge_env ArrayProg_env_50 ArrayProg_env_10 -/
def ArrayProg_env_51 : sem_env v :=
  merge_env ArrayProg_env_50 ArrayProg_env_10
/- HOL4: ArrayProg_env_52 = write_mod «Array» ArrayProg_env_51 Word8ArrayProg_env_13 -/
def ArrayProg_env_52 : sem_env v :=
  write_mod (mlit "Array") ArrayProg_env_51 Word8ArrayProg_env_13


end ArrayProg
