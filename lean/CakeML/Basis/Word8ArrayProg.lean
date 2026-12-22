import CakeML.Basis.Word8Prog

noncomputable section
open Classical
namespace Word8ArrayProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open Word8Prog 
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}


/- HOL4: Word8Array_array_v =
  Closure (merge_env empty_env (merge_env Word8Prog_env_18 init_env)) «x»
    (Fun «y» (App Aw8alloc [Var (Short «x»); Var (Short «y»)])) -/
def Word8Array_array_v : v :=
  Closure (merge_env empty_env (merge_env Word8Prog_env_18 init_env)) (mlit "x") (ast.Fun (mlit "y") (ast.App Aw8alloc [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: Word8ArrayProg_env = write «array» Word8Array_array_v empty_env -/
def Word8ArrayProg_env : sem_env v :=
  write (mlit "array") Word8Array_array_v empty_env
/- HOL4: Word8Array_sub_v =
  Closure (merge_env Word8ArrayProg_env (merge_env Word8Prog_env_18 init_env)) «x»
    (Fun «y» (App Aw8sub [Var (Short «x»); Var (Short «y»)])) -/
def Word8Array_sub_v : v :=
  Closure (merge_env Word8ArrayProg_env (merge_env Word8Prog_env_18 init_env)) (mlit "x") (ast.Fun (mlit "y") (ast.App Aw8sub [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: Word8ArrayProg_env_0 = write «sub» Word8Array_sub_v Word8ArrayProg_env -/
def Word8ArrayProg_env_0 : sem_env v :=
  write (mlit "sub") Word8Array_sub_v Word8ArrayProg_env
/- HOL4: Word8Array_scanEq_v =
  Closure (merge_env Word8ArrayProg_env_0 (merge_env Word8Prog_env_18 init_env)) «start»
    (Fun «stop»
       (Fun «w» (Fun «a» (App Aw8ScanEq [Var (Short «start»); Var (Short «stop»); Var (Short «w»); Var (Short «a»)])))) -/
def Word8Array_scanEq_v : v :=
  Closure (merge_env Word8ArrayProg_env_0 (merge_env Word8Prog_env_18 init_env)) (mlit "start") (ast.Fun (mlit "stop") (ast.Fun (mlit "w") (ast.Fun (mlit "a") (ast.App Aw8ScanEq [ast.Var (Short (mlit "start")), ast.Var (Short (mlit "stop")), ast.Var (Short (mlit "w")), ast.Var (Short (mlit "a"))]))))
/- HOL4: Word8ArrayProg_env_1 = write «scanEq» Word8Array_scanEq_v Word8ArrayProg_env_0 -/
def Word8ArrayProg_env_1 : sem_env v :=
  write (mlit "scanEq") Word8Array_scanEq_v Word8ArrayProg_env_0
/- HOL4: Word8Array_scanNeq_v =
  Closure (merge_env Word8ArrayProg_env_1 (merge_env Word8Prog_env_18 init_env)) «start»
    (Fun «stop»
       (Fun «w» (Fun «a» (App Aw8ScanNeq [Var (Short «start»); Var (Short «stop»); Var (Short «w»); Var (Short «a»)])))) -/
def Word8Array_scanNeq_v : v :=
  Closure (merge_env Word8ArrayProg_env_1 (merge_env Word8Prog_env_18 init_env)) (mlit "start") (ast.Fun (mlit "stop") (ast.Fun (mlit "w") (ast.Fun (mlit "a") (ast.App Aw8ScanNeq [ast.Var (Short (mlit "start")), ast.Var (Short (mlit "stop")), ast.Var (Short (mlit "w")), ast.Var (Short (mlit "a"))]))))
/- HOL4: Word8ArrayProg_env_2 = write «scanNeq» Word8Array_scanNeq_v Word8ArrayProg_env_1 -/
def Word8ArrayProg_env_2 : sem_env v :=
  write (mlit "scanNeq") Word8Array_scanNeq_v Word8ArrayProg_env_1
/- HOL4: Word8Array_subBit_v =
  Closure (merge_env Word8ArrayProg_env_2 (merge_env Word8Prog_env_18 init_env)) «x»
    (Fun «y» (App Aw8subBit [Var (Short «x»); Var (Short «y»)])) -/
def Word8Array_subBit_v : v :=
  Closure (merge_env Word8ArrayProg_env_2 (merge_env Word8Prog_env_18 init_env)) (mlit "x") (ast.Fun (mlit "y") (ast.App Aw8subBit [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y"))]))
/- HOL4: Word8ArrayProg_env_3 = write «subBit» Word8Array_subBit_v Word8ArrayProg_env_2 -/
def Word8ArrayProg_env_3 : sem_env v :=
  write (mlit "subBit") Word8Array_subBit_v Word8ArrayProg_env_2
/- HOL4: Word8Array_length_v =
  Closure (merge_env Word8ArrayProg_env_3 (merge_env Word8Prog_env_18 init_env)) «x» (App Aw8length [Var (Short «x»)]) -/
def Word8Array_length_v : v :=
  Closure (merge_env Word8ArrayProg_env_3 (merge_env Word8Prog_env_18 init_env)) (mlit "x") (ast.App Aw8length [ast.Var (Short (mlit "x"))])
/- HOL4: Word8ArrayProg_env_4 = write «length» Word8Array_length_v Word8ArrayProg_env_3 -/
def Word8ArrayProg_env_4 : sem_env v :=
  write (mlit "length") Word8Array_length_v Word8ArrayProg_env_3
/- HOL4: Word8Array_update_v =
  Closure (merge_env Word8ArrayProg_env_4 (merge_env Word8Prog_env_18 init_env)) «x»
    (Fun «y» (Fun «z» (App Aw8update [Var (Short «x»); Var (Short «y»); Var (Short «z»)]))) -/
def Word8Array_update_v : v :=
  Closure (merge_env Word8ArrayProg_env_4 (merge_env Word8Prog_env_18 init_env)) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "z") (ast.App Aw8update [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "z"))])))
/- HOL4: Word8ArrayProg_env_5 = write «update» Word8Array_update_v Word8ArrayProg_env_4 -/
def Word8ArrayProg_env_5 : sem_env v :=
  write (mlit "update") Word8Array_update_v Word8ArrayProg_env_4
/- HOL4: Word8Array_updateBit_v =
  Closure (merge_env Word8ArrayProg_env_5 (merge_env Word8Prog_env_18 init_env)) «x»
    (Fun «y» (Fun «z» (App Aw8updateBit [Var (Short «x»); Var (Short «y»); Var (Short «z»)]))) -/
def Word8Array_updateBit_v : v :=
  Closure (merge_env Word8ArrayProg_env_5 (merge_env Word8Prog_env_18 init_env)) (mlit "x") (ast.Fun (mlit "y") (ast.Fun (mlit "z") (ast.App Aw8updateBit [ast.Var (Short (mlit "x")), ast.Var (Short (mlit "y")), ast.Var (Short (mlit "z"))])))
/- HOL4: Word8ArrayProg_env_6 = write «updateBit» Word8Array_updateBit_v Word8ArrayProg_env_5 -/
def Word8ArrayProg_env_6 : sem_env v :=
  write (mlit "updateBit") Word8Array_updateBit_v Word8ArrayProg_env_5
/- HOL4: Word8Array_copy_v =
  Closure (merge_env Word8ArrayProg_env_6 (merge_env Word8Prog_env_18 init_env)) «src»
    (Fun «srcoff»
       (Fun «len»
          (Fun «dst»
             (Fun «dstoff»
                (App CopyAw8Aw8
                   [Var (Short «src»); Var (Short «srcoff»); Var (Short «len»); Var (Short «dst»); Var (Short «dstoff»)]))))) -/
def Word8Array_copy_v : v :=
  Closure (merge_env Word8ArrayProg_env_6 (merge_env Word8Prog_env_18 init_env)) (mlit "src") (ast.Fun (mlit "srcoff") (ast.Fun (mlit "len") (ast.Fun (mlit "dst") (ast.Fun (mlit "dstoff") (ast.App CopyAw8Aw8 [ast.Var (Short (mlit "src")), ast.Var (Short (mlit "srcoff")), ast.Var (Short (mlit "len")), ast.Var (Short (mlit "dst")), ast.Var (Short (mlit "dstoff"))])))))
/- HOL4: Word8ArrayProg_env_7 = write «copy» Word8Array_copy_v Word8ArrayProg_env_6 -/
def Word8ArrayProg_env_7 : sem_env v :=
  write (mlit "copy") Word8Array_copy_v Word8ArrayProg_env_6
/- HOL4: Word8Array_copyVec_v =
  Closure (merge_env Word8ArrayProg_env_7 (merge_env Word8Prog_env_18 init_env)) «src»
    (Fun «srcoff»
       (Fun «len»
          (Fun «dst»
             (Fun «dstoff»
                (App CopyStrAw8
                   [Var (Short «src»); Var (Short «srcoff»); Var (Short «len»); Var (Short «dst»); Var (Short «dstoff»)]))))) -/
def Word8Array_copyVec_v : v :=
  Closure (merge_env Word8ArrayProg_env_7 (merge_env Word8Prog_env_18 init_env)) (mlit "src") (ast.Fun (mlit "srcoff") (ast.Fun (mlit "len") (ast.Fun (mlit "dst") (ast.Fun (mlit "dstoff") (ast.App CopyStrAw8 [ast.Var (Short (mlit "src")), ast.Var (Short (mlit "srcoff")), ast.Var (Short (mlit "len")), ast.Var (Short (mlit "dst")), ast.Var (Short (mlit "dstoff"))])))))
/- HOL4: Word8ArrayProg_env_8 = write «copyVec» Word8Array_copyVec_v Word8ArrayProg_env_7 -/
def Word8ArrayProg_env_8 : sem_env v :=
  write (mlit "copyVec") Word8Array_copyVec_v Word8ArrayProg_env_7
/- HOL4: Word8Array_substring_v =
  Closure (merge_env Word8ArrayProg_env_8 (merge_env Word8Prog_env_18 init_env)) «src»
    (Fun «srcoff» (Fun «len» (App CopyAw8Str [Var (Short «src»); Var (Short «srcoff»); Var (Short «len»)]))) -/
def Word8Array_substring_v : v :=
  Closure (merge_env Word8ArrayProg_env_8 (merge_env Word8Prog_env_18 init_env)) (mlit "src") (ast.Fun (mlit "srcoff") (ast.Fun (mlit "len") (ast.App CopyAw8Str [ast.Var (Short (mlit "src")), ast.Var (Short (mlit "srcoff")), ast.Var (Short (mlit "len"))])))
/- HOL4: Word8ArrayProg_env_9 = write «substring» Word8Array_substring_v Word8ArrayProg_env_8 -/
def Word8ArrayProg_env_9 : sem_env v :=
  write (mlit "substring") Word8Array_substring_v Word8ArrayProg_env_8
/- HOL4: Word8Array_findi_aux_v =
  Recclosure (merge_env empty_env (merge_env Word8ArrayProg_env_9 (merge_env Word8Prog_env_18 init_env)))
    [(«findi_aux»,«f»,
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
                                (Let (SOME « v4») (Con NONE [Var (Short «n»); Var (Short « v3»)])
                                   (Con (SOME (Short «Some»)) [Var (Short « v4»)])))
                             (Let (SOME « v5»)
                                (App Opapp [App Opapp [Var (Short «+»); Var (Short «n»)]; Lit (IntLit 1)])
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «findi_aux»); Var (Short «f»)]; Var (Short «arr»)];
                                       Var (Short «max»)]; Var (Short « v5»)]))))))))))] «findi_aux» -/
def Word8Array_findi_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env Word8ArrayProg_env_9 (merge_env Word8Prog_env_18 init_env))) [((mlit "findi_aux"),(mlit "f"), ast.Fun (mlit "arr") (ast.Fun (mlit "max") (ast.Fun (mlit "n") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "max"))]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con (some (Short (mlit "None"))) []) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit " v1"))]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "sub")), ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v4")) (ast.Con none [ast.Var (Short (mlit "n")), ast.Var (Short (mlit " v3"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit " v4"))]))) (ast.Let (some (mlit " v5")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "findi_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "max"))], ast.Var (Short (mlit " v5"))]))))))))))] (mlit "findi_aux")
/- HOL4: Word8ArrayProg_env_10 = write «findi_aux» Word8Array_findi_aux_v empty_env -/
def Word8ArrayProg_env_10 : sem_env v :=
  write (mlit "findi_aux") Word8Array_findi_aux_v empty_env
/- HOL4: Word8Array_findi_v =
  Recclosure
    (merge_env empty_env
       (merge_env Word8ArrayProg_env_10 (merge_env Word8ArrayProg_env_9 (merge_env Word8Prog_env_18 init_env))))
    [(«findi»,«f»,
      Fun «arr»
        (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «arr»)])
           (App Opapp
              [App Opapp
                 [App Opapp [App Opapp [Var (Short «findi_aux»); Var (Short «f»)]; Var (Short «arr»)];
                  Var (Short « v0»)]; Lit (IntLit 0)])))] «findi» -/
def Word8Array_findi_v : v :=
  Recclosure (merge_env empty_env (merge_env Word8ArrayProg_env_10 (merge_env Word8ArrayProg_env_9 (merge_env Word8Prog_env_18 init_env)))) [((mlit "findi"),(mlit "f"), ast.Fun (mlit "arr") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "arr"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "findi_aux")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 0)])))] (mlit "findi")
/- HOL4: Word8ArrayProg_env_11 = write «findi» Word8Array_findi_v empty_env -/
def Word8ArrayProg_env_11 : sem_env v :=
  write (mlit "findi") Word8Array_findi_v empty_env
/- HOL4: Word8ArrayProg_env_12 = merge_env Word8ArrayProg_env_11 Word8ArrayProg_env_9 -/
def Word8ArrayProg_env_12 : sem_env v :=
  merge_env Word8ArrayProg_env_11 Word8ArrayProg_env_9
/- HOL4: Word8ArrayProg_env_13 = write_mod «Word8Array» Word8ArrayProg_env_12 Word8Prog_env_18 -/
def Word8ArrayProg_env_13 : sem_env v :=
  write_mod (mlit "Word8Array") Word8ArrayProg_env_12 Word8Prog_env_18


end Word8ArrayProg
