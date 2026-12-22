import CakeML.Basis.SetProg

noncomputable section
open Classical
namespace HashtableProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open SetProg  CharProg
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: hashtable_con_stamp = OPTION_MAP SND (SOME (4,TypeStamp «Hashtable» 12 0)) -/
def hashtable_con_stamp := some (TypeStamp (mlit "Hashtable") 12 0)
/- HOL4: HashtableProg_env = write_cons «Hashtable» (4,TypeStamp «Hashtable» 12 0) empty_env -/
def HashtableProg_env : sem_env v :=
  write_cons (mlit "Hashtable") (4,TypeStamp (mlit "Hashtable") 12 0) empty_env
/- HOL4: Hashtable_delete_v =
  Recclosure
    (merge_env empty_env (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env))))
    [(«delete»,«ht»,
      Fun «k»
        (Mat (Var (Short «ht»))
           [(Pcon (SOME (Short «Hashtable»)) [Pvar «usedRef»; Pvar «bucketsRef»; Pvar «hf»; Pany],
             Let (SOME «buckets») (App Opapp [Var (Short «!»); Var (Short «bucketsRef»)])
               (Let (SOME « v1») (App Opapp [Var (Long «Array» (Short «length»)); Var (Short «buckets»)])
                  (Let (SOME « v0») (App Opapp [Var (Short «hf»); Var (Short «k»)])
                     (Let (SOME «index»)
                        (App Opapp [App Opapp [Var (Short «mod»); Var (Short « v0»)]; Var (Short « v1»)])
                        (Let (SOME «bucket»)
                           (App Opapp
                              [App Opapp [Var (Long «Array» (Short «sub»)); Var (Short «buckets»)]; Var (Short «index»)])
                           (Let (SOME «newBucket»)
                              (App Opapp
                                 [App Opapp [Var (Long «Map» (Short «delete»)); Var (Short «bucket»)]; Var (Short «k»)])
                              (Let NONE
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Long «Array» (Short «update»)); Var (Short «buckets»)];
                                        Var (Short «index»)]; Var (Short «newBucket»)])
                                 (Let (SOME « v2») (App Opapp [Var (Long «Map» (Short «null»)); Var (Short «bucket»)])
                                    (Let (SOME « v3») (App Opapp [Var (Short «not»); Var (Short « v2»)])
                                       (Let (SOME « v5»)
                                          (Log Andalso (Var (Short « v3»))
                                             (App Opapp [Var (Long «Map» (Short «null»)); Var (Short «newBucket»)]))
                                          (Let (SOME « v9»)
                                             (Log Andalso (Var (Short « v5»))
                                                (Let (SOME « v8») (App Opapp [Var (Short «!»); Var (Short «usedRef»)])
                                                   (App Opapp
                                                      [App Opapp [Var (Short «<»); Lit (IntLit 0)]; Var (Short « v8»)])))
                                             (If (Var (Short « v9»))
                                                (Let (SOME « v10») (App Opapp [Var (Short «!»); Var (Short «usedRef»)])
                                                   (Let (SOME « v11»)
                                                      (App Opapp
                                                         [App Opapp [Var (Short «-»); Var (Short « v10»)];
                                                          Lit (IntLit 1)])
                                                      (App Opapp
                                                         [App Opapp [Var (Short «:=»); Var (Short «usedRef»)];
                                                          Var (Short « v11»)]))) (Con NONE [])))))))))))))]))] «delete» -/
def Hashtable_delete_v : v :=
  Recclosure (merge_env empty_env (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env)))) [((mlit "delete"),(mlit "ht"), ast.Fun (mlit "k") (ast.Mat (ast.Var (Short (mlit "ht"))) [(ast.Pcon (some (Short (mlit "Hashtable"))) [ast.Pvar (mlit "usedRef"), ast.Pvar (mlit "bucketsRef"), ast.Pvar (mlit "hf"), ast.Pany], ast.Let (some (mlit "buckets")) (ast.App Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "bucketsRef"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Long (mlit "Array") (Short (mlit "length"))), ast.Var (Short (mlit "buckets"))]) (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "hf")), ast.Var (Short (mlit "k"))]) (ast.Let (some (mlit "index")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "mod")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit "bucket")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Array") (Short (mlit "sub"))), ast.Var (Short (mlit "buckets"))], ast.Var (Short (mlit "index"))]) (ast.Let (some (mlit "newBucket")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Map") (Short (mlit "delete"))), ast.Var (Short (mlit "bucket"))], ast.Var (Short (mlit "k"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Array") (Short (mlit "update"))), ast.Var (Short (mlit "buckets"))], ast.Var (Short (mlit "index"))], ast.Var (Short (mlit "newBucket"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.Var (Long (mlit "Map") (Short (mlit "null"))), ast.Var (Short (mlit "bucket"))]) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.Var (Short (mlit "not")), ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v5")) (ast.Log Andalso (ast.Var (Short (mlit " v3"))) (ast.App Opapp [ast.Var (Long (mlit "Map") (Short (mlit "null"))), ast.Var (Short (mlit "newBucket"))])) (ast.Let (some (mlit " v9")) (ast.Log Andalso (ast.Var (Short (mlit " v5"))) (ast.Let (some (mlit " v8")) (ast.App Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "usedRef"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "<")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit " v8"))]))) (ast.If (ast.Var (Short (mlit " v9"))) (ast.Let (some (mlit " v10")) (ast.App Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "usedRef"))]) (ast.Let (some (mlit " v11")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit " v10"))], ast.Lit (ast.IntLit 1)]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "usedRef"))], ast.Var (Short (mlit " v11"))]))) (ast.Con none [])))))))))))))]))] (mlit "delete")
/- HOL4: HashtableProg_env_0 = write «delete» Hashtable_delete_v empty_env -/
def HashtableProg_env_0 : sem_env v :=
  write (mlit "delete") Hashtable_delete_v empty_env
/- HOL4: Hashtable_lookup_v =
  Recclosure
    (merge_env HashtableProg_env_0
       (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env))))
    [(«lookup»,«ht»,
      Fun «k»
        (Mat (Var (Short «ht»))
           [(Pcon (SOME (Short «Hashtable»)) [Pvar «usedRef»; Pvar «bucketsRef»; Pvar «hf»; Pvar «cmp»],
             Let (SOME «buckets») (App Opapp [Var (Short «!»); Var (Short «bucketsRef»)])
               (Let (SOME « v1») (App Opapp [Var (Long «Array» (Short «length»)); Var (Short «buckets»)])
                  (Let (SOME « v0») (App Opapp [Var (Short «hf»); Var (Short «k»)])
                     (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «mod»); Var (Short « v0»)]; Var (Short « v1»)])
                        (Let (SOME «bucket»)
                           (App Opapp
                              [App Opapp [Var (Long «Array» (Short «sub»)); Var (Short «buckets»)]; Var (Short « v2»)])
                           (App Opapp
                              [App Opapp [Var (Long «Map» (Short «lookup»)); Var (Short «bucket»)]; Var (Short «k»)]))))))]))]
    «lookup» -/
def Hashtable_lookup_v : v :=
  Recclosure (merge_env HashtableProg_env_0 (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env)))) [((mlit "lookup"),(mlit "ht"), ast.Fun (mlit "k") (ast.Mat (ast.Var (Short (mlit "ht"))) [(ast.Pcon (some (Short (mlit "Hashtable"))) [ast.Pvar (mlit "usedRef"), ast.Pvar (mlit "bucketsRef"), ast.Pvar (mlit "hf"), ast.Pvar (mlit "cmp")], ast.Let (some (mlit "buckets")) (ast.App Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "bucketsRef"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Long (mlit "Array") (Short (mlit "length"))), ast.Var (Short (mlit "buckets"))]) (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "hf")), ast.Var (Short (mlit "k"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "mod")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit "bucket")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Array") (Short (mlit "sub"))), ast.Var (Short (mlit "buckets"))], ast.Var (Short (mlit " v2"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Map") (Short (mlit "lookup"))), ast.Var (Short (mlit "bucket"))], ast.Var (Short (mlit "k"))]))))))]))] (mlit "lookup")
/- HOL4: HashtableProg_env_1 = write «lookup» Hashtable_lookup_v HashtableProg_env_0 -/
def HashtableProg_env_1 : sem_env v :=
  write (mlit "lookup") Hashtable_lookup_v HashtableProg_env_0
/- HOL4: Hashtable_toAscList_v =
  Recclosure
    (merge_env HashtableProg_env_1
       (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env))))
    [(«toAscList»,«ht»,
      Mat (Var (Short «ht»))
        [(Pcon (SOME (Short «Hashtable»)) [Pany; Pvar «bucketsRef»; Pany; Pvar «cmp»],
          Let (SOME « v1») (App Opapp [Var (Short «!»); Var (Short «bucketsRef»)])
            (Let (SOME « v0») (App Opapp [Var (Long «Map» (Short «empty»)); Var (Short «cmp»)])
               (Let (SOME « v2»)
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Long «Array» (Short «foldr»)); Var (Long «Map» (Short «union»))];
                         Var (Short « v0»)]; Var (Short « v1»)])
                  (App Opapp [Var (Long «Map» (Short «toAscList»)); Var (Short « v2»)]))))])] «toAscList» -/
def Hashtable_toAscList_v : v :=
  Recclosure (merge_env HashtableProg_env_1 (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env)))) [((mlit "toAscList"),(mlit "ht"), ast.Mat (ast.Var (Short (mlit "ht"))) [(ast.Pcon (some (Short (mlit "Hashtable"))) [ast.Pany, ast.Pvar (mlit "bucketsRef"), ast.Pany, ast.Pvar (mlit "cmp")], ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "bucketsRef"))]) (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Long (mlit "Map") (Short (mlit "empty"))), ast.Var (Short (mlit "cmp"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Array") (Short (mlit "foldr"))), ast.Var (Long (mlit "Map") (Short (mlit "union")))], ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.App Opapp [ast.Var (Long (mlit "Map") (Short (mlit "toAscList"))), ast.Var (Short (mlit " v2"))]))))])] (mlit "toAscList")
/- HOL4: HashtableProg_env_2 = write «toAscList» Hashtable_toAscList_v HashtableProg_env_1 -/
def HashtableProg_env_2 : sem_env v :=
  write (mlit "toAscList") Hashtable_toAscList_v HashtableProg_env_1
/- HOL4: Hashtable_size_v =
  Recclosure
    (merge_env HashtableProg_env_2
       (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env))))
    [(«size»,«ht»,
      Mat (Var (Short «ht»))
        [(Pcon (SOME (Short «Hashtable»)) [Pvar «usedRef»; Pvar «bucketsRef»; Pvar «hf»; Pvar «cmp»],
          App Opapp [Var (Short «!»); Var (Short «usedRef»)])])] «size» -/
def Hashtable_size_v : v :=
  Recclosure (merge_env HashtableProg_env_2 (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env)))) [((mlit "size"),(mlit "ht"), ast.Mat (ast.Var (Short (mlit "ht"))) [(ast.Pcon (some (Short (mlit "Hashtable"))) [ast.Pvar (mlit "usedRef"), ast.Pvar (mlit "bucketsRef"), ast.Pvar (mlit "hf"), ast.Pvar (mlit "cmp")], ast.App Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "usedRef"))])])] (mlit "size")
/- HOL4: HashtableProg_env_3 = write «size» Hashtable_size_v HashtableProg_env_2 -/
def HashtableProg_env_3 : sem_env v :=
  write (mlit "size") Hashtable_size_v HashtableProg_env_2
/- HOL4: Hashtable_initBuckets_v =
  Recclosure
    (merge_env empty_env
       (merge_env HashtableProg_env_3
          (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env)))))
    [(«initBuckets»,«n»,
      Fun «cmp»
        (Let (SOME « v0») (App Opapp [Var (Long «Map» (Short «empty»)); Var (Short «cmp»)])
           (App Opapp [App Opapp [Var (Long «Array» (Short «array»)); Var (Short «n»)]; Var (Short « v0»)])))]
    «initBuckets» -/
def Hashtable_initBuckets_v : v :=
  Recclosure (merge_env empty_env (merge_env HashtableProg_env_3 (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env))))) [((mlit "initBuckets"),(mlit "n"), ast.Fun (mlit "cmp") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Long (mlit "Map") (Short (mlit "empty"))), ast.Var (Short (mlit "cmp"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Array") (Short (mlit "array"))), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit " v0"))])))] (mlit "initBuckets")
/- HOL4: HashtableProg_env_4 = write «initBuckets» Hashtable_initBuckets_v empty_env -/
def HashtableProg_env_4 : sem_env v :=
  write (mlit "initBuckets") Hashtable_initBuckets_v empty_env
/- HOL4: Hashtable_empty_v =
  Recclosure
    (merge_env empty_env
       (merge_env HashtableProg_env_4
          (merge_env HashtableProg_env_3
             (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env))))))
    [(«empty»,«size»,
      Fun «hf»
        (Fun «cmp»
           (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «<»); Var (Short «size»)]; Lit (IntLit 1)])
              (Let (SOME « v2») (If (Var (Short « v1»)) (Lit (IntLit 1)) (Var (Short «size»)))
                 (Let (SOME « v3»)
                    (App Opapp [App Opapp [Var (Short «initBuckets»); Var (Short « v2»)]; Var (Short «cmp»)])
                    (Let (SOME « v4») (App Opref [Var (Short « v3»)])
                       (Let (SOME « v0») (App Opref [Lit (IntLit 0)])
                          (Con (SOME (Short «Hashtable»))
                             [Var (Short « v0»); Var (Short « v4»); Var (Short «hf»); Var (Short «cmp»)]))))))))]
    «empty» -/
def Hashtable_empty_v : v :=
  Recclosure (merge_env empty_env (merge_env HashtableProg_env_4 (merge_env HashtableProg_env_3 (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env)))))) [((mlit "empty"),(mlit "size"), ast.Fun (mlit "hf") (ast.Fun (mlit "cmp") (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "<")), ast.Var (Short (mlit "size"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v2")) (ast.If (ast.Var (Short (mlit " v1"))) (ast.Lit (ast.IntLit 1)) (ast.Var (Short (mlit "size")))) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "initBuckets")), ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit "cmp"))]) (ast.Let (some (mlit " v4")) (ast.App Opref [ast.Var (Short (mlit " v3"))]) (ast.Let (some (mlit " v0")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "Hashtable"))) [ast.Var (Short (mlit " v0")), ast.Var (Short (mlit " v4")), ast.Var (Short (mlit "hf")), ast.Var (Short (mlit "cmp"))]))))))))] (mlit "empty")
/- HOL4: HashtableProg_env_5 = write «empty» Hashtable_empty_v empty_env -/
def HashtableProg_env_5 : sem_env v :=
  write (mlit "empty") Hashtable_empty_v empty_env
/- HOL4: Hashtable_clear_v =
  Recclosure
    (merge_env HashtableProg_env_5
       (merge_env HashtableProg_env_4
          (merge_env HashtableProg_env_3
             (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env))))))
    [(«clear»,«ht»,
      Mat (Var (Short «ht»))
        [(Pcon (SOME (Short «Hashtable»)) [Pvar «usedRef»; Pvar «bucketsRef»; Pany; Pvar «cmp»],
          Let (SOME « v0») (App Opapp [Var (Short «!»); Var (Short «bucketsRef»)])
            (Let (SOME « v1») (App Opapp [Var (Long «Array» (Short «length»)); Var (Short « v0»)])
               (Let (SOME « v2»)
                  (App Opapp [App Opapp [Var (Short «initBuckets»); Var (Short « v1»)]; Var (Short «cmp»)])
                  (Let NONE (App Opapp [App Opapp [Var (Short «:=»); Var (Short «bucketsRef»)]; Var (Short « v2»)])
                     (Let (SOME « v3») (App Opapp [Var (Short «!»); Var (Short «usedRef»)])
                        (Let (SOME « v4») (App Opapp [App Opapp [Var (Short «*»); Var (Short « v3»)]; Lit (IntLit 0)])
                           (App Opapp [App Opapp [Var (Short «:=»); Var (Short «usedRef»)]; Var (Short « v4»)])))))))])]
    «clear» -/
def Hashtable_clear_v : v :=
  Recclosure (merge_env HashtableProg_env_5 (merge_env HashtableProg_env_4 (merge_env HashtableProg_env_3 (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env)))))) [((mlit "clear"),(mlit "ht"), ast.Mat (ast.Var (Short (mlit "ht"))) [(ast.Pcon (some (Short (mlit "Hashtable"))) [ast.Pvar (mlit "usedRef"), ast.Pvar (mlit "bucketsRef"), ast.Pany, ast.Pvar (mlit "cmp")], ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "bucketsRef"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Long (mlit "Array") (Short (mlit "length"))), ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "initBuckets")), ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit "cmp"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "bucketsRef"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "usedRef"))]) (ast.Let (some (mlit " v4")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "*")), ast.Var (Short (mlit " v3"))], ast.Lit (ast.IntLit 0)]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "usedRef"))], ast.Var (Short (mlit " v4"))])))))))])] (mlit "clear")
/- HOL4: HashtableProg_env_6 = write «clear» Hashtable_clear_v HashtableProg_env_5 -/
def HashtableProg_env_6 : sem_env v :=
  write (mlit "clear") Hashtable_clear_v HashtableProg_env_5
/- HOL4: Hashtable_staticInsert_v =
  Recclosure
    (merge_env empty_env
       (merge_env HashtableProg_env_6
          (merge_env HashtableProg_env_4
             (merge_env HashtableProg_env_3
                (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env)))))))
    [(«staticInsert»,«ht»,
      Fun «k»
        (Fun «v»
           (Mat (Var (Short «ht»))
              [(Pcon (SOME (Short «Hashtable»)) [Pvar «usedRef»; Pvar «bucketsRef»; Pvar «hf»; Pvar «cmp»],
                Let (SOME «buckets») (App Opapp [Var (Short «!»); Var (Short «bucketsRef»)])
                  (Let (SOME « v1») (App Opapp [Var (Long «Array» (Short «length»)); Var (Short «buckets»)])
                     (Let (SOME « v0») (App Opapp [Var (Short «hf»); Var (Short «k»)])
                        (Let (SOME «index»)
                           (App Opapp [App Opapp [Var (Short «mod»); Var (Short « v0»)]; Var (Short « v1»)])
                           (Let (SOME «bucket»)
                              (App Opapp
                                 [App Opapp [Var (Long «Array» (Short «sub»)); Var (Short «buckets»)];
                                  Var (Short «index»)])
                              (Let (SOME « v2»)
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Long «Map» (Short «insert»)); Var (Short «bucket»)];
                                        Var (Short «k»)]; Var (Short «v»)])
                                 (Let NONE
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Long «Array» (Short «update»)); Var (Short «buckets»)];
                                           Var (Short «index»)]; Var (Short « v2»)])
                                    (Let (SOME « v3»)
                                       (App Opapp [Var (Long «Map» (Short «null»)); Var (Short «bucket»)])
                                       (If (Var (Short « v3»))
                                          (Let (SOME « v4») (App Opapp [Var (Short «!»); Var (Short «usedRef»)])
                                             (Let (SOME « v5»)
                                                (App Opapp
                                                   [App Opapp [Var (Short «+»); Var (Short « v4»)]; Lit (IntLit 1)])
                                                (App Opapp
                                                   [App Opapp [Var (Short «:=»); Var (Short «usedRef»)];
                                                    Var (Short « v5»)]))) (Con NONE []))))))))))])))] «staticInsert» -/
def Hashtable_staticInsert_v : v :=
  Recclosure (merge_env empty_env (merge_env HashtableProg_env_6 (merge_env HashtableProg_env_4 (merge_env HashtableProg_env_3 (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env))))))) [((mlit "staticInsert"),(mlit "ht"), ast.Fun (mlit "k") (ast.Fun (mlit "v") (ast.Mat (ast.Var (Short (mlit "ht"))) [(ast.Pcon (some (Short (mlit "Hashtable"))) [ast.Pvar (mlit "usedRef"), ast.Pvar (mlit "bucketsRef"), ast.Pvar (mlit "hf"), ast.Pvar (mlit "cmp")], ast.Let (some (mlit "buckets")) (ast.App Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "bucketsRef"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.Var (Long (mlit "Array") (Short (mlit "length"))), ast.Var (Short (mlit "buckets"))]) (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "hf")), ast.Var (Short (mlit "k"))]) (ast.Let (some (mlit "index")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "mod")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit "bucket")) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Array") (Short (mlit "sub"))), ast.Var (Short (mlit "buckets"))], ast.Var (Short (mlit "index"))]) (ast.Let (some (mlit " v2")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Map") (Short (mlit "insert"))), ast.Var (Short (mlit "bucket"))], ast.Var (Short (mlit "k"))], ast.Var (Short (mlit "v"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "Array") (Short (mlit "update"))), ast.Var (Short (mlit "buckets"))], ast.Var (Short (mlit "index"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.Var (Long (mlit "Map") (Short (mlit "null"))), ast.Var (Short (mlit "bucket"))]) (ast.If (ast.Var (Short (mlit " v3"))) (ast.Let (some (mlit " v4")) (ast.App Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "usedRef"))]) (ast.Let (some (mlit " v5")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit " v4"))], ast.Lit (ast.IntLit 1)]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "usedRef"))], ast.Var (Short (mlit " v5"))]))) (ast.Con none []))))))))))])))] (mlit "staticInsert")
/- HOL4: HashtableProg_env_7 = write «staticInsert» Hashtable_staticInsert_v empty_env -/
def HashtableProg_env_7 : sem_env v :=
  write (mlit "staticInsert") Hashtable_staticInsert_v empty_env
/- HOL4: Hashtable_insertList_v =
  Recclosure
    (merge_env empty_env
       (merge_env empty_env
          (merge_env HashtableProg_env_7
             (merge_env HashtableProg_env_6
                (merge_env HashtableProg_env_4
                   (merge_env HashtableProg_env_3
                      (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env)))))))))
    [(«insertList»,«ht»,
      Fun «l»
        (Let (SOME « v0»)
           (Fun «»
              (Mat (Var (Short «»))
                 [(Pcon NONE [Pvar «k»; Pvar «v»],
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «staticInsert»); Var (Short «ht»)]; Var (Short «k»)];
                      Var (Short «v»)])]))
           (App Opapp [App Opapp [Var (Long «List» (Short «app»)); Var (Short « v0»)]; Var (Short «l»)])))] «insertList» -/
def Hashtable_insertList_v : v :=
  Recclosure (merge_env empty_env (merge_env empty_env (merge_env HashtableProg_env_7 (merge_env HashtableProg_env_6 (merge_env HashtableProg_env_4 (merge_env HashtableProg_env_3 (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env))))))))) [((mlit "insertList"),(mlit "ht"), ast.Fun (mlit "l") (ast.Let (some (mlit " v0")) (ast.Fun (mlit "") (ast.Mat (ast.Var (Short (mlit ""))) [(ast.Pcon none [ast.Pvar (mlit "k"), ast.Pvar (mlit "v")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "staticInsert")), ast.Var (Short (mlit "ht"))], ast.Var (Short (mlit "k"))], ast.Var (Short (mlit "v"))])])) (ast.App Opapp [ast.App Opapp [ast.Var (Long (mlit "List") (Short (mlit "app"))), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit "l"))])))] (mlit "insertList")
/- HOL4: HashtableProg_env_8 = write «insertList» Hashtable_insertList_v empty_env -/
def HashtableProg_env_8 : sem_env v :=
  write (mlit "insertList") Hashtable_insertList_v empty_env
/- HOL4: Hashtable_doubleCapacity_v =
  Recclosure
    (merge_env HashtableProg_env_8
       (merge_env empty_env
          (merge_env HashtableProg_env_7
             (merge_env HashtableProg_env_6
                (merge_env HashtableProg_env_4
                   (merge_env HashtableProg_env_3
                      (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env)))))))))
    [(«doubleCapacity»,«ht»,
      Mat (Var (Short «ht»))
        [(Pcon (SOME (Short «Hashtable»)) [Pvar «usedRef»; Pvar «bucketsRef»; Pany; Pvar «cmp»],
          Let (SOME «oldArr») (App Opapp [Var (Short «!»); Var (Short «bucketsRef»)])
            (Let (SOME « v0») (App Opapp [Var (Long «Array» (Short «length»)); Var (Short «oldArr»)])
               (Let (SOME «newLen») (App Opapp [App Opapp [Var (Short «*»); Var (Short « v0»)]; Lit (IntLit 2)])
                  (Let (SOME «oldList») (App Opapp [Var (Short «toAscList»); Var (Short «ht»)])
                     (Let NONE (App Opapp [App Opapp [Var (Short «:=»); Var (Short «usedRef»)]; Lit (IntLit 0)])
                        (Let (SOME « v1»)
                           (App Opapp [App Opapp [Var (Short «initBuckets»); Var (Short «newLen»)]; Var (Short «cmp»)])
                           (Let NONE
                              (App Opapp [App Opapp [Var (Short «:=»); Var (Short «bucketsRef»)]; Var (Short « v1»)])
                              (App Opapp [App Opapp [Var (Short «insertList»); Var (Short «ht»)]; Var (Short «oldList»)]))))))))])]
    «doubleCapacity» -/
def Hashtable_doubleCapacity_v : v :=
  Recclosure (merge_env HashtableProg_env_8 (merge_env empty_env (merge_env HashtableProg_env_7 (merge_env HashtableProg_env_6 (merge_env HashtableProg_env_4 (merge_env HashtableProg_env_3 (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env))))))))) [((mlit "doubleCapacity"),(mlit "ht"), ast.Mat (ast.Var (Short (mlit "ht"))) [(ast.Pcon (some (Short (mlit "Hashtable"))) [ast.Pvar (mlit "usedRef"), ast.Pvar (mlit "bucketsRef"), ast.Pany, ast.Pvar (mlit "cmp")], ast.Let (some (mlit "oldArr")) (ast.App Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "bucketsRef"))]) (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Long (mlit "Array") (Short (mlit "length"))), ast.Var (Short (mlit "oldArr"))]) (ast.Let (some (mlit "newLen")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "*")), ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 2)]) (ast.Let (some (mlit "oldList")) (ast.App Opapp [ast.Var (Short (mlit "toAscList")), ast.Var (Short (mlit "ht"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "usedRef"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "initBuckets")), ast.Var (Short (mlit "newLen"))], ast.Var (Short (mlit "cmp"))]) (ast.Let none (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "bucketsRef"))], ast.Var (Short (mlit " v1"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "insertList")), ast.Var (Short (mlit "ht"))], ast.Var (Short (mlit "oldList"))]))))))))])] (mlit "doubleCapacity")
/- HOL4: HashtableProg_env_9 = write «doubleCapacity» Hashtable_doubleCapacity_v HashtableProg_env_8 -/
def HashtableProg_env_9 : sem_env v :=
  write (mlit "doubleCapacity") Hashtable_doubleCapacity_v HashtableProg_env_8
/- HOL4: Hashtable_insert_v =
  Recclosure
    (merge_env empty_env
       (merge_env HashtableProg_env_9
          (merge_env empty_env
             (merge_env HashtableProg_env_7
                (merge_env HashtableProg_env_6
                   (merge_env HashtableProg_env_4
                      (merge_env HashtableProg_env_3
                         (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env))))))))))
    [(«insert»,«ht»,
      Fun «k»
        (Fun «v»
           (Mat (Var (Short «ht»))
              [(Pcon (SOME (Short «Hashtable»)) [Pvar «usedRef»; Pvar «bucketsRef»; Pany; Pany],
                Let (SOME « v2») (App Opapp [Var (Short «!»); Var (Short «bucketsRef»)])
                  (Let (SOME « v3») (App Opapp [Var (Long «Array» (Short «length»)); Var (Short « v2»)])
                     (Let (SOME « v4») (App Opapp [App Opapp [Var (Short «*»); Lit (IntLit 3)]; Var (Short « v3»)])
                        (Let (SOME « v0») (App Opapp [Var (Short «!»); Var (Short «usedRef»)])
                           (Let (SOME « v1»)
                              (App Opapp [App Opapp [Var (Short «*»); Lit (IntLit 4)]; Var (Short « v0»)])
                              (Let (SOME « v5»)
                                 (App Opapp [App Opapp [Var (Short «<»); Var (Short « v1»)]; Var (Short « v4»)])
                                 (If (Var (Short « v5»))
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «staticInsert»); Var (Short «ht»)]; Var (Short «k»)];
                                        Var (Short «v»)])
                                    (Let NONE (App Opapp [Var (Short «doubleCapacity»); Var (Short «ht»)])
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «staticInsert»); Var (Short «ht»)]; Var (Short «k»)];
                                           Var (Short «v»)])))))))))])))] «insert» -/
def Hashtable_insert_v : v :=
  Recclosure (merge_env empty_env (merge_env HashtableProg_env_9 (merge_env empty_env (merge_env HashtableProg_env_7 (merge_env HashtableProg_env_6 (merge_env HashtableProg_env_4 (merge_env HashtableProg_env_3 (merge_env HashtableProg_env (merge_env empty_env (merge_env SetProg_env_63 init_env)))))))))) [((mlit "insert"),(mlit "ht"), ast.Fun (mlit "k") (ast.Fun (mlit "v") (ast.Mat (ast.Var (Short (mlit "ht"))) [(ast.Pcon (some (Short (mlit "Hashtable"))) [ast.Pvar (mlit "usedRef"), ast.Pvar (mlit "bucketsRef"), ast.Pany, ast.Pany], ast.Let (some (mlit " v2")) (ast.App Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "bucketsRef"))]) (ast.Let (some (mlit " v3")) (ast.App Opapp [ast.Var (Long (mlit "Array") (Short (mlit "length"))), ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v4")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "*")), ast.Lit (ast.IntLit 3)], ast.Var (Short (mlit " v3"))]) (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "usedRef"))]) (ast.Let (some (mlit " v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "*")), ast.Lit (ast.IntLit 4)], ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit " v5")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "<")), ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit " v4"))]) (ast.If (ast.Var (Short (mlit " v5"))) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "staticInsert")), ast.Var (Short (mlit "ht"))], ast.Var (Short (mlit "k"))], ast.Var (Short (mlit "v"))]) (ast.Let none (ast.App Opapp [ast.Var (Short (mlit "doubleCapacity")), ast.Var (Short (mlit "ht"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "staticInsert")), ast.Var (Short (mlit "ht"))], ast.Var (Short (mlit "k"))], ast.Var (Short (mlit "v"))])))))))))])))] (mlit "insert")
/- HOL4: HashtableProg_env_10 = write «insert» Hashtable_insert_v empty_env -/
def HashtableProg_env_10 : sem_env v :=
  write (mlit "insert") Hashtable_insert_v empty_env
/- HOL4: HashtableProg_env_11 = merge_env HashtableProg_env_10 empty_env -/
def HashtableProg_env_11 : sem_env v :=
  merge_env HashtableProg_env_10 empty_env
/- HOL4: HashtableProg_env_12 = merge_env HashtableProg_env_11 HashtableProg_env_6 -/
def HashtableProg_env_12 : sem_env v :=
  merge_env HashtableProg_env_11 HashtableProg_env_6
/- HOL4: HashtableProg_env_13 = merge_env HashtableProg_env_12 HashtableProg_env_3 -/
def HashtableProg_env_13 : sem_env v :=
  merge_env HashtableProg_env_12 HashtableProg_env_3
/- HOL4: HashtableProg_env_14 = merge_env HashtableProg_env_13 empty_env -/
def HashtableProg_env_14 : sem_env v :=
  merge_env HashtableProg_env_13 empty_env
/- HOL4: HashtableProg_env_15 = write_mod «Hashtable» HashtableProg_env_14 SetProg_env_63 -/
def HashtableProg_env_15 : sem_env v :=
  write_mod (mlit "Hashtable") HashtableProg_env_14 SetProg_env_63
/- HOL4: ∀ffi po.
    HashtableProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 13; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := empty_1_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def HashtableProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {init_state x.1 with refs := [], next_type_stamp := 13, next_exn_stamp := 5, ptr_eq_oracle := empty_1_po x.2}


end HashtableProg
