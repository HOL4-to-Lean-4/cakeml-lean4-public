import CakeML.Compiler.Bootstrap.Translation.Generated.RegAllocProg2
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace reg_allocProg
open HOL
open ast (Aalloc Alength Andalso App Arith Asub Atapp Aupdate BoolT Compare Con Equality Fun Geq Gt Handle Ident If IntLit IntT Leq Let Letrec ListAppend Lit Log Lt Mat Opapp Opassign Opderef Opref Orelse Pcon Pvar RoundDown Test arith ast_t div_round exp lop op opb pat prim_type test)
open cfHeapsBase (heap_part)
open from_stackProg (from_stackProg_env_99)
open hol_baseProg (SPTREE_SPT_TYPE)
open linear_scan (Reads Writes bijection_state find_bijection_init i_linear_scan_hidden_state linear_scan_hidden_state linear_scan_state live_tree)
open ml_monad_translator (handle_all)
open ml_monad_translatorBase (ARRAY_REL REF_REL)
open ml_prog (eval_rel init_env merge_env write write_cons)
open ml_translator (BOOL CHAR INT LIST_TYPE NUM PAIR_TYPE UNIT_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open reg_alloc (Atemp Delta Fail Fixed IRC Set Simple Stemp Subscript algorithm clash_tree ira_state ra_state state_exn tag)
open semanticPrimitives (Closure Conv ExnStamp Recclosure TypeStamp sem_env stamp state store_v v)
open set_sep (STAR)
open std_prelude (OPTION_TYPE)

/- HOL4: reg_allocProg_env_76 = write «reg_alloc_aux» reg_alloc_aux_v reg_allocProg_env_75 -/
def reg_allocProg_env_76 : sem_env v :=
  write (implode (lit "reg_alloc_aux")) reg_alloc_aux_v reg_allocProg_env_75

/- HOL4: reg_alloc_v =
  Closure (merge_env reg_allocProg_env_76 init_env) «v1»
    (Fun «v7»
       (Fun «v5»
          (Fun «v6»
             (Fun «v2»
                (Fun «v3»
                   (Fun «v4»
                      (App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «reg_alloc_aux»); Var (Short «v1»)]; Var (Short «v7»)];
                                         Var (Short «v5»)]; Var (Short «v6»)]; Var (Short «v2»)]; Var (Short «v3»)];
                             Var (Short «v4»)]; App Opapp [Var (Short «mk_bij»); Var (Short «v2»)]]))))))) -/
def reg_alloc_v : v :=
  Closure (merge_env reg_allocProg_env_76 init_env) (implode (lit "v1"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v6"))
          (Fun (implode (lit "v2"))
            (Fun (implode (lit "v3"))
              (Fun (implode (lit "v4"))
                (App Opapp
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "reg_alloc_aux"))),
                                                Ident («namespace».Short (implode (lit "v1")))],
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v4")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "mk_bij"))),
                        Ident («namespace».Short (implode (lit "v2")))]])))))))

/- HOL4: reg_allocProg_env_77 = write «reg_alloc» reg_alloc_v reg_allocProg_env_76 -/
def reg_allocProg_env_77 : sem_env v := write (implode (lit "reg_alloc")) reg_alloc_v reg_allocProg_env_76

/- HOL4: numset_list_delete_v =
  Recclosure (merge_env reg_allocProg_env_77 init_env)
    [(«numset_list_delete»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «numset_list_delete»); Var (Short «v1»)];
                App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v2»)]; Var (Short «v4»)]])]))]
    «numset_list_delete» -/
def numset_list_delete_v : v :=
  Recclosure (merge_env reg_allocProg_env_77 init_env)
    [(implode (lit "numset_list_delete"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v4")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "numset_list_delete"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v4")))]])]))]
    (implode (lit "numset_list_delete"))

/- HOL4: reg_allocProg_env_78 = write «numset_list_delete» numset_list_delete_v reg_allocProg_env_77 -/
def reg_allocProg_env_78 : sem_env v :=
  write (implode (lit "numset_list_delete")) numset_list_delete_v reg_allocProg_env_77

/- HOL4: numset_list_insert_v =
  Recclosure (merge_env reg_allocProg_env_78 init_env)
    [(«numset_list_insert»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «numset_list_insert»); Var (Short «v1»)];
                App Opapp
                  [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v2»)]; Con NONE []];
                   Var (Short «v4»)]])]))] «numset_list_insert» -/
def numset_list_insert_v : v :=
  Recclosure (merge_env reg_allocProg_env_78 init_env)
    [(implode (lit "numset_list_insert"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v4")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "numset_list_insert"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            Con none []],
                        Ident («namespace».Short (implode (lit "v4")))]])]))]
    (implode (lit "numset_list_insert"))

/- HOL4: reg_allocProg_env_79 = write «numset_list_insert» numset_list_insert_v reg_allocProg_env_78 -/
def reg_allocProg_env_79 : sem_env v :=
  write (implode (lit "numset_list_insert")) numset_list_insert_v reg_allocProg_env_78

/- HOL4: is_stack_var_v =
  Closure (merge_env reg_allocProg_env_79 init_env) «v1»
    (App (Test Equal IntT) [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 4)]; Lit (IntLit 3)]) -/
def is_stack_var_v : v :=
  Closure (merge_env reg_allocProg_env_79 init_env) (implode (lit "v1"))
    (App (Test ast.Equal IntT)
      [App (Arith (ast.Mod RoundDown) IntT)
          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 4))],
        Lit (IntLit (int_of_num 3))])

/- HOL4: reg_allocProg_env_80 = write «is_stack_var» is_stack_var_v reg_allocProg_env_79 -/
def reg_allocProg_env_80 : sem_env v :=
  write (implode (lit "is_stack_var")) is_stack_var_v reg_allocProg_env_79

/- HOL4: is_phy_var_1_v =
  Closure (merge_env reg_allocProg_env_80 init_env) «v1»
    (App (Test Equal IntT) [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 2)]; Lit (IntLit 0)]) -/
def is_phy_var_1_v : v :=
  Closure (merge_env reg_allocProg_env_80 init_env) (implode (lit "v1"))
    (App (Test ast.Equal IntT)
      [App (Arith (ast.Mod RoundDown) IntT)
          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))],
        Lit (IntLit (int_of_num 0))])

/- HOL4: reg_allocProg_env_81 = write «is_phy_var_1» is_phy_var_1_v reg_allocProg_env_80 -/
def reg_allocProg_env_81 : sem_env v :=
  write (implode (lit "is_phy_var_1")) is_phy_var_1_v reg_allocProg_env_80

/- HOL4: reg_allocProg_env_82 =
  write_cons «Recordtypelinear_scan_state» (6,TypeStamp «Recordtypelinear_scan_state» 140 0) reg_allocProg_env_81 -/
def reg_allocProg_env_82 : sem_env v :=
  write_cons (implode (lit "Recordtypelinear_scan_state"))
    (6, TypeStamp (implode (lit "Recordtypelinear_scan_state")) 140 0) reg_allocProg_env_81

/- HOL4: recordtypelinear_scan_stateseldefactive_v =
  Closure (merge_env reg_allocProg_env_82 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Recordtypelinear_scan_state»))
           [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v6»))]) -/
def recordtypelinear_scan_stateseldefactive_v : v :=
  Closure (merge_env reg_allocProg_env_82 init_env) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v6"))))])

/- HOL4: reg_allocProg_env_83 =
  write «recordtypelinear_scan_stateseldefactive» recordtypelinear_scan_stateseldefactive_v reg_allocProg_env_82 -/
def reg_allocProg_env_83 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_stateseldefactive")) recordtypelinear_scan_stateseldefactive_v
    reg_allocProg_env_82

/- HOL4: recordtypelinear_scan_stateseldefcolorpool_v =
  Closure (merge_env reg_allocProg_env_83 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Recordtypelinear_scan_state»))
           [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def recordtypelinear_scan_stateseldefcolorpool_v : v :=
  Closure (merge_env reg_allocProg_env_83 init_env) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v5"))))])

/- HOL4: reg_allocProg_env_84 =
  write «recordtypelinear_scan_stateseldefcolorpool» recordtypelinear_scan_stateseldefcolorpool_v
    reg_allocProg_env_83 -/
def reg_allocProg_env_84 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_stateseldefcolorpool")) recordtypelinear_scan_stateseldefcolorpool_v
    reg_allocProg_env_83

/- HOL4: recordtypelinear_scan_stateseldefphyregs_v =
  Closure (merge_env reg_allocProg_env_84 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Recordtypelinear_scan_state»))
           [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def recordtypelinear_scan_stateseldefphyregs_v : v :=
  Closure (merge_env reg_allocProg_env_84 init_env) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: reg_allocProg_env_85 =
  write «recordtypelinear_scan_stateseldefphyregs» recordtypelinear_scan_stateseldefphyregs_v reg_allocProg_env_84 -/
def reg_allocProg_env_85 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_stateseldefphyregs")) recordtypelinear_scan_stateseldefphyregs_v
    reg_allocProg_env_84

/- HOL4: recordtypelinear_scan_stateseldefcolornum_v =
  Closure (merge_env reg_allocProg_env_85 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Recordtypelinear_scan_state»))
           [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def recordtypelinear_scan_stateseldefcolornum_v : v :=
  Closure (merge_env reg_allocProg_env_85 init_env) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: reg_allocProg_env_86 =
  write «recordtypelinear_scan_stateseldefcolornum» recordtypelinear_scan_stateseldefcolornum_v reg_allocProg_env_85 -/
def reg_allocProg_env_86 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_stateseldefcolornum")) recordtypelinear_scan_stateseldefcolornum_v
    reg_allocProg_env_85

/- HOL4: recordtypelinear_scan_stateseldefcolormax_v =
  Closure (merge_env reg_allocProg_env_86 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Recordtypelinear_scan_state»))
           [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def recordtypelinear_scan_stateseldefcolormax_v : v :=
  Closure (merge_env reg_allocProg_env_86 init_env) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: reg_allocProg_env_87 =
  write «recordtypelinear_scan_stateseldefcolormax» recordtypelinear_scan_stateseldefcolormax_v reg_allocProg_env_86 -/
def reg_allocProg_env_87 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_stateseldefcolormax")) recordtypelinear_scan_stateseldefcolormax_v
    reg_allocProg_env_86

/- HOL4: recordtypelinear_scan_stateseldefstacknum_v =
  Closure (merge_env reg_allocProg_env_87 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Recordtypelinear_scan_state»))
           [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def recordtypelinear_scan_stateseldefstacknum_v : v :=
  Closure (merge_env reg_allocProg_env_87 init_env) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: reg_allocProg_env_88 =
  write «recordtypelinear_scan_stateseldefstacknum» recordtypelinear_scan_stateseldefstacknum_v reg_allocProg_env_87 -/
def reg_allocProg_env_88 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_stateseldefstacknum")) recordtypelinear_scan_stateseldefstacknum_v
    reg_allocProg_env_87

/- HOL4: recordtypelinear_scan_stateseldefactive_fupd_v =
  Closure (merge_env reg_allocProg_env_88 init_env) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «Recordtypelinear_scan_state»))
              [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypelinear_scan_state»))
              [App Opapp [Var (Short «v7»); Var (Short «v6»)]; Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypelinear_scan_stateseldefactive_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_88 init_env) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6")))],
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_89 =
  write «recordtypelinear_scan_stateseldefactive_fupd» recordtypelinear_scan_stateseldefactive_fupd_v
    reg_allocProg_env_88 -/
def reg_allocProg_env_89 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_stateseldefactive_fupd")) recordtypelinear_scan_stateseldefactive_fupd_v
    reg_allocProg_env_88

/- HOL4: recordtypelinear_scan_stateseldefcolorpool_fupd_v =
  Closure (merge_env reg_allocProg_env_89 init_env) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «Recordtypelinear_scan_state»))
              [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypelinear_scan_state»))
              [Var (Short «v6»); App Opapp [Var (Short «v7»); Var (Short «v5»)]; Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypelinear_scan_stateseldefcolorpool_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_89 init_env) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
              [Ident («namespace».Short (implode (lit "v6"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_90 =
  write «recordtypelinear_scan_stateseldefcolorpool_fupd» recordtypelinear_scan_stateseldefcolorpool_fupd_v
    reg_allocProg_env_89 -/
def reg_allocProg_env_90 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_stateseldefcolorpool_fupd"))
    recordtypelinear_scan_stateseldefcolorpool_fupd_v reg_allocProg_env_89

/- HOL4: recordtypelinear_scan_stateseldefphyregs_fupd_v =
  Closure (merge_env reg_allocProg_env_90 init_env) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «Recordtypelinear_scan_state»))
              [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypelinear_scan_state»))
              [Var (Short «v6»); Var (Short «v5»); App Opapp [Var (Short «v7»); Var (Short «v4»)]; Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypelinear_scan_stateseldefphyregs_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_90 init_env) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
              [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_91 =
  write «recordtypelinear_scan_stateseldefphyregs_fupd» recordtypelinear_scan_stateseldefphyregs_fupd_v
    reg_allocProg_env_90 -/
def reg_allocProg_env_91 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_stateseldefphyregs_fupd")) recordtypelinear_scan_stateseldefphyregs_fupd_v
    reg_allocProg_env_90

/- HOL4: recordtypelinear_scan_stateseldefcolornum_fupd_v =
  Closure (merge_env reg_allocProg_env_91 init_env) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «Recordtypelinear_scan_state»))
              [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypelinear_scan_state»))
              [Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); App Opapp [Var (Short «v7»); Var (Short «v3»)];
               Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypelinear_scan_stateseldefcolornum_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_91 init_env) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
              [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_92 =
  write «recordtypelinear_scan_stateseldefcolornum_fupd» recordtypelinear_scan_stateseldefcolornum_fupd_v
    reg_allocProg_env_91 -/
def reg_allocProg_env_92 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_stateseldefcolornum_fupd"))
    recordtypelinear_scan_stateseldefcolornum_fupd_v reg_allocProg_env_91

/- HOL4: recordtypelinear_scan_stateseldefcolormax_fupd_v =
  Closure (merge_env reg_allocProg_env_92 init_env) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «Recordtypelinear_scan_state»))
              [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypelinear_scan_state»))
              [Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               App Opapp [Var (Short «v7»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def recordtypelinear_scan_stateseldefcolormax_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_92 init_env) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
              [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_93 =
  write «recordtypelinear_scan_stateseldefcolormax_fupd» recordtypelinear_scan_stateseldefcolormax_fupd_v
    reg_allocProg_env_92 -/
def reg_allocProg_env_93 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_stateseldefcolormax_fupd"))
    recordtypelinear_scan_stateseldefcolormax_fupd_v reg_allocProg_env_92

/- HOL4: recordtypelinear_scan_stateseldefstacknum_fupd_v =
  Closure (merge_env reg_allocProg_env_93 init_env) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «Recordtypelinear_scan_state»))
              [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypelinear_scan_state»))
              [Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               App Opapp [Var (Short «v7»); Var (Short «v1»)]])])) -/
def recordtypelinear_scan_stateseldefstacknum_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_93 init_env) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
              [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: reg_allocProg_env_94 =
  write «recordtypelinear_scan_stateseldefstacknum_fupd» recordtypelinear_scan_stateseldefstacknum_fupd_v
    reg_allocProg_env_93 -/
def reg_allocProg_env_94 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_stateseldefstacknum_fupd"))
    recordtypelinear_scan_stateseldefstacknum_fupd_v reg_allocProg_env_93

/- HOL4: linear_reg_alloc_pass1_initial_state_v =
  Closure (merge_env reg_allocProg_env_94 init_env) «v1»
    (Con (SOME (Short «Recordtypelinear_scan_state»))
       [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []; Con (SOME (Short «Ln»)) []; Lit (IntLit 0);
        Var (Short «v1»); Var (Short «v1»)]) -/
def linear_reg_alloc_pass1_initial_state_v : v :=
  Closure (merge_env reg_allocProg_env_94 init_env) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
      [Con (some («namespace».Short (implode (lit "[]")))) [], Con (some («namespace».Short (implode (lit "[]")))) [],
        Con (some («namespace».Short (implode (lit "Ln")))) [], Lit (IntLit (int_of_num 0)),
        Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: reg_allocProg_env_95 =
  write «linear_reg_alloc_pass1_initial_state» linear_reg_alloc_pass1_initial_state_v reg_allocProg_env_94 -/
def reg_allocProg_env_95 : sem_env v :=
  write (implode (lit "linear_reg_alloc_pass1_initial_state")) linear_reg_alloc_pass1_initial_state_v
    reg_allocProg_env_94

/- HOL4: linear_reg_alloc_pass2_initial_state_v =
  Closure (merge_env reg_allocProg_env_95 init_env) «v1»
    (Fun «v2»
       (Con (SOME (Short «Recordtypelinear_scan_state»))
          [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []; Con (SOME (Short «Ln»)) []; Var (Short «v1»);
           App (Arith Add IntT) [Var (Short «v1»); Var (Short «v2»)];
           App (Arith Add IntT) [Var (Short «v1»); Var (Short «v2»)]])) -/
def linear_reg_alloc_pass2_initial_state_v : v :=
  Closure (merge_env reg_allocProg_env_95 init_env) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Recordtypelinear_scan_state"))))
        [Con (some («namespace».Short (implode (lit "[]")))) [], Con (some («namespace».Short (implode (lit "[]")))) [],
          Con (some («namespace».Short (implode (lit "Ln")))) [], Ident («namespace».Short (implode (lit "v1"))),
          App (Arith ast.Add IntT)
            [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))],
          App (Arith ast.Add IntT)
            [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))]]))

/- HOL4: reg_allocProg_env_96 =
  write «linear_reg_alloc_pass2_initial_state» linear_reg_alloc_pass2_initial_state_v reg_allocProg_env_95 -/
def reg_allocProg_env_96 : sem_env v :=
  write (implode (lit "linear_reg_alloc_pass2_initial_state")) linear_reg_alloc_pass2_initial_state_v
    reg_allocProg_env_95

/- HOL4: add_active_interval_v =
  Recclosure (merge_env reg_allocProg_env_96 init_env)
    [(«add_active_interval»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If
               (App (Test (Compare Leq) IntT)
                  [App Opapp [Var (Short «fst»); Var (Short «v4»)]; App Opapp [Var (Short «fst»); Var (Short «v2»)]])
               (Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])
               (Con (SOME (Short «::»))
                  [Var (Short «v2»);
                   App Opapp [App Opapp [Var (Short «add_active_interval»); Var (Short «v4»)]; Var (Short «v1»)]]))]))]
    «add_active_interval» -/
def add_active_interval_v : v :=
  Recclosure (merge_env reg_allocProg_env_96 init_env)
    [(implode (lit "add_active_interval"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "v4"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                If
                  (App (Test (Compare Leq) IntT)
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "fst"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "fst"))),
                          Ident («namespace».Short (implode (lit "v2")))]])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v4"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))]])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "add_active_interval"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]]))]))]
    (implode (lit "add_active_interval"))

/- HOL4: reg_allocProg_env_97 = write «add_active_interval» add_active_interval_v reg_allocProg_env_96 -/
def reg_allocProg_env_97 : sem_env v :=
  write (implode (lit "add_active_interval")) add_active_interval_v reg_allocProg_env_96

/- HOL4: find_color_in_list_v =
  Recclosure (merge_env reg_allocProg_env_97 init_env)
    [(«find_color_in_list»,«v7»,
      Fun «v6»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
             If
               (App Equality
                  [App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v5»)]; Var (Short «v6»)];
                   Con (SOME (Short «None»)) []])
               (Con (SOME (Short «Some»)) [Con NONE [Var (Short «v5»); Var (Short «v4»)]])
               (Mat (App Opapp [App Opapp [Var (Short «find_color_in_list»); Var (Short «v4»)]; Var (Short «v6»)])
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        Con (SOME (Short «Some»))
                          [Con NONE [Var (Short «v2»); Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v1»)]]])])]))]))]
    «find_color_in_list» -/
def find_color_in_list_v : v :=
  Recclosure (merge_env reg_allocProg_env_97 init_env)
    [(implode (lit "find_color_in_list"), implode (lit "v7"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                If
                  (App Equality
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                              Ident («namespace».Short (implode (lit "v5")))],
                          Ident («namespace».Short (implode (lit "v6")))],
                      Con (some («namespace».Short (implode (lit "None")))) []])
                  (Con (some («namespace».Short (implode (lit "Some"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v5"))),
                          Ident («namespace».Short (implode (lit "v4")))]])
                  (Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "find_color_in_list"))),
                            Ident («namespace».Short (implode (lit "v4")))],
                        Ident («namespace».Short (implode (lit "v6")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con (some («namespace».Short (implode (lit "Some"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v5"))),
                                          Ident («namespace».Short (implode (lit "v1")))]]])])]))]))]
    (implode (lit "find_color_in_list"))

/- HOL4: reg_allocProg_env_98 = write «find_color_in_list» find_color_in_list_v reg_allocProg_env_97 -/
def reg_allocProg_env_98 : sem_env v :=
  write (implode (lit "find_color_in_list")) find_color_in_list_v reg_allocProg_env_97

/- HOL4: find_color_in_colornum_v =
  Closure (merge_env reg_allocProg_env_98 init_env) «v3»
    (Fun «v2»
       (If
          (App (Test (Compare Leq) IntT)
             [App Opapp [Var (Short «recordtypelinear_scan_stateseldefcolormax»); Var (Short «v3»)];
              App Opapp [Var (Short «recordtypelinear_scan_stateseldefcolornum»); Var (Short «v3»)]])
          (Con NONE [Var (Short «v3»); Con (SOME (Short «None»)) []])
          (Con NONE
             [App Opapp
                [App Opapp
                   [Var (Short «recordtypelinear_scan_stateseldefcolornum_fupd»);
                    Fun «v1» (App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v1»)])]; Var (Short «v3»)];
              Con (SOME (Short «Some»))
                [App Opapp [Var (Short «recordtypelinear_scan_stateseldefcolornum»); Var (Short «v3»)]]]))) -/
def find_color_in_colornum_v : v :=
  Closure (merge_env reg_allocProg_env_98 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (If
        (App (Test (Compare Leq) IntT)
          [App Opapp
              [Ident («namespace».Short (implode (lit "recordtypelinear_scan_stateseldefcolormax"))),
                Ident («namespace».Short (implode (lit "v3")))],
            App Opapp
              [Ident («namespace».Short (implode (lit "recordtypelinear_scan_stateseldefcolornum"))),
                Ident («namespace».Short (implode (lit "v3")))]])
        (Con none
          [Ident («namespace».Short (implode (lit "v3"))), Con (some («namespace».Short (implode (lit "None")))) []])
        (Con none
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "recordtypelinear_scan_stateseldefcolornum_fupd"))),
                    Fun (implode (lit "v1"))
                      (App (Arith ast.Add IntT)
                        [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v1")))])],
                Ident («namespace».Short (implode (lit "v3")))],
            Con (some («namespace».Short (implode (lit "Some"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "recordtypelinear_scan_stateseldefcolornum"))),
                    Ident («namespace».Short (implode (lit "v3")))]]])))

/- HOL4: reg_allocProg_env_99 = write «find_color_in_colornum» find_color_in_colornum_v reg_allocProg_env_98 -/
def reg_allocProg_env_99 : sem_env v :=
  write (implode (lit "find_color_in_colornum")) find_color_in_colornum_v reg_allocProg_env_98

/- HOL4: find_color_v =
  Closure (merge_env reg_allocProg_env_99 init_env) «v5»
    (Fun «v4»
       (Mat
          (App Opapp
             [App Opapp
                [Var (Short «find_color_in_list»);
                 App Opapp [Var (Short «recordtypelinear_scan_stateseldefcolorpool»); Var (Short «v5»)]];
              Var (Short «v4»)])
          [(Pcon (SOME (Short «None»)) [],
            App Opapp [App Opapp [Var (Short «find_color_in_colornum»); Var (Short «v5»)]; Var (Short «v4»)]);
           (Pcon (SOME (Short «Some»)) [Pvar «v3»],
            Mat (Var (Short «v3»))
              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                Con NONE
                  [App Opapp
                     [App Opapp
                        [Var (Short «recordtypelinear_scan_stateseldefcolorpool_fupd»);
                         App Opapp [Var (Short «const»); Var (Short «v1»)]]; Var (Short «v5»)];
                   Con (SOME (Short «Some»)) [Var (Short «v2»)]])])])) -/
def find_color_v : v :=
  Closure (merge_env reg_allocProg_env_99 init_env) (implode (lit "v5"))
    (Fun (implode (lit "v4"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "find_color_in_list"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "recordtypelinear_scan_stateseldefcolorpool"))),
                    Ident («namespace».Short (implode (lit "v5")))]],
            Ident («namespace».Short (implode (lit "v4")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "find_color_in_colornum"))),
                    Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4")))]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con none
                    [App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Short (implode (lit "recordtypelinear_scan_stateseldefcolorpool_fupd"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "const"))),
                                  Ident («namespace».Short (implode (lit "v1")))]],
                          Ident («namespace».Short (implode (lit "v5")))],
                      Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v2")))]])])]))

/- HOL4: reg_allocProg_env_100 = write «find_color» find_color_v reg_allocProg_env_99 -/
def reg_allocProg_env_100 : sem_env v := write (implode (lit "find_color")) find_color_v reg_allocProg_env_99

/- HOL4: reg_allocProg_env_101 =
  write_cons «Recordtypebijection_state» (5,TypeStamp «Recordtypebijection_state» 141 0) reg_allocProg_env_100 -/
def reg_allocProg_env_101 : sem_env v :=
  write_cons (implode (lit "Recordtypebijection_state"))
    (5, TypeStamp (implode (lit "Recordtypebijection_state")) 141 0) reg_allocProg_env_100

/- HOL4: recordtypebijection_stateseldefbij_v =
  Closure (merge_env reg_allocProg_env_101 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypebijection_state»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Var (Short «v5»))]) -/
def recordtypebijection_stateseldefbij_v : v :=
  Closure (merge_env reg_allocProg_env_101 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v5"))))])

/- HOL4: reg_allocProg_env_102 =
  write «recordtypebijection_stateseldefbij» recordtypebijection_stateseldefbij_v reg_allocProg_env_101 -/
def reg_allocProg_env_102 : sem_env v :=
  write (implode (lit "recordtypebijection_stateseldefbij")) recordtypebijection_stateseldefbij_v reg_allocProg_env_101

/- HOL4: recordtypebijection_stateseldefinvbij_v =
  Closure (merge_env reg_allocProg_env_102 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypebijection_state»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Var (Short «v4»))]) -/
def recordtypebijection_stateseldefinvbij_v : v :=
  Closure (merge_env reg_allocProg_env_102 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: reg_allocProg_env_103 =
  write «recordtypebijection_stateseldefinvbij» recordtypebijection_stateseldefinvbij_v reg_allocProg_env_102 -/
def reg_allocProg_env_103 : sem_env v :=
  write (implode (lit "recordtypebijection_stateseldefinvbij")) recordtypebijection_stateseldefinvbij_v
    reg_allocProg_env_102

/- HOL4: recordtypebijection_stateseldefnmax_v =
  Closure (merge_env reg_allocProg_env_103 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypebijection_state»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Var (Short «v3»))]) -/
def recordtypebijection_stateseldefnmax_v : v :=
  Closure (merge_env reg_allocProg_env_103 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: reg_allocProg_env_104 =
  write «recordtypebijection_stateseldefnmax» recordtypebijection_stateseldefnmax_v reg_allocProg_env_103 -/
def reg_allocProg_env_104 : sem_env v :=
  write (implode (lit "recordtypebijection_stateseldefnmax")) recordtypebijection_stateseldefnmax_v
    reg_allocProg_env_103

/- HOL4: recordtypebijection_stateseldefnstack_v =
  Closure (merge_env reg_allocProg_env_104 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypebijection_state»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Var (Short «v2»))]) -/
def recordtypebijection_stateseldefnstack_v : v :=
  Closure (merge_env reg_allocProg_env_104 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: reg_allocProg_env_105 =
  write «recordtypebijection_stateseldefnstack» recordtypebijection_stateseldefnstack_v reg_allocProg_env_104 -/
def reg_allocProg_env_105 : sem_env v :=
  write (implode (lit "recordtypebijection_stateseldefnstack")) recordtypebijection_stateseldefnstack_v
    reg_allocProg_env_104

/- HOL4: recordtypebijection_stateseldefnalloc_v =
  Closure (merge_env reg_allocProg_env_105 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypebijection_state»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Var (Short «v1»))]) -/
def recordtypebijection_stateseldefnalloc_v : v :=
  Closure (merge_env reg_allocProg_env_105 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: reg_allocProg_env_106 =
  write «recordtypebijection_stateseldefnalloc» recordtypebijection_stateseldefnalloc_v reg_allocProg_env_105 -/
def reg_allocProg_env_106 : sem_env v :=
  write (implode (lit "recordtypebijection_stateseldefnalloc")) recordtypebijection_stateseldefnalloc_v
    reg_allocProg_env_105

/- HOL4: recordtypebijection_stateseldefbij_fupd_v =
  Closure (merge_env reg_allocProg_env_106 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypebijection_state»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypebijection_state»))
              [App Opapp [Var (Short «v6»); Var (Short «v5»)]; Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypebijection_stateseldefbij_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_106 init_env) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_107 =
  write «recordtypebijection_stateseldefbij_fupd» recordtypebijection_stateseldefbij_fupd_v reg_allocProg_env_106 -/
def reg_allocProg_env_107 : sem_env v :=
  write (implode (lit "recordtypebijection_stateseldefbij_fupd")) recordtypebijection_stateseldefbij_fupd_v
    reg_allocProg_env_106

/- HOL4: recordtypebijection_stateseldefinvbij_fupd_v =
  Closure (merge_env reg_allocProg_env_107 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypebijection_state»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypebijection_state»))
              [Var (Short «v5»); App Opapp [Var (Short «v6»); Var (Short «v4»)]; Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypebijection_stateseldefinvbij_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_107 init_env) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
              [Ident («namespace».Short (implode (lit "v5"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_108 =
  write «recordtypebijection_stateseldefinvbij_fupd» recordtypebijection_stateseldefinvbij_fupd_v
    reg_allocProg_env_107 -/
def reg_allocProg_env_108 : sem_env v :=
  write (implode (lit "recordtypebijection_stateseldefinvbij_fupd")) recordtypebijection_stateseldefinvbij_fupd_v
    reg_allocProg_env_107

/- HOL4: recordtypebijection_stateseldefnmax_fupd_v =
  Closure (merge_env reg_allocProg_env_108 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypebijection_state»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypebijection_state»))
              [Var (Short «v5»); Var (Short «v4»); App Opapp [Var (Short «v6»); Var (Short «v3»)]; Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypebijection_stateseldefnmax_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_108 init_env) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
              [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_109 =
  write «recordtypebijection_stateseldefnmax_fupd» recordtypebijection_stateseldefnmax_fupd_v reg_allocProg_env_108 -/
def reg_allocProg_env_109 : sem_env v :=
  write (implode (lit "recordtypebijection_stateseldefnmax_fupd")) recordtypebijection_stateseldefnmax_fupd_v
    reg_allocProg_env_108

/- HOL4: recordtypebijection_stateseldefnstack_fupd_v =
  Closure (merge_env reg_allocProg_env_109 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypebijection_state»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypebijection_state»))
              [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); App Opapp [Var (Short «v6»); Var (Short «v2»)];
               Var (Short «v1»)])])) -/
def recordtypebijection_stateseldefnstack_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_109 init_env) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
              [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_110 =
  write «recordtypebijection_stateseldefnstack_fupd» recordtypebijection_stateseldefnstack_fupd_v
    reg_allocProg_env_109 -/
def reg_allocProg_env_110 : sem_env v :=
  write (implode (lit "recordtypebijection_stateseldefnstack_fupd")) recordtypebijection_stateseldefnstack_fupd_v
    reg_allocProg_env_109

/- HOL4: recordtypebijection_stateseldefnalloc_fupd_v =
  Closure (merge_env reg_allocProg_env_110 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypebijection_state»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypebijection_state»))
              [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               App Opapp [Var (Short «v6»); Var (Short «v1»)]])])) -/
def recordtypebijection_stateseldefnalloc_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_110 init_env) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
              [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: reg_allocProg_env_111 =
  write «recordtypebijection_stateseldefnalloc_fupd» recordtypebijection_stateseldefnalloc_fupd_v
    reg_allocProg_env_110 -/
def reg_allocProg_env_111 : sem_env v :=
  write (implode (lit "recordtypebijection_stateseldefnalloc_fupd")) recordtypebijection_stateseldefnalloc_fupd_v
    reg_allocProg_env_110

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def find_bijection_init_v : v := (HOL.Aux.specPick fun x => LINEAR_SCAN_BIJECTION_STATE_TYPE find_bijection_init x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env reg_allocProg_env_111 init_env)
          (Con (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
            [Con (some («namespace».Short (implode (lit "Ln")))) [],
              Con (some («namespace».Short (implode (lit "Ln")))) [], Lit (IntLit (int_of_num 0)),
              Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 1))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "Recordtypebijection_state"))))
              [Con (some («namespace».Short (implode (lit "Ln")))) [],
                Con (some («namespace».Short (implode (lit "Ln")))) [], Lit (IntLit (int_of_num 0)),
                Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 1))]) →
          refs' = [])).val

/- HOL4: reg_allocProg_env_112 = write «find_bijection_init» find_bijection_init_v reg_allocProg_env_111 -/
def reg_allocProg_env_112 : sem_env v :=
  write (implode (lit "find_bijection_init")) find_bijection_init_v reg_allocProg_env_111

/- HOL4: find_bijection_step_v =
  Closure (merge_env reg_allocProg_env_112 init_env) «v2»
    (Fun «v1»
       (If
          (App (Arith Not BoolT)
             [App Equality
                [App Opapp
                   [App Opapp [Var (Short «sptree_lookup»); Var (Short «v1»)];
                    App Opapp [Var (Short «recordtypebijection_stateseldefbij»); Var (Short «v2»)]];
                 Con (SOME (Short «None»)) []]]) (Var (Short «v2»))
          (If (App Opapp [Var (Short «is_phy_var_1»); Var (Short «v1»)])
             (App Opapp
                [App Opapp
                   [Var (Short «recordtypebijection_stateseldefbij_fupd»);
                    App Opapp
                      [Var (Short «const»);
                       App Opapp
                         [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v1»)]; Var (Short «v1»)];
                          App Opapp [Var (Short «recordtypebijection_stateseldefbij»); Var (Short «v2»)]]]];
                 App Opapp
                   [App Opapp
                      [Var (Short «recordtypebijection_stateseldefinvbij_fupd»);
                       App Opapp
                         [Var (Short «const»);
                          App Opapp
                            [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v1»)]; Var (Short «v1»)];
                             App Opapp [Var (Short «recordtypebijection_stateseldefinvbij»); Var (Short «v2»)]]]];
                    App Opapp
                      [App Opapp
                         [Var (Short «recordtypebijection_stateseldefnmax_fupd»);
                          App Opapp
                            [Var (Short «const»);
                             App Opapp
                               [App Opapp [Var (Short «max»); Var (Short «v1»)];
                                App Opapp [Var (Short «recordtypebijection_stateseldefnmax»); Var (Short «v2»)]]]];
                       Var (Short «v2»)]]])
             (If (App Opapp [Var (Short «is_stack_var»); Var (Short «v1»)])
                (App Opapp
                   [App Opapp
                      [Var (Short «recordtypebijection_stateseldefbij_fupd»);
                       App Opapp
                         [Var (Short «const»);
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v1»)];
                                App Opapp [Var (Short «recordtypebijection_stateseldefnstack»); Var (Short «v2»)]];
                             App Opapp [Var (Short «recordtypebijection_stateseldefbij»); Var (Short «v2»)]]]];
                    App Opapp
                      [App Opapp
                         [Var (Short «recordtypebijection_stateseldefinvbij_fupd»);
                          App Opapp
                            [Var (Short «const»);
                             App Opapp
                               [App Opapp
                                  [App Opapp
                                     [Var (Short «sptree_insert_1»);
                                      App Opapp [Var (Short «recordtypebijection_stateseldefnstack»); Var (Short «v2»)]];
                                   Var (Short «v1»)];
                                App Opapp [Var (Short «recordtypebijection_stateseldefinvbij»); Var (Short «v2»)]]]];
                       App Opapp
                         [App Opapp
                            [Var (Short «recordtypebijection_stateseldefnmax_fupd»);
                             App Opapp
                               [Var (Short «const»);
                                App Opapp
                                  [App Opapp
                                     [Var (Short «max»);
                                      App Opapp [Var (Short «recordtypebijection_stateseldefnstack»); Var (Short «v2»)]];
                                   App Opapp [Var (Short «recordtypebijection_stateseldefnmax»); Var (Short «v2»)]]]];
                          App Opapp
                            [App Opapp
                               [Var (Short «recordtypebijection_stateseldefnstack_fupd»);
                                App Opapp
                                  [Var (Short «const»);
                                   App (Arith Add IntT)
                                     [App Opapp [Var (Short «recordtypebijection_stateseldefnstack»); Var (Short «v2»)];
                                      Lit (IntLit 4)]]]; Var (Short «v2»)]]]])
                (App Opapp
                   [App Opapp
                      [Var (Short «recordtypebijection_stateseldefbij_fupd»);
                       App Opapp
                         [Var (Short «const»);
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v1»)];
                                App Opapp [Var (Short «recordtypebijection_stateseldefnalloc»); Var (Short «v2»)]];
                             App Opapp [Var (Short «recordtypebijection_stateseldefbij»); Var (Short «v2»)]]]];
                    App Opapp
                      [App Opapp
                         [Var (Short «recordtypebijection_stateseldefinvbij_fupd»);
                          App Opapp
                            [Var (Short «const»);
                             App Opapp
                               [App Opapp
                                  [App Opapp
                                     [Var (Short «sptree_insert_1»);
                                      App Opapp [Var (Short «recordtypebijection_stateseldefnalloc»); Var (Short «v2»)]];
                                   Var (Short «v1»)];
                                App Opapp [Var (Short «recordtypebijection_stateseldefinvbij»); Var (Short «v2»)]]]];
                       App Opapp
                         [App Opapp
                            [Var (Short «recordtypebijection_stateseldefnmax_fupd»);
                             App Opapp
                               [Var (Short «const»);
                                App Opapp
                                  [App Opapp
                                     [Var (Short «max»);
                                      App Opapp [Var (Short «recordtypebijection_stateseldefnalloc»); Var (Short «v2»)]];
                                   App Opapp [Var (Short «recordtypebijection_stateseldefnmax»); Var (Short «v2»)]]]];
                          App Opapp
                            [App Opapp
                               [Var (Short «recordtypebijection_stateseldefnalloc_fupd»);
                                App Opapp
                                  [Var (Short «const»);
                                   App (Arith Add IntT)
                                     [App Opapp [Var (Short «recordtypebijection_stateseldefnalloc»); Var (Short «v2»)];
                                      Lit (IntLit 4)]]]; Var (Short «v2»)]]]]))))) -/
def find_bijection_step_v : v :=
  Closure (merge_env reg_allocProg_env_112 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (If
        (App (Arith ast.Not BoolT)
          [App Equality
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefbij"))),
                        Ident («namespace».Short (implode (lit "v2")))]],
                Con (some («namespace».Short (implode (lit "None")))) []]])
        (Ident («namespace».Short (implode (lit "v2"))))
        (If
          (App Opapp
            [Ident («namespace».Short (implode (lit "is_phy_var_1"))), Ident («namespace».Short (implode (lit "v1")))])
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefbij_fupd"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "const"))),
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Ident («namespace».Short (implode (lit "v1")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefbij"))),
                              Ident («namespace».Short (implode (lit "v2")))]]]],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefinvbij_fupd"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "const"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Ident («namespace».Short (implode (lit "v1")))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefinvbij"))),
                                  Ident («namespace».Short (implode (lit "v2")))]]]],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefnmax_fupd"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "const"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "max"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefnmax"))),
                                      Ident («namespace».Short (implode (lit "v2")))]]]],
                      Ident («namespace».Short (implode (lit "v2")))]]])
          (If
            (App Opapp
              [Ident («namespace».Short (implode (lit "is_stack_var"))),
                Ident («namespace».Short (implode (lit "v1")))])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefbij_fupd"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "const"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefnstack"))),
                                    Ident («namespace».Short (implode (lit "v2")))]],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefbij"))),
                                Ident («namespace».Short (implode (lit "v2")))]]]],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefinvbij_fupd"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "const"))),
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                        App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "recordtypebijection_stateseldefnstack"))),
                                            Ident («namespace».Short (implode (lit "v2")))]],
                                    Ident («namespace».Short (implode (lit "v1")))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefinvbij"))),
                                    Ident («namespace».Short (implode (lit "v2")))]]]],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefnmax_fupd"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "const"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "max"))),
                                        App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "recordtypebijection_stateseldefnstack"))),
                                            Ident («namespace».Short (implode (lit "v2")))]],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefnmax"))),
                                        Ident («namespace».Short (implode (lit "v2")))]]]],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefnstack_fupd"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "const"))),
                                    App (Arith ast.Add IntT)
                                      [App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "recordtypebijection_stateseldefnstack"))),
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (IntLit (int_of_num 4))]]],
                            Ident («namespace».Short (implode (lit "v2")))]]]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefbij_fupd"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "const"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefnalloc"))),
                                    Ident («namespace».Short (implode (lit "v2")))]],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefbij"))),
                                Ident («namespace».Short (implode (lit "v2")))]]]],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefinvbij_fupd"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "const"))),
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                        App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "recordtypebijection_stateseldefnalloc"))),
                                            Ident («namespace».Short (implode (lit "v2")))]],
                                    Ident («namespace».Short (implode (lit "v1")))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefinvbij"))),
                                    Ident («namespace».Short (implode (lit "v2")))]]]],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefnmax_fupd"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "const"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "max"))),
                                        App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "recordtypebijection_stateseldefnalloc"))),
                                            Ident («namespace».Short (implode (lit "v2")))]],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefnmax"))),
                                        Ident («namespace».Short (implode (lit "v2")))]]]],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefnalloc_fupd"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "const"))),
                                    App (Arith ast.Add IntT)
                                      [App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "recordtypebijection_stateseldefnalloc"))),
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (IntLit (int_of_num 4))]]],
                            Ident («namespace».Short (implode (lit "v2")))]]]])))))

/- HOL4: reg_allocProg_env_113 = write «find_bijection_step» find_bijection_step_v reg_allocProg_env_112 -/
def reg_allocProg_env_113 : sem_env v :=
  write (implode (lit "find_bijection_step")) find_bijection_step_v reg_allocProg_env_112

/- HOL4: apply_bijection_v =
  Closure (merge_env reg_allocProg_env_113 init_env) «v4»
    (Fun «v5»
       (App Opapp
          [App Opapp
             [App Opapp
                [App Opapp
                   [Var (Short «foldi»);
                    Fun «v3»
                      (Fun «v2»
                         (Fun «v1»
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [Var (Short «sptree_insert_1»);
                                      App Opapp
                                        [App Opapp [Var (Short «misc_the»); Lit (IntLit 0)];
                                         App Opapp
                                           [App Opapp [Var (Short «sptree_lookup»); Var (Short «v3»)]; Var (Short «v4»)]]];
                                   Var (Short «v2»)]; Var (Short «v1»)])))]; Lit (IntLit 0)];
              Con (SOME (Short «Ln»)) []]; Var (Short «v5»)])) -/
def apply_bijection_v : v :=
  Closure (merge_env reg_allocProg_env_113 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (App Opapp
        [App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "foldi"))),
                      Fun (implode (lit "v3"))
                        (Fun (implode (lit "v2"))
                          (Fun (implode (lit "v1"))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "misc_the"))),
                                                Lit (IntLit (int_of_num 0))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                Ident («namespace».Short (implode (lit "v4")))]]],
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Ident («namespace».Short (implode (lit "v1")))])))],
                  Lit (IntLit (int_of_num 0))],
              Con (some («namespace».Short (implode (lit "Ln")))) []],
          Ident («namespace».Short (implode (lit "v5")))]))

/- HOL4: reg_allocProg_env_114 = write «apply_bijection» apply_bijection_v reg_allocProg_env_113 -/
def reg_allocProg_env_114 : sem_env v :=
  write (implode (lit "apply_bijection")) apply_bijection_v reg_allocProg_env_113

/- HOL4: reg_allocProg_env_115 =
  write_cons «Recordtypei_linear_scan_hidden_state» (5,TypeStamp «Recordtypei_linear_scan_hidden_state» 142 0)
    reg_allocProg_env_114 -/
def reg_allocProg_env_115 : sem_env v :=
  write_cons (implode (lit "Recordtypei_linear_scan_hidden_state"))
    (5, TypeStamp (implode (lit "Recordtypei_linear_scan_hidden_state")) 142 0) reg_allocProg_env_114

/- HOL4: recordtypei_linear_scan_hidden_stateseldefcolors_v =
  Closure (merge_env reg_allocProg_env_115 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypei_linear_scan_hidden_state»))
           [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def recordtypei_linear_scan_hidden_stateseldefcolors_v : v :=
  Closure (merge_env reg_allocProg_env_115 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypei_linear_scan_hidden_state"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v5"))))])

/- HOL4: reg_allocProg_env_116 =
  write «recordtypei_linear_scan_hidden_stateseldefcolors» recordtypei_linear_scan_hidden_stateseldefcolors_v
    reg_allocProg_env_115 -/
def reg_allocProg_env_116 : sem_env v :=
  write (implode (lit "recordtypei_linear_scan_hidden_stateseldefcolors"))
    recordtypei_linear_scan_hidden_stateseldefcolors_v reg_allocProg_env_115

/- HOL4: recordtypei_linear_scan_hidden_stateseldefint_beg_v =
  Closure (merge_env reg_allocProg_env_116 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypei_linear_scan_hidden_state»))
           [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def recordtypei_linear_scan_hidden_stateseldefint_beg_v : v :=
  Closure (merge_env reg_allocProg_env_116 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypei_linear_scan_hidden_state"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: reg_allocProg_env_117 =
  write «recordtypei_linear_scan_hidden_stateseldefint_beg» recordtypei_linear_scan_hidden_stateseldefint_beg_v
    reg_allocProg_env_116 -/
def reg_allocProg_env_117 : sem_env v :=
  write (implode (lit "recordtypei_linear_scan_hidden_stateseldefint_beg"))
    recordtypei_linear_scan_hidden_stateseldefint_beg_v reg_allocProg_env_116

/- HOL4: recordtypei_linear_scan_hidden_stateseldefint_end_v =
  Closure (merge_env reg_allocProg_env_117 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypei_linear_scan_hidden_state»))
           [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def recordtypei_linear_scan_hidden_stateseldefint_end_v : v :=
  Closure (merge_env reg_allocProg_env_117 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypei_linear_scan_hidden_state"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: reg_allocProg_env_118 =
  write «recordtypei_linear_scan_hidden_stateseldefint_end» recordtypei_linear_scan_hidden_stateseldefint_end_v
    reg_allocProg_env_117 -/
def reg_allocProg_env_118 : sem_env v :=
  write (implode (lit "recordtypei_linear_scan_hidden_stateseldefint_end"))
    recordtypei_linear_scan_hidden_stateseldefint_end_v reg_allocProg_env_117

/- HOL4: recordtypei_linear_scan_hidden_stateseldefsorted_regs_v =
  Closure (merge_env reg_allocProg_env_118 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypei_linear_scan_hidden_state»))
           [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def recordtypei_linear_scan_hidden_stateseldefsorted_regs_v : v :=
  Closure (merge_env reg_allocProg_env_118 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypei_linear_scan_hidden_state"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: reg_allocProg_env_119 =
  write «recordtypei_linear_scan_hidden_stateseldefsorted_regs» recordtypei_linear_scan_hidden_stateseldefsorted_regs_v
    reg_allocProg_env_118 -/
def reg_allocProg_env_119 : sem_env v :=
  write (implode (lit "recordtypei_linear_scan_hidden_stateseldefsorted_regs"))
    recordtypei_linear_scan_hidden_stateseldefsorted_regs_v reg_allocProg_env_118

/- HOL4: recordtypei_linear_scan_hidden_stateseldefsorted_moves_v =
  Closure (merge_env reg_allocProg_env_119 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypei_linear_scan_hidden_state»))
           [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def recordtypei_linear_scan_hidden_stateseldefsorted_moves_v : v :=
  Closure (merge_env reg_allocProg_env_119 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypei_linear_scan_hidden_state"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: reg_allocProg_env_120 =
  write «recordtypei_linear_scan_hidden_stateseldefsorted_moves»
    recordtypei_linear_scan_hidden_stateseldefsorted_moves_v reg_allocProg_env_119 -/
def reg_allocProg_env_120 : sem_env v :=
  write (implode (lit "recordtypei_linear_scan_hidden_stateseldefsorted_moves"))
    recordtypei_linear_scan_hidden_stateseldefsorted_moves_v reg_allocProg_env_119

/- HOL4: recordtypei_linear_scan_hidden_stateseldefcolors_fupd_v =
  Closure (merge_env reg_allocProg_env_120 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypei_linear_scan_hidden_state»))
              [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypei_linear_scan_hidden_state»))
              [App Opapp [Var (Short «v6»); Var (Short «v5»)]; Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypei_linear_scan_hidden_stateseldefcolors_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_120 init_env) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypei_linear_scan_hidden_state"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypei_linear_scan_hidden_state"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_121 =
  write «recordtypei_linear_scan_hidden_stateseldefcolors_fupd» recordtypei_linear_scan_hidden_stateseldefcolors_fupd_v
    reg_allocProg_env_120 -/
def reg_allocProg_env_121 : sem_env v :=
  write (implode (lit "recordtypei_linear_scan_hidden_stateseldefcolors_fupd"))
    recordtypei_linear_scan_hidden_stateseldefcolors_fupd_v reg_allocProg_env_120

/- HOL4: recordtypei_linear_scan_hidden_stateseldefint_beg_fupd_v =
  Closure (merge_env reg_allocProg_env_121 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypei_linear_scan_hidden_state»))
              [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypei_linear_scan_hidden_state»))
              [Var (Short «v5»); App Opapp [Var (Short «v6»); Var (Short «v4»)]; Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypei_linear_scan_hidden_stateseldefint_beg_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_121 init_env) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypei_linear_scan_hidden_state"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypei_linear_scan_hidden_state"))))
              [Ident («namespace».Short (implode (lit "v5"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_122 =
  write «recordtypei_linear_scan_hidden_stateseldefint_beg_fupd»
    recordtypei_linear_scan_hidden_stateseldefint_beg_fupd_v reg_allocProg_env_121 -/
def reg_allocProg_env_122 : sem_env v :=
  write (implode (lit "recordtypei_linear_scan_hidden_stateseldefint_beg_fupd"))
    recordtypei_linear_scan_hidden_stateseldefint_beg_fupd_v reg_allocProg_env_121

/- HOL4: recordtypei_linear_scan_hidden_stateseldefint_end_fupd_v =
  Closure (merge_env reg_allocProg_env_122 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypei_linear_scan_hidden_state»))
              [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypei_linear_scan_hidden_state»))
              [Var (Short «v5»); Var (Short «v4»); App Opapp [Var (Short «v6»); Var (Short «v3»)]; Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypei_linear_scan_hidden_stateseldefint_end_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_122 init_env) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypei_linear_scan_hidden_state"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypei_linear_scan_hidden_state"))))
              [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_123 =
  write «recordtypei_linear_scan_hidden_stateseldefint_end_fupd»
    recordtypei_linear_scan_hidden_stateseldefint_end_fupd_v reg_allocProg_env_122 -/
def reg_allocProg_env_123 : sem_env v :=
  write (implode (lit "recordtypei_linear_scan_hidden_stateseldefint_end_fupd"))
    recordtypei_linear_scan_hidden_stateseldefint_end_fupd_v reg_allocProg_env_122

/- HOL4: recordtypei_linear_scan_hidden_stateseldefsorted_regs_fupd_v =
  Closure (merge_env reg_allocProg_env_123 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypei_linear_scan_hidden_state»))
              [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypei_linear_scan_hidden_state»))
              [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); App Opapp [Var (Short «v6»); Var (Short «v2»)];
               Var (Short «v1»)])])) -/
def recordtypei_linear_scan_hidden_stateseldefsorted_regs_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_123 init_env) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypei_linear_scan_hidden_state"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypei_linear_scan_hidden_state"))))
              [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_124 =
  write «recordtypei_linear_scan_hidden_stateseldefsorted_regs_fupd»
    recordtypei_linear_scan_hidden_stateseldefsorted_regs_fupd_v reg_allocProg_env_123 -/
def reg_allocProg_env_124 : sem_env v :=
  write (implode (lit "recordtypei_linear_scan_hidden_stateseldefsorted_regs_fupd"))
    recordtypei_linear_scan_hidden_stateseldefsorted_regs_fupd_v reg_allocProg_env_123

/- HOL4: recordtypei_linear_scan_hidden_stateseldefsorted_moves_fupd_v =
  Closure (merge_env reg_allocProg_env_124 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypei_linear_scan_hidden_state»))
              [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypei_linear_scan_hidden_state»))
              [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               App Opapp [Var (Short «v6»); Var (Short «v1»)]])])) -/
def recordtypei_linear_scan_hidden_stateseldefsorted_moves_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_124 init_env) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypei_linear_scan_hidden_state"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypei_linear_scan_hidden_state"))))
              [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: reg_allocProg_env_125 =
  write «recordtypei_linear_scan_hidden_stateseldefsorted_moves_fupd»
    recordtypei_linear_scan_hidden_stateseldefsorted_moves_fupd_v reg_allocProg_env_124 -/
def reg_allocProg_env_125 : sem_env v :=
  write (implode (lit "recordtypei_linear_scan_hidden_stateseldefsorted_moves_fupd"))
    recordtypei_linear_scan_hidden_stateseldefsorted_moves_fupd_v reg_allocProg_env_124

/- HOL4: reg_allocProg_env_126 =
  write_cons «Recordtypelinear_scan_hidden_state» (5,TypeStamp «Recordtypelinear_scan_hidden_state» 143 0)
    reg_allocProg_env_125 -/
def reg_allocProg_env_126 : sem_env v :=
  write_cons (implode (lit "Recordtypelinear_scan_hidden_state"))
    (5, TypeStamp (implode (lit "Recordtypelinear_scan_hidden_state")) 143 0) reg_allocProg_env_125

/- HOL4: recordtypelinear_scan_hidden_stateseldefcolors_v =
  Closure (merge_env reg_allocProg_env_126 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypelinear_scan_hidden_state»))
           [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def recordtypelinear_scan_hidden_stateseldefcolors_v : v :=
  Closure (merge_env reg_allocProg_env_126 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_hidden_state"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v5"))))])

/- HOL4: reg_allocProg_env_127 =
  write «recordtypelinear_scan_hidden_stateseldefcolors» recordtypelinear_scan_hidden_stateseldefcolors_v
    reg_allocProg_env_126 -/
def reg_allocProg_env_127 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_hidden_stateseldefcolors"))
    recordtypelinear_scan_hidden_stateseldefcolors_v reg_allocProg_env_126

/- HOL4: recordtypelinear_scan_hidden_stateseldefint_beg_v =
  Closure (merge_env reg_allocProg_env_127 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypelinear_scan_hidden_state»))
           [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def recordtypelinear_scan_hidden_stateseldefint_beg_v : v :=
  Closure (merge_env reg_allocProg_env_127 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_hidden_state"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: reg_allocProg_env_128 =
  write «recordtypelinear_scan_hidden_stateseldefint_beg» recordtypelinear_scan_hidden_stateseldefint_beg_v
    reg_allocProg_env_127 -/
def reg_allocProg_env_128 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_hidden_stateseldefint_beg"))
    recordtypelinear_scan_hidden_stateseldefint_beg_v reg_allocProg_env_127

/- HOL4: recordtypelinear_scan_hidden_stateseldefint_end_v =
  Closure (merge_env reg_allocProg_env_128 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypelinear_scan_hidden_state»))
           [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def recordtypelinear_scan_hidden_stateseldefint_end_v : v :=
  Closure (merge_env reg_allocProg_env_128 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_hidden_state"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: reg_allocProg_env_129 =
  write «recordtypelinear_scan_hidden_stateseldefint_end» recordtypelinear_scan_hidden_stateseldefint_end_v
    reg_allocProg_env_128 -/
def reg_allocProg_env_129 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_hidden_stateseldefint_end"))
    recordtypelinear_scan_hidden_stateseldefint_end_v reg_allocProg_env_128

/- HOL4: recordtypelinear_scan_hidden_stateseldefsorted_regs_v =
  Closure (merge_env reg_allocProg_env_129 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypelinear_scan_hidden_state»))
           [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def recordtypelinear_scan_hidden_stateseldefsorted_regs_v : v :=
  Closure (merge_env reg_allocProg_env_129 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_hidden_state"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: reg_allocProg_env_130 =
  write «recordtypelinear_scan_hidden_stateseldefsorted_regs» recordtypelinear_scan_hidden_stateseldefsorted_regs_v
    reg_allocProg_env_129 -/
def reg_allocProg_env_130 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_hidden_stateseldefsorted_regs"))
    recordtypelinear_scan_hidden_stateseldefsorted_regs_v reg_allocProg_env_129

/- HOL4: recordtypelinear_scan_hidden_stateseldefsorted_moves_v =
  Closure (merge_env reg_allocProg_env_130 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypelinear_scan_hidden_state»))
           [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def recordtypelinear_scan_hidden_stateseldefsorted_moves_v : v :=
  Closure (merge_env reg_allocProg_env_130 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_hidden_state"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: reg_allocProg_env_131 =
  write «recordtypelinear_scan_hidden_stateseldefsorted_moves» recordtypelinear_scan_hidden_stateseldefsorted_moves_v
    reg_allocProg_env_130 -/
def reg_allocProg_env_131 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_hidden_stateseldefsorted_moves"))
    recordtypelinear_scan_hidden_stateseldefsorted_moves_v reg_allocProg_env_130

/- HOL4: recordtypelinear_scan_hidden_stateseldefcolors_fupd_v =
  Closure (merge_env reg_allocProg_env_131 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypelinear_scan_hidden_state»))
              [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypelinear_scan_hidden_state»))
              [App Opapp [Var (Short «v6»); Var (Short «v5»)]; Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypelinear_scan_hidden_stateseldefcolors_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_131 init_env) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_hidden_state"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypelinear_scan_hidden_state"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_132 =
  write «recordtypelinear_scan_hidden_stateseldefcolors_fupd» recordtypelinear_scan_hidden_stateseldefcolors_fupd_v
    reg_allocProg_env_131 -/
def reg_allocProg_env_132 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_hidden_stateseldefcolors_fupd"))
    recordtypelinear_scan_hidden_stateseldefcolors_fupd_v reg_allocProg_env_131

/- HOL4: recordtypelinear_scan_hidden_stateseldefint_beg_fupd_v =
  Closure (merge_env reg_allocProg_env_132 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypelinear_scan_hidden_state»))
              [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypelinear_scan_hidden_state»))
              [Var (Short «v5»); App Opapp [Var (Short «v6»); Var (Short «v4»)]; Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypelinear_scan_hidden_stateseldefint_beg_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_132 init_env) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_hidden_state"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypelinear_scan_hidden_state"))))
              [Ident («namespace».Short (implode (lit "v5"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_133 =
  write «recordtypelinear_scan_hidden_stateseldefint_beg_fupd» recordtypelinear_scan_hidden_stateseldefint_beg_fupd_v
    reg_allocProg_env_132 -/
def reg_allocProg_env_133 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_hidden_stateseldefint_beg_fupd"))
    recordtypelinear_scan_hidden_stateseldefint_beg_fupd_v reg_allocProg_env_132

/- HOL4: recordtypelinear_scan_hidden_stateseldefint_end_fupd_v =
  Closure (merge_env reg_allocProg_env_133 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypelinear_scan_hidden_state»))
              [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypelinear_scan_hidden_state»))
              [Var (Short «v5»); Var (Short «v4»); App Opapp [Var (Short «v6»); Var (Short «v3»)]; Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypelinear_scan_hidden_stateseldefint_end_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_133 init_env) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_hidden_state"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypelinear_scan_hidden_state"))))
              [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_134 =
  write «recordtypelinear_scan_hidden_stateseldefint_end_fupd» recordtypelinear_scan_hidden_stateseldefint_end_fupd_v
    reg_allocProg_env_133 -/
def reg_allocProg_env_134 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_hidden_stateseldefint_end_fupd"))
    recordtypelinear_scan_hidden_stateseldefint_end_fupd_v reg_allocProg_env_133

/- HOL4: recordtypelinear_scan_hidden_stateseldefsorted_regs_fupd_v =
  Closure (merge_env reg_allocProg_env_134 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypelinear_scan_hidden_state»))
              [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypelinear_scan_hidden_state»))
              [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); App Opapp [Var (Short «v6»); Var (Short «v2»)];
               Var (Short «v1»)])])) -/
def recordtypelinear_scan_hidden_stateseldefsorted_regs_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_134 init_env) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_hidden_state"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypelinear_scan_hidden_state"))))
              [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_135 =
  write «recordtypelinear_scan_hidden_stateseldefsorted_regs_fupd»
    recordtypelinear_scan_hidden_stateseldefsorted_regs_fupd_v reg_allocProg_env_134 -/
def reg_allocProg_env_135 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_hidden_stateseldefsorted_regs_fupd"))
    recordtypelinear_scan_hidden_stateseldefsorted_regs_fupd_v reg_allocProg_env_134

/- HOL4: recordtypelinear_scan_hidden_stateseldefsorted_moves_fupd_v =
  Closure (merge_env reg_allocProg_env_135 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypelinear_scan_hidden_state»))
              [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypelinear_scan_hidden_state»))
              [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               App Opapp [Var (Short «v6»); Var (Short «v1»)]])])) -/
def recordtypelinear_scan_hidden_stateseldefsorted_moves_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_135 init_env) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypelinear_scan_hidden_state"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypelinear_scan_hidden_state"))))
              [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: reg_allocProg_env_136 =
  write «recordtypelinear_scan_hidden_stateseldefsorted_moves_fupd»
    recordtypelinear_scan_hidden_stateseldefsorted_moves_fupd_v reg_allocProg_env_135 -/
def reg_allocProg_env_136 : sem_env v :=
  write (implode (lit "recordtypelinear_scan_hidden_stateseldefsorted_moves_fupd"))
    recordtypelinear_scan_hidden_stateseldefsorted_moves_fupd_v reg_allocProg_env_135

/- HOL4: <pretty text omitted: 141671 term nodes> -/
def run_linear_reg_alloc_intervals_v : v :=
  Closure (merge_env reg_allocProg_env_136 init_env) (implode (lit "v7_ct_"))
    (Fun (implode (lit "v6_k_"))
      (Fun (implode (lit "v5_forced_"))
        (Fun (implode (lit "v4_moves_"))
          (Fun (implode (lit "v3_reglist_unsorted_"))
            (Fun (implode (lit "v2_invbij_"))
              (Fun (implode (lit "v1_nmax_"))
                (Let (some (implode (lit "sorted_moves")))
                  (App Aalloc
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                          Ident («namespace».Short (implode (lit "v4_moves_")))],
                      Con none
                        [Lit (IntLit (int_of_num 0)),
                          Con none [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]])
                  (Let (some (implode (lit "sorted_regs")))
                    (App Aalloc
                      [App (Arith ast.Add IntT)
                          [Ident («namespace».Short (implode (lit "v1_nmax_"))), Lit (IntLit (int_of_num 1))],
                        Lit (IntLit (int_of_num 0))])
                    (Let (some (implode (lit "int_end")))
                      (App Aalloc
                        [App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v1_nmax_"))), Lit (IntLit (int_of_num 1))],
                          Lit (IntLit (int_of_num 1))])
                      (Let (some (implode (lit "int_beg")))
                        (App Aalloc
                          [App (Arith ast.Add IntT)
                              [Ident («namespace».Short (implode (lit "v1_nmax_"))), Lit (IntLit (int_of_num 1))],
                            Lit (IntLit (int_of_num 1))])
                        (Let (some (implode (lit "colors")))
                          (App Aalloc
                            [App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v1_nmax_"))), Lit (IntLit (int_of_num 1))],
                              Lit (IntLit (int_of_num 0))])
                          (Let (some (implode (lit "spill_register")))
                            (Fun (implode (lit "v4"))
                              (Fun (implode (lit "v3"))
                                (Let (some (implode (lit "v2")))
                                  (App Aupdate
                                    [Ident («namespace».Short (implode (lit "colors"))),
                                      Ident («namespace».Short (implode (lit "v3"))),
                                      App Opapp
                                        [Ident
                                            («namespace».Short
                                              (implode (lit "recordtypelinear_scan_stateseldefstacknum"))),
                                          Ident («namespace».Short (implode (lit "v4")))]])
                                  (App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Short
                                              (implode (lit "recordtypelinear_scan_stateseldefstacknum_fupd"))),
                                          Fun (implode (lit "v1"))
                                            (App (Arith ast.Add IntT)
                                              [Lit (IntLit (int_of_num 1)),
                                                Ident («namespace».Short (implode (lit "v1")))])],
                                      Ident («namespace».Short (implode (lit "v4")))]))))
                            (Letrec
                              [(implode (lit "map_colors"), implode (lit "v3"),
                                  Fun (implode (lit "v4"))
                                    (If
                                      (App (Test ast.Equal IntT)
                                        [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 0))])
                                      (Con none [])
                                      (Let (some (implode (lit "v2")))
                                        (App Asub
                                          [Ident («namespace».Short (implode (lit "colors"))),
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v4"))),
                                                  Lit (IntLit (int_of_num 1))])
                                              (If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))])
                                        (Let (some (implode (lit "v1")))
                                          (App Aupdate
                                            [Ident («namespace».Short (implode (lit "colors"))),
                                              Let (some (implode (lit "k")))
                                                (App (Arith ast.Sub IntT)
                                                  [Ident («namespace».Short (implode (lit "v4"))),
                                                    Lit (IntLit (int_of_num 1))])
                                                (If
                                                  (App (Test (Compare Lt) IntT)
                                                    [Ident («namespace».Short (implode (lit "k"))),
                                                      Lit (IntLit (int_of_num 0))])
                                                  (Lit (IntLit (int_of_num 0)))
                                                  (Ident («namespace».Short (implode (lit "k"))))),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "v3"))),
                                                  Ident («namespace».Short (implode (lit "v2")))]])
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "map_colors"))),
                                                  Ident («namespace».Short (implode (lit "v3")))],
                                              Let (some (implode (lit "k")))
                                                (App (Arith ast.Sub IntT)
                                                  [Ident («namespace».Short (implode (lit "v4"))),
                                                    Lit (IntLit (int_of_num 1))])
                                                (If
                                                  (App (Test (Compare Lt) IntT)
                                                    [Ident («namespace».Short (implode (lit "k"))),
                                                      Lit (IntLit (int_of_num 0))])
                                                  (Lit (IntLit (int_of_num 0)))
                                                  (Ident («namespace».Short (implode (lit "k")))))])))))]
                              (Letrec
                                [(implode (lit "st_ex_foldl"), implode (lit "v5"),
                                    Fun (implode (lit "v4"))
                                      (Fun (implode (lit "v6"))
                                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) (MAP Pvar []),
                                              Ident («namespace».Short (implode (lit "v4")))),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                (MAP Pvar [implode (lit "v3"), implode (lit "v2")]),
                                              Let (some (implode (lit "v1")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "v5"))),
                                                        Ident («namespace».Short (implode (lit "v4")))],
                                                    Ident («namespace».Short (implode (lit "v3")))])
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "st_ex_foldl"))),
                                                            Ident («namespace».Short (implode (lit "v5")))],
                                                        Ident («namespace».Short (implode (lit "v1")))],
                                                    Ident («namespace».Short (implode (lit "v2")))]))])))]
                                (Letrec
                                  [(implode (lit "map_colors_sub"), implode (lit "v5"),
                                      Mat (Ident («namespace».Short (implode (lit "v5"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) (MAP Pvar []),
                                            Con (some («namespace».Short (implode (lit "[]")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              (MAP Pvar [implode (lit "v4"), implode (lit "v3")]),
                                            Let (some (implode (lit "v2")))
                                              (App Asub
                                                [Ident («namespace».Short (implode (lit "colors"))),
                                                  Ident («namespace».Short (implode (lit "v4")))])
                                              (Let (some (implode (lit "v1")))
                                                (App Opapp
                                                  [Ident («namespace».Short (implode (lit "map_colors_sub"))),
                                                    Ident («namespace».Short (implode (lit "v3")))])
                                                (Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Ident («namespace».Short (implode (lit "v1")))])))])]
                                  (Letrec
                                    [(implode (lit "remove_inactive_intervals"), implode (lit "v8"),
                                        Fun (implode (lit "v9"))
                                          (Mat
                                            (App Opapp
                                              [Ident
                                                  («namespace».Short
                                                    (implode (lit "recordtypelinear_scan_stateseldefactive"))),
                                                Ident («namespace».Short (implode (lit "v9")))])
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) (MAP Pvar []),
                                                Ident («namespace».Short (implode (lit "v9")))),
                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                  (MAP Pvar [implode (lit "v7"), implode (lit "v6")]),
                                                Mat (Ident («namespace».Short (implode (lit "v7"))))
                                                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                                      If
                                                        (App (Test (Compare Lt) IntT)
                                                          [Ident («namespace».Short (implode (lit "v5"))),
                                                            Ident («namespace».Short (implode (lit "v8")))])
                                                        (Let (some (implode (lit "v3")))
                                                          (App Asub
                                                            [Ident («namespace».Short (implode (lit "colors"))),
                                                              Ident («namespace».Short (implode (lit "v4")))])
                                                          (Let (some (implode (lit "v1")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit
                                                                            "recordtypelinear_scan_stateseldefactive_fupd"))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short (implode (lit "const"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v6")))]],
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "recordtypelinear_scan_stateseldefcolorpool_fupd"))),
                                                                        Fun (implode (lit "v2"))
                                                                          (Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))])],
                                                                    Ident («namespace».Short (implode (lit "v9")))]])
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "remove_inactive_intervals"))),
                                                                    Ident («namespace».Short (implode (lit "v8")))],
                                                                Ident («namespace».Short (implode (lit "v1")))])))
                                                        (Ident («namespace».Short (implode (lit "v9")))))])]))]
                                    (Let (some (implode (lit "color_register")))
                                      (Fun (implode (lit "v5"))
                                        (Fun (implode (lit "v3"))
                                          (Fun (implode (lit "v2"))
                                            (Fun (implode (lit "v4"))
                                              (Let (some (implode (lit "v1")))
                                                (App Aupdate
                                                  [Ident («namespace».Short (implode (lit "colors"))),
                                                    Ident («namespace».Short (implode (lit "v3"))),
                                                    Ident («namespace».Short (implode (lit "v2")))])
                                                (If
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "is_phy_var_1"))),
                                                      Ident («namespace».Short (implode (lit "v3")))])
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode
                                                                (lit "recordtypelinear_scan_stateseldefactive_fupd"))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "add_active_interval"))),
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v4"))),
                                                                  Ident («namespace».Short (implode (lit "v3")))]]],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode
                                                                    (lit
                                                                      "recordtypelinear_scan_stateseldefphyregs_fupd"))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "sptree_insert_1"))),
                                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                                  Con none []]],
                                                          Ident («namespace».Short (implode (lit "v5")))]])
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode
                                                                (lit "recordtypelinear_scan_stateseldefactive_fupd"))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "add_active_interval"))),
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v4"))),
                                                                  Ident («namespace».Short (implode (lit "v3")))]]],
                                                      Ident («namespace».Short (implode (lit "v5")))])))))))
                                      (Letrec
                                        [(implode (lit "find_last_stealable"), implode (lit "v9"),
                                            Fun (implode (lit "v8"))
                                              (Mat (Ident («namespace».Short (implode (lit "v9"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) (MAP Pvar []),
                                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                                      (MAP Pvar [implode (lit "v7"), implode (lit "v6")]),
                                                    Let (some (implode (lit "v5")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "find_last_stealable"))),
                                                              Ident («namespace».Short (implode (lit "v6")))],
                                                          Ident («namespace».Short (implode (lit "v8")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                        [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                              (MAP Pvar []),
                                                            Let (some (implode (lit "v1")))
                                                              (App Asub
                                                                [Ident («namespace».Short (implode (lit "colors"))),
                                                                  App Opapp
                                                                    [Ident («namespace».Short (implode (lit "snd"))),
                                                                      Ident («namespace».Short (implode (lit "v7")))]])
                                                              (If
                                                                (Log Andalso
                                                                  (App (Arith ast.Not BoolT)
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "is_phy_var_1"))),
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "snd"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v7")))]]])
                                                                  (App Equality
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "sptree_lookup"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v8")))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "None"))))
                                                                        []]))
                                                                (Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Con none
                                                                      [Ident («namespace».Short (implode (lit "v7"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v6")))]])
                                                                (Con (some («namespace».Short (implode (lit "None"))))
                                                                  []))),
                                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                              (MAP Pvar [implode (lit "v4")]),
                                                            Mat (Ident («namespace».Short (implode (lit "v4"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v3")),
                                                                      Pvar (implode (lit "v2"))],
                                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Con none
                                                                        [Ident («namespace».Short (implode (lit "v3"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v7"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))]]])])]))]))]
                                        (Let (some (implode (lit "find_spill")))
                                          (Fun (implode (lit "v12"))
                                            (Fun (implode (lit "v13"))
                                              (Fun (implode (lit "v10"))
                                                (Fun (implode (lit "v11"))
                                                  (Fun (implode (lit "v9"))
                                                    (Let (some (implode (lit "v8")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "find_last_stealable"))),
                                                              App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "recordtypelinear_scan_stateseldefactive"))),
                                                                  Ident («namespace».Short (implode (lit "v12")))]],
                                                          Ident («namespace».Short (implode (lit "v13")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v8"))))
                                                        [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                              (MAP Pvar []),
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "spill_register"))),
                                                                    Ident («namespace».Short (implode (lit "v12")))],
                                                                Ident («namespace».Short (implode (lit "v10")))]),
                                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                              (MAP Pvar [implode (lit "v7")]),
                                                            Mat (Ident («namespace».Short (implode (lit "v7"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v6")),
                                                                      Pvar (implode (lit "v5"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v4")),
                                                                            Pvar (implode (lit "v3"))],
                                                                        If
                                                                          (Log Orelse
                                                                            (Ident
                                                                              («namespace».Short (implode (lit "v9"))))
                                                                            (App (Test (Compare Lt) IntT)
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v11"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v4")))]))
                                                                          (Let (some (implode (lit "v2")))
                                                                            (App Asub
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "colors"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))])
                                                                            (Let (some (implode (lit "v1")))
                                                                              (App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "spill_register"))),
                                                                                      App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "recordtypelinear_scan_stateseldefactive_fupd"))),
                                                                                              App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "const"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v5")))]],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v12")))]],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v3")))])
                                                                              (App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "color_register"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v1")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v10")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v2")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v11")))])))
                                                                          (App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "spill_register"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v12")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v10")))]))])])])))))))
                                          (Let (some (implode (lit "linear_reg_alloc_step_aux")))
                                            (Fun (implode (lit "v15"))
                                              (Fun (implode (lit "v10"))
                                                (Fun (implode (lit "v12"))
                                                  (Fun (implode (lit "v13"))
                                                    (Fun (implode (lit "v14"))
                                                      (Fun (implode (lit "v11"))
                                                        (Let (some (implode (lit "v8")))
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "filter")))),
                                                                  Fun (implode (lit "v9"))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "member")))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v9")))],
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "recordtypelinear_scan_stateseldefcolorpool"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v15")))]])],
                                                              Ident («namespace».Short (implode (lit "v12")))])
                                                          (Mat
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "find_color_in_list"))),
                                                                    Ident («namespace».Short (implode (lit "v8")))],
                                                                Ident («namespace».Short (implode (lit "v10")))])
                                                            [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                  (MAP Pvar []),
                                                                Mat
                                                                  (App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "find_color"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v15")))],
                                                                      Ident («namespace».Short (implode (lit "v10")))])
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v3")),
                                                                          Pvar (implode (lit "v2"))],
                                                                      Mat
                                                                        (Ident («namespace».Short (implode (lit "v2"))))
                                                                        [(Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "None"))))
                                                                              (MAP Pvar []),
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "find_spill"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v3")))],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v10")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v13")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v14")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v11")))]),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
                                                                              (MAP Pvar [implode (lit "v1")]),
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "color_register"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v3")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v13")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v1")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v14")))])])]),
                                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                  (MAP Pvar [implode (lit "v7")]),
                                                                Mat (Ident («namespace».Short (implode (lit "v7"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v6")),
                                                                          Pvar (implode (lit "v5"))],
                                                                      App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "color_register"))),
                                                                                      App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "recordtypelinear_scan_stateseldefcolorpool_fupd"))),
                                                                                              App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit "List"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "filter")))),
                                                                                                  Fun
                                                                                                    (implode (lit "v4"))
                                                                                                    (App
                                                                                                      (Arith ast.Not
                                                                                                        BoolT)
                                                                                                      [App
                                                                                                          (Test
                                                                                                            ast.Equal
                                                                                                            IntT)
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v6"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v4")))]])]],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v15")))]],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v13")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v6")))],
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v14")))])])]))))))))
                                            (Let (some (implode (lit "linear_reg_alloc_step_pass1")))
                                              (Fun (implode (lit "v12"))
                                                (Fun (implode (lit "v9"))
                                                  (Fun (implode (lit "v11"))
                                                    (Fun (implode (lit "v10"))
                                                      (Let (some (implode (lit "v8")))
                                                        (App Asub
                                                          [Ident («namespace».Short (implode (lit "int_beg"))),
                                                            Ident («namespace».Short (implode (lit "v10")))])
                                                        (Let (some (implode (lit "v7")))
                                                          (App Asub
                                                            [Ident («namespace».Short (implode (lit "int_end"))),
                                                              Ident («namespace».Short (implode (lit "v10")))])
                                                          (Let (some (implode (lit "v6")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "remove_inactive_intervals"))),
                                                                    Ident («namespace».Short (implode (lit "v8")))],
                                                                Ident («namespace».Short (implode (lit "v11")))])
                                                            (If
                                                              (App Opapp
                                                                [Ident
                                                                    («namespace».Short (implode (lit "is_stack_var"))),
                                                                  Ident («namespace».Short (implode (lit "v10")))])
                                                              (App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "spill_register"))),
                                                                      Ident («namespace».Short (implode (lit "v6")))],
                                                                  Ident («namespace».Short (implode (lit "v10")))])
                                                              (Let (some (implode (lit "v5")))
                                                                (App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "map_colors_sub"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "misc_the"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []],
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "sptree_lookup"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v10")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v12")))]]])
                                                                (Let (some (implode (lit "v3")))
                                                                  (App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "sptree_fromalist"))),
                                                                      App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Long (implode (lit "List"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "map")))),
                                                                              Fun (implode (lit "v4"))
                                                                                (Con none
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v4"))),
                                                                                    Con none []])],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v5")))]])
                                                                  (If
                                                                    (App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "is_phy_var_1"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v10")))])
                                                                    (If
                                                                      (App (Test (Compare Lt) IntT)
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v10"))),
                                                                          App (Arith ast.Mul IntT)
                                                                            [Lit (IntLit (int_of_num 2)),
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "recordtypelinear_scan_stateseldefcolormax"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v6")))]]])
                                                                      (Let (some (implode (lit "v1")))
                                                                        (App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "union_1"))),
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "recordtypelinear_scan_stateseldefphyregs"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v6")))]],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v3")))])
                                                                        (App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "linear_reg_alloc_step_aux"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v6")))],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v1")))],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v10")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v7")))],
                                                                            App (Test (Compare Leq) IntT)
                                                                              [Lit (IntLit (int_of_num 0)),
                                                                                Lit (IntLit (int_of_num 0))]]))
                                                                      (App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "spill_register"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v6")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v10")))]))
                                                                    (Let (some (implode (lit "v2")))
                                                                      (App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "map_colors_sub"))),
                                                                          App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "misc_the"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []],
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "sptree_lookup"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v10")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v9")))]]])
                                                                      (App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "linear_reg_alloc_step_aux"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v6")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v3")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v2")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v10")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v7")))],
                                                                          App (Test (Compare Lt) IntT)
                                                                            [Lit (IntLit (int_of_num 0)),
                                                                              Lit (IntLit (int_of_num 0))]])))))))))))))
                                              (Let (some (implode (lit "linear_reg_alloc_step_pass2")))
                                                (Fun (implode (lit "v12"))
                                                  (Fun (implode (lit "v9"))
                                                    (Fun (implode (lit "v11"))
                                                      (Fun (implode (lit "v10"))
                                                        (Let (some (implode (lit "v8")))
                                                          (App Asub
                                                            [Ident («namespace».Short (implode (lit "int_beg"))),
                                                              Ident («namespace».Short (implode (lit "v10")))])
                                                          (Let (some (implode (lit "v7")))
                                                            (App Asub
                                                              [Ident («namespace».Short (implode (lit "int_end"))),
                                                                Ident («namespace».Short (implode (lit "v10")))])
                                                            (Let (some (implode (lit "v6")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "remove_inactive_intervals"))),
                                                                      Ident («namespace».Short (implode (lit "v8")))],
                                                                  Ident («namespace».Short (implode (lit "v11")))])
                                                              (Let (some (implode (lit "v5")))
                                                                (App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "map_colors_sub"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "misc_the"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []],
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "sptree_lookup"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v10")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v12")))]]])
                                                                (Let (some (implode (lit "v4")))
                                                                  (App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "sptree_fromalist"))),
                                                                      App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Long (implode (lit "List"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "map")))),
                                                                              Fun (implode (lit "v1"))
                                                                                (Con none
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v1"))),
                                                                                    Con none []])],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v5")))]])
                                                                  (Let (some (implode (lit "v3")))
                                                                    (App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "map_colors_sub"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "misc_the"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []],
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "sptree_lookup"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v10")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v9")))]]])
                                                                    (If
                                                                      (App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "is_phy_var_1"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v10")))])
                                                                      (Let (some (implode (lit "v2")))
                                                                        (App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "union_1"))),
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "recordtypelinear_scan_stateseldefphyregs"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v6")))]],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v4")))])
                                                                        (App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "linear_reg_alloc_step_aux"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v6")))],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v2")))],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v10")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v7")))],
                                                                            App (Test (Compare Lt) IntT)
                                                                              [Lit (IntLit (int_of_num 0)),
                                                                                Lit (IntLit (int_of_num 0))]]))
                                                                      (App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "linear_reg_alloc_step_aux"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v6")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v4")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v3")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v10")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v7")))],
                                                                          App (Test (Compare Lt) IntT)
                                                                            [Lit (IntLit (int_of_num 0)),
                                                                              Lit (IntLit (int_of_num 0))]]))))))))))))
                                                (Letrec
                                                  [(implode (lit "find_reg_exchange"), implode (lit "v10"),
                                                      Fun (implode (lit "v11"))
                                                        (Fun (implode (lit "v9"))
                                                          (Mat (Ident («namespace».Short (implode (lit "v10"))))
                                                            [(Pcon (some («namespace».Short (implode (lit "[]"))))
                                                                  (MAP Pvar []),
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v11"))),
                                                                    Ident («namespace».Short (implode (lit "v9")))]),
                                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                                  (MAP Pvar [implode (lit "v8"), implode (lit "v7")]),
                                                                Let (some (implode (lit "v6")))
                                                                  (App Asub
                                                                    [Ident («namespace».Short (implode (lit "colors"))),
                                                                      Ident («namespace».Short (implode (lit "v8")))])
                                                                  (Let (some (implode (lit "v5")))
                                                                    (App (Arith (ast.Div RoundDown) IntT)
                                                                      [Ident («namespace».Short (implode (lit "v8"))),
                                                                        Lit (IntLit (int_of_num 2))])
                                                                    (Let (some (implode (lit "v3")))
                                                                      (Mat
                                                                        (App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "sptree_lookup"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v5")))],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v9")))])
                                                                        [(Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "None"))))
                                                                              (MAP Pvar []),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v5")))),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
                                                                              (MAP Pvar [implode (lit "v4")]),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v4"))))])
                                                                      (Let (some (implode (lit "v1")))
                                                                        (Mat
                                                                          (App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "sptree_lookup"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v6")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v11")))])
                                                                          [(Pcon
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "None"))))
                                                                                (MAP Pvar []),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v6")))),
                                                                            (Pcon
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Some"))))
                                                                                (MAP Pvar [implode (lit "v2")]),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2"))))])
                                                                        (App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "find_reg_exchange"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v7")))],
                                                                                App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "sptree_insert_1"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v6")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v5")))],
                                                                                    App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "sptree_insert_1"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v3")))],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v1")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v11")))]]],
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "sptree_insert_1"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v5")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v6")))],
                                                                                App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "sptree_insert_1"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v1")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v3")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "v9")))]]])))))])))]
                                                  (Let (some (implode (lit "apply_reg_exchange")))
                                                    (Fun (implode (lit "v7"))
                                                      (Let (some (implode (lit "v6")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "find_reg_exchange"))),
                                                                    Ident («namespace».Short (implode (lit "v7")))],
                                                                Con (some («namespace».Short (implode (lit "Ln")))) []],
                                                            Con (some («namespace».Short (implode (lit "Ln")))) []])
                                                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                                              Let (some (implode (lit "v3")))
                                                                (App Alength
                                                                  [Ident («namespace».Short (implode (lit "colors")))])
                                                                (App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "map_colors"))),
                                                                        Fun (implode (lit "v2"))
                                                                          (Mat
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "sptree_lookup"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v5")))])
                                                                            [(Pcon
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "None"))))
                                                                                  (MAP Pvar []),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v2")))),
                                                                              (Pcon
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Some"))))
                                                                                  (MAP Pvar [implode (lit "v1")]),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1"))))])],
                                                                    Ident
                                                                      («namespace».Short (implode (lit "v3")))]))])))
                                                    (Letrec
                                                      [(implode (lit "list_to_sorted_regs"), implode (lit "v4"),
                                                          Fun (implode (lit "v5"))
                                                            (Mat (Ident («namespace».Short (implode (lit "v4"))))
                                                              [(Pcon (some («namespace».Short (implode (lit "[]"))))
                                                                    (MAP Pvar []),
                                                                  Con none []),
                                                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                                                    (MAP Pvar [implode (lit "v3"), implode (lit "v2")]),
                                                                  Let (some (implode (lit "v1")))
                                                                    (App Aupdate
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "sorted_regs"))),
                                                                        Ident («namespace».Short (implode (lit "v5"))),
                                                                        Ident («namespace».Short (implode (lit "v3")))])
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "list_to_sorted_regs"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v2")))],
                                                                        App (Arith ast.Add IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v5"))),
                                                                            Lit (IntLit (int_of_num 1))]]))]))]
                                                      (Let (some (implode (lit "swap_regs")))
                                                        (Fun (implode (lit "v4"))
                                                          (Fun (implode (lit "v5"))
                                                            (Let (some (implode (lit "v3")))
                                                              (App Asub
                                                                [Ident
                                                                    («namespace».Short (implode (lit "sorted_regs"))),
                                                                  Ident («namespace».Short (implode (lit "v4")))])
                                                              (Let (some (implode (lit "v2")))
                                                                (App Asub
                                                                  [Ident
                                                                      («namespace».Short (implode (lit "sorted_regs"))),
                                                                    Ident («namespace».Short (implode (lit "v5")))])
                                                                (Let (some (implode (lit "v1")))
                                                                  (App Aupdate
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "sorted_regs"))),
                                                                      Ident («namespace».Short (implode (lit "v4"))),
                                                                      Ident («namespace».Short (implode (lit "v2")))])
                                                                  (App Aupdate
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "sorted_regs"))),
                                                                      Ident («namespace».Short (implode (lit "v5"))),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v3")))]))))))
                                                        (Letrec
                                                          [(implode (lit "partition_regs"), implode (lit "v5"),
                                                              Fun (implode (lit "v7"))
                                                                (Fun (implode (lit "v4"))
                                                                  (Fun (implode (lit "v6"))
                                                                    (If
                                                                      (App (Test (Compare Leq) IntT)
                                                                        [Ident («namespace».Short (implode (lit "v6"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v5")))])
                                                                      (Ident («namespace».Short (implode (lit "v5"))))
                                                                      (Let (some (implode (lit "v3")))
                                                                        (App Asub
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "sorted_regs"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v5")))])
                                                                        (Let (some (implode (lit "v2")))
                                                                          (App Asub
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "int_beg"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3")))])
                                                                          (If
                                                                            (Log Orelse
                                                                              (App (Test (Compare Lt) IntT)
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v4")))])
                                                                              (Log Andalso
                                                                                (App (Test ast.Equal IntT)
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v4")))])
                                                                                (App (Test (Compare Leq) IntT)
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v7")))])))
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "partition_regs"))),
                                                                                            App (Arith ast.Add IntT)
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v5"))),
                                                                                                Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 1))]],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v7")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v4")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v6")))])
                                                                            (Let (some (implode (lit "v1")))
                                                                              (App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "swap_regs"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5")))],
                                                                                  Let (some (implode (lit "k")))
                                                                                    (App (Arith ast.Sub IntT)
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v6"))),
                                                                                        Lit (IntLit (int_of_num 1))])
                                                                                    (If
                                                                                      (App (Test (Compare Lt) IntT)
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "k"))),
                                                                                          Lit (IntLit (int_of_num 0))])
                                                                                      (Lit (IntLit (int_of_num 0)))
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "k")))))])
                                                                              (App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "partition_regs"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v5")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v7")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v4")))],
                                                                                  Let (some (implode (lit "k")))
                                                                                    (App (Arith ast.Sub IntT)
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v6"))),
                                                                                        Lit (IntLit (int_of_num 1))])
                                                                                    (If
                                                                                      (App (Test (Compare Lt) IntT)
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "k"))),
                                                                                          Lit (IntLit (int_of_num 0))])
                                                                                      (Lit (IntLit (int_of_num 0)))
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "k")))))])))))))))]
                                                          (Letrec
                                                            [(implode (lit "sort_regs"), implode (lit "v6"),
                                                                Fun (implode (lit "v7"))
                                                                  (If
                                                                    (App (Test (Compare Leq) IntT)
                                                                      [Ident («namespace».Short (implode (lit "v7"))),
                                                                        App (Arith ast.Add IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v6"))),
                                                                            Lit (IntLit (int_of_num 1))]])
                                                                    (Con none [])
                                                                    (Let (some (implode (lit "v5")))
                                                                      (App Asub
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "sorted_regs"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v6")))])
                                                                      (Let (some (implode (lit "v4")))
                                                                        (App Asub
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "int_beg"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v5")))])
                                                                        (Let (some (implode (lit "v3")))
                                                                          (App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "partition_regs"))),
                                                                                          App (Arith ast.Add IntT)
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v6"))),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 1))]],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v4")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v7")))])
                                                                          (Let (some (implode (lit "v2")))
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "swap_regs"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v6")))],
                                                                                Let (some (implode (lit "k")))
                                                                                  (App (Arith ast.Sub IntT)
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v3"))),
                                                                                      Lit (IntLit (int_of_num 1))])
                                                                                  (If
                                                                                    (App (Test (Compare Lt) IntT)
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "k"))),
                                                                                        Lit (IntLit (int_of_num 0))])
                                                                                    (Lit (IntLit (int_of_num 0)))
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "k")))))])
                                                                            (If
                                                                              (Log Orelse
                                                                                (App (Test (Compare Leq) IntT)
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v6")))])
                                                                                (App (Test (Compare Lt) IntT)
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v7"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))]))
                                                                              (Con none [])
                                                                              (Let (some (implode (lit "v1")))
                                                                                (App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "sort_regs"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v6")))],
                                                                                    Let (some (implode (lit "k")))
                                                                                      (App (Arith ast.Sub IntT)
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v3"))),
                                                                                          Lit (IntLit (int_of_num 1))])
                                                                                      (If
                                                                                        (App (Test (Compare Lt) IntT)
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "k"))),
                                                                                            Lit
                                                                                              (IntLit (int_of_num 0))])
                                                                                        (Lit (IntLit (int_of_num 0)))
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "k")))))])
                                                                                (App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "sort_regs"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v3")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v7")))])))))))))]
                                                            (Letrec
                                                              [(implode (lit "sorted_regs_to_list"), implode (lit "v4"),
                                                                  Fun (implode (lit "v3"))
                                                                    (If
                                                                      (App (Test (Compare Leq) IntT)
                                                                        [Ident («namespace».Short (implode (lit "v3"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v4")))])
                                                                      (Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        [])
                                                                      (Let (some (implode (lit "v2")))
                                                                        (App Asub
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "sorted_regs"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v4")))])
                                                                        (Let (some (implode (lit "v1")))
                                                                          (App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "sorted_regs_to_list"))),
                                                                                  App (Arith ast.Add IntT)
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v4"))),
                                                                                      Lit (IntLit (int_of_num 1))]],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3")))])
                                                                          (Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1")))])))))]
                                                              (Letrec
                                                                [(implode (lit "list_to_sorted_moves"),
                                                                    implode (lit "v4"),
                                                                    Fun (implode (lit "v5"))
                                                                      (Mat
                                                                        (Ident («namespace».Short (implode (lit "v4"))))
                                                                        [(Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              (MAP Pvar []),
                                                                            Con none []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              (MAP Pvar
                                                                                [implode (lit "v3"),
                                                                                  implode (lit "v2")]),
                                                                            Let (some (implode (lit "v1")))
                                                                              (App Aupdate
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "sorted_moves"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v3")))])
                                                                              (App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "list_to_sorted_moves"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v2")))],
                                                                                  App (Arith ast.Add IntT)
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5"))),
                                                                                      Lit
                                                                                        (IntLit (int_of_num 1))]]))]))]
                                                                (Let (some (implode (lit "swap_moves")))
                                                                  (Fun (implode (lit "v4"))
                                                                    (Fun (implode (lit "v5"))
                                                                      (Let (some (implode (lit "v3")))
                                                                        (App Asub
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "sorted_moves"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v4")))])
                                                                        (Let (some (implode (lit "v2")))
                                                                          (App Asub
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "sorted_moves"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5")))])
                                                                          (Let (some (implode (lit "v1")))
                                                                            (App Aupdate
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "sorted_moves"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v4"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v2")))])
                                                                            (App Aupdate
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "sorted_moves"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v5"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))]))))))
                                                                  (Letrec
                                                                    [(implode (lit "partition_moves"),
                                                                        implode (lit "v3"),
                                                                        Fun (implode (lit "v4"))
                                                                          (Fun (implode (lit "v5"))
                                                                            (If
                                                                              (App (Test (Compare Leq) IntT)
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v3")))])
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3"))))
                                                                              (Let (some (implode (lit "v2")))
                                                                                (App Asub
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "sorted_moves"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))])
                                                                                (If
                                                                                  (App (Test (Compare Lt) IntT)
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "fst"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v2")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v4")))])
                                                                                  (App Opapp
                                                                                    [App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "partition_moves"))),
                                                                                              App (Arith ast.Add IntT)
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v3"))),
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 1))]],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v4")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5")))])
                                                                                  (Let (some (implode (lit "v1")))
                                                                                    (App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "swap_moves"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v3")))],
                                                                                        Let (some (implode (lit "k")))
                                                                                          (App (Arith ast.Sub IntT)
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v5"))),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 1))])
                                                                                          (If
                                                                                            (App
                                                                                              (Test (Compare Lt) IntT)
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "k"))),
                                                                                                Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 0))])
                                                                                            (Lit
                                                                                              (IntLit (int_of_num 0)))
                                                                                            (Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "k")))))])
                                                                                    (App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "partition_moves"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v3")))],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v4")))],
                                                                                        Let (some (implode (lit "k")))
                                                                                          (App (Arith ast.Sub IntT)
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v5"))),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 1))])
                                                                                          (If
                                                                                            (App
                                                                                              (Test (Compare Lt) IntT)
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "k"))),
                                                                                                Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 0))])
                                                                                            (Lit
                                                                                              (IntLit (int_of_num 0)))
                                                                                            (Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "k")))))])))))))]
                                                                    (Letrec
                                                                      [(implode (lit "sort_moves_1"),
                                                                          implode (lit "v5"),
                                                                          Fun (implode (lit "v6"))
                                                                            (If
                                                                              (App (Test (Compare Leq) IntT)
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v6"))),
                                                                                  App (Arith ast.Add IntT)
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5"))),
                                                                                      Lit (IntLit (int_of_num 1))]])
                                                                              (Con none [])
                                                                              (Let (some (implode (lit "v4")))
                                                                                (App Asub
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "sorted_moves"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v5")))])
                                                                                (Let (some (implode (lit "v3")))
                                                                                  (App Opapp
                                                                                    [App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "partition_moves"))),
                                                                                              App (Arith ast.Add IntT)
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v5"))),
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 1))]],
                                                                                          App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "fst"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v4")))]],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v6")))])
                                                                                  (Let (some (implode (lit "v2")))
                                                                                    (App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "swap_moves"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v5")))],
                                                                                        Let (some (implode (lit "k")))
                                                                                          (App (Arith ast.Sub IntT)
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v3"))),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 1))])
                                                                                          (If
                                                                                            (App
                                                                                              (Test (Compare Lt) IntT)
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "k"))),
                                                                                                Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 0))])
                                                                                            (Lit
                                                                                              (IntLit (int_of_num 0)))
                                                                                            (Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "k")))))])
                                                                                    (If
                                                                                      (Log Orelse
                                                                                        (App (Test (Compare Leq) IntT)
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v3"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v5")))])
                                                                                        (App (Test (Compare Lt) IntT)
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v6"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v3")))]))
                                                                                      (Con none [])
                                                                                      (Let (some (implode (lit "v1")))
                                                                                        (App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "sort_moves_1"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v5")))],
                                                                                            Let
                                                                                              (some (implode (lit "k")))
                                                                                              (App (Arith ast.Sub IntT)
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v3"))),
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 1))])
                                                                                              (If
                                                                                                (App
                                                                                                  (Test (Compare Lt)
                                                                                                    IntT)
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "k"))),
                                                                                                    Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num
                                                                                                          0))])
                                                                                                (Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 0)))
                                                                                                (Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "k")))))])
                                                                                        (App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "sort_moves_1"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v3")))],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v6")))]))))))))]
                                                                      (Letrec
                                                                        [(implode (lit "sorted_moves_to_list"),
                                                                            implode (lit "v4"),
                                                                            Fun (implode (lit "v3"))
                                                                              (If
                                                                                (App (Test (Compare Leq) IntT)
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v4")))])
                                                                                (Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  [])
                                                                                (Let (some (implode (lit "v2")))
                                                                                  (App Asub
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "sorted_moves"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v4")))])
                                                                                  (Let (some (implode (lit "v1")))
                                                                                    (App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "sorted_moves_to_list"))),
                                                                                            App (Arith ast.Add IntT)
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v4"))),
                                                                                                Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 1))]],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v3")))])
                                                                                    (Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v1")))])))))]
                                                                        (Letrec
                                                                          [(implode (lit "edges_to_adjlist"),
                                                                              implode (lit "v7"),
                                                                              Fun (implode (lit "v8"))
                                                                                (Mat
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v7"))))
                                                                                  [(Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        (MAP Pvar []),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v8")))),
                                                                                    (Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        (MAP Pvar
                                                                                          [implode (lit "v6"),
                                                                                            implode (lit "v5")]),
                                                                                      Mat
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v6"))))
                                                                                        [(Pcon none
                                                                                              [Pvar
                                                                                                  (implode (lit "v4")),
                                                                                                Pvar
                                                                                                  (implode (lit "v3"))],
                                                                                            If
                                                                                              (App (Test ast.Equal IntT)
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v4"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v3")))])
                                                                                              (App Opapp
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "edges_to_adjlist"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v5")))],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v8")))])
                                                                                              (Let
                                                                                                (some
                                                                                                  (implode (lit "v2")))
                                                                                                (App Asub
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "int_beg"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v4")))])
                                                                                                (Let
                                                                                                  (some
                                                                                                    (implode
                                                                                                      (lit "v1")))
                                                                                                  (App Asub
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "int_beg"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v3")))])
                                                                                                  (If
                                                                                                    (Log Orelse
                                                                                                      (App
                                                                                                        (Test
                                                                                                          (Compare Lt)
                                                                                                          IntT)
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v2"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v1")))])
                                                                                                      (Log Andalso
                                                                                                        (App
                                                                                                          (Test
                                                                                                            ast.Equal
                                                                                                            IntT)
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v2"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v1")))])
                                                                                                        (App
                                                                                                          (Test
                                                                                                            (Compare
                                                                                                              Leq)
                                                                                                            IntT)
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v4"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v3")))])))
                                                                                                    (App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "edges_to_adjlist"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v5")))],
                                                                                                        App Opapp
                                                                                                          [App Opapp
                                                                                                              [App Opapp
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "sptree_insert_1"))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v3")))],
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "::"))))
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v4"))),
                                                                                                                    App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "misc_the"))),
                                                                                                                            Con
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "[]"))))
                                                                                                                              []],
                                                                                                                        App
                                                                                                                          Opapp
                                                                                                                          [App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "sptree_lookup"))),
                                                                                                                                Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v3")))],
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v8")))]]]],
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v8")))]])
                                                                                                    (App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "edges_to_adjlist"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v5")))],
                                                                                                        App Opapp
                                                                                                          [App Opapp
                                                                                                              [App Opapp
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "sptree_insert_1"))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v4")))],
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "::"))))
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v3"))),
                                                                                                                    App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "misc_the"))),
                                                                                                                            Con
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "[]"))))
                                                                                                                              []],
                                                                                                                        App
                                                                                                                          Opapp
                                                                                                                          [App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "sptree_lookup"))),
                                                                                                                                Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v4")))],
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v8")))]]]],
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v8")))]])))))])]))]
                                                                          (Letrec
                                                                            [(implode (lit "st_ex_filter_good"),
                                                                                implode (lit "v5"),
                                                                                Fun (implode (lit "v6"))
                                                                                  (Mat
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v6"))))
                                                                                    [(Pcon
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          (MAP Pvar []),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []),
                                                                                      (Pcon
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          (MAP Pvar
                                                                                            [implode (lit "v4"),
                                                                                              implode (lit "v3")]),
                                                                                        Let (some (implode (lit "v2")))
                                                                                          (App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v5"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v4")))])
                                                                                          (If
                                                                                            (Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v2"))))
                                                                                            (Let
                                                                                              (some
                                                                                                (implode (lit "v1")))
                                                                                              (App Opapp
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "st_ex_filter_good"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v5")))],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v3")))])
                                                                                              (Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v4"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v1")))]))
                                                                                            (App Opapp
                                                                                              [App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "st_ex_filter_good"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v5")))],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "v3")))])))]))]
                                                                            (Let
                                                                              (some
                                                                                (implode
                                                                                  (lit "linear_reg_alloc_intervals")))
                                                                              (Fun (implode (lit "v31"))
                                                                                (Fun (implode (lit "v30"))
                                                                                  (Fun (implode (lit "v32"))
                                                                                    (Fun (implode (lit "v33"))
                                                                                      (Let (some (implode (lit "v29")))
                                                                                        (App Opapp
                                                                                          [Ident
                                                                                              («namespace».Long
                                                                                                (implode (lit "List"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "length")))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v33")))])
                                                                                        (Let
                                                                                          (some (implode (lit "v28")))
                                                                                          (App Opapp
                                                                                            [Ident
                                                                                                («namespace».Long
                                                                                                  (implode (lit "List"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "length")))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v32")))])
                                                                                          (Let
                                                                                            (some (implode (lit "v27")))
                                                                                            (App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "linear_reg_alloc_pass1_initial_state"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v31")))])
                                                                                            (Let
                                                                                              (some
                                                                                                (implode (lit "v26")))
                                                                                              (App Opapp
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "list_to_sorted_regs"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v33")))],
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 0))])
                                                                                              (Let
                                                                                                (some
                                                                                                  (implode (lit "v25")))
                                                                                                (App Opapp
                                                                                                  [App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "sort_regs"))),
                                                                                                        Lit
                                                                                                          (IntLit
                                                                                                            (int_of_num
                                                                                                              0))],
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v29")))])
                                                                                                (Let
                                                                                                  (some
                                                                                                    (implode
                                                                                                      (lit "v24")))
                                                                                                  (App Opapp
                                                                                                    [App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "sorted_regs_to_list"))),
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                0))],
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v29")))])
                                                                                                  (Let
                                                                                                    (some
                                                                                                      (implode
                                                                                                        (lit "v23")))
                                                                                                    (App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Long
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "List"))
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "filter")))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "is_phy_var_1")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v24")))])
                                                                                                    (Let
                                                                                                      (some
                                                                                                        (implode
                                                                                                          (lit "v22")))
                                                                                                      (App Opapp
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Long
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "List"))
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "filter")))),
                                                                                                              Fun
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v1"))
                                                                                                                (App
                                                                                                                  (Test
                                                                                                                    (Compare
                                                                                                                      Lt)
                                                                                                                    IntT)
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v1"))),
                                                                                                                    App
                                                                                                                      (Arith
                                                                                                                        ast.Mul
                                                                                                                        IntT)
                                                                                                                      [Lit
                                                                                                                          (IntLit
                                                                                                                            (int_of_num
                                                                                                                              2)),
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v31")))]])],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v23")))])
                                                                                                      (Let
                                                                                                        (some
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v21")))
                                                                                                        (App Opapp
                                                                                                          [App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Long
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "List"))
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "filter")))),
                                                                                                                Fun
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v2"))
                                                                                                                  (App
                                                                                                                    (Test
                                                                                                                      (Compare
                                                                                                                        Leq)
                                                                                                                      IntT)
                                                                                                                    [App
                                                                                                                        (Arith
                                                                                                                          ast.Mul
                                                                                                                          IntT)
                                                                                                                        [Lit
                                                                                                                            (IntLit
                                                                                                                              (int_of_num
                                                                                                                                2)),
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v31")))],
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v2")))])],
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v23")))])
                                                                                                        (Let
                                                                                                          (some
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v20")))
                                                                                                          (App Opapp
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "list_to_sorted_moves"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v32")))],
                                                                                                              Lit
                                                                                                                (IntLit
                                                                                                                  (int_of_num
                                                                                                                    0))])
                                                                                                          (Let
                                                                                                            (some
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v19")))
                                                                                                            (App Opapp
                                                                                                              [App Opapp
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "sort_moves_1"))),
                                                                                                                    Lit
                                                                                                                      (IntLit
                                                                                                                        (int_of_num
                                                                                                                          0))],
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v28")))])
                                                                                                            (Let
                                                                                                              (some
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v18")))
                                                                                                              (App Opapp
                                                                                                                [App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "sorted_moves_to_list"))),
                                                                                                                      Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            0))],
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v28")))])
                                                                                                              (Let
                                                                                                                (some
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v17")))
                                                                                                                (App
                                                                                                                  Opapp
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "edges_to_adjlist"))),
                                                                                                                        App
                                                                                                                          Opapp
                                                                                                                          [App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Long
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "List"))
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "map")))),
                                                                                                                                Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "snd")))],
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v18")))]],
                                                                                                                    Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "Ln"))))
                                                                                                                      []])
                                                                                                                (Let
                                                                                                                  (some
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v16")))
                                                                                                                  (App
                                                                                                                    Opapp
                                                                                                                    [App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "edges_to_adjlist"))),
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v30")))],
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Ln"))))
                                                                                                                        []])
                                                                                                                  (Let
                                                                                                                    (some
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v15")))
                                                                                                                    (App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "st_ex_foldl"))),
                                                                                                                                App
                                                                                                                                  Opapp
                                                                                                                                  [App
                                                                                                                                      Opapp
                                                                                                                                      [Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "linear_reg_alloc_step_pass1"))),
                                                                                                                                        Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "v16")))],
                                                                                                                                    Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v17")))]],
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v27")))],
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v24")))])
                                                                                                                    (Let
                                                                                                                      (some
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v14")))
                                                                                                                      (App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "apply_reg_exchange"))),
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v22")))])
                                                                                                                      (Let
                                                                                                                        (some
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v13")))
                                                                                                                        (App
                                                                                                                          Opapp
                                                                                                                          [App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "st_ex_filter_good"))),
                                                                                                                                Fun
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v4"))
                                                                                                                                  (Let
                                                                                                                                    (some
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v3")))
                                                                                                                                    (App
                                                                                                                                      Asub
                                                                                                                                      [Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "colors"))),
                                                                                                                                        Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "v4")))])
                                                                                                                                    (Log
                                                                                                                                      Orelse
                                                                                                                                      (App
                                                                                                                                        Opapp
                                                                                                                                        [Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "is_stack_var"))),
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v4")))])
                                                                                                                                      (App
                                                                                                                                        (Test
                                                                                                                                          (Compare
                                                                                                                                            Leq)
                                                                                                                                          IntT)
                                                                                                                                        [Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v31"))),
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v3")))])))],
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v24")))])
                                                                                                                        (Let
                                                                                                                          (some
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v12")))
                                                                                                                          (App
                                                                                                                            Opapp
                                                                                                                            [App
                                                                                                                                Opapp
                                                                                                                                [Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "linear_reg_alloc_pass2_initial_state"))),
                                                                                                                                  Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v31")))],
                                                                                                                              App
                                                                                                                                Opapp
                                                                                                                                [Ident
                                                                                                                                    («namespace».Long
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "List"))
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "length")))),
                                                                                                                                  Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v13")))]])
                                                                                                                          (Let
                                                                                                                            (some
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v11")))
                                                                                                                            (App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "sptree_fromalist"))),
                                                                                                                                App
                                                                                                                                  Opapp
                                                                                                                                  [App
                                                                                                                                      Opapp
                                                                                                                                      [Ident
                                                                                                                                          («namespace».Long
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "List"))
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "map")))),
                                                                                                                                        Fun
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "v5"))
                                                                                                                                          (Con
                                                                                                                                            none
                                                                                                                                            [Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "v5"))),
                                                                                                                                              Con
                                                                                                                                                none
                                                                                                                                                []])],
                                                                                                                                    Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v13")))]])
                                                                                                                            (Let
                                                                                                                              (some
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v10")))
                                                                                                                              (App
                                                                                                                                Opapp
                                                                                                                                [App
                                                                                                                                    Opapp
                                                                                                                                    [Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "sptree_map"))),
                                                                                                                                      App
                                                                                                                                        Opapp
                                                                                                                                        [Ident
                                                                                                                                            («namespace».Long
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "List"))
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "filter")))),
                                                                                                                                          Fun
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "v6"))
                                                                                                                                            (App
                                                                                                                                              (Arith
                                                                                                                                                ast.Not
                                                                                                                                                BoolT)
                                                                                                                                              [App
                                                                                                                                                  Equality
                                                                                                                                                  [App
                                                                                                                                                      Opapp
                                                                                                                                                      [App
                                                                                                                                                          Opapp
                                                                                                                                                          [Ident
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "sptree_lookup"))),
                                                                                                                                                            Ident
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "v6")))],
                                                                                                                                                        Ident
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "v11")))],
                                                                                                                                                    Con
                                                                                                                                                      (some
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "None"))))
                                                                                                                                                      []]])]],
                                                                                                                                  Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v16")))])
                                                                                                                              (Let
                                                                                                                                (some
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v9")))
                                                                                                                                (App
                                                                                                                                  Opapp
                                                                                                                                  [App
                                                                                                                                      Opapp
                                                                                                                                      [Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "sptree_map"))),
                                                                                                                                        App
                                                                                                                                          Opapp
                                                                                                                                          [Ident
                                                                                                                                              («namespace».Long
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "List"))
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "filter")))),
                                                                                                                                            Fun
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v7"))
                                                                                                                                              (App
                                                                                                                                                (Arith
                                                                                                                                                  ast.Not
                                                                                                                                                  BoolT)
                                                                                                                                                [App
                                                                                                                                                    Equality
                                                                                                                                                    [App
                                                                                                                                                        Opapp
                                                                                                                                                        [App
                                                                                                                                                            Opapp
                                                                                                                                                            [Ident
                                                                                                                                                                («namespace».Short
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "sptree_lookup"))),
                                                                                                                                                              Ident
                                                                                                                                                                («namespace».Short
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "v7")))],
                                                                                                                                                          Ident
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "v11")))],
                                                                                                                                                      Con
                                                                                                                                                        (some
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "None"))))
                                                                                                                                                        []]])]],
                                                                                                                                    Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v17")))])
                                                                                                                                (Let
                                                                                                                                  (some
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v8")))
                                                                                                                                  (App
                                                                                                                                    Opapp
                                                                                                                                    [App
                                                                                                                                        Opapp
                                                                                                                                        [App
                                                                                                                                            Opapp
                                                                                                                                            [Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "st_ex_foldl"))),
                                                                                                                                              App
                                                                                                                                                Opapp
                                                                                                                                                [App
                                                                                                                                                    Opapp
                                                                                                                                                    [Ident
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "linear_reg_alloc_step_pass2"))),
                                                                                                                                                      Ident
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "v10")))],
                                                                                                                                                  Ident
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "v9")))]],
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v12")))],
                                                                                                                                      Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "v13")))])
                                                                                                                                  (App
                                                                                                                                    Opapp
                                                                                                                                    [Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "apply_reg_exchange"))),
                                                                                                                                      Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "v21")))])))))))))))))))))))))))))))
                                                                              (Letrec
                                                                                [(implode (lit "extract_coloration"),
                                                                                    implode (lit "v5"),
                                                                                    Fun (implode (lit "v6"))
                                                                                      (Fun (implode (lit "v4"))
                                                                                        (Mat
                                                                                          (Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v6"))))
                                                                                          [(Pcon
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                (MAP Pvar []),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v4")))),
                                                                                            (Pcon
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                (MAP Pvar
                                                                                                  [implode (lit "v3"),
                                                                                                    implode
                                                                                                      (lit "v2")]),
                                                                                              Let
                                                                                                (some
                                                                                                  (implode (lit "v1")))
                                                                                                (App Asub
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "colors"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v3")))])
                                                                                                (App Opapp
                                                                                                  [App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "extract_coloration"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v5")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v2")))],
                                                                                                    App Opapp
                                                                                                      [App Opapp
                                                                                                          [App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "sptree_insert_1"))),
                                                                                                                App
                                                                                                                  Opapp
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "misc_the"))),
                                                                                                                        Lit
                                                                                                                          (IntLit
                                                                                                                            (int_of_num
                                                                                                                              0))],
                                                                                                                    App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "sptree_lookup"))),
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v3")))],
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v5")))]]],
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v1")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v4")))]]))])))]
                                                                                (Letrec
                                                                                  [(implode
                                                                                        (lit
                                                                                          "numset_list_add_if_lt_monad"),
                                                                                      implode (lit "v6"),
                                                                                      Fun (implode (lit "v7"))
                                                                                        (Mat
                                                                                          (Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v6"))))
                                                                                          [(Pcon
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                (MAP Pvar []),
                                                                                              Con none []),
                                                                                            (Pcon
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                (MAP Pvar
                                                                                                  [implode (lit "v5"),
                                                                                                    implode
                                                                                                      (lit "v4")]),
                                                                                              Let
                                                                                                (some
                                                                                                  (implode (lit "v3")))
                                                                                                (App Asub
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "int_beg"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v5")))])
                                                                                                (If
                                                                                                  (App
                                                                                                    (Test (Compare Lt)
                                                                                                      IntT)
                                                                                                    [Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            0)),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v3")))])
                                                                                                  (Let
                                                                                                    (some
                                                                                                      (implode
                                                                                                        (lit "v1")))
                                                                                                    (App Aupdate
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "int_beg"))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v5"))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v7")))])
                                                                                                    (App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "numset_list_add_if_lt_monad"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v4")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v7")))]))
                                                                                                  (If
                                                                                                    (App
                                                                                                      (Test
                                                                                                        (Compare Leq)
                                                                                                        IntT)
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v7"))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v3")))])
                                                                                                    (Let
                                                                                                      (some
                                                                                                        (implode
                                                                                                          (lit "v2")))
                                                                                                      (App Aupdate
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "int_beg"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v5"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v7")))])
                                                                                                      (App Opapp
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "numset_list_add_if_lt_monad"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v4")))],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v7")))]))
                                                                                                    (App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "numset_list_add_if_lt_monad"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v4")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v7")))]))))]))]
                                                                                  (Letrec
                                                                                    [(implode
                                                                                          (lit
                                                                                            "numset_list_add_if_gt_monad"),
                                                                                        implode (lit "v6"),
                                                                                        Fun (implode (lit "v7"))
                                                                                          (Mat
                                                                                            (Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v6"))))
                                                                                            [(Pcon
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "[]"))))
                                                                                                  (MAP Pvar []),
                                                                                                Con none []),
                                                                                              (Pcon
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  (MAP Pvar
                                                                                                    [implode (lit "v5"),
                                                                                                      implode
                                                                                                        (lit "v4")]),
                                                                                                Let
                                                                                                  (some
                                                                                                    (implode
                                                                                                      (lit "v3")))
                                                                                                  (App Asub
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "int_end"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v5")))])
                                                                                                  (If
                                                                                                    (App
                                                                                                      (Test (Compare Lt)
                                                                                                        IntT)
                                                                                                      [Lit
                                                                                                          (IntLit
                                                                                                            (int_of_num
                                                                                                              0)),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v3")))])
                                                                                                    (Let
                                                                                                      (some
                                                                                                        (implode
                                                                                                          (lit "v1")))
                                                                                                      (App Aupdate
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "int_end"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v5"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v7")))])
                                                                                                      (App Opapp
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "numset_list_add_if_gt_monad"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v4")))],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v7")))]))
                                                                                                    (If
                                                                                                      (App
                                                                                                        (Test
                                                                                                          (Compare Leq)
                                                                                                          IntT)
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v3"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v7")))])
                                                                                                      (Let
                                                                                                        (some
                                                                                                          (implode
                                                                                                            (lit "v2")))
                                                                                                        (App Aupdate
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "int_end"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v5"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v7")))])
                                                                                                        (App Opapp
                                                                                                          [App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "numset_list_add_if_gt_monad"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v4")))],
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v7")))]))
                                                                                                      (App Opapp
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "numset_list_add_if_gt_monad"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v4")))],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v7")))]))))]))]
                                                                                    (Letrec
                                                                                      [(implode
                                                                                            (lit
                                                                                              "get_intervals_ct_monad_aux"),
                                                                                          implode (lit "v24"),
                                                                                          Fun (implode (lit "v26"))
                                                                                            (Fun (implode (lit "v25"))
                                                                                              (Mat
                                                                                                (Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v24"))))
                                                                                                [(Pcon
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Delta"))))
                                                                                                      (MAP Pvar
                                                                                                        [implode
                                                                                                            (lit "v5"),
                                                                                                          implode
                                                                                                            (lit
                                                                                                              "v4")]),
                                                                                                    Let
                                                                                                      (some
                                                                                                        (implode
                                                                                                          (lit "v3")))
                                                                                                      (App Opapp
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "numset_list_add_if_lt_monad"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v5")))],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v26")))])
                                                                                                      (Let
                                                                                                        (some
                                                                                                          (implode
                                                                                                            (lit "v2")))
                                                                                                        (App Opapp
                                                                                                          [App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "numset_list_add_if_gt_monad"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v5")))],
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v26")))])
                                                                                                        (Let
                                                                                                          (some
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v1")))
                                                                                                          (App Opapp
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "numset_list_add_if_gt_monad"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v4")))],
                                                                                                              App
                                                                                                                (Arith
                                                                                                                  ast.Sub
                                                                                                                  IntT)
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v26"))),
                                                                                                                  Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        1))]])
                                                                                                          (Con none
                                                                                                            [App
                                                                                                                (Arith
                                                                                                                  ast.Sub
                                                                                                                  IntT)
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v26"))),
                                                                                                                  Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        2))],
                                                                                                              App Opapp
                                                                                                                [App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "numset_list_insert"))),
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v4")))],
                                                                                                                  App
                                                                                                                    Opapp
                                                                                                                    [App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "numset_list_delete"))),
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v5")))],
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v25")))]]])))),
                                                                                                  (Pcon
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Set"))))
                                                                                                      (MAP Pvar
                                                                                                        [implode
                                                                                                            (lit
                                                                                                              "v7")]),
                                                                                                    Let
                                                                                                      (some
                                                                                                        (implode
                                                                                                          (lit "v6")))
                                                                                                      (App Opapp
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "numset_list_add_if_gt_monad"))),
                                                                                                              App Opapp
                                                                                                                [App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Long
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "List"))
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "map")))),
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "fst")))],
                                                                                                                  App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "toalist"))),
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v7")))]]],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v26")))])
                                                                                                      (Con none
                                                                                                        [App
                                                                                                            (Arith
                                                                                                              ast.Sub
                                                                                                              IntT)
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v26"))),
                                                                                                              Lit
                                                                                                                (IntLit
                                                                                                                  (int_of_num
                                                                                                                    1))],
                                                                                                          App Opapp
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "union_1"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v7")))],
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v25")))]])),
                                                                                                  (Pcon
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Branch"))))
                                                                                                      (MAP Pvar
                                                                                                        [implode
                                                                                                            (lit "v18"),
                                                                                                          implode
                                                                                                            (lit "v17"),
                                                                                                          implode
                                                                                                            (lit
                                                                                                              "v16")]),
                                                                                                    Let
                                                                                                      (some
                                                                                                        (implode
                                                                                                          (lit "v15")))
                                                                                                      (App Opapp
                                                                                                        [App Opapp
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "get_intervals_ct_monad_aux"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v16")))],
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v26")))],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v25")))])
                                                                                                      (Mat
                                                                                                        (Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v15"))))
                                                                                                        [(Pcon none
                                                                                                              [Pvar
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v14")),
                                                                                                                Pvar
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v13"))],
                                                                                                            Let
                                                                                                              (some
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v12")))
                                                                                                              (App Opapp
                                                                                                                [App
                                                                                                                    Opapp
                                                                                                                    [App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "get_intervals_ct_monad_aux"))),
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v17")))],
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v14")))],
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v25")))])
                                                                                                              (Mat
                                                                                                                (Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v12"))))
                                                                                                                [(Pcon
                                                                                                                      none
                                                                                                                      [Pvar
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v11")),
                                                                                                                        Pvar
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v10"))],
                                                                                                                    Mat
                                                                                                                      (Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v18"))))
                                                                                                                      [(Pcon
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "None"))))
                                                                                                                            (MAP
                                                                                                                              Pvar
                                                                                                                              []),
                                                                                                                          Con
                                                                                                                            none
                                                                                                                            [Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v11"))),
                                                                                                                              App
                                                                                                                                Opapp
                                                                                                                                [App
                                                                                                                                    Opapp
                                                                                                                                    [Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "union_1"))),
                                                                                                                                      Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "v10")))],
                                                                                                                                  Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v13")))]]),
                                                                                                                        (Pcon
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Some"))))
                                                                                                                            (MAP
                                                                                                                              Pvar
                                                                                                                              [implode
                                                                                                                                  (lit
                                                                                                                                    "v9")]),
                                                                                                                          Let
                                                                                                                            (some
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v8")))
                                                                                                                            (App
                                                                                                                              Opapp
                                                                                                                              [App
                                                                                                                                  Opapp
                                                                                                                                  [Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "numset_list_add_if_gt_monad"))),
                                                                                                                                    App
                                                                                                                                      Opapp
                                                                                                                                      [App
                                                                                                                                          Opapp
                                                                                                                                          [Ident
                                                                                                                                              («namespace».Long
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "List"))
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "map")))),
                                                                                                                                            Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "fst")))],
                                                                                                                                        App
                                                                                                                                          Opapp
                                                                                                                                          [Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "toalist"))),
                                                                                                                                            Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "v9")))]]],
                                                                                                                                Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v11")))])
                                                                                                                            (Con
                                                                                                                              none
                                                                                                                              [App
                                                                                                                                  (Arith
                                                                                                                                    ast.Sub
                                                                                                                                    IntT)
                                                                                                                                  [Ident
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "v11"))),
                                                                                                                                    Lit
                                                                                                                                      (IntLit
                                                                                                                                        (int_of_num
                                                                                                                                          1))],
                                                                                                                                App
                                                                                                                                  Opapp
                                                                                                                                  [App
                                                                                                                                      Opapp
                                                                                                                                      [Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "union_1"))),
                                                                                                                                        Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "v9")))],
                                                                                                                                    App
                                                                                                                                      Opapp
                                                                                                                                      [App
                                                                                                                                          Opapp
                                                                                                                                          [Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "union_1"))),
                                                                                                                                            Ident
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "v10")))],
                                                                                                                                        Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "v13")))]]]))])]))])),
                                                                                                  (Pcon
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Seq"))))
                                                                                                      (MAP Pvar
                                                                                                        [implode
                                                                                                            (lit "v23"),
                                                                                                          implode
                                                                                                            (lit
                                                                                                              "v22")]),
                                                                                                    Let
                                                                                                      (some
                                                                                                        (implode
                                                                                                          (lit "v21")))
                                                                                                      (App Opapp
                                                                                                        [App Opapp
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "get_intervals_ct_monad_aux"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v22")))],
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v26")))],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v25")))])
                                                                                                      (Mat
                                                                                                        (Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v21"))))
                                                                                                        [(Pcon none
                                                                                                              [Pvar
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v20")),
                                                                                                                Pvar
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v19"))],
                                                                                                            App Opapp
                                                                                                              [App Opapp
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "get_intervals_ct_monad_aux"))),
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v23")))],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v20")))],
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v19")))])]))])))]
                                                                                      (Let
                                                                                        (some
                                                                                          (implode
                                                                                            (lit
                                                                                              "get_intervals_ct_monad")))
                                                                                        (Fun (implode (lit "v6"))
                                                                                          (Let
                                                                                            (some (implode (lit "v5")))
                                                                                            (App Opapp
                                                                                              [App Opapp
                                                                                                  [App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "get_intervals_ct_monad_aux"))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v6")))],
                                                                                                    Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num
                                                                                                          0))],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Ln"))))
                                                                                                  []])
                                                                                            (Mat
                                                                                              (Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v5"))))
                                                                                              [(Pcon none
                                                                                                    [Pvar
                                                                                                        (implode
                                                                                                          (lit "v4")),
                                                                                                      Pvar
                                                                                                        (implode
                                                                                                          (lit "v3"))],
                                                                                                  Let
                                                                                                    (some
                                                                                                      (implode
                                                                                                        (lit "v2")))
                                                                                                    (App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "numset_list_add_if_lt_monad"))),
                                                                                                            App Opapp
                                                                                                              [App Opapp
                                                                                                                  [Ident
                                                                                                                      («namespace».Long
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "List"))
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "map")))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "fst")))],
                                                                                                                App
                                                                                                                  Opapp
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "toalist"))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v3")))]]],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v4")))])
                                                                                                    (Let
                                                                                                      (some
                                                                                                        (implode
                                                                                                          (lit "v1")))
                                                                                                      (App Opapp
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "numset_list_add_if_gt_monad"))),
                                                                                                              App Opapp
                                                                                                                [App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Long
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "List"))
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "map")))),
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "fst")))],
                                                                                                                  App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "toalist"))),
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v3")))]]],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v4")))])
                                                                                                      (App
                                                                                                        (Arith ast.Sub
                                                                                                          IntT)
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v4"))),
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                1))])))])))
                                                                                        (Let
                                                                                          (some
                                                                                            (implode
                                                                                              (lit
                                                                                                "linear_reg_alloc_and_extract_coloration")))
                                                                                          (Fun (implode (lit "v3"))
                                                                                            (Fun (implode (lit "v6"))
                                                                                              (Fun (implode (lit "v4"))
                                                                                                (Fun
                                                                                                  (implode (lit "v7"))
                                                                                                  (Fun
                                                                                                    (implode (lit "v9"))
                                                                                                    (Fun
                                                                                                      (implode
                                                                                                        (lit "v5"))
                                                                                                      (Fun
                                                                                                        (implode
                                                                                                          (lit "v8"))
                                                                                                        (Let
                                                                                                          (some
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v2")))
                                                                                                          (App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "get_intervals_ct_monad"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v3")))])
                                                                                                          (Let
                                                                                                            (some
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v1")))
                                                                                                            (App Opapp
                                                                                                              [App Opapp
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "linear_reg_alloc_intervals"))),
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v6")))],
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v4")))],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v7")))],
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v9")))])
                                                                                                            (App Opapp
                                                                                                              [App Opapp
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "extract_coloration"))),
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v5")))],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v9")))],
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Ln"))))
                                                                                                                  []]))))))))))
                                                                                          (handle_all
                                                                                            (Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "M_success"))))
                                                                                              [App Opapp
                                                                                                  [App Opapp
                                                                                                      [App Opapp
                                                                                                          [App Opapp
                                                                                                              [App Opapp
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [App
                                                                                                                          Opapp
                                                                                                                          [Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "linear_reg_alloc_and_extract_coloration"))),
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v7_ct_")))],
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v6_k_")))],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v5_forced_")))],
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v4_moves_")))],
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v3_reglist_unsorted_")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v2_invbij_")))],
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v1_nmax_")))]])
                                                                                            (implode
                                                                                              (lit
                                                                                                "M_failure"))))))))))))))))))))))))))))))))))))))))))))))

/- HOL4: reg_allocProg_env_137 =
  write «run_linear_reg_alloc_intervals» run_linear_reg_alloc_intervals_v reg_allocProg_env_136 -/
def reg_allocProg_env_137 : sem_env v :=
  write (implode (lit "run_linear_reg_alloc_intervals")) run_linear_reg_alloc_intervals_v reg_allocProg_env_136

/- HOL4: reg_allocProg_env_138 =
  write_cons «Seq_1» (2,TypeStamp «Seq_1» 144 3)
    (write_cons «Branch_1» (2,TypeStamp «Branch_1» 144 2)
       (write_cons «Reads» (1,TypeStamp «Reads» 144 1)
          (write_cons «Writes» (1,TypeStamp «Writes» 144 0) reg_allocProg_env_137))) -/
def reg_allocProg_env_138 : sem_env v :=
  write_cons (implode (lit "Seq_1")) (2, TypeStamp (implode (lit "Seq_1")) 144 3)
    (write_cons (implode (lit "Branch_1")) (2, TypeStamp (implode (lit "Branch_1")) 144 2)
      (write_cons (implode (lit "Reads")) (1, TypeStamp (implode (lit "Reads")) 144 1)
        (write_cons (implode (lit "Writes")) (1, TypeStamp (implode (lit "Writes")) 144 0) reg_allocProg_env_137)))

/- HOL4: get_live_tree_v =
  Recclosure (merge_env reg_allocProg_env_138 init_env)
    [(«get_live_tree»,«v16»,
      Mat (Var (Short «v16»))
        [(Pcon (SOME (Short «Delta»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «Seq_1»))
            [Con (SOME (Short «Reads»)) [Var (Short «v1»)]; Con (SOME (Short «Writes»)) [Var (Short «v2»)]]);
         (Pcon (SOME (Short «Set»)) [Pvar «v4»],
          Let (SOME «v3»)
            (App Opapp
               [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                App Opapp [Var (Short «toalist»); Var (Short «v4»)]]) (Con (SOME (Short «Reads»)) [Var (Short «v3»)]));
         (Pcon (SOME (Short «Branch»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
          Let (SOME «v8») (App Opapp [Var (Short «get_live_tree»); Var (Short «v10»)])
            (Let (SOME «v7») (App Opapp [Var (Short «get_live_tree»); Var (Short «v9»)])
               (Mat (Var (Short «v11»))
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Branch_1»)) [Var (Short «v8»); Var (Short «v7»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                    Let (SOME «v5»)
                      (App Opapp
                         [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                          App Opapp [Var (Short «toalist»); Var (Short «v6»)]])
                      (Con (SOME (Short «Seq_1»))
                         [Con (SOME (Short «Reads»)) [Var (Short «v5»)];
                          Con (SOME (Short «Branch_1»)) [Var (Short «v8»); Var (Short «v7»)]]))])));
         (Pcon (SOME (Short «Seq»)) [Pvar «v15»; Pvar «v14»],
          Let (SOME «v13») (App Opapp [Var (Short «get_live_tree»); Var (Short «v14»)])
            (Let (SOME «v12») (App Opapp [Var (Short «get_live_tree»); Var (Short «v15»)])
               (Con (SOME (Short «Seq_1»)) [Var (Short «v12»); Var (Short «v13»)])))])] «get_live_tree» -/
def get_live_tree_v : v :=
  Recclosure (merge_env reg_allocProg_env_138 init_env)
    [(implode (lit "get_live_tree"), implode (lit "v16"),
        Mat (Ident («namespace».Short (implode (lit "v16"))))
          [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Seq_1"))))
                [Con (some («namespace».Short (implode (lit "Reads"))))
                    [Ident («namespace».Short (implode (lit "v1")))],
                  Con (some («namespace».Short (implode (lit "Writes"))))
                    [Ident («namespace».Short (implode (lit "v2")))]]),
            (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v4"))],
              Let (some (implode (lit "v3")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                        Ident («namespace».Short (implode (lit "fst")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "toalist"))),
                        Ident («namespace».Short (implode (lit "v4")))]])
                (Con (some («namespace».Short (implode (lit "Reads"))))
                  [Ident («namespace».Short (implode (lit "v3")))])),
            (Pcon (some («namespace».Short (implode (lit "Branch"))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
              Let (some (implode (lit "v8")))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "get_live_tree"))),
                    Ident («namespace».Short (implode (lit "v10")))])
                (Let (some (implode (lit "v7")))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "get_live_tree"))),
                      Ident («namespace».Short (implode (lit "v9")))])
                  (Mat (Ident («namespace».Short (implode (lit "v11"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "Branch_1"))))
                          [Ident («namespace».Short (implode (lit "v8"))),
                            Ident («namespace».Short (implode (lit "v7")))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
                        Let (some (implode (lit "v5")))
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  Ident («namespace».Short (implode (lit "fst")))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "toalist"))),
                                  Ident («namespace».Short (implode (lit "v6")))]])
                          (Con (some («namespace».Short (implode (lit "Seq_1"))))
                            [Con (some («namespace».Short (implode (lit "Reads"))))
                                [Ident («namespace».Short (implode (lit "v5")))],
                              Con (some («namespace».Short (implode (lit "Branch_1"))))
                                [Ident («namespace».Short (implode (lit "v8"))),
                                  Ident («namespace».Short (implode (lit "v7")))]]))]))),
            (Pcon (some («namespace».Short (implode (lit "Seq"))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
              Let (some (implode (lit "v13")))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "get_live_tree"))),
                    Ident («namespace».Short (implode (lit "v14")))])
                (Let (some (implode (lit "v12")))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "get_live_tree"))),
                      Ident («namespace».Short (implode (lit "v15")))])
                  (Con (some («namespace».Short (implode (lit "Seq_1"))))
                    [Ident («namespace».Short (implode (lit "v12"))),
                      Ident («namespace».Short (implode (lit "v13")))])))])]
    (implode (lit "get_live_tree"))

/- HOL4: reg_allocProg_env_139 = write «get_live_tree» get_live_tree_v reg_allocProg_env_138 -/
def reg_allocProg_env_139 : sem_env v :=
  write (implode (lit "get_live_tree")) get_live_tree_v reg_allocProg_env_138

/- HOL4: get_live_backward_v =
  Recclosure (merge_env reg_allocProg_env_139 init_env)
    [(«get_live_backward»,«v10»,
      Fun «v9»
        (Mat (Var (Short «v10»))
           [(Pcon (SOME (Short «Writes»)) [Pvar «v1»],
             App Opapp [App Opapp [Var (Short «numset_list_delete»); Var (Short «v1»)]; Var (Short «v9»)]);
            (Pcon (SOME (Short «Reads»)) [Pvar «v2»],
             App Opapp [App Opapp [Var (Short «numset_list_insert»); Var (Short «v2»)]; Var (Short «v9»)]);
            (Pcon (SOME (Short «Branch_1»)) [Pvar «v6»; Pvar «v5»],
             Let (SOME «v4»)
               (App Opapp [App Opapp [Var (Short «get_live_backward»); Var (Short «v6»)]; Var (Short «v9»)])
               (Let (SOME «v3»)
                  (App Opapp [App Opapp [Var (Short «get_live_backward»); Var (Short «v5»)]; Var (Short «v9»)])
                  (App Opapp
                     [App Opapp
                        [Var (Short «numset_list_insert»);
                         App Opapp
                           [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                            App Opapp
                              [Var (Short «toalist»);
                               App Opapp
                                 [App Opapp [Var (Short «sptree_difference»); Var (Short «v3»)]; Var (Short «v4»)]]]];
                      Var (Short «v4»)])));
            (Pcon (SOME (Short «Seq_1»)) [Pvar «v8»; Pvar «v7»],
             App Opapp
               [App Opapp [Var (Short «get_live_backward»); Var (Short «v8»)];
                App Opapp [App Opapp [Var (Short «get_live_backward»); Var (Short «v7»)]; Var (Short «v9»)]])]))]
    «get_live_backward» -/
def get_live_backward_v : v :=
  Recclosure (merge_env reg_allocProg_env_139 init_env)
    [(implode (lit "get_live_backward"), implode (lit "v10"),
        Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v10"))))
            [(Pcon (some («namespace».Short (implode (lit "Writes")))) [Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "numset_list_delete"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Ident («namespace».Short (implode (lit "v9")))]),
              (Pcon (some («namespace».Short (implode (lit "Reads")))) [Pvar (implode (lit "v2"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "numset_list_insert"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v9")))]),
              (Pcon (some («namespace».Short (implode (lit "Branch_1"))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Let (some (implode (lit "v4")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "get_live_backward"))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      Ident («namespace».Short (implode (lit "v9")))])
                  (Let (some (implode (lit "v3")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "get_live_backward"))),
                            Ident («namespace».Short (implode (lit "v5")))],
                        Ident («namespace».Short (implode (lit "v9")))])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "numset_list_insert"))),
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    Ident («namespace».Short (implode (lit "fst")))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "toalist"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "sptree_difference"))),
                                            Ident («namespace».Short (implode (lit "v3")))],
                                        Ident («namespace».Short (implode (lit "v4")))]]]],
                        Ident («namespace».Short (implode (lit "v4")))]))),
              (Pcon (some («namespace».Short (implode (lit "Seq_1"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "get_live_backward"))),
                        Ident («namespace».Short (implode (lit "v8")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "get_live_backward"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v9")))]])]))]
    (implode (lit "get_live_backward"))

/- HOL4: reg_allocProg_env_140 = write «get_live_backward» get_live_backward_v reg_allocProg_env_139 -/
def reg_allocProg_env_140 : sem_env v :=
  write (implode (lit "get_live_backward")) get_live_backward_v reg_allocProg_env_139

/- HOL4: fix_domination_v =
  Closure (merge_env reg_allocProg_env_140 init_env) «v2»
    (Let (SOME «v1»)
       (App Opapp [App Opapp [Var (Short «get_live_backward»); Var (Short «v2»)]; Con (SOME (Short «Ln»)) []])
       (If (App Equality [Var (Short «v1»); Con (SOME (Short «Ln»)) []]) (Var (Short «v2»))
          (Con (SOME (Short «Seq_1»))
             [Con (SOME (Short «Writes»))
                [App Opapp
                   [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                    App Opapp [Var (Short «toalist»); Var (Short «v1»)]]]; Var (Short «v2»)]))) -/
def fix_domination_v : v :=
  Closure (merge_env reg_allocProg_env_140 init_env) (implode (lit "v2"))
    (Let (some (implode (lit "v1")))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "get_live_backward"))),
              Ident («namespace».Short (implode (lit "v2")))],
          Con (some («namespace».Short (implode (lit "Ln")))) []])
      (If
        (App Equality
          [Ident («namespace».Short (implode (lit "v1"))), Con (some («namespace».Short (implode (lit "Ln")))) []])
        (Ident («namespace».Short (implode (lit "v2"))))
        (Con (some («namespace».Short (implode (lit "Seq_1"))))
          [Con (some («namespace».Short (implode (lit "Writes"))))
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                        Ident («namespace».Short (implode (lit "fst")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "toalist"))),
                        Ident («namespace».Short (implode (lit "v1")))]]],
            Ident («namespace».Short (implode (lit "v2")))])))

/- HOL4: reg_allocProg_env_141 = write «fix_domination» fix_domination_v reg_allocProg_env_140 -/
def reg_allocProg_env_141 : sem_env v :=
  write (implode (lit "fix_domination")) fix_domination_v reg_allocProg_env_140

/- HOL4: numset_list_add_if_v =
  Recclosure (merge_env reg_allocProg_env_141 init_env)
    [(«numset_list_add_if»,«v5»,
      Fun «v7»
        (Fun «v6»
           (Fun «v4»
              (Mat (Var (Short «v5»))
                 [(Pcon (SOME (Short «[]»)) [],Var (Short «v6»));
                  (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
                   Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v3»)]; Var (Short «v6»)])
                     [(Pcon (SOME (Short «None»)) [],
                       App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «numset_list_add_if»); Var (Short «v2»)]; Var (Short «v7»)];
                             App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v3»)]; Var (Short «v7»)];
                                Var (Short «v6»)]]; Var (Short «v4»)]);
                      (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                       If (App Opapp [App Opapp [Var (Short «v4»); Var (Short «v7»)]; Var (Short «v1»)])
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «numset_list_add_if»); Var (Short «v2»)]; Var (Short «v7»)];
                                App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v3»)]; Var (Short «v7»)];
                                   Var (Short «v6»)]]; Var (Short «v4»)])
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «numset_list_add_if»); Var (Short «v2»)]; Var (Short «v7»)];
                                Var (Short «v6»)]; Var (Short «v4»)]))])]))))] «numset_list_add_if» -/
def numset_list_add_if_v : v :=
  Recclosure (merge_env reg_allocProg_env_141 init_env)
    [(implode (lit "numset_list_add_if"), implode (lit "v5"),
        Fun (implode (lit "v7"))
          (Fun (implode (lit "v6"))
            (Fun (implode (lit "v4"))
              (Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Ident («namespace».Short (implode (lit "v6")))),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Ident («namespace».Short (implode (lit "v6")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "numset_list_add_if"))),
                                          Ident («namespace».Short (implode (lit "v2")))],
                                      Ident («namespace».Short (implode (lit "v7")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                              Ident («namespace».Short (implode (lit "v3")))],
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Ident («namespace».Short (implode (lit "v6")))]],
                              Ident («namespace».Short (implode (lit "v4")))]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "v4"))),
                                    Ident («namespace».Short (implode (lit "v7")))],
                                Ident («namespace».Short (implode (lit "v1")))])
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "numset_list_add_if"))),
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                Ident («namespace».Short (implode (lit "v3")))],
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Ident («namespace».Short (implode (lit "v6")))]],
                                Ident («namespace».Short (implode (lit "v4")))])
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "numset_list_add_if"))),
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v4")))]))])]))))]
    (implode (lit "numset_list_add_if"))

/- HOL4: reg_allocProg_env_142 = write «numset_list_add_if» numset_list_add_if_v reg_allocProg_env_141 -/
def reg_allocProg_env_142 : sem_env v :=
  write (implode (lit "numset_list_add_if")) numset_list_add_if_v reg_allocProg_env_141

/- HOL4: numset_list_add_if_lt_v =
  Closure (merge_env reg_allocProg_env_142 init_env) «v3»
    (Fun «v5»
       (Fun «v4»
          (App Opapp
             [App Opapp
                [App Opapp [App Opapp [Var (Short «numset_list_add_if»); Var (Short «v3»)]; Var (Short «v5»)];
                 Var (Short «v4»)];
              Fun «v2» (Fun «v1» (App (Test (Compare Leq) IntT) [Var (Short «v2»); Var (Short «v1»)]))]))) -/
def numset_list_add_if_lt_v : v :=
  Closure (merge_env reg_allocProg_env_142 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v4"))
        (App Opapp
          [App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "numset_list_add_if"))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4")))],
            Fun (implode (lit "v2"))
              (Fun (implode (lit "v1"))
                (App (Test (Compare Leq) IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]))])))

/- HOL4: reg_allocProg_env_143 = write «numset_list_add_if_lt» numset_list_add_if_lt_v reg_allocProg_env_142 -/
def reg_allocProg_env_143 : sem_env v :=
  write (implode (lit "numset_list_add_if_lt")) numset_list_add_if_lt_v reg_allocProg_env_142

/- HOL4: numset_list_add_if_gt_v =
  Closure (merge_env reg_allocProg_env_143 init_env) «v3»
    (Fun «v5»
       (Fun «v4»
          (App Opapp
             [App Opapp
                [App Opapp [App Opapp [Var (Short «numset_list_add_if»); Var (Short «v3»)]; Var (Short «v5»)];
                 Var (Short «v4»)];
              Fun «v2» (Fun «v1» (App (Test (Compare Leq) IntT) [Var (Short «v1»); Var (Short «v2»)]))]))) -/
def numset_list_add_if_gt_v : v :=
  Closure (merge_env reg_allocProg_env_143 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v4"))
        (App Opapp
          [App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "numset_list_add_if"))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4")))],
            Fun (implode (lit "v2"))
              (Fun (implode (lit "v1"))
                (App (Test (Compare Leq) IntT)
                  [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))]))])))

/- HOL4: reg_allocProg_env_144 = write «numset_list_add_if_gt» numset_list_add_if_gt_v reg_allocProg_env_143 -/
def reg_allocProg_env_144 : sem_env v :=
  write (implode (lit "numset_list_add_if_gt")) numset_list_add_if_gt_v reg_allocProg_env_143

/- HOL4: get_intervals_v =
  Recclosure (merge_env reg_allocProg_env_144 init_env)
    [(«get_intervals»,«v19»,
      Fun «v20»
        (Fun «v17»
           (Fun «v18»
              (Mat (Var (Short «v19»))
                 [(Pcon (SOME (Short «Writes»)) [Pvar «v1»],
                   Con NONE
                     [App (Arith Sub IntT) [Var (Short «v20»); Lit (IntLit 1)];
                      Con NONE
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «numset_list_add_if_lt»); Var (Short «v1»)]; Var (Short «v20»)];
                            Var (Short «v17»)];
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «numset_list_add_if_gt»); Var (Short «v1»)]; Var (Short «v20»)];
                            Var (Short «v18»)]]]);
                  (Pcon (SOME (Short «Reads»)) [Pvar «v2»],
                   Con NONE
                     [App (Arith Sub IntT) [Var (Short «v20»); Lit (IntLit 1)];
                      Con NONE
                        [Var (Short «v17»);
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «numset_list_add_if_gt»); Var (Short «v2»)]; Var (Short «v20»)];
                            Var (Short «v18»)]]]);
                  (Pcon (SOME (Short «Branch_1»)) [Pvar «v9»; Pvar «v8»],
                   Let (SOME «v7»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «get_intervals»); Var (Short «v8»)]; Var (Short «v20»)];
                            Var (Short «v17»)]; Var (Short «v18»)])
                     (Mat (Var (Short «v7»))
                        [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                          Mat (Var (Short «v5»))
                            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                              App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «get_intervals»); Var (Short «v9»)]; Var (Short «v6»)];
                                    Var (Short «v4»)]; Var (Short «v3»)])])]));
                  (Pcon (SOME (Short «Seq_1»)) [Pvar «v16»; Pvar «v15»],
                   Let (SOME «v14»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «get_intervals»); Var (Short «v15»)]; Var (Short «v20»)];
                            Var (Short «v17»)]; Var (Short «v18»)])
                     (Mat (Var (Short «v14»))
                        [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                          Mat (Var (Short «v12»))
                            [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                              App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «get_intervals»); Var (Short «v16»)]; Var (Short «v13»)];
                                    Var (Short «v11»)]; Var (Short «v10»)])])]))]))))] «get_intervals» -/
def get_intervals_v : v :=
  Recclosure (merge_env reg_allocProg_env_144 init_env)
    [(implode (lit "get_intervals"), implode (lit "v19"),
        Fun (implode (lit "v20"))
          (Fun (implode (lit "v17"))
            (Fun (implode (lit "v18"))
              (Mat (Ident («namespace».Short (implode (lit "v19"))))
                [(Pcon (some («namespace».Short (implode (lit "Writes")))) [Pvar (implode (lit "v1"))],
                    Con none
                      [App (Arith ast.Sub IntT)
                          [Ident («namespace».Short (implode (lit "v20"))), Lit (IntLit (int_of_num 1))],
                        Con none
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "numset_list_add_if_lt"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Ident («namespace».Short (implode (lit "v20")))],
                                Ident («namespace».Short (implode (lit "v17")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "numset_list_add_if_gt"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Ident («namespace».Short (implode (lit "v20")))],
                                Ident («namespace».Short (implode (lit "v18")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Reads")))) [Pvar (implode (lit "v2"))],
                    Con none
                      [App (Arith ast.Sub IntT)
                          [Ident («namespace».Short (implode (lit "v20"))), Lit (IntLit (int_of_num 1))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v17"))),
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "numset_list_add_if_gt"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v20")))],
                                Ident («namespace».Short (implode (lit "v18")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Branch_1"))))
                      [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                    Let (some (implode (lit "v7")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "get_intervals"))),
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  Ident («namespace».Short (implode (lit "v20")))],
                              Ident («namespace».Short (implode (lit "v17")))],
                          Ident («namespace».Short (implode (lit "v18")))])
                      (Mat (Ident («namespace».Short (implode (lit "v7"))))
                        [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                            Mat (Ident («namespace».Short (implode (lit "v5"))))
                              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "get_intervals"))),
                                                  Ident («namespace».Short (implode (lit "v9")))],
                                              Ident («namespace».Short (implode (lit "v6")))],
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      Ident («namespace».Short (implode (lit "v3")))])])])),
                  (Pcon (some («namespace».Short (implode (lit "Seq_1"))))
                      [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                    Let (some (implode (lit "v14")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "get_intervals"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v20")))],
                              Ident («namespace».Short (implode (lit "v17")))],
                          Ident («namespace».Short (implode (lit "v18")))])
                      (Mat (Ident («namespace».Short (implode (lit "v14"))))
                        [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                            Mat (Ident («namespace».Short (implode (lit "v12"))))
                              [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "get_intervals"))),
                                                  Ident («namespace».Short (implode (lit "v16")))],
                                              Ident («namespace».Short (implode (lit "v13")))],
                                          Ident («namespace».Short (implode (lit "v11")))],
                                      Ident («namespace».Short (implode (lit "v10")))])])]))]))))]
    (implode (lit "get_intervals"))

/- HOL4: reg_allocProg_env_145 = write «get_intervals» get_intervals_v reg_allocProg_env_144 -/
def reg_allocProg_env_145 : sem_env v :=
  write (implode (lit "get_intervals")) get_intervals_v reg_allocProg_env_144

/- HOL4: find_bijection_clash_tree_v =
  Recclosure (merge_env reg_allocProg_env_145 init_env)
    [(«find_bijection_clash_tree»,«v20»,
      Fun «v19»
        (Mat (Var (Short «v19»))
           [(Pcon (SOME (Short «Delta»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp
                  [App Opapp [Var (Short «foldl_1»); Var (Short «find_bijection_step»)];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «foldl_1»); Var (Short «find_bijection_step»)]; Var (Short «v20»)];
                      Var (Short «v1»)]]; Var (Short «v2»)]);
            (Pcon (SOME (Short «Set»)) [Pvar «v6»],
             App Opapp
               [App Opapp
                  [App Opapp
                     [App Opapp
                        [Var (Short «foldi»);
                         Fun «v5»
                           (Fun «v4»
                              (Fun «v3»
                                 (App Opapp
                                    [App Opapp [Var (Short «find_bijection_step»); Var (Short «v3»)]; Var (Short «v5»)])))];
                      Lit (IntLit 0)]; Var (Short «v20»)]; Var (Short «v6»)]);
            (Pcon (SOME (Short «Branch»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
             Let (SOME «v12»)
               (App Opapp [App Opapp [Var (Short «find_bijection_clash_tree»); Var (Short «v20»)]; Var (Short «v14»)])
               (Let (SOME «v11»)
                  (App Opapp [App Opapp [Var (Short «find_bijection_clash_tree»); Var (Short «v12»)]; Var (Short «v13»)])
                  (Mat (Var (Short «v15»))
                     [(Pcon (SOME (Short «None»)) [],Var (Short «v11»));
                      (Pcon (SOME (Short «Some»)) [Pvar «v10»],
                       App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp
                                  [Var (Short «foldi»);
                                   Fun «v9»
                                     (Fun «v8»
                                        (Fun «v7»
                                           (App Opapp
                                              [App Opapp [Var (Short «find_bijection_step»); Var (Short «v7»)];
                                               Var (Short «v9»)])))]; Lit (IntLit 0)]; Var (Short «v11»)];
                          Var (Short «v10»)])])));
            (Pcon (SOME (Short «Seq»)) [Pvar «v18»; Pvar «v17»],
             Let (SOME «v16»)
               (App Opapp [App Opapp [Var (Short «find_bijection_clash_tree»); Var (Short «v20»)]; Var (Short «v18»)])
               (App Opapp [App Opapp [Var (Short «find_bijection_clash_tree»); Var (Short «v16»)]; Var (Short «v17»)]))]))]
    «find_bijection_clash_tree» -/
def find_bijection_clash_tree_v : v :=
  Recclosure (merge_env reg_allocProg_env_145 init_env)
    [(implode (lit "find_bijection_clash_tree"), implode (lit "v20"),
        Fun (implode (lit "v19"))
          (Mat (Ident («namespace».Short (implode (lit "v19"))))
            [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "foldl_1"))),
                            Ident («namespace».Short (implode (lit "find_bijection_step")))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "foldl_1"))),
                                    Ident («namespace».Short (implode (lit "find_bijection_step")))],
                                Ident («namespace».Short (implode (lit "v20")))],
                            Ident («namespace».Short (implode (lit "v1")))]],
                    Ident («namespace».Short (implode (lit "v2")))]),
              (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v6"))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "foldi"))),
                                Fun (implode (lit "v5"))
                                  (Fun (implode (lit "v4"))
                                    (Fun (implode (lit "v3"))
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "find_bijection_step"))),
                                              Ident («namespace».Short (implode (lit "v3")))],
                                          Ident («namespace».Short (implode (lit "v5")))])))],
                            Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v20")))],
                    Ident («namespace».Short (implode (lit "v6")))]),
              (Pcon (some («namespace».Short (implode (lit "Branch"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                Let (some (implode (lit "v12")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "find_bijection_clash_tree"))),
                          Ident («namespace».Short (implode (lit "v20")))],
                      Ident («namespace».Short (implode (lit "v14")))])
                  (Let (some (implode (lit "v11")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "find_bijection_clash_tree"))),
                            Ident («namespace».Short (implode (lit "v12")))],
                        Ident («namespace».Short (implode (lit "v13")))])
                    (Mat (Ident («namespace».Short (implode (lit "v15"))))
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Ident («namespace».Short (implode (lit "v11")))),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v10"))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "foldi"))),
                                          Fun (implode (lit "v9"))
                                            (Fun (implode (lit "v8"))
                                              (Fun (implode (lit "v7"))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "find_bijection_step"))),
                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                    Ident («namespace».Short (implode (lit "v9")))])))],
                                      Lit (IntLit (int_of_num 0))],
                                  Ident («namespace».Short (implode (lit "v11")))],
                              Ident («namespace».Short (implode (lit "v10")))])]))),
              (Pcon (some («namespace».Short (implode (lit "Seq"))))
                  [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                Let (some (implode (lit "v16")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "find_bijection_clash_tree"))),
                          Ident («namespace».Short (implode (lit "v20")))],
                      Ident («namespace».Short (implode (lit "v18")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "find_bijection_clash_tree"))),
                          Ident («namespace».Short (implode (lit "v16")))],
                      Ident («namespace».Short (implode (lit "v17")))]))]))]
    (implode (lit "find_bijection_clash_tree"))

/- HOL4: reg_allocProg_env_146 = write «find_bijection_clash_tree» find_bijection_clash_tree_v reg_allocProg_env_145 -/
def reg_allocProg_env_146 : sem_env v :=
  write (implode (lit "find_bijection_clash_tree")) find_bijection_clash_tree_v reg_allocProg_env_145

/- HOL4: apply_bij_on_clash_tree_v =
  Recclosure (merge_env reg_allocProg_env_146 init_env)
    [(«apply_bij_on_clash_tree»,«v18»,
      Fun «v17»
        (Mat (Var (Short «v18»))
           [(Pcon (SOME (Short «Delta»)) [Pvar «v4»; Pvar «v3»],
             Con (SOME (Short «Delta»))
               [App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v1»
                        (App Opapp
                           [App Opapp [Var (Short «misc_the»); Lit (IntLit 0)];
                            App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v1»)]; Var (Short «v17»)]])];
                   Var (Short «v4»)];
                App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v2»
                        (App Opapp
                           [App Opapp [Var (Short «misc_the»); Lit (IntLit 0)];
                            App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v2»)]; Var (Short «v17»)]])];
                   Var (Short «v3»)]]);
            (Pcon (SOME (Short «Set»)) [Pvar «v8»],
             Con (SOME (Short «Set»))
               [App Opapp
                  [App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «foldi»);
                            Fun «v7»
                              (Fun «v6»
                                 (Fun «v5»
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [Var (Short «sptree_insert_1»);
                                              App Opapp
                                                [App Opapp [Var (Short «misc_the»); Lit (IntLit 0)];
                                                 App Opapp
                                                   [App Opapp [Var (Short «sptree_lookup»); Var (Short «v7»)];
                                                    Var (Short «v17»)]]]; Con NONE []]; Var (Short «v5»)])))];
                         Lit (IntLit 0)]; Con (SOME (Short «Ln»)) []]; Var (Short «v8»)]]);
            (Pcon (SOME (Short «Branch»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
             Con (SOME (Short «Branch»))
               [App Opapp
                  [App Opapp
                     [Var (Long «Option» (Short «map»));
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «foldi»);
                               Fun «v11»
                                 (Fun «v10»
                                    (Fun «v9»
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [Var (Short «sptree_insert_1»);
                                                 App Opapp
                                                   [App Opapp [Var (Short «misc_the»); Lit (IntLit 0)];
                                                    App Opapp
                                                      [App Opapp [Var (Short «sptree_lookup»); Var (Short «v11»)];
                                                       Var (Short «v17»)]]]; Con NONE []]; Var (Short «v9»)])))];
                            Lit (IntLit 0)]; Con (SOME (Short «Ln»)) []]]; Var (Short «v14»)];
                App Opapp [App Opapp [Var (Short «apply_bij_on_clash_tree»); Var (Short «v13»)]; Var (Short «v17»)];
                App Opapp [App Opapp [Var (Short «apply_bij_on_clash_tree»); Var (Short «v12»)]; Var (Short «v17»)]]);
            (Pcon (SOME (Short «Seq»)) [Pvar «v16»; Pvar «v15»],
             Con (SOME (Short «Seq»))
               [App Opapp [App Opapp [Var (Short «apply_bij_on_clash_tree»); Var (Short «v16»)]; Var (Short «v17»)];
                App Opapp [App Opapp [Var (Short «apply_bij_on_clash_tree»); Var (Short «v15»)]; Var (Short «v17»)]])]))]
    «apply_bij_on_clash_tree» -/
def apply_bij_on_clash_tree_v : v :=
  Recclosure (merge_env reg_allocProg_env_146 init_env)
    [(implode (lit "apply_bij_on_clash_tree"), implode (lit "v18"),
        Fun (implode (lit "v17"))
          (Mat (Ident («namespace».Short (implode (lit "v18"))))
            [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Con (some («namespace».Short (implode (lit "Delta"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v1"))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "misc_the"))), Lit (IntLit (int_of_num 0))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "v17")))]])],
                        Ident («namespace».Short (implode (lit "v4")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v2"))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "misc_the"))), Lit (IntLit (int_of_num 0))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                          Ident («namespace».Short (implode (lit "v2")))],
                                      Ident («namespace».Short (implode (lit "v17")))]])],
                        Ident («namespace».Short (implode (lit "v3")))]]),
              (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v8"))],
                Con (some («namespace».Short (implode (lit "Set"))))
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "foldi"))),
                                    Fun (implode (lit "v7"))
                                      (Fun (implode (lit "v6"))
                                        (Fun (implode (lit "v5"))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "misc_the"))),
                                                              Lit (IntLit (int_of_num 0))],
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short (implode (lit "sptree_lookup"))),
                                                                  Ident («namespace».Short (implode (lit "v7")))],
                                                              Ident («namespace».Short (implode (lit "v17")))]]],
                                                  Con none []],
                                              Ident («namespace».Short (implode (lit "v5")))])))],
                                Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "Ln")))) []],
                        Ident («namespace».Short (implode (lit "v8")))]]),
              (Pcon (some («namespace».Short (implode (lit "Branch"))))
                  [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                Con (some («namespace».Short (implode (lit "Branch"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "map")))),
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "foldi"))),
                                        Fun (implode (lit "v11"))
                                          (Fun (implode (lit "v10"))
                                            (Fun (implode (lit "v9"))
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "misc_the"))),
                                                                  Lit (IntLit (int_of_num 0))],
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "sptree_lookup"))),
                                                                      Ident («namespace».Short (implode (lit "v11")))],
                                                                  Ident («namespace».Short (implode (lit "v17")))]]],
                                                      Con none []],
                                                  Ident («namespace».Short (implode (lit "v9")))])))],
                                    Lit (IntLit (int_of_num 0))],
                                Con (some («namespace».Short (implode (lit "Ln")))) []]],
                        Ident («namespace».Short (implode (lit "v14")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "apply_bij_on_clash_tree"))),
                            Ident («namespace».Short (implode (lit "v13")))],
                        Ident («namespace».Short (implode (lit "v17")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "apply_bij_on_clash_tree"))),
                            Ident («namespace».Short (implode (lit "v12")))],
                        Ident («namespace».Short (implode (lit "v17")))]]),
              (Pcon (some («namespace».Short (implode (lit "Seq"))))
                  [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                Con (some («namespace».Short (implode (lit "Seq"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "apply_bij_on_clash_tree"))),
                            Ident («namespace».Short (implode (lit "v16")))],
                        Ident («namespace».Short (implode (lit "v17")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "apply_bij_on_clash_tree"))),
                            Ident («namespace».Short (implode (lit "v15")))],
                        Ident («namespace».Short (implode (lit "v17")))]])]))]
    (implode (lit "apply_bij_on_clash_tree"))

/- HOL4: reg_allocProg_env_147 = write «apply_bij_on_clash_tree» apply_bij_on_clash_tree_v reg_allocProg_env_146 -/
def reg_allocProg_env_147 : sem_env v :=
  write (implode (lit "apply_bij_on_clash_tree")) apply_bij_on_clash_tree_v reg_allocProg_env_146

/- HOL4: size_of_clash_tree_v =
  Recclosure (merge_env reg_allocProg_env_147 init_env)
    [(«size_of_clash_tree»,«v9»,
      Mat (Var (Short «v9»))
        [(Pcon (SOME (Short «Delta»)) [Pvar «v2»; Pvar «v1»],Lit (IntLit 2));
         (Pcon (SOME (Short «Set»)) [Pvar «v3»],Lit (IntLit 1));
         (Pcon (SOME (Short «Branch»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
          App (Arith Add IntT)
            [App (Arith Add IntT)
               [If (App Opapp [Var (Long «Option» (Short «isSome»)); Var (Short «v6»)]) (Lit (IntLit 1))
                  (Lit (IntLit 0)); App Opapp [Var (Short «size_of_clash_tree»); Var (Short «v5»)]];
             App Opapp [Var (Short «size_of_clash_tree»); Var (Short «v4»)]]);
         (Pcon (SOME (Short «Seq»)) [Pvar «v8»; Pvar «v7»],
          App (Arith Add IntT)
            [App Opapp [Var (Short «size_of_clash_tree»); Var (Short «v8»)];
             App Opapp [Var (Short «size_of_clash_tree»); Var (Short «v7»)]])])] «size_of_clash_tree» -/
def size_of_clash_tree_v : v :=
  Recclosure (merge_env reg_allocProg_env_147 init_env)
    [(implode (lit "size_of_clash_tree"), implode (lit "v9"),
        Mat (Ident («namespace».Short (implode (lit "v9"))))
          [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Lit (IntLit (int_of_num 2))),
            (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v3"))],
              Lit (IntLit (int_of_num 1))),
            (Pcon (some («namespace».Short (implode (lit "Branch"))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              App (Arith ast.Add IntT)
                [App (Arith ast.Add IntT)
                    [If
                        (App Opapp
                          [Ident
                              («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "isSome")))),
                            Ident («namespace».Short (implode (lit "v6")))])
                        (Lit (IntLit (int_of_num 1))) (Lit (IntLit (int_of_num 0))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "size_of_clash_tree"))),
                          Ident («namespace».Short (implode (lit "v5")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "size_of_clash_tree"))),
                      Ident («namespace».Short (implode (lit "v4")))]]),
            (Pcon (some («namespace».Short (implode (lit "Seq"))))
                [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              App (Arith ast.Add IntT)
                [App Opapp
                    [Ident («namespace».Short (implode (lit "size_of_clash_tree"))),
                      Ident («namespace».Short (implode (lit "v8")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "size_of_clash_tree"))),
                      Ident («namespace».Short (implode (lit "v7")))]])])]
    (implode (lit "size_of_clash_tree"))

/- HOL4: reg_allocProg_env_148 = write «size_of_clash_tree» size_of_clash_tree_v reg_allocProg_env_147 -/
def reg_allocProg_env_148 : sem_env v :=
  write (implode (lit "size_of_clash_tree")) size_of_clash_tree_v reg_allocProg_env_147

/- HOL4: linear_scan_reg_alloc_v =
  Closure (merge_env reg_allocProg_env_148 init_env) «v16»
    (Fun «v17»
       (Fun «v14»
          (Fun «v15»
             (Let (SOME «v13»)
                (App Opapp
                   [App Opapp [Var (Short «find_bijection_clash_tree»); Var (Short «find_bijection_init»)];
                    Var (Short «v14»)])
                (Let (SOME «v12»)
                   (App Opapp
                      [App Opapp [Var (Short «apply_bij_on_clash_tree»); Var (Short «v14»)];
                       App Opapp [Var (Short «recordtypebijection_stateseldefbij»); Var (Short «v13»)]])
                   (Let (SOME «v8»)
                      (App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «map»));
                             Fun «v11»
                               (Mat (Var (Short «v11»))
                                  [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                    Con NONE
                                      [App Opapp
                                         [App Opapp [Var (Short «misc_the»); Lit (IntLit 0)];
                                          App Opapp
                                            [App Opapp [Var (Short «sptree_lookup»); Var (Short «v10»)];
                                             App Opapp
                                               [Var (Short «recordtypebijection_stateseldefbij»); Var (Short «v13»)]]];
                                       App Opapp
                                         [App Opapp [Var (Short «misc_the»); Lit (IntLit 0)];
                                          App Opapp
                                            [App Opapp [Var (Short «sptree_lookup»); Var (Short «v9»)];
                                             App Opapp
                                               [Var (Short «recordtypebijection_stateseldefbij»); Var (Short «v13»)]]]])])];
                          Var (Short «v15»)])
                      (Let (SOME «v2»)
                         (App Opapp
                            [App Opapp
                               [Var (Long «List» (Short «map»));
                                Fun «v7»
                                  (Mat (Var (Short «v7»))
                                     [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                       Mat (Var (Short «v5»))
                                         [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                           Con NONE
                                             [Var (Short «v6»);
                                              Con NONE
                                                [App Opapp
                                                   [App Opapp [Var (Short «misc_the»); Lit (IntLit 0)];
                                                    App Opapp
                                                      [App Opapp [Var (Short «sptree_lookup»); Var (Short «v4»)];
                                                       App Opapp
                                                         [Var (Short «recordtypebijection_stateseldefbij»);
                                                          Var (Short «v13»)]]];
                                                 App Opapp
                                                   [App Opapp [Var (Short «misc_the»); Lit (IntLit 0)];
                                                    App Opapp
                                                      [App Opapp [Var (Short «sptree_lookup»); Var (Short «v3»)];
                                                       App Opapp
                                                         [Var (Short «recordtypebijection_stateseldefbij»);
                                                          Var (Short «v13»)]]]]])])])]; Var (Short «v17»)])
                         (Let (SOME «v1»)
                            (App Opapp
                               [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)];
                                App Opapp
                                  [Var (Short «toalist»);
                                   App Opapp [Var (Short «recordtypebijection_stateseldefbij»); Var (Short «v13»)]]])
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «run_linear_reg_alloc_intervals»); Var (Short «v12»)];
                                               Var (Short «v16»)]; Var (Short «v8»)]; Var (Short «v2»)];
                                      Var (Short «v1»)];
                                   App Opapp [Var (Short «recordtypebijection_stateseldefinvbij»); Var (Short «v13»)]];
                                App Opapp [Var (Short «recordtypebijection_stateseldefnmax»); Var (Short «v13»)]]))))))))) -/
def linear_scan_reg_alloc_v : v :=
  Closure (merge_env reg_allocProg_env_148 init_env) (implode (lit "v16"))
    (Fun (implode (lit "v17"))
      (Fun (implode (lit "v14"))
        (Fun (implode (lit "v15"))
          (Let (some (implode (lit "v13")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "find_bijection_clash_tree"))),
                    Ident («namespace».Short (implode (lit "find_bijection_init")))],
                Ident («namespace».Short (implode (lit "v14")))])
            (Let (some (implode (lit "v12")))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "apply_bij_on_clash_tree"))),
                      Ident («namespace».Short (implode (lit "v14")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefbij"))),
                      Ident («namespace».Short (implode (lit "v13")))]])
              (Let (some (implode (lit "v8")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                        Fun (implode (lit "v11"))
                          (Mat (Ident («namespace».Short (implode (lit "v11"))))
                            [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                Con none
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "misc_the"))),
                                            Lit (IntLit (int_of_num 0))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                                Ident («namespace».Short (implode (lit "v10")))],
                                            App Opapp
                                              [Ident
                                                  («namespace».Short
                                                    (implode (lit "recordtypebijection_stateseldefbij"))),
                                                Ident («namespace».Short (implode (lit "v13")))]]],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "misc_the"))),
                                            Lit (IntLit (int_of_num 0))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                                Ident («namespace».Short (implode (lit "v9")))],
                                            App Opapp
                                              [Ident
                                                  («namespace».Short
                                                    (implode (lit "recordtypebijection_stateseldefbij"))),
                                                Ident («namespace».Short (implode (lit "v13")))]]]])])],
                    Ident («namespace».Short (implode (lit "v15")))])
                (Let (some (implode (lit "v2")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v7"))
                            (Mat (Ident («namespace».Short (implode (lit "v7"))))
                              [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v6"))),
                                            Con none
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "misc_the"))),
                                                        Lit (IntLit (int_of_num 0))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "recordtypebijection_stateseldefbij"))),
                                                            Ident («namespace».Short (implode (lit "v13")))]]],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "misc_the"))),
                                                        Lit (IntLit (int_of_num 0))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                                            Ident («namespace».Short (implode (lit "v3")))],
                                                        App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "recordtypebijection_stateseldefbij"))),
                                                            Ident («namespace».Short (implode (lit "v13")))]]]]])])])],
                      Ident («namespace».Short (implode (lit "v17")))])
                  (Let (some (implode (lit "v1")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Ident («namespace».Short (implode (lit "snd")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "toalist"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefbij"))),
                                Ident («namespace».Short (implode (lit "v13")))]]])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "run_linear_reg_alloc_intervals"))),
                                                Ident («namespace».Short (implode (lit "v12")))],
                                            Ident («namespace».Short (implode (lit "v16")))],
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Ident («namespace».Short (implode (lit "v1")))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefinvbij"))),
                                Ident («namespace».Short (implode (lit "v13")))]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypebijection_stateseldefnmax"))),
                            Ident («namespace».Short (implode (lit "v13")))]])))))))))

/- HOL4: reg_allocProg_env_149 = write «linear_scan_reg_alloc» linear_scan_reg_alloc_v reg_allocProg_env_148 -/
def reg_allocProg_env_149 : sem_env v :=
  write (implode (lit "linear_scan_reg_alloc")) linear_scan_reg_alloc_v reg_allocProg_env_148

/- HOL4: (∀x_1_x1_1_ v.
     REG_ALLOC_TAG_TYPE (Fixed x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Fixed» 135 0)) [v3_1] ∧ NUM x_1_x1_1_ v3_1) ∧
  (∀v. REG_ALLOC_TAG_TYPE Atemp v ⇔ v = Conv (SOME (TypeStamp «Atemp» 135 1)) []) ∧
  ∀v. REG_ALLOC_TAG_TYPE Stemp v ⇔ v = Conv (SOME (TypeStamp «Stemp» 135 2)) [] -/
def REG_ALLOC_TAG_TYPE : tag → semanticPrimitives.v → Prop
  | Fixed x_1_x1_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Fixed")) 135 0)) [v3_1] ∧ NUM x_1_x1_1_ v3_1
  | Atemp, v => v = Conv (some (TypeStamp (implode (lit "Atemp")) 135 1)) []
  | Stemp, v => v = Conv (some (TypeStamp (implode (lit "Stemp")) 135 2)) []

/- HOL4: (∀x_1_x1_1_ v.
     REG_ALLOC_STATE_EXN_TYPE (Fail x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (ExnStamp 15)) [v2_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v2_1) ∧
  ∀v. REG_ALLOC_STATE_EXN_TYPE Subscript v ⇔ v = Conv (SOME (ExnStamp 3)) [] -/
def REG_ALLOC_STATE_EXN_TYPE : state_exn → semanticPrimitives.v → Prop
  | Fail x_1_x1_1_, v => ∃ v2_1, v = Conv (some (ExnStamp 15)) [v2_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v2_1
  | Subscript, v => v = Conv (some (ExnStamp 3)) []

/- HOL4: ∀x_12_x1_1_ x_11_x1_2_ x_10_x1_3_ x_9_x1_4_ x_8_x1_5_ x_7_x1_6_ x_6_x1_7_ x_5_x1_8_ x_4_x1_9_ x_3_x1_10_ x_2_x1_11_
      x_1_x1_12_ v.
    REG_ALLOC_RA_STATE_TYPE
      (ra_state x_12_x1_1_ x_11_x1_2_ x_10_x1_3_ x_9_x1_4_ x_8_x1_5_ x_7_x1_6_ x_6_x1_7_ x_5_x1_8_ x_4_x1_9_ x_3_x1_10_
         x_2_x1_11_ x_1_x1_12_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8 v1_9 v1_10 v1_11 v1_12.
      v =
      Conv (SOME (TypeStamp «Recordtypera_state» 139 0))
        [v1_1; v1_2; v1_3; v1_4; v1_5; v1_6; v1_7; v1_8; v1_9; v1_10; v1_11; v1_12] ∧
      LIST_TYPE (LIST_TYPE NUM) x_12_x1_1_ v1_1 ∧ LIST_TYPE REG_ALLOC_TAG_TYPE x_11_x1_2_ v1_2 ∧
      LIST_TYPE NUM x_10_x1_3_ v1_3 ∧ NUM x_9_x1_4_ v1_4 ∧ LIST_TYPE NUM x_8_x1_5_ v1_5 ∧ LIST_TYPE NUM x_7_x1_6_ v1_6 ∧
      LIST_TYPE NUM x_6_x1_7_ v1_7 ∧ LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x_5_x1_8_ v1_8 ∧
      LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x_4_x1_9_ v1_9 ∧ LIST_TYPE NUM x_3_x1_10_ v1_10 ∧
      LIST_TYPE BOOL x_2_x1_11_ v1_11 ∧ LIST_TYPE NUM x_1_x1_12_ v1_12 -/
def REG_ALLOC_RA_STATE_TYPE : ra_state → semanticPrimitives.v → Prop
  | {
  adj_ls := x_12_x1_1_, node_tag := x_11_x1_2_, degrees := x_10_x1_3_, dim := x_9_x1_4_, simp_wl := x_8_x1_5_,
  spill_wl := x_7_x1_6_, freeze_wl := x_6_x1_7_, avail_moves_wl := x_5_x1_8_, unavail_moves_wl := x_4_x1_9_,
  coalesced := x_3_x1_10_, move_related := x_2_x1_11_, stack := x_1_x1_12_ }, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8 v1_9 v1_10 v1_11 v1_12,
      v =
          Conv (some (TypeStamp (implode (lit "Recordtypera_state")) 139 0))
            [v1_1, v1_2, v1_3, v1_4, v1_5, v1_6, v1_7, v1_8, v1_9, v1_10, v1_11, v1_12] ∧
        LIST_TYPE (LIST_TYPE NUM) x_12_x1_1_ v1_1 ∧
          LIST_TYPE REG_ALLOC_TAG_TYPE x_11_x1_2_ v1_2 ∧
            LIST_TYPE NUM x_10_x1_3_ v1_3 ∧
              NUM x_9_x1_4_ v1_4 ∧
                LIST_TYPE NUM x_8_x1_5_ v1_5 ∧
                  LIST_TYPE NUM x_7_x1_6_ v1_6 ∧
                    LIST_TYPE NUM x_6_x1_7_ v1_7 ∧
                      LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x_5_x1_8_ v1_8 ∧
                        LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x_4_x1_9_ v1_9 ∧
                          LIST_TYPE NUM x_3_x1_10_ v1_10 ∧
                            LIST_TYPE BOOL x_2_x1_11_ v1_11 ∧ LIST_TYPE NUM x_1_x1_12_ v1_12

/- HOL4: ∀x_12_x1_1_ x_11_x1_2_ x_10_x1_3_ x_9_x1_4_ x_8_x1_5_ x_7_x1_6_ x_6_x1_7_ x_5_x1_8_ x_4_x1_9_ x_3_x1_10_ x_2_x1_11_
      x_1_x1_12_ v.
    REG_ALLOC_IRA_STATE_TYPE
      (ira_state x_12_x1_1_ x_11_x1_2_ x_10_x1_3_ x_9_x1_4_ x_8_x1_5_ x_7_x1_6_ x_6_x1_7_ x_5_x1_8_ x_4_x1_9_ x_3_x1_10_
         x_2_x1_11_ x_1_x1_12_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8 v1_9 v1_10 v1_11 v1_12.
      v =
      Conv (SOME (TypeStamp «Recordtypeira_state» 138 0))
        [v1_1; v1_2; v1_3; v1_4; v1_5; v1_6; v1_7; v1_8; v1_9; v1_10; v1_11; v1_12] ∧
      PAIR_TYPE NUM (LIST_TYPE NUM) x_12_x1_1_ v1_1 ∧ PAIR_TYPE NUM REG_ALLOC_TAG_TYPE x_11_x1_2_ v1_2 ∧
      PAIR_TYPE NUM NUM x_10_x1_3_ v1_3 ∧ NUM x_9_x1_4_ v1_4 ∧ LIST_TYPE NUM x_8_x1_5_ v1_5 ∧
      LIST_TYPE NUM x_7_x1_6_ v1_6 ∧ LIST_TYPE NUM x_6_x1_7_ v1_7 ∧
      LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x_5_x1_8_ v1_8 ∧
      LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x_4_x1_9_ v1_9 ∧ PAIR_TYPE NUM NUM x_3_x1_10_ v1_10 ∧
      PAIR_TYPE NUM BOOL x_2_x1_11_ v1_11 ∧ LIST_TYPE NUM x_1_x1_12_ v1_12 -/
def REG_ALLOC_IRA_STATE_TYPE : ira_state → semanticPrimitives.v → Prop
  | {
  adj_ls := x_12_x1_1_, node_tag := x_11_x1_2_, degrees := x_10_x1_3_, dim := x_9_x1_4_, simp_wl := x_8_x1_5_,
  spill_wl := x_7_x1_6_, freeze_wl := x_6_x1_7_, avail_moves_wl := x_5_x1_8_, unavail_moves_wl := x_4_x1_9_,
  coalesced := x_3_x1_10_, move_related := x_2_x1_11_, stack := x_1_x1_12_ }, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8 v1_9 v1_10 v1_11 v1_12,
      v =
          Conv (some (TypeStamp (implode (lit "Recordtypeira_state")) 138 0))
            [v1_1, v1_2, v1_3, v1_4, v1_5, v1_6, v1_7, v1_8, v1_9, v1_10, v1_11, v1_12] ∧
        PAIR_TYPE NUM (LIST_TYPE NUM) x_12_x1_1_ v1_1 ∧
          PAIR_TYPE NUM REG_ALLOC_TAG_TYPE x_11_x1_2_ v1_2 ∧
            PAIR_TYPE NUM NUM x_10_x1_3_ v1_3 ∧
              NUM x_9_x1_4_ v1_4 ∧
                LIST_TYPE NUM x_8_x1_5_ v1_5 ∧
                  LIST_TYPE NUM x_7_x1_6_ v1_6 ∧
                    LIST_TYPE NUM x_6_x1_7_ v1_7 ∧
                      LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x_5_x1_8_ v1_8 ∧
                        LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x_4_x1_9_ v1_9 ∧
                          PAIR_TYPE NUM NUM x_3_x1_10_ v1_10 ∧
                            PAIR_TYPE NUM BOOL x_2_x1_11_ v1_11 ∧ LIST_TYPE NUM x_1_x1_12_ v1_12

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     REG_ALLOC_CLASH_TREE_TYPE (Delta x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Delta» 136 0)) [v4_1; v4_2] ∧ LIST_TYPE NUM x_2_x1_1_ v4_1 ∧
       LIST_TYPE NUM x_1_x1_2_ v4_2) ∧
  (∀x_3_x2_1_ v.
     REG_ALLOC_CLASH_TREE_TYPE (Set x_3_x2_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Set» 136 1)) [v3_1] ∧ SPTREE_SPT_TYPE UNIT_TYPE x_3_x2_1_ v3_1) ∧
  (∀x_6_x3_1_ x_5_x3_2_ x_4_x3_3_ v.
     REG_ALLOC_CLASH_TREE_TYPE (Branch x_6_x3_1_ x_5_x3_2_ x_4_x3_3_) v ⇔
     ∃v2_1 v2_2 v2_3.
       v = Conv (SOME (TypeStamp «Branch» 136 2)) [v2_1; v2_2; v2_3] ∧
       OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) x_6_x3_1_ v2_1 ∧ REG_ALLOC_CLASH_TREE_TYPE x_5_x3_2_ v2_2 ∧
       REG_ALLOC_CLASH_TREE_TYPE x_4_x3_3_ v2_3) ∧
  ∀x_8_x4_1_ x_7_x4_2_ v.
    REG_ALLOC_CLASH_TREE_TYPE (Seq x_8_x4_1_ x_7_x4_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Seq» 136 3)) [v1_1; v1_2] ∧ REG_ALLOC_CLASH_TREE_TYPE x_8_x4_1_ v1_1 ∧
      REG_ALLOC_CLASH_TREE_TYPE x_7_x4_2_ v1_2 -/
def REG_ALLOC_CLASH_TREE_TYPE : clash_tree → semanticPrimitives.v → Prop
  | Delta x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v4_1 v4_2,
      v = Conv (some (TypeStamp (implode (lit "Delta")) 136 0)) [v4_1, v4_2] ∧
        LIST_TYPE NUM x_2_x1_1_ v4_1 ∧ LIST_TYPE NUM x_1_x1_2_ v4_2
  | Set x_3_x2_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Set")) 136 1)) [v3_1] ∧ SPTREE_SPT_TYPE UNIT_TYPE x_3_x2_1_ v3_1
  | reg_alloc.Branch x_6_x3_1_ x_5_x3_2_ x_4_x3_3_, v =>
    ∃ v2_1 v2_2 v2_3,
      v = Conv (some (TypeStamp (implode (lit "Branch")) 136 2)) [v2_1, v2_2, v2_3] ∧
        OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) x_6_x3_1_ v2_1 ∧
          REG_ALLOC_CLASH_TREE_TYPE x_5_x3_2_ v2_2 ∧ REG_ALLOC_CLASH_TREE_TYPE x_4_x3_3_ v2_3
  | reg_alloc.Seq x_8_x4_1_ x_7_x4_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Seq")) 136 3)) [v1_1, v1_2] ∧
        REG_ALLOC_CLASH_TREE_TYPE x_8_x4_1_ v1_1 ∧ REG_ALLOC_CLASH_TREE_TYPE x_7_x4_2_ v1_2

/- HOL4: (∀v. REG_ALLOC_ALGORITHM_TYPE Simple v ⇔ v = Conv (SOME (TypeStamp «Simple» 137 0)) []) ∧
  ∀v. REG_ALLOC_ALGORITHM_TYPE IRC v ⇔ v = Conv (SOME (TypeStamp «Irc» 137 1)) [] -/
def REG_ALLOC_ALGORITHM_TYPE : algorithm → semanticPrimitives.v → Prop
  | Simple, v => v = Conv (some (TypeStamp (implode (lit "Simple")) 137 0)) []
  | IRC, v => v = Conv (some (TypeStamp (implode (lit "Irc")) 137 1)) []

/- HOL4: ∀init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack init_adj_ls
      init_node_tag init_degrees init_coalesced init_move_related.
    RA_STATE init_dim init_simp_wl init_spill_wl init_freeze_wl init_avail_moves_wl init_unavail_moves_wl init_stack
      init_adj_ls init_node_tag init_degrees init_coalesced init_move_related =
    (λstate.
       REF_REL NUM init_dim state.dim * REF_REL (LIST_TYPE NUM) init_simp_wl state.simp_wl *
       REF_REL (LIST_TYPE NUM) init_spill_wl state.spill_wl * REF_REL (LIST_TYPE NUM) init_freeze_wl state.freeze_wl *
       REF_REL (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) init_avail_moves_wl state.avail_moves_wl *
       REF_REL (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) init_unavail_moves_wl state.unavail_moves_wl *
       REF_REL (LIST_TYPE NUM) init_stack state.stack * ARRAY_REL (LIST_TYPE NUM) init_adj_ls state.adj_ls *
       ARRAY_REL REG_ALLOC_TAG_TYPE init_node_tag state.node_tag * ARRAY_REL NUM init_degrees state.degrees *
       ARRAY_REL NUM init_coalesced state.coalesced * ARRAY_REL BOOL init_move_related state.move_related) -/
def RA_STATE (init_dim : v) (init_simp_wl : v) (init_spill_wl : v) (init_freeze_wl : v) (init_avail_moves_wl : v) (init_unavail_moves_wl : v) (init_stack : v) (init_adj_ls : v) (init_node_tag : v) (init_degrees : v) (init_coalesced : v) (init_move_related : v) : ra_state → (heap_part → Prop) → Prop :=
  fun state =>
    STAR
      (STAR
        (STAR
          (STAR
            (STAR
              (STAR
                (STAR
                  (STAR
                    (STAR
                      (STAR
                        (STAR (REF_REL NUM init_dim (ra_state.dim state))
                          (REF_REL (LIST_TYPE NUM) init_simp_wl (ra_state.simp_wl state)))
                        (REF_REL (LIST_TYPE NUM) init_spill_wl (ra_state.spill_wl state)))
                      (REF_REL (LIST_TYPE NUM) init_freeze_wl (ra_state.freeze_wl state)))
                    (REF_REL (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) init_avail_moves_wl
                      (ra_state.avail_moves_wl state)))
                  (REF_REL (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))) init_unavail_moves_wl
                    (ra_state.unavail_moves_wl state)))
                (REF_REL (LIST_TYPE NUM) init_stack (ra_state.stack state)))
              (ARRAY_REL (LIST_TYPE NUM) init_adj_ls (ra_state.adj_ls state)))
            (ARRAY_REL REG_ALLOC_TAG_TYPE init_node_tag (ra_state.node_tag state)))
          (ARRAY_REL NUM init_degrees (ra_state.degrees state)))
        (ARRAY_REL NUM init_coalesced (ra_state.coalesced state)))
      (ARRAY_REL BOOL init_move_related (ra_state.move_related state))

/- HOL4: (∀x_1_x1_1_ v.
     LINEAR_SCAN_LIVE_TREE_TYPE (Writes x_1_x1_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Writes» 144 0)) [v4_1] ∧ LIST_TYPE NUM x_1_x1_1_ v4_1) ∧
  (∀x_2_x2_1_ v.
     LINEAR_SCAN_LIVE_TREE_TYPE (Reads x_2_x2_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Reads» 144 1)) [v3_1] ∧ LIST_TYPE NUM x_2_x2_1_ v3_1) ∧
  (∀x_4_x3_1_ x_3_x3_2_ v.
     LINEAR_SCAN_LIVE_TREE_TYPE (Branch x_4_x3_1_ x_3_x3_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Branch_1» 144 2)) [v2_1; v2_2] ∧ LINEAR_SCAN_LIVE_TREE_TYPE x_4_x3_1_ v2_1 ∧
       LINEAR_SCAN_LIVE_TREE_TYPE x_3_x3_2_ v2_2) ∧
  ∀x_6_x4_1_ x_5_x4_2_ v.
    LINEAR_SCAN_LIVE_TREE_TYPE (Seq x_6_x4_1_ x_5_x4_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Seq_1» 144 3)) [v1_1; v1_2] ∧ LINEAR_SCAN_LIVE_TREE_TYPE x_6_x4_1_ v1_1 ∧
      LINEAR_SCAN_LIVE_TREE_TYPE x_5_x4_2_ v1_2 -/
def LINEAR_SCAN_LIVE_TREE_TYPE : live_tree → semanticPrimitives.v → Prop
  | Writes x_1_x1_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "Writes")) 144 0)) [v4_1] ∧ LIST_TYPE NUM x_1_x1_1_ v4_1
  | Reads x_2_x2_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Reads")) 144 1)) [v3_1] ∧ LIST_TYPE NUM x_2_x2_1_ v3_1
  | linear_scan.Branch x_4_x3_1_ x_3_x3_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Branch_1")) 144 2)) [v2_1, v2_2] ∧
        LINEAR_SCAN_LIVE_TREE_TYPE x_4_x3_1_ v2_1 ∧ LINEAR_SCAN_LIVE_TREE_TYPE x_3_x3_2_ v2_2
  | linear_scan.Seq x_6_x4_1_ x_5_x4_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Seq_1")) 144 3)) [v1_1, v1_2] ∧
        LINEAR_SCAN_LIVE_TREE_TYPE x_6_x4_1_ v1_1 ∧ LINEAR_SCAN_LIVE_TREE_TYPE x_5_x4_2_ v1_2

/- HOL4: ∀x_6_x1_1_ x_5_x1_2_ x_4_x1_3_ x_3_x1_4_ x_2_x1_5_ x_1_x1_6_ v.
    LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE (linear_scan_state x_6_x1_1_ x_5_x1_2_ x_4_x1_3_ x_3_x1_4_ x_2_x1_5_ x_1_x1_6_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5 v1_6.
      v = Conv (SOME (TypeStamp «Recordtypelinear_scan_state» 140 0)) [v1_1; v1_2; v1_3; v1_4; v1_5; v1_6] ∧
      LIST_TYPE (PAIR_TYPE INT NUM) x_6_x1_1_ v1_1 ∧ LIST_TYPE NUM x_5_x1_2_ v1_2 ∧
      SPTREE_SPT_TYPE UNIT_TYPE x_4_x1_3_ v1_3 ∧ NUM x_3_x1_4_ v1_4 ∧ NUM x_2_x1_5_ v1_5 ∧ NUM x_1_x1_6_ v1_6 -/
def LINEAR_SCAN_LINEAR_SCAN_STATE_TYPE : linear_scan_state → semanticPrimitives.v → Prop
  | {
  active := x_6_x1_1_, colorpool := x_5_x1_2_, phyregs := x_4_x1_3_, colornum := x_3_x1_4_, colormax := x_2_x1_5_,
  stacknum := x_1_x1_6_ }, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5 v1_6,
      v =
          Conv (some (TypeStamp (implode (lit "Recordtypelinear_scan_state")) 140 0))
            [v1_1, v1_2, v1_3, v1_4, v1_5, v1_6] ∧
        LIST_TYPE (PAIR_TYPE INT NUM) x_6_x1_1_ v1_1 ∧
          LIST_TYPE NUM x_5_x1_2_ v1_2 ∧
            SPTREE_SPT_TYPE UNIT_TYPE x_4_x1_3_ v1_3 ∧ NUM x_3_x1_4_ v1_4 ∧ NUM x_2_x1_5_ v1_5 ∧ NUM x_1_x1_6_ v1_6

/- HOL4: ∀x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_ v.
    LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE
      (linear_scan_hidden_state x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5.
      v = Conv (SOME (TypeStamp «Recordtypelinear_scan_hidden_state» 143 0)) [v1_1; v1_2; v1_3; v1_4; v1_5] ∧
      LIST_TYPE NUM x_5_x1_1_ v1_1 ∧ LIST_TYPE INT x_4_x1_2_ v1_2 ∧ LIST_TYPE INT x_3_x1_3_ v1_3 ∧
      LIST_TYPE NUM x_2_x1_4_ v1_4 ∧ LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x_1_x1_5_ v1_5 -/
def LINEAR_SCAN_LINEAR_SCAN_HIDDEN_STATE_TYPE : linear_scan_hidden_state → semanticPrimitives.v → Prop
  | {
  colors := x_5_x1_1_, int_beg := x_4_x1_2_, int_end := x_3_x1_3_, sorted_regs := x_2_x1_4_,
  sorted_moves := x_1_x1_5_ }, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5,
      v =
          Conv (some (TypeStamp (implode (lit "Recordtypelinear_scan_hidden_state")) 143 0))
            [v1_1, v1_2, v1_3, v1_4, v1_5] ∧
        LIST_TYPE NUM x_5_x1_1_ v1_1 ∧
          LIST_TYPE INT x_4_x1_2_ v1_2 ∧
            LIST_TYPE INT x_3_x1_3_ v1_3 ∧
              LIST_TYPE NUM x_2_x1_4_ v1_4 ∧ LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x_1_x1_5_ v1_5

/- HOL4: ∀x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_ v.
    LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE
      (i_linear_scan_hidden_state x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5.
      v = Conv (SOME (TypeStamp «Recordtypei_linear_scan_hidden_state» 142 0)) [v1_1; v1_2; v1_3; v1_4; v1_5] ∧
      PAIR_TYPE NUM NUM x_5_x1_1_ v1_1 ∧ PAIR_TYPE NUM INT x_4_x1_2_ v1_2 ∧ PAIR_TYPE NUM INT x_3_x1_3_ v1_3 ∧
      PAIR_TYPE NUM NUM x_2_x1_4_ v1_4 ∧ PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x_1_x1_5_ v1_5 -/
def LINEAR_SCAN_I_LINEAR_SCAN_HIDDEN_STATE_TYPE : linear_scan.i_linear_scan_hidden_state → semanticPrimitives.v → Prop
  | (x_5_x1_1_, x_4_x1_2_, x_3_x1_3_, x_2_x1_4_, x_1_x1_5_), v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5,
      v = Conv (some (TypeStamp (implode (lit "Recordtypei_linear_scan_hidden_state")) 142 0)) [v1_1, v1_2, v1_3, v1_4, v1_5] ∧
        PAIR_TYPE NUM NUM x_5_x1_1_ v1_1 ∧
        PAIR_TYPE NUM INT x_4_x1_2_ v1_2 ∧
        PAIR_TYPE NUM INT x_3_x1_3_ v1_3 ∧
        PAIR_TYPE NUM NUM x_2_x1_4_ v1_4 ∧
        PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) x_1_x1_5_ v1_5


/- HOL4: ∀init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves.
    LINEAR_SCAN_HIDDEN_STATE init_colors init_int_beg init_int_end init_sorted_regs init_sorted_moves =
    (λstate.
       ARRAY_REL NUM init_colors state.colors * ARRAY_REL INT init_int_beg state.int_beg *
       ARRAY_REL INT init_int_end state.int_end * ARRAY_REL NUM init_sorted_regs state.sorted_regs *
       ARRAY_REL (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) init_sorted_moves state.sorted_moves) -/
def LINEAR_SCAN_HIDDEN_STATE (init_colors : v) (init_int_beg : v) (init_int_end : v) (init_sorted_regs : v) (init_sorted_moves : v) : linear_scan_hidden_state → (heap_part → Prop) → Prop :=
  fun state =>
    STAR
      (STAR
        (STAR
          (STAR (ARRAY_REL NUM init_colors (linear_scan_hidden_state.colors state))
            (ARRAY_REL INT init_int_beg (linear_scan_hidden_state.int_beg state)))
          (ARRAY_REL INT init_int_end (linear_scan_hidden_state.int_end state)))
        (ARRAY_REL NUM init_sorted_regs (linear_scan_hidden_state.sorted_regs state)))
      (ARRAY_REL (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)) init_sorted_moves (linear_scan_hidden_state.sorted_moves state))

end reg_allocProg
