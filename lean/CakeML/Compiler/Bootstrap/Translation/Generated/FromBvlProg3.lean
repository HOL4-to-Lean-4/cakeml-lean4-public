import CakeML.Compiler.Bootstrap.Translation.Generated.FromBvlProg2
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_bvlProg
open HOL
open ast (Andalso App Arith BoolT Compare Con Equality Fun Geq Gt Ident If IntLit IntT Leq Let ListAppend Lit Log Lt Mat Opapp Orelse Pcon Plit Pvar RoundDown StrLit Test arith div_round lop op opb pat prim_type test)
open backend_common (bvl_num_stubs bvl_to_bvi_namespaces cons_tag false_tag nil_tag true_tag)
open bvi_tailrec (assoc_op dummy v_ty)
open bvi_tmc (CallBlock RCall call_block)
open bvl_to_bvi (AllocGlobal_code ConcatByte_code ConcatByte_location FromListByte_code FromListByte_location InitGlobals_max ListLength_code ListLength_location SumListLength_code SumListLength_location ToListByte_code ToListByte_location)
open db_vars (Shift Var db_var_set)
open explorerProg (BVI_EXP_TYPE)
open from_bviProg (from_bviProg_env_21)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE NUM PAIR_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v v)

/- HOL4: from_bvlProg_env_121 = write «bvl_to_bvi_compile_int» bvl_to_bvi_compile_int_v from_bvlProg_env_120 -/
def from_bvlProg_env_121 : sem_env v :=
  write (implode (lit "bvl_to_bvi_compile_int")) bvl_to_bvi_compile_int_v from_bvlProg_env_120

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_bvl_num_stubs_v : v := (HOL.Aux.specPick fun x => NUM bvl_num_stubs x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_121 (merge_env from_bviProg_env_21 init_env))
          (App (Arith ast.Add IntT)
            [App (Arith ast.Add IntT)
                [Ident
                    («namespace».Long (implode (lit "from_stackProg"))
                      («namespace».Short (implode (lit "backend_common_data_num_stubs")))),
                  Lit (IntLit (int_of_num 8))],
              Lit (IntLit (int_of_num 4))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (App (Arith ast.Add IntT)
              [App (Arith ast.Add IntT)
                  [Ident
                      («namespace».Long (implode (lit "from_stackProg"))
                        («namespace».Short (implode (lit "backend_common_data_num_stubs")))),
                    Lit (IntLit (int_of_num 8))],
                Lit (IntLit (int_of_num 4))]) →
          refs' = [])).val

/- HOL4: from_bvlProg_env_122 = write «backend_common_bvl_num_stubs» backend_common_bvl_num_stubs_v from_bvlProg_env_121 -/
def from_bvlProg_env_122 : sem_env v :=
  write (implode (lit "backend_common_bvl_num_stubs")) backend_common_bvl_num_stubs_v from_bvlProg_env_121

/- HOL4: bvl_to_bvi_compile_aux_v =
  Closure (merge_env from_bvlProg_env_122 (merge_env from_bviProg_env_21 init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon NONE [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v3»))
           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «List»))
               [Con (SOME (Short «::»))
                  [Con NONE
                     [App (Arith Add IntT)
                        [App (Arith Add IntT)
                           [Var (Short «backend_common_bvl_num_stubs»);
                            App (Arith Mul IntT) [Var (Short «backend_common_bvl_to_bvi_namespaces»); Var (Short «v4»)]];
                         Lit (IntLit 1)];
                      Con NONE [Var (Short «v2»); App Opapp [Var (Short «bvi_let_compile_exp»); Var (Short «v1»)]]];
                   Con (SOME (Short «[]»)) []]])])]) -/
def bvl_to_bvi_compile_aux_v : v :=
  Closure (merge_env from_bvlProg_env_122 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "List"))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [App (Arith ast.Add IntT)
                              [App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "backend_common_bvl_num_stubs"))),
                                    App (Arith ast.Mul IntT)
                                      [Ident («namespace».Short (implode (lit "backend_common_bvl_to_bvi_namespaces"))),
                                        Ident («namespace».Short (implode (lit "v4")))]],
                                Lit (IntLit (int_of_num 1))],
                            Con none
                              [Ident («namespace».Short (implode (lit "v2"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_let_compile_exp"))),
                                    Ident («namespace».Short (implode (lit "v1")))]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]])])])

/- HOL4: from_bvlProg_env_123 = write «bvl_to_bvi_compile_aux» bvl_to_bvi_compile_aux_v from_bvlProg_env_122 -/
def from_bvlProg_env_123 : sem_env v :=
  write (implode (lit "bvl_to_bvi_compile_aux")) bvl_to_bvi_compile_aux_v from_bvlProg_env_122

/- HOL4: NUM ListLength_location bvl_to_bvi_listlength_location_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_123 (merge_env from_bviProg_env_21 init_env))
      (App (Arith Add IntT) [Var (Long «from_stackProg» (Short «bvl_to_bvi_initglobals_location»)); Lit (IntLit 1)])
      (build_state (refs ++ refs') po') bvl_to_bvi_listlength_location_v ∧
    (no_change_refs
       (App (Arith Add IntT) [Var (Long «from_stackProg» (Short «bvl_to_bvi_initglobals_location»)); Lit (IntLit 1)]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def bvl_to_bvi_listlength_location_v : v := (HOL.Aux.specPick fun x => NUM ListLength_location x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_123 (merge_env from_bviProg_env_21 init_env))
          (App (Arith ast.Add IntT)
            [Ident
                («namespace».Long (implode (lit "from_stackProg"))
                  («namespace».Short (implode (lit "bvl_to_bvi_initglobals_location")))),
              Lit (IntLit (int_of_num 1))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (App (Arith ast.Add IntT)
              [Ident
                  («namespace».Long (implode (lit "from_stackProg"))
                    («namespace».Short (implode (lit "bvl_to_bvi_initglobals_location")))),
                Lit (IntLit (int_of_num 1))]) →
          refs' = [])).val

/- HOL4: from_bvlProg_env_124 =
  write «bvl_to_bvi_listlength_location» bvl_to_bvi_listlength_location_v from_bvlProg_env_123 -/
def from_bvlProg_env_124 : sem_env v :=
  write (implode (lit "bvl_to_bvi_listlength_location")) bvl_to_bvi_listlength_location_v from_bvlProg_env_123

/- HOL4: NUM FromListByte_location bvl_to_bvi_fromlistbyte_location_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_124 (merge_env from_bviProg_env_21 init_env))
      (App (Arith Add IntT) [Var (Short «bvl_to_bvi_listlength_location»); Lit (IntLit 1)])
      (build_state (refs ++ refs') po') bvl_to_bvi_fromlistbyte_location_v ∧
    (no_change_refs (App (Arith Add IntT) [Var (Short «bvl_to_bvi_listlength_location»); Lit (IntLit 1)]) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def bvl_to_bvi_fromlistbyte_location_v : v := (HOL.Aux.specPick fun x => NUM FromListByte_location x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_124 (merge_env from_bviProg_env_21 init_env))
          (App (Arith ast.Add IntT)
            [Ident («namespace».Short (implode (lit "bvl_to_bvi_listlength_location"))), Lit (IntLit (int_of_num 1))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (App (Arith ast.Add IntT)
              [Ident («namespace».Short (implode (lit "bvl_to_bvi_listlength_location"))),
                Lit (IntLit (int_of_num 1))]) →
          refs' = [])).val

/- HOL4: from_bvlProg_env_125 =
  write «bvl_to_bvi_fromlistbyte_location» bvl_to_bvi_fromlistbyte_location_v from_bvlProg_env_124 -/
def from_bvlProg_env_125 : sem_env v :=
  write (implode (lit "bvl_to_bvi_fromlistbyte_location")) bvl_to_bvi_fromlistbyte_location_v from_bvlProg_env_124

/- HOL4: NUM ToListByte_location bvl_to_bvi_tolistbyte_location_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_125 (merge_env from_bviProg_env_21 init_env))
      (App (Arith Add IntT) [Var (Short «bvl_to_bvi_fromlistbyte_location»); Lit (IntLit 1)])
      (build_state (refs ++ refs') po') bvl_to_bvi_tolistbyte_location_v ∧
    (no_change_refs (App (Arith Add IntT) [Var (Short «bvl_to_bvi_fromlistbyte_location»); Lit (IntLit 1)]) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def bvl_to_bvi_tolistbyte_location_v : v := (HOL.Aux.specPick fun x => NUM ToListByte_location x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_125 (merge_env from_bviProg_env_21 init_env))
          (App (Arith ast.Add IntT)
            [Ident («namespace».Short (implode (lit "bvl_to_bvi_fromlistbyte_location"))),
              Lit (IntLit (int_of_num 1))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (App (Arith ast.Add IntT)
              [Ident («namespace».Short (implode (lit "bvl_to_bvi_fromlistbyte_location"))),
                Lit (IntLit (int_of_num 1))]) →
          refs' = [])).val

/- HOL4: from_bvlProg_env_126 =
  write «bvl_to_bvi_tolistbyte_location» bvl_to_bvi_tolistbyte_location_v from_bvlProg_env_125 -/
def from_bvlProg_env_126 : sem_env v :=
  write (implode (lit "bvl_to_bvi_tolistbyte_location")) bvl_to_bvi_tolistbyte_location_v from_bvlProg_env_125

/- HOL4: NUM SumListLength_location bvl_to_bvi_sumlistlength_location_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_126 (merge_env from_bviProg_env_21 init_env))
      (App (Arith Add IntT) [Var (Short «bvl_to_bvi_tolistbyte_location»); Lit (IntLit 1)])
      (build_state (refs ++ refs') po') bvl_to_bvi_sumlistlength_location_v ∧
    (no_change_refs (App (Arith Add IntT) [Var (Short «bvl_to_bvi_tolistbyte_location»); Lit (IntLit 1)]) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def bvl_to_bvi_sumlistlength_location_v : v := (HOL.Aux.specPick fun x => NUM SumListLength_location x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_126 (merge_env from_bviProg_env_21 init_env))
          (App (Arith ast.Add IntT)
            [Ident («namespace».Short (implode (lit "bvl_to_bvi_tolistbyte_location"))), Lit (IntLit (int_of_num 1))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (App (Arith ast.Add IntT)
              [Ident («namespace».Short (implode (lit "bvl_to_bvi_tolistbyte_location"))),
                Lit (IntLit (int_of_num 1))]) →
          refs' = [])).val

/- HOL4: from_bvlProg_env_127 =
  write «bvl_to_bvi_sumlistlength_location» bvl_to_bvi_sumlistlength_location_v from_bvlProg_env_126 -/
def from_bvlProg_env_127 : sem_env v :=
  write (implode (lit "bvl_to_bvi_sumlistlength_location")) bvl_to_bvi_sumlistlength_location_v from_bvlProg_env_126

/- HOL4: NUM ConcatByte_location bvl_to_bvi_concatbyte_location_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_127 (merge_env from_bviProg_env_21 init_env))
      (App (Arith Add IntT) [Var (Short «bvl_to_bvi_sumlistlength_location»); Lit (IntLit 1)])
      (build_state (refs ++ refs') po') bvl_to_bvi_concatbyte_location_v ∧
    (no_change_refs (App (Arith Add IntT) [Var (Short «bvl_to_bvi_sumlistlength_location»); Lit (IntLit 1)]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def bvl_to_bvi_concatbyte_location_v : v := (HOL.Aux.specPick fun x => NUM ConcatByte_location x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_127 (merge_env from_bviProg_env_21 init_env))
          (App (Arith ast.Add IntT)
            [Ident («namespace».Short (implode (lit "bvl_to_bvi_sumlistlength_location"))),
              Lit (IntLit (int_of_num 1))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (App (Arith ast.Add IntT)
              [Ident («namespace».Short (implode (lit "bvl_to_bvi_sumlistlength_location"))),
                Lit (IntLit (int_of_num 1))]) →
          refs' = [])).val

/- HOL4: from_bvlProg_env_128 =
  write «bvl_to_bvi_concatbyte_location» bvl_to_bvi_concatbyte_location_v from_bvlProg_env_127 -/
def from_bvlProg_env_128 : sem_env v :=
  write (implode (lit "bvl_to_bvi_concatbyte_location")) bvl_to_bvi_concatbyte_location_v from_bvlProg_env_127

/- HOL4: <pretty text omitted: 124985 term nodes> -/
def bvl_to_bvi_compile_op_v : v :=
  Closure (merge_env from_bvlProg_env_128 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v38"))
    (Fun (implode (lit "v37"))
      (Mat (Ident («namespace».Short (implode (lit "v38"))))
        [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Label")))))
              [Pvar (implode (lit "v1"))],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Label")))))
                  [App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "backend_common_bvl_num_stubs"))),
                        App (Arith ast.Mul IntT)
                          [Ident («namespace».Short (implode (lit "backend_common_bvl_to_bvi_namespaces"))),
                            Ident («namespace».Short (implode (lit "v1")))]]],
                Ident («namespace».Short (implode (lit "v37")))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ffi")))))
              [Pvar (implode (lit "v2"))],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
              [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
              [Pvar (implode (lit "v8"))],
            Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v37"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_int"))),
                            Ident («namespace».Short (implode (lit "v5")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Let_2")))))
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_1")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Intop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [Lit (IntLit (int_of_num 0))]],
                                    Ident («namespace».Short (implode (lit "v37")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_int"))),
                                Ident («namespace».Short (implode (lit "v5")))]])]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Add_2")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sub_2")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mult")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Div_2")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mod")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Less_2")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lesseq")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Greater_1")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Greatereq")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Issmallnum")))))
                    [Pvar (implode (lit "v6"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Smallnum")))))
                    [Pvar (implode (lit "v7"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))),
                      Ident («namespace».Short (implode (lit "v37")))])]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
              [Pvar (implode (lit "v9"))],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
              [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
              [Pvar (implode (lit "v22"))],
            Mat (Ident («namespace».Short (implode (lit "v22"))))
              [(Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                    [Pvar (implode (lit "v10"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Elemat")))))
                    [Pvar (implode (lit "v11"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Tagleneq_1")))))
                    [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Leneq_1")))))
                    [Pvar (implode (lit "v14"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tageq")))))
                    [Pvar (implode (lit "v15"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Lengthblock")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Booltest")))))
                    [Pvar (implode (lit "v16"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Boolnot")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Boundscheckblock")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Consextend")))))
                    [Pvar (implode (lit "v17"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fromlist")))))
                    [Pvar (implode (lit "v18"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                    [If
                        (App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                            Ident («namespace».Short (implode (lit "v37")))])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Intop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 0))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con (some («namespace».Short (implode (lit "[]")))) []])
                        (Ident («namespace».Short (implode (lit "v37")))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Fromlist")))))
                                [Ident («namespace».Short (implode (lit "v18")))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_2")))))
                                [Lit (IntLit (int_of_num 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Call_3")))))
                                    [Lit (IntLit (int_of_num 0)),
                                      Con (some («namespace».Short (implode (lit "Some"))))
                                        [Ident («namespace».Short (implode (lit "bvl_to_bvi_listlength_location")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_2")))))
                                            [Lit (IntLit (int_of_num 0))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Op_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Intop")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Lit (IntLit (int_of_num 0))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_2")))))
                                                    [Lit (IntLit (int_of_num 0))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      Con (some («namespace».Short (implode (lit "None")))) []],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Listappend")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constant")))))
                    [Pvar (implode (lit "v19"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Equal_2")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Polycompare")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ptrequal")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Equalconst")))))
                    [Pvar (implode (lit "v20"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Blockop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Equalconst")))))
                            [Ident («namespace».Short (implode (lit "v20")))]],
                      Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Build")))))
                    [Pvar (implode (lit "v21"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Blockop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Build")))))
                            [Ident («namespace».Short (implode (lit "v21")))]],
                      Ident («namespace».Short (implode (lit "v37")))])]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
              [Pvar (implode (lit "v25"))],
            Mat (Ident («namespace».Short (implode (lit "v25"))))
              [(Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Global")))))
                    [Pvar (implode (lit "v23"))],
                  If
                    (App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                        Ident («namespace».Short (implode (lit "v37")))])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Globop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Global")))))
                              [App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v23"))), Lit (IntLit (int_of_num 1))]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                      [Ident («namespace».Short (implode (lit "v37"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op_1")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Memop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "El_1")))))
                                  []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_1")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Intop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Smallnum")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Smalladd")))))
                                              []]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op_1")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Globop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Globalsptr")))))
                                                  []],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Op_1")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Intop")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Const_2")))))
                                                      [Lit (IntLit (int_of_num 2))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_2")))))
                                                  [Lit (IntLit (int_of_num 0))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Globop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Globalsptr")))))
                                              []],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]])),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Setglobal")))))
                    [Pvar (implode (lit "v24"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Globop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Setglobal")))))
                            [App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v24"))), Lit (IntLit (int_of_num 1))]]],
                      Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Allocglobal")))))
                    [],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                    [Lit (IntLit (int_of_num 0)),
                      Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident
                            («namespace».Long (implode (lit "from_stackProg"))
                              («namespace».Short (implode (lit "bvl_to_bvi_allocglobal_location"))))],
                      Ident («namespace».Short (implode (lit "v37"))),
                      Con (some («namespace».Short (implode (lit "None")))) []]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Globalsptr")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Setglobalsptr")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))),
                      Ident («namespace».Short (implode (lit "v37")))])]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
              [Pvar (implode (lit "v35"))],
            Mat (Ident («namespace».Short (implode (lit "v35"))))
              [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ref")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Update")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "El_1")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Length")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Lengthbyte")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Refbyte")))))
                    [Pvar (implode (lit "v26"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Refarray")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Scanbyte")))))
                    [Pvar (implode (lit "v27"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Derefbyte")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Updatebyte")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Derefbit")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Updatebit")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Concatbytevec")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                    [If
                        (App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                            Ident («namespace».Short (implode (lit "v37")))])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Intop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 0))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con (some («namespace».Short (implode (lit "[]")))) []])
                        (Ident («namespace».Short (implode (lit "v37")))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Call_3")))))
                        [Lit (IntLit (int_of_num 0)),
                          Con (some («namespace».Short (implode (lit "Some"))))
                            [Ident («namespace».Short (implode (lit "bvl_to_bvi_concatbyte_location")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_2")))))
                                [Lit (IntLit (int_of_num 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Intop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Const_2")))))
                                            [Lit (IntLit (int_of_num 0))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_1")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Memop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Refbyte")))))
                                                [App (Test (Compare Leq) IntT)
                                                    [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Op_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Intop")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Lit (IntLit (int_of_num 0))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Call_3")))))
                                                    [Lit (IntLit (int_of_num 0)),
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "bvl_to_bvi_sumlistlength_location")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Var_2")))))
                                                            [Lit (IntLit (int_of_num 0))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Op_1")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Intop")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Const_2")))))
                                                                        [Lit (IntLit (int_of_num 0))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                      Con (some («namespace».Short (implode (lit "None")))) []],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Short (implode (lit "None")))) []]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Copyword")))))
                    [Pvar (implode (lit "v28"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Copybyte")))))
                    [Pvar (implode (lit "v29"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Fromlistbyte")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                    [If
                        (App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                            Ident («namespace».Short (implode (lit "v37")))])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Intop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 0))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con (some («namespace».Short (implode (lit "[]")))) []])
                        (Ident («namespace».Short (implode (lit "v37")))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Call_3")))))
                        [Lit (IntLit (int_of_num 0)),
                          Con (some («namespace».Short (implode (lit "Some"))))
                            [Ident («namespace».Short (implode (lit "bvl_to_bvi_fromlistbyte_location")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_2")))))
                                [Lit (IntLit (int_of_num 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Intop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Const_2")))))
                                            [Lit (IntLit (int_of_num 0))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_1")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Memop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Refbyte")))))
                                                [App (Test (Compare Leq) IntT)
                                                    [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Op_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Intop")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Lit (IntLit (int_of_num 0))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Call_3")))))
                                                    [Lit (IntLit (int_of_num 0)),
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "bvl_to_bvi_listlength_location")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Var_2")))))
                                                            [Lit (IntLit (int_of_num 0))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Op_1")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Intop")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Const_2")))))
                                                                        [Lit (IntLit (int_of_num 0))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Var_2")))))
                                                                    [Lit (IntLit (int_of_num 0))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]],
                                                      Con (some («namespace».Short (implode (lit "None")))) []],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Short (implode (lit "None")))) []]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Tolistbyte")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                    [If
                        (App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                            Ident («namespace».Short (implode (lit "v37")))])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Intop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 0))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con (some («namespace».Short (implode (lit "[]")))) []])
                        (Ident («namespace».Short (implode (lit "v37")))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Call_3")))))
                        [Lit (IntLit (int_of_num 0)),
                          Con (some («namespace».Short (implode (lit "Some"))))
                            [Ident («namespace».Short (implode (lit "bvl_to_bvi_tolistbyte_location")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_1")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Blockop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Cons_1")))))
                                        [Lit (IntLit (int_of_num 0))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Memop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Lengthbyte")))))
                                            []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_2")))))
                                            [Lit (IntLit (int_of_num 0))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_2")))))
                                        [Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Short (implode (lit "None")))) []]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Lengthbytevec")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Derefbytevec")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Stringcmp")))))
                    [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Xorbyte")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Boundscheckarray")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Boundscheckbit")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Boundscheckbyte")))))
                    [Pvar (implode (lit "v32"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mutcons")))))
                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                    [Ident («namespace».Short (implode (lit "v37"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Intop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Lit (IntLit (int_of_num 0))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Updatecons")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                    [Ident («namespace».Short (implode (lit "v37"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Intop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Lit (IntLit (int_of_num 0))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Finalisecons")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                    [Ident («namespace».Short (implode (lit "v37"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Intop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Lit (IntLit (int_of_num 0))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Configgc")))))
                    [],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Ident («namespace».Short (implode (lit "v38"))),
                      Ident («namespace».Short (implode (lit "v37")))])]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Install")))))
              [],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
              [If
                  (App (Arith ast.Not BoolT)
                    [App (Test ast.Equal IntT)
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                              Ident («namespace».Short (implode (lit "v37")))],
                          Lit (IntLit (int_of_num 2))]])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                        [Ident («namespace».Short (implode (lit "v37"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_1")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Intop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [Lit (IntLit (int_of_num 0))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_1")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Intop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [Lit (IntLit (int_of_num 0))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []],
                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                  (Ident («namespace».Short (implode (lit "v37")))),
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Install")))))
                      [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Call_3")))))
                          [Lit (IntLit (int_of_num 0)),
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Ident («namespace».Short (implode (lit "bvl_to_bvi_listlength_location")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_2")))))
                                  [Lit (IntLit (int_of_num 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Intop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 0))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "None")))) []],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_2")))))
                              [Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_2")))))
                                  [Lit (IntLit (int_of_num 1))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Thunkop")))))
              [Pvar (implode (lit "v36"))],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
              [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))])]))

/- HOL4: from_bvlProg_env_129 = write «bvl_to_bvi_compile_op» bvl_to_bvi_compile_op_v from_bvlProg_env_128 -/
def from_bvlProg_env_129 : sem_env v :=
  write (implode (lit "bvl_to_bvi_compile_op")) bvl_to_bvi_compile_op_v from_bvlProg_env_128

/- HOL4: bvl_to_bvi_destlet_v =
  Closure (merge_env from_bvlProg_env_129 (merge_env from_bviProg_env_21 init_env)) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v8»; Pvar «v7»],
         Con NONE [Var (Short «v8»); Var (Short «v7»)]);
        (Pvar «v12»,
         Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)]])]) -/
def bvl_to_bvi_destlet_v : v :=
  Closure (merge_env from_bvlProg_env_129 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Con none [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7")))]),
        (Pvar (implode (lit "v12")),
          Con none
            [Con (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                [Lit (IntLit (int_of_num 0))]])])

/- HOL4: from_bvlProg_env_130 = write «bvl_to_bvi_destlet» bvl_to_bvi_destlet_v from_bvlProg_env_129 -/
def from_bvlProg_env_130 : sem_env v :=
  write (implode (lit "bvl_to_bvi_destlet")) bvl_to_bvi_destlet_v from_bvlProg_env_129

/- HOL4: bvl_to_bvi_compile_exps_v =
  Recclosure (merge_env from_bvlProg_env_130 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_to_bvi_compile_exps»,«v112»,
      Fun «v113»
        (Mat (Var (Short «v113»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE [Con (SOME (Short «[]»)) []; Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v112»)]]);
            (Pcon (SOME (Short «::»)) [Pvar «v111»; Pvar «v110»],
             Mat (Var (Short «v110»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v111»))
                   [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],
                     Con NONE
                       [Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v1»)];
                           Con (SOME (Short «[]»)) []]; Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v112»)]]);
                    (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v19»; Pvar «v18»; Pvar «v17»],
                     Let (SOME «v16»)
                       (App Opapp
                          [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v112»)];
                           Con (SOME (Short «::»)) [Var (Short «v19»); Con (SOME (Short «[]»)) []]])
                       (Mat (Var (Short «v16»))
                          [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                            Mat (Var (Short «v14»))
                              [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                Let (SOME «v11»)
                                  (App Opapp
                                     [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v12»)];
                                      Con (SOME (Short «::»)) [Var (Short «v18»); Con (SOME (Short «[]»)) []]])
                                  (Mat (Var (Short «v11»))
                                     [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                       Mat (Var (Short «v9»))
                                         [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                           Let (SOME «v6»)
                                             (App Opapp
                                                [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v7»)];
                                                 Con (SOME (Short «::»)) [Var (Short «v17»); Con (SOME (Short «[]»)) []]])
                                             (Mat (Var (Short «v6»))
                                                [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                                  Mat (Var (Short «v4»))
                                                    [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                                                      Con NONE
                                                        [Con (SOME (Short «::»))
                                                           [Con (SOME (Long «explorerProg» (Short «If_3»)))
                                                              [App Opapp
                                                                 [Var (Long «List» (Short «hd»)); Var (Short «v15»)];
                                                               App Opapp
                                                                 [Var (Long «List» (Short «hd»)); Var (Short «v10»)];
                                                               App Opapp
                                                                 [Var (Long «List» (Short «hd»)); Var (Short «v5»)]];
                                                            Con (SOME (Short «[]»)) []];
                                                         Con NONE
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «misc_smartappend»);
                                                                  App Opapp
                                                                    [App Opapp
                                                                       [Var (Short «misc_smartappend»);
                                                                        Var (Short «v13»)]; Var (Short «v8»)]];
                                                               Var (Short «v3»)]; Var (Short «v2»)]])])]))])]))])]));
                    (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v45»; Pvar «v44»],
                     If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v45»)])
                       (Let (SOME «v33») (App Opapp [Var (Short «bvl_to_bvi_destlet»); Var (Short «v44»)])
                          (Mat (Var (Short «v33»))
                             [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                               Let (SOME «v30»)
                                 (App Opapp
                                    [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v112»)];
                                     Var (Short «v32»)])
                                 (Mat (Var (Short «v30»))
                                    [(Pcon NONE [Pvar «v29»; Pvar «v28»],
                                      Mat (Var (Short «v28»))
                                        [(Pcon NONE [Pvar «v27»; Pvar «v26»],
                                          Let (SOME «v25»)
                                            (App Opapp
                                               [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v26»)];
                                                Con (SOME (Short «::»)) [Var (Short «v31»); Con (SOME (Short «[]»)) []]])
                                            (Mat (Var (Short «v25»))
                                               [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                                                 Mat (Var (Short «v23»))
                                                   [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                                                     Let (SOME «v20»)
                                                       (App (Arith Add IntT) [Var (Short «v21»); Lit (IntLit 1)])
                                                       (Con NONE
                                                          [Con (SOME (Short «::»))
                                                             [Con (SOME (Long «explorerProg» (Short «Call_3»)))
                                                                [Lit (IntLit 0);
                                                                 Con (SOME (Short «Some»))
                                                                   [App (Arith Add IntT)
                                                                      [App (Arith Add IntT)
                                                                         [Var (Short «backend_common_bvl_num_stubs»);
                                                                          App (Arith Mul IntT)
                                                                            [Var
                                                                               (Short
                                                                                  «backend_common_bvl_to_bvi_namespaces»);
                                                                             Var (Short «v21»)]]; Lit (IntLit 1)]];
                                                                 Var (Short «v29»); Con (SOME (Short «None»)) []];
                                                              Con (SOME (Short «[]»)) []];
                                                           Con NONE
                                                             [App Opapp
                                                                [App Opapp
                                                                   [Var (Short «misc_smartappend»);
                                                                    App Opapp
                                                                      [App Opapp
                                                                         [Var (Short «misc_smartappend»);
                                                                          Var (Short «v27»)]; Var (Short «v22»)]];
                                                                 App Opapp
                                                                   [Var (Short «bvl_to_bvi_compile_aux»);
                                                                    Con NONE
                                                                      [Var (Short «v21»);
                                                                       Con NONE
                                                                         [App Opapp
                                                                            [Var (Long «List» (Short «length»));
                                                                             Var (Short «v32»)];
                                                                          App Opapp
                                                                            [Var (Long «List» (Short «hd»));
                                                                             Var (Short «v24»)]]]]]; Var (Short «v20»)]]))])]))])]))]))
                       (Let (SOME «v43»)
                          (App Opapp
                             [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v112»)]; Var (Short «v45»)])
                          (Mat (Var (Short «v43»))
                             [(Pcon NONE [Pvar «v42»; Pvar «v41»],
                               Mat (Var (Short «v41»))
                                 [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                                   Let (SOME «v38»)
                                     (App Opapp
                                        [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v39»)];
                                         Con (SOME (Short «::»)) [Var (Short «v44»); Con (SOME (Short «[]»)) []]])
                                     (Mat (Var (Short «v38»))
                                        [(Pcon NONE [Pvar «v37»; Pvar «v36»],
                                          Mat (Var (Short «v36»))
                                            [(Pcon NONE [Pvar «v35»; Pvar «v34»],
                                              Con NONE
                                                [Con (SOME (Short «::»))
                                                   [Con (SOME (Long «explorerProg» (Short «Let_2»)))
                                                      [Var (Short «v42»);
                                                       App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v37»)]];
                                                    Con (SOME (Short «[]»)) []];
                                                 Con NONE
                                                   [App Opapp
                                                      [App Opapp [Var (Short «misc_smartappend»); Var (Short «v40»)];
                                                       Var (Short «v35»)]; Var (Short «v34»)]])])]))])])));
                    (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v51»],
                     Let (SOME «v50»)
                       (App Opapp
                          [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v112»)];
                           Con (SOME (Short «::»)) [Var (Short «v51»); Con (SOME (Short «[]»)) []]])
                       (Mat (Var (Short «v50»))
                          [(Pcon NONE [Pvar «v49»; Pvar «v48»],
                            Mat (Var (Short «v48»))
                              [(Pcon NONE [Pvar «v47»; Pvar «v46»],
                                Con NONE
                                  [Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Raise_3»)))
                                        [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v49»)]];
                                      Con (SOME (Short «[]»)) []]; Con NONE [Var (Short «v47»); Var (Short «v46»)]])])]));
                    (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v73»; Pvar «v72»],
                     Let (SOME «v71») (App Opapp [Var (Short «bvl_to_bvi_destlet»); Var (Short «v73»)])
                       (Mat (Var (Short «v71»))
                          [(Pcon NONE [Pvar «v70»; Pvar «v69»],
                            Let (SOME «v68»)
                              (App Opapp
                                 [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v112»)];
                                  Var (Short «v70»)])
                              (Mat (Var (Short «v68»))
                                 [(Pcon NONE [Pvar «v67»; Pvar «v66»],
                                   Mat (Var (Short «v66»))
                                     [(Pcon NONE [Pvar «v65»; Pvar «v64»],
                                       Let (SOME «v63»)
                                         (App Opapp
                                            [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v64»)];
                                             Con (SOME (Short «::»)) [Var (Short «v69»); Con (SOME (Short «[]»)) []]])
                                         (Mat (Var (Short «v63»))
                                            [(Pcon NONE [Pvar «v62»; Pvar «v61»],
                                              Mat (Var (Short «v61»))
                                                [(Pcon NONE [Pvar «v60»; Pvar «v59»],
                                                  Let (SOME «v58»)
                                                    (App Opapp
                                                       [App Opapp
                                                          [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v59»)];
                                                        Con (SOME (Short «::»))
                                                          [Var (Short «v72»); Con (SOME (Short «[]»)) []]])
                                                    (Mat (Var (Short «v58»))
                                                       [(Pcon NONE [Pvar «v57»; Pvar «v56»],
                                                         Mat (Var (Short «v56»))
                                                           [(Pcon NONE [Pvar «v55»; Pvar «v54»],
                                                             Let (SOME «v53»)
                                                               (App Opapp
                                                                  [Var (Short «bvl_to_bvi_compile_aux»);
                                                                   Con NONE
                                                                     [Var (Short «v54»);
                                                                      Con NONE
                                                                        [App Opapp
                                                                           [Var (Long «List» (Short «length»));
                                                                            Var (Short «v70»)];
                                                                         App Opapp
                                                                           [Var (Long «List» (Short «hd»));
                                                                            Var (Short «v62»)]]]])
                                                               (Let (SOME «v52»)
                                                                  (App (Arith Add IntT)
                                                                     [Var (Short «v54»); Lit (IntLit 1)])
                                                                  (Con NONE
                                                                     [Con (SOME (Short «::»))
                                                                        [Con
                                                                           (SOME (Long «explorerProg» (Short «Call_3»)))
                                                                           [Lit (IntLit 0);
                                                                            Con (SOME (Short «Some»))
                                                                              [App (Arith Add IntT)
                                                                                 [App (Arith Add IntT)
                                                                                    [Var
                                                                                       (Short
                                                                                          «backend_common_bvl_num_stubs»);
                                                                                     App (Arith Mul IntT)
                                                                                       [Var
                                                                                          (Short
                                                                                             «backend_common_bvl_to_bvi_namespaces»);
                                                                                        Var (Short «v54»)]];
                                                                                  Lit (IntLit 1)]]; Var (Short «v67»);
                                                                            Con (SOME (Short «Some»))
                                                                              [App Opapp
                                                                                 [Var (Long «List» (Short «hd»));
                                                                                  Var (Short «v57»)]]];
                                                                         Con (SOME (Short «[]»)) []];
                                                                      Con NONE
                                                                        [App Opapp
                                                                           [App Opapp
                                                                              [Var (Short «misc_smartappend»);
                                                                               App Opapp
                                                                                 [App Opapp
                                                                                    [Var (Short «misc_smartappend»);
                                                                                     App Opapp
                                                                                       [App Opapp
                                                                                          [Var
                                                                                             (Short «misc_smartappend»);
                                                                                           Var (Short «v65»)];
                                                                                        Var (Short «v60»)]];
                                                                                  Var (Short «v55»)]];
                                                                            Var (Short «v53»)]; Var (Short «v52»)]])))])]))])]))])]))]));
                    (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v79»],
                     Let (SOME «v78»)
                       (App Opapp
                          [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v112»)];
                           Con (SOME (Short «::»)) [Var (Short «v79»); Con (SOME (Short «[]»)) []]])
                       (Mat (Var (Short «v78»))
                          [(Pcon NONE [Pvar «v77»; Pvar «v76»],
                            Mat (Var (Short «v76»))
                              [(Pcon NONE [Pvar «v75»; Pvar «v74»],
                                Con NONE
                                  [Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Tick_3»)))
                                        [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v77»)]];
                                      Con (SOME (Short «[]»)) []]; Con NONE [Var (Short «v75»); Var (Short «v74»)]])])]));
                    (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v88»; Pvar «v87»; Pvar «v86»],
                     Let (SOME «v85»)
                       (App Opapp
                          [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v112»)]; Var (Short «v86»)])
                       (Mat (Var (Short «v85»))
                          [(Pcon NONE [Pvar «v84»; Pvar «v83»],
                            Mat (Var (Short «v83»))
                              [(Pcon NONE [Pvar «v82»; Pvar «v81»],
                                Con NONE
                                  [Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Call_3»)))
                                        [Var (Short «v88»);
                                         Mat (Var (Short «v87»))
                                           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                            (Pcon (SOME (Short «Some»)) [Pvar «v80»],
                                             Con (SOME (Short «Some»))
                                               [App (Arith Add IntT)
                                                  [Var (Short «backend_common_bvl_num_stubs»);
                                                   App (Arith Mul IntT)
                                                     [Var (Short «backend_common_bvl_to_bvi_namespaces»);
                                                      Var (Short «v80»)]]])]; Var (Short «v84»);
                                         Con (SOME (Short «None»)) []]; Con (SOME (Short «[]»)) []];
                                   Con NONE [Var (Short «v82»); Var (Short «v81»)]])])]));
                    (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v90»; Pvar «v89»],
                     Con NONE
                       [Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «Force_2»)))
                             [App (Arith Add IntT)
                                [Var (Short «backend_common_bvl_num_stubs»);
                                 App (Arith Mul IntT)
                                   [Var (Short «backend_common_bvl_to_bvi_namespaces»); Var (Short «v90»)]];
                              Var (Short «v89»)]; Con (SOME (Short «[]»)) []];
                        Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v112»)]]);
                    (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v97»; Pvar «v96»],
                     Let (SOME «v95»)
                       (App Opapp
                          [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v112»)]; Var (Short «v96»)])
                       (Mat (Var (Short «v95»))
                          [(Pcon NONE [Pvar «v94»; Pvar «v93»],
                            Mat (Var (Short «v93»))
                              [(Pcon NONE [Pvar «v92»; Pvar «v91»],
                                Con NONE
                                  [Con (SOME (Short «::»))
                                     [App Opapp
                                        [App Opapp [Var (Short «bvl_to_bvi_compile_op»); Var (Short «v97»)];
                                         Var (Short «v94»)]; Con (SOME (Short «[]»)) []];
                                   Con NONE [Var (Short «v92»); Var (Short «v91»)]])])]))]);
                (Pcon (SOME (Short «::»)) [Pvar «v109»; Pvar «v108»],
                 Let (SOME «v107»)
                   (App Opapp
                      [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v112»)];
                       Con (SOME (Short «::»)) [Var (Short «v111»); Con (SOME (Short «[]»)) []]])
                   (Mat (Var (Short «v107»))
                      [(Pcon NONE [Pvar «v106»; Pvar «v105»],
                        Mat (Var (Short «v105»))
                          [(Pcon NONE [Pvar «v104»; Pvar «v103»],
                            Let (SOME «v102»)
                              (App Opapp
                                 [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v103»)];
                                  Con (SOME (Short «::»)) [Var (Short «v109»); Var (Short «v108»)]])
                              (Mat (Var (Short «v102»))
                                 [(Pcon NONE [Pvar «v101»; Pvar «v100»],
                                   Mat (Var (Short «v100»))
                                     [(Pcon NONE [Pvar «v99»; Pvar «v98»],
                                       Con NONE
                                         [App ListAppend [Var (Short «v106»); Var (Short «v101»)];
                                          Con NONE
                                            [App Opapp
                                               [App Opapp [Var (Short «misc_smartappend»); Var (Short «v104»)];
                                                Var (Short «v99»)]; Var (Short «v98»)]])])]))])]))])]))]
    «bvl_to_bvi_compile_exps» -/
def bvl_to_bvi_compile_exps_v : v :=
  Recclosure (merge_env from_bvlProg_env_130 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_to_bvi_compile_exps"), implode (lit "v112"),
        Fun (implode (lit "v113"))
          (Mat (Ident («namespace».Short (implode (lit "v113"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Con (some («namespace».Short (implode (lit "Nil")))) [],
                        Ident («namespace».Short (implode (lit "v112")))]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v111")), Pvar (implode (lit "v110"))],
                Mat (Ident («namespace».Short (implode (lit "v110"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (Ident («namespace».Short (implode (lit "v111"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_1")))))
                              [Pvar (implode (lit "v1"))],
                            Con none
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_2")))))
                                      [Ident («namespace».Short (implode (lit "v1")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "Nil")))) [],
                                    Ident («namespace».Short (implode (lit "v112")))]]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "If_2")))))
                              [Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                            Let (some (implode (lit "v16")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_exps"))),
                                      Ident («namespace».Short (implode (lit "v112")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v19"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (Mat (Ident («namespace».Short (implode (lit "v16"))))
                                [(Pcon none [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                                    Mat (Ident («namespace».Short (implode (lit "v14"))))
                                      [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                          Let (some (implode (lit "v11")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_exps"))),
                                                    Ident («namespace».Short (implode (lit "v12")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v18"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                                            (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v9"))))
                                                    [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                                        Let (some (implode (lit "v6")))
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "bvl_to_bvi_compile_exps"))),
                                                                  Ident («namespace».Short (implode (lit "v7")))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v17"))),
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]])
                                                          (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v5")),
                                                                    Pvar (implode (lit "v4"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v4"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v3")),
                                                                          Pvar (implode (lit "v2"))],
                                                                      Con none
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "If_3")))))
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "List"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "hd")))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v15")))],
                                                                                  App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "List"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "hd")))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v10")))],
                                                                                  App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "List"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "hd")))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5")))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []],
                                                                          Con none
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "misc_smartappend"))),
                                                                                      App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "misc_smartappend"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v13")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v8")))]],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v3")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "v2")))]])])]))])]))])])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_1")))))
                              [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                            If
                              (App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "null")))),
                                  Ident («namespace».Short (implode (lit "v45")))])
                              (Let (some (implode (lit "v33")))
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "bvl_to_bvi_destlet"))),
                                    Ident («namespace».Short (implode (lit "v44")))])
                                (Mat (Ident («namespace».Short (implode (lit "v33"))))
                                  [(Pcon none [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                      Let (some (implode (lit "v30")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_exps"))),
                                                Ident («namespace».Short (implode (lit "v112")))],
                                            Ident («namespace».Short (implode (lit "v32")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v30"))))
                                          [(Pcon none [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                                              Mat (Ident («namespace».Short (implode (lit "v28"))))
                                                [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                                    Let (some (implode (lit "v25")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "bvl_to_bvi_compile_exps"))),
                                                              Ident («namespace».Short (implode (lit "v26")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v31"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                      (Mat (Ident («namespace».Short (implode (lit "v25"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v23"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v22")),
                                                                      Pvar (implode (lit "v21"))],
                                                                  Let (some (implode (lit "v20")))
                                                                    (App (Arith ast.Add IntT)
                                                                      [Ident («namespace».Short (implode (lit "v21"))),
                                                                        Lit (IntLit (int_of_num 1))])
                                                                    (Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Call_3")))))
                                                                              [Lit (IntLit (int_of_num 0)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Some"))))
                                                                                  [App (Arith ast.Add IntT)
                                                                                      [App (Arith ast.Add IntT)
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "backend_common_bvl_num_stubs"))),
                                                                                            App (Arith ast.Mul IntT)
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "backend_common_bvl_to_bvi_namespaces"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v21")))]],
                                                                                        Lit (IntLit (int_of_num 1))]],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v29"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "None"))))
                                                                                  []],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []],
                                                                        Con none
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "misc_smartappend"))),
                                                                                    App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "misc_smartappend"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v27")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v22")))]],
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "bvl_to_bvi_compile_aux"))),
                                                                                    Con none
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v21"))),
                                                                                        Con none
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "List"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "length")))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v32")))],
                                                                                            App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "List"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "hd")))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "v24")))]]]]],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v20")))]]))])]))])]))]))
                              (Let (some (implode (lit "v43")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_exps"))),
                                        Ident («namespace».Short (implode (lit "v112")))],
                                    Ident («namespace».Short (implode (lit "v45")))])
                                (Mat (Ident («namespace».Short (implode (lit "v43"))))
                                  [(Pcon none [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                                      Mat (Ident («namespace».Short (implode (lit "v41"))))
                                        [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                            Let (some (implode (lit "v38")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "bvl_to_bvi_compile_exps"))),
                                                      Ident («namespace».Short (implode (lit "v39")))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v44"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                                              (Mat (Ident («namespace».Short (implode (lit "v38"))))
                                                [(Pcon none [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v36"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                                                          Con none
                                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Let_2")))))
                                                                    [Ident («namespace».Short (implode (lit "v42"))),
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short (implode (lit "hd")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v37")))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []],
                                                              Con none
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "misc_smartappend"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v40")))],
                                                                      Ident («namespace».Short (implode (lit "v35")))],
                                                                  Ident
                                                                    («namespace».Short
                                                                      (implode (lit "v34")))]])])]))])]))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_2")))))
                              [Pvar (implode (lit "v51"))],
                            Let (some (implode (lit "v50")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_exps"))),
                                      Ident («namespace».Short (implode (lit "v112")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v51"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (Mat (Ident («namespace».Short (implode (lit "v50"))))
                                [(Pcon none [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                                    Mat (Ident («namespace».Short (implode (lit "v48"))))
                                      [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Raise_3")))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v49")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v47"))),
                                                  Ident («namespace».Short (implode (lit "v46")))]])])])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Handle_1")))))
                              [Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
                            Let (some (implode (lit "v71")))
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_to_bvi_destlet"))),
                                  Ident («namespace».Short (implode (lit "v73")))])
                              (Mat (Ident («namespace».Short (implode (lit "v71"))))
                                [(Pcon none [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                    Let (some (implode (lit "v68")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_exps"))),
                                              Ident («namespace».Short (implode (lit "v112")))],
                                          Ident («namespace».Short (implode (lit "v70")))])
                                      (Mat (Ident («namespace».Short (implode (lit "v68"))))
                                        [(Pcon none [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                                            Mat (Ident («namespace».Short (implode (lit "v66"))))
                                              [(Pcon none [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                                                  Let (some (implode (lit "v63")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "bvl_to_bvi_compile_exps"))),
                                                            Ident («namespace».Short (implode (lit "v64")))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v69"))),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                    (Mat (Ident («namespace».Short (implode (lit "v63"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v61"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v60")),
                                                                    Pvar (implode (lit "v59"))],
                                                                Let (some (implode (lit "v58")))
                                                                  (App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "bvl_to_bvi_compile_exps"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v59")))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v72"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]])
                                                                  (Mat (Ident («namespace».Short (implode (lit "v58"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v57")),
                                                                            Pvar (implode (lit "v56"))],
                                                                        Mat
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v56"))))
                                                                          [(Pcon none
                                                                                [Pvar (implode (lit "v55")),
                                                                                  Pvar (implode (lit "v54"))],
                                                                              Let (some (implode (lit "v53")))
                                                                                (App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "bvl_to_bvi_compile_aux"))),
                                                                                    Con none
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v54"))),
                                                                                        Con none
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "List"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "length")))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v70")))],
                                                                                            App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "List"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "hd")))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v62")))]]]])
                                                                                (Let (some (implode (lit "v52")))
                                                                                  (App (Arith ast.Add IntT)
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v54"))),
                                                                                      Lit (IntLit (int_of_num 1))])
                                                                                  (Con none
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "explorerProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Call_3")))))
                                                                                            [Lit
                                                                                                (IntLit (int_of_num 0)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Some"))))
                                                                                                [App
                                                                                                    (Arith ast.Add IntT)
                                                                                                    [App
                                                                                                        (Arith ast.Add
                                                                                                          IntT)
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "backend_common_bvl_num_stubs"))),
                                                                                                          App
                                                                                                            (Arith
                                                                                                              ast.Mul
                                                                                                              IntT)
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "backend_common_bvl_to_bvi_namespaces"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v54")))]],
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            1))]],
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v67"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Some"))))
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "List"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "hd")))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v57")))]]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []],
                                                                                      Con none
                                                                                        [App Opapp
                                                                                            [App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "misc_smartappend"))),
                                                                                                  App Opapp
                                                                                                    [App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "misc_smartappend"))),
                                                                                                          App Opapp
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "misc_smartappend"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v65")))],
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v60")))]],
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v55")))]],
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v53")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "v52")))]])))])]))])]))])]))])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tick_2")))))
                              [Pvar (implode (lit "v79"))],
                            Let (some (implode (lit "v78")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_exps"))),
                                      Ident («namespace».Short (implode (lit "v112")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v79"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (Mat (Ident («namespace».Short (implode (lit "v78"))))
                                [(Pcon none [Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
                                    Mat (Ident («namespace».Short (implode (lit "v76"))))
                                      [(Pcon none [Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Tick_3")))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v77")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v75"))),
                                                  Ident («namespace».Short (implode (lit "v74")))]])])])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Call_2")))))
                              [Pvar (implode (lit "v88")), Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                            Let (some (implode (lit "v85")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_exps"))),
                                      Ident («namespace».Short (implode (lit "v112")))],
                                  Ident («namespace».Short (implode (lit "v86")))])
                              (Mat (Ident («namespace».Short (implode (lit "v85"))))
                                [(Pcon none [Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                                    Mat (Ident («namespace».Short (implode (lit "v83"))))
                                      [(Pcon none [Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Call_3")))))
                                                    [Ident («namespace».Short (implode (lit "v88"))),
                                                      Mat (Ident («namespace».Short (implode (lit "v87"))))
                                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                              [Pvar (implode (lit "v80"))],
                                                            Con (some («namespace».Short (implode (lit "Some"))))
                                                              [App (Arith ast.Add IntT)
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "backend_common_bvl_num_stubs"))),
                                                                    App (Arith ast.Mul IntT)
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "backend_common_bvl_to_bvi_namespaces"))),
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v80")))]]])],
                                                      Ident («namespace».Short (implode (lit "v84"))),
                                                      Con (some («namespace».Short (implode (lit "None")))) []],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v82"))),
                                                  Ident («namespace».Short (implode (lit "v81")))]])])])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Force_1")))))
                              [Pvar (implode (lit "v90")), Pvar (implode (lit "v89"))],
                            Con none
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Force_2")))))
                                      [App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "backend_common_bvl_num_stubs"))),
                                            App (Arith ast.Mul IntT)
                                              [Ident
                                                  («namespace».Short
                                                    (implode (lit "backend_common_bvl_to_bvi_namespaces"))),
                                                Ident («namespace».Short (implode (lit "v90")))]],
                                        Ident («namespace».Short (implode (lit "v89")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "Nil")))) [],
                                    Ident («namespace».Short (implode (lit "v112")))]]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Pvar (implode (lit "v97")), Pvar (implode (lit "v96"))],
                            Let (some (implode (lit "v95")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_exps"))),
                                      Ident («namespace».Short (implode (lit "v112")))],
                                  Ident («namespace».Short (implode (lit "v96")))])
                              (Mat (Ident («namespace».Short (implode (lit "v95"))))
                                [(Pcon none [Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                                    Mat (Ident («namespace».Short (implode (lit "v93"))))
                                      [(Pcon none [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "bvl_to_bvi_compile_op"))),
                                                          Ident («namespace».Short (implode (lit "v97")))],
                                                      Ident («namespace».Short (implode (lit "v94")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v92"))),
                                                  Ident («namespace».Short (implode (lit "v91")))]])])]))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v109")), Pvar (implode (lit "v108"))],
                      Let (some (implode (lit "v107")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_exps"))),
                                Ident («namespace».Short (implode (lit "v112")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v111"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]])
                        (Mat (Ident («namespace».Short (implode (lit "v107"))))
                          [(Pcon none [Pvar (implode (lit "v106")), Pvar (implode (lit "v105"))],
                              Mat (Ident («namespace».Short (implode (lit "v105"))))
                                [(Pcon none [Pvar (implode (lit "v104")), Pvar (implode (lit "v103"))],
                                    Let (some (implode (lit "v102")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_exps"))),
                                              Ident («namespace».Short (implode (lit "v103")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v109"))),
                                              Ident («namespace».Short (implode (lit "v108")))]])
                                      (Mat (Ident («namespace».Short (implode (lit "v102"))))
                                        [(Pcon none [Pvar (implode (lit "v101")), Pvar (implode (lit "v100"))],
                                            Mat (Ident («namespace».Short (implode (lit "v100"))))
                                              [(Pcon none [Pvar (implode (lit "v99")), Pvar (implode (lit "v98"))],
                                                  Con none
                                                    [App ListAppend
                                                        [Ident («namespace».Short (implode (lit "v106"))),
                                                          Ident («namespace».Short (implode (lit "v101")))],
                                                      Con none
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "misc_smartappend"))),
                                                                  Ident («namespace».Short (implode (lit "v104")))],
                                                              Ident («namespace».Short (implode (lit "v99")))],
                                                          Ident
                                                            («namespace».Short (implode (lit "v98")))]])])]))])]))])]))]
    (implode (lit "bvl_to_bvi_compile_exps"))

/- HOL4: from_bvlProg_env_131 = write «bvl_to_bvi_compile_exps» bvl_to_bvi_compile_exps_v from_bvlProg_env_130 -/
def from_bvlProg_env_131 : sem_env v :=
  write (implode (lit "bvl_to_bvi_compile_exps")) bvl_to_bvi_compile_exps_v from_bvlProg_env_130

/- HOL4: backend_common_add_metadata_v =
  Closure (merge_env from_bvlProg_env_131 (merge_env from_bviProg_env_21 init_env)) «v6»
    (Fun «v7»
       (App Opapp
          [App Opapp
             [Var (Long «List» (Short «map»));
              Fun «v5»
                (Mat (Var (Short «v5»))
                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                     Mat (Var (Short «v3»))
                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                         Con NONE
                           [Var (Short «v4»);
                            Con NONE [Var (Short «v2»); Con NONE [Var (Short «v1»); Var (Short «v6»)]]])])])];
           Var (Short «v7»)])) -/
def backend_common_add_metadata_v : v :=
  Closure (merge_env from_bvlProg_env_131 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
              Fun (implode (lit "v5"))
                (Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con none
                              [Ident («namespace».Short (implode (lit "v4"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v1"))),
                                        Ident («namespace».Short (implode (lit "v6")))]]])])])],
          Ident («namespace».Short (implode (lit "v7")))]))

/- HOL4: from_bvlProg_env_132 = write «backend_common_add_metadata» backend_common_add_metadata_v from_bvlProg_env_131 -/
def from_bvlProg_env_132 : sem_env v :=
  write (implode (lit "backend_common_add_metadata")) backend_common_add_metadata_v from_bvlProg_env_131

/- HOL4: bvl_to_bvi_compile_single_v =
  Closure (merge_env from_bvlProg_env_132 (merge_env from_bviProg_env_21 init_env)) «v12»
    (Fun «v13»
       (Mat (Var (Short «v13»))
          [(Pcon NONE [Pvar «v11»; Pvar «v10»],
            Mat (Var (Short «v10»))
              [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                Mat (Var (Short «v8»))
                  [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                    Let (SOME «v5»)
                      (App Opapp
                         [App Opapp [Var (Short «bvl_to_bvi_compile_exps»); Var (Short «v12»)];
                          Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]])
                      (Mat (Var (Short «v5»))
                         [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                           Mat (Var (Short «v3»))
                             [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                               Con NONE
                                 [App Opapp
                                    [App Opapp
                                       [Var (Short «misc_smartappend»);
                                        Con (SOME (Short «List»))
                                          [Con (SOME (Short «::»))
                                             [Con NONE
                                                [App (Arith Add IntT)
                                                   [Var (Short «backend_common_bvl_num_stubs»);
                                                    App (Arith Mul IntT)
                                                      [Var (Short «backend_common_bvl_to_bvi_namespaces»);
                                                       Var (Short «v11»)]];
                                                 Con NONE
                                                   [Var (Short «v9»);
                                                    Con NONE
                                                      [App Opapp
                                                         [Var (Short «bvi_let_compile_exp»);
                                                          App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v4»)]];
                                                       Var (Short «v6»)]]]; Con (SOME (Short «[]»)) []]]];
                                     Con (SOME (Short «List»))
                                       [App Opapp
                                          [App Opapp [Var (Short «backend_common_add_metadata»); Var (Short «v6»)];
                                           App Opapp [Var (Short «append»); Var (Short «v2»)]]]]; Var (Short «v1»)])])]))])])])) -/
def bvl_to_bvi_compile_single_v : v :=
  Closure (merge_env from_bvlProg_env_132 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
            Mat (Ident («namespace».Short (implode (lit "v10"))))
              [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                  Mat (Ident («namespace».Short (implode (lit "v8"))))
                    [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                        Let (some (implode (lit "v5")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_exps"))),
                                  Ident («namespace».Short (implode (lit "v12")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]])
                          (Mat (Ident («namespace».Short (implode (lit "v5"))))
                            [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                Mat (Ident («namespace».Short (implode (lit "v3"))))
                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                      Con none
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                                  Con (some («namespace».Short (implode (lit "List"))))
                                                    [Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con none
                                                            [App (Arith ast.Add IntT)
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "backend_common_bvl_num_stubs"))),
                                                                  App (Arith ast.Mul IntT)
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit
                                                                              "backend_common_bvl_to_bvi_namespaces"))),
                                                                      Ident («namespace».Short (implode (lit "v11")))]],
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v9"))),
                                                                  Con none
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "bvi_let_compile_exp"))),
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Long (implode (lit "List"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "hd")))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v4")))]],
                                                                      Ident («namespace».Short (implode (lit "v6")))]]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                              Con (some («namespace».Short (implode (lit "List"))))
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "backend_common_add_metadata"))),
                                                          Ident («namespace».Short (implode (lit "v6")))],
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "append"))),
                                                          Ident («namespace».Short (implode (lit "v2")))]]]],
                                          Ident («namespace».Short (implode (lit "v1")))])])]))])])]))

/- HOL4: from_bvlProg_env_133 = write «bvl_to_bvi_compile_single» bvl_to_bvi_compile_single_v from_bvlProg_env_132 -/
def from_bvlProg_env_133 : sem_env v :=
  write (implode (lit "bvl_to_bvi_compile_single")) bvl_to_bvi_compile_single_v from_bvlProg_env_132

/- HOL4: bvl_to_bvi_compile_list_v =
  Recclosure (merge_env from_bvlProg_env_133 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_to_bvi_compile_list»,«v10»,
      Fun «v9»
        (Mat (Var (Short «v9»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []]; Var (Short «v10»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
             Let (SOME «v6»)
               (App Opapp [App Opapp [Var (Short «bvl_to_bvi_compile_single»); Var (Short «v10»)]; Var (Short «v8»)])
               (Mat (Var (Short «v6»))
                  [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                    Let (SOME «v3»)
                      (App Opapp [App Opapp [Var (Short «bvl_to_bvi_compile_list»); Var (Short «v4»)]; Var (Short «v7»)])
                      (Mat (Var (Short «v3»))
                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                           Con NONE
                             [App Opapp [App Opapp [Var (Short «misc_smartappend»); Var (Short «v5»)]; Var (Short «v2»)];
                              Var (Short «v1»)])]))]))]))] «bvl_to_bvi_compile_list» -/
def bvl_to_bvi_compile_list_v : v :=
  Recclosure (merge_env from_bvlProg_env_133 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_to_bvi_compile_list"), implode (lit "v10"),
        Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "List"))))
                      [Con (some («namespace».Short (implode (lit "[]")))) []],
                    Ident («namespace».Short (implode (lit "v10")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Let (some (implode (lit "v6")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_single"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v8")))])
                  (Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Let (some (implode (lit "v3")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_list"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "v7")))])
                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                Con none
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                            Ident («namespace».Short (implode (lit "v5")))],
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v1")))])]))]))]))]
    (implode (lit "bvl_to_bvi_compile_list"))

/- HOL4: from_bvlProg_env_134 = write «bvl_to_bvi_compile_list» bvl_to_bvi_compile_list_v from_bvlProg_env_133 -/
def from_bvlProg_env_134 : sem_env v :=
  write (implode (lit "bvl_to_bvi_compile_list")) bvl_to_bvi_compile_list_v from_bvlProg_env_133

/- HOL4: bvl_to_bvi_alloc_glob_count_v =
  Recclosure (merge_env from_bvlProg_env_134 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_to_bvi_alloc_glob_count»,«v22»,
      Mat (Var (Short «v22»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v21»; Pvar «v20»],
          Mat (Var (Short «v20»))
            [(Pcon (SOME (Short «[]»)) [],
              Mat (Var (Short «v21»))
                [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],Lit (IntLit 0));
                 (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                  App (Arith Add IntT)
                    [App (Arith Add IntT)
                       [App Opapp
                          [Var (Short «bvl_to_bvi_alloc_glob_count»);
                           Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]];
                        App Opapp
                          [Var (Short «bvl_to_bvi_alloc_glob_count»);
                           Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]];
                     App Opapp
                       [Var (Short «bvl_to_bvi_alloc_glob_count»);
                        Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]);
                 (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],
                  App Opapp
                    [Var (Short «bvl_to_bvi_alloc_glob_count»);
                     Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v6»)]]);
                 (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],
                  App Opapp
                    [Var (Short «bvl_to_bvi_alloc_glob_count»);
                     Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]]);
                 (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],
                  App (Arith Add IntT)
                    [App Opapp
                       [Var (Short «bvl_to_bvi_alloc_glob_count»);
                        Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []]];
                     App Opapp
                       [Var (Short «bvl_to_bvi_alloc_glob_count»);
                        Con (SOME (Short «::»)) [Var (Short «v8»); Con (SOME (Short «[]»)) []]]]);
                 (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],
                  App Opapp
                    [Var (Short «bvl_to_bvi_alloc_glob_count»);
                     Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]);
                 (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                  App Opapp [Var (Short «bvl_to_bvi_alloc_glob_count»); Var (Short «v11»)]);
                 (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v15»; Pvar «v14»],Lit (IntLit 0));
                 (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v17»; Pvar «v16»],
                  If
                    (App Equality
                       [Var (Short «v17»);
                        Con (SOME (Long «explorerProg» (Short «Globop»)))
                          [Con (SOME (Long «explorerProg» (Short «Allocglobal»))) []]])
                    (App (Arith Add IntT)
                       [Lit (IntLit 1); App Opapp [Var (Short «bvl_to_bvi_alloc_glob_count»); Var (Short «v16»)]])
                    (App Opapp [Var (Short «bvl_to_bvi_alloc_glob_count»); Var (Short «v16»)]))]);
             (Pcon (SOME (Short «::»)) [Pvar «v19»; Pvar «v18»],
              App (Arith Add IntT)
                [App Opapp
                   [Var (Short «bvl_to_bvi_alloc_glob_count»);
                    Con (SOME (Short «::»)) [Var (Short «v21»); Con (SOME (Short «[]»)) []]];
                 App Opapp
                   [Var (Short «bvl_to_bvi_alloc_glob_count»);
                    Con (SOME (Short «::»)) [Var (Short «v19»); Var (Short «v18»)]]])])])] «bvl_to_bvi_alloc_glob_count» -/
def bvl_to_bvi_alloc_glob_count_v : v :=
  Recclosure (merge_env from_bvlProg_env_134 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_to_bvi_alloc_glob_count"), implode (lit "v22"),
        Mat (Ident («namespace».Short (implode (lit "v22"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0))),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
              Mat (Ident («namespace».Short (implode (lit "v20"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v21"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_1")))))
                            [Pvar (implode (lit "v1"))],
                          Lit (IntLit (int_of_num 0))),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "If_2")))))
                            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                          App (Arith ast.Add IntT)
                            [App (Arith ast.Add IntT)
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_bvi_alloc_glob_count"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_bvi_alloc_glob_count"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v3"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_to_bvi_alloc_glob_count"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_1")))))
                            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "bvl_to_bvi_alloc_glob_count"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Ident («namespace».Short (implode (lit "v6")))]]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Raise_2")))))
                            [Pvar (implode (lit "v7"))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "bvl_to_bvi_alloc_glob_count"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Handle_1")))))
                            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                          App (Arith ast.Add IntT)
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_to_bvi_alloc_glob_count"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v9"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_to_bvi_alloc_glob_count"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v8"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tick_2")))))
                            [Pvar (implode (lit "v10"))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "bvl_to_bvi_alloc_glob_count"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v10"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Call_2")))))
                            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "bvl_to_bvi_alloc_glob_count"))),
                              Ident («namespace».Short (implode (lit "v11")))]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Force_1")))))
                            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                          Lit (IntLit (int_of_num 0))),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                          If
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v17"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Globop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Allocglobal")))))
                                      []]])
                            (App (Arith ast.Add IntT)
                              [Lit (IntLit (int_of_num 1)),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "bvl_to_bvi_alloc_glob_count"))),
                                    Ident («namespace».Short (implode (lit "v16")))]])
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "bvl_to_bvi_alloc_glob_count"))),
                                Ident («namespace».Short (implode (lit "v16")))]))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                    App (Arith ast.Add IntT)
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvl_to_bvi_alloc_glob_count"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v21"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "bvl_to_bvi_alloc_glob_count"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v19"))),
                                Ident («namespace».Short (implode (lit "v18")))]]])])])]
    (implode (lit "bvl_to_bvi_alloc_glob_count"))

/- HOL4: from_bvlProg_env_135 = write «bvl_to_bvi_alloc_glob_count» bvl_to_bvi_alloc_glob_count_v from_bvlProg_env_134 -/
def from_bvlProg_env_135 : sem_env v :=
  write (implode (lit "bvl_to_bvi_alloc_glob_count")) bvl_to_bvi_alloc_glob_count_v from_bvlProg_env_134

/- HOL4: PAIR_TYPE NUM BVI_EXP_TYPE AllocGlobal_code bvl_to_bvi_allocglobal_code_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_135 (merge_env from_bviProg_env_21 init_env))
      (Con NONE
         [Lit (IntLit 1);
          Con (SOME (Long «explorerProg» (Short «Let_2»)))
            [Con (SOME (Short «::»))
               [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                  [Con (SOME (Long «explorerProg» (Short «Globop»)))
                     [Con (SOME (Long «explorerProg» (Short «Globalsptr»))) []]; Con (SOME (Short «[]»)) []];
                Con (SOME (Short «[]»)) []];
             Con (SOME (Long «explorerProg» (Short «Let_2»)))
               [Con (SOME (Short «::»))
                  [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                     [Con (SOME (Long «explorerProg» (Short «Memop»)))
                        [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                           [Con (SOME (Long «explorerProg» (Short «Intop»)))
                              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                            Con (SOME (Short «[]»)) []];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                            Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []];
                Con (SOME (Long «explorerProg» (Short «Let_2»)))
                  [Con (SOME (Short «::»))
                     [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                        [Con (SOME (Long «explorerProg» (Short «Intop»)))
                           [Con (SOME (Long «explorerProg» (Short «Add_2»))) []];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                               Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []];
                   Con (SOME (Long «explorerProg» (Short «Let_2»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                           [Con (SOME (Long «explorerProg» (Short «Memop»)))
                              [Con (SOME (Long «explorerProg» (Short «Length»))) []];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                               Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []];
                      Con (SOME (Long «explorerProg» (Short «Let_2»)))
                        [Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                              [Con (SOME (Long «explorerProg» (Short «Memop»)))
                                 [Con (SOME (Long «explorerProg» (Short «Update»))) []];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                       [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                          [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                        Con (SOME (Short «[]»)) []];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 3)];
                                        Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []];
                         Con (SOME (Long «explorerProg» (Short «If_3»)))
                           [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                              [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                 [Con (SOME (Long «explorerProg» (Short «Less_2»))) []];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                                     Con (SOME (Short «[]»)) []]]];
                            Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                            Con (SOME (Long «explorerProg» (Short «Let_2»)))
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                    [Con (SOME (Long «explorerProg» (Short «Memop»)))
                                       [Con (SOME (Long «explorerProg» (Short «Refarray»))) []];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                          [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                             [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                           Con (SOME (Short «[]»)) []];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                             [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                                [Con (SOME (Long «explorerProg» (Short «Add_2»))) []];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                                                    Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]];
                                  Con (SOME (Short «[]»)) []];
                               Con (SOME (Long «explorerProg» (Short «Let_2»)))
                                 [Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                       [Con (SOME (Long «explorerProg» (Short «Globop»)))
                                          [Con (SOME (Long «explorerProg» (Short «Setglobalsptr»))) []];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                                           Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []];
                                  Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                    [Con (SOME (Long «explorerProg» (Short «Memop»)))
                                       [Con (SOME (Long «explorerProg» (Short «Copyword»)))
                                          [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                          [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                             [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                           Con (SOME (Short «[]»)) []];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 3)];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                                   [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                                      [Con (SOME (Long «explorerProg» (Short «Const_2»)))
                                                         [Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []];
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 6)];
                                                    Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]])
      (build_state (refs ++ refs') po') bvl_to_bvi_allocglobal_code_v ∧
    (no_change_refs
       (Con NONE
          [Lit (IntLit 1);
           Con (SOME (Long «explorerProg» (Short «Let_2»)))
             [Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                   [Con (SOME (Long «explorerProg» (Short «Globop»)))
                      [Con (SOME (Long «explorerProg» (Short «Globalsptr»))) []]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Short «[]»)) []];
              Con (SOME (Long «explorerProg» (Short «Let_2»)))
                [Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                      [Con (SOME (Long «explorerProg» (Short «Memop»)))
                         [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                            [Con (SOME (Long «explorerProg» (Short «Intop»)))
                               [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                             Con (SOME (Short «[]»)) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                             Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Long «explorerProg» (Short «Let_2»)))
                   [Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                         [Con (SOME (Long «explorerProg» (Short «Intop»)))
                            [Con (SOME (Long «explorerProg» (Short «Add_2»))) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                                Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []];
                    Con (SOME (Long «explorerProg» (Short «Let_2»)))
                      [Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                            [Con (SOME (Long «explorerProg» (Short «Memop»)))
                               [Con (SOME (Long «explorerProg» (Short «Length»))) []];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                                Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []];
                       Con (SOME (Long «explorerProg» (Short «Let_2»)))
                         [Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                               [Con (SOME (Long «explorerProg» (Short «Memop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Update»))) []];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                        [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                           [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                         Con (SOME (Short «[]»)) []];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 3)];
                                         Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []];
                          Con (SOME (Long «explorerProg» (Short «If_3»)))
                            [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                               [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Less_2»))) []];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                                      Con (SOME (Short «[]»)) []]]];
                             Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                             Con (SOME (Long «explorerProg» (Short «Let_2»)))
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                     [Con (SOME (Long «explorerProg» (Short «Memop»)))
                                        [Con (SOME (Long «explorerProg» (Short «Refarray»))) []];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                           [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                            Con (SOME (Short «[]»)) []];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                              [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                                 [Con (SOME (Long «explorerProg» (Short «Add_2»))) []];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                                                     Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Long «explorerProg» (Short «Let_2»)))
                                  [Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                        [Con (SOME (Long «explorerProg» (Short «Globop»)))
                                           [Con (SOME (Long «explorerProg» (Short «Setglobalsptr»))) []];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                                            Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []];
                                   Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                     [Con (SOME (Long «explorerProg» (Short «Memop»)))
                                        [Con (SOME (Long «explorerProg» (Short «Copyword»)))
                                           [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                           [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                            Con (SOME (Short «[]»)) []];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 3)];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                                    [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                                       [Con (SOME (Long «explorerProg» (Short «Const_2»)))
                                                          [Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 6)];
                                                     Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def bvl_to_bvi_allocglobal_code_v : v := (HOL.Aux.specPick fun x => PAIR_TYPE NUM BVI_EXP_TYPE AllocGlobal_code x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_135 (merge_env from_bviProg_env_21 init_env))
          (Con none
            [Lit (IntLit (int_of_num 1)),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Op_1")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Globop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Globalsptr")))))
                                []],
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_1")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Memop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "El_1")))))
                                    []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Intop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Const_2")))))
                                            [Lit (IntLit (int_of_num 0))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_2")))))
                                        [Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Let_2")))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_1")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Intop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Add_2")))))
                                        []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_2")))))
                                        [Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_2")))))
                                            [Lit (IntLit (int_of_num 2))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_2")))))
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Memop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Length")))))
                                            []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_2")))))
                                            [Lit (IntLit (int_of_num 2))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_2")))))
                                [Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_1")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Memop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Update")))))
                                                []],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Var_2")))))
                                                [Lit (IntLit (int_of_num 1))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Op_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Intop")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Const_2")))))
                                                            [Lit (IntLit (int_of_num 0))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Var_2")))))
                                                        [Lit (IntLit (int_of_num 3))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "If_3")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_1")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Intop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Less_2")))))
                                                []],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Var_2")))))
                                                [Lit (IntLit (int_of_num 1))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_2")))))
                                                    [Lit (IntLit (int_of_num 2))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_2")))))
                                        [Lit (IntLit (int_of_num 0))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_2")))))
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Op_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Memop")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Refarray")))))
                                                        []],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Op_1")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Intop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Const_2")))))
                                                                [Lit (IntLit (int_of_num 0))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_1")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Intop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Add_2")))))
                                                                    []],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Var_2")))))
                                                                    [Lit (IntLit (int_of_num 2))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Var_2")))))
                                                                        [Lit (IntLit (int_of_num 2))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []]]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Let_2")))))
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Op_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Globop")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Setglobalsptr")))))
                                                            []],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Var_2")))))
                                                            [Lit (IntLit (int_of_num 0))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Op_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Memop")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Copyword")))))
                                                        [App (Test (Compare Lt) IntT)
                                                            [Lit (IntLit (int_of_num 0)),
                                                              Lit (IntLit (int_of_num 0))]]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Op_1")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Intop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Const_2")))))
                                                                [Lit (IntLit (int_of_num 0))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Var_2")))))
                                                            [Lit (IntLit (int_of_num 1))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Var_2")))))
                                                                [Lit (IntLit (int_of_num 3))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Op_1")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Intop")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Const_2")))))
                                                                            [Lit (IntLit (int_of_num 0))]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Var_2")))))
                                                                        [Lit (IntLit (int_of_num 6))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]]]]]]]]]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con none
              [Lit (IntLit (int_of_num 1)),
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op_1")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Globop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Globalsptr")))))
                                  []],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "El_1")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Intop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 0))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Let_2")))))
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_1")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Intop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Add_2")))))
                                          []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_2")))))
                                              [Lit (IntLit (int_of_num 2))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_2")))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Memop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Length")))))
                                              []],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_2")))))
                                              [Lit (IntLit (int_of_num 2))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_2")))))
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op_1")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Memop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Update")))))
                                                  []],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_2")))))
                                                  [Lit (IntLit (int_of_num 1))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_1")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Intop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Const_2")))))
                                                              [Lit (IntLit (int_of_num 0))]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Var_2")))))
                                                          [Lit (IntLit (int_of_num 3))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "If_3")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op_1")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Intop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Less_2")))))
                                                  []],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_2")))))
                                                  [Lit (IntLit (int_of_num 1))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Var_2")))))
                                                      [Lit (IntLit (int_of_num 2))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Lit (IntLit (int_of_num 0))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Let_2")))))
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Op_1")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Memop")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Refarray")))))
                                                          []],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Op_1")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Intop")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Const_2")))))
                                                                  [Lit (IntLit (int_of_num 0))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Op_1")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Intop")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Add_2")))))
                                                                      []],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Var_2")))))
                                                                      [Lit (IntLit (int_of_num 2))],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Var_2")))))
                                                                          [Lit (IntLit (int_of_num 2))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Let_2")))))
                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_1")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Globop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short
                                                                    (implode (lit "Setglobalsptr")))))
                                                              []],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Var_2")))))
                                                              [Lit (IntLit (int_of_num 0))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Op_1")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Memop")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Copyword")))))
                                                          [App (Test (Compare Lt) IntT)
                                                              [Lit (IntLit (int_of_num 0)),
                                                                Lit (IntLit (int_of_num 0))]]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Op_1")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Intop")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Const_2")))))
                                                                  [Lit (IntLit (int_of_num 0))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Var_2")))))
                                                              [Lit (IntLit (int_of_num 1))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Var_2")))))
                                                                  [Lit (IntLit (int_of_num 3))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Op_1")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Intop")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Const_2")))))
                                                                              [Lit (IntLit (int_of_num 0))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Var_2")))))
                                                                          [Lit (IntLit (int_of_num 6))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]]]]]]]]]]]]]]) →
          refs' = [])).val

/- HOL4: from_bvlProg_env_136 = write «bvl_to_bvi_allocglobal_code» bvl_to_bvi_allocglobal_code_v from_bvlProg_env_135 -/
def from_bvlProg_env_136 : sem_env v :=
  write (implode (lit "bvl_to_bvi_allocglobal_code")) bvl_to_bvi_allocglobal_code_v from_bvlProg_env_135

/- HOL4: NUM InitGlobals_max bvl_to_bvi_initglobals_max_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_136 (merge_env from_bviProg_env_21 init_env))
      (Lit (IntLit 10000)) (build_state (refs ++ refs') po') bvl_to_bvi_initglobals_max_v ∧
    (no_change_refs (Lit (IntLit 10000)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def bvl_to_bvi_initglobals_max_v : v := (HOL.Aux.specPick fun x => NUM InitGlobals_max x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_136 (merge_env from_bviProg_env_21 init_env))
          (Lit (IntLit (int_of_num 10000))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 10000))) → refs' = [])).val

/- HOL4: from_bvlProg_env_137 = write «bvl_to_bvi_initglobals_max» bvl_to_bvi_initglobals_max_v from_bvlProg_env_136 -/
def from_bvlProg_env_137 : sem_env v :=
  write (implode (lit "bvl_to_bvi_initglobals_max")) bvl_to_bvi_initglobals_max_v from_bvlProg_env_136

/- HOL4: bvl_to_bvi_initglobals_code_v =
  Closure (merge_env from_bvlProg_env_137 (merge_env from_bviProg_env_21 init_env)) «v3»
    (Fun «v2»
       (Con NONE
          [Lit (IntLit 0);
           Let (SOME «v1»)
             (App Opapp
                [App Opapp
                   [Var (Short «min»); App Opapp [App Opapp [Var (Short «max»); Var (Short «v2»)]; Lit (IntLit 1)]];
                 Var (Short «bvl_to_bvi_initglobals_max»)])
             (Con (SOME (Long «explorerProg» (Short «Let_2»)))
                [Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                      [Con (SOME (Long «explorerProg» (Short «Memop»)))
                         [Con (SOME (Long «explorerProg» (Short «Refarray»))) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                            [Con (SOME (Long «explorerProg» (Short «Intop»)))
                               [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                             Con (SOME (Short «[]»)) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                               [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Var (Short «v1»)]];
                                Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Long «explorerProg» (Short «Let_2»)))
                   [Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                         [Con (SOME (Long «explorerProg» (Short «Memop»)))
                            [Con (SOME (Long «explorerProg» (Short «Update»))) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                               [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                                Con (SOME (Short «[]»)) []];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                  [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                                   Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []];
                    Con (SOME (Long «explorerProg» (Short «Let_2»)))
                      [Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                            [Con (SOME (Long «explorerProg» (Short «Globop»)))
                               [Con (SOME (Long «explorerProg» (Short «Setglobalsptr»))) []];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                                Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []];
                       Con (SOME (Long «explorerProg» (Short «Call_3»)))
                         [Lit (IntLit 0); Con (SOME (Short «Some»)) [Var (Short «v3»)]; Con (SOME (Short «[]»)) [];
                          Con (SOME (Short «Some»)) [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)]]]]]])])) -/
def bvl_to_bvi_initglobals_code_v : v :=
  Closure (merge_env from_bvlProg_env_137 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Con none
        [Lit (IntLit (int_of_num 0)),
          Let (some (implode (lit "v1")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "min"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "max"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Lit (IntLit (int_of_num 1))]],
                Ident («namespace».Short (implode (lit "bvl_to_bvi_initglobals_max")))])
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
              [Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Refarray")))))
                              []],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Intop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 0))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_1")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Intop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [Ident («namespace».Short (implode (lit "v1")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op_1")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Memop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Update")))))
                                  []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_1")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Intop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [Lit (IntLit (int_of_num 1))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Intop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 0))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Globop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Setglobalsptr")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_2")))))
                                      [Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Call_3")))))
                          [Lit (IntLit (int_of_num 0)),
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Ident («namespace».Short (implode (lit "v3")))],
                            Con (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_2")))))
                                  [Lit (IntLit (int_of_num 0))]]]]]])]))

/- HOL4: from_bvlProg_env_138 = write «bvl_to_bvi_initglobals_code» bvl_to_bvi_initglobals_code_v from_bvlProg_env_137 -/
def from_bvlProg_env_138 : sem_env v :=
  write (implode (lit "bvl_to_bvi_initglobals_code")) bvl_to_bvi_initglobals_code_v from_bvlProg_env_137

/- HOL4: PAIR_TYPE NUM BVI_EXP_TYPE ListLength_code bvl_to_bvi_listlength_code_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_138 (merge_env from_bviProg_env_21 init_env))
      (Con NONE
         [Lit (IntLit 3);
          Con (SOME (Long «explorerProg» (Short «If_3»)))
            [Con (SOME (Long «explorerProg» (Short «Op_1»)))
               [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                  [Con (SOME (Long «explorerProg» (Short «Tagleneq_1»)))
                     [Var (Short «backend_common_nil_tag»); Lit (IntLit 0)]];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
             Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
             Con (SOME (Long «explorerProg» (Short «Call_3»)))
               [Lit (IntLit 0); Con (SOME (Short «Some»)) [Var (Short «bvl_to_bvi_listlength_location»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                     [Con (SOME (Long «explorerProg» (Short «Memop»)))
                        [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                           [Con (SOME (Long «explorerProg» (Short «Intop»)))
                              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                            Con (SOME (Short «[]»)) []];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                            Con (SOME (Short «[]»)) []]]];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                        [Con (SOME (Long «explorerProg» (Short «Intop»)))
                           [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                              [Con (SOME (Long «explorerProg» (Short «Smalladd»))) []]];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                    [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                       [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                                     Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)]; Con (SOME (Short «[]»)) []]]];
                Con (SOME (Short «None»)) []]]]) (build_state (refs ++ refs') po') bvl_to_bvi_listlength_code_v ∧
    (no_change_refs
       (Con NONE
          [Lit (IntLit 3);
           Con (SOME (Long «explorerProg» (Short «If_3»)))
             [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                   [Con (SOME (Long «explorerProg» (Short «Tagleneq_1»)))
                      [Var (Short «backend_common_nil_tag»); Lit (IntLit 0)]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
              Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
              Con (SOME (Long «explorerProg» (Short «Call_3»)))
                [Lit (IntLit 0); Con (SOME (Short «Some»)) [Var (Short «bvl_to_bvi_listlength_location»)];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                      [Con (SOME (Long «explorerProg» (Short «Memop»)))
                         [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                            [Con (SOME (Long «explorerProg» (Short «Intop»)))
                               [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                             Con (SOME (Short «[]»)) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                             Con (SOME (Short «[]»)) []]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                         [Con (SOME (Long «explorerProg» (Short «Intop»)))
                            [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                               [Con (SOME (Long «explorerProg» (Short «Smalladd»))) []]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                     [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                        [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                                      Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)]; Con (SOME (Short «[]»)) []]]];
                 Con (SOME (Short «None»)) []]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def bvl_to_bvi_listlength_code_v : v := (HOL.Aux.specPick fun x => PAIR_TYPE NUM BVI_EXP_TYPE ListLength_code x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_138 (merge_env from_bviProg_env_21 init_env))
          (Con none
            [Lit (IntLit (int_of_num 3)),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Blockop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tagleneq_1")))))
                            [Ident («namespace».Short (implode (lit "backend_common_nil_tag"))),
                              Lit (IntLit (int_of_num 0))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_2")))))
                            [Lit (IntLit (int_of_num 0))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                    [Lit (IntLit (int_of_num 1))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                    [Lit (IntLit (int_of_num 0)),
                      Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "bvl_to_bvi_listlength_location")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_1")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Memop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "El_1")))))
                                    []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Intop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Const_2")))))
                                            [Lit (IntLit (int_of_num 1))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_2")))))
                                        [Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_1")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Intop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Smallnum")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Smalladd")))))
                                            []]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_2")))))
                                        [Lit (IntLit (int_of_num 2))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_2")))))
                                            [Lit (IntLit (int_of_num 1))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Op_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Intop")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Lit (IntLit (int_of_num 1))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_2")))))
                                    [Lit (IntLit (int_of_num 2))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                      Con (some («namespace».Short (implode (lit "None")))) []]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con none
              [Lit (IntLit (int_of_num 3)),
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tagleneq_1")))))
                              [Ident («namespace».Short (implode (lit "backend_common_nil_tag"))),
                                Lit (IntLit (int_of_num 0))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_2")))))
                              [Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                      [Lit (IntLit (int_of_num 1))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Call_3")))))
                      [Lit (IntLit (int_of_num 0)),
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [Ident («namespace».Short (implode (lit "bvl_to_bvi_listlength_location")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "El_1")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Intop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 1))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_1")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Intop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Smallnum")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Smalladd")))))
                                              []]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Lit (IntLit (int_of_num 2))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_2")))))
                                              [Lit (IntLit (int_of_num 1))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Op_1")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Intop")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Const_2")))))
                                                          [Lit (IntLit (int_of_num 1))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_2")))))
                                      [Lit (IntLit (int_of_num 2))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Short (implode (lit "None")))) []]]]) →
          refs' = [])).val

/- HOL4: from_bvlProg_env_139 = write «bvl_to_bvi_listlength_code» bvl_to_bvi_listlength_code_v from_bvlProg_env_138 -/
def from_bvlProg_env_139 : sem_env v :=
  write (implode (lit "bvl_to_bvi_listlength_code")) bvl_to_bvi_listlength_code_v from_bvlProg_env_138

/- HOL4: PAIR_TYPE NUM BVI_EXP_TYPE FromListByte_code bvl_to_bvi_fromlistbyte_code_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_139 (merge_env from_bviProg_env_21 init_env))
      (Con NONE
         [Lit (IntLit 3);
          Con (SOME (Long «explorerProg» (Short «If_3»)))
            [Con (SOME (Long «explorerProg» (Short «Op_1»)))
               [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                  [Con (SOME (Long «explorerProg» (Short «Tagleneq_1»)))
                     [Var (Short «backend_common_nil_tag»); Lit (IntLit 0)]];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
             Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
             Con (SOME (Long «explorerProg» (Short «Let_2»)))
               [Con (SOME (Short «::»))
                  [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                     [Con (SOME (Long «explorerProg» (Short «Memop»)))
                        [Con (SOME (Long «explorerProg» (Short «Updatebyte»))) []];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                           [Con (SOME (Long «explorerProg» (Short «Memop»)))
                              [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                 [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                    [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                  Con (SOME (Short «[]»)) []];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                                  Con (SOME (Short «[]»)) []]]];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                               Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []];
                Con (SOME (Long «explorerProg» (Short «Call_3»)))
                  [Lit (IntLit 0); Con (SOME (Short «Some»)) [Var (Short «bvl_to_bvi_fromlistbyte_location»)];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                        [Con (SOME (Long «explorerProg» (Short «Memop»)))
                           [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                              [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                 [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                               Con (SOME (Short «[]»)) []];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                               Con (SOME (Short «[]»)) []]]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                           [Con (SOME (Long «explorerProg» (Short «Intop»)))
                              [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                                 [Con (SOME (Long «explorerProg» (Short «Smalladd»))) []]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 3)];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                       [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                          [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                                        Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]]];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 3)];
                            Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «None»)) []]]]])
      (build_state (refs ++ refs') po') bvl_to_bvi_fromlistbyte_code_v ∧
    (no_change_refs
       (Con NONE
          [Lit (IntLit 3);
           Con (SOME (Long «explorerProg» (Short «If_3»)))
             [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                   [Con (SOME (Long «explorerProg» (Short «Tagleneq_1»)))
                      [Var (Short «backend_common_nil_tag»); Lit (IntLit 0)]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
              Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
              Con (SOME (Long «explorerProg» (Short «Let_2»)))
                [Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                      [Con (SOME (Long «explorerProg» (Short «Memop»)))
                         [Con (SOME (Long «explorerProg» (Short «Updatebyte»))) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                            [Con (SOME (Long «explorerProg» (Short «Memop»)))
                               [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                  [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                                   Con (SOME (Short «[]»)) []]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                                Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Long «explorerProg» (Short «Call_3»)))
                   [Lit (IntLit 0); Con (SOME (Short «Some»)) [Var (Short «bvl_to_bvi_fromlistbyte_location»)];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                         [Con (SOME (Long «explorerProg» (Short «Memop»)))
                            [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                               [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                                Con (SOME (Short «[]»)) []];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                                Con (SOME (Short «[]»)) []]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                            [Con (SOME (Long «explorerProg» (Short «Intop»)))
                               [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                                  [Con (SOME (Long «explorerProg» (Short «Smalladd»))) []]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 3)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                        [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                           [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                                         Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 3)];
                             Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «None»)) []]]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def bvl_to_bvi_fromlistbyte_code_v : v := (HOL.Aux.specPick fun x => PAIR_TYPE NUM BVI_EXP_TYPE FromListByte_code x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_139 (merge_env from_bviProg_env_21 init_env))
          (Con none
            [Lit (IntLit (int_of_num 3)),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Blockop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tagleneq_1")))))
                            [Ident («namespace».Short (implode (lit "backend_common_nil_tag"))),
                              Lit (IntLit (int_of_num 0))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_2")))))
                            [Lit (IntLit (int_of_num 0))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                    [Lit (IntLit (int_of_num 2))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_1")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Memop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Updatebyte")))))
                                    []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Memop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "El_1")))))
                                            []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Op_1")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Intop")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Const_2")))))
                                                    [Lit (IntLit (int_of_num 0))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Var_2")))))
                                                [Lit (IntLit (int_of_num 0))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_2")))))
                                        [Lit (IntLit (int_of_num 1))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_2")))))
                                            [Lit (IntLit (int_of_num 2))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Call_3")))))
                        [Lit (IntLit (int_of_num 0)),
                          Con (some («namespace».Short (implode (lit "Some"))))
                            [Ident («namespace».Short (implode (lit "bvl_to_bvi_fromlistbyte_location")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_1")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Memop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "El_1")))))
                                        []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_1")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Intop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Const_2")))))
                                                [Lit (IntLit (int_of_num 1))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_2")))))
                                            [Lit (IntLit (int_of_num 1))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Intop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Smallnum")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Smalladd")))))
                                                []]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_2")))))
                                            [Lit (IntLit (int_of_num 3))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Var_2")))))
                                                [Lit (IntLit (int_of_num 2))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Op_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Intop")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Const_2")))))
                                                            [Lit (IntLit (int_of_num 1))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_2")))))
                                        [Lit (IntLit (int_of_num 3))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Short (implode (lit "None")))) []]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con none
              [Lit (IntLit (int_of_num 3)),
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tagleneq_1")))))
                              [Ident («namespace».Short (implode (lit "backend_common_nil_tag"))),
                                Lit (IntLit (int_of_num 0))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_2")))))
                              [Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                      [Lit (IntLit (int_of_num 2))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Updatebyte")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Memop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "El_1")))))
                                              []],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Op_1")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Intop")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Const_2")))))
                                                      [Lit (IntLit (int_of_num 0))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_2")))))
                                                  [Lit (IntLit (int_of_num 0))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_2")))))
                                              [Lit (IntLit (int_of_num 2))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Call_3")))))
                          [Lit (IntLit (int_of_num 0)),
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Ident («namespace».Short (implode (lit "bvl_to_bvi_fromlistbyte_location")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_1")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Memop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "El_1")))))
                                          []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op_1")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Intop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Const_2")))))
                                                  [Lit (IntLit (int_of_num 1))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_2")))))
                                              [Lit (IntLit (int_of_num 1))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Intop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Smallnum")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Smalladd")))))
                                                  []]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_2")))))
                                              [Lit (IntLit (int_of_num 3))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_2")))))
                                                  [Lit (IntLit (int_of_num 2))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_1")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Intop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Const_2")))))
                                                              [Lit (IntLit (int_of_num 1))]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Lit (IntLit (int_of_num 3))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "None")))) []]]]]) →
          refs' = [])).val

/- HOL4: from_bvlProg_env_140 = write «bvl_to_bvi_fromlistbyte_code» bvl_to_bvi_fromlistbyte_code_v from_bvlProg_env_139 -/
def from_bvlProg_env_140 : sem_env v :=
  write (implode (lit "bvl_to_bvi_fromlistbyte_code")) bvl_to_bvi_fromlistbyte_code_v from_bvlProg_env_139

/- HOL4: PAIR_TYPE NUM BVI_EXP_TYPE ToListByte_code bvl_to_bvi_tolistbyte_code_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_140 (merge_env from_bviProg_env_21 init_env))
      (Con NONE
         [Lit (IntLit 3);
          Con (SOME (Long «explorerProg» (Short «If_3»)))
            [Con (SOME (Long «explorerProg» (Short «Op_1»)))
               [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                  [Con (SOME (Long «explorerProg» (Short «Equalconst»)))
                     [Con (SOME (Long «explorerProg» (Short «Int_1»))) [Lit (IntLit 0)]]];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
             Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
             Con (SOME (Long «explorerProg» (Short «Let_2»)))
               [Con (SOME (Short «::»))
                  [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                     [Con (SOME (Long «explorerProg» (Short «Intop»)))
                        [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                           [Con (SOME (Long «explorerProg» (Short «Smallsub»))) []]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                              [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                 [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                               Con (SOME (Short «[]»)) []];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                               Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []];
                Con (SOME (Long «explorerProg» (Short «Let_2»)))
                  [Con (SOME (Short «::»))
                     [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                        [Con (SOME (Long «explorerProg» (Short «Memop»)))
                           [Con (SOME (Long «explorerProg» (Short «Derefbyte»))) []];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 3)];
                               Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []];
                   Con (SOME (Long «explorerProg» (Short «Call_3»)))
                     [Lit (IntLit 0); Con (SOME (Short «Some»)) [Var (Short «bvl_to_bvi_tolistbyte_location»)];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                           [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                              [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Lit (IntLit 0)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                                  Con (SOME (Short «[]»)) []]]];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 4)];
                               Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «None»)) []]]]]])
      (build_state (refs ++ refs') po') bvl_to_bvi_tolistbyte_code_v ∧
    (no_change_refs
       (Con NONE
          [Lit (IntLit 3);
           Con (SOME (Long «explorerProg» (Short «If_3»)))
             [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                   [Con (SOME (Long «explorerProg» (Short «Equalconst»)))
                      [Con (SOME (Long «explorerProg» (Short «Int_1»))) [Lit (IntLit 0)]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
              Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
              Con (SOME (Long «explorerProg» (Short «Let_2»)))
                [Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                      [Con (SOME (Long «explorerProg» (Short «Intop»)))
                         [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                            [Con (SOME (Long «explorerProg» (Short «Smallsub»))) []]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                               [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                                Con (SOME (Short «[]»)) []];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                                Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Long «explorerProg» (Short «Let_2»)))
                   [Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                         [Con (SOME (Long «explorerProg» (Short «Memop»)))
                            [Con (SOME (Long «explorerProg» (Short «Derefbyte»))) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 3)];
                                Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []];
                    Con (SOME (Long «explorerProg» (Short «Call_3»)))
                      [Lit (IntLit 0); Con (SOME (Short «Some»)) [Var (Short «bvl_to_bvi_tolistbyte_location»)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                            [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                               [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Lit (IntLit 0)]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                                   Con (SOME (Short «[]»)) []]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 4)];
                                Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «None»)) []]]]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def bvl_to_bvi_tolistbyte_code_v : v := (HOL.Aux.specPick fun x => PAIR_TYPE NUM BVI_EXP_TYPE ToListByte_code x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_140 (merge_env from_bviProg_env_21 init_env))
          (Con none
            [Lit (IntLit (int_of_num 3)),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Blockop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Equalconst")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Int_1")))))
                                [Lit (IntLit (int_of_num 0))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_2")))))
                            [Lit (IntLit (int_of_num 1))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                    [Lit (IntLit (int_of_num 0))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_1")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Intop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Smallnum")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Smallsub")))))
                                        []]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_2")))))
                                    [Lit (IntLit (int_of_num 2))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_1")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Intop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Const_2")))))
                                                [Lit (IntLit (int_of_num 1))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_2")))))
                                            [Lit (IntLit (int_of_num 1))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Let_2")))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_1")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Memop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Derefbyte")))))
                                        []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_2")))))
                                        [Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_2")))))
                                            [Lit (IntLit (int_of_num 3))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Call_3")))))
                            [Lit (IntLit (int_of_num 0)),
                              Con (some («namespace».Short (implode (lit "Some"))))
                                [Ident («namespace».Short (implode (lit "bvl_to_bvi_tolistbyte_location")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Blockop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Cons_1")))))
                                            [Lit (IntLit (int_of_num 0))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_2")))))
                                            [Lit (IntLit (int_of_num 2))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Var_2")))))
                                                [Lit (IntLit (int_of_num 0))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_2")))))
                                        [Lit (IntLit (int_of_num 1))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_2")))))
                                            [Lit (IntLit (int_of_num 4))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              Con (some («namespace».Short (implode (lit "None")))) []]]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con none
              [Lit (IntLit (int_of_num 3)),
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Equalconst")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Int_1")))))
                                  [Lit (IntLit (int_of_num 0))]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_2")))))
                              [Lit (IntLit (int_of_num 1))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                      [Lit (IntLit (int_of_num 0))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Intop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Smallnum")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Smallsub")))))
                                          []]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_2")))))
                                      [Lit (IntLit (int_of_num 2))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op_1")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Intop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Const_2")))))
                                                  [Lit (IntLit (int_of_num 1))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_2")))))
                                              [Lit (IntLit (int_of_num 1))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Let_2")))))
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_1")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Memop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Derefbyte")))))
                                          []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_2")))))
                                              [Lit (IntLit (int_of_num 3))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Call_3")))))
                              [Lit (IntLit (int_of_num 0)),
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Ident («namespace».Short (implode (lit "bvl_to_bvi_tolistbyte_location")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Blockop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Cons_1")))))
                                              [Lit (IntLit (int_of_num 0))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_2")))))
                                              [Lit (IntLit (int_of_num 2))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_2")))))
                                                  [Lit (IntLit (int_of_num 0))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_2")))))
                                              [Lit (IntLit (int_of_num 4))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con (some («namespace».Short (implode (lit "None")))) []]]]]]) →
          refs' = [])).val

/- HOL4: from_bvlProg_env_141 = write «bvl_to_bvi_tolistbyte_code» bvl_to_bvi_tolistbyte_code_v from_bvlProg_env_140 -/
def from_bvlProg_env_141 : sem_env v :=
  write (implode (lit "bvl_to_bvi_tolistbyte_code")) bvl_to_bvi_tolistbyte_code_v from_bvlProg_env_140

/- HOL4: PAIR_TYPE NUM BVI_EXP_TYPE SumListLength_code bvl_to_bvi_sumlistlength_code_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_141 (merge_env from_bviProg_env_21 init_env))
      (Con NONE
         [Lit (IntLit 2);
          Con (SOME (Long «explorerProg» (Short «If_3»)))
            [Con (SOME (Long «explorerProg» (Short «Op_1»)))
               [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                  [Con (SOME (Long «explorerProg» (Short «Tagleneq_1»)))
                     [Var (Short «backend_common_nil_tag»); Lit (IntLit 0)]];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
             Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
             Con (SOME (Long «explorerProg» (Short «Call_3»)))
               [Lit (IntLit 0); Con (SOME (Short «Some»)) [Var (Short «bvl_to_bvi_sumlistlength_location»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                     [Con (SOME (Long «explorerProg» (Short «Memop»)))
                        [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                           [Con (SOME (Long «explorerProg» (Short «Intop»)))
                              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                            Con (SOME (Short «[]»)) []];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                            Con (SOME (Short «[]»)) []]]];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                        [Con (SOME (Long «explorerProg» (Short «Intop»)))
                           [Con (SOME (Long «explorerProg» (Short «Add_2»))) []];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                 [Con (SOME (Long «explorerProg» (Short «Memop»)))
                                    [Con (SOME (Long «explorerProg» (Short «Lengthbyte»))) []];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                       [Con (SOME (Long «explorerProg» (Short «Memop»)))
                                          [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                             [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                                [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                              Con (SOME (Short «[]»)) []];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                                              Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
                               Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
                Con (SOME (Short «None»)) []]]]) (build_state (refs ++ refs') po') bvl_to_bvi_sumlistlength_code_v ∧
    (no_change_refs
       (Con NONE
          [Lit (IntLit 2);
           Con (SOME (Long «explorerProg» (Short «If_3»)))
             [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                   [Con (SOME (Long «explorerProg» (Short «Tagleneq_1»)))
                      [Var (Short «backend_common_nil_tag»); Lit (IntLit 0)]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
              Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
              Con (SOME (Long «explorerProg» (Short «Call_3»)))
                [Lit (IntLit 0); Con (SOME (Short «Some»)) [Var (Short «bvl_to_bvi_sumlistlength_location»)];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                      [Con (SOME (Long «explorerProg» (Short «Memop»)))
                         [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                            [Con (SOME (Long «explorerProg» (Short «Intop»)))
                               [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                             Con (SOME (Short «[]»)) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                             Con (SOME (Short «[]»)) []]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                         [Con (SOME (Long «explorerProg» (Short «Intop»)))
                            [Con (SOME (Long «explorerProg» (Short «Add_2»))) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                  [Con (SOME (Long «explorerProg» (Short «Memop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Lengthbyte»))) []];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                        [Con (SOME (Long «explorerProg» (Short «Memop»)))
                                           [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                              [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                                 [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                               Con (SOME (Short «[]»)) []];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                                               Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
                                Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
                 Con (SOME (Short «None»)) []]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def bvl_to_bvi_sumlistlength_code_v : v := (HOL.Aux.specPick fun x => PAIR_TYPE NUM BVI_EXP_TYPE SumListLength_code x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_141 (merge_env from_bviProg_env_21 init_env))
          (Con none
            [Lit (IntLit (int_of_num 2)),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Blockop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tagleneq_1")))))
                            [Ident («namespace».Short (implode (lit "backend_common_nil_tag"))),
                              Lit (IntLit (int_of_num 0))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_2")))))
                            [Lit (IntLit (int_of_num 0))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                    [Lit (IntLit (int_of_num 1))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                    [Lit (IntLit (int_of_num 0)),
                      Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "bvl_to_bvi_sumlistlength_location")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_1")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Memop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "El_1")))))
                                    []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Intop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Const_2")))))
                                            [Lit (IntLit (int_of_num 1))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_2")))))
                                        [Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_1")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Intop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Add_2")))))
                                        []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_2")))))
                                        [Lit (IntLit (int_of_num 1))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Op_1")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Memop")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Lengthbyte")))))
                                                    []],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Op_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Memop")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "El_1")))))
                                                            []],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_1")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Intop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Const_2")))))
                                                                    [Lit (IntLit (int_of_num 0))]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Var_2")))))
                                                                [Lit (IntLit (int_of_num 0))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      Con (some («namespace».Short (implode (lit "None")))) []]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con none
              [Lit (IntLit (int_of_num 2)),
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tagleneq_1")))))
                              [Ident («namespace».Short (implode (lit "backend_common_nil_tag"))),
                                Lit (IntLit (int_of_num 0))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_2")))))
                              [Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                      [Lit (IntLit (int_of_num 1))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Call_3")))))
                      [Lit (IntLit (int_of_num 0)),
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [Ident («namespace».Short (implode (lit "bvl_to_bvi_sumlistlength_location")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "El_1")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Intop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 1))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_1")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Intop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Add_2")))))
                                          []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Op_1")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Memop")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Lengthbyte")))))
                                                      []],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_1")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Memop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "El_1")))))
                                                              []],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Op_1")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Intop")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Const_2")))))
                                                                      [Lit (IntLit (int_of_num 0))]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Var_2")))))
                                                                  [Lit (IntLit (int_of_num 0))],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        Con (some («namespace».Short (implode (lit "None")))) []]]]) →
          refs' = [])).val

/- HOL4: from_bvlProg_env_142 =
  write «bvl_to_bvi_sumlistlength_code» bvl_to_bvi_sumlistlength_code_v from_bvlProg_env_141 -/
def from_bvlProg_env_142 : sem_env v :=
  write (implode (lit "bvl_to_bvi_sumlistlength_code")) bvl_to_bvi_sumlistlength_code_v from_bvlProg_env_141

/- HOL4: PAIR_TYPE NUM BVI_EXP_TYPE ConcatByte_code bvl_to_bvi_concatbyte_code_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_142 (merge_env from_bviProg_env_21 init_env))
      (Con NONE
         [Lit (IntLit 3);
          Con (SOME (Long «explorerProg» (Short «If_3»)))
            [Con (SOME (Long «explorerProg» (Short «Op_1»)))
               [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                  [Con (SOME (Long «explorerProg» (Short «Tagleneq_1»)))
                     [Var (Short «backend_common_nil_tag»); Lit (IntLit 0)]];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
             Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
             Con (SOME (Long «explorerProg» (Short «Let_2»)))
               [Con (SOME (Short «::»))
                  [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                     [Con (SOME (Long «explorerProg» (Short «Memop»)))
                        [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                           [Con (SOME (Long «explorerProg» (Short «Intop»)))
                              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                            Con (SOME (Short «[]»)) []];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                            Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []];
                Con (SOME (Long «explorerProg» (Short «Let_2»)))
                  [Con (SOME (Short «::»))
                     [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                        [Con (SOME (Long «explorerProg» (Short «Memop»)))
                           [Con (SOME (Long «explorerProg» (Short «Lengthbyte»))) []];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                            Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []];
                   Con (SOME (Long «explorerProg» (Short «Let_2»)))
                     [Con (SOME (Short «::»))
                        [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                           [Con (SOME (Long «explorerProg» (Short «Memop»)))
                              [Con (SOME (Long «explorerProg» (Short «Copybyte»)))
                                 [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 3)];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 4)];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                          [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                             [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                           Con (SOME (Short «[]»)) []];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                                           Con (SOME (Short «[]»)) []]]]]]]; Con (SOME (Short «[]»)) []];
                      Con (SOME (Long «explorerProg» (Short «Call_3»)))
                        [Lit (IntLit 0); Con (SOME (Short «Some»)) [Var (Short «bvl_to_bvi_concatbyte_location»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                              [Con (SOME (Long «explorerProg» (Short «Memop»)))
                                 [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                    [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                       [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                                     Con (SOME (Short «[]»)) []];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 3)];
                                     Con (SOME (Short «[]»)) []]]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                 [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                    [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                                       [Con (SOME (Long «explorerProg» (Short «Smalladd»))) []]];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 5)];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 4)];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                                           Con (SOME (Short «[]»)) []]]]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 5)];
                                  Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «None»)) []]]]]]])
      (build_state (refs ++ refs') po') bvl_to_bvi_concatbyte_code_v ∧
    (no_change_refs
       (Con NONE
          [Lit (IntLit 3);
           Con (SOME (Long «explorerProg» (Short «If_3»)))
             [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                   [Con (SOME (Long «explorerProg» (Short «Tagleneq_1»)))
                      [Var (Short «backend_common_nil_tag»); Lit (IntLit 0)]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]];
              Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 2)];
              Con (SOME (Long «explorerProg» (Short «Let_2»)))
                [Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                      [Con (SOME (Long «explorerProg» (Short «Memop»)))
                         [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                            [Con (SOME (Long «explorerProg» (Short «Intop»)))
                               [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                             Con (SOME (Short «[]»)) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                             Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Long «explorerProg» (Short «Let_2»)))
                   [Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                         [Con (SOME (Long «explorerProg» (Short «Memop»)))
                            [Con (SOME (Long «explorerProg» (Short «Lengthbyte»))) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                             Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []];
                    Con (SOME (Long «explorerProg» (Short «Let_2»)))
                      [Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                            [Con (SOME (Long «explorerProg» (Short «Memop»)))
                               [Con (SOME (Long «explorerProg» (Short «Copybyte»)))
                                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 3)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 4)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                           [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                            Con (SOME (Short «[]»)) []];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                                            Con (SOME (Short «[]»)) []]]]]]]; Con (SOME (Short «[]»)) []];
                       Con (SOME (Long «explorerProg» (Short «Call_3»)))
                         [Lit (IntLit 0); Con (SOME (Short «Some»)) [Var (Short «bvl_to_bvi_concatbyte_location»)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                               [Con (SOME (Long «explorerProg» (Short «Memop»)))
                                  [Con (SOME (Long «explorerProg» (Short «El_1»))) []];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                     [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                        [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                                      Con (SOME (Short «[]»)) []];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 3)];
                                      Con (SOME (Short «[]»)) []]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                  [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                                        [Con (SOME (Long «explorerProg» (Short «Smalladd»))) []]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 5)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 4)];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1)];
                                            Con (SOME (Short «[]»)) []]]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 5)];
                                   Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «None»)) []]]]]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def bvl_to_bvi_concatbyte_code_v : v := (HOL.Aux.specPick fun x => PAIR_TYPE NUM BVI_EXP_TYPE ConcatByte_code x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_142 (merge_env from_bviProg_env_21 init_env))
          (Con none
            [Lit (IntLit (int_of_num 3)),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Blockop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tagleneq_1")))))
                            [Ident («namespace».Short (implode (lit "backend_common_nil_tag"))),
                              Lit (IntLit (int_of_num 0))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_2")))))
                            [Lit (IntLit (int_of_num 0))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                    [Lit (IntLit (int_of_num 2))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_1")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Memop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "El_1")))))
                                    []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Intop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Const_2")))))
                                            [Lit (IntLit (int_of_num 0))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_2")))))
                                        [Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Let_2")))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_1")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Memop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Lengthbyte")))))
                                        []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_2")))))
                                        [Lit (IntLit (int_of_num 0))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Con (some («namespace».Short (implode (lit "[]")))) []],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_2")))))
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Memop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Copybyte")))))
                                            [App (Test (Compare Lt) IntT)
                                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_2")))))
                                            [Lit (IntLit (int_of_num 3))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Var_2")))))
                                                [Lit (IntLit (int_of_num 4))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_2")))))
                                                    [Lit (IntLit (int_of_num 0))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Op_1")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Intop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Const_2")))))
                                                                [Lit (IntLit (int_of_num 0))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Var_2")))))
                                                            [Lit (IntLit (int_of_num 1))],
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_3")))))
                                [Lit (IntLit (int_of_num 0)),
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Ident («namespace».Short (implode (lit "bvl_to_bvi_concatbyte_location")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_1")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Memop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "El_1")))))
                                                []],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Op_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Intop")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Lit (IntLit (int_of_num 1))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_2")))))
                                                    [Lit (IntLit (int_of_num 3))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Op_1")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Intop")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Smallnum")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Smalladd")))))
                                                        []]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_2")))))
                                                    [Lit (IntLit (int_of_num 5))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Var_2")))))
                                                        [Lit (IntLit (int_of_num 4))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Var_2")))))
                                                            [Lit (IntLit (int_of_num 1))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Var_2")))))
                                                [Lit (IntLit (int_of_num 5))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  Con (some («namespace».Short (implode (lit "None")))) []]]]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con none
              [Lit (IntLit (int_of_num 3)),
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tagleneq_1")))))
                              [Ident («namespace».Short (implode (lit "backend_common_nil_tag"))),
                                Lit (IntLit (int_of_num 0))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_2")))))
                              [Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                      [Lit (IntLit (int_of_num 2))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "El_1")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Intop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 0))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Let_2")))))
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_1")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Memop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Lengthbyte")))))
                                          []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_2")))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Memop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Copybyte")))))
                                              [App (Test (Compare Lt) IntT)
                                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_2")))))
                                              [Lit (IntLit (int_of_num 3))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_2")))))
                                                  [Lit (IntLit (int_of_num 4))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Var_2")))))
                                                      [Lit (IntLit (int_of_num 0))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Op_1")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Intop")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Const_2")))))
                                                                  [Lit (IntLit (int_of_num 0))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Var_2")))))
                                                              [Lit (IntLit (int_of_num 1))],
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Call_3")))))
                                  [Lit (IntLit (int_of_num 0)),
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [Ident («namespace».Short (implode (lit "bvl_to_bvi_concatbyte_location")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op_1")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Memop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "El_1")))))
                                                  []],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Op_1")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Intop")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Const_2")))))
                                                          [Lit (IntLit (int_of_num 1))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Var_2")))))
                                                      [Lit (IntLit (int_of_num 3))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Op_1")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Intop")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Smallnum")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Smalladd")))))
                                                          []]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Var_2")))))
                                                      [Lit (IntLit (int_of_num 5))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Var_2")))))
                                                          [Lit (IntLit (int_of_num 4))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Var_2")))))
                                                              [Lit (IntLit (int_of_num 1))],
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_2")))))
                                                  [Lit (IntLit (int_of_num 5))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con (some («namespace».Short (implode (lit "None")))) []]]]]]]) →
          refs' = [])).val

/- HOL4: from_bvlProg_env_143 = write «bvl_to_bvi_concatbyte_code» bvl_to_bvi_concatbyte_code_v from_bvlProg_env_142 -/
def from_bvlProg_env_143 : sem_env v :=
  write (implode (lit "bvl_to_bvi_concatbyte_code")) bvl_to_bvi_concatbyte_code_v from_bvlProg_env_142

/- HOL4: bvl_to_bvi_stubs_v =
  Closure (merge_env from_bvlProg_env_143 (merge_env from_bviProg_env_21 init_env)) «v51»
    (Fun «v50»
       (Con (SOME (Short «::»))
          [Mat
             (Con NONE
                [Var (Long «from_stackProg» (Short «bvl_to_bvi_allocglobal_location»));
                 Con NONE [Var (Short «bvl_to_bvi_allocglobal_code»); Lit (StrLit «AllocGlobal»)]])
             [(Pcon NONE [Pvar «v7»; Pvar «v6»],
               Mat (Var (Short «v6»))
                 [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                   App Opapp
                     [Mat (Var (Short «v5»))
                        [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                          Fun «v1»
                            (Con NONE
                               [Var (Short «v7»);
                                Con NONE
                                  [Var (Short «v3»);
                                   Con NONE
                                     [Var (Short «v2»);
                                      Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                        [Var (Short «v1»);
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «explorerProg» (Short «Stub»))) [];
                                            Con (SOME (Short «[]»)) []]]]]]))]; Var (Short «v4»)])])];
           Con (SOME (Short «::»))
             [Mat
                (Con NONE
                   [Var (Long «from_stackProg» (Short «bvl_to_bvi_initglobals_location»));
                    Con NONE
                      [App Opapp
                         [App Opapp [Var (Short «bvl_to_bvi_initglobals_code»); Var (Short «v51»)]; Var (Short «v50»)];
                       Lit (StrLit «start»)]])
                [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                  Mat (Var (Short «v13»))
                    [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                      App Opapp
                        [Mat (Var (Short «v12»))
                           [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                             Fun «v8»
                               (Con NONE
                                  [Var (Short «v14»);
                                   Con NONE
                                     [Var (Short «v10»);
                                      Con NONE
                                        [Var (Short «v9»);
                                         Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                           [Var (Short «v8»);
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «explorerProg» (Short «Stub»))) [];
                                               Con (SOME (Short «[]»)) []]]]]]))]; Var (Short «v11»)])])];
              Con (SOME (Short «::»))
                [Mat
                   (Con NONE
                      [Var (Short «bvl_to_bvi_listlength_location»);
                       Con NONE [Var (Short «bvl_to_bvi_listlength_code»); Lit (StrLit «ListLength»)]])
                   [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                     Mat (Var (Short «v20»))
                       [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                         App Opapp
                           [Mat (Var (Short «v19»))
                              [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                Fun «v15»
                                  (Con NONE
                                     [Var (Short «v21»);
                                      Con NONE
                                        [Var (Short «v17»);
                                         Con NONE
                                           [Var (Short «v16»);
                                            Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                              [Var (Short «v15»);
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «explorerProg» (Short «Stub»))) [];
                                                  Con (SOME (Short «[]»)) []]]]]]))]; Var (Short «v18»)])])];
                 Con (SOME (Short «::»))
                   [Mat
                      (Con NONE
                         [Var (Short «bvl_to_bvi_fromlistbyte_location»);
                          Con NONE [Var (Short «bvl_to_bvi_fromlistbyte_code»); Lit (StrLit «FromListByte»)]])
                      [(Pcon NONE [Pvar «v28»; Pvar «v27»],
                        Mat (Var (Short «v27»))
                          [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                            App Opapp
                              [Mat (Var (Short «v26»))
                                 [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                                   Fun «v22»
                                     (Con NONE
                                        [Var (Short «v28»);
                                         Con NONE
                                           [Var (Short «v24»);
                                            Con NONE
                                              [Var (Short «v23»);
                                               Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                                 [Var (Short «v22»);
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «explorerProg» (Short «Stub»))) [];
                                                     Con (SOME (Short «[]»)) []]]]]]))]; Var (Short «v25»)])])];
                    Con (SOME (Short «::»))
                      [Mat
                         (Con NONE
                            [Var (Short «bvl_to_bvi_tolistbyte_location»);
                             Con NONE [Var (Short «bvl_to_bvi_tolistbyte_code»); Lit (StrLit «ToListByte»)]])
                         [(Pcon NONE [Pvar «v35»; Pvar «v34»],
                           Mat (Var (Short «v34»))
                             [(Pcon NONE [Pvar «v33»; Pvar «v32»],
                               App Opapp
                                 [Mat (Var (Short «v33»))
                                    [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                                      Fun «v29»
                                        (Con NONE
                                           [Var (Short «v35»);
                                            Con NONE
                                              [Var (Short «v31»);
                                               Con NONE
                                                 [Var (Short «v30»);
                                                  Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                                    [Var (Short «v29»);
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «explorerProg» (Short «Stub»))) [];
                                                        Con (SOME (Short «[]»)) []]]]]]))]; Var (Short «v32»)])])];
                       Con (SOME (Short «::»))
                         [Mat
                            (Con NONE
                               [Var (Short «bvl_to_bvi_sumlistlength_location»);
                                Con NONE [Var (Short «bvl_to_bvi_sumlistlength_code»); Lit (StrLit «SumListLength»)]])
                            [(Pcon NONE [Pvar «v42»; Pvar «v41»],
                              Mat (Var (Short «v41»))
                                [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                                  App Opapp
                                    [Mat (Var (Short «v40»))
                                       [(Pcon NONE [Pvar «v38»; Pvar «v37»],
                                         Fun «v36»
                                           (Con NONE
                                              [Var (Short «v42»);
                                               Con NONE
                                                 [Var (Short «v38»);
                                                  Con NONE
                                                    [Var (Short «v37»);
                                                     Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                                       [Var (Short «v36»);
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «explorerProg» (Short «Stub»))) [];
                                                           Con (SOME (Short «[]»)) []]]]]]))]; Var (Short «v39»)])])];
                          Con (SOME (Short «::»))
                            [Mat
                               (Con NONE
                                  [Var (Short «bvl_to_bvi_concatbyte_location»);
                                   Con NONE [Var (Short «bvl_to_bvi_concatbyte_code»); Lit (StrLit «ConcatByte»)]])
                               [(Pcon NONE [Pvar «v49»; Pvar «v48»],
                                 Mat (Var (Short «v48»))
                                   [(Pcon NONE [Pvar «v47»; Pvar «v46»],
                                     App Opapp
                                       [Mat (Var (Short «v47»))
                                          [(Pcon NONE [Pvar «v45»; Pvar «v44»],
                                            Fun «v43»
                                              (Con NONE
                                                 [Var (Short «v49»);
                                                  Con NONE
                                                    [Var (Short «v45»);
                                                     Con NONE
                                                       [Var (Short «v44»);
                                                        Con (SOME (Long «explorerProg» (Short «Metadata»)))
                                                          [Var (Short «v43»);
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «explorerProg» (Short «Stub»))) [];
                                                              Con (SOME (Short «[]»)) []]]]]]))]; Var (Short «v46»)])])];
                             Con (SOME (Short «[]»)) []]]]]]]])) -/
def bvl_to_bvi_stubs_v : v :=
  Closure (merge_env from_bvlProg_env_143 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v51"))
    (Fun (implode (lit "v50"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Mat
            (Con none
              [Ident
                  («namespace».Long (implode (lit "from_stackProg"))
                    («namespace».Short (implode (lit "bvl_to_bvi_allocglobal_location")))),
                Con none
                  [Ident («namespace».Short (implode (lit "bvl_to_bvi_allocglobal_code"))),
                    Lit (StrLit (implode (lit "AllocGlobal")))]])
            [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      App Opapp
                        [Mat (Ident («namespace».Short (implode (lit "v5"))))
                            [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                Fun (implode (lit "v1"))
                                  (Con none
                                    [Ident («namespace».Short (implode (lit "v7"))),
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v3"))),
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v2"))),
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Metadata")))))
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Stub")))))
                                                        [],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]))],
                          Ident («namespace».Short (implode (lit "v4")))])])],
          Con (some («namespace».Short (implode (lit "::"))))
            [Mat
                (Con none
                  [Ident
                      («namespace».Long (implode (lit "from_stackProg"))
                        («namespace».Short (implode (lit "bvl_to_bvi_initglobals_location")))),
                    Con none
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bvl_to_bvi_initglobals_code"))),
                                Ident («namespace».Short (implode (lit "v51")))],
                            Ident («namespace».Short (implode (lit "v50")))],
                        Lit (StrLit (implode (lit "start")))]])
                [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                    Mat (Ident («namespace».Short (implode (lit "v13"))))
                      [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                          App Opapp
                            [Mat (Ident («namespace».Short (implode (lit "v12"))))
                                [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                    Fun (implode (lit "v8"))
                                      (Con none
                                        [Ident («namespace».Short (implode (lit "v14"))),
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v10"))),
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v9"))),
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Metadata")))))
                                                    [Ident («namespace».Short (implode (lit "v8"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Stub")))))
                                                            [],
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]]]))],
                              Ident («namespace».Short (implode (lit "v11")))])])],
              Con (some («namespace».Short (implode (lit "::"))))
                [Mat
                    (Con none
                      [Ident («namespace».Short (implode (lit "bvl_to_bvi_listlength_location"))),
                        Con none
                          [Ident («namespace».Short (implode (lit "bvl_to_bvi_listlength_code"))),
                            Lit (StrLit (implode (lit "ListLength")))]])
                    [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                        Mat (Ident («namespace».Short (implode (lit "v20"))))
                          [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                              App Opapp
                                [Mat (Ident («namespace».Short (implode (lit "v19"))))
                                    [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                        Fun (implode (lit "v15"))
                                          (Con none
                                            [Ident («namespace».Short (implode (lit "v21"))),
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v17"))),
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v16"))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Metadata")))))
                                                        [Ident («namespace».Short (implode (lit "v15"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Stub")))))
                                                                [],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]]))],
                                  Ident («namespace».Short (implode (lit "v18")))])])],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Mat
                        (Con none
                          [Ident («namespace».Short (implode (lit "bvl_to_bvi_fromlistbyte_location"))),
                            Con none
                              [Ident («namespace».Short (implode (lit "bvl_to_bvi_fromlistbyte_code"))),
                                Lit (StrLit (implode (lit "FromListByte")))]])
                        [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                            Mat (Ident («namespace».Short (implode (lit "v27"))))
                              [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                  App Opapp
                                    [Mat (Ident («namespace».Short (implode (lit "v26"))))
                                        [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                            Fun (implode (lit "v22"))
                                              (Con none
                                                [Ident («namespace».Short (implode (lit "v28"))),
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v24"))),
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v23"))),
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Metadata")))))
                                                            [Ident («namespace».Short (implode (lit "v22"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Stub")))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]]))],
                                      Ident («namespace».Short (implode (lit "v25")))])])],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Mat
                            (Con none
                              [Ident («namespace».Short (implode (lit "bvl_to_bvi_tolistbyte_location"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "bvl_to_bvi_tolistbyte_code"))),
                                    Lit (StrLit (implode (lit "ToListByte")))]])
                            [(Pcon none [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                                Mat (Ident («namespace».Short (implode (lit "v34"))))
                                  [(Pcon none [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                                      App Opapp
                                        [Mat (Ident («namespace».Short (implode (lit "v33"))))
                                            [(Pcon none [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                                Fun (implode (lit "v29"))
                                                  (Con none
                                                    [Ident («namespace».Short (implode (lit "v35"))),
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v31"))),
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v30"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Metadata")))))
                                                                [Ident («namespace».Short (implode (lit "v29"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short (implode (lit "Stub")))))
                                                                        [],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]]))],
                                          Ident («namespace».Short (implode (lit "v32")))])])],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Mat
                                (Con none
                                  [Ident («namespace».Short (implode (lit "bvl_to_bvi_sumlistlength_location"))),
                                    Con none
                                      [Ident («namespace».Short (implode (lit "bvl_to_bvi_sumlistlength_code"))),
                                        Lit (StrLit (implode (lit "SumListLength")))]])
                                [(Pcon none [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                                    Mat (Ident («namespace».Short (implode (lit "v41"))))
                                      [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                          App Opapp
                                            [Mat (Ident («namespace».Short (implode (lit "v40"))))
                                                [(Pcon none [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                                                    Fun (implode (lit "v36"))
                                                      (Con none
                                                        [Ident («namespace».Short (implode (lit "v42"))),
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v38"))),
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v37"))),
                                                                  Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Metadata")))))
                                                                    [Ident («namespace».Short (implode (lit "v36"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Stub")))))
                                                                            [],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]]))],
                                              Ident («namespace».Short (implode (lit "v39")))])])],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Mat
                                    (Con none
                                      [Ident («namespace».Short (implode (lit "bvl_to_bvi_concatbyte_location"))),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "bvl_to_bvi_concatbyte_code"))),
                                            Lit (StrLit (implode (lit "ConcatByte")))]])
                                    [(Pcon none [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                                        Mat (Ident («namespace».Short (implode (lit "v48"))))
                                          [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                              App Opapp
                                                [Mat (Ident («namespace».Short (implode (lit "v47"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                                                        Fun (implode (lit "v43"))
                                                          (Con none
                                                            [Ident («namespace».Short (implode (lit "v49"))),
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v45"))),
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v44"))),
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Metadata")))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v43"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Stub")))))
                                                                                [],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]]]]))],
                                                  Ident («namespace».Short (implode (lit "v46")))])])],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]))

/- HOL4: from_bvlProg_env_144 = write «bvl_to_bvi_stubs» bvl_to_bvi_stubs_v from_bvlProg_env_143 -/
def from_bvlProg_env_144 : sem_env v :=
  write (implode (lit "bvl_to_bvi_stubs")) bvl_to_bvi_stubs_v from_bvlProg_env_143

/- HOL4: bvl_to_bvi_compile_prog_v =
  Closure (merge_env from_bvlProg_env_144 (merge_env from_bviProg_env_21 init_env)) «v14»
    (Fun «v12»
       (Fun «v13»
          (Let (SOME «v4»)
             (App Opapp
                [Var (Short «bvl_to_bvi_alloc_glob_count»);
                 App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «map»));
                       Fun «v11»
                         (Mat (Var (Short «v11»))
                            [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                              Mat (Var (Short «v9»))
                                [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                  Mat (Var (Short «v7»)) [(Pcon NONE [Pvar «v6»; Pvar «v5»],Var (Short «v6»))])])])];
                    Var (Short «v13»)]])
             (Let (SOME «v3»)
                (App Opapp [App Opapp [Var (Short «bvl_to_bvi_compile_list»); Var (Short «v12»)]; Var (Short «v13»)])
                (Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con NONE
                       [Var (Long «from_stackProg» (Short «bvl_to_bvi_initglobals_location»));
                        Con NONE
                          [App ListAppend
                             [App Opapp
                                [App Opapp
                                   [Var (Short «bvl_to_bvi_stubs»);
                                    App (Arith Add IntT)
                                      [Var (Short «backend_common_bvl_num_stubs»);
                                       App (Arith Mul IntT)
                                         [Var (Short «backend_common_bvl_to_bvi_namespaces»); Var (Short «v14»)]]];
                                 Var (Short «v4»)]; App Opapp [Var (Short «append»); Var (Short «v2»)]];
                           Var (Short «v1»)]])]))))) -/
def bvl_to_bvi_compile_prog_v : v :=
  Closure (merge_env from_bvlProg_env_144 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v14"))
    (Fun (implode (lit "v12"))
      (Fun (implode (lit "v13"))
        (Let (some (implode (lit "v4")))
          (App Opapp
            [Ident («namespace».Short (implode (lit "bvl_to_bvi_alloc_glob_count"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                      Fun (implode (lit "v11"))
                        (Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Mat (Ident («namespace».Short (implode (lit "v9"))))
                                [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                    Mat (Ident («namespace».Short (implode (lit "v7"))))
                                      [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                          Ident («namespace».Short (implode (lit "v6"))))])])])],
                  Ident («namespace».Short (implode (lit "v13")))]])
          (Let (some (implode (lit "v3")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_list"))),
                    Ident («namespace».Short (implode (lit "v12")))],
                Ident («namespace».Short (implode (lit "v13")))])
            (Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con none
                    [Ident
                        («namespace».Long (implode (lit "from_stackProg"))
                          («namespace».Short (implode (lit "bvl_to_bvi_initglobals_location")))),
                      Con none
                        [App ListAppend
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_to_bvi_stubs"))),
                                      App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "backend_common_bvl_num_stubs"))),
                                          App (Arith ast.Mul IntT)
                                            [Ident
                                                («namespace».Short
                                                  (implode (lit "backend_common_bvl_to_bvi_namespaces"))),
                                              Ident («namespace».Short (implode (lit "v14")))]]],
                                  Ident («namespace».Short (implode (lit "v4")))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "append"))),
                                  Ident («namespace».Short (implode (lit "v2")))]],
                          Ident («namespace».Short (implode (lit "v1")))]])])))))

/- HOL4: from_bvlProg_env_145 = write «bvl_to_bvi_compile_prog» bvl_to_bvi_compile_prog_v from_bvlProg_env_144 -/
def from_bvlProg_env_145 : sem_env v :=
  write (implode (lit "bvl_to_bvi_compile_prog")) bvl_to_bvi_compile_prog_v from_bvlProg_env_144

/- HOL4: bvi_tmc_bvi_to_cb_v =
  Closure (merge_env from_bvlProg_env_145 (merge_env from_bviProg_env_21 init_env)) «v31»
    (Fun «v32»
       (Fun «v33»
          (Mat (Con NONE [Var (Short «v32»); Var (Short «v33»)])
             [(Pcon NONE [Pvar «v30»; Pvar «v29»],
               Mat (Var (Short «v29»))
                 [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                   Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v7»],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v8»],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_tmc_call_to_cb»); Var (Short «v30»)]; Var (Short «v12»)];
                            Var (Short «v11»)]; Var (Short «v10»)]; Var (Short «v9»)]);
                  (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v14»; Pvar «v13»],
                   Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v22»; Pvar «v21»],
                   Mat (App Opapp [Var (Short «bvi_tmc_dest_cons»); Var (Short «v22»)])
                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                      (Pcon (SOME (Short «Some»)) [Pvar «v20»],
                       Mat
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «bvi_tmc_bvi_to_cb_aux»); Var (Short «v31»)];
                                   Var (Short «v30»)]; Var (Short «v20»)]; Var (Short «v21»)])
                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Short «Some»)) [Pvar «v19»],
                           Mat (Var (Short «v19»))
                             [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                               Mat (Var (Short «v17»))
                                 [(Pcon (SOME (Short «Inl»)) [Pvar «v15»],Con (SOME (Short «None»)) []);
                                  (Pcon (SOME (Short «Inr»)) [Pvar «v16»],
                                   Con (SOME (Short «Some»)) [Con NONE [Var (Short «v18»); Var (Short «v16»)]])])])])]);
                  (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
                     [Pvar «v27»; Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v28»],Con (SOME (Short «None»)) [])])]))) -/
def bvi_tmc_bvi_to_cb_v : v :=
  Closure (merge_env from_bvlProg_env_145 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v31"))
    (Fun (implode (lit "v32"))
      (Fun (implode (lit "v33"))
        (Mat
          (Con none [Ident («namespace».Short (implode (lit "v32"))), Ident («namespace».Short (implode (lit "v33")))])
          [(Pcon none [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
              Mat (Ident («namespace».Short (implode (lit "v29"))))
                [(Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                      [Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                      [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                      [Pvar (implode (lit "v7"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                      [Pvar (implode (lit "v8"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                      [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                        Pvar (implode (lit "v9"))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tmc_call_to_cb"))),
                                        Ident («namespace».Short (implode (lit "v30")))],
                                    Ident («namespace».Short (implode (lit "v12")))],
                                Ident («namespace».Short (implode (lit "v11")))],
                            Ident («namespace».Short (implode (lit "v10")))],
                        Ident («namespace».Short (implode (lit "v9")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                      [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                      [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                    Mat
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_tmc_dest_cons"))),
                          Ident («namespace».Short (implode (lit "v22")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v20"))],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvi_tmc_bvi_to_cb_aux"))),
                                            Ident («namespace».Short (implode (lit "v31")))],
                                        Ident («namespace».Short (implode (lit "v30")))],
                                    Ident («namespace».Short (implode (lit "v20")))],
                                Ident («namespace».Short (implode (lit "v21")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v19"))],
                                Mat (Ident («namespace».Short (implode (lit "v19"))))
                                  [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                      Mat (Ident («namespace».Short (implode (lit "v17"))))
                                        [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                              [Pvar (implode (lit "v15"))],
                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                              [Pvar (implode (lit "v16"))],
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [Con none
                                                  [Ident («namespace».Short (implode (lit "v18"))),
                                                    Ident («namespace».Short (implode (lit "v16")))]])])])])]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                      [Pvar (implode (lit "v27")), Pvar (implode (lit "v26")), Pvar (implode (lit "v25")),
                        Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Return_2")))))
                      [Pvar (implode (lit "v28"))],
                    Con (some («namespace».Short (implode (lit "None")))) [])])])))

/- HOL4: from_bvlProg_env_146 = write «bvi_tmc_bvi_to_cb» bvi_tmc_bvi_to_cb_v from_bvlProg_env_145 -/
def from_bvlProg_env_146 : sem_env v :=
  write (implode (lit "bvi_tmc_bvi_to_cb")) bvi_tmc_bvi_to_cb_v from_bvlProg_env_145

/- HOL4: bvi_tmc_find_call_v =
  Recclosure (merge_env from_bvlProg_env_146 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tmc_find_call»,«v5»,
      Fun «v4»
        (Fun «v6»
           (Fun «v3»
              (Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   If (App Opapp [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v5»)]; Var (Short «v2»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «bvi_tmc_find_call»); Var (Short «v5»)]; Var (Short «v4»)];
                            Var (Short «v1»)]; App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]])
                     (If
                        (Log Andalso
                           (App Opapp
                              [Var (Long «Option» (Short «isSome»));
                               App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «bvi_tmc_bvi_to_cb»); Var (Short «v5»)]; Var (Short «v4»)];
                                  Var (Short «v2»)]])
                           (App Opapp
                              [App Opapp
                                 [Var (Long «List» (Short «all»));
                                  App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v5»)]]; Var (Short «v1»)]))
                        (Con (SOME (Short «Some»)) [Var (Short «v3»)]) (Con (SOME (Short «None»)) [])))]))))]
    «bvi_tmc_find_call» -/
def bvi_tmc_find_call_v : v :=
  Recclosure (merge_env from_bvlProg_env_146 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tmc_find_call"), implode (lit "v5"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v6"))
            (Fun (implode (lit "v3"))
              (Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    If
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                              Ident («namespace».Short (implode (lit "v5")))],
                          Ident («namespace».Short (implode (lit "v2")))])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_find_call"))),
                                      Ident («namespace».Short (implode (lit "v5")))],
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "v1")))],
                          App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]])
                      (If
                        (Log Andalso
                          (App Opapp
                            [Ident
                                («namespace».Long (implode (lit "Option"))
                                  («namespace».Short (implode (lit "isSome")))),
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_tmc_bvi_to_cb"))),
                                          Ident («namespace».Short (implode (lit "v5")))],
                                      Ident («namespace».Short (implode (lit "v4")))],
                                  Ident («namespace».Short (implode (lit "v2")))]])
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                      Ident («namespace».Short (implode (lit "v5")))]],
                              Ident («namespace».Short (implode (lit "v1")))]))
                        (Con (some («namespace».Short (implode (lit "Some"))))
                          [Ident («namespace».Short (implode (lit "v3")))])
                        (Con (some («namespace».Short (implode (lit "None")))) [])))]))))]
    (implode (lit "bvi_tmc_find_call"))

/- HOL4: from_bvlProg_env_147 = write «bvi_tmc_find_call» bvi_tmc_find_call_v from_bvlProg_env_146 -/
def from_bvlProg_env_147 : sem_env v :=
  write (implode (lit "bvi_tmc_find_call")) bvi_tmc_find_call_v from_bvlProg_env_146

/- HOL4: bvi_tmc_inline_v =
  Recclosure (merge_env from_bvlProg_env_147 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tmc_inline»,«v27»,
      Fun «v28»
        (Mat (Var (Short «v28»))
           [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],
             Con (SOME (Short «Some»)) [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v1»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
             Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v10»; Pvar «v9»],
             If
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «all»)); App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v27»)]];
                   Var (Short «v10»)])
               (Mat
                  (App Opapp
                     [App Opapp
                        [Var (Short «bvi_tmc_inline»);
                         App (Arith Add IntT)
                           [Var (Short «v27»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v10»)]]];
                      Var (Short «v9»)])
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v8»],
                    Mat (App Opapp [App Opapp [Var (Short «bvi_tmc_subst»); Var (Short «v10»)]; Var (Short «v8»)])
                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                        Mat (Var (Short «v7»))
                          [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                            If (App Opapp [Var (Long «List» (Short «all_distinct»)); Var (Short «v5»)])
                              (Con (SOME (Short «Some»)) [Var (Short «v6»)]) (Con (SOME (Short «None»)) []))])])])
               (Con (SOME (Short «None»)) []));
            (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v11»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v12»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»],
             Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v18»; Pvar «v17»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v20»; Pvar «v19»],
             Con (SOME (Short «Some»))
               [Con (SOME (Long «explorerProg» (Short «Op_1»))) [Var (Short «v20»); Var (Short «v19»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
               [Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v26»],Con (SOME (Short «None»)) [])]))]
    «bvi_tmc_inline» -/
def bvi_tmc_inline_v : v :=
  Recclosure (merge_env from_bvlProg_env_147 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tmc_inline"), implode (lit "v27"),
        Fun (implode (lit "v28"))
          (Mat (Ident («namespace».Short (implode (lit "v28"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                  [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "Some"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                      [Ident («namespace».Short (implode (lit "v1")))]]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                  [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                              Ident («namespace».Short (implode (lit "v27")))]],
                      Ident («namespace».Short (implode (lit "v10")))])
                  (Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_tmc_inline"))),
                            App (Arith ast.Add IntT)
                              [Ident («namespace».Short (implode (lit "v27"))),
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "length")))),
                                    Ident («namespace».Short (implode (lit "v10")))]]],
                        Ident («namespace».Short (implode (lit "v9")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v8"))],
                        Mat
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvi_tmc_subst"))),
                                  Ident («namespace».Short (implode (lit "v10")))],
                              Ident («namespace».Short (implode (lit "v8")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                              Mat (Ident («namespace».Short (implode (lit "v7"))))
                                [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                    If
                                      (App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "all_distinct")))),
                                          Ident («namespace».Short (implode (lit "v5")))])
                                      (Con (some («namespace».Short (implode (lit "Some"))))
                                        [Ident («namespace».Short (implode (lit "v6")))])
                                      (Con (some («namespace».Short (implode (lit "None")))) []))])])])
                  (Con (some («namespace».Short (implode (lit "None")))) [])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                  [Pvar (implode (lit "v11"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                  [Pvar (implode (lit "v12"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                  [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                    Pvar (implode (lit "v13"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                  [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                  [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                Con (some («namespace».Short (implode (lit "Some"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                      [Ident («namespace».Short (implode (lit "v20"))),
                        Ident («namespace».Short (implode (lit "v19")))]]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                  [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23")),
                    Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
                  [Pvar (implode (lit "v26"))],
                Con (some («namespace».Short (implode (lit "None")))) [])]))]
    (implode (lit "bvi_tmc_inline"))

/- HOL4: from_bvlProg_env_148 = write «bvi_tmc_inline» bvi_tmc_inline_v from_bvlProg_env_147 -/
def from_bvlProg_env_148 : sem_env v :=
  write (implode (lit "bvi_tmc_inline")) bvi_tmc_inline_v from_bvlProg_env_147

/- HOL4: bvi_tmc_float_call_v =
  Closure (merge_env from_bvlProg_env_148 (merge_env from_bviProg_env_21 init_env)) «v50»
    (Fun «v51»
       (Fun «v52»
          (Mat (Var (Short «v52»))
             [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
               Con (SOME (Short «None»)) []);
              (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v33»; Pvar «v32»],
               Mat
                 (App Opapp
                    [App Opapp
                       [App Opapp [App Opapp [Var (Short «bvi_tmc_find_call»); Var (Short «v50»)]; Var (Short «v51»)];
                        Var (Short «v33»)]; Lit (IntLit 0)])
                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Short «Some»)) [Pvar «v31»],
                   Mat
                     (App Opapp
                        [App Opapp
                           [Var (Short «bvi_tmc_inline»);
                            App (Arith Add IntT)
                              [Var (Short «v50»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v33»)]]];
                         Var (Short «v32»)])
                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                      (Pcon (SOME (Short «Some»)) [Pvar «v30»],
                       Mat (Var (Short «v30»))
                         [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v5»],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
                           Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v10»; Pvar «v9»],
                           Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v11»],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v12»],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Long «explorerProg» (Short «Call_3»)))
                             [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v18»; Pvar «v17»],
                           Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v23»; Pvar «v22»],
                           If
                             (App Opapp
                                [App Opapp
                                   [Var (Short «bvi_tmc_pure_exp»);
                                    App (Arith Add IntT)
                                      [Var (Short «v50»);
                                       App Opapp [Var (Long «List» (Short «length»)); Var (Short «v33»)]]];
                                 Con (SOME (Long «explorerProg» (Short «Op_1»))) [Var (Short «v23»); Var (Short «v22»)]])
                             (Mat
                                (App Opapp
                                   [App Opapp [Var (Short «bvi_tmc_subst»); Var (Short «v33»)];
                                    Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                      [Var (Short «v23»); Var (Short «v22»)]])
                                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                 (Pcon (SOME (Short «Some»)) [Pvar «v21»],
                                  Mat (Var (Short «v21»))
                                    [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                                      If
                                        (Log Andalso
                                           (App Opapp [Var (Long «List» (Short «all_distinct»)); Var (Short «v19»)])
                                           (App Opapp
                                              [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v31»)];
                                               Var (Short «v19»)])) (Con (SOME (Short «Some»)) [Var (Short «v20»)])
                                        (Con (SOME (Short «None»)) []))])]) (Con (SOME (Short «None»)) []));
                          (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
                             [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»; Pvar «v24»],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v29»],
                           Con (SOME (Short «None»)) [])])])]);
              (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v34»],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v35»],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»],
               Con (SOME (Short «None»)) []);
              (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v41»; Pvar «v40»],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v43»; Pvar «v42»],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
                 [Pvar «v48»; Pvar «v47»; Pvar «v46»; Pvar «v45»; Pvar «v44»],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v49»],Con (SOME (Short «None»)) [])]))) -/
def bvi_tmc_float_call_v : v :=
  Closure (merge_env from_bvlProg_env_148 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v50"))
    (Fun (implode (lit "v51"))
      (Fun (implode (lit "v52"))
        (Mat (Ident («namespace».Short (implode (lit "v52"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
              Mat
                (App Opapp
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bvi_tmc_find_call"))),
                                Ident («namespace».Short (implode (lit "v50")))],
                            Ident («namespace».Short (implode (lit "v51")))],
                        Ident («namespace».Short (implode (lit "v33")))],
                    Lit (IntLit (int_of_num 0))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v31"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bvi_tmc_inline"))),
                              App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v50"))),
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "length")))),
                                      Ident («namespace».Short (implode (lit "v33")))]]],
                          Ident («namespace».Short (implode (lit "v32")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v30"))],
                          Mat (Ident («namespace».Short (implode (lit "v30"))))
                            [(Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_2")))))
                                  [Pvar (implode (lit "v5"))],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "If_3")))))
                                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_2")))))
                                  [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Raise_3")))))
                                  [Pvar (implode (lit "v11"))],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tick_3")))))
                                  [Pvar (implode (lit "v12"))],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Call_3")))))
                                  [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                                    Pvar (implode (lit "v13"))],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Force_2")))))
                                  [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_1")))))
                                  [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                If
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                          App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v50"))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "length")))),
                                                  Ident («namespace».Short (implode (lit "v33")))]]],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_1")))))
                                        [Ident («namespace».Short (implode (lit "v23"))),
                                          Ident («namespace».Short (implode (lit "v22")))]])
                                  (Mat
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvi_tmc_subst"))),
                                            Ident («namespace».Short (implode (lit "v33")))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op_1")))))
                                          [Ident («namespace».Short (implode (lit "v23"))),
                                            Ident («namespace».Short (implode (lit "v22")))]])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v21"))],
                                        Mat (Ident («namespace».Short (implode (lit "v21"))))
                                          [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                              If
                                                (Log Andalso
                                                  (App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "all_distinct")))),
                                                      Ident («namespace».Short (implode (lit "v19")))])
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "member")))),
                                                          Ident («namespace».Short (implode (lit "v31")))],
                                                      Ident («namespace».Short (implode (lit "v19")))]))
                                                (Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident («namespace».Short (implode (lit "v20")))])
                                                (Con (some («namespace».Short (implode (lit "None")))) []))])])
                                  (Con (some («namespace».Short (implode (lit "None")))) [])),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Letcall")))))
                                  [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
                                    Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Return_2")))))
                                  [Pvar (implode (lit "v29"))],
                                Con (some («namespace».Short (implode (lit "None")))) [])])])]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                [Pvar (implode (lit "v34"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                [Pvar (implode (lit "v35"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37")),
                  Pvar (implode (lit "v36"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46")),
                  Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
                [Pvar (implode (lit "v49"))],
              Con (some («namespace».Short (implode (lit "None")))) [])])))

/- HOL4: from_bvlProg_env_149 = write «bvi_tmc_float_call» bvi_tmc_float_call_v from_bvlProg_env_148 -/
def from_bvlProg_env_149 : sem_env v :=
  write (implode (lit "bvi_tmc_float_call")) bvi_tmc_float_call_v from_bvlProg_env_148

/- HOL4: bvi_tmc_mut_cons_v =
  Closure (merge_env from_bvlProg_env_149 (merge_env from_bviProg_env_21 init_env)) «v9»
    (Fun «v7»
       (Fun «v8»
          (Let (SOME «v5»)
             (App Opapp
                [App Opapp
                   [Var (Long «List» (Short «map»));
                    Fun «v6» (Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v6»)])]; Var (Short «v7»)])
             (Let (SOME «v4»)
                (Con (SOME (Long «explorerProg» (Short «Op_1»)))
                   [Con (SOME (Long «explorerProg» (Short «Intop»)))
                      [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []])
                (Let (SOME «v2»)
                   (App Opapp
                      [App Opapp
                         [Var (Long «List» (Short «map»));
                          Fun «v3» (Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v3»)])];
                       Var (Short «v8»)])
                   (Let (SOME «v1») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)])
                      (Con (SOME (Long «explorerProg» (Short «Op_1»)))
                         [Con (SOME (Long «explorerProg» (Short «Memop»)))
                            [Con (SOME (Long «explorerProg» (Short «Mutcons»))) [Var (Short «v9»); Var (Short «v1»)]];
                          App ListAppend
                            [App ListAppend
                               [Var (Short «v5»);
                                Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]];
                             Var (Short «v2»)]]))))))) -/
def bvi_tmc_mut_cons_v : v :=
  Closure (merge_env from_bvlProg_env_149 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v8"))
        (Let (some (implode (lit "v5")))
          (App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  Fun (implode (lit "v6"))
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                      [Ident («namespace».Short (implode (lit "v6")))])],
              Ident («namespace».Short (implode (lit "v7")))])
          (Let (some (implode (lit "v4")))
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                      [Lit (IntLit (int_of_num 0))]],
                Con (some («namespace».Short (implode (lit "[]")))) []])
            (Let (some (implode (lit "v2")))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                      Fun (implode (lit "v3"))
                        (Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_2")))))
                          [Ident («namespace».Short (implode (lit "v3")))])],
                  Ident («namespace».Short (implode (lit "v8")))])
              (Let (some (implode (lit "v1")))
                (App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                    Ident («namespace».Short (implode (lit "v8")))])
                (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Mutcons")))))
                          [Ident («namespace».Short (implode (lit "v9"))),
                            Ident («namespace».Short (implode (lit "v1")))]],
                    App ListAppend
                      [App ListAppend
                          [Ident («namespace».Short (implode (lit "v5"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v4"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        Ident («namespace».Short (implode (lit "v2")))]])))))))

/- HOL4: from_bvlProg_env_150 = write «bvi_tmc_mut_cons» bvi_tmc_mut_cons_v from_bvlProg_env_149 -/
def from_bvlProg_env_150 : sem_env v :=
  write (implode (lit "bvi_tmc_mut_cons")) bvi_tmc_mut_cons_v from_bvlProg_env_149

/- HOL4: bvi_tmc_update_cons_v =
  Closure (merge_env from_bvlProg_env_150 (merge_env from_bviProg_env_21 init_env)) «v2»
    (Fun «v1»
       (Fun «v3»
          (Con (SOME (Long «explorerProg» (Short «Op_1»)))
             [Con (SOME (Long «explorerProg» (Short «Memop»)))
                [Con (SOME (Long «explorerProg» (Short «Updatecons»))) []];
              Con (SOME (Short «::»))
                [Var (Short «v3»);
                 Con (SOME (Short «::»))
                   [Var (Short «v1»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]]))) -/
def bvi_tmc_update_cons_v : v :=
  Closure (merge_env from_bvlProg_env_150 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
          [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
              [Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Updatecons")))))
                  []],
            Con (some («namespace».Short (implode (lit "::"))))
              [Ident («namespace».Short (implode (lit "v3"))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "v1"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: from_bvlProg_env_151 = write «bvi_tmc_update_cons» bvi_tmc_update_cons_v from_bvlProg_env_150 -/
def from_bvlProg_env_151 : sem_env v :=
  write (implode (lit "bvi_tmc_update_cons")) bvi_tmc_update_cons_v from_bvlProg_env_150

/- HOL4: bvi_tmc_optimise_call_v =
  Closure (merge_env from_bvlProg_env_151 (merge_env from_bviProg_env_21 init_env)) «v4»
    (Fun «v7»
       (Fun «v3»
          (Fun «v6»
             (Fun «v5»
                (Let (SOME «v1»)
                   (App ListAppend
                      [App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «map»));
                             Fun «v2» (Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v2»)])];
                          Var (Short «v3»)];
                       Con (SOME (Short «::»))
                         [Var (Short «v6»); Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]])
                   (Con (SOME (Long «explorerProg» (Short «Call_3»)))
                      [Var (Short «v4»); Con (SOME (Short «Some»)) [Var (Short «v7»)]; Var (Short «v1»);
                       Con (SOME (Short «None»)) []])))))) -/
def bvi_tmc_optimise_call_v : v :=
  Closure (merge_env from_bvlProg_env_151 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v6"))
          (Fun (implode (lit "v5"))
            (Let (some (implode (lit "v1")))
              (App ListAppend
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v2"))
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_2")))))
                              [Ident («namespace».Short (implode (lit "v2")))])],
                      Ident («namespace».Short (implode (lit "v3")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v6"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v5"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]])
              (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                [Ident («namespace».Short (implode (lit "v4"))),
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v7")))],
                  Ident («namespace».Short (implode (lit "v1"))),
                  Con (some («namespace».Short (implode (lit "None")))) []]))))))

/- HOL4: from_bvlProg_env_152 = write «bvi_tmc_optimise_call» bvi_tmc_optimise_call_v from_bvlProg_env_151 -/
def from_bvlProg_env_152 : sem_env v :=
  write (implode (lit "bvi_tmc_optimise_call")) bvi_tmc_optimise_call_v from_bvlProg_env_151

/- HOL4: bvi_tmc_cb_to_bvi_worker_aux_v =
  Recclosure (merge_env from_bvlProg_env_152 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tmc_cb_to_bvi_worker_aux»,«v8»,
      Fun «v9»
        (Fun «v10»
           (Fun «v7»
              (Mat (Var (Short «v8»))
                 [(Pcon (SOME (Short «Callblock»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                   Con (SOME (Long «explorerProg» (Short «Let_2»)))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «bvi_tmc_mut_cons»); Var (Short «v4»)]; Var (Short «v3»)];
                            Var (Short «v1»)]; Con (SOME (Short «[]»)) []];
                      Con (SOME (Long «explorerProg» (Short «Let_2»)))
                        [Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [Var (Short «bvi_tmc_update_cons»);
                                     Con (SOME (Long «explorerProg» (Short «Var_2»)))
                                       [App (Arith Add IntT) [Var (Short «v10»); Lit (IntLit 1)]]];
                                  Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                    [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                       [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Var (Short «v7»)]];
                                     Con (SOME (Short «[]»)) []]];
                               Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)]];
                            Con (SOME (Short «[]»)) []];
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [Var (Short «bvi_tmc_cb_to_bvi_worker_aux»);
                                     App Opapp
                                       [App Opapp [Var (Short «bvi_tmc_shift_cb»); Lit (IntLit 2)]; Var (Short «v2»)]];
                                  Var (Short «v9»)]; Lit (IntLit 1)];
                            App Opapp [Var (Long «List» (Short «length»)); Var (Short «v1»)]]]]);
                  (Pcon (SOME (Short «Rcall»)) [Pvar «v6»; Pvar «v5»],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_tmc_optimise_call»); Var (Short «v6»)]; Var (Short «v9»)];
                            Var (Short «v5»)]; Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v10»)]];
                      Con (SOME (Long «explorerProg» (Short «Op_1»)))
                        [Con (SOME (Long «explorerProg» (Short «Intop»)))
                           [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Var (Short «v7»)]];
                         Con (SOME (Short «[]»)) []]])]))))] «bvi_tmc_cb_to_bvi_worker_aux» -/
def bvi_tmc_cb_to_bvi_worker_aux_v : v :=
  Recclosure (merge_env from_bvlProg_env_152 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tmc_cb_to_bvi_worker_aux"), implode (lit "v8"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Fun (implode (lit "v7"))
              (Mat (Ident («namespace».Short (implode (lit "v8"))))
                [(Pcon (some («namespace».Short (implode (lit "Callblock"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                        Pvar (implode (lit "v1"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tmc_mut_cons"))),
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v3")))],
                                Ident («namespace».Short (implode (lit "v1")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Let_2")))))
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvi_tmc_update_cons"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_2")))))
                                              [App (Arith ast.Add IntT)
                                                  [Ident («namespace».Short (implode (lit "v10"))),
                                                    Lit (IntLit (int_of_num 1))]]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op_1")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Intop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Const_2")))))
                                                  [Ident («namespace».Short (implode (lit "v7")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_2")))))
                                      [Lit (IntLit (int_of_num 0))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvi_tmc_cb_to_bvi_worker_aux"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_tmc_shift_cb"))),
                                                    Lit (IntLit (int_of_num 2))],
                                                Ident («namespace».Short (implode (lit "v2")))]],
                                        Ident («namespace».Short (implode (lit "v9")))],
                                    Lit (IntLit (int_of_num 1))],
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "length")))),
                                    Ident («namespace».Short (implode (lit "v1")))]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Rcall"))))
                      [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tmc_optimise_call"))),
                                        Ident («namespace».Short (implode (lit "v6")))],
                                    Ident («namespace».Short (implode (lit "v9")))],
                                Ident («namespace».Short (implode (lit "v5")))],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_2")))))
                              [Ident («namespace».Short (implode (lit "v10")))]],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op_1")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Intop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Const_2")))))
                                  [Ident («namespace».Short (implode (lit "v7")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]])]))))]
    (implode (lit "bvi_tmc_cb_to_bvi_worker_aux"))

/- HOL4: from_bvlProg_env_153 = write «bvi_tmc_cb_to_bvi_worker_aux» bvi_tmc_cb_to_bvi_worker_aux_v from_bvlProg_env_152 -/
def from_bvlProg_env_153 : sem_env v :=
  write (implode (lit "bvi_tmc_cb_to_bvi_worker_aux")) bvi_tmc_cb_to_bvi_worker_aux_v from_bvlProg_env_152

/- HOL4: bvi_tmc_finalise_cons_v =
  Closure (merge_env from_bvlProg_env_153 (merge_env from_bviProg_env_21 init_env)) «v1»
    (Con (SOME (Long «explorerProg» (Short «Op_1»)))
       [Con (SOME (Long «explorerProg» (Short «Memop»))) [Con (SOME (Long «explorerProg» (Short «Finalisecons»))) []];
        Con (SOME (Short «::»))
          [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]) -/
def bvi_tmc_finalise_cons_v : v :=
  Closure (merge_env from_bvlProg_env_153 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
      [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
          [Con
              (some
                («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Finalisecons")))))
              []],
        Con (some («namespace».Short (implode (lit "::"))))
          [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
              [Ident («namespace».Short (implode (lit "v1")))],
            Con (some («namespace».Short (implode (lit "[]")))) []]])

/- HOL4: from_bvlProg_env_154 = write «bvi_tmc_finalise_cons» bvi_tmc_finalise_cons_v from_bvlProg_env_153 -/
def from_bvlProg_env_154 : sem_env v :=
  write (implode (lit "bvi_tmc_finalise_cons")) bvi_tmc_finalise_cons_v from_bvlProg_env_153

/- HOL4: bvi_tmc_cb_to_bvi_wrapper_v =
  Closure (merge_env from_bvlProg_env_154 (merge_env from_bviProg_env_21 init_env)) «v5»
    (Fun «v2»
       (Fun «v1»
          (Fun «v4»
             (Fun «v3»
                (Con (SOME (Long «explorerProg» (Short «Let_2»)))
                   [Con (SOME (Short «::»))
                      [App Opapp
                         [App Opapp [App Opapp [Var (Short «bvi_tmc_mut_cons»); Var (Short «v5»)]; Var (Short «v2»)];
                          Var (Short «v4»)]; Con (SOME (Short «[]»)) []];
                    Con (SOME (Long «explorerProg» (Short «Let_2»)))
                      [Con (SOME (Short «::»))
                         [App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [Var (Short «bvi_tmc_cb_to_bvi_worker_aux»);
                                      App Opapp
                                        [App Opapp [Var (Short «bvi_tmc_shift_cb»); Lit (IntLit 1)]; Var (Short «v1»)]];
                                   Var (Short «v3»)]; Lit (IntLit 0)];
                             App Opapp [Var (Long «List» (Short «length»)); Var (Short «v4»)]];
                          Con (SOME (Short «[]»)) []]; App Opapp [Var (Short «bvi_tmc_finalise_cons»); Lit (IntLit 1)]]]))))) -/
def bvi_tmc_cb_to_bvi_wrapper_v : v :=
  Closure (merge_env from_bvlProg_env_154 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v1"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v3"))
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
              [Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bvi_tmc_mut_cons"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v4")))],
                    Con (some («namespace».Short (implode (lit "[]")))) []],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tmc_cb_to_bvi_worker_aux"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvi_tmc_shift_cb"))),
                                                Lit (IntLit (int_of_num 1))],
                                            Ident («namespace».Short (implode (lit "v1")))]],
                                    Ident («namespace».Short (implode (lit "v3")))],
                                Lit (IntLit (int_of_num 0))],
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "length")))),
                                Ident («namespace».Short (implode (lit "v4")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "bvi_tmc_finalise_cons"))),
                        Lit (IntLit (int_of_num 1))]]])))))

/- HOL4: from_bvlProg_env_155 = write «bvi_tmc_cb_to_bvi_wrapper» bvi_tmc_cb_to_bvi_wrapper_v from_bvlProg_env_154 -/
def from_bvlProg_env_155 : sem_env v :=
  write (implode (lit "bvi_tmc_cb_to_bvi_wrapper")) bvi_tmc_cb_to_bvi_wrapper_v from_bvlProg_env_154

/- HOL4: bvi_tmc_rewrite_wrapper_v =
  Recclosure (merge_env from_bvlProg_env_155 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tmc_rewrite_wrapper»,«v49»,
      Fun «v50»
        (Fun «v51»
           (Fun «v52»
              (Mat (Var (Short «v52»))
                 [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                   Let (SOME «v6»)
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_tmc_rewrite_wrapper»); Var (Short «v49»)]; Var (Short «v50»)];
                            Var (Short «v51»)]; Var (Short «v8»)])
                     (Let (SOME «v5»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_tmc_rewrite_wrapper»); Var (Short «v49»)];
                                  Var (Short «v50»)]; Var (Short «v51»)]; Var (Short «v7»)])
                        (Mat (Var (Short «v6»))
                           [(Pcon (SOME (Short «None»)) [],
                             Mat (Var (Short «v5»))
                               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                 Con (SOME (Short «Some»))
                                   [Con (SOME (Long «explorerProg» (Short «If_3»)))
                                      [Var (Short «v9»); Var (Short «v8»); Var (Short «v2»)]])]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                             Mat (Var (Short «v5»))
                               [(Pcon (SOME (Short «None»)) [],
                                 Con (SOME (Short «Some»))
                                   [Con (SOME (Long «explorerProg» (Short «If_3»)))
                                      [Var (Short «v9»); Var (Short «v4»); Var (Short «v7»)]]);
                                (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                 Con (SOME (Short «Some»))
                                   [Con (SOME (Long «explorerProg» (Short «If_3»)))
                                      [Var (Short «v9»); Var (Short «v4»); Var (Short «v3»)]])])])));
                  (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v22»; Pvar «v21»],
                   Mat
                     (App Opapp
                        [App Opapp [App Opapp [Var (Short «bvi_tmc_float_call»); Var (Short «v51»)]; Var (Short «v49»)];
                         Con (SOME (Long «explorerProg» (Short «Let_2»))) [Var (Short «v22»); Var (Short «v21»)]])
                     [(Pcon (SOME (Short «None»)) [],
                       Mat
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «bvi_tmc_rewrite_wrapper»); Var (Short «v49»)];
                                   Var (Short «v50»)];
                                App (Arith Add IntT)
                                  [Var (Short «v51»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v22»)]]];
                             Var (Short «v21»)])
                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Short «Some»)) [Pvar «v10»],
                           Con (SOME (Short «Some»))
                             [Con (SOME (Long «explorerProg» (Short «Let_2»))) [Var (Short «v22»); Var (Short «v10»)]])]);
                      (Pcon (SOME (Short «Some»)) [Pvar «v20»],
                       Mat
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «bvi_tmc_bvi_to_cb»); Var (Short «v51»)]; Var (Short «v49»)];
                             Var (Short «v20»)])
                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Short «Some»)) [Pvar «v19»],
                           Mat (Var (Short «v19»))
                             [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                               Mat (Var (Short «v17»))
                                 [(Pcon (SOME (Short «Callblock»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»],
                                   Con (SOME (Short «Some»))
                                     [Con (SOME (Long «explorerProg» (Short «Let_2»)))
                                        [Var (Short «v18»);
                                         App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [App Opapp
                                                       [Var (Short «bvi_tmc_cb_to_bvi_wrapper»); Var (Short «v14»)];
                                                     Var (Short «v13»)]; Var (Short «v12»)]; Var (Short «v11»)];
                                            Var (Short «v50»)]]]);
                                  (Pcon (SOME (Short «Rcall»)) [Pvar «v16»; Pvar «v15»],Con (SOME (Short «None»)) [])])])])]);
                  (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v23»],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v25»],
                   App Opapp
                     [App Opapp
                        [Var (Long «Option» (Short «map»));
                         Fun «v24» (Con (SOME (Long «explorerProg» (Short «Tick_3»))) [Var (Short «v24»)])];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_tmc_rewrite_wrapper»); Var (Short «v49»)]; Var (Short «v50»)];
                            Var (Short «v51»)]; Var (Short «v25»)]]);
                  (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
                   Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v31»; Pvar «v30»],
                   Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v42»; Pvar «v41»],
                   Mat
                     (App Opapp
                        [App Opapp [App Opapp [Var (Short «bvi_tmc_bvi_to_cb»); Var (Short «v51»)]; Var (Short «v49»)];
                         Con (SOME (Long «explorerProg» (Short «Op_1»))) [Var (Short «v42»); Var (Short «v41»)]])
                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                      (Pcon (SOME (Short «Some»)) [Pvar «v40»],
                       Mat (Var (Short «v40»))
                         [(Pcon NONE [Pvar «v39»; Pvar «v38»],
                           Mat (Var (Short «v38»))
                             [(Pcon (SOME (Short «Callblock»)) [Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»],
                               Con (SOME (Short «Some»))
                                 [Con (SOME (Long «explorerProg» (Short «Let_2»)))
                                    [Var (Short «v39»);
                                     App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «bvi_tmc_cb_to_bvi_wrapper»); Var (Short «v35»)];
                                                 Var (Short «v34»)]; Var (Short «v33»)]; Var (Short «v32»)];
                                        Var (Short «v50»)]]]);
                              (Pcon (SOME (Short «Rcall»)) [Pvar «v37»; Pvar «v36»],Con (SOME (Short «None»)) [])])])]);
                  (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
                     [Pvar «v47»; Pvar «v46»; Pvar «v45»; Pvar «v44»; Pvar «v43»],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v48»],Con (SOME (Short «None»)) [])]))))]
    «bvi_tmc_rewrite_wrapper» -/
def bvi_tmc_rewrite_wrapper_v : v :=
  Recclosure (merge_env from_bvlProg_env_155 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tmc_rewrite_wrapper"), implode (lit "v49"),
        Fun (implode (lit "v50"))
          (Fun (implode (lit "v51"))
            (Fun (implode (lit "v52"))
              (Mat (Ident («namespace».Short (implode (lit "v52"))))
                [(Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                      [Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                      [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                    Let (some (implode (lit "v6")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_rewrite_wrapper"))),
                                      Ident («namespace».Short (implode (lit "v49")))],
                                  Ident («namespace».Short (implode (lit "v50")))],
                              Ident («namespace».Short (implode (lit "v51")))],
                          Ident («namespace».Short (implode (lit "v8")))])
                      (Let (some (implode (lit "v5")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tmc_rewrite_wrapper"))),
                                        Ident («namespace».Short (implode (lit "v49")))],
                                    Ident («namespace».Short (implode (lit "v50")))],
                                Ident («namespace».Short (implode (lit "v51")))],
                            Ident («namespace».Short (implode (lit "v7")))])
                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Mat (Ident («namespace».Short (implode (lit "v5"))))
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "If_3")))))
                                          [Ident («namespace».Short (implode (lit "v9"))),
                                            Ident («namespace».Short (implode (lit "v8"))),
                                            Ident («namespace».Short (implode (lit "v2")))]])]),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v4"))],
                              Mat (Ident («namespace».Short (implode (lit "v5"))))
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "If_3")))))
                                          [Ident («namespace».Short (implode (lit "v9"))),
                                            Ident («namespace».Short (implode (lit "v4"))),
                                            Ident («namespace».Short (implode (lit "v7")))]]),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "If_3")))))
                                          [Ident («namespace».Short (implode (lit "v9"))),
                                            Ident («namespace».Short (implode (lit "v4"))),
                                            Ident («namespace».Short (implode (lit "v3")))]])])]))),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                      [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvi_tmc_float_call"))),
                                  Ident («namespace».Short (implode (lit "v51")))],
                              Ident («namespace».Short (implode (lit "v49")))],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_2")))))
                            [Ident («namespace».Short (implode (lit "v22"))),
                              Ident («namespace».Short (implode (lit "v21")))]])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvi_tmc_rewrite_wrapper"))),
                                            Ident («namespace».Short (implode (lit "v49")))],
                                        Ident («namespace».Short (implode (lit "v50")))],
                                    App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v51"))),
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "length")))),
                                            Ident («namespace».Short (implode (lit "v22")))]]],
                                Ident («namespace».Short (implode (lit "v21")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v10"))],
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Let_2")))))
                                      [Ident («namespace».Short (implode (lit "v22"))),
                                        Ident («namespace».Short (implode (lit "v10")))]])]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v20"))],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tmc_bvi_to_cb"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v20")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v19"))],
                                Mat (Ident («namespace».Short (implode (lit "v19"))))
                                  [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                      Mat (Ident («namespace».Short (implode (lit "v17"))))
                                        [(Pcon (some («namespace».Short (implode (lit "Callblock"))))
                                              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
                                                Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Let_2")))))
                                                  [Ident («namespace».Short (implode (lit "v18"))),
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "bvi_tmc_cb_to_bvi_wrapper"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v14")))],
                                                                    Ident («namespace».Short (implode (lit "v13")))],
                                                                Ident («namespace».Short (implode (lit "v12")))],
                                                            Ident («namespace».Short (implode (lit "v11")))],
                                                        Ident («namespace».Short (implode (lit "v50")))]]]),
                                          (Pcon (some («namespace».Short (implode (lit "Rcall"))))
                                              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                            Con (some («namespace».Short (implode (lit "None")))) [])])])])]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                      [Pvar (implode (lit "v23"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                      [Pvar (implode (lit "v25"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v24"))
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Tick_3")))))
                                [Ident («namespace».Short (implode (lit "v24")))])],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tmc_rewrite_wrapper"))),
                                        Ident («namespace».Short (implode (lit "v49")))],
                                    Ident («namespace».Short (implode (lit "v50")))],
                                Ident («namespace».Short (implode (lit "v51")))],
                            Ident («namespace».Short (implode (lit "v25")))]]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                      [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                        Pvar (implode (lit "v26"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                      [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                      [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvi_tmc_bvi_to_cb"))),
                                  Ident («namespace».Short (implode (lit "v51")))],
                              Ident («namespace».Short (implode (lit "v49")))],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_1")))))
                            [Ident («namespace».Short (implode (lit "v42"))),
                              Ident («namespace».Short (implode (lit "v41")))]])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v40"))],
                          Mat (Ident («namespace».Short (implode (lit "v40"))))
                            [(Pcon none [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                                Mat (Ident («namespace».Short (implode (lit "v38"))))
                                  [(Pcon (some («namespace».Short (implode (lit "Callblock"))))
                                        [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
                                          Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                                      Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Let_2")))))
                                            [Ident («namespace».Short (implode (lit "v39"))),
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "bvi_tmc_cb_to_bvi_wrapper"))),
                                                                  Ident («namespace».Short (implode (lit "v35")))],
                                                              Ident («namespace».Short (implode (lit "v34")))],
                                                          Ident («namespace».Short (implode (lit "v33")))],
                                                      Ident («namespace».Short (implode (lit "v32")))],
                                                  Ident («namespace».Short (implode (lit "v50")))]]]),
                                    (Pcon (some («namespace».Short (implode (lit "Rcall"))))
                                        [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                                      Con (some («namespace».Short (implode (lit "None")))) [])])])]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                      [Pvar (implode (lit "v47")), Pvar (implode (lit "v46")), Pvar (implode (lit "v45")),
                        Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Return_2")))))
                      [Pvar (implode (lit "v48"))],
                    Con (some («namespace».Short (implode (lit "None")))) [])]))))]
    (implode (lit "bvi_tmc_rewrite_wrapper"))

/- HOL4: from_bvlProg_env_156 = write «bvi_tmc_rewrite_wrapper» bvi_tmc_rewrite_wrapper_v from_bvlProg_env_155 -/
def from_bvlProg_env_156 : sem_env v :=
  write (implode (lit "bvi_tmc_rewrite_wrapper")) bvi_tmc_rewrite_wrapper_v from_bvlProg_env_155

/- HOL4: bvi_tmc_fill_hole_v =
  Closure (merge_env from_bvlProg_env_156 (merge_env from_bviProg_env_21 init_env)) «v3»
    (Fun «v2»
       (Fun «v1»
          (Con (SOME (Long «explorerProg» (Short «Op_1»)))
             [Con (SOME (Long «explorerProg» (Short «Memop»)))
                [Con (SOME (Long «explorerProg» (Short «Updatecons»))) []];
              Con (SOME (Short «::»))
                [Var (Short «v1»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v2»)];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]]]))) -/
def bvi_tmc_fill_hole_v : v :=
  Closure (merge_env from_bvlProg_env_156 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v1"))
        (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
          [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
              [Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Updatecons")))))
                  []],
            Con (some («namespace».Short (implode (lit "::"))))
              [Ident («namespace».Short (implode (lit "v1"))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                      [Ident («namespace».Short (implode (lit "v2")))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_2")))))
                          [Ident («namespace».Short (implode (lit "v3")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: from_bvlProg_env_157 = write «bvi_tmc_fill_hole» bvi_tmc_fill_hole_v from_bvlProg_env_156 -/
def from_bvlProg_env_157 : sem_env v :=
  write (implode (lit "bvi_tmc_fill_hole")) bvi_tmc_fill_hole_v from_bvlProg_env_156

/- HOL4: bvi_tmc_cb_to_bvi_worker_v =
  Closure (merge_env from_bvlProg_env_157 (merge_env from_bviProg_env_21 init_env)) «v8»
    (Fun «v10»
       (Fun «v7»
          (Fun «v9»
             (Mat (Var (Short «v8»))
                [(Pcon (SOME (Short «Callblock»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                  Con (SOME (Long «explorerProg» (Short «Let_2»)))
                    [Con (SOME (Short «::»))
                       [App Opapp
                          [App Opapp [App Opapp [Var (Short «bvi_tmc_mut_cons»); Var (Short «v4»)]; Var (Short «v3»)];
                           Var (Short «v1»)]; Con (SOME (Short «[]»)) []];
                     Con (SOME (Long «explorerProg» (Short «Let_2»)))
                       [Con (SOME (Short «::»))
                          [App Opapp
                             [App Opapp
                                [App Opapp
                                   [Var (Short «bvi_tmc_update_cons»);
                                    Con (SOME (Long «explorerProg» (Short «Var_2»)))
                                      [App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 1)]]];
                                 Con (SOME (Long «explorerProg» (Short «Var_2»)))
                                   [App (Arith Add IntT) [Var (Short «v9»); Lit (IntLit 1)]]];
                              Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)]];
                           Con (SOME (Short «[]»)) []];
                        App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp
                                   [Var (Short «bvi_tmc_cb_to_bvi_worker_aux»);
                                    App Opapp
                                      [App Opapp [Var (Short «bvi_tmc_shift_cb»); Lit (IntLit 2)]; Var (Short «v2»)]];
                                 Var (Short «v10»)]; Lit (IntLit 1)];
                           App Opapp [Var (Long «List» (Short «length»)); Var (Short «v1»)]]]]);
                 (Pcon (SOME (Short «Rcall»)) [Pvar «v6»; Pvar «v5»],
                  App Opapp
                    [App Opapp
                       [App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «bvi_tmc_optimise_call»); Var (Short «v6»)]; Var (Short «v10»)];
                           Var (Short «v5»)]; Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v7»)]];
                     Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v9»)]])])))) -/
def bvi_tmc_cb_to_bvi_worker_v : v :=
  Closure (merge_env from_bvlProg_env_157 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v10"))
      (Fun (implode (lit "v7"))
        (Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon (some («namespace».Short (implode (lit "Callblock"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                    Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_mut_cons"))),
                                    Ident («namespace».Short (implode (lit "v4")))],
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v1")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tmc_update_cons"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v7"))),
                                                Lit (IntLit (int_of_num 1))]]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_2")))))
                                      [App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "v9"))),
                                            Lit (IntLit (int_of_num 1))]]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_2")))))
                                  [Lit (IntLit (int_of_num 0))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tmc_cb_to_bvi_worker_aux"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvi_tmc_shift_cb"))),
                                                Lit (IntLit (int_of_num 2))],
                                            Ident («namespace».Short (implode (lit "v2")))]],
                                    Ident («namespace».Short (implode (lit "v10")))],
                                Lit (IntLit (int_of_num 1))],
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "length")))),
                                Ident («namespace».Short (implode (lit "v1")))]]]]),
              (Pcon (some («namespace».Short (implode (lit "Rcall"))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_optimise_call"))),
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v10")))],
                            Ident («namespace».Short (implode (lit "v5")))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_2")))))
                          [Ident («namespace».Short (implode (lit "v7")))]],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                      [Ident («namespace».Short (implode (lit "v9")))]])]))))

/- HOL4: from_bvlProg_env_158 = write «bvi_tmc_cb_to_bvi_worker» bvi_tmc_cb_to_bvi_worker_v from_bvlProg_env_157 -/
def from_bvlProg_env_158 : sem_env v :=
  write (implode (lit "bvi_tmc_cb_to_bvi_worker")) bvi_tmc_cb_to_bvi_worker_v from_bvlProg_env_157

/- HOL4: bvi_tmc_rewrite_worker_v =
  Recclosure (merge_env from_bvlProg_env_158 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tmc_rewrite_worker»,«v39»,
      Fun «v40»
        (Fun «v41»
           (Fun «v42»
              (Fun «v43»
                 (Fun «v44»
                    (Mat (Var (Short «v44»))
                       [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_tmc_fill_hole»); Var (Short «v41»)]; Var (Short «v42»)];
                            Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v1»)]]);
                        (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                         Let (SOME «v3»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «bvi_tmc_rewrite_worker»); Var (Short «v39»)];
                                           Var (Short «v40»)]; Var (Short «v41»)]; Var (Short «v42»)];
                                  Var (Short «v43»)]; Var (Short «v5»)])
                           (Let (SOME «v2»)
                              (App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «bvi_tmc_rewrite_worker»); Var (Short «v39»)];
                                              Var (Short «v40»)]; Var (Short «v41»)]; Var (Short «v42»)];
                                     Var (Short «v43»)]; Var (Short «v4»)])
                              (Con (SOME (Long «explorerProg» (Short «If_3»)))
                                 [Var (Short «v6»); Var (Short «v3»); Var (Short «v2»)])));
                        (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v14»; Pvar «v13»],
                         Mat
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_tmc_float_call»); Var (Short «v43»)]; Var (Short «v39»)];
                               Con (SOME (Long «explorerProg» (Short «Let_2»))) [Var (Short «v14»); Var (Short «v13»)]])
                           [(Pcon (SOME (Short «None»)) [],
                             Let (SOME «v7») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v14»)])
                               (Con (SOME (Long «explorerProg» (Short «Let_2»)))
                                  [Var (Short «v14»);
                                   App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp [Var (Short «bvi_tmc_rewrite_worker»); Var (Short «v39»)];
                                                  Var (Short «v40»)];
                                               App (Arith Add IntT) [Var (Short «v41»); Var (Short «v7»)]];
                                            App (Arith Add IntT) [Var (Short «v42»); Var (Short «v7»)]];
                                         App (Arith Add IntT) [Var (Short «v43»); Var (Short «v7»)]]; Var (Short «v13»)]]));
                            (Pcon (SOME (Short «Some»)) [Pvar «v12»],
                             Mat
                               (App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «bvi_tmc_bvi_to_cb»); Var (Short «v43»)]; Var (Short «v39»)];
                                   Var (Short «v12»)])
                               [(Pcon (SOME (Short «None»)) [],
                                 App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «bvi_tmc_fill_hole»); Var (Short «v41»)];
                                       Var (Short «v42»)]; Var (Short «v12»)]);
                                (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                                 Mat (Var (Short «v11»))
                                   [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                     Let (SOME «v8») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v10»)])
                                       (Con (SOME (Long «explorerProg» (Short «Let_2»)))
                                          [Var (Short «v10»);
                                           App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp [Var (Short «bvi_tmc_cb_to_bvi_worker»); Var (Short «v9»)];
                                                    Var (Short «v40»)];
                                                 App (Arith Add IntT) [Var (Short «v8»); Var (Short «v41»)]];
                                              App (Arith Add IntT) [Var (Short «v8»); Var (Short «v42»)]]]))])])]);
                        (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v15»],
                         Con (SOME (Long «explorerProg» (Short «Raise_3»))) [Var (Short «v15»)]);
                        (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v16»],
                         Con (SOME (Long «explorerProg» (Short «Tick_3»)))
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «bvi_tmc_rewrite_worker»); Var (Short «v39»)];
                                           Var (Short «v40»)]; Var (Short «v41»)]; Var (Short «v42»)];
                                  Var (Short «v43»)]; Var (Short «v16»)]]);
                        (Pcon (SOME (Long «explorerProg» (Short «Call_3»)))
                           [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
                         Mat
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_tmc_bvi_to_cb»); Var (Short «v43»)]; Var (Short «v39»)];
                               Con (SOME (Long «explorerProg» (Short «Call_3»)))
                                 [Var (Short «v24»); Var (Short «v23»); Var (Short «v22»); Var (Short «v21»)]])
                           [(Pcon (SOME (Short «None»)) [],
                             App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «bvi_tmc_fill_hole»); Var (Short «v41»)]; Var (Short «v42»)];
                                Con (SOME (Long «explorerProg» (Short «Call_3»)))
                                  [Var (Short «v24»); Var (Short «v23»); Var (Short «v22»); Var (Short «v21»)]]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v20»],
                             Mat (Var (Short «v20»))
                               [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                 Let (SOME «v17») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v19»)])
                                   (Con (SOME (Long «explorerProg» (Short «Let_2»)))
                                      [Var (Short «v19»);
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «bvi_tmc_cb_to_bvi_worker»); Var (Short «v18»)];
                                                Var (Short «v40»)];
                                             App (Arith Add IntT) [Var (Short «v17»); Var (Short «v41»)]];
                                          App (Arith Add IntT) [Var (Short «v17»); Var (Short «v42»)]]]))])]);
                        (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v26»; Pvar «v25»],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_tmc_fill_hole»); Var (Short «v41»)]; Var (Short «v42»)];
                            Con (SOME (Long «explorerProg» (Short «Force_2»))) [Var (Short «v26»); Var (Short «v25»)]]);
                        (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v32»; Pvar «v31»],
                         Mat
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_tmc_bvi_to_cb»); Var (Short «v43»)]; Var (Short «v39»)];
                               Con (SOME (Long «explorerProg» (Short «Op_1»))) [Var (Short «v32»); Var (Short «v31»)]])
                           [(Pcon (SOME (Short «None»)) [],
                             App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «bvi_tmc_fill_hole»); Var (Short «v41»)]; Var (Short «v42»)];
                                Con (SOME (Long «explorerProg» (Short «Op_1»))) [Var (Short «v32»); Var (Short «v31»)]]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v30»],
                             Mat (Var (Short «v30»))
                               [(Pcon NONE [Pvar «v29»; Pvar «v28»],
                                 Let (SOME «v27») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v29»)])
                                   (Con (SOME (Long «explorerProg» (Short «Let_2»)))
                                      [Var (Short «v29»);
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «bvi_tmc_cb_to_bvi_worker»); Var (Short «v28»)];
                                                Var (Short «v40»)];
                                             App (Arith Add IntT) [Var (Short «v27»); Var (Short «v41»)]];
                                          App (Arith Add IntT) [Var (Short «v27»); Var (Short «v42»)]]]))])]);
                        (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
                           [Pvar «v37»; Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_tmc_fill_hole»); Var (Short «v41»)]; Var (Short «v42»)];
                            Con (SOME (Long «explorerProg» (Short «Letcall»)))
                              [Var (Short «v37»); Var (Short «v36»); Var (Short «v35»); Var (Short «v34»);
                               Var (Short «v33»)]]);
                        (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v38»],
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «bvi_tmc_fill_hole»); Var (Short «v41»)]; Var (Short «v42»)];
                            Con (SOME (Long «explorerProg» (Short «Return_2»))) [Var (Short «v38»)]])]))))))]
    «bvi_tmc_rewrite_worker» -/
def bvi_tmc_rewrite_worker_v : v :=
  Recclosure (merge_env from_bvlProg_env_158 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tmc_rewrite_worker"), implode (lit "v39"),
        Fun (implode (lit "v40"))
          (Fun (implode (lit "v41"))
            (Fun (implode (lit "v42"))
              (Fun (implode (lit "v43"))
                (Fun (implode (lit "v44"))
                  (Mat (Ident («namespace».Short (implode (lit "v44"))))
                    [(Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_2")))))
                          [Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_fill_hole"))),
                                    Ident («namespace».Short (implode (lit "v41")))],
                                Ident («namespace».Short (implode (lit "v42")))],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_2")))))
                              [Ident («namespace».Short (implode (lit "v1")))]]),
                      (Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_3")))))
                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Let (some (implode (lit "v3")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_tmc_rewrite_worker"))),
                                                  Ident («namespace».Short (implode (lit "v39")))],
                                              Ident («namespace».Short (implode (lit "v40")))],
                                          Ident («namespace».Short (implode (lit "v41")))],
                                      Ident («namespace».Short (implode (lit "v42")))],
                                  Ident («namespace».Short (implode (lit "v43")))],
                              Ident («namespace».Short (implode (lit "v5")))])
                          (Let (some (implode (lit "v2")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_tmc_rewrite_worker"))),
                                                    Ident («namespace».Short (implode (lit "v39")))],
                                                Ident («namespace».Short (implode (lit "v40")))],
                                            Ident («namespace».Short (implode (lit "v41")))],
                                        Ident («namespace».Short (implode (lit "v42")))],
                                    Ident («namespace».Short (implode (lit "v43")))],
                                Ident («namespace».Short (implode (lit "v4")))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "If_3")))))
                              [Ident («namespace».Short (implode (lit "v6"))),
                                Ident («namespace».Short (implode (lit "v3"))),
                                Ident («namespace».Short (implode (lit "v2")))]))),
                      (Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Let_2")))))
                          [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                        Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_float_call"))),
                                      Ident («namespace».Short (implode (lit "v43")))],
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_2")))))
                                [Ident («namespace».Short (implode (lit "v14"))),
                                  Ident («namespace».Short (implode (lit "v13")))]])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Let (some (implode (lit "v7")))
                                (App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "length")))),
                                    Ident («namespace».Short (implode (lit "v14")))])
                                (Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_2")))))
                                  [Ident («namespace».Short (implode (lit "v14"))),
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "bvi_tmc_rewrite_worker"))),
                                                            Ident («namespace».Short (implode (lit "v39")))],
                                                        Ident («namespace».Short (implode (lit "v40")))],
                                                    App (Arith ast.Add IntT)
                                                      [Ident («namespace».Short (implode (lit "v41"))),
                                                        Ident («namespace».Short (implode (lit "v7")))]],
                                                App (Arith ast.Add IntT)
                                                  [Ident («namespace».Short (implode (lit "v42"))),
                                                    Ident («namespace».Short (implode (lit "v7")))]],
                                            App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v43"))),
                                                Ident («namespace».Short (implode (lit "v7")))]],
                                        Ident («namespace».Short (implode (lit "v13")))]])),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v12"))],
                              Mat
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvi_tmc_bvi_to_cb"))),
                                            Ident («namespace».Short (implode (lit "v43")))],
                                        Ident («namespace».Short (implode (lit "v39")))],
                                    Ident («namespace».Short (implode (lit "v12")))])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvi_tmc_fill_hole"))),
                                                Ident («namespace».Short (implode (lit "v41")))],
                                            Ident («namespace».Short (implode (lit "v42")))],
                                        Ident («namespace».Short (implode (lit "v12")))]),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v11"))],
                                    Mat (Ident («namespace».Short (implode (lit "v11"))))
                                      [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                          Let (some (implode (lit "v8")))
                                            (App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "length")))),
                                                Ident («namespace».Short (implode (lit "v10")))])
                                            (Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Let_2")))))
                                              [Ident («namespace».Short (implode (lit "v10"))),
                                                App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "bvi_tmc_cb_to_bvi_worker"))),
                                                                Ident («namespace».Short (implode (lit "v9")))],
                                                            Ident («namespace».Short (implode (lit "v40")))],
                                                        App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v8"))),
                                                            Ident («namespace».Short (implode (lit "v41")))]],
                                                    App (Arith ast.Add IntT)
                                                      [Ident («namespace».Short (implode (lit "v8"))),
                                                        Ident («namespace».Short (implode (lit "v42")))]]]))])])]),
                      (Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Raise_3")))))
                          [Pvar (implode (lit "v15"))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Raise_3")))))
                          [Ident («namespace».Short (implode (lit "v15")))]),
                      (Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Tick_3")))))
                          [Pvar (implode (lit "v16"))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Tick_3")))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_tmc_rewrite_worker"))),
                                                    Ident («namespace».Short (implode (lit "v39")))],
                                                Ident («namespace».Short (implode (lit "v40")))],
                                            Ident («namespace».Short (implode (lit "v41")))],
                                        Ident («namespace».Short (implode (lit "v42")))],
                                    Ident («namespace».Short (implode (lit "v43")))],
                                Ident («namespace».Short (implode (lit "v16")))]]),
                      (Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Call_3")))))
                          [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                            Pvar (implode (lit "v21"))],
                        Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_bvi_to_cb"))),
                                      Ident («namespace».Short (implode (lit "v43")))],
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_3")))))
                                [Ident («namespace».Short (implode (lit "v24"))),
                                  Ident («namespace».Short (implode (lit "v23"))),
                                  Ident («namespace».Short (implode (lit "v22"))),
                                  Ident («namespace».Short (implode (lit "v21")))]])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_tmc_fill_hole"))),
                                          Ident («namespace».Short (implode (lit "v41")))],
                                      Ident («namespace».Short (implode (lit "v42")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Call_3")))))
                                    [Ident («namespace».Short (implode (lit "v24"))),
                                      Ident («namespace».Short (implode (lit "v23"))),
                                      Ident («namespace».Short (implode (lit "v22"))),
                                      Ident («namespace».Short (implode (lit "v21")))]]),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v20"))],
                              Mat (Ident («namespace».Short (implode (lit "v20"))))
                                [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                    Let (some (implode (lit "v17")))
                                      (App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "length")))),
                                          Ident («namespace».Short (implode (lit "v19")))])
                                      (Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_2")))))
                                        [Ident («namespace».Short (implode (lit "v19"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "bvi_tmc_cb_to_bvi_worker"))),
                                                          Ident («namespace».Short (implode (lit "v18")))],
                                                      Ident («namespace».Short (implode (lit "v40")))],
                                                  App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "v17"))),
                                                      Ident («namespace».Short (implode (lit "v41")))]],
                                              App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v17"))),
                                                  Ident («namespace».Short (implode (lit "v42")))]]]))])]),
                      (Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Force_2")))))
                          [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_fill_hole"))),
                                    Ident («namespace».Short (implode (lit "v41")))],
                                Ident («namespace».Short (implode (lit "v42")))],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Force_2")))))
                              [Ident («namespace».Short (implode (lit "v26"))),
                                Ident («namespace».Short (implode (lit "v25")))]]),
                      (Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op_1")))))
                          [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                        Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_bvi_to_cb"))),
                                      Ident («namespace».Short (implode (lit "v43")))],
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_1")))))
                                [Ident («namespace».Short (implode (lit "v32"))),
                                  Ident («namespace».Short (implode (lit "v31")))]])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_tmc_fill_hole"))),
                                          Ident («namespace».Short (implode (lit "v41")))],
                                      Ident («namespace».Short (implode (lit "v42")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_1")))))
                                    [Ident («namespace».Short (implode (lit "v32"))),
                                      Ident («namespace».Short (implode (lit "v31")))]]),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v30"))],
                              Mat (Ident («namespace».Short (implode (lit "v30"))))
                                [(Pcon none [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                                    Let (some (implode (lit "v27")))
                                      (App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "length")))),
                                          Ident («namespace».Short (implode (lit "v29")))])
                                      (Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_2")))))
                                        [Ident («namespace».Short (implode (lit "v29"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "bvi_tmc_cb_to_bvi_worker"))),
                                                          Ident («namespace».Short (implode (lit "v28")))],
                                                      Ident («namespace».Short (implode (lit "v40")))],
                                                  App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "v27"))),
                                                      Ident («namespace».Short (implode (lit "v41")))]],
                                              App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v27"))),
                                                  Ident («namespace».Short (implode (lit "v42")))]]]))])]),
                      (Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Letcall")))))
                          [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35")),
                            Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_fill_hole"))),
                                    Ident («namespace».Short (implode (lit "v41")))],
                                Ident («namespace».Short (implode (lit "v42")))],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Letcall")))))
                              [Ident («namespace».Short (implode (lit "v37"))),
                                Ident («namespace».Short (implode (lit "v36"))),
                                Ident («namespace».Short (implode (lit "v35"))),
                                Ident («namespace».Short (implode (lit "v34"))),
                                Ident («namespace».Short (implode (lit "v33")))]]),
                      (Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Return_2")))))
                          [Pvar (implode (lit "v38"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_fill_hole"))),
                                    Ident («namespace».Short (implode (lit "v41")))],
                                Ident («namespace».Short (implode (lit "v42")))],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Return_2")))))
                              [Ident («namespace».Short (implode (lit "v38")))]])]))))))]
    (implode (lit "bvi_tmc_rewrite_worker"))

/- HOL4: from_bvlProg_env_159 = write «bvi_tmc_rewrite_worker» bvi_tmc_rewrite_worker_v from_bvlProg_env_158 -/
def from_bvlProg_env_159 : sem_env v :=
  write (implode (lit "bvi_tmc_rewrite_worker")) bvi_tmc_rewrite_worker_v from_bvlProg_env_158

/- HOL4: bvi_tmc_compile_exp_v =
  Closure (merge_env from_bvlProg_env_159 (merge_env from_bviProg_env_21 init_env)) «v5»
    (Fun «v6»
       (Fun «v3»
          (Fun «v4»
             (Mat
                (App Opapp
                   [App Opapp
                      [App Opapp [App Opapp [Var (Short «bvi_tmc_rewrite_wrapper»); Var (Short «v5»)]; Var (Short «v6»)];
                       Var (Short «v3»)]; Var (Short «v4»)])
                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                 (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                  Let (SOME «v1»)
                    (App Opapp
                       [App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «bvi_tmc_rewrite_worker»); Var (Short «v5»)];
                                    Var (Short «v6»)]; Var (Short «v3»)];
                              App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]; Var (Short «v3»)];
                        Var (Short «v4»)]) (Con (SOME (Short «Some»)) [Con NONE [Var (Short «v2»); Var (Short «v1»)]]))])))) -/
def bvi_tmc_compile_exp_v : v :=
  Closure (merge_env from_bvlProg_env_159 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Mat
            (App Opapp
              [App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_tmc_rewrite_wrapper"))),
                            Ident («namespace».Short (implode (lit "v5")))],
                        Ident («namespace».Short (implode (lit "v6")))],
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v4")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                Let (some (implode (lit "v1")))
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_tmc_rewrite_worker"))),
                                          Ident («namespace».Short (implode (lit "v5")))],
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  Ident («namespace».Short (implode (lit "v3")))],
                              App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]],
                          Ident («namespace».Short (implode (lit "v3")))],
                      Ident («namespace».Short (implode (lit "v4")))])
                  (Con (some («namespace».Short (implode (lit "Some"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))]]))]))))

/- HOL4: from_bvlProg_env_160 = write «bvi_tmc_compile_exp» bvi_tmc_compile_exp_v from_bvlProg_env_159 -/
def from_bvlProg_env_160 : sem_env v :=
  write (implode (lit "bvi_tmc_compile_exp")) bvi_tmc_compile_exp_v from_bvlProg_env_159

/- HOL4: bvi_tmc_compile_each_v =
  Recclosure (merge_env from_bvlProg_env_160 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tmc_compile_each»,«v18»,
      Fun «v19»
        (Mat (Var (Short «v19»))
           [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v18»); Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],
             Mat (Var (Short «v17»))
               [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                 Mat (Var (Short «v14»))
                   [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                     Mat (Var (Short «v12»))
                       [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                         Mat
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «bvi_tmc_compile_exp»); Var (Short «v15»)];
                                     Var (Short «v18»)]; Var (Short «v13»)]; Var (Short «v11»)])
                           [(Pcon (SOME (Short «None»)) [],
                             Let (SOME «v3»)
                               (App Opapp
                                  [App Opapp [Var (Short «bvi_tmc_compile_each»); Var (Short «v18»)]; Var (Short «v16»)])
                               (Mat (Var (Short «v3»))
                                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                    Con NONE
                                      [Var (Short «v2»);
                                       Con (SOME (Short «::»))
                                         [Con NONE
                                            [Var (Short «v15»);
                                             Con NONE
                                               [Var (Short «v13»); Con NONE [Var (Short «v11»); Var (Short «v10»)]]];
                                          Var (Short «v1»)]])]));
                            (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                             Mat (Var (Short «v9»))
                               [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                 Let (SOME «v6»)
                                   (App Opapp
                                      [App Opapp
                                         [Var (Short «bvi_tmc_compile_each»);
                                          App (Arith Add IntT)
                                            [Var (Short «v18»); Var (Short «backend_common_bvl_to_bvi_namespaces»)]];
                                       Var (Short «v16»)])
                                   (Mat (Var (Short «v6»))
                                      [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                        Con NONE
                                          [Var (Short «v5»);
                                           Con (SOME (Short «::»))
                                             [Con NONE
                                                [Var (Short «v15»);
                                                 Con NONE
                                                   [Var (Short «v13»); Con NONE [Var (Short «v8»); Var (Short «v10»)]]];
                                              Con (SOME (Short «::»))
                                                [Con NONE
                                                   [Var (Short «v18»);
                                                    Con NONE
                                                      [App (Arith Add IntT) [Var (Short «v13»); Lit (IntLit 2)];
                                                       Con NONE
                                                         [Var (Short «v7»);
                                                          App Opapp
                                                            [App Opapp
                                                               [Var (Short «backend_common_add_annotation»);
                                                                Con (SOME (Long «explorerProg» (Short «Bvi_worker»))) []];
                                                             Var (Short «v10»)]]]]; Var (Short «v4»)]]])]))])])])])])]))]
    «bvi_tmc_compile_each» -/
def bvi_tmc_compile_each_v : v :=
  Recclosure (merge_env from_bvlProg_env_160 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tmc_compile_each"), implode (lit "v18"),
        Fun (implode (lit "v19"))
          (Mat (Ident («namespace».Short (implode (lit "v19"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Ident («namespace».Short (implode (lit "v18"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                Mat (Ident («namespace».Short (implode (lit "v17"))))
                  [(Pcon none [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                      Mat (Ident («namespace».Short (implode (lit "v14"))))
                        [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                            Mat (Ident («namespace».Short (implode (lit "v12"))))
                              [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                  Mat
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_tmc_compile_exp"))),
                                                    Ident («namespace».Short (implode (lit "v15")))],
                                                Ident («namespace».Short (implode (lit "v18")))],
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Ident («namespace».Short (implode (lit "v11")))])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Let (some (implode (lit "v3")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_tmc_compile_each"))),
                                                  Ident («namespace».Short (implode (lit "v18")))],
                                              Ident («namespace».Short (implode (lit "v16")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [Ident («namespace».Short (implode (lit "v15"))),
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v13"))),
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v11"))),
                                                                    Ident («namespace».Short (implode (lit "v10")))]]],
                                                        Ident («namespace».Short (implode (lit "v1")))]])])),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v9"))],
                                        Mat (Ident («namespace».Short (implode (lit "v9"))))
                                          [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                              Let (some (implode (lit "v6")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bvi_tmc_compile_each"))),
                                                        App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v18"))),
                                                            Ident
                                                              («namespace».Short
                                                                (implode
                                                                  (lit "backend_common_bvl_to_bvi_namespaces")))]],
                                                    Ident («namespace».Short (implode (lit "v16")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v5"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con none
                                                                [Ident («namespace».Short (implode (lit "v15"))),
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v13"))),
                                                                      Con none
                                                                        [Ident («namespace».Short (implode (lit "v8"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v10")))]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con none
                                                                    [Ident («namespace».Short (implode (lit "v18"))),
                                                                      Con none
                                                                        [App (Arith ast.Add IntT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v13"))),
                                                                              Lit (IntLit (int_of_num 2))],
                                                                          Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v7"))),
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "backend_common_add_annotation"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Bvi_worker")))))
                                                                                        []],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v10")))]]]],
                                                                  Ident
                                                                    («namespace».Short
                                                                      (implode (lit "v4")))]]])]))])])])])])]))]
    (implode (lit "bvi_tmc_compile_each"))

/- HOL4: from_bvlProg_env_161 = write «bvi_tmc_compile_each» bvi_tmc_compile_each_v from_bvlProg_env_160 -/
def from_bvlProg_env_161 : sem_env v :=
  write (implode (lit "bvi_tmc_compile_each")) bvi_tmc_compile_each_v from_bvlProg_env_160

/- HOL4: bvi_tmc_compile_prog_v =
  Closure (merge_env from_bvlProg_env_161 (merge_env from_bviProg_env_21 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If (Var (Short «v1»))
             (App Opapp [App Opapp [Var (Short «bvi_tmc_compile_each»); Var (Short «v2»)]; Var (Short «v3»)])
             (Con NONE [Var (Short «v2»); Var (Short «v3»)])))) -/
def bvi_tmc_compile_prog_v : v :=
  Closure (merge_env from_bvlProg_env_161 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (If (Ident («namespace».Short (implode (lit "v1"))))
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "bvi_tmc_compile_each"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              Ident («namespace».Short (implode (lit "v3")))])
          (Con none [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v3")))]))))

/- HOL4: from_bvlProg_env_162 = write «bvi_tmc_compile_prog» bvi_tmc_compile_prog_v from_bvlProg_env_161 -/
def from_bvlProg_env_162 : sem_env v :=
  write (implode (lit "bvi_tmc_compile_prog")) bvi_tmc_compile_prog_v from_bvlProg_env_161

/- HOL4: bvl_to_bvi_compile_v =
  Closure (merge_env from_bvlProg_env_162 (merge_env from_bviProg_env_21 init_env)) «v20»
    (Fun «v18»
       (Fun «v19»
          (Let (SOME «v17»)
             (App Opapp
                [App Opapp
                   [App Opapp
                      [App Opapp
                         [Var (Short «bvl_inline_compile_prog»);
                          App Opapp
                            [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefinline_size_limit»));
                             Var (Short «v18»)]];
                       App Opapp
                         [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq»));
                          Var (Short «v18»)]];
                    App Opapp
                      [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefexp_cut»)); Var (Short «v18»)]];
                 Var (Short «v19»)])
             (Mat (Var (Short «v17»))
                [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                  Let (SOME «v14»)
                    (App Opapp
                       [App Opapp [App Opapp [Var (Short «bvl_to_bvi_compile_prog»); Var (Short «v20»)]; Lit (IntLit 0)];
                        Var (Short «v15»)])
                    (Mat (Var (Short «v14»))
                       [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                         Mat (Var (Short «v12»))
                           [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                             Let (SOME «v9»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Short «bvi_tailrec_compile_prog»);
                                         App Opapp
                                           [Var
                                              (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefdo_tailrec»));
                                            Var (Short «v18»)]];
                                      App (Arith Add IntT) [Var (Short «backend_common_bvl_num_stubs»); Lit (IntLit 2)]];
                                   Var (Short «v11»)])
                               (Mat (Var (Short «v9»))
                                  [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                    Let (SOME «v6»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «bvi_tmc_compile_prog»);
                                                App Opapp
                                                  [Var
                                                     (Long «from_labProg»
                                                        (Short «bvl_to_bvi_recordtypeconfigseldefdo_tmc»));
                                                   Var (Short «v18»)]];
                                             App (Arith Add IntT)
                                               [Var (Short «backend_common_bvl_num_stubs»); Lit (IntLit 3)]];
                                          Var (Short «v7»)])
                                      (Mat (Var (Short «v6»))
                                         [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                           Let (SOME «v3»)
                                             (App Opapp [Var (Short «bvi_inline_compile_prog»); Var (Short «v4»)])
                                             (Mat (Var (Short «v3»))
                                                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                                  Con NONE
                                                    [Var (Short «v13»);
                                                     Con NONE
                                                       [Var (Short «v1»);
                                                        Con NONE
                                                          [Var (Short «v16»);
                                                           Con NONE
                                                             [Var (Short «v2»);
                                                              Con NONE
                                                                [Var (Short «v10»);
                                                                 Con NONE [Var (Short «v8»); Var (Short «v5»)]]]]]])]))]))]))])]))])))) -/
def bvl_to_bvi_compile_v : v :=
  Closure (merge_env from_bvlProg_env_162 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v20"))
    (Fun (implode (lit "v18"))
      (Fun (implode (lit "v19"))
        (Let (some (implode (lit "v17")))
          (App Opapp
            [App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvl_inline_compile_prog"))),
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short
                                    (implode (lit "bvl_to_bvi_recordtypeconfigseldefinline_size_limit")))),
                              Ident («namespace».Short (implode (lit "v18")))]],
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq")))),
                          Ident («namespace».Short (implode (lit "v18")))]],
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "bvl_to_bvi_recordtypeconfigseldefexp_cut")))),
                      Ident («namespace».Short (implode (lit "v18")))]],
              Ident («namespace».Short (implode (lit "v19")))])
          (Mat (Ident («namespace».Short (implode (lit "v17"))))
            [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                Let (some (implode (lit "v14")))
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_prog"))),
                              Ident («namespace».Short (implode (lit "v20")))],
                          Lit (IntLit (int_of_num 0))],
                      Ident («namespace».Short (implode (lit "v15")))])
                  (Mat (Ident («namespace».Short (implode (lit "v14"))))
                    [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                        Mat (Ident («namespace».Short (implode (lit "v12"))))
                          [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                              Let (some (implode (lit "v9")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvi_tailrec_compile_prog"))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "bvl_to_bvi_recordtypeconfigseldefdo_tailrec")))),
                                                Ident («namespace».Short (implode (lit "v18")))]],
                                        App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "backend_common_bvl_num_stubs"))),
                                            Lit (IntLit (int_of_num 2))]],
                                    Ident («namespace».Short (implode (lit "v11")))])
                                (Mat (Ident («namespace».Short (implode (lit "v9"))))
                                  [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                      Let (some (implode (lit "v6")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_tmc_compile_prog"))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short
                                                              (implode
                                                                (lit "bvl_to_bvi_recordtypeconfigseldefdo_tmc")))),
                                                        Ident («namespace».Short (implode (lit "v18")))]],
                                                App (Arith ast.Add IntT)
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "backend_common_bvl_num_stubs"))),
                                                    Lit (IntLit (int_of_num 3))]],
                                            Ident («namespace».Short (implode (lit "v7")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                              Let (some (implode (lit "v3")))
                                                (App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_inline_compile_prog"))),
                                                    Ident («namespace».Short (implode (lit "v4")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v13"))),
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v1"))),
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v16"))),
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                                      Con none
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v10"))),
                                                                          Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v8"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit
                                                                                      "v5")))]]]]]])]))]))]))])]))]))))

/- HOL4: from_bvlProg_env_163 = write «bvl_to_bvi_compile» bvl_to_bvi_compile_v from_bvlProg_env_162 -/
def from_bvlProg_env_163 : sem_env v :=
  write (implode (lit "bvl_to_bvi_compile")) bvl_to_bvi_compile_v from_bvlProg_env_162

/- HOL4: bvl_to_bvi_compile_inc_v =
  Closure (merge_env from_bvlProg_env_163 (merge_env from_bviProg_env_21 init_env)) «v4»
    (Fun «v5»
       (Let (SOME «v3»)
          (App Opapp [App Opapp [Var (Short «bvl_to_bvi_compile_list»); Var (Short «v4»)]; Var (Short «v5»)])
          (Mat (Var (Short «v3»))
             [(Pcon NONE [Pvar «v2»; Pvar «v1»],
               Con NONE [Var (Short «v1»); App Opapp [Var (Short «append»); Var (Short «v2»)]])]))) -/
def bvl_to_bvi_compile_inc_v : v :=
  Closure (merge_env from_bvlProg_env_163 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Let (some (implode (lit "v3")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_list"))),
                Ident («namespace».Short (implode (lit "v4")))],
            Ident («namespace».Short (implode (lit "v5")))])
        (Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con none
                [Ident («namespace».Short (implode (lit "v1"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "append"))),
                      Ident («namespace».Short (implode (lit "v2")))]])])))

/- HOL4: from_bvlProg_env_164 = write «bvl_to_bvi_compile_inc» bvl_to_bvi_compile_inc_v from_bvlProg_env_163 -/
def from_bvlProg_env_164 : sem_env v :=
  write (implode (lit "bvl_to_bvi_compile_inc")) bvl_to_bvi_compile_inc_v from_bvlProg_env_163

/- HOL4: bvl_to_bvi_bvl_to_bvi_compile_inc_all_v =
  Closure (merge_env from_bvlProg_env_164 (merge_env from_bviProg_env_21 init_env)) «v21»
    (Fun «v22»
       (Let (SOME «v20»)
          (App Opapp
             [App Opapp
                [App Opapp
                   [App Opapp
                      [App Opapp
                         [Var (Short «bvl_inline_compile_inc»);
                          App Opapp
                            [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefinline_size_limit»));
                             Var (Short «v21»)]];
                       App Opapp
                         [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq»));
                          Var (Short «v21»)]];
                    App Opapp
                      [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefexp_cut»)); Var (Short «v21»)]];
                 App Opapp
                   [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefinlines»)); Var (Short «v21»)]];
              Var (Short «v22»)])
          (Mat (Var (Short «v20»))
             [(Pcon NONE [Pvar «v19»; Pvar «v18»],
               Let (SOME «v17»)
                 (App Opapp
                    [App Opapp
                       [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefinlines_fupd»));
                        App Opapp [Var (Short «const»); Var (Short «v19»)]]; Var (Short «v21»)])
                 (Let (SOME «v16»)
                    (App Opapp
                       [App Opapp
                          [Var (Short «bvl_to_bvi_compile_inc»);
                           App Opapp
                             [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefnext_name1»));
                              Var (Short «v17»)]]; Var (Short «v18»)])
                    (Mat (Var (Short «v16»))
                       [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                         Let (SOME «v13»)
                           (App Opapp
                              [App Opapp
                                 [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefnext_name1_fupd»));
                                  App Opapp [Var (Short «const»); Var (Short «v15»)]]; Var (Short «v17»)])
                           (Let (SOME «v12»)
                              (App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [Var (Short «bvi_tailrec_compile_prog»);
                                        App Opapp
                                          [Var
                                             (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefdo_tailrec»));
                                           Var (Short «v13»)]];
                                     App Opapp
                                       [Var (Long «from_labProg» (Short «bvl_to_bvi_recordtypeconfigseldefnext_name2»));
                                        Var (Short «v13»)]]; Var (Short «v14»)])
                              (Mat (Var (Short «v12»))
                                 [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                                   Let (SOME «v9»)
                                     (App Opapp
                                        [App Opapp
                                           [Var
                                              (Long «from_labProg»
                                                 (Short «bvl_to_bvi_recordtypeconfigseldefnext_name2_fupd»));
                                            App Opapp [Var (Short «const»); Var (Short «v11»)]]; Var (Short «v13»)])
                                     (Let (SOME «v8»)
                                        (App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «bvi_tmc_compile_prog»);
                                                  App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «bvl_to_bvi_recordtypeconfigseldefdo_tmc»));
                                                     Var (Short «v9»)]];
                                               App Opapp
                                                 [Var
                                                    (Long «from_labProg»
                                                       (Short «bvl_to_bvi_recordtypeconfigseldefnext_name3»));
                                                  Var (Short «v9»)]]; Var (Short «v10»)])
                                        (Mat (Var (Short «v8»))
                                           [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                             Let (SOME «v5»)
                                               (App Opapp
                                                  [App Opapp
                                                     [Var
                                                        (Long «from_labProg»
                                                           (Short «bvl_to_bvi_recordtypeconfigseldefnext_name3_fupd»));
                                                      App Opapp [Var (Short «const»); Var (Short «v7»)]];
                                                   Var (Short «v9»)])
                                               (Let (SOME «v4»)
                                                  (App Opapp
                                                     [App Opapp
                                                        [Var (Short «bvi_inline_compile_inc»);
                                                         App Opapp
                                                           [Var
                                                              (Long «from_labProg»
                                                                 (Short «bvl_to_bvi_recordtypeconfigseldefbvi_inlines»));
                                                            Var (Short «v5»)]]; Var (Short «v6»)])
                                                  (Mat (Var (Short «v4»))
                                                     [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                                                       Let (SOME «v1»)
                                                         (App Opapp
                                                            [App Opapp
                                                               [Var
                                                                  (Long «from_labProg»
                                                                     (Short
                                                                        «bvl_to_bvi_recordtypeconfigseldefbvi_inlines_fupd»));
                                                                App Opapp [Var (Short «const»); Var (Short «v3»)]];
                                                             Var (Short «v5»)])
                                                         (Con NONE [Var (Short «v1»); Var (Short «v2»)]))])))])))])))])))]))) -/
def bvl_to_bvi_bvl_to_bvi_compile_inc_all_v : v :=
  Closure (merge_env from_bvlProg_env_164 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v21"))
    (Fun (implode (lit "v22"))
      (Let (some (implode (lit "v20")))
        (App Opapp
          [App Opapp
              [App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvl_inline_compile_inc"))),
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short
                                      (implode (lit "bvl_to_bvi_recordtypeconfigseldefinline_size_limit")))),
                                Ident («namespace».Short (implode (lit "v21")))]],
                        App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short
                                  (implode (lit "bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq")))),
                            Ident («namespace».Short (implode (lit "v21")))]],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "bvl_to_bvi_recordtypeconfigseldefexp_cut")))),
                        Ident («namespace».Short (implode (lit "v21")))]],
                App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "bvl_to_bvi_recordtypeconfigseldefinlines")))),
                    Ident («namespace».Short (implode (lit "v21")))]],
            Ident («namespace».Short (implode (lit "v22")))])
        (Mat (Ident («namespace».Short (implode (lit "v20"))))
          [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
              Let (some (implode (lit "v17")))
                (App Opapp
                  [App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "bvl_to_bvi_recordtypeconfigseldefinlines_fupd")))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "const"))),
                            Ident («namespace».Short (implode (lit "v19")))]],
                    Ident («namespace».Short (implode (lit "v21")))])
                (Let (some (implode (lit "v16")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile_inc"))),
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "bvl_to_bvi_recordtypeconfigseldefnext_name1")))),
                              Ident («namespace».Short (implode (lit "v17")))]],
                      Ident («namespace».Short (implode (lit "v18")))])
                  (Mat (Ident («namespace».Short (implode (lit "v16"))))
                    [(Pcon none [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                        Let (some (implode (lit "v13")))
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short
                                        (implode (lit "bvl_to_bvi_recordtypeconfigseldefnext_name1_fupd")))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "const"))),
                                      Ident («namespace».Short (implode (lit "v15")))]],
                              Ident («namespace».Short (implode (lit "v17")))])
                          (Let (some (implode (lit "v12")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tailrec_compile_prog"))),
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short
                                                  (implode (lit "bvl_to_bvi_recordtypeconfigseldefdo_tailrec")))),
                                            Ident («namespace».Short (implode (lit "v13")))]],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short
                                              (implode (lit "bvl_to_bvi_recordtypeconfigseldefnext_name2")))),
                                        Ident («namespace».Short (implode (lit "v13")))]],
                                Ident («namespace».Short (implode (lit "v14")))])
                            (Mat (Ident («namespace».Short (implode (lit "v12"))))
                              [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                  Let (some (implode (lit "v9")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short
                                                  (implode (lit "bvl_to_bvi_recordtypeconfigseldefnext_name2_fupd")))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "const"))),
                                                Ident («namespace».Short (implode (lit "v11")))]],
                                        Ident («namespace».Short (implode (lit "v13")))])
                                    (Let (some (implode (lit "v8")))
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_tmc_compile_prog"))),
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short
                                                            (implode (lit "bvl_to_bvi_recordtypeconfigseldefdo_tmc")))),
                                                      Ident («namespace».Short (implode (lit "v9")))]],
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short
                                                        (implode (lit "bvl_to_bvi_recordtypeconfigseldefnext_name3")))),
                                                  Ident («namespace».Short (implode (lit "v9")))]],
                                          Ident («namespace».Short (implode (lit "v10")))])
                                      (Mat (Ident («namespace».Short (implode (lit "v8"))))
                                        [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                            Let (some (implode (lit "v5")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short
                                                            (implode
                                                              (lit
                                                                "bvl_to_bvi_recordtypeconfigseldefnext_name3_fupd")))),
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "const"))),
                                                          Ident («namespace».Short (implode (lit "v7")))]],
                                                  Ident («namespace».Short (implode (lit "v9")))])
                                              (Let (some (implode (lit "v4")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvi_inline_compile_inc"))),
                                                        App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short
                                                                  (implode
                                                                    (lit
                                                                      "bvl_to_bvi_recordtypeconfigseldefbvi_inlines")))),
                                                            Ident («namespace».Short (implode (lit "v5")))]],
                                                    Ident («namespace».Short (implode (lit "v6")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v4"))))
                                                  [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                                      Let (some (implode (lit "v1")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "bvl_to_bvi_recordtypeconfigseldefbvi_inlines_fupd")))),
                                                                App Opapp
                                                                  [Ident («namespace».Short (implode (lit "const"))),
                                                                    Ident («namespace».Short (implode (lit "v3")))]],
                                                            Ident («namespace».Short (implode (lit "v5")))])
                                                        (Con none
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Ident
                                                              («namespace».Short
                                                                (implode (lit "v2")))]))])))])))])))])))])))

/- HOL4: from_bvlProg_env_165 =
  write «bvl_to_bvi_bvl_to_bvi_compile_inc_all» bvl_to_bvi_bvl_to_bvi_compile_inc_all_v from_bvlProg_env_164 -/
def from_bvlProg_env_165 : sem_env v :=
  write (implode (lit "bvl_to_bvi_bvl_to_bvi_compile_inc_all")) bvl_to_bvi_bvl_to_bvi_compile_inc_all_v
    from_bvlProg_env_164

/- HOL4: backend_from_bvl_v =
  Closure (merge_env from_bvlProg_env_165 (merge_env from_bviProg_env_21 init_env)) «v18»
    (Fun «v19»
       (Fun «v20»
          (Let (SOME «v17»)
             (App Opapp
                [App Opapp
                   [App Opapp
                      [Var (Short «bvl_to_bvi_compile»);
                       App Opapp
                         [Var (Long «from_labProg» (Short «clos_to_bvl_recordtypeconfigseldefstart»));
                          App Opapp
                            [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefclos_conf»));
                             Var (Short «v19»)]]];
                    App Opapp
                      [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefbvl_conf»)); Var (Short «v19»)]];
                 Var (Short «v20»)])
             (Mat (Var (Short «v17»))
                [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                  Mat (Var (Short «v15»))
                    [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                      Mat (Var (Short «v13»))
                        [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                          Mat (Var (Short «v11»))
                            [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                              Mat (Var (Short «v9»))
                                [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                  Mat (Var (Short «v7»))
                                    [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                      Let (SOME «v3»)
                                        (App Opapp
                                           [App Opapp
                                              [Var
                                                 (Long «from_labProg»
                                                    (Short «backend_recordtypeconfigseldefclos_conf_fupd»));
                                               Fun «v4»
                                                 (App Opapp
                                                    [App Opapp
                                                       [Var
                                                          (Long «from_labProg»
                                                             (Short «clos_to_bvl_recordtypeconfigseldefstart_fupd»));
                                                        App Opapp [Var (Short «const»); Var (Short «v16»)]];
                                                     Var (Short «v4»)])]; Var (Short «v19»)])
                                        (Let (SOME «v1»)
                                           (App Opapp
                                              [App Opapp
                                                 [Var
                                                    (Long «from_labProg»
                                                       (Short «backend_recordtypeconfigseldefbvl_conf_fupd»));
                                                  Fun «v2»
                                                    (App Opapp
                                                       [App Opapp
                                                          [Var
                                                             (Long «from_labProg»
                                                                (Short
                                                                   «bvl_to_bvi_recordtypeconfigseldefnext_name1_fupd»));
                                                           App Opapp [Var (Short «const»); Var (Short «v8»)]];
                                                        App Opapp
                                                          [App Opapp
                                                             [Var
                                                                (Long «from_labProg»
                                                                   (Short
                                                                      «bvl_to_bvi_recordtypeconfigseldefnext_name2_fupd»));
                                                              App Opapp [Var (Short «const»); Var (Short «v6»)]];
                                                           App Opapp
                                                             [App Opapp
                                                                [Var
                                                                   (Long «from_labProg»
                                                                      (Short
                                                                         «bvl_to_bvi_recordtypeconfigseldefnext_name3_fupd»));
                                                                 App Opapp [Var (Short «const»); Var (Short «v5»)]];
                                                              App Opapp
                                                                [App Opapp
                                                                   [Var
                                                                      (Long «from_labProg»
                                                                         (Short
                                                                            «bvl_to_bvi_recordtypeconfigseldefinlines_fupd»));
                                                                    App Opapp [Var (Short «const»); Var (Short «v12»)]];
                                                                 App Opapp
                                                                   [App Opapp
                                                                      [Var
                                                                         (Long «from_labProg»
                                                                            (Short
                                                                               «bvl_to_bvi_recordtypeconfigseldefbvi_inlines_fupd»));
                                                                       App Opapp
                                                                         [Var (Short «const»); Var (Short «v10»)]];
                                                                    Var (Short «v2»)]]]]])]; Var (Short «v3»)])
                                           (App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [Var (Long «from_bviProg» (Short «backend_from_bvi»));
                                                     Var (Short «v18»)]; Var (Short «v1»)]; Var (Short «v14»)])))])])])])])])))) -/
def backend_from_bvl_v : v :=
  Closure (merge_env from_bvlProg_env_165 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v18"))
    (Fun (implode (lit "v19"))
      (Fun (implode (lit "v20"))
        (Let (some (implode (lit "v17")))
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_to_bvi_compile"))),
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "clos_to_bvl_recordtypeconfigseldefstart")))),
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "backend_recordtypeconfigseldefclos_conf")))),
                              Ident («namespace».Short (implode (lit "v19")))]]],
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "backend_recordtypeconfigseldefbvl_conf")))),
                      Ident («namespace».Short (implode (lit "v19")))]],
              Ident («namespace».Short (implode (lit "v20")))])
          (Mat (Ident («namespace».Short (implode (lit "v17"))))
            [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                Mat (Ident («namespace».Short (implode (lit "v15"))))
                  [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                      Mat (Ident («namespace».Short (implode (lit "v13"))))
                        [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                            Mat (Ident («namespace».Short (implode (lit "v11"))))
                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                  Mat (Ident («namespace».Short (implode (lit "v9"))))
                                    [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                        Mat (Ident («namespace».Short (implode (lit "v7"))))
                                          [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                              Let (some (implode (lit "v3")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short
                                                              (implode
                                                                (lit "backend_recordtypeconfigseldefclos_conf_fupd")))),
                                                        Fun (implode (lit "v4"))
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit
                                                                            "clos_to_bvl_recordtypeconfigseldefstart_fupd")))),
                                                                  App Opapp
                                                                    [Ident («namespace».Short (implode (lit "const"))),
                                                                      Ident («namespace».Short (implode (lit "v16")))]],
                                                              Ident («namespace».Short (implode (lit "v4")))])],
                                                    Ident («namespace».Short (implode (lit "v19")))])
                                                (Let (some (implode (lit "v1")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit
                                                                    "backend_recordtypeconfigseldefbvl_conf_fupd")))),
                                                          Fun (implode (lit "v2"))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit
                                                                              "bvl_to_bvi_recordtypeconfigseldefnext_name1_fupd")))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short (implode (lit "const"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v8")))]],
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long
                                                                            (implode (lit "from_labProg"))
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit
                                                                                  "bvl_to_bvi_recordtypeconfigseldefnext_name2_fupd")))),
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "const"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v6")))]],
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long
                                                                                (implode (lit "from_labProg"))
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit
                                                                                      "bvl_to_bvi_recordtypeconfigseldefnext_name3_fupd")))),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "const"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v5")))]],
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_labProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "bvl_to_bvi_recordtypeconfigseldefinlines_fupd")))),
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "const"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v12")))]],
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_labProg"))
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "bvl_to_bvi_recordtypeconfigseldefbvi_inlines_fupd")))),
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "const"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v10")))]],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v2")))]]]]])],
                                                      Ident («namespace».Short (implode (lit "v3")))])
                                                  (App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_bviProg"))
                                                                  («namespace».Short
                                                                    (implode (lit "backend_from_bvi")))),
                                                              Ident («namespace».Short (implode (lit "v18")))],
                                                          Ident («namespace».Short (implode (lit "v1")))],
                                                      Ident («namespace».Short (implode (lit "v14")))])))])])])])])]))))

/- HOL4: from_bvlProg_env_166 = write «backend_from_bvl» backend_from_bvl_v from_bvlProg_env_165 -/
def from_bvlProg_env_166 : sem_env v :=
  write (implode (lit "backend_from_bvl")) backend_from_bvl_v from_bvlProg_env_165

/- HOL4: from_bvlProg_env_167 = write_mod «from_bvlProg» from_bvlProg_env_166 from_bviProg_env_21 -/
def from_bvlProg_env_167 : sem_env v :=
  write_mod (implode (lit "from_bvlProg")) from_bvlProg_env_166 from_bviProg_env_21

/- HOL4: (∀v. DB_VARS_DB_VAR_SET_TYPE Empty v ⇔ v = Conv (SOME (TypeStamp «Empty» 152 0)) []) ∧
  (∀x_1_x2_1_ v.
     DB_VARS_DB_VAR_SET_TYPE (Var x_1_x2_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Var_1» 152 1)) [v3_1] ∧ NUM x_1_x2_1_ v3_1) ∧
  (∀x_3_x3_1_ x_2_x3_2_ v.
     DB_VARS_DB_VAR_SET_TYPE (Shift x_3_x3_1_ x_2_x3_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Shift_2» 152 2)) [v2_1; v2_2] ∧ NUM x_3_x3_1_ v2_1 ∧
       DB_VARS_DB_VAR_SET_TYPE x_2_x3_2_ v2_2) ∧
  ∀x_5_x4_1_ x_4_x4_2_ v.
    DB_VARS_DB_VAR_SET_TYPE (Union x_5_x4_1_ x_4_x4_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Union» 152 3)) [v1_1; v1_2] ∧ DB_VARS_DB_VAR_SET_TYPE x_5_x4_1_ v1_1 ∧
      DB_VARS_DB_VAR_SET_TYPE x_4_x4_2_ v1_2 -/
def DB_VARS_DB_VAR_SET_TYPE : db_var_set → semanticPrimitives.v → Prop
  | db_vars.Empty, v => v = Conv (some (TypeStamp (implode (lit "Empty")) 152 0)) []
  | Var x_1_x2_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Var_1")) 152 1)) [v3_1] ∧ NUM x_1_x2_1_ v3_1
  | Shift x_3_x3_1_ x_2_x3_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Shift_2")) 152 2)) [v2_1, v2_2] ∧
        NUM x_3_x3_1_ v2_1 ∧ DB_VARS_DB_VAR_SET_TYPE x_2_x3_2_ v2_2
  | db_vars.Union x_5_x4_1_ x_4_x4_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Union")) 152 3)) [v1_1, v1_2] ∧
        DB_VARS_DB_VAR_SET_TYPE x_5_x4_1_ v1_1 ∧ DB_VARS_DB_VAR_SET_TYPE x_4_x4_2_ v1_2

/- HOL4: (∀x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_ v.
     BVI_TMC_CALL_BLOCK_TYPE (CallBlock x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_) v ⇔
     ∃v2_1 v2_2 v2_3 v2_4.
       v = Conv (SOME (TypeStamp «Callblock» 155 0)) [v2_1; v2_2; v2_3; v2_4] ∧ NUM x_4_x1_1_ v2_1 ∧
       LIST_TYPE NUM x_3_x1_2_ v2_2 ∧ BVI_TMC_CALL_BLOCK_TYPE x_2_x1_3_ v2_3 ∧ LIST_TYPE NUM x_1_x1_4_ v2_4) ∧
  ∀x_6_x2_1_ x_5_x2_2_ v.
    BVI_TMC_CALL_BLOCK_TYPE (RCall x_6_x2_1_ x_5_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Rcall» 155 1)) [v1_1; v1_2] ∧ NUM x_6_x2_1_ v1_1 ∧ LIST_TYPE NUM x_5_x2_2_ v1_2 -/
def BVI_TMC_CALL_BLOCK_TYPE : call_block → semanticPrimitives.v → Prop
  | CallBlock x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_, v =>
    ∃ v2_1 v2_2 v2_3 v2_4,
      v = Conv (some (TypeStamp (implode (lit "Callblock")) 155 0)) [v2_1, v2_2, v2_3, v2_4] ∧
        NUM x_4_x1_1_ v2_1 ∧
          LIST_TYPE NUM x_3_x1_2_ v2_2 ∧ BVI_TMC_CALL_BLOCK_TYPE x_2_x1_3_ v2_3 ∧ LIST_TYPE NUM x_1_x1_4_ v2_4
  | RCall x_6_x2_1_ x_5_x2_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Rcall")) 155 1)) [v1_1, v1_2] ∧
        NUM x_6_x2_1_ v1_1 ∧ LIST_TYPE NUM x_5_x2_2_ v1_2

/- HOL4: (∀v. BVI_TAILREC_V_TY_TYPE Int v ⇔ v = Conv (SOME (TypeStamp «Int» 154 0)) []) ∧
  (∀v. BVI_TAILREC_V_TY_TYPE List v ⇔ v = Conv (SOME (TypeStamp «List_1» 154 1)) []) ∧
  ∀v. BVI_TAILREC_V_TY_TYPE Any v ⇔ v = Conv (SOME (TypeStamp «Any» 154 2)) [] -/
def BVI_TAILREC_V_TY_TYPE : v_ty → semanticPrimitives.v → Prop
  | v_ty.Int, v => v = Conv (some (TypeStamp (implode (lit "Int")) 154 0)) []
  | v_ty.List, v => v = Conv (some (TypeStamp (implode (lit "List_1")) 154 1)) []
  | v_ty.Any, v => v = Conv (some (TypeStamp (implode (lit "Any")) 154 2)) []

/- HOL4: (∀v. BVI_TAILREC_ASSOC_OP_TYPE Plus v ⇔ v = Conv (SOME (TypeStamp «Plus» 153 0)) []) ∧
  (∀v. BVI_TAILREC_ASSOC_OP_TYPE Times v ⇔ v = Conv (SOME (TypeStamp «Times» 153 1)) []) ∧
  (∀v. BVI_TAILREC_ASSOC_OP_TYPE Append v ⇔ v = Conv (SOME (TypeStamp «Append_1» 153 2)) []) ∧
  ∀v. BVI_TAILREC_ASSOC_OP_TYPE Noop v ⇔ v = Conv (SOME (TypeStamp «Noop» 153 3)) [] -/
def BVI_TAILREC_ASSOC_OP_TYPE : assoc_op → semanticPrimitives.v → Prop
  | assoc_op.Plus, v => v = Conv (some (TypeStamp (implode (lit "Plus")) 153 0)) []
  | assoc_op.Times, v => v = Conv (some (TypeStamp (implode (lit "Times")) 153 1)) []
  | assoc_op.Append, v => v = Conv (some (TypeStamp (implode (lit "Append_1")) 153 2)) []
  | assoc_op.Noop, v => v = Conv (some (TypeStamp (implode (lit "Noop")) 153 3)) []

end from_bvlProg
