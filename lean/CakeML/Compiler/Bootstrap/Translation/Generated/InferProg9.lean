import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg8
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace inferProg
open HOL
open AstProg (LOCS_TYPE)
open MapProg (FMAP_TYPE)
open ast (Andalso App Arith BoolT CharT Compare Con Equality FromTo Fun Ident If IntLit IntT Leq Let ListAppend Lit Log Lt Mat Opapp Orelse Pcon Pvar StrLit Strcat Test arith exp locs lop op opb pat prim_type test)
open from_labProg (NAMESPACE_NAMESPACE_TYPE)
open infer (inf_env infer_st loc_err_info start_type_id)
open infer_t (Infer_Tapp Infer_Tuvar Infer_Tvar_db infer_t)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE NUM PAIR_TYPE STRING_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open parserProg (parserProg_env_132)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v v)
open std_prelude (OPTION_TYPE)
open typeSystem (Tapp Tarray_num Tbool_num Tchar_num Tdouble_num Texn_num Tfn_num Tint_num Tlist_num Tref_num Tstring_num Ttup_num Tvar Tvar_db Tvector_num Tword64_num Tword8_num Tword8array_num t)
open unify (t_wfs)

/- HOL4: <pretty text omitted: 109849 term nodes> -/
def infer_ds_v : v :=
  Recclosure (merge_env inferProg_env_100 (merge_env parserProg_env_132 init_env))
    [(implode (lit "infer_d"), implode (lit "v146"),
        Fun (implode (lit "v147"))
          (Fun (implode (lit "v145"))
            (Mat (Ident («namespace».Short (implode (lit "v147"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                    [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                  Mat
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "init_state"))),
                        Ident («namespace».Short (implode (lit "v145")))])
                    [(Pcon none [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                        Mat (Ident («namespace».Short (implode (lit "v36"))))
                          [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v33"))],
                              Mat
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "get_next_uvar"))),
                                    Ident («namespace».Short (implode (lit "v35")))])
                                [(Pcon none [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                    Mat (Ident («namespace».Short (implode (lit "v32"))))
                                      [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                            [Pvar (implode (lit "v29"))],
                                          Mat
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "infer_e"))),
                                                            Con
                                                              (some
                                                                («namespace».Short
                                                                  (implode (lit "Recordtypeloc_err_info"))))
                                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Ident («namespace».Short (implode (lit "v39")))],
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "recordtypeinf_envseldefinf_t"))),
                                                                    Ident («namespace».Short (implode (lit "v146")))]]],
                                                        Ident («namespace».Short (implode (lit "v146")))],
                                                    Ident («namespace».Short (implode (lit "v37")))],
                                                Ident («namespace».Short (implode (lit "v31")))])
                                            [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                                                Mat (Ident («namespace».Short (implode (lit "v28"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                        [Pvar (implode (lit "v25"))],
                                                      Mat
                                                        (App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short (implode (lit "infer_p"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "Recordtypeloc_err_info"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v39")))],
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "recordtypeinf_envseldefinf_t"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v146")))]]],
                                                                    Ident («namespace».Short (implode (lit "v146")))],
                                                                Ident («namespace».Short (implode (lit "v38")))],
                                                            Ident («namespace».Short (implode (lit "v27")))])
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v24"))))
                                                              [(Pcon
                                                                    (some
                                                                      («namespace».Short (implode (lit "M_success"))))
                                                                    [Pvar (implode (lit "v21"))],
                                                                  Mat
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "check_dups"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "Recordtypeloc_err_info"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Some"))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v39")))],
                                                                                        App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "recordtypeinf_envseldefinf_t"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v146")))]]],
                                                                                Fun (implode (lit "v1"))
                                                                                  (App Strcat
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit
                                                                                            (StrLit
                                                                                              (implode
                                                                                                (lit
                                                                                                  "Duplicate variable "))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v1"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit
                                                                                                    (StrLit
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          " in the left-hand side of a definition"))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "[]"))))
                                                                                                    []]]]])],
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Long
                                                                                        (implode (lit "List"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "map")))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "fst")))],
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "snd"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v21")))]]],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v23")))])
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v20")),
                                                                            Pvar (implode (lit "v19"))],
                                                                        Mat
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v20"))))
                                                                          [(Pcon
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "M_success"))))
                                                                                [Pvar (implode (lit "v17"))],
                                                                              Mat
                                                                                (App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "add_constraint"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Recordtypeloc_err_info"))))
                                                                                                  [Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Some"))))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v39")))],
                                                                                                    App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "recordtypeinf_envseldefinf_t"))),
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v146")))]]],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v25")))],
                                                                                        App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "fst"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v21")))]],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v19")))])
                                                                                [(Pcon none
                                                                                      [Pvar (implode (lit "v16")),
                                                                                        Pvar (implode (lit "v15"))],
                                                                                    Mat
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v16"))))
                                                                                      [(Pcon
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "M_success"))))
                                                                                            [Pvar
                                                                                                (implode (lit "v13"))],
                                                                                          Mat
                                                                                            (App Opapp
                                                                                              [App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "apply_subst_list"))),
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
                                                                                                                    "snd")))],
                                                                                                        App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "snd"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v21")))]]],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v15")))])
                                                                                            [(Pcon none
                                                                                                  [Pvar
                                                                                                      (implode
                                                                                                        (lit "v12")),
                                                                                                    Pvar
                                                                                                      (implode
                                                                                                        (lit "v11"))],
                                                                                                Mat
                                                                                                  (Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v12"))))
                                                                                                  [(Pcon
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "M_success"))))
                                                                                                        [Pvar
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v9"))],
                                                                                                      Mat
                                                                                                        (Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "M_success"))))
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
                                                                                                                                    "generalise_list"))),
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v29")))],
                                                                                                                        Lit
                                                                                                                          (IntLit
                                                                                                                            (int_of_num
                                                                                                                              0))],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "fempty_1")))],
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v9")))]])
                                                                                                        [(Pcon
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "M_success"))))
                                                                                                              [Pvar
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v7"))],
                                                                                                            Mat
                                                                                                              (If
                                                                                                                (Log
                                                                                                                  Orelse
                                                                                                                  (App
                                                                                                                    (Test
                                                                                                                      ast.Equal
                                                                                                                      IntT)
                                                                                                                    [App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "fst"))),
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v7")))],
                                                                                                                      Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            0))])
                                                                                                                  (App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "is_value"))),
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v37")))]))
                                                                                                                (Con
                                                                                                                  none
                                                                                                                  [Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "M_success"))))
                                                                                                                      [Con
                                                                                                                          none
                                                                                                                          []],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v11")))])
                                                                                                                (Con
                                                                                                                  none
                                                                                                                  [Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "M_failure"))))
                                                                                                                      [Con
                                                                                                                          none
                                                                                                                          [App
                                                                                                                              Opapp
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "recordtypeloc_err_infoseldefloc"))),
                                                                                                                                Con
                                                                                                                                  (some
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "Recordtypeloc_err_info"))))
                                                                                                                                  [Con
                                                                                                                                      (some
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "Some"))))
                                                                                                                                      [Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "v39")))],
                                                                                                                                    App
                                                                                                                                      Opapp
                                                                                                                                      [Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "recordtypeinf_envseldefinf_t"))),
                                                                                                                                        Ident
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "v146")))]]],
                                                                                                                            Lit
                                                                                                                              (StrLit
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Value restriction violated")))]],
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v11")))]))
                                                                                                              [(Pcon
                                                                                                                    none
                                                                                                                    [Pvar
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v6")),
                                                                                                                      Pvar
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v5"))],
                                                                                                                  Mat
                                                                                                                    (Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v6"))))
                                                                                                                    [(Pcon
                                                                                                                          (some
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "M_success"))))
                                                                                                                          [Pvar
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v3"))],
                                                                                                                        Con
                                                                                                                          none
                                                                                                                          [Con
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "M_success"))))
                                                                                                                              [Con
                                                                                                                                  (some
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "Recordtypeinf_env"))))
                                                                                                                                  [App
                                                                                                                                      Opapp
                                                                                                                                      [Ident
                                                                                                                                          («namespace».Long
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "from_cakeProg"))
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "namespace_alist_to_ns")))),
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
                                                                                                                                                      "zip")))),
                                                                                                                                            Con
                                                                                                                                              none
                                                                                                                                              [App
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
                                                                                                                                                                "snd"))),
                                                                                                                                                        Ident
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "v21")))]],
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
                                                                                                                                                              "v2"))
                                                                                                                                                          (Con
                                                                                                                                                            none
                                                                                                                                                            [App
                                                                                                                                                                Opapp
                                                                                                                                                                [Ident
                                                                                                                                                                    («namespace».Short
                                                                                                                                                                      (implode
                                                                                                                                                                        (lit
                                                                                                                                                                          "fst"))),
                                                                                                                                                                  Ident
                                                                                                                                                                    («namespace».Short
                                                                                                                                                                      (implode
                                                                                                                                                                        (lit
                                                                                                                                                                          "v7")))],
                                                                                                                                                              Ident
                                                                                                                                                                («namespace».Short
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "v2")))])],
                                                                                                                                                    App
                                                                                                                                                      Opapp
                                                                                                                                                      [Ident
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "snd"))),
                                                                                                                                                        App
                                                                                                                                                          Opapp
                                                                                                                                                          [Ident
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "snd"))),
                                                                                                                                                            Ident
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "v7")))]]]]]],
                                                                                                                                    Ident
                                                                                                                                      («namespace».Long
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "from_cakeProg"))
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "namespace_nsempty")))),
                                                                                                                                    Ident
                                                                                                                                      («namespace».Long
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "from_cakeProg"))
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "namespace_nsempty"))))]],
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v5")))]),
                                                                                                                      (Pcon
                                                                                                                          (some
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "M_failure"))))
                                                                                                                          [Pvar
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v4"))],
                                                                                                                        Con
                                                                                                                          none
                                                                                                                          [Con
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "M_failure"))))
                                                                                                                              [Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v4")))],
                                                                                                                            Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v5")))])])]),
                                                                                                          (Pcon
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "M_failure"))))
                                                                                                              [Pvar
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v8"))],
                                                                                                            Con none
                                                                                                              [Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "M_failure"))))
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v8")))],
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v11")))])]),
                                                                                                    (Pcon
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "M_failure"))))
                                                                                                        [Pvar
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v10"))],
                                                                                                      Con none
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "M_failure"))))
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v10")))],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v11")))])])]),
                                                                                        (Pcon
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "M_failure"))))
                                                                                            [Pvar
                                                                                                (implode (lit "v14"))],
                                                                                          Con none
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "M_failure"))))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v14")))],
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v15")))])])]),
                                                                            (Pcon
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "M_failure"))))
                                                                                [Pvar (implode (lit "v18"))],
                                                                              Con none
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "M_failure"))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v18")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v19")))])])]),
                                                                (Pcon
                                                                    (some
                                                                      («namespace».Short (implode (lit "M_failure"))))
                                                                    [Pvar (implode (lit "v22"))],
                                                                  Con none
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short
                                                                            (implode (lit "M_failure"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v22")))],
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v23")))])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                        [Pvar (implode (lit "v26"))],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                            [Ident («namespace».Short (implode (lit "v26")))],
                                                          Ident («namespace».Short (implode (lit "v27")))])])]),
                                        (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                            [Pvar (implode (lit "v30"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                [Ident («namespace».Short (implode (lit "v30")))],
                                              Ident («namespace».Short (implode (lit "v31")))])])]),
                            (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v34"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "M_failure"))))
                                    [Ident («namespace».Short (implode (lit "v34")))],
                                  Ident («namespace».Short (implode (lit "v35")))])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                    [Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "check_dups"))),
                                    Con (some («namespace».Short (implode (lit "Recordtypeloc_err_info"))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [Ident («namespace».Short (implode (lit "v86")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_t"))),
                                            Ident («namespace».Short (implode (lit "v146")))]]],
                                Fun (implode (lit "v40"))
                                  (App Strcat
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (StrLit (implode (lit "Duplicate function name "))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v40"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit
                                                    (StrLit
                                                      (implode (lit " a mutually recursive function definition"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    Ident («namespace».Short (implode (lit "fst")))],
                                Ident («namespace».Short (implode (lit "v85")))]],
                        Ident («namespace».Short (implode (lit "v145")))])
                    [(Pcon none [Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                        Mat (Ident («namespace».Short (implode (lit "v84"))))
                          [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v81"))],
                              Mat
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "init_state"))),
                                    Ident («namespace».Short (implode (lit "v83")))])
                                [(Pcon none [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                                    Mat (Ident («namespace».Short (implode (lit "v80"))))
                                      [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                            [Pvar (implode (lit "v77"))],
                                          Mat
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "get_next_uvar"))),
                                                Ident («namespace».Short (implode (lit "v79")))])
                                            [(Pcon none [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                                                Mat (Ident («namespace».Short (implode (lit "v76"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                        [Pvar (implode (lit "v73"))],
                                                      Mat
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "n_fresh_uvar"))),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "length")))),
                                                                    Ident («namespace».Short (implode (lit "v85")))]],
                                                            Ident («namespace».Short (implode (lit "v75")))])
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v72"))))
                                                              [(Pcon
                                                                    (some
                                                                      («namespace».Short (implode (lit "M_success"))))
                                                                    [Pvar (implode (lit "v69"))],
                                                                  Mat
                                                                    (Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "M_success"))))
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_cakeProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "namespace_nsappend")))),
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_cakeProg"))
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "namespace_alist_to_ns")))),
                                                                                    App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "from_bvlProg"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "list_map2_2")))),
                                                                                                Fun
                                                                                                  (implode (lit "v46"))
                                                                                                  (Mat
                                                                                                    (Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v46"))))
                                                                                                    [(Pcon none
                                                                                                          [Pvar
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v45")),
                                                                                                            Pvar
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v44"))],
                                                                                                        Mat
                                                                                                          (Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v44"))))
                                                                                                          [(Pcon none
                                                                                                                [Pvar
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v43")),
                                                                                                                  Pvar
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v42"))],
                                                                                                              Fun
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v41"))
                                                                                                                (Con
                                                                                                                  none
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v45"))),
                                                                                                                    Con
                                                                                                                      none
                                                                                                                      [Lit
                                                                                                                          (IntLit
                                                                                                                            (int_of_num
                                                                                                                              0)),
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v41")))]]))])])],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v85")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v69")))]]],
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "recordtypeinf_envseldefinf_v"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v146")))]]])
                                                                    [(Pcon
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "M_success"))))
                                                                          [Pvar (implode (lit "v67"))],
                                                                        Mat
                                                                          (App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "infer_funs"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "Recordtypeloc_err_info"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Some"))))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v86")))],
                                                                                              App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "recordtypeinf_envseldefinf_t"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "v146")))]]],
                                                                                      App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "recordtypeinf_envseldefinf_v_fupd"))),
                                                                                              App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "const"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v67")))]],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v146")))]],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v85")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v71")))])
                                                                          [(Pcon none
                                                                                [Pvar (implode (lit "v66")),
                                                                                  Pvar (implode (lit "v65"))],
                                                                              Mat
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v66"))))
                                                                                [(Pcon
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "M_success"))))
                                                                                      [Pvar (implode (lit "v63"))],
                                                                                    Mat
                                                                                      (App Opapp
                                                                                        [App Opapp
                                                                                            [App Opapp
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "add_constraints"))),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Recordtypeloc_err_info"))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Some"))))
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v86")))],
                                                                                                          App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "recordtypeinf_envseldefinf_t"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v146")))]]],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v69")))],
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v63")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v65")))])
                                                                                      [(Pcon none
                                                                                            [Pvar (implode (lit "v62")),
                                                                                              Pvar
                                                                                                (implode (lit "v61"))],
                                                                                          Mat
                                                                                            (Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v62"))))
                                                                                            [(Pcon
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "M_success"))))
                                                                                                  [Pvar
                                                                                                      (implode
                                                                                                        (lit "v59"))],
                                                                                                Mat
                                                                                                  (App Opapp
                                                                                                    [App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "apply_subst_list"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v69")))],
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v61")))])
                                                                                                  [(Pcon none
                                                                                                        [Pvar
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v58")),
                                                                                                          Pvar
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v57"))],
                                                                                                      Mat
                                                                                                        (Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v58"))))
                                                                                                        [(Pcon
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "M_success"))))
                                                                                                              [Pvar
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v55"))],
                                                                                                            Mat
                                                                                                              (Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "M_success"))))
                                                                                                                [App
                                                                                                                    Opapp
                                                                                                                    [App
                                                                                                                        Opapp
                                                                                                                        [App
                                                                                                                            Opapp
                                                                                                                            [App
                                                                                                                                Opapp
                                                                                                                                [Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "generalise_list"))),
                                                                                                                                  Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v73")))],
                                                                                                                              Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    0))],
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "fempty_1")))],
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v55")))]])
                                                                                                              [(Pcon
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "M_success"))))
                                                                                                                    [Pvar
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v53"))],
                                                                                                                  Con
                                                                                                                    none
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "M_success"))))
                                                                                                                        [Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Recordtypeinf_env"))))
                                                                                                                            [App
                                                                                                                                Opapp
                                                                                                                                [Ident
                                                                                                                                    («namespace».Long
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "from_cakeProg"))
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "namespace_alist_to_ns")))),
                                                                                                                                  App
                                                                                                                                    Opapp
                                                                                                                                    [App
                                                                                                                                        Opapp
                                                                                                                                        [App
                                                                                                                                            Opapp
                                                                                                                                            [Ident
                                                                                                                                                («namespace».Long
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "from_bvlProg"))
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "list_map2_2")))),
                                                                                                                                              Fun
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "v52"))
                                                                                                                                                (Mat
                                                                                                                                                  (Ident
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "v52"))))
                                                                                                                                                  [(Pcon
                                                                                                                                                        none
                                                                                                                                                        [Pvar
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "v51")),
                                                                                                                                                          Pvar
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "v50"))],
                                                                                                                                                      Mat
                                                                                                                                                        (Ident
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "v50"))))
                                                                                                                                                        [(Pcon
                                                                                                                                                              none
                                                                                                                                                              [Pvar
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "v49")),
                                                                                                                                                                Pvar
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "v48"))],
                                                                                                                                                            Fun
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "v47"))
                                                                                                                                                              (Con
                                                                                                                                                                none
                                                                                                                                                                [Ident
                                                                                                                                                                    («namespace».Short
                                                                                                                                                                      (implode
                                                                                                                                                                        (lit
                                                                                                                                                                          "v51"))),
                                                                                                                                                                  Con
                                                                                                                                                                    none
                                                                                                                                                                    [App
                                                                                                                                                                        Opapp
                                                                                                                                                                        [Ident
                                                                                                                                                                            («namespace».Short
                                                                                                                                                                              (implode
                                                                                                                                                                                (lit
                                                                                                                                                                                  "fst"))),
                                                                                                                                                                          Ident
                                                                                                                                                                            («namespace».Short
                                                                                                                                                                              (implode
                                                                                                                                                                                (lit
                                                                                                                                                                                  "v53")))],
                                                                                                                                                                      Ident
                                                                                                                                                                        («namespace».Short
                                                                                                                                                                          (implode
                                                                                                                                                                            (lit
                                                                                                                                                                              "v47")))]]))])])],
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v85")))],
                                                                                                                                      App
                                                                                                                                        Opapp
                                                                                                                                        [Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "snd"))),
                                                                                                                                          App
                                                                                                                                            Opapp
                                                                                                                                            [Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "snd"))),
                                                                                                                                              Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "v53")))]]]],
                                                                                                                              Ident
                                                                                                                                («namespace».Long
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "from_cakeProg"))
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "namespace_nsempty")))),
                                                                                                                              Ident
                                                                                                                                («namespace».Long
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "from_cakeProg"))
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "namespace_nsempty"))))]],
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v57")))]),
                                                                                                                (Pcon
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "M_failure"))))
                                                                                                                    [Pvar
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v54"))],
                                                                                                                  Con
                                                                                                                    none
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "M_failure"))))
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v54")))],
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v57")))])]),
                                                                                                          (Pcon
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "M_failure"))))
                                                                                                              [Pvar
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v56"))],
                                                                                                            Con none
                                                                                                              [Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "M_failure"))))
                                                                                                                  [Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v56")))],
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v57")))])])]),
                                                                                              (Pcon
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "M_failure"))))
                                                                                                  [Pvar
                                                                                                      (implode
                                                                                                        (lit "v60"))],
                                                                                                Con none
                                                                                                  [Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "M_failure"))))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v60")))],
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v61")))])])]),
                                                                                  (Pcon
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "M_failure"))))
                                                                                      [Pvar (implode (lit "v64"))],
                                                                                    Con none
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "M_failure"))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v64")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "v65")))])])]),
                                                                      (Pcon
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "M_failure"))))
                                                                          [Pvar (implode (lit "v68"))],
                                                                        Con none
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "M_failure"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v68")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v71")))])]),
                                                                (Pcon
                                                                    (some
                                                                      («namespace».Short (implode (lit "M_failure"))))
                                                                    [Pvar (implode (lit "v70"))],
                                                                  Con none
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short
                                                                            (implode (lit "M_failure"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v70")))],
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v71")))])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                        [Pvar (implode (lit "v74"))],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                            [Ident («namespace».Short (implode (lit "v74")))],
                                                          Ident («namespace».Short (implode (lit "v75")))])])]),
                                        (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                            [Pvar (implode (lit "v78"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                [Ident («namespace».Short (implode (lit "v78")))],
                                              Ident («namespace».Short (implode (lit "v79")))])])]),
                            (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v82"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "M_failure"))))
                                    [Ident («namespace».Short (implode (lit "v82")))],
                                  Ident («namespace».Short (implode (lit "v83")))])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                    [Pvar (implode (lit "v107")), Pvar (implode (lit "v106"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "n_fresh_id"))),
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "length")))),
                                Ident («namespace».Short (implode (lit "v106")))]],
                        Ident («namespace».Short (implode (lit "v145")))])
                    [(Pcon none [Pvar (implode (lit "v105")), Pvar (implode (lit "v104"))],
                        Mat (Ident («namespace».Short (implode (lit "v105"))))
                          [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v102"))],
                              Mat
                                (Con (some («namespace».Short (implode (lit "M_success"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_cakeProg"))
                                            («namespace».Short (implode (lit "namespace_alist_to_ns")))),
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_bvlProg"))
                                                        («namespace».Short (implode (lit "list_map2_2")))),
                                                    Fun (implode (lit "v93"))
                                                      (Mat (Ident («namespace».Short (implode (lit "v93"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v91"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v90")),
                                                                      Pvar (implode (lit "v89"))],
                                                                  Fun (implode (lit "v88"))
                                                                    (Con none
                                                                      [Ident («namespace».Short (implode (lit "v90"))),
                                                                        Con none
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v92"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Tapp"))))
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "List"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "map")))),
                                                                                        Fun (implode (lit "v87"))
                                                                                          (Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "Tvar"))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v87")))])],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v92")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v88")))]]]))])])],
                                                Ident («namespace».Short (implode (lit "v106")))],
                                            Ident («namespace».Short (implode (lit "v102")))]]])
                                [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                      [Pvar (implode (lit "v100"))],
                                    Mat
                                      (Con (some («namespace».Short (implode (lit "M_success"))))
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_cakeProg"))
                                                      («namespace».Short (implode (lit "namespace_nsappend")))),
                                                  Ident («namespace».Short (implode (lit "v100")))],
                                              App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "recordtypeinf_envseldefinf_t"))),
                                                  Ident («namespace».Short (implode (lit "v146")))]]])
                                      [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                            [Pvar (implode (lit "v98"))],
                                          Mat
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "check_type_definition"))),
                                                            Con
                                                              (some
                                                                («namespace».Short
                                                                  (implode (lit "Recordtypeloc_err_info"))))
                                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Ident («namespace».Short (implode (lit "v107")))],
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "recordtypeinf_envseldefinf_t"))),
                                                                    Ident («namespace».Short (implode (lit "v146")))]]],
                                                        Ident («namespace».Short (implode (lit "v98")))],
                                                    Ident («namespace».Short (implode (lit "v106")))],
                                                Ident («namespace».Short (implode (lit "v104")))])
                                            [(Pcon none [Pvar (implode (lit "v97")), Pvar (implode (lit "v96"))],
                                                Mat (Ident («namespace».Short (implode (lit "v97"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                        [Pvar (implode (lit "v94"))],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "M_success"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Short
                                                                    (implode (lit "Recordtypeinf_env"))))
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_cakeProg"))
                                                                      («namespace».Short
                                                                        (implode (lit "namespace_nsempty")))),
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "build_ctor_tenv"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v98")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v106")))],
                                                                      Ident («namespace».Short (implode (lit "v102")))],
                                                                  Ident («namespace».Short (implode (lit "v100")))]],
                                                          Ident («namespace».Short (implode (lit "v96")))]),
                                                    (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                        [Pvar (implode (lit "v95"))],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                            [Ident («namespace».Short (implode (lit "v95")))],
                                                          Ident («namespace».Short (implode (lit "v96")))])])]),
                                        (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                            [Pvar (implode (lit "v99"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                [Ident («namespace».Short (implode (lit "v99")))],
                                              Ident («namespace».Short (implode (lit "v104")))])]),
                                  (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                      [Pvar (implode (lit "v101"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_failure"))))
                                          [Ident («namespace».Short (implode (lit "v101")))],
                                        Ident («namespace».Short (implode (lit "v104")))])]),
                            (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v103"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "M_failure"))))
                                    [Ident («namespace».Short (implode (lit "v103")))],
                                  Ident («namespace».Short (implode (lit "v104")))])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                    [Pvar (implode (lit "v121")), Pvar (implode (lit "v120")), Pvar (implode (lit "v119")),
                      Pvar (implode (lit "v118"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "check_dups"))),
                                    Con (some («namespace».Short (implode (lit "Recordtypeloc_err_info"))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [Ident («namespace».Short (implode (lit "v121")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_t"))),
                                            Ident («namespace».Short (implode (lit "v146")))]]],
                                Fun (implode (lit "v108"))
                                  (App Strcat
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (StrLit (implode (lit "Duplicate type variable bindings for "))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v108"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (StrLit (implode (lit " in type abbreviation "))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v119"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]])],
                            Ident («namespace».Short (implode (lit "v120")))],
                        Ident («namespace».Short (implode (lit "v145")))])
                    [(Pcon none [Pvar (implode (lit "v117")), Pvar (implode (lit "v116"))],
                        Mat (Ident («namespace».Short (implode (lit "v117"))))
                          [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v114"))],
                              Mat
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "type_name_check_subst"))),
                                                        Con
                                                          (some
                                                            («namespace».Short
                                                              (implode (lit "Recordtypeloc_err_info"))))
                                                          [Con (some («namespace».Short (implode (lit "Some"))))
                                                              [Ident («namespace».Short (implode (lit "v121")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "recordtypeinf_envseldefinf_t"))),
                                                                Ident («namespace».Short (implode (lit "v146")))]]],
                                                    Fun (implode (lit "v109"))
                                                      (App Strcat
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (StrLit (implode (lit "Unbound type variable "))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v109"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit
                                                                        (StrLit
                                                                          (implode (lit " in type abbreviation "))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v119"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]])],
                                                App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "recordtypeinf_envseldefinf_t"))),
                                                    Ident («namespace».Short (implode (lit "v146")))]],
                                            Ident («namespace».Short (implode (lit "v120")))],
                                        Ident («namespace».Short (implode (lit "v118")))],
                                    Ident («namespace».Short (implode (lit "v116")))])
                                [(Pcon none [Pvar (implode (lit "v113")), Pvar (implode (lit "v112"))],
                                    Mat (Ident («namespace».Short (implode (lit "v113"))))
                                      [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                            [Pvar (implode (lit "v110"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                                [Con (some («namespace».Short (implode (lit "Recordtypeinf_env"))))
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_cakeProg"))
                                                          («namespace».Short (implode (lit "namespace_nsempty")))),
                                                      Ident
                                                        («namespace».Long (implode (lit "from_cakeProg"))
                                                          («namespace».Short (implode (lit "namespace_nsempty")))),
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_cakeProg"))
                                                                  («namespace».Short
                                                                    (implode (lit "namespace_nssing")))),
                                                              Ident («namespace».Short (implode (lit "v119")))],
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v120"))),
                                                              Ident («namespace».Short (implode (lit "v110")))]]]],
                                              Ident («namespace».Short (implode (lit "v112")))]),
                                        (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                            [Pvar (implode (lit "v111"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                [Ident («namespace».Short (implode (lit "v111")))],
                                              Ident («namespace».Short (implode (lit "v112")))])])]),
                            (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v115"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "M_failure"))))
                                    [Ident («namespace».Short (implode (lit "v115")))],
                                  Ident («namespace».Short (implode (lit "v116")))])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                    [Pvar (implode (lit "v129")), Pvar (implode (lit "v128")), Pvar (implode (lit "v127"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "type_name_check_subst_list"))),
                                            Con (some («namespace».Short (implode (lit "Recordtypeloc_err_info"))))
                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident («namespace».Short (implode (lit "v129")))],
                                                App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "recordtypeinf_envseldefinf_t"))),
                                                    Ident («namespace».Short (implode (lit "v146")))]]],
                                        Fun (implode (lit "v122"))
                                          (App Strcat
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (StrLit (implode (lit "Type variable "))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v122"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit
                                                            (StrLit
                                                              (implode (lit " found in declaration of exception "))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v128"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit
                                                                    (StrLit
                                                                      (implode
                                                                        (lit
                                                                          ". Type variables are not allowed in exception declarations."))),
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]]])],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_t"))),
                                        Ident («namespace».Short (implode (lit "v146")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Ident («namespace».Short (implode (lit "v127")))],
                        Ident («namespace».Short (implode (lit "v145")))])
                    [(Pcon none [Pvar (implode (lit "v126")), Pvar (implode (lit "v125"))],
                        Mat (Ident («namespace».Short (implode (lit "v126"))))
                          [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v123"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "M_success"))))
                                    [Con (some («namespace».Short (implode (lit "Recordtypeinf_env"))))
                                        [Ident
                                            («namespace».Long (implode (lit "from_cakeProg"))
                                              («namespace».Short (implode (lit "namespace_nsempty")))),
                                          App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_cakeProg"))
                                                      («namespace».Short (implode (lit "namespace_nssing")))),
                                                  Ident («namespace».Short (implode (lit "v128")))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v123"))),
                                                      Ident («namespace».Short (implode (lit "texn_num")))]]],
                                          Ident
                                            («namespace».Long (implode (lit "from_cakeProg"))
                                              («namespace».Short (implode (lit "namespace_nsempty"))))]],
                                  Ident («namespace».Short (implode (lit "v125")))]),
                            (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v124"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "M_failure"))))
                                    [Ident («namespace».Short (implode (lit "v124")))],
                                  Ident («namespace».Short (implode (lit "v125")))])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                    [Pvar (implode (lit "v135")), Pvar (implode (lit "v134"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "infer_ds"))),
                                Ident («namespace».Short (implode (lit "v146")))],
                            Ident («namespace».Short (implode (lit "v134")))],
                        Ident («namespace».Short (implode (lit "v145")))])
                    [(Pcon none [Pvar (implode (lit "v133")), Pvar (implode (lit "v132"))],
                        Mat (Ident («namespace».Short (implode (lit "v133"))))
                          [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v130"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "M_success"))))
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "lift_ienv"))),
                                              Ident («namespace».Short (implode (lit "v135")))],
                                          Ident («namespace».Short (implode (lit "v130")))]],
                                  Ident («namespace».Short (implode (lit "v132")))]),
                            (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v131"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "M_failure"))))
                                    [Ident («namespace».Short (implode (lit "v131")))],
                                  Ident («namespace».Short (implode (lit "v132")))])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                    [Pvar (implode (lit "v141")), Pvar (implode (lit "v140"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "infer_ds"))),
                                Ident («namespace».Short (implode (lit "v146")))],
                            Ident («namespace».Short (implode (lit "v141")))],
                        Ident («namespace».Short (implode (lit "v145")))])
                    [(Pcon none [Pvar (implode (lit "v139")), Pvar (implode (lit "v138"))],
                        Mat (Ident («namespace».Short (implode (lit "v139"))))
                          [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v136"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "infer_ds"))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "extend_dec_ienv"))),
                                                  Ident («namespace».Short (implode (lit "v136")))],
                                              Ident («namespace».Short (implode (lit "v146")))]],
                                      Ident («namespace».Short (implode (lit "v140")))],
                                  Ident («namespace».Short (implode (lit "v138")))]),
                            (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v137"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "M_failure"))))
                                    [Ident («namespace».Short (implode (lit "v137")))],
                                  Ident («namespace».Short (implode (lit "v138")))])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                    [Pvar (implode (lit "v142"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "M_failure"))))
                        [Con none
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "recordtypeloc_err_infoseldefloc"))),
                                  Con (some («namespace».Short (implode (lit "Recordtypeloc_err_info"))))
                                    [Con (some («namespace».Short (implode (lit "None")))) [],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_t"))),
                                          Ident («namespace».Short (implode (lit "v146")))]]],
                              Lit (StrLit (implode (lit "Env declaration (Denv) is not supported.")))]],
                      Ident («namespace».Short (implode (lit "v145")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                    [Pvar (implode (lit "v144")), Pvar (implode (lit "v143"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "infer_open"))),
                                  Con (some («namespace».Short (implode (lit "Recordtypeloc_err_info"))))
                                    [Con (some («namespace».Short (implode (lit "Some"))))
                                        [Ident («namespace».Short (implode (lit "v144")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_t"))),
                                          Ident («namespace».Short (implode (lit "v146")))]]],
                              Ident («namespace».Short (implode (lit "v143")))],
                          Ident («namespace».Short (implode (lit "v146")))],
                      Ident («namespace».Short (implode (lit "v145")))])]))),
      (implode (lit "infer_ds"), implode (lit "v12"),
        Fun (implode (lit "v13"))
          (Fun (implode (lit "v11"))
            (Mat (Ident («namespace».Short (implode (lit "v13"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "M_success"))))
                        [Con (some («namespace».Short (implode (lit "Recordtypeinf_env"))))
                            [Ident
                                («namespace».Long (implode (lit "from_cakeProg"))
                                  («namespace».Short (implode (lit "namespace_nsempty")))),
                              Ident
                                («namespace».Long (implode (lit "from_cakeProg"))
                                  («namespace».Short (implode (lit "namespace_nsempty")))),
                              Ident
                                («namespace».Long (implode (lit "from_cakeProg"))
                                  («namespace».Short (implode (lit "namespace_nsempty"))))]],
                      Ident («namespace».Short (implode (lit "v11")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "infer_d"))),
                                Ident («namespace».Short (implode (lit "v12")))],
                            Ident («namespace».Short (implode (lit "v10")))],
                        Ident («namespace».Short (implode (lit "v11")))])
                    [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        Mat (Ident («namespace».Short (implode (lit "v8"))))
                          [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v5"))],
                              Mat
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "infer_ds"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "extend_dec_ienv"))),
                                                    Ident («namespace».Short (implode (lit "v5")))],
                                                Ident («namespace».Short (implode (lit "v12")))]],
                                        Ident («namespace».Short (implode (lit "v9")))],
                                    Ident («namespace».Short (implode (lit "v7")))])
                                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                    Mat (Ident («namespace».Short (implode (lit "v4"))))
                                      [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                            [Pvar (implode (lit "v1"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "extend_dec_ienv"))),
                                                          Ident («namespace».Short (implode (lit "v1")))],
                                                      Ident («namespace».Short (implode (lit "v5")))]],
                                              Ident («namespace».Short (implode (lit "v3")))]),
                                        (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                            [Pvar (implode (lit "v2"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                [Ident («namespace».Short (implode (lit "v2")))],
                                              Ident («namespace».Short (implode (lit "v3")))])])]),
                            (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v6"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "M_failure"))))
                                    [Ident («namespace».Short (implode (lit "v6")))],
                                  Ident («namespace».Short (implode (lit "v7")))])])])])))]
    (implode (lit "infer_ds"))

/- HOL4: inferProg_env_101 = write «infer_d» infer_d_v (write «infer_ds» infer_ds_v inferProg_env_100) -/
def inferProg_env_101 : sem_env v :=
  write (implode (lit "infer_d")) infer_d_v (write (implode (lit "infer_ds")) infer_ds_v inferProg_env_100)

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def start_type_id_v : v := (HOL.Aux.specPick fun x => NUM start_type_id x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_101 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 15))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 15))) → refs' = [])).val

/- HOL4: inferProg_env_102 = write «start_type_id» start_type_id_v inferProg_env_101 -/
def inferProg_env_102 : sem_env v := write (implode (lit "start_type_id")) start_type_id_v inferProg_env_101

/- HOL4: infertype_prog_v =
  Closure (merge_env inferProg_env_102 (merge_env parserProg_env_132 init_env)) «v3»
    (Fun «v4»
       (Mat
          (App Opapp
             [Var (Short «fst»);
              App Opapp
                [App Opapp [App Opapp [Var (Short «infer_ds»); Var (Short «v3»)]; Var (Short «v4»)];
                 App Opapp
                   [Var (Short «init_infer_state»);
                    Con (SOME (Short «Recordtypeinfer_st»))
                      [Lit (IntLit 0); Var (Short «fempty_1»); Var (Short «start_type_id»)]]]])
          [(Pcon (SOME (Short «M_success»)) [Pvar «v1»],
            Con (SOME (Short «M_success»))
              [App Opapp [App Opapp [Var (Short «extend_dec_ienv»); Var (Short «v1»)]; Var (Short «v3»)]]);
           (Pcon (SOME (Short «M_failure»)) [Pvar «v2»],Con (SOME (Short «M_failure»)) [Var (Short «v2»)])])) -/
def infertype_prog_v : v :=
  Closure (merge_env inferProg_env_102 (merge_env parserProg_env_132 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat
        (App Opapp
          [Ident («namespace».Short (implode (lit "fst"))),
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "infer_ds"))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v4")))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "init_infer_state"))),
                    Con (some («namespace».Short (implode (lit "Recordtypeinfer_st"))))
                      [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "fempty_1"))),
                        Ident («namespace».Short (implode (lit "start_type_id")))]]]])
        [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "M_success"))))
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "extend_dec_ienv"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Ident («namespace».Short (implode (lit "v3")))]]),
          (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v2"))],
            Con (some («namespace».Short (implode (lit "M_failure"))))
              [Ident («namespace».Short (implode (lit "v2")))])]))

/- HOL4: inferProg_env_103 = write «infertype_prog» infertype_prog_v inferProg_env_102 -/
def inferProg_env_103 : sem_env v := write (implode (lit "infertype_prog")) infertype_prog_v inferProg_env_102

/- HOL4: (∀x_1_x1_1_ v.
     TYPESYSTEM_T_TYPE (Tvar x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Tvar» 178 0)) [v3_1] ∧ STRING_TYPE x_1_x1_1_ v3_1) ∧
  (∀x_2_x2_1_ v.
     TYPESYSTEM_T_TYPE (Tvar_db x_2_x2_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Tvar_db» 178 1)) [v2_1] ∧ NUM x_2_x2_1_ v2_1) ∧
  ∀x_4_x3_1_ x_3_x3_2_ v.
    TYPESYSTEM_T_TYPE (Tapp x_4_x3_1_ x_3_x3_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Tapp» 178 2)) [v1_1; v1_2] ∧ LIST_TYPE TYPESYSTEM_T_TYPE x_4_x3_1_ v1_1 ∧
      NUM x_3_x3_2_ v1_2 -/
def TYPESYSTEM_T_TYPE : t → semanticPrimitives.v → Prop
  | Tvar x_1_x1_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Tvar")) 178 0)) [v3_1] ∧ STRING_TYPE x_1_x1_1_ v3_1
  | Tvar_db x_2_x2_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Tvar_db")) 178 1)) [v2_1] ∧ NUM x_2_x2_1_ v2_1
  | Tapp x_4_x3_1_ x_3_x3_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Tapp")) 178 2)) [v1_1, v1_2] ∧
        LIST_TYPE TYPESYSTEM_T_TYPE x_4_x3_1_ v1_1 ∧ NUM x_3_x3_2_ v1_2

/- HOL4: ∀v6 v5. t_walk_side v6 v5 ⇔ ∀v4. v5 = Infer_Tuvar v4 ⇒ t_wfs v6 -/
def t_walk_side (v6 : fmap Nat infer_t) (v5 : infer_t) : Prop := ∀ (v4 : Nat), v5 = Infer_Tuvar v4 → t_wfs v6

/- HOL4: ∀v1 v3 v2. t_ext_s_check_side v1 v3 v2 ⇔ t_wfs v1 -/
def t_ext_s_check_side (v1 : fmap Nat infer_t) (v3 : Nat) (v2 : infer_t) : Prop := t_wfs v1

/- HOL4: inferProg_env_104 = write_mod «inferProg» inferProg_env_103 parserProg_env_132 -/
def inferProg_env_104 : sem_env v :=
  write_mod (implode (lit "inferProg")) inferProg_env_103 parserProg_env_132

/- HOL4: (∀x_1_x1_1_ v.
     INFER_T_INFER_T_TYPE (Infer_Tvar_db x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Infer_tvar_db» 177 0)) [v3_1] ∧ NUM x_1_x1_1_ v3_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     INFER_T_INFER_T_TYPE (Infer_Tapp x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Infer_tapp» 177 1)) [v2_1; v2_2] ∧ LIST_TYPE INFER_T_INFER_T_TYPE x_3_x2_1_ v2_1 ∧
       NUM x_2_x2_2_ v2_2) ∧
  ∀x_4_x3_1_ v.
    INFER_T_INFER_T_TYPE (Infer_Tuvar x_4_x3_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Infer_tuvar» 177 2)) [v1_1] ∧ NUM x_4_x3_1_ v1_1 -/
def INFER_T_INFER_T_TYPE : infer_t → semanticPrimitives.v → Prop
  | Infer_Tvar_db x_1_x1_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Infer_tvar_db")) 177 0)) [v3_1] ∧ NUM x_1_x1_1_ v3_1
  | Infer_Tapp x_3_x2_1_ x_2_x2_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Infer_tapp")) 177 1)) [v2_1, v2_2] ∧
        LIST_TYPE INFER_T_INFER_T_TYPE x_3_x2_1_ v2_1 ∧ NUM x_2_x2_2_ v2_2
  | Infer_Tuvar x_4_x3_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Infer_tuvar")) 177 2)) [v1_1] ∧ NUM x_4_x3_1_ v1_1

/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    INFER_LOC_ERR_INFO_TYPE (loc_err_info x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Recordtypeloc_err_info» 179 0)) [v1_1; v1_2] ∧ OPTION_TYPE LOCS_TYPE x_2_x1_1_ v1_1 ∧
      NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE) x_1_x1_2_
        v1_2 -/
def INFER_LOC_ERR_INFO_TYPE : loc_err_info → semanticPrimitives.v → Prop
  | { loc := x_2_x1_1_, err := x_1_x1_2_ }, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeloc_err_info")) 179 0)) [v1_1, v1_2] ∧
        OPTION_TYPE LOCS_TYPE x_2_x1_1_ v1_1 ∧
          NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE) x_1_x1_2_
            v1_2

/- HOL4: ∀x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ v.
    INFER_INFER_ST_TYPE (infer_st x_3_x1_1_ x_2_x1_2_ x_1_x1_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Recordtypeinfer_st» 180 0)) [v1_1; v1_2; v1_3] ∧ NUM x_3_x1_1_ v1_1 ∧
      FMAP_TYPE num_cmp NUM INFER_T_INFER_T_TYPE x_2_x1_2_ v1_2 ∧ NUM x_1_x1_3_ v1_3 -/
def INFER_INFER_ST_TYPE : infer_st → semanticPrimitives.v → Prop
  | { next_uvar := x_3_x1_1_, subst := x_2_x1_2_, next_id := x_1_x1_3_ }, v =>
    ∃ v1_1 v1_2 v1_3,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeinfer_st")) 180 0)) [v1_1, v1_2, v1_3] ∧
        NUM x_3_x1_1_ v1_1 ∧ FMAP_TYPE num_compare NUM INFER_T_INFER_T_TYPE x_2_x1_2_ v1_2 ∧ NUM x_1_x1_3_ v1_3

/- HOL4: ∀x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ v.
    INFER_INF_ENV_TYPE (inf_env x_3_x1_1_ x_2_x1_2_ x_1_x1_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Recordtypeinf_env» 181 0)) [v1_1; v1_2; v1_3] ∧
      NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE NUM INFER_T_INFER_T_TYPE) x_3_x1_1_ v1_1 ∧
      NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
        (PAIR_TYPE (LIST_TYPE STRING_TYPE) (PAIR_TYPE (LIST_TYPE TYPESYSTEM_T_TYPE) NUM)) x_2_x1_2_ v1_2 ∧
      NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE) x_1_x1_3_
        v1_3 -/
def INFER_INF_ENV_TYPE : inf_env → semanticPrimitives.v → Prop
  | { inf_v := x_3_x1_1_, inf_c := x_2_x1_2_, inf_t := x_1_x1_3_ }, v =>
    ∃ v1_1 v1_2 v1_3,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeinf_env")) 181 0)) [v1_1, v1_2, v1_3] ∧
        NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE NUM INFER_T_INFER_T_TYPE) x_3_x1_1_ v1_1 ∧
          NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
              (PAIR_TYPE (LIST_TYPE STRING_TYPE) (PAIR_TYPE (LIST_TYPE TYPESYSTEM_T_TYPE) NUM)) x_2_x1_2_ v1_2 ∧
            NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE)
              x_1_x1_3_ v1_3

end inferProg
