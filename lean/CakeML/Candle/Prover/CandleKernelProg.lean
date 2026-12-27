import CakeML.Candle.Prover.Compute.Compute
import CakeML.Candle.Standard.MlKernel.MlHolKernelFunsProg
import CakeML.Prelude.M16Library
import CakeML.Aux.M16PartY.Encoding

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace candle_kernelProg
open HOL
open ast (Aalloc AallocEmpty Absolute Alength AltCompare Andalso App Arith Asr Assert Asub Atapp Atfun Attup Atvar Aupdate Aw8ScanEq Aw8ScanNeq Aw8alloc Aw8length Aw8sub Aw8subBit Aw8update Aw8updateBit BoolT CharT Compare Con ConfigGC ConsA CopyArrArr CopyArrVec CopyAw8Aw8 CopyAw8Str CopyStrAw8 CopyStrStr CopyVecArr CopyVecVec Dexn Dlet Dletrec Dlocal Dmod Dtabbrev Dtype Equality Explode FFI FMA Float64 Float64T FromTo Fun Geq Gt Handle Ident If Implode IntLit IntT Leq Let Letrec ListA ListAppend Lit Locs Log Lsl Lsr Lt Mat NoLocs Opapp Opassign Opderef Opref Orelse Pany Pcon Plit PolyCompare PrimA PtrEq Pvar Raise Ror RoundDown Shift Sqrt StrLit StrScanEq StrScanNeq StrT Strcat Strlen Strsub Test TowardsZero TupleA VfromList Vlength Vsub W64 W8 Word64 Word8 WordT Xor arith ast_t dec div_round exp locs lop op opb pat prim_type shape_assert shift test word_size)
open compute (compute_default_clock compute_thms)
open compute_exec (Pair cv_F cv_T)
open ffi (ffi_state)
open holKernel (thm)
open ml_hol_kernel_funsProg (THM_TYPE init_axioms_v init_context_v init_term_constants_v init_type_constants_v ml_hol_kernel_funsProg_env_100 ml_hol_kernel_funsProg_env_103 ml_hol_kernel_funsProg_env_114 ml_hol_kernel_funsProg_env_115 ml_hol_kernel_funsProg_env_118 ml_hol_kernel_funsProg_env_20 ml_hol_kernel_funsProg_env_23 ml_hol_kernel_funsProg_env_25 ml_hol_kernel_funsProg_env_26 ml_hol_kernel_funsProg_env_29 ml_hol_kernel_funsProg_env_34 ml_hol_kernel_funsProg_env_4 ml_hol_kernel_funsProg_env_41 ml_hol_kernel_funsProg_env_48 ml_hol_kernel_funsProg_env_49 ml_hol_kernel_funsProg_env_52 ml_hol_kernel_funsProg_env_64 ml_hol_kernel_funsProg_env_76 ml_hol_kernel_funsProg_env_83 ml_hol_kernel_funsProg_env_87 ml_hol_kernel_funsProg_env_90 ml_hol_kernel_funsProg_env_91 ml_hol_kernel_funsProg_env_93 ml_hol_kernel_funsProg_env_98 ml_hol_kernel_funsProg_env_99)
open ml_prog (empty_env init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE NUM)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Conv Recclosure Refv TypeStamp W8array sem_env source_eval_state stamp state store_v v)


/- HOL4: ty_to_v_v =
  Recclosure
    (merge_env empty_env
       (merge_env ml_hol_kernel_funsProg_env_118
          (merge_env ml_hol_kernel_funsProg_env_115
             (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                   (merge_env ml_hol_kernel_funsProg_env_100
                      (merge_env ml_hol_kernel_funsProg_env_99
                         (merge_env ml_hol_kernel_funsProg_env_98
                            (merge_env ml_hol_kernel_funsProg_env_93
                               (merge_env ml_hol_kernel_funsProg_env_91
                                  (merge_env ml_hol_kernel_funsProg_env_90
                                     (merge_env ml_hol_kernel_funsProg_env_87
                                        (merge_env ml_hol_kernel_funsProg_env_83
                                           (merge_env ml_hol_kernel_funsProg_env_76
                                              (merge_env ml_hol_kernel_funsProg_env_64
                                                 (merge_env ml_hol_kernel_funsProg_env_52
                                                    (merge_env ml_hol_kernel_funsProg_env_49
                                                       (merge_env ml_hol_kernel_funsProg_env_48
                                                          (merge_env ml_hol_kernel_funsProg_env_41
                                                             (merge_env ml_hol_kernel_funsProg_env_34
                                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                                   (merge_env ml_hol_kernel_funsProg_env_26
                                                                      (merge_env ml_hol_kernel_funsProg_env_25
                                                                         (merge_env ml_hol_kernel_funsProg_env_23
                                                                            (merge_env ml_hol_kernel_funsProg_env_20
                                                                               (merge_env empty_env
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_4
                                                                                     init_env)))))))))))))))))))))))))))
    [(«ty_to_v»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «Tyvar»)) [Pvar «v1»],
          Con (SOME (Long «Sexp» (Short «Expr»)))
            [Con (SOME (Short «::»))
               [Con (SOME (Long «Sexp» (Short «Atom»))) [Lit (StrLit «Tyvar»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «Sexp» (Short «Atom»))) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Tyapp»)) [Pvar «v4»; Pvar «v3»],
          Con (SOME (Long «Sexp» (Short «Expr»)))
            [Con (SOME (Short «::»))
               [Con (SOME (Long «Sexp» (Short «Atom»))) [Lit (StrLit «Tyapp»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «Sexp» (Short «Atom»))) [Var (Short «v4»)];
                   App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «map»));
                         Fun «v2» (App Opapp [Var (Short «ty_to_v»); Var (Short «v2»)])]; Var (Short «v3»)]]]])])]
    «ty_to_v» -/
def ty_to_v_v : v :=
  Recclosure
    (merge_env empty_env
      (merge_env ml_hol_kernel_funsProg_env_118
        (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
            (merge_env ml_hol_kernel_funsProg_env_103
              (merge_env ml_hol_kernel_funsProg_env_100
                (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                    (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                        (merge_env ml_hol_kernel_funsProg_env_90
                          (merge_env ml_hol_kernel_funsProg_env_87
                            (merge_env ml_hol_kernel_funsProg_env_83
                              (merge_env ml_hol_kernel_funsProg_env_76
                                (merge_env ml_hol_kernel_funsProg_env_64
                                  (merge_env ml_hol_kernel_funsProg_env_52
                                    (merge_env ml_hol_kernel_funsProg_env_49
                                      (merge_env ml_hol_kernel_funsProg_env_48
                                        (merge_env ml_hol_kernel_funsProg_env_41
                                          (merge_env ml_hol_kernel_funsProg_env_34
                                            (merge_env ml_hol_kernel_funsProg_env_29
                                              (merge_env ml_hol_kernel_funsProg_env_26
                                                (merge_env ml_hol_kernel_funsProg_env_25
                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                    (merge_env ml_hol_kernel_funsProg_env_20
                                                      (merge_env empty_env
                                                        (merge_env ml_hol_kernel_funsProg_env_4
                                                          init_env)))))))))))))))))))))))))))
    [(implode (lit "ty_to_v"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "Tyvar")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                        [Lit (StrLit (implode (lit "Tyvar")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                            [Ident («namespace».Short (implode (lit "v1")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (Pcon (some («namespace».Short (implode (lit "Tyapp"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                        [Lit (StrLit (implode (lit "Tyapp")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                            [Ident («namespace».Short (implode (lit "v4")))],
                          App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  Fun (implode (lit "v2"))
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "ty_to_v"))),
                                        Ident («namespace».Short (implode (lit "v2")))])],
                              Ident («namespace».Short (implode (lit "v3")))]]]])])]
    (implode (lit "ty_to_v"))

/- HOL4: candle_kernelProg_env = write «ty_to_v» ty_to_v_v empty_env -/
def candle_kernelProg_env : sem_env v := write (implode (lit "ty_to_v")) ty_to_v_v empty_env

/- HOL4: term_to_v_v =
  Recclosure
    (merge_env candle_kernelProg_env
       (merge_env ml_hol_kernel_funsProg_env_118
          (merge_env ml_hol_kernel_funsProg_env_115
             (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                   (merge_env ml_hol_kernel_funsProg_env_100
                      (merge_env ml_hol_kernel_funsProg_env_99
                         (merge_env ml_hol_kernel_funsProg_env_98
                            (merge_env ml_hol_kernel_funsProg_env_93
                               (merge_env ml_hol_kernel_funsProg_env_91
                                  (merge_env ml_hol_kernel_funsProg_env_90
                                     (merge_env ml_hol_kernel_funsProg_env_87
                                        (merge_env ml_hol_kernel_funsProg_env_83
                                           (merge_env ml_hol_kernel_funsProg_env_76
                                              (merge_env ml_hol_kernel_funsProg_env_64
                                                 (merge_env ml_hol_kernel_funsProg_env_52
                                                    (merge_env ml_hol_kernel_funsProg_env_49
                                                       (merge_env ml_hol_kernel_funsProg_env_48
                                                          (merge_env ml_hol_kernel_funsProg_env_41
                                                             (merge_env ml_hol_kernel_funsProg_env_34
                                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                                   (merge_env ml_hol_kernel_funsProg_env_26
                                                                      (merge_env ml_hol_kernel_funsProg_env_25
                                                                         (merge_env ml_hol_kernel_funsProg_env_23
                                                                            (merge_env ml_hol_kernel_funsProg_env_20
                                                                               (merge_env empty_env
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_4
                                                                                     init_env)))))))))))))))))))))))))))
    [(«term_to_v»,«v9»,
      Mat (Var (Short «v9»))
        [(Pcon (SOME (Short «Var»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «Sexp» (Short «Expr»)))
            [Con (SOME (Short «::»))
               [Con (SOME (Long «Sexp» (Short «Atom»))) [Lit (StrLit «Var»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «Sexp» (Short «Atom»))) [Var (Short «v2»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «ty_to_v»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Const»)) [Pvar «v4»; Pvar «v3»],
          Con (SOME (Long «Sexp» (Short «Expr»)))
            [Con (SOME (Short «::»))
               [Con (SOME (Long «Sexp» (Short «Atom»))) [Lit (StrLit «Const»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «Sexp» (Short «Atom»))) [Var (Short «v4»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «ty_to_v»); Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Comb»)) [Pvar «v6»; Pvar «v5»],
          Con (SOME (Long «Sexp» (Short «Expr»)))
            [Con (SOME (Short «::»))
               [Con (SOME (Long «Sexp» (Short «Atom»))) [Lit (StrLit «Comb»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «term_to_v»); Var (Short «v6»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «term_to_v»); Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Abs»)) [Pvar «v8»; Pvar «v7»],
          Con (SOME (Long «Sexp» (Short «Expr»)))
            [Con (SOME (Short «::»))
               [Con (SOME (Long «Sexp» (Short «Atom»))) [Lit (StrLit «Abs»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «term_to_v»); Var (Short «v8»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «term_to_v»); Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]]])])]
    «term_to_v» -/
def term_to_v_v : v :=
  Recclosure
    (merge_env candle_kernelProg_env
      (merge_env ml_hol_kernel_funsProg_env_118
        (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
            (merge_env ml_hol_kernel_funsProg_env_103
              (merge_env ml_hol_kernel_funsProg_env_100
                (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                    (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                        (merge_env ml_hol_kernel_funsProg_env_90
                          (merge_env ml_hol_kernel_funsProg_env_87
                            (merge_env ml_hol_kernel_funsProg_env_83
                              (merge_env ml_hol_kernel_funsProg_env_76
                                (merge_env ml_hol_kernel_funsProg_env_64
                                  (merge_env ml_hol_kernel_funsProg_env_52
                                    (merge_env ml_hol_kernel_funsProg_env_49
                                      (merge_env ml_hol_kernel_funsProg_env_48
                                        (merge_env ml_hol_kernel_funsProg_env_41
                                          (merge_env ml_hol_kernel_funsProg_env_34
                                            (merge_env ml_hol_kernel_funsProg_env_29
                                              (merge_env ml_hol_kernel_funsProg_env_26
                                                (merge_env ml_hol_kernel_funsProg_env_25
                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                    (merge_env ml_hol_kernel_funsProg_env_20
                                                      (merge_env empty_env
                                                        (merge_env ml_hol_kernel_funsProg_env_4
                                                          init_env)))))))))))))))))))))))))))
    [(implode (lit "term_to_v"), implode (lit "v9"),
        Mat (Ident («namespace».Short (implode (lit "v9"))))
          [(Pcon (some («namespace».Short (implode (lit "Var"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                        [Lit (StrLit (implode (lit "Var")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                            [Ident («namespace».Short (implode (lit "v2")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "ty_to_v"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Short (implode (lit "Const"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                        [Lit (StrLit (implode (lit "Const")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                            [Ident («namespace».Short (implode (lit "v4")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "ty_to_v"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Short (implode (lit "Comb"))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                        [Lit (StrLit (implode (lit "Comb")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "term_to_v"))),
                              Ident («namespace».Short (implode (lit "v6")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "term_to_v"))),
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Short (implode (lit "Abs"))))
                [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                        [Lit (StrLit (implode (lit "Abs")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "term_to_v"))),
                              Ident («namespace».Short (implode (lit "v8")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "term_to_v"))),
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])])]
    (implode (lit "term_to_v"))

/- HOL4: candle_kernelProg_env_0 = write «term_to_v» term_to_v_v candle_kernelProg_env -/
def candle_kernelProg_env_0 : sem_env v := write (implode (lit "term_to_v")) term_to_v_v candle_kernelProg_env

/- HOL4: thm_to_v_v =
  Closure
    (merge_env candle_kernelProg_env_0
       (merge_env ml_hol_kernel_funsProg_env_118
          (merge_env ml_hol_kernel_funsProg_env_115
             (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                   (merge_env ml_hol_kernel_funsProg_env_100
                      (merge_env ml_hol_kernel_funsProg_env_99
                         (merge_env ml_hol_kernel_funsProg_env_98
                            (merge_env ml_hol_kernel_funsProg_env_93
                               (merge_env ml_hol_kernel_funsProg_env_91
                                  (merge_env ml_hol_kernel_funsProg_env_90
                                     (merge_env ml_hol_kernel_funsProg_env_87
                                        (merge_env ml_hol_kernel_funsProg_env_83
                                           (merge_env ml_hol_kernel_funsProg_env_76
                                              (merge_env ml_hol_kernel_funsProg_env_64
                                                 (merge_env ml_hol_kernel_funsProg_env_52
                                                    (merge_env ml_hol_kernel_funsProg_env_49
                                                       (merge_env ml_hol_kernel_funsProg_env_48
                                                          (merge_env ml_hol_kernel_funsProg_env_41
                                                             (merge_env ml_hol_kernel_funsProg_env_34
                                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                                   (merge_env ml_hol_kernel_funsProg_env_26
                                                                      (merge_env ml_hol_kernel_funsProg_env_25
                                                                         (merge_env ml_hol_kernel_funsProg_env_23
                                                                            (merge_env ml_hol_kernel_funsProg_env_20
                                                                               (merge_env empty_env
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_4
                                                                                     init_env)))))))))))))))))))))))))))
    «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Sequent»)) [Pvar «v2»; Pvar «v1»],
         Con (SOME (Long «Sexp» (Short «Expr»)))
           [Con (SOME (Short «::»))
              [Con (SOME (Long «Sexp» (Short «Atom»))) [Lit (StrLit «Sequent»)];
               Con (SOME (Short «::»))
                 [Con (SOME (Long «Sexp» (Short «Expr»)))
                    [App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «term_to_v»)]; Var (Short «v2»)]];
                  Con (SOME (Short «::»))
                    [App Opapp [Var (Short «term_to_v»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]])]) -/
def thm_to_v_v : v :=
  Closure
    (merge_env candle_kernelProg_env_0
      (merge_env ml_hol_kernel_funsProg_env_118
        (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
            (merge_env ml_hol_kernel_funsProg_env_103
              (merge_env ml_hol_kernel_funsProg_env_100
                (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                    (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                        (merge_env ml_hol_kernel_funsProg_env_90
                          (merge_env ml_hol_kernel_funsProg_env_87
                            (merge_env ml_hol_kernel_funsProg_env_83
                              (merge_env ml_hol_kernel_funsProg_env_76
                                (merge_env ml_hol_kernel_funsProg_env_64
                                  (merge_env ml_hol_kernel_funsProg_env_52
                                    (merge_env ml_hol_kernel_funsProg_env_49
                                      (merge_env ml_hol_kernel_funsProg_env_48
                                        (merge_env ml_hol_kernel_funsProg_env_41
                                          (merge_env ml_hol_kernel_funsProg_env_34
                                            (merge_env ml_hol_kernel_funsProg_env_29
                                              (merge_env ml_hol_kernel_funsProg_env_26
                                                (merge_env ml_hol_kernel_funsProg_env_25
                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                    (merge_env ml_hol_kernel_funsProg_env_20
                                                      (merge_env empty_env
                                                        (merge_env ml_hol_kernel_funsProg_env_4
                                                          init_env)))))))))))))))))))))))))))
    (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
            [Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                    [Lit (StrLit (implode (lit "Sequent")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
                        [App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  Ident («namespace».Short (implode (lit "term_to_v")))],
                              Ident («namespace».Short (implode (lit "v2")))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "term_to_v"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])])

/- HOL4: candle_kernelProg_env_1 = write «thm_to_v» thm_to_v_v candle_kernelProg_env_0 -/
def candle_kernelProg_env_1 : sem_env v := write (implode (lit "thm_to_v")) thm_to_v_v candle_kernelProg_env_0

/- HOL4: update_to_v_v =
  Closure
    (merge_env candle_kernelProg_env_1
       (merge_env ml_hol_kernel_funsProg_env_118
          (merge_env ml_hol_kernel_funsProg_env_115
             (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                   (merge_env ml_hol_kernel_funsProg_env_100
                      (merge_env ml_hol_kernel_funsProg_env_99
                         (merge_env ml_hol_kernel_funsProg_env_98
                            (merge_env ml_hol_kernel_funsProg_env_93
                               (merge_env ml_hol_kernel_funsProg_env_91
                                  (merge_env ml_hol_kernel_funsProg_env_90
                                     (merge_env ml_hol_kernel_funsProg_env_87
                                        (merge_env ml_hol_kernel_funsProg_env_83
                                           (merge_env ml_hol_kernel_funsProg_env_76
                                              (merge_env ml_hol_kernel_funsProg_env_64
                                                 (merge_env ml_hol_kernel_funsProg_env_52
                                                    (merge_env ml_hol_kernel_funsProg_env_49
                                                       (merge_env ml_hol_kernel_funsProg_env_48
                                                          (merge_env ml_hol_kernel_funsProg_env_41
                                                             (merge_env ml_hol_kernel_funsProg_env_34
                                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                                   (merge_env ml_hol_kernel_funsProg_env_26
                                                                      (merge_env ml_hol_kernel_funsProg_env_25
                                                                         (merge_env ml_hol_kernel_funsProg_env_23
                                                                            (merge_env ml_hol_kernel_funsProg_env_20
                                                                               (merge_env empty_env
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_4
                                                                                     init_env)))))))))))))))))))))))))))
    «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Constspec»)) [Pvar «v5»; Pvar «v4»],
         Con (SOME (Long «Sexp» (Short «Expr»)))
           [Con (SOME (Short «::»))
              [Con (SOME (Long «Sexp» (Short «Atom»))) [Lit (StrLit «ConstSpec»)];
               Con (SOME (Short «::»))
                 [Con (SOME (Long «Sexp» (Short «Expr»)))
                    [App Opapp
                       [App Opapp
                          [Var (Long «List» (Short «map»));
                           Fun «v3»
                             (Mat (Var (Short «v3»))
                                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                  Con (SOME (Long «Sexp» (Short «Expr»)))
                                    [Con (SOME (Short «::»))
                                       [Con (SOME (Long «Sexp» (Short «Atom»))) [Var (Short «v2»)];
                                        Con (SOME (Short «::»))
                                          [App Opapp [Var (Short «term_to_v»); Var (Short «v1»)];
                                           Con (SOME (Short «[]»)) []]]])])]; Var (Short «v5»)]];
                  Con (SOME (Short «::»))
                    [App Opapp [Var (Short «term_to_v»); Var (Short «v4»)]; Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Typedefn»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
         Con (SOME (Long «Sexp» (Short «Expr»)))
           [Con (SOME (Short «::»))
              [Con (SOME (Long «Sexp» (Short «Atom»))) [Lit (StrLit «TypeDefn»)];
               Con (SOME (Short «::»))
                 [Con (SOME (Long «Sexp» (Short «Atom»))) [Var (Short «v9»)];
                  Con (SOME (Short «::»))
                    [App Opapp [Var (Short «term_to_v»); Var (Short «v8»)];
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «Sexp» (Short «Atom»))) [Var (Short «v7»)];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «Sexp» (Short «Atom»))) [Var (Short «v6»)]; Con (SOME (Short «[]»)) []]]]]]]);
        (Pcon (SOME (Short «Newtype»)) [Pvar «v11»; Pvar «v10»],
         Con (SOME (Long «Sexp» (Short «Expr»)))
           [Con (SOME (Short «::»))
              [Con (SOME (Long «Sexp» (Short «Atom»))) [Lit (StrLit «NewType»)];
               Con (SOME (Short «::»))
                 [Con (SOME (Long «Sexp» (Short «Atom»))) [Var (Short «v11»)];
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «Sexp» (Short «Atom»)))
                       [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v10»)]]; Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Newconst»)) [Pvar «v13»; Pvar «v12»],
         Con (SOME (Long «Sexp» (Short «Expr»)))
           [Con (SOME (Short «::»))
              [Con (SOME (Long «Sexp» (Short «Atom»))) [Lit (StrLit «NewConst»)];
               Con (SOME (Short «::»))
                 [Con (SOME (Long «Sexp» (Short «Atom»))) [Var (Short «v13»)];
                  Con (SOME (Short «::»))
                    [App Opapp [Var (Short «ty_to_v»); Var (Short «v12»)]; Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Newaxiom»)) [Pvar «v14»],
         Con (SOME (Long «Sexp» (Short «Expr»)))
           [Con (SOME (Short «::»))
              [Con (SOME (Long «Sexp» (Short «Atom»))) [Lit (StrLit «NewAxiom»)];
               Con (SOME (Short «::»))
                 [App Opapp [Var (Short «term_to_v»); Var (Short «v14»)]; Con (SOME (Short «[]»)) []]]])]) -/
def update_to_v_v : v :=
  Closure
    (merge_env candle_kernelProg_env_1
      (merge_env ml_hol_kernel_funsProg_env_118
        (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
            (merge_env ml_hol_kernel_funsProg_env_103
              (merge_env ml_hol_kernel_funsProg_env_100
                (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                    (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                        (merge_env ml_hol_kernel_funsProg_env_90
                          (merge_env ml_hol_kernel_funsProg_env_87
                            (merge_env ml_hol_kernel_funsProg_env_83
                              (merge_env ml_hol_kernel_funsProg_env_76
                                (merge_env ml_hol_kernel_funsProg_env_64
                                  (merge_env ml_hol_kernel_funsProg_env_52
                                    (merge_env ml_hol_kernel_funsProg_env_49
                                      (merge_env ml_hol_kernel_funsProg_env_48
                                        (merge_env ml_hol_kernel_funsProg_env_41
                                          (merge_env ml_hol_kernel_funsProg_env_34
                                            (merge_env ml_hol_kernel_funsProg_env_29
                                              (merge_env ml_hol_kernel_funsProg_env_26
                                                (merge_env ml_hol_kernel_funsProg_env_25
                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                    (merge_env ml_hol_kernel_funsProg_env_20
                                                      (merge_env empty_env
                                                        (merge_env ml_hol_kernel_funsProg_env_4
                                                          init_env)))))))))))))))))))))))))))
    (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "Constspec"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
            [Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                    [Lit (StrLit (implode (lit "ConstSpec")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
                        [App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  Fun (implode (lit "v3"))
                                    (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "Sexp"))
                                                («namespace».Short (implode (lit "Expr")))))
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Sexp"))
                                                        («namespace».Short (implode (lit "Atom")))))
                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "term_to_v"))),
                                                          Ident («namespace».Short (implode (lit "v1")))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]])])],
                              Ident («namespace».Short (implode (lit "v5")))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "term_to_v"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Typedefn"))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6"))],
          Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
            [Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                    [Lit (StrLit (implode (lit "TypeDefn")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                        [Ident («namespace».Short (implode (lit "v9")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "term_to_v"))),
                              Ident («namespace».Short (implode (lit "v8")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                                [Ident («namespace».Short (implode (lit "v7")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Sexp"))
                                        («namespace».Short (implode (lit "Atom")))))
                                    [Ident («namespace».Short (implode (lit "v6")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Newtype"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
          Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
            [Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                    [Lit (StrLit (implode (lit "NewType")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                        [Ident («namespace».Short (implode (lit "v11")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "Int"))
                                      («namespace».Short (implode (lit "toString")))),
                                  Ident («namespace».Short (implode (lit "v10")))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Newconst"))))
            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
          Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
            [Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                    [Lit (StrLit (implode (lit "NewConst")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                        [Ident («namespace».Short (implode (lit "v13")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "ty_to_v"))),
                              Ident («namespace».Short (implode (lit "v12")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Newaxiom")))) [Pvar (implode (lit "v14"))],
          Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Expr")))))
            [Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Atom")))))
                    [Lit (StrLit (implode (lit "NewAxiom")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "term_to_v"))),
                          Ident («namespace».Short (implode (lit "v14")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])])

/- HOL4: candle_kernelProg_env_2 = write «update_to_v» update_to_v_v candle_kernelProg_env_1 -/
def candle_kernelProg_env_2 : sem_env v :=
  write (implode (lit "update_to_v")) update_to_v_v candle_kernelProg_env_1

/- HOL4: thm_to_string_v =
  Closure
    (merge_env candle_kernelProg_env_2
       (merge_env ml_hol_kernel_funsProg_env_118
          (merge_env ml_hol_kernel_funsProg_env_115
             (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                   (merge_env ml_hol_kernel_funsProg_env_100
                      (merge_env ml_hol_kernel_funsProg_env_99
                         (merge_env ml_hol_kernel_funsProg_env_98
                            (merge_env ml_hol_kernel_funsProg_env_93
                               (merge_env ml_hol_kernel_funsProg_env_91
                                  (merge_env ml_hol_kernel_funsProg_env_90
                                     (merge_env ml_hol_kernel_funsProg_env_87
                                        (merge_env ml_hol_kernel_funsProg_env_83
                                           (merge_env ml_hol_kernel_funsProg_env_76
                                              (merge_env ml_hol_kernel_funsProg_env_64
                                                 (merge_env ml_hol_kernel_funsProg_env_52
                                                    (merge_env ml_hol_kernel_funsProg_env_49
                                                       (merge_env ml_hol_kernel_funsProg_env_48
                                                          (merge_env ml_hol_kernel_funsProg_env_41
                                                             (merge_env ml_hol_kernel_funsProg_env_34
                                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                                   (merge_env ml_hol_kernel_funsProg_env_26
                                                                      (merge_env ml_hol_kernel_funsProg_env_25
                                                                         (merge_env ml_hol_kernel_funsProg_env_23
                                                                            (merge_env ml_hol_kernel_funsProg_env_20
                                                                               (merge_env empty_env
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_4
                                                                                     init_env)))))))))))))))))))))))))))
    «v2»
    (Fun «v3»
       (App Strcat
          [App ListAppend
             [App ListAppend
                [App ListAppend
                   [Con (SOME (Short «::»))
                      [Lit (StrLit «# The following is a theorem of higher-order logic\n\n»);
                       Con (SOME (Short «[]»)) []];
                    Con (SOME (Short «::»))
                      [App Opapp
                         [Var (Long «Sexp» (Short «toPrettyString»));
                          App Opapp [Var (Short «thm_to_v»); Var (Short «v3»)]]; Con (SOME (Short «[]»)) []]];
                 Con (SOME (Short «::»))
                   [Lit (StrLit «\n# which is proved in the following context\n»); Con (SOME (Short «[]»)) []]];
              App Opapp
                [Var (Long «List» (Short «concat»));
                 App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «map»));
                       Fun «v1»
                         (Con (SOME (Short «::»))
                            [Lit (StrLit «\n»);
                             Con (SOME (Short «::»))
                               [App Opapp
                                  [Var (Long «Sexp» (Short «toPrettyString»));
                                   App Opapp [Var (Short «update_to_v»); Var (Short «v1»)]]; Con (SOME (Short «[]»)) []]])];
                    Var (Short «v2»)]]]])) -/
def thm_to_string_v : v :=
  Closure
    (merge_env candle_kernelProg_env_2
      (merge_env ml_hol_kernel_funsProg_env_118
        (merge_env ml_hol_kernel_funsProg_env_115
          (merge_env ml_hol_kernel_funsProg_env_114
            (merge_env ml_hol_kernel_funsProg_env_103
              (merge_env ml_hol_kernel_funsProg_env_100
                (merge_env ml_hol_kernel_funsProg_env_99
                  (merge_env ml_hol_kernel_funsProg_env_98
                    (merge_env ml_hol_kernel_funsProg_env_93
                      (merge_env ml_hol_kernel_funsProg_env_91
                        (merge_env ml_hol_kernel_funsProg_env_90
                          (merge_env ml_hol_kernel_funsProg_env_87
                            (merge_env ml_hol_kernel_funsProg_env_83
                              (merge_env ml_hol_kernel_funsProg_env_76
                                (merge_env ml_hol_kernel_funsProg_env_64
                                  (merge_env ml_hol_kernel_funsProg_env_52
                                    (merge_env ml_hol_kernel_funsProg_env_49
                                      (merge_env ml_hol_kernel_funsProg_env_48
                                        (merge_env ml_hol_kernel_funsProg_env_41
                                          (merge_env ml_hol_kernel_funsProg_env_34
                                            (merge_env ml_hol_kernel_funsProg_env_29
                                              (merge_env ml_hol_kernel_funsProg_env_26
                                                (merge_env ml_hol_kernel_funsProg_env_25
                                                  (merge_env ml_hol_kernel_funsProg_env_23
                                                    (merge_env ml_hol_kernel_funsProg_env_20
                                                      (merge_env empty_env
                                                        (merge_env ml_hol_kernel_funsProg_env_4
                                                          init_env)))))))))))))))))))))))))))
    (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (App Strcat
        [App ListAppend
            [App ListAppend
                [App ListAppend
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (StrLit (implode (lit "# The following is a theorem of higher-order logic\n\n"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "Sexp"))
                                  («namespace».Short (implode (lit "toPrettyString")))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "thm_to_v"))),
                                  Ident («namespace».Short (implode (lit "v3")))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (StrLit (implode (lit "\n# which is proved in the following context\n"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]],
              App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "concat")))),
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v1"))
                            (Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (StrLit (implode (lit "\n"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "Sexp"))
                                            («namespace».Short (implode (lit "toPrettyString")))),
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "update_to_v"))),
                                            Ident («namespace».Short (implode (lit "v1")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])],
                      Ident («namespace».Short (implode (lit "v2")))]]]]))

/- HOL4: candle_kernelProg_env_3 = write «thm_to_string» thm_to_string_v candle_kernelProg_env_2 -/
def candle_kernelProg_env_3 : sem_env v :=
  write (implode (lit "thm_to_string")) thm_to_string_v candle_kernelProg_env_2

/- HOL4: Kernel_print_thm_v =
  Closure
    (merge_env empty_env
       (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
             (merge_env ml_hol_kernel_funsProg_env_115
                (merge_env ml_hol_kernel_funsProg_env_114
                   (merge_env ml_hol_kernel_funsProg_env_103
                      (merge_env ml_hol_kernel_funsProg_env_100
                         (merge_env ml_hol_kernel_funsProg_env_99
                            (merge_env ml_hol_kernel_funsProg_env_98
                               (merge_env ml_hol_kernel_funsProg_env_93
                                  (merge_env ml_hol_kernel_funsProg_env_91
                                     (merge_env ml_hol_kernel_funsProg_env_90
                                        (merge_env ml_hol_kernel_funsProg_env_87
                                           (merge_env ml_hol_kernel_funsProg_env_83
                                              (merge_env ml_hol_kernel_funsProg_env_76
                                                 (merge_env ml_hol_kernel_funsProg_env_64
                                                    (merge_env ml_hol_kernel_funsProg_env_52
                                                       (merge_env ml_hol_kernel_funsProg_env_49
                                                          (merge_env ml_hol_kernel_funsProg_env_48
                                                             (merge_env ml_hol_kernel_funsProg_env_41
                                                                (merge_env ml_hol_kernel_funsProg_env_34
                                                                   (merge_env ml_hol_kernel_funsProg_env_29
                                                                      (merge_env ml_hol_kernel_funsProg_env_26
                                                                         (merge_env ml_hol_kernel_funsProg_env_25
                                                                            (merge_env ml_hol_kernel_funsProg_env_23
                                                                               (merge_env ml_hol_kernel_funsProg_env_20
                                                                                  (merge_env empty_env
                                                                                     (merge_env
                                                                                        ml_hol_kernel_funsProg_env_4
                                                                                        init_env))))))))))))))))))))))))))))
    «th»
    (Mat (Var (Short «th»))
       [(Pcon (SOME (Short «Sequent»)) [Pvar «tms»; Pvar «c»],
         Let (SOME «ctxt») (App Opapp [Var (Short «!»); Var (Short «the_context»)])
           (Let (SOME «str») (App Opapp [App Opapp [Var (Short «thm_to_string»); Var (Short «ctxt»)]; Var (Short «th»)])
              (Let (SOME « v0») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
                 (Let (SOME «arr»)
                    (App Opapp [App Opapp [Var (Long «Word8Array» (Short «array»)); Lit (IntLit 0)]; Var (Short « v0»)])
                    (App (FFI «kernel_ffi») [Var (Short «str»); Var (Short «arr»)])))))]) -/
def Kernel_print_thm_v : v :=
  Closure
    (merge_env empty_env
      (merge_env candle_kernelProg_env_3
        (merge_env ml_hol_kernel_funsProg_env_118
          (merge_env ml_hol_kernel_funsProg_env_115
            (merge_env ml_hol_kernel_funsProg_env_114
              (merge_env ml_hol_kernel_funsProg_env_103
                (merge_env ml_hol_kernel_funsProg_env_100
                  (merge_env ml_hol_kernel_funsProg_env_99
                    (merge_env ml_hol_kernel_funsProg_env_98
                      (merge_env ml_hol_kernel_funsProg_env_93
                        (merge_env ml_hol_kernel_funsProg_env_91
                          (merge_env ml_hol_kernel_funsProg_env_90
                            (merge_env ml_hol_kernel_funsProg_env_87
                              (merge_env ml_hol_kernel_funsProg_env_83
                                (merge_env ml_hol_kernel_funsProg_env_76
                                  (merge_env ml_hol_kernel_funsProg_env_64
                                    (merge_env ml_hol_kernel_funsProg_env_52
                                      (merge_env ml_hol_kernel_funsProg_env_49
                                        (merge_env ml_hol_kernel_funsProg_env_48
                                          (merge_env ml_hol_kernel_funsProg_env_41
                                            (merge_env ml_hol_kernel_funsProg_env_34
                                              (merge_env ml_hol_kernel_funsProg_env_29
                                                (merge_env ml_hol_kernel_funsProg_env_26
                                                  (merge_env ml_hol_kernel_funsProg_env_25
                                                    (merge_env ml_hol_kernel_funsProg_env_23
                                                      (merge_env ml_hol_kernel_funsProg_env_20
                                                        (merge_env empty_env
                                                          (merge_env ml_hol_kernel_funsProg_env_4
                                                            init_env))))))))))))))))))))))))))))
    (implode (lit "th"))
    (Mat (Ident («namespace».Short (implode (lit "th"))))
      [(Pcon (some («namespace».Short (implode (lit "Sequent"))))
            [Pvar (implode (lit "tms")), Pvar (implode (lit "c"))],
          Let (some (implode (lit "ctxt")))
            (App Opapp
              [Ident («namespace».Short (implode (lit "!"))), Ident («namespace».Short (implode (lit "the_context")))])
            (Let (some (implode (lit "str")))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "thm_to_string"))),
                      Ident («namespace».Short (implode (lit "ctxt")))],
                  Ident («namespace».Short (implode (lit "th")))])
              (Let (some (implode (lit " v0")))
                (App Opapp
                  [Ident («namespace».Long (implode (lit "Word8")) («namespace».Short (implode (lit "fromInt")))),
                    Lit (IntLit (int_of_num 0))])
                (Let (some (implode (lit "arr")))
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "Word8Array")) («namespace».Short (implode (lit "array")))),
                          Lit (IntLit (int_of_num 0))],
                      Ident («namespace».Short (implode (lit " v0")))])
                  (App (FFI (implode (lit "kernel_ffi")))
                    [Ident («namespace».Short (implode (lit "str"))),
                      Ident («namespace».Short (implode (lit "arr")))])))))])

/- HOL4: candle_kernelProg_env_4 = write «print_thm» Kernel_print_thm_v empty_env -/
def candle_kernelProg_env_4 : sem_env v := write (implode (lit "print_thm")) Kernel_print_thm_v empty_env

/- HOL4: dest_num_v =
  Recclosure
    (merge_env empty_env
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    [(«dest_num»,«v29»,
      Mat (Var (Short «v29»))
        [(Pcon (SOME (Short «Const»)) [Pvar «v8»; Pvar «v7»],
          If
            (App Equality
               [Var (Short «v29»);
                Con (SOME (Short «Const»))
                  [Lit (StrLit «_0»); Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []]]])
            (Con (SOME (Short «Some»)) [Lit (IntLit 0)]) (Con (SOME (Short «None»)) []));
         (Pcon (SOME (Short «Comb»)) [Pcon (SOME (Short «Const»)) [Pvar «v24»; Pvar «v22»]; Pvar «v21»],
          Mat (App Opapp [Var (Short «dest_num»); Var (Short «v21»)])
            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
             (Pcon (SOME (Short «Some»)) [Pvar «v20»],
              If
                (App Equality
                   [Con (SOME (Short «Const»)) [Var (Short «v24»); Var (Short «v22»)];
                    Con (SOME (Short «Const»))
                      [Lit (StrLit «BIT0»);
                       Con (SOME (Short «Tyapp»))
                         [Lit (StrLit «fun»);
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «[]»)) []]]]]])
                (Con (SOME (Short «Some»)) [App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v20»)]])
                (If
                   (App Equality
                      [Con (SOME (Short «Const»)) [Var (Short «v24»); Var (Short «v22»)];
                       Con (SOME (Short «Const»))
                         [Lit (StrLit «BIT1»);
                          Con (SOME (Short «Tyapp»))
                            [Lit (StrLit «fun»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                                   Con (SOME (Short «[]»)) []]]]]])
                   (Con (SOME (Short «Some»))
                      [App (Arith Add IntT) [App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v20»)]; Lit (IntLit 1)]])
                   (Con (SOME (Short «None»)) [])))]); (Pvar «v28»,Con (SOME (Short «None»)) [])])] «dest_num» -/
def dest_num_v : v :=
  Recclosure
    (merge_env empty_env
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    [(implode (lit "dest_num"), implode (lit "v29"),
        Mat (Ident («namespace».Short (implode (lit "v29"))))
          [(Pcon (some («namespace».Short (implode (lit "Const"))))
                [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              If
                (App Equality
                  [Ident («namespace».Short (implode (lit "v29"))),
                    Con (some («namespace».Short (implode (lit "Const"))))
                      [Lit (StrLit (implode (lit "_0"))),
                        Con (some («namespace».Short (implode (lit "Tyapp"))))
                          [Lit (StrLit (implode (lit "num"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []]]])
                (Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 0))])
                (Con (some («namespace».Short (implode (lit "None")))) [])),
            (Pcon (some («namespace».Short (implode (lit "Comb"))))
                [Pcon (some («namespace».Short (implode (lit "Const"))))
                    [Pvar (implode (lit "v24")), Pvar (implode (lit "v22"))],
                  Pvar (implode (lit "v21"))],
              Mat
                (App Opapp
                  [Ident («namespace».Short (implode (lit "dest_num"))),
                    Ident («namespace».Short (implode (lit "v21")))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v20"))],
                    If
                      (App Equality
                        [Con (some («namespace».Short (implode (lit "Const"))))
                            [Ident («namespace».Short (implode (lit "v24"))),
                              Ident («namespace».Short (implode (lit "v22")))],
                          Con (some («namespace».Short (implode (lit "Const"))))
                            [Lit (StrLit (implode (lit "BIT0"))),
                              Con (some («namespace».Short (implode (lit "Tyapp"))))
                                [Lit (StrLit (implode (lit "fun"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                        [Lit (StrLit (implode (lit "num"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                            [Lit (StrLit (implode (lit "num"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
                      (Con (some («namespace».Short (implode (lit "Some"))))
                        [App (Arith ast.Mul IntT)
                            [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v20")))]])
                      (If
                        (App Equality
                          [Con (some («namespace».Short (implode (lit "Const"))))
                              [Ident («namespace».Short (implode (lit "v24"))),
                                Ident («namespace».Short (implode (lit "v22")))],
                            Con (some («namespace».Short (implode (lit "Const"))))
                              [Lit (StrLit (implode (lit "BIT1"))),
                                Con (some («namespace».Short (implode (lit "Tyapp"))))
                                  [Lit (StrLit (implode (lit "fun"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                          [Lit (StrLit (implode (lit "num"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                              [Lit (StrLit (implode (lit "num"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
                        (Con (some («namespace».Short (implode (lit "Some"))))
                          [App (Arith ast.Add IntT)
                              [App (Arith ast.Mul IntT)
                                  [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v20")))],
                                Lit (IntLit (int_of_num 1))]])
                        (Con (some («namespace».Short (implode (lit "None")))) [])))]),
            (Pvar (implode (lit "v28")), Con (some («namespace».Short (implode (lit "None")))) [])])]
    (implode (lit "dest_num"))

/- HOL4: candle_kernelProg_env_5 = write «dest_num» dest_num_v empty_env -/
def candle_kernelProg_env_5 : sem_env v := write (implode (lit "dest_num")) dest_num_v empty_env

/- HOL4: dest_numeral_v =
  Closure
    (merge_env candle_kernelProg_env_5
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v20»
    (Mat (Var (Short «v20»))
       [(Pcon (SOME (Short «Comb»)) [Pcon (SOME (Short «Const»)) [Pvar «v15»; Pvar «v13»]; Pvar «v12»],
         If
           (App Equality
              [Con (SOME (Short «Const»)) [Var (Short «v15»); Var (Short «v13»)];
               Con (SOME (Short «Const»))
                 [Lit (StrLit «NUMERAL»);
                  Con (SOME (Short «Tyapp»))
                    [Lit (StrLit «fun»);
                     Con (SOME (Short «::»))
                       [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                        Con (SOME (Short «::»))
                          [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                           Con (SOME (Short «[]»)) []]]]]])
           (Mat (App Opapp [Var (Short «dest_num»); Var (Short «v12»)])
              [(Pcon (SOME (Short «None»)) (MAP Pvar []),
                Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «dest_numeral»)]));
               (Pcon (SOME (Short «Some»)) (MAP Pvar [«v11»]),Var (Short «v11»))])
           (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «dest_numeral»)])));
        (Pvar «v19»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «dest_numeral»)]))]) -/
def dest_numeral_v : v :=
  Closure
    (merge_env candle_kernelProg_env_5
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v20"))
    (Mat (Ident («namespace».Short (implode (lit "v20"))))
      [(Pcon (some («namespace».Short (implode (lit "Comb"))))
            [Pcon (some («namespace».Short (implode (lit "Const"))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v13"))],
              Pvar (implode (lit "v12"))],
          If
            (App Equality
              [Con (some («namespace».Short (implode (lit "Const"))))
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v13")))],
                Con (some («namespace».Short (implode (lit "Const"))))
                  [Lit (StrLit (implode (lit "NUMERAL"))),
                    Con (some («namespace».Short (implode (lit "Tyapp"))))
                      [Lit (StrLit (implode (lit "fun"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Tyapp"))))
                              [Lit (StrLit (implode (lit "num"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                  [Lit (StrLit (implode (lit "num"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
            (Mat
              (App Opapp
                [Ident («namespace».Short (implode (lit "dest_num"))), Ident («namespace».Short (implode (lit "v12")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) (MAP Pvar []),
                  Raise
                    (Con (some («namespace».Short (implode (lit "Failure"))))
                      [Lit (StrLit (implode (lit "dest_numeral")))])),
                (Pcon (some («namespace».Short (implode (lit "Some")))) (MAP Pvar [implode (lit "v11")]),
                  Ident («namespace».Short (implode (lit "v11"))))])
            (Raise
              (Con (some («namespace».Short (implode (lit "Failure"))))
                [Lit (StrLit (implode (lit "dest_numeral")))]))),
        (Pvar (implode (lit "v19")),
          Raise
            (Con (some («namespace».Short (implode (lit "Failure")))) [Lit (StrLit (implode (lit "dest_numeral")))]))])

/- HOL4: candle_kernelProg_env_6 = write «dest_numeral» dest_numeral_v candle_kernelProg_env_5 -/
def candle_kernelProg_env_6 : sem_env v :=
  write (implode (lit "dest_numeral")) dest_numeral_v candle_kernelProg_env_5

/- HOL4: dest_numeral_opt_v =
  Closure
    (merge_env candle_kernelProg_env_6
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v20»
    (Mat (Var (Short «v20»))
       [(Pcon (SOME (Short «Comb»)) [Pcon (SOME (Short «Const»)) [Pvar «v15»; Pvar «v13»]; Pvar «v12»],
         If
           (App Equality
              [Con (SOME (Short «Const»)) [Var (Short «v15»); Var (Short «v13»)];
               Con (SOME (Short «Const»))
                 [Lit (StrLit «NUMERAL»);
                  Con (SOME (Short «Tyapp»))
                    [Lit (StrLit «fun»);
                     Con (SOME (Short «::»))
                       [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                        Con (SOME (Short «::»))
                          [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                           Con (SOME (Short «[]»)) []]]]]])
           (Mat (App Opapp [Var (Short «dest_num»); Var (Short «v12»)])
              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «Some»)) [Pvar «v11»],Con (SOME (Short «Some»)) [Var (Short «v11»)])])
           (Con (SOME (Short «None»)) [])); (Pvar «v19»,Con (SOME (Short «None»)) [])]) -/
def dest_numeral_opt_v : v :=
  Closure
    (merge_env candle_kernelProg_env_6
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v20"))
    (Mat (Ident («namespace».Short (implode (lit "v20"))))
      [(Pcon (some («namespace».Short (implode (lit "Comb"))))
            [Pcon (some («namespace».Short (implode (lit "Const"))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v13"))],
              Pvar (implode (lit "v12"))],
          If
            (App Equality
              [Con (some («namespace».Short (implode (lit "Const"))))
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v13")))],
                Con (some («namespace».Short (implode (lit "Const"))))
                  [Lit (StrLit (implode (lit "NUMERAL"))),
                    Con (some («namespace».Short (implode (lit "Tyapp"))))
                      [Lit (StrLit (implode (lit "fun"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Tyapp"))))
                              [Lit (StrLit (implode (lit "num"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                  [Lit (StrLit (implode (lit "num"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
            (Mat
              (App Opapp
                [Ident («namespace».Short (implode (lit "dest_num"))), Ident («namespace».Short (implode (lit "v12")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v11"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v11")))])])
            (Con (some («namespace».Short (implode (lit "None")))) [])),
        (Pvar (implode (lit "v19")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: candle_kernelProg_env_7 = write «dest_numeral_opt» dest_numeral_opt_v candle_kernelProg_env_6 -/
def candle_kernelProg_env_7 : sem_env v :=
  write (implode (lit "dest_numeral_opt")) dest_numeral_opt_v candle_kernelProg_env_6

/- HOL4: list_dest_comb_v =
  Recclosure
    (merge_env candle_kernelProg_env_7
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    [(«list_dest_comb»,«v10»,
      Fun «v9»
        (Mat (Var (Short «v9»))
           [(Pcon (SOME (Short «Var»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»)) [Con (SOME (Short «Var»)) [Var (Short «v2»); Var (Short «v1»)]; Var (Short «v10»)]);
            (Pcon (SOME (Short «Const»)) [Pvar «v4»; Pvar «v3»],
             Con (SOME (Short «::»))
               [Con (SOME (Short «Const»)) [Var (Short «v4»); Var (Short «v3»)]; Var (Short «v10»)]);
            (Pcon (SOME (Short «Comb»)) [Pvar «v6»; Pvar «v5»],
             App Opapp
               [App Opapp [Var (Short «list_dest_comb»); Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v10»)]];
                Var (Short «v6»)]);
            (Pcon (SOME (Short «Abs»)) [Pvar «v8»; Pvar «v7»],
             Con (SOME (Short «::»)) [Con (SOME (Short «Abs»)) [Var (Short «v8»); Var (Short «v7»)]; Var (Short «v10»)])]))]
    «list_dest_comb» -/
def list_dest_comb_v : v :=
  Recclosure
    (merge_env candle_kernelProg_env_7
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    [(implode (lit "list_dest_comb"), implode (lit "v10"),
        Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon (some («namespace».Short (implode (lit "Var"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Short (implode (lit "Var"))))
                      [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))],
                    Ident («namespace».Short (implode (lit "v10")))]),
              (Pcon (some («namespace».Short (implode (lit "Const"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Short (implode (lit "Const"))))
                      [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v10")))]),
              (Pcon (some («namespace».Short (implode (lit "Comb"))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "list_dest_comb"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v5"))),
                            Ident («namespace».Short (implode (lit "v10")))]],
                    Ident («namespace».Short (implode (lit "v6")))]),
              (Pcon (some («namespace».Short (implode (lit "Abs"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Short (implode (lit "Abs"))))
                      [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7")))],
                    Ident («namespace».Short (implode (lit "v10")))])]))]
    (implode (lit "list_dest_comb"))

/- HOL4: candle_kernelProg_env_8 = write «list_dest_comb» list_dest_comb_v candle_kernelProg_env_7 -/
def candle_kernelProg_env_8 : sem_env v :=
  write (implode (lit "list_dest_comb")) list_dest_comb_v candle_kernelProg_env_7

/- HOL4: mapoption_v =
  Recclosure
    (merge_env candle_kernelProg_env_8
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    [(«mapoption»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (App Opapp [Var (Short «v5»); Var (Short «v4»)])
               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                 Mat (App Opapp [App Opapp [Var (Short «mapoption»); Var (Short «v5»)]; Var (Short «v3»)])
                   [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                     Con (SOME (Short «Some»)) [Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])])])]))]
    «mapoption» -/
def mapoption_v : v :=
  Recclosure
    (merge_env candle_kernelProg_env_8
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    [(implode (lit "mapoption"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Some"))))
                  [Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                      Mat
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "mapoption"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Ident («namespace».Short (implode (lit "v3")))])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Ident («namespace».Short (implode (lit "v1")))]])])])]))]
    (implode (lit "mapoption"))

/- HOL4: candle_kernelProg_env_9 = write «mapoption» mapoption_v candle_kernelProg_env_8 -/
def candle_kernelProg_env_9 : sem_env v :=
  write (implode (lit "mapoption")) mapoption_v candle_kernelProg_env_8

/- HOL4: app_type_v =
  Closure
    (merge_env candle_kernelProg_env_9
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v2»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «funpow»);
              Fun «v1»
                (Con (SOME (Short «Tyapp»))
                   [Lit (StrLit «fun»);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Tyapp»)) [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                       Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]])]; Var (Short «v2»)];
        Con (SOME (Short «Tyapp»)) [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []]]) -/
def app_type_v : v :=
  Closure
    (merge_env candle_kernelProg_env_9
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v2"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "funpow"))),
                Fun (implode (lit "v1"))
                  (Con (some («namespace».Short (implode (lit "Tyapp"))))
                    [Lit (StrLit (implode (lit "fun"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Tyapp"))))
                            [Lit (StrLit (implode (lit "cval"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v1"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]])],
            Ident («namespace».Short (implode (lit "v2")))],
        Con (some («namespace».Short (implode (lit "Tyapp"))))
          [Lit (StrLit (implode (lit "cval"))), Con (some («namespace».Short (implode (lit "[]")))) []]])

/- HOL4: candle_kernelProg_env_10 = write «app_type» app_type_v candle_kernelProg_env_9 -/
def candle_kernelProg_env_10 : sem_env v :=
  write (implode (lit "app_type")) app_type_v candle_kernelProg_env_9

/- HOL4: candle_kernelProg_env_11 =
  write_cons «Ispair» (0,TypeStamp «Ispair» 45 2)
    (write_cons «Snd» (0,TypeStamp «Snd» 45 1) (write_cons «Fst» (0,TypeStamp «Fst» 45 0) candle_kernelProg_env_10)) -/
def candle_kernelProg_env_11 : sem_env v :=
  write_cons (implode (lit "Ispair")) (0, TypeStamp (implode (lit "Ispair")) 45 2)
    (write_cons (implode (lit "Snd")) (0, TypeStamp (implode (lit "Snd")) 45 1)
      (write_cons (implode (lit "Fst")) (0, TypeStamp (implode (lit "Fst")) 45 0) candle_kernelProg_env_10))

/- HOL4: candle_kernelProg_env_12 =
  write_cons «Eq» (0,TypeStamp «Eq» 46 6)
    (write_cons «Less_1» (0,TypeStamp «Less_1» 46 5)
       (write_cons «Mod» (0,TypeStamp «Mod» 46 4)
          (write_cons «Div_1» (0,TypeStamp «Div_1» 46 3)
             (write_cons «Mul» (0,TypeStamp «Mul» 46 2)
                (write_cons «Sub» (0,TypeStamp «Sub» 46 1)
                   (write_cons «Add» (0,TypeStamp «Add» 46 0) candle_kernelProg_env_11)))))) -/
def candle_kernelProg_env_12 : sem_env v :=
  write_cons (implode (lit "Eq")) (0, TypeStamp (implode (lit "Eq")) 46 6)
    (write_cons (implode (lit "Less_1")) (0, TypeStamp (implode (lit "Less_1")) 46 5)
      (write_cons (implode (lit "Mod")) (0, TypeStamp (implode (lit "Mod")) 46 4)
        (write_cons (implode (lit "Div_1")) (0, TypeStamp (implode (lit "Div_1")) 46 3)
          (write_cons (implode (lit "Mul")) (0, TypeStamp (implode (lit "Mul")) 46 2)
            (write_cons (implode (lit "Sub")) (0, TypeStamp (implode (lit "Sub")) 46 1)
              (write_cons (implode (lit "Add")) (0, TypeStamp (implode (lit "Add")) 46 0) candle_kernelProg_env_11))))))

/- HOL4: candle_kernelProg_env_13 =
  write_cons «Binop» (3,TypeStamp «Binop» 47 7)
    (write_cons «Uop» (2,TypeStamp «Uop» 47 6)
       (write_cons «Let» (3,TypeStamp «Let» 47 5)
          (write_cons «If» (3,TypeStamp «If» 47 4)
             (write_cons «App» (2,TypeStamp «App» 47 3)
                (write_cons «Var_1» (1,TypeStamp «Var_1» 47 2)
                   (write_cons «Num» (1,TypeStamp «Num» 47 1)
                      (write_cons «Pair» (2,TypeStamp «Pair» 47 0) candle_kernelProg_env_12))))))) -/
def candle_kernelProg_env_13 : sem_env v :=
  write_cons (implode (lit "Binop")) (3, TypeStamp (implode (lit "Binop")) 47 7)
    (write_cons (implode (lit "Uop")) (2, TypeStamp (implode (lit "Uop")) 47 6)
      (write_cons (implode (lit "Let")) (3, TypeStamp (implode (lit "Let")) 47 5)
        (write_cons (implode (lit "If")) (3, TypeStamp (implode (lit "If")) 47 4)
          (write_cons (implode (lit "App")) (2, TypeStamp (implode (lit "App")) 47 3)
            (write_cons (implode (lit "Var_1")) (1, TypeStamp (implode (lit "Var_1")) 47 2)
              (write_cons (implode (lit "Num")) (1, TypeStamp (implode (lit "Num")) 47 1)
                (write_cons (implode (lit "Pair")) (2, TypeStamp (implode (lit "Pair")) 47 0)
                  candle_kernelProg_env_12)))))))

/- HOL4: dest_cexp_v =
  Recclosure
    (merge_env candle_kernelProg_env_13
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    [(«dest_cexp»,«v59»,
      Mat (App Opapp [App Opapp [Var (Short «list_dest_comb»); Con (SOME (Short «[]»)) []]; Var (Short «v59»)])
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v58»; Pvar «v57»],
          Mat (Var (Short «v58»))
            [(Pcon (SOME (Short «Var»)) [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v57»))
                [(Pcon (SOME (Short «[]»)) [],
                  If
                    (App Equality
                       [Var (Short «v3»); Con (SOME (Short «Tyapp»)) [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []]])
                    (Con (SOME (Short «Some»)) [Con (SOME (Short «Var_1»)) [Var (Short «v4»)]])
                    (Con (SOME (Short «None»)) []));
                 (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «None»)) [])]);
             (Pcon (SOME (Short «Const»)) [Pvar «v52»; Pvar «v51»],
              If
                (App Equality
                   [Con (SOME (Short «Const»)) [Var (Short «v52»); Var (Short «v51»)];
                    Con (SOME (Short «Const»))
                      [Lit (StrLit «LET»);
                       Con (SOME (Short «Tyapp»))
                         [Lit (StrLit «fun»);
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Tyapp»))
                               [Lit (StrLit «fun»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Tyapp»)) [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Tyapp»)) [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                      Con (SOME (Short «[]»)) []]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Tyapp»))
                                  [Lit (StrLit «fun»);
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Tyapp»)) [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Short «Tyapp»)) [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                         Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]]])
                (Mat (Var (Short «v57»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «::»)) [Pvar «v28»; Pvar «v27»],
                     Mat (Var (Short «v28»))
                       [(Pcon (SOME (Short «Var»)) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «Const»)) [Pvar «v8»; Pvar «v7»],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «Comb»)) [Pvar «v10»; Pvar «v9»],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «Abs»)) [Pvar «v26»; Pvar «v25»],
                         Mat (Var (Short «v26»))
                           [(Pcon (SOME (Short «Var»)) [Pvar «v18»; Pvar «v17»],
                             Mat (Var (Short «v27»))
                               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                (Pcon (SOME (Short «::»)) [Pvar «v16»; Pvar «v15»],
                                 Mat (Var (Short «v15»))
                                   [(Pcon (SOME (Short «[]»)) [],
                                     If
                                       (App Equality
                                          [Var (Short «v17»);
                                           Con (SOME (Short «Tyapp»)) [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []]])
                                       (Mat (App Opapp [Var (Short «dest_cexp»); Var (Short «v16»)])
                                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                           (Pcon (SOME (Short «Some»)) [Pvar «v12»],
                                            Mat (App Opapp [Var (Short «dest_cexp»); Var (Short «v25»)])
                                              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                               (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                                                Con (SOME (Short «Some»))
                                                  [Con (SOME (Short «Let»))
                                                     [Var (Short «v18»); Var (Short «v12»); Var (Short «v11»)]])])])
                                       (Con (SOME (Short «None»)) []));
                                    (Pcon (SOME (Short «::»)) [Pvar «v14»; Pvar «v13»],Con (SOME (Short «None»)) [])])]);
                            (Pcon (SOME (Short «Const»)) [Pvar «v20»; Pvar «v19»],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «Comb»)) [Pvar «v22»; Pvar «v21»],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «Abs»)) [Pvar «v24»; Pvar «v23»],Con (SOME (Short «None»)) [])])])])
                (Let (SOME «v49»)
                   (App Opapp
                      [App Opapp
                         [Var (Long «List» (Short «map»));
                          Fun «v50» (App Opapp [Var (Short «dest_cexp»); Var (Short «v50»)])]; Var (Short «v57»)])
                   (Mat (Var (Short «v49»))
                      [(Pcon (SOME (Short «[]»)) [],
                        Mat
                          (App Opapp [App Opapp [Var (Short «mapoption»); Var (Short «id»)]; Con (SOME (Short «[]»)) []])
                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Some»)) [Pvar «v29»],
                            If
                              (App Equality
                                 [Var (Short «v51»);
                                  App Opapp
                                    [Var (Short «app_type»);
                                     App Opapp [Var (Long «List» (Short «length»)); Var (Short «v29»)]]])
                              (Con (SOME (Short «Some»))
                                 [Con (SOME (Short «App»)) [Var (Short «v52»); Var (Short «v29»)]])
                              (Con (SOME (Short «None»)) []))]);
                       (Pcon (SOME (Short «::»)) [Pvar «v48»; Pvar «v47»],
                        Mat (Var (Short «v47»))
                          [(Pcon (SOME (Short «[]»)) [],
                            If
                              (App Equality
                                 [Con (SOME (Short «Const»)) [Var (Short «v52»); Var (Short «v51»)];
                                  Con (SOME (Short «Const»))
                                    [Lit (StrLit «Cexp_num»);
                                     Con (SOME (Short «Tyapp»))
                                       [Lit (StrLit «fun»);
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Short «Tyapp»))
                                                [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                              Con (SOME (Short «[]»)) []]]]]])
                              (Mat
                                 (App Opapp
                                    [Var (Short «dest_numeral_opt»);
                                     App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v57»)]])
                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                  (Pcon (SOME (Short «Some»)) [Pvar «v30»],
                                   Con (SOME (Short «Some»)) [Con (SOME (Short «Num»)) [Var (Short «v30»)]])])
                              (If
                                 (App Equality
                                    [Var (Short «v51»);
                                     Con (SOME (Short «Tyapp»))
                                       [Lit (StrLit «fun»);
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Short «Tyapp»)) [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Short «Tyapp»))
                                                [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                              Con (SOME (Short «[]»)) []]]]])
                                 (Mat (Var (Short «v48»))
                                    [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                     (Pcon (SOME (Short «Some»)) [Pvar «v31»],
                                      If
                                        (App Equality
                                           [Con (SOME (Short «Const»)) [Var (Short «v52»); Var (Short «v51»)];
                                            Con (SOME (Short «Const»))
                                              [Lit (StrLit «Cexp_fst»);
                                               Con (SOME (Short «Tyapp»))
                                                 [Lit (StrLit «fun»);
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Short «Tyapp»))
                                                       [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Short «Tyapp»))
                                                          [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                        Con (SOME (Short «[]»)) []]]]]])
                                        (Con (SOME (Short «Some»))
                                           [Con (SOME (Short «Uop»)) [Con (SOME (Short «Fst»)) []; Var (Short «v31»)]])
                                        (If
                                           (App Equality
                                              [Con (SOME (Short «Const»)) [Var (Short «v52»); Var (Short «v51»)];
                                               Con (SOME (Short «Const»))
                                                 [Lit (StrLit «Cexp_snd»);
                                                  Con (SOME (Short «Tyapp»))
                                                    [Lit (StrLit «fun»);
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Short «Tyapp»))
                                                          [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Short «Tyapp»))
                                                             [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                           Con (SOME (Short «[]»)) []]]]]])
                                           (Con (SOME (Short «Some»))
                                              [Con (SOME (Short «Uop»)) [Con (SOME (Short «Snd»)) []; Var (Short «v31»)]])
                                           (If
                                              (App Equality
                                                 [Con (SOME (Short «Const»)) [Var (Short «v52»); Var (Short «v51»)];
                                                  Con (SOME (Short «Const»))
                                                    [Lit (StrLit «Cexp_ispair»);
                                                     Con (SOME (Short «Tyapp»))
                                                       [Lit (StrLit «fun»);
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Short «Tyapp»))
                                                             [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Short «Tyapp»))
                                                                [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                              Con (SOME (Short «[]»)) []]]]]])
                                              (Con (SOME (Short «Some»))
                                                 [Con (SOME (Short «Uop»))
                                                    [Con (SOME (Short «Ispair»)) []; Var (Short «v31»)]])
                                              (Con (SOME (Short «Some»))
                                                 [Con (SOME (Short «App»))
                                                    [Var (Short «v52»);
                                                     Con (SOME (Short «::»))
                                                       [Var (Short «v31»); Con (SOME (Short «[]»)) []]]]))))])
                                 (Con (SOME (Short «None»)) [])));
                           (Pcon (SOME (Short «::»)) [Pvar «v46»; Pvar «v45»],
                            Mat (Var (Short «v46»))
                              [(Pcon (SOME (Short «None»)) [],
                                Mat
                                  (App Opapp
                                     [App Opapp [Var (Short «mapoption»); Var (Short «id»)];
                                      Con (SOME (Short «::»))
                                        [Var (Short «v48»);
                                         Con (SOME (Short «::»)) [Con (SOME (Short «None»)) []; Var (Short «v45»)]]])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v32»],
                                    If
                                      (App Equality
                                         [Var (Short «v51»);
                                          App Opapp
                                            [Var (Short «app_type»);
                                             App Opapp [Var (Long «List» (Short «length»)); Var (Short «v32»)]]])
                                      (Con (SOME (Short «Some»))
                                         [Con (SOME (Short «App»)) [Var (Short «v52»); Var (Short «v32»)]])
                                      (Con (SOME (Short «None»)) []))]);
                               (Pcon (SOME (Short «Some»)) [Pvar «v44»],
                                Mat (Var (Short «v45»))
                                  [(Pcon (SOME (Short «[]»)) [],
                                    Mat (Var (Short «v48»))
                                      [(Pcon (SOME (Short «None»)) [],
                                        Mat
                                          (App Opapp
                                             [App Opapp [Var (Short «mapoption»); Var (Short «id»)];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Short «None»)) [];
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Short «Some»)) [Var (Short «v44»)];
                                                    Con (SOME (Short «[]»)) []]]])
                                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                           (Pcon (SOME (Short «Some»)) [Pvar «v33»],
                                            If
                                              (App Equality
                                                 [Var (Short «v51»);
                                                  App Opapp
                                                    [Var (Short «app_type»);
                                                     App Opapp [Var (Long «List» (Short «length»)); Var (Short «v33»)]]])
                                              (Con (SOME (Short «Some»))
                                                 [Con (SOME (Short «App»)) [Var (Short «v52»); Var (Short «v33»)]])
                                              (Con (SOME (Short «None»)) []))]);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v34»],
                                        If
                                          (App Equality
                                             [Con (SOME (Short «Const»)) [Var (Short «v52»); Var (Short «v51»)];
                                              Con (SOME (Short «Const»))
                                                [Lit (StrLit «Cexp_pair»);
                                                 Con (SOME (Short «Tyapp»))
                                                   [Lit (StrLit «fun»);
                                                    Con (SOME (Short «::»))
                                                      [Con (SOME (Short «Tyapp»))
                                                         [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                       Con (SOME (Short «::»))
                                                         [Con (SOME (Short «Tyapp»))
                                                            [Lit (StrLit «fun»);
                                                             Con (SOME (Short «::»))
                                                               [Con (SOME (Short «Tyapp»))
                                                                  [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                                Con (SOME (Short «::»))
                                                                  [Con (SOME (Short «Tyapp»))
                                                                     [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                                   Con (SOME (Short «[]»)) []]]];
                                                          Con (SOME (Short «[]»)) []]]]]])
                                          (Con (SOME (Short «Some»))
                                             [Con (SOME (Short «Pair»)) [Var (Short «v34»); Var (Short «v44»)]])
                                          (If
                                             (App Equality
                                                [Con (SOME (Short «Const»)) [Var (Short «v52»); Var (Short «v51»)];
                                                 Con (SOME (Short «Const»))
                                                   [Lit (StrLit «Cexp_add»);
                                                    Con (SOME (Short «Tyapp»))
                                                      [Lit (StrLit «fun»);
                                                       Con (SOME (Short «::»))
                                                         [Con (SOME (Short «Tyapp»))
                                                            [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Short «Tyapp»))
                                                               [Lit (StrLit «fun»);
                                                                Con (SOME (Short «::»))
                                                                  [Con (SOME (Short «Tyapp»))
                                                                     [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                                   Con (SOME (Short «::»))
                                                                     [Con (SOME (Short «Tyapp»))
                                                                        [Lit (StrLit «cval»);
                                                                         Con (SOME (Short «[]»)) []];
                                                                      Con (SOME (Short «[]»)) []]]];
                                                             Con (SOME (Short «[]»)) []]]]]])
                                             (Con (SOME (Short «Some»))
                                                [Con (SOME (Short «Binop»))
                                                   [Con (SOME (Short «Add»)) []; Var (Short «v34»); Var (Short «v44»)]])
                                             (If
                                                (App Equality
                                                   [Con (SOME (Short «Const»)) [Var (Short «v52»); Var (Short «v51»)];
                                                    Con (SOME (Short «Const»))
                                                      [Lit (StrLit «Cexp_sub»);
                                                       Con (SOME (Short «Tyapp»))
                                                         [Lit (StrLit «fun»);
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Short «Tyapp»))
                                                               [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                             Con (SOME (Short «::»))
                                                               [Con (SOME (Short «Tyapp»))
                                                                  [Lit (StrLit «fun»);
                                                                   Con (SOME (Short «::»))
                                                                     [Con (SOME (Short «Tyapp»))
                                                                        [Lit (StrLit «cval»);
                                                                         Con (SOME (Short «[]»)) []];
                                                                      Con (SOME (Short «::»))
                                                                        [Con (SOME (Short «Tyapp»))
                                                                           [Lit (StrLit «cval»);
                                                                            Con (SOME (Short «[]»)) []];
                                                                         Con (SOME (Short «[]»)) []]]];
                                                                Con (SOME (Short «[]»)) []]]]]])
                                                (Con (SOME (Short «Some»))
                                                   [Con (SOME (Short «Binop»))
                                                      [Con (SOME (Short «Sub»)) []; Var (Short «v34»);
                                                       Var (Short «v44»)]])
                                                (If
                                                   (App Equality
                                                      [Con (SOME (Short «Const»)) [Var (Short «v52»); Var (Short «v51»)];
                                                       Con (SOME (Short «Const»))
                                                         [Lit (StrLit «Cexp_mul»);
                                                          Con (SOME (Short «Tyapp»))
                                                            [Lit (StrLit «fun»);
                                                             Con (SOME (Short «::»))
                                                               [Con (SOME (Short «Tyapp»))
                                                                  [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                                Con (SOME (Short «::»))
                                                                  [Con (SOME (Short «Tyapp»))
                                                                     [Lit (StrLit «fun»);
                                                                      Con (SOME (Short «::»))
                                                                        [Con (SOME (Short «Tyapp»))
                                                                           [Lit (StrLit «cval»);
                                                                            Con (SOME (Short «[]»)) []];
                                                                         Con (SOME (Short «::»))
                                                                           [Con (SOME (Short «Tyapp»))
                                                                              [Lit (StrLit «cval»);
                                                                               Con (SOME (Short «[]»)) []];
                                                                            Con (SOME (Short «[]»)) []]]];
                                                                   Con (SOME (Short «[]»)) []]]]]])
                                                   (Con (SOME (Short «Some»))
                                                      [Con (SOME (Short «Binop»))
                                                         [Con (SOME (Short «Mul»)) []; Var (Short «v34»);
                                                          Var (Short «v44»)]])
                                                   (If
                                                      (App Equality
                                                         [Con (SOME (Short «Const»))
                                                            [Var (Short «v52»); Var (Short «v51»)];
                                                          Con (SOME (Short «Const»))
                                                            [Lit (StrLit «Cexp_div»);
                                                             Con (SOME (Short «Tyapp»))
                                                               [Lit (StrLit «fun»);
                                                                Con (SOME (Short «::»))
                                                                  [Con (SOME (Short «Tyapp»))
                                                                     [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                                   Con (SOME (Short «::»))
                                                                     [Con (SOME (Short «Tyapp»))
                                                                        [Lit (StrLit «fun»);
                                                                         Con (SOME (Short «::»))
                                                                           [Con (SOME (Short «Tyapp»))
                                                                              [Lit (StrLit «cval»);
                                                                               Con (SOME (Short «[]»)) []];
                                                                            Con (SOME (Short «::»))
                                                                              [Con (SOME (Short «Tyapp»))
                                                                                 [Lit (StrLit «cval»);
                                                                                  Con (SOME (Short «[]»)) []];
                                                                               Con (SOME (Short «[]»)) []]]];
                                                                      Con (SOME (Short «[]»)) []]]]]])
                                                      (Con (SOME (Short «Some»))
                                                         [Con (SOME (Short «Binop»))
                                                            [Con (SOME (Short «Div_1»)) []; Var (Short «v34»);
                                                             Var (Short «v44»)]])
                                                      (If
                                                         (App Equality
                                                            [Con (SOME (Short «Const»))
                                                               [Var (Short «v52»); Var (Short «v51»)];
                                                             Con (SOME (Short «Const»))
                                                               [Lit (StrLit «Cexp_mod»);
                                                                Con (SOME (Short «Tyapp»))
                                                                  [Lit (StrLit «fun»);
                                                                   Con (SOME (Short «::»))
                                                                     [Con (SOME (Short «Tyapp»))
                                                                        [Lit (StrLit «cval»);
                                                                         Con (SOME (Short «[]»)) []];
                                                                      Con (SOME (Short «::»))
                                                                        [Con (SOME (Short «Tyapp»))
                                                                           [Lit (StrLit «fun»);
                                                                            Con (SOME (Short «::»))
                                                                              [Con (SOME (Short «Tyapp»))
                                                                                 [Lit (StrLit «cval»);
                                                                                  Con (SOME (Short «[]»)) []];
                                                                               Con (SOME (Short «::»))
                                                                                 [Con (SOME (Short «Tyapp»))
                                                                                    [Lit (StrLit «cval»);
                                                                                     Con (SOME (Short «[]»)) []];
                                                                                  Con (SOME (Short «[]»)) []]]];
                                                                         Con (SOME (Short «[]»)) []]]]]])
                                                         (Con (SOME (Short «Some»))
                                                            [Con (SOME (Short «Binop»))
                                                               [Con (SOME (Short «Mod»)) []; Var (Short «v34»);
                                                                Var (Short «v44»)]])
                                                         (If
                                                            (App Equality
                                                               [Con (SOME (Short «Const»))
                                                                  [Var (Short «v52»); Var (Short «v51»)];
                                                                Con (SOME (Short «Const»))
                                                                  [Lit (StrLit «Cexp_less»);
                                                                   Con (SOME (Short «Tyapp»))
                                                                     [Lit (StrLit «fun»);
                                                                      Con (SOME (Short «::»))
                                                                        [Con (SOME (Short «Tyapp»))
                                                                           [Lit (StrLit «cval»);
                                                                            Con (SOME (Short «[]»)) []];
                                                                         Con (SOME (Short «::»))
                                                                           [Con (SOME (Short «Tyapp»))
                                                                              [Lit (StrLit «fun»);
                                                                               Con (SOME (Short «::»))
                                                                                 [Con (SOME (Short «Tyapp»))
                                                                                    [Lit (StrLit «cval»);
                                                                                     Con (SOME (Short «[]»)) []];
                                                                                  Con (SOME (Short «::»))
                                                                                    [Con (SOME (Short «Tyapp»))
                                                                                       [Lit (StrLit «cval»);
                                                                                        Con (SOME (Short «[]»)) []];
                                                                                     Con (SOME (Short «[]»)) []]]];
                                                                            Con (SOME (Short «[]»)) []]]]]])
                                                            (Con (SOME (Short «Some»))
                                                               [Con (SOME (Short «Binop»))
                                                                  [Con (SOME (Short «Less_1»)) []; Var (Short «v34»);
                                                                   Var (Short «v44»)]])
                                                            (If
                                                               (App Equality
                                                                  [Con (SOME (Short «Const»))
                                                                     [Var (Short «v52»); Var (Short «v51»)];
                                                                   Con (SOME (Short «Const»))
                                                                     [Lit (StrLit «Cexp_eq»);
                                                                      Con (SOME (Short «Tyapp»))
                                                                        [Lit (StrLit «fun»);
                                                                         Con (SOME (Short «::»))
                                                                           [Con (SOME (Short «Tyapp»))
                                                                              [Lit (StrLit «cval»);
                                                                               Con (SOME (Short «[]»)) []];
                                                                            Con (SOME (Short «::»))
                                                                              [Con (SOME (Short «Tyapp»))
                                                                                 [Lit (StrLit «fun»);
                                                                                  Con (SOME (Short «::»))
                                                                                    [Con (SOME (Short «Tyapp»))
                                                                                       [Lit (StrLit «cval»);
                                                                                        Con (SOME (Short «[]»)) []];
                                                                                     Con (SOME (Short «::»))
                                                                                       [Con (SOME (Short «Tyapp»))
                                                                                          [Lit (StrLit «cval»);
                                                                                           Con (SOME (Short «[]»)) []];
                                                                                        Con (SOME (Short «[]»)) []]]];
                                                                               Con (SOME (Short «[]»)) []]]]]])
                                                               (Con (SOME (Short «Some»))
                                                                  [Con (SOME (Short «Binop»))
                                                                     [Con (SOME (Short «Eq»)) []; Var (Short «v34»);
                                                                      Var (Short «v44»)]])
                                                               (If
                                                                  (App Equality
                                                                     [Var (Short «v51»);
                                                                      Con (SOME (Short «Tyapp»))
                                                                        [Lit (StrLit «fun»);
                                                                         Con (SOME (Short «::»))
                                                                           [Con (SOME (Short «Tyapp»))
                                                                              [Lit (StrLit «cval»);
                                                                               Con (SOME (Short «[]»)) []];
                                                                            Con (SOME (Short «::»))
                                                                              [Con (SOME (Short «Tyapp»))
                                                                                 [Lit (StrLit «fun»);
                                                                                  Con (SOME (Short «::»))
                                                                                    [Con (SOME (Short «Tyapp»))
                                                                                       [Lit (StrLit «cval»);
                                                                                        Con (SOME (Short «[]»)) []];
                                                                                     Con (SOME (Short «::»))
                                                                                       [Con (SOME (Short «Tyapp»))
                                                                                          [Lit (StrLit «cval»);
                                                                                           Con (SOME (Short «[]»)) []];
                                                                                        Con (SOME (Short «[]»)) []]]];
                                                                               Con (SOME (Short «[]»)) []]]]])
                                                                  (Con (SOME (Short «Some»))
                                                                     [Con (SOME (Short «App»))
                                                                        [Var (Short «v52»);
                                                                         Con (SOME (Short «::»))
                                                                           [Var (Short «v34»);
                                                                            Con (SOME (Short «::»))
                                                                              [Var (Short «v44»);
                                                                               Con (SOME (Short «[]»)) []]]]])
                                                                  (Con (SOME (Short «None»)) []))))))))))]);
                                   (Pcon (SOME (Short «::»)) [Pvar «v43»; Pvar «v42»],
                                    Mat (Var (Short «v43»))
                                      [(Pcon (SOME (Short «None»)) [],
                                        Mat
                                          (App Opapp
                                             [App Opapp [Var (Short «mapoption»); Var (Short «id»)];
                                              Con (SOME (Short «::»))
                                                [Var (Short «v48»);
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Short «Some»)) [Var (Short «v44»)];
                                                    Con (SOME (Short «::»))
                                                      [Con (SOME (Short «None»)) []; Var (Short «v42»)]]]])
                                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                           (Pcon (SOME (Short «Some»)) [Pvar «v35»],
                                            If
                                              (App Equality
                                                 [Var (Short «v51»);
                                                  App Opapp
                                                    [Var (Short «app_type»);
                                                     App Opapp [Var (Long «List» (Short «length»)); Var (Short «v35»)]]])
                                              (Con (SOME (Short «Some»))
                                                 [Con (SOME (Short «App»)) [Var (Short «v52»); Var (Short «v35»)]])
                                              (Con (SOME (Short «None»)) []))]);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v41»],
                                        Mat (Var (Short «v42»))
                                          [(Pcon (SOME (Short «[]»)) [],
                                            Mat (Var (Short «v48»))
                                              [(Pcon (SOME (Short «None»)) [],
                                                Mat
                                                  (App Opapp
                                                     [App Opapp [Var (Short «mapoption»); Var (Short «id»)];
                                                      Con (SOME (Short «::»))
                                                        [Con (SOME (Short «None»)) [];
                                                         Con (SOME (Short «::»))
                                                           [Con (SOME (Short «Some»)) [Var (Short «v44»)];
                                                            Con (SOME (Short «::»))
                                                              [Con (SOME (Short «Some»)) [Var (Short «v41»)];
                                                               Con (SOME (Short «[]»)) []]]]])
                                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                   (Pcon (SOME (Short «Some»)) [Pvar «v36»],
                                                    If
                                                      (App Equality
                                                         [Var (Short «v51»);
                                                          App Opapp
                                                            [Var (Short «app_type»);
                                                             App Opapp
                                                               [Var (Long «List» (Short «length»)); Var (Short «v36»)]]])
                                                      (Con (SOME (Short «Some»))
                                                         [Con (SOME (Short «App»))
                                                            [Var (Short «v52»); Var (Short «v36»)]])
                                                      (Con (SOME (Short «None»)) []))]);
                                               (Pcon (SOME (Short «Some»)) [Pvar «v37»],
                                                If
                                                  (App Equality
                                                     [Con (SOME (Short «Const»)) [Var (Short «v52»); Var (Short «v51»)];
                                                      Con (SOME (Short «Const»))
                                                        [Lit (StrLit «Cexp_if»);
                                                         Con (SOME (Short «Tyapp»))
                                                           [Lit (StrLit «fun»);
                                                            Con (SOME (Short «::»))
                                                              [Con (SOME (Short «Tyapp»))
                                                                 [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                               Con (SOME (Short «::»))
                                                                 [Con (SOME (Short «Tyapp»))
                                                                    [Lit (StrLit «fun»);
                                                                     Con (SOME (Short «::»))
                                                                       [Con (SOME (Short «Tyapp»))
                                                                          [Lit (StrLit «cval»);
                                                                           Con (SOME (Short «[]»)) []];
                                                                        Con (SOME (Short «::»))
                                                                          [Con (SOME (Short «Tyapp»))
                                                                             [Lit (StrLit «fun»);
                                                                              Con (SOME (Short «::»))
                                                                                [Con (SOME (Short «Tyapp»))
                                                                                   [Lit (StrLit «cval»);
                                                                                    Con (SOME (Short «[]»)) []];
                                                                                 Con (SOME (Short «::»))
                                                                                   [Con (SOME (Short «Tyapp»))
                                                                                      [Lit (StrLit «cval»);
                                                                                       Con (SOME (Short «[]»)) []];
                                                                                    Con (SOME (Short «[]»)) []]]];
                                                                           Con (SOME (Short «[]»)) []]]];
                                                                  Con (SOME (Short «[]»)) []]]]]])
                                                  (Con (SOME (Short «Some»))
                                                     [Con (SOME (Short «If»))
                                                        [Var (Short «v37»); Var (Short «v44»); Var (Short «v41»)]])
                                                  (If
                                                     (App Equality
                                                        [Var (Short «v51»);
                                                         Con (SOME (Short «Tyapp»))
                                                           [Lit (StrLit «fun»);
                                                            Con (SOME (Short «::»))
                                                              [Con (SOME (Short «Tyapp»))
                                                                 [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                                               Con (SOME (Short «::»))
                                                                 [Con (SOME (Short «Tyapp»))
                                                                    [Lit (StrLit «fun»);
                                                                     Con (SOME (Short «::»))
                                                                       [Con (SOME (Short «Tyapp»))
                                                                          [Lit (StrLit «cval»);
                                                                           Con (SOME (Short «[]»)) []];
                                                                        Con (SOME (Short «::»))
                                                                          [Con (SOME (Short «Tyapp»))
                                                                             [Lit (StrLit «fun»);
                                                                              Con (SOME (Short «::»))
                                                                                [Con (SOME (Short «Tyapp»))
                                                                                   [Lit (StrLit «cval»);
                                                                                    Con (SOME (Short «[]»)) []];
                                                                                 Con (SOME (Short «::»))
                                                                                   [Con (SOME (Short «Tyapp»))
                                                                                      [Lit (StrLit «cval»);
                                                                                       Con (SOME (Short «[]»)) []];
                                                                                    Con (SOME (Short «[]»)) []]]];
                                                                           Con (SOME (Short «[]»)) []]]];
                                                                  Con (SOME (Short «[]»)) []]]]])
                                                     (Con (SOME (Short «Some»))
                                                        [Con (SOME (Short «App»))
                                                           [Var (Short «v52»);
                                                            Con (SOME (Short «::»))
                                                              [Var (Short «v37»);
                                                               Con (SOME (Short «::»))
                                                                 [Var (Short «v44»);
                                                                  Con (SOME (Short «::»))
                                                                    [Var (Short «v41»); Con (SOME (Short «[]»)) []]]]]])
                                                     (Con (SOME (Short «None»)) [])))]);
                                           (Pcon (SOME (Short «::»)) [Pvar «v40»; Pvar «v39»],
                                            Mat
                                              (App Opapp
                                                 [App Opapp [Var (Short «mapoption»); Var (Short «id»)];
                                                  Con (SOME (Short «::»))
                                                    [Var (Short «v48»);
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Short «Some»)) [Var (Short «v44»)];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Short «Some»)) [Var (Short «v41»)];
                                                           Con (SOME (Short «::»))
                                                             [Var (Short «v40»); Var (Short «v39»)]]]]])
                                              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                               (Pcon (SOME (Short «Some»)) [Pvar «v38»],
                                                If
                                                  (App Equality
                                                     [Var (Short «v51»);
                                                      App Opapp
                                                        [Var (Short «app_type»);
                                                         App Opapp
                                                           [Var (Long «List» (Short «length»)); Var (Short «v38»)]]])
                                                  (Con (SOME (Short «Some»))
                                                     [Con (SOME (Short «App»)) [Var (Short «v52»); Var (Short «v38»)]])
                                                  (Con (SOME (Short «None»)) []))])])])])])])])));
             (Pcon (SOME (Short «Comb»)) [Pvar «v54»; Pvar «v53»],Con (SOME (Short «None»)) []);
             (Pcon (SOME (Short «Abs»)) [Pvar «v56»; Pvar «v55»],Con (SOME (Short «None»)) [])])])] «dest_cexp» -/
def dest_cexp_v : v :=
  Recclosure
    (merge_env candle_kernelProg_env_13
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    [(implode (lit "dest_cexp"), implode (lit "v59"),
        Mat
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "list_dest_comb"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []],
              Ident («namespace».Short (implode (lit "v59")))])
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
              Mat (Ident («namespace».Short (implode (lit "v58"))))
                [(Pcon (some («namespace».Short (implode (lit "Var"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Mat (Ident («namespace».Short (implode (lit "v57"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          If
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v3"))),
                                Con (some («namespace».Short (implode (lit "Tyapp"))))
                                  [Lit (StrLit (implode (lit "cval"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con (some («namespace».Short (implode (lit "Var_1"))))
                                  [Ident («namespace».Short (implode (lit "v4")))]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "None")))) [])]),
                  (Pcon (some («namespace».Short (implode (lit "Const"))))
                      [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                    If
                      (App Equality
                        [Con (some («namespace».Short (implode (lit "Const"))))
                            [Ident («namespace».Short (implode (lit "v52"))),
                              Ident («namespace».Short (implode (lit "v51")))],
                          Con (some («namespace».Short (implode (lit "Const"))))
                            [Lit (StrLit (implode (lit "LET"))),
                              Con (some («namespace».Short (implode (lit "Tyapp"))))
                                [Lit (StrLit (implode (lit "fun"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                        [Lit (StrLit (implode (lit "fun"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                [Lit (StrLit (implode (lit "cval"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                    [Lit (StrLit (implode (lit "cval"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                            [Lit (StrLit (implode (lit "fun"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                    [Lit (StrLit (implode (lit "cval"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                        [Lit (StrLit (implode (lit "cval"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
                      (Mat (Ident («namespace».Short (implode (lit "v57"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                            Mat (Ident («namespace».Short (implode (lit "v28"))))
                              [(Pcon (some («namespace».Short (implode (lit "Var"))))
                                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Const"))))
                                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Comb"))))
                                    [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Abs"))))
                                    [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                  Mat (Ident («namespace».Short (implode (lit "v26"))))
                                    [(Pcon (some («namespace».Short (implode (lit "Var"))))
                                          [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                        Mat (Ident («namespace».Short (implode (lit "v27"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                              Mat (Ident («namespace».Short (implode (lit "v15"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                    If
                                                      (App Equality
                                                        [Ident («namespace».Short (implode (lit "v17"))),
                                                          Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                            [Lit (StrLit (implode (lit "cval"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                      (Mat
                                                        (App Opapp
                                                          [Ident («namespace».Short (implode (lit "dest_cexp"))),
                                                            Ident («namespace».Short (implode (lit "v16")))])
                                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                              [Pvar (implode (lit "v12"))],
                                                            Mat
                                                              (App Opapp
                                                                [Ident («namespace».Short (implode (lit "dest_cexp"))),
                                                                  Ident («namespace».Short (implode (lit "v25")))])
                                                              [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "None"))))
                                                                    []),
                                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                    [Pvar (implode (lit "v11"))],
                                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Con
                                                                        (some («namespace».Short (implode (lit "Let"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v18"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v12"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v11")))]])])])
                                                      (Con (some («namespace».Short (implode (lit "None")))) [])),
                                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                                      [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                                    Con (some («namespace».Short (implode (lit "None")))) [])])]),
                                      (Pcon (some («namespace».Short (implode (lit "Const"))))
                                          [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Comb"))))
                                          [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Abs"))))
                                          [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])])])])
                      (Let (some (implode (lit "v49")))
                        (App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Fun (implode (lit "v50"))
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "dest_cexp"))),
                                      Ident («namespace».Short (implode (lit "v50")))])],
                            Ident («namespace».Short (implode (lit "v57")))])
                        (Mat (Ident («namespace».Short (implode (lit "v49"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Mat
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "mapoption"))),
                                        Ident («namespace».Short (implode (lit "id")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v29"))],
                                    If
                                      (App Equality
                                        [Ident («namespace».Short (implode (lit "v51"))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "app_type"))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "length")))),
                                                  Ident («namespace».Short (implode (lit "v29")))]]])
                                      (Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con (some («namespace».Short (implode (lit "App"))))
                                            [Ident («namespace».Short (implode (lit "v52"))),
                                              Ident («namespace».Short (implode (lit "v29")))]])
                                      (Con (some («namespace».Short (implode (lit "None")))) []))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                              Mat (Ident («namespace».Short (implode (lit "v47"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    If
                                      (App Equality
                                        [Con (some («namespace».Short (implode (lit "Const"))))
                                            [Ident («namespace».Short (implode (lit "v52"))),
                                              Ident («namespace».Short (implode (lit "v51")))],
                                          Con (some («namespace».Short (implode (lit "Const"))))
                                            [Lit (StrLit (implode (lit "Cexp_num"))),
                                              Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                [Lit (StrLit (implode (lit "fun"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                        [Lit (StrLit (implode (lit "num"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                            [Lit (StrLit (implode (lit "cval"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
                                      (Mat
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "dest_numeral_opt"))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "hd")))),
                                                Ident («namespace».Short (implode (lit "v57")))]])
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v30"))],
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [Con (some («namespace».Short (implode (lit "Num"))))
                                                  [Ident («namespace».Short (implode (lit "v30")))]])])
                                      (If
                                        (App Equality
                                          [Ident («namespace».Short (implode (lit "v51"))),
                                            Con (some («namespace».Short (implode (lit "Tyapp"))))
                                              [Lit (StrLit (implode (lit "fun"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                      [Lit (StrLit (implode (lit "cval"))),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                          [Lit (StrLit (implode (lit "cval"))),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                        (Mat (Ident («namespace».Short (implode (lit "v48"))))
                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                [Pvar (implode (lit "v31"))],
                                              If
                                                (App Equality
                                                  [Con (some («namespace».Short (implode (lit "Const"))))
                                                      [Ident («namespace».Short (implode (lit "v52"))),
                                                        Ident («namespace».Short (implode (lit "v51")))],
                                                    Con (some («namespace».Short (implode (lit "Const"))))
                                                      [Lit (StrLit (implode (lit "Cexp_fst"))),
                                                        Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                          [Lit (StrLit (implode (lit "fun"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                                  [Lit (StrLit (implode (lit "cval"))),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some («namespace».Short (implode (lit "Tyapp"))))
                                                                      [Lit (StrLit (implode (lit "cval"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]]])
                                                (Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con (some («namespace».Short (implode (lit "Uop"))))
                                                      [Con (some («namespace».Short (implode (lit "Fst")))) [],
                                                        Ident («namespace».Short (implode (lit "v31")))]])
                                                (If
                                                  (App Equality
                                                    [Con (some («namespace».Short (implode (lit "Const"))))
                                                        [Ident («namespace».Short (implode (lit "v52"))),
                                                          Ident («namespace».Short (implode (lit "v51")))],
                                                      Con (some («namespace».Short (implode (lit "Const"))))
                                                        [Lit (StrLit (implode (lit "Cexp_snd"))),
                                                          Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                            [Lit (StrLit (implode (lit "fun"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                                    [Lit (StrLit (implode (lit "cval"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Tyapp"))))
                                                                        [Lit (StrLit (implode (lit "cval"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]])
                                                  (Con (some («namespace».Short (implode (lit "Some"))))
                                                    [Con (some («namespace».Short (implode (lit "Uop"))))
                                                        [Con (some («namespace».Short (implode (lit "Snd")))) [],
                                                          Ident («namespace».Short (implode (lit "v31")))]])
                                                  (If
                                                    (App Equality
                                                      [Con (some («namespace».Short (implode (lit "Const"))))
                                                          [Ident («namespace».Short (implode (lit "v52"))),
                                                            Ident («namespace».Short (implode (lit "v51")))],
                                                        Con (some («namespace».Short (implode (lit "Const"))))
                                                          [Lit (StrLit (implode (lit "Cexp_ispair"))),
                                                            Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                              [Lit (StrLit (implode (lit "fun"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some («namespace».Short (implode (lit "Tyapp"))))
                                                                      [Lit (StrLit (implode (lit "cval"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Tyapp"))))
                                                                          [Lit (StrLit (implode (lit "cval"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]]]])
                                                    (Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con (some («namespace».Short (implode (lit "Uop"))))
                                                          [Con (some («namespace».Short (implode (lit "Ispair")))) [],
                                                            Ident («namespace».Short (implode (lit "v31")))]])
                                                    (Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con (some («namespace».Short (implode (lit "App"))))
                                                          [Ident («namespace».Short (implode (lit "v52"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v31"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]))))])
                                        (Con (some («namespace».Short (implode (lit "None")))) []))),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                                    Mat (Ident («namespace».Short (implode (lit "v46"))))
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Mat
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "mapoption"))),
                                                    Ident («namespace».Short (implode (lit "id")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v48"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con (some («namespace».Short (implode (lit "None")))) [],
                                                        Ident («namespace».Short (implode (lit "v45")))]]])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) []),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v32"))],
                                                If
                                                  (App Equality
                                                    [Ident («namespace».Short (implode (lit "v51"))),
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "app_type"))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "length")))),
                                                              Ident («namespace».Short (implode (lit "v32")))]]])
                                                  (Con (some («namespace».Short (implode (lit "Some"))))
                                                    [Con (some («namespace».Short (implode (lit "App"))))
                                                        [Ident («namespace».Short (implode (lit "v52"))),
                                                          Ident («namespace».Short (implode (lit "v32")))]])
                                                  (Con (some («namespace».Short (implode (lit "None")))) []))]),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v44"))],
                                          Mat (Ident («namespace».Short (implode (lit "v45"))))
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                Mat (Ident («namespace».Short (implode (lit "v48"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Mat
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "mapoption"))),
                                                                Ident («namespace».Short (implode (lit "id")))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con (some («namespace».Short (implode (lit "None")))) [],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                                                      [Ident («namespace».Short (implode (lit "v44")))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]])
                                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                              [Pvar (implode (lit "v33"))],
                                                            If
                                                              (App Equality
                                                                [Ident («namespace».Short (implode (lit "v51"))),
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "app_type"))),
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "length")))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v33")))]]])
                                                              (Con (some («namespace».Short (implode (lit "Some"))))
                                                                [Con (some («namespace».Short (implode (lit "App"))))
                                                                    [Ident («namespace».Short (implode (lit "v52"))),
                                                                      Ident («namespace».Short (implode (lit "v33")))]])
                                                              (Con (some («namespace».Short (implode (lit "None"))))
                                                                []))]),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v34"))],
                                                      If
                                                        (App Equality
                                                          [Con (some («namespace».Short (implode (lit "Const"))))
                                                              [Ident («namespace».Short (implode (lit "v52"))),
                                                                Ident («namespace».Short (implode (lit "v51")))],
                                                            Con (some («namespace».Short (implode (lit "Const"))))
                                                              [Lit (StrLit (implode (lit "Cexp_pair"))),
                                                                Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                                  [Lit (StrLit (implode (lit "fun"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Tyapp"))))
                                                                          [Lit (StrLit (implode (lit "cval"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Tyapp"))))
                                                                              [Lit (StrLit (implode (lit "fun"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Tyapp"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode (lit "cval"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Tyapp"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode (lit "cval"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "[]"))))
                                                                                              []],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]])
                                                        (Con (some («namespace».Short (implode (lit "Some"))))
                                                          [Con (some («namespace».Short (implode (lit "Pair"))))
                                                              [Ident («namespace».Short (implode (lit "v34"))),
                                                                Ident («namespace».Short (implode (lit "v44")))]])
                                                        (If
                                                          (App Equality
                                                            [Con (some («namespace».Short (implode (lit "Const"))))
                                                                [Ident («namespace».Short (implode (lit "v52"))),
                                                                  Ident («namespace».Short (implode (lit "v51")))],
                                                              Con (some («namespace».Short (implode (lit "Const"))))
                                                                [Lit (StrLit (implode (lit "Cexp_add"))),
                                                                  Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                                    [Lit (StrLit (implode (lit "fun"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Tyapp"))))
                                                                            [Lit (StrLit (implode (lit "cval"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Tyapp"))))
                                                                                [Lit (StrLit (implode (lit "fun"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Tyapp"))))
                                                                                        [Lit
                                                                                            (StrLit
                                                                                              (implode (lit "cval"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Tyapp"))))
                                                                                            [Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "cval"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []]]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]]]])
                                                          (Con (some («namespace».Short (implode (lit "Some"))))
                                                            [Con (some («namespace».Short (implode (lit "Binop"))))
                                                                [Con (some («namespace».Short (implode (lit "Add"))))
                                                                    [],
                                                                  Ident («namespace».Short (implode (lit "v34"))),
                                                                  Ident («namespace».Short (implode (lit "v44")))]])
                                                          (If
                                                            (App Equality
                                                              [Con (some («namespace».Short (implode (lit "Const"))))
                                                                  [Ident («namespace».Short (implode (lit "v52"))),
                                                                    Ident («namespace».Short (implode (lit "v51")))],
                                                                Con (some («namespace».Short (implode (lit "Const"))))
                                                                  [Lit (StrLit (implode (lit "Cexp_sub"))),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "Tyapp"))))
                                                                      [Lit (StrLit (implode (lit "fun"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Tyapp"))))
                                                                              [Lit (StrLit (implode (lit "cval"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Tyapp"))))
                                                                                  [Lit (StrLit (implode (lit "fun"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Tyapp"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode (lit "cval"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "[]"))))
                                                                                              []],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Tyapp"))))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit "cval"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "[]"))))
                                                                                                  []],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]]]]])
                                                            (Con (some («namespace».Short (implode (lit "Some"))))
                                                              [Con (some («namespace».Short (implode (lit "Binop"))))
                                                                  [Con (some («namespace».Short (implode (lit "Sub"))))
                                                                      [],
                                                                    Ident («namespace».Short (implode (lit "v34"))),
                                                                    Ident («namespace».Short (implode (lit "v44")))]])
                                                            (If
                                                              (App Equality
                                                                [Con (some («namespace».Short (implode (lit "Const"))))
                                                                    [Ident («namespace».Short (implode (lit "v52"))),
                                                                      Ident («namespace».Short (implode (lit "v51")))],
                                                                  Con (some («namespace».Short (implode (lit "Const"))))
                                                                    [Lit (StrLit (implode (lit "Cexp_mul"))),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Tyapp"))))
                                                                        [Lit (StrLit (implode (lit "fun"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Tyapp"))))
                                                                                [Lit (StrLit (implode (lit "cval"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Tyapp"))))
                                                                                    [Lit (StrLit (implode (lit "fun"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Tyapp"))))
                                                                                            [Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "cval"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Tyapp"))))
                                                                                                [Lit
                                                                                                    (StrLit
                                                                                                      (implode
                                                                                                        (lit "cval"))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "[]"))))
                                                                                                    []],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []]]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]]]])
                                                              (Con (some («namespace».Short (implode (lit "Some"))))
                                                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                                                    [Con
                                                                        (some («namespace».Short (implode (lit "Mul"))))
                                                                        [],
                                                                      Ident («namespace».Short (implode (lit "v34"))),
                                                                      Ident («namespace».Short (implode (lit "v44")))]])
                                                              (If
                                                                (App Equality
                                                                  [Con
                                                                      (some («namespace».Short (implode (lit "Const"))))
                                                                      [Ident («namespace».Short (implode (lit "v52"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v51")))],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "Const"))))
                                                                      [Lit (StrLit (implode (lit "Cexp_div"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Tyapp"))))
                                                                          [Lit (StrLit (implode (lit "fun"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Tyapp"))))
                                                                                  [Lit (StrLit (implode (lit "cval"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Tyapp"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode (lit "fun"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Tyapp"))))
                                                                                              [Lit
                                                                                                  (StrLit
                                                                                                    (implode
                                                                                                      (lit "cval"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "[]"))))
                                                                                                  []],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Tyapp"))))
                                                                                                  [Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "cval"))),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "[]"))))
                                                                                                  []]]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]]]])
                                                                (Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Con
                                                                      (some («namespace».Short (implode (lit "Binop"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Div_1"))))
                                                                          [],
                                                                        Ident («namespace».Short (implode (lit "v34"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v44")))]])
                                                                (If
                                                                  (App Equality
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Const"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v52"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v51")))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Const"))))
                                                                        [Lit (StrLit (implode (lit "Cexp_mod"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Tyapp"))))
                                                                            [Lit (StrLit (implode (lit "fun"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Tyapp"))))
                                                                                    [Lit
                                                                                        (StrLit (implode (lit "cval"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Tyapp"))))
                                                                                        [Lit
                                                                                            (StrLit
                                                                                              (implode (lit "fun"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Tyapp"))))
                                                                                                [Lit
                                                                                                    (StrLit
                                                                                                      (implode
                                                                                                        (lit "cval"))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "[]"))))
                                                                                                    []],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Tyapp"))))
                                                                                                    [Lit
                                                                                                        (StrLit
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "cval"))),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "[]"))))
                                                                                                        []],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "[]"))))
                                                                                                    []]]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]]])
                                                                  (Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Binop"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "Mod"))))
                                                                            [],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v34"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v44")))]])
                                                                  (If
                                                                    (App Equality
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Const"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v52"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v51")))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Const"))))
                                                                          [Lit (StrLit (implode (lit "Cexp_less"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Tyapp"))))
                                                                              [Lit (StrLit (implode (lit "fun"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Tyapp"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode (lit "cval"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Tyapp"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode (lit "fun"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Tyapp"))))
                                                                                                  [Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "cval"))),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Tyapp"))))
                                                                                                      [Lit
                                                                                                          (StrLit
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "cval"))),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "[]"))))
                                                                                                          []],
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []]]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]])
                                                                    (Con
                                                                      (some («namespace».Short (implode (lit "Some"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Binop"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Less_1"))))
                                                                              [],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v34"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v44")))]])
                                                                    (If
                                                                      (App Equality
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Const"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v52"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v51")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Const"))))
                                                                            [Lit (StrLit (implode (lit "Cexp_eq"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Tyapp"))))
                                                                                [Lit (StrLit (implode (lit "fun"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Tyapp"))))
                                                                                        [Lit
                                                                                            (StrLit
                                                                                              (implode (lit "cval"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Tyapp"))))
                                                                                            [Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit "fun"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Tyapp"))))
                                                                                                    [Lit
                                                                                                        (StrLit
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "cval"))),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "[]"))))
                                                                                                        []],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Tyapp"))))
                                                                                                        [Lit
                                                                                                            (StrLit
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "cval"))),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "[]"))))
                                                                                                            []],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "[]"))))
                                                                                                        []]]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []]]]]])
                                                                      (Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Some"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Binop"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Eq"))))
                                                                                [],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v34"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v44")))]])
                                                                      (If
                                                                        (App Equality
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v51"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Tyapp"))))
                                                                              [Lit (StrLit (implode (lit "fun"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Tyapp"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode (lit "cval"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Tyapp"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode (lit "fun"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Tyapp"))))
                                                                                                  [Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "cval"))),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Tyapp"))))
                                                                                                      [Lit
                                                                                                          (StrLit
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "cval"))),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "[]"))))
                                                                                                          []],
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []]]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]])
                                                                        (Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Some"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "App"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v52"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v34"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v44"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]])
                                                                        (Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "None"))))
                                                                          []))))))))))]),
                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                  [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                                                Mat (Ident («namespace».Short (implode (lit "v43"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Mat
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "mapoption"))),
                                                                Ident («namespace».Short (implode (lit "id")))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v48"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                                                      [Ident («namespace».Short (implode (lit "v44")))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "None"))))
                                                                          [],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v42")))]]]])
                                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                              [Pvar (implode (lit "v35"))],
                                                            If
                                                              (App Equality
                                                                [Ident («namespace».Short (implode (lit "v51"))),
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "app_type"))),
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "length")))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v35")))]]])
                                                              (Con (some («namespace».Short (implode (lit "Some"))))
                                                                [Con (some («namespace».Short (implode (lit "App"))))
                                                                    [Ident («namespace».Short (implode (lit "v52"))),
                                                                      Ident («namespace».Short (implode (lit "v35")))]])
                                                              (Con (some («namespace».Short (implode (lit "None"))))
                                                                []))]),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v41"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v42"))))
                                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                            Mat (Ident («namespace».Short (implode (lit "v48"))))
                                                              [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                    [],
                                                                  Mat
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "mapoption"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "id")))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "None"))))
                                                                              [],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Some"))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v44")))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Some"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v41")))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]]])
                                                                    [(Pcon
                                                                          (some
                                                                            («namespace».Short (implode (lit "None"))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "None"))))
                                                                          []),
                                                                      (Pcon
                                                                          (some
                                                                            («namespace».Short (implode (lit "Some"))))
                                                                          [Pvar (implode (lit "v36"))],
                                                                        If
                                                                          (App Equality
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v51"))),
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "app_type"))),
                                                                                  App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "List"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "length")))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v36")))]]])
                                                                          (Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Some"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "App"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v52"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v36")))]])
                                                                          (Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "None"))))
                                                                            []))]),
                                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                    [Pvar (implode (lit "v37"))],
                                                                  If
                                                                    (App Equality
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Const"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v52"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v51")))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Const"))))
                                                                          [Lit (StrLit (implode (lit "Cexp_if"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Tyapp"))))
                                                                              [Lit (StrLit (implode (lit "fun"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Tyapp"))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode (lit "cval"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Tyapp"))))
                                                                                          [Lit
                                                                                              (StrLit
                                                                                                (implode (lit "fun"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Tyapp"))))
                                                                                                  [Lit
                                                                                                      (StrLit
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "cval"))),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Tyapp"))))
                                                                                                      [Lit
                                                                                                          (StrLit
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "fun"))),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Tyapp"))))
                                                                                                              [Lit
                                                                                                                  (StrLit
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "cval"))),
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "[]"))))
                                                                                                                  []],
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "::"))))
                                                                                                              [Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Tyapp"))))
                                                                                                                  [Lit
                                                                                                                      (StrLit
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "cval"))),
                                                                                                                    Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "[]"))))
                                                                                                                      []],
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "[]"))))
                                                                                                                  []]]],
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "[]"))))
                                                                                                      []]]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]])
                                                                    (Con
                                                                      (some («namespace».Short (implode (lit "Some"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "If"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v37"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v44"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v41")))]])
                                                                    (If
                                                                      (App Equality
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v51"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Tyapp"))))
                                                                            [Lit (StrLit (implode (lit "fun"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Tyapp"))))
                                                                                    [Lit
                                                                                        (StrLit (implode (lit "cval"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Tyapp"))))
                                                                                        [Lit
                                                                                            (StrLit
                                                                                              (implode (lit "fun"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Tyapp"))))
                                                                                                [Lit
                                                                                                    (StrLit
                                                                                                      (implode
                                                                                                        (lit "cval"))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "[]"))))
                                                                                                    []],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Tyapp"))))
                                                                                                    [Lit
                                                                                                        (StrLit
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "fun"))),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Tyapp"))))
                                                                                                            [Lit
                                                                                                                (StrLit
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "cval"))),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "[]"))))
                                                                                                                []],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Tyapp"))))
                                                                                                                [Lit
                                                                                                                    (StrLit
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "cval"))),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "[]"))))
                                                                                                                    []],
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "[]"))))
                                                                                                                []]]],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "[]"))))
                                                                                                    []]]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]]]])
                                                                      (Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Some"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "App"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v52"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v37"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v44"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v41"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []]]]]])
                                                                      (Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "None"))))
                                                                        [])))]),
                                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                                              [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                                            Mat
                                                              (App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "mapoption"))),
                                                                      Ident («namespace».Short (implode (lit "id")))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Ident («namespace».Short (implode (lit "v48"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Some"))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v44")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Some"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v41")))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v40"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v39")))]]]]])
                                                              [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "None"))))
                                                                    []),
                                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                    [Pvar (implode (lit "v38"))],
                                                                  If
                                                                    (App Equality
                                                                      [Ident («namespace».Short (implode (lit "v51"))),
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "app_type"))),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "List"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "length")))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v38")))]]])
                                                                    (Con
                                                                      (some («namespace».Short (implode (lit "Some"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "App"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v52"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v38")))]])
                                                                    (Con
                                                                      (some («namespace».Short (implode (lit "None"))))
                                                                      []))])])])])])])]))),
                  (Pcon (some («namespace».Short (implode (lit "Comb"))))
                      [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Short (implode (lit "Abs"))))
                      [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                    Con (some («namespace».Short (implode (lit "None")))) [])])])]
    (implode (lit "dest_cexp"))

/- HOL4: candle_kernelProg_env_14 = write «dest_cexp» dest_cexp_v candle_kernelProg_env_13 -/
def candle_kernelProg_env_14 : sem_env v :=
  write (implode (lit "dest_cexp")) dest_cexp_v candle_kernelProg_env_13

/- HOL4: option_v =
  Closure
    (merge_env candle_kernelProg_env_14
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v2»
    (Fun «v3»
       (Mat (App Opapp [Var (Short «v2»); Var (Short «v3»)])
          [(Pcon (SOME (Short «None»)) (MAP Pvar []),Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «error»)]));
           (Pcon (SOME (Short «Some»)) (MAP Pvar [«v1»]),Var (Short «v1»))])) -/
def option_v : v :=
  Closure
    (merge_env candle_kernelProg_env_14
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Mat (App Opapp [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v3")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) (MAP Pvar []),
            Raise (Con (some («namespace».Short (implode (lit "Failure")))) [Lit (StrLit (implode (lit "error")))])),
          (Pcon (some («namespace».Short (implode (lit "Some")))) (MAP Pvar [implode (lit "v1")]),
            Ident («namespace».Short (implode (lit "v1"))))]))

/- HOL4: candle_kernelProg_env_15 = write «option» option_v candle_kernelProg_env_14 -/
def candle_kernelProg_env_15 : sem_env v := write (implode (lit "option")) option_v candle_kernelProg_env_14

/- HOL4: check_v =
  Closure
    (merge_env candle_kernelProg_env_15
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v1» (If (Var (Short «v1»)) (Con NONE []) (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «error»)]))) -/
def check_v : v :=
  Closure
    (merge_env candle_kernelProg_env_15
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v1"))
    (If (Ident («namespace».Short (implode (lit "v1")))) (Con none [])
      (Raise (Con (some («namespace».Short (implode (lit "Failure")))) [Lit (StrLit (implode (lit "error")))])))

/- HOL4: candle_kernelProg_env_16 = write «check» check_v candle_kernelProg_env_15 -/
def candle_kernelProg_env_16 : sem_env v := write (implode (lit "check")) check_v candle_kernelProg_env_15

/- HOL4: safemod_v =
  Closure
    (merge_env candle_kernelProg_env_16
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v1»
    (Fun «v2»
       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Var (Short «v1»))
          (App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Var (Short «v2»)]))) -/
def safemod_v : v :=
  Closure
    (merge_env candle_kernelProg_env_16
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
        (Ident («namespace».Short (implode (lit "v1"))))
        (App (Arith (ast.Mod RoundDown) IntT)
          [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))])))

/- HOL4: candle_kernelProg_env_17 = write «safemod» safemod_v candle_kernelProg_env_16 -/
def candle_kernelProg_env_17 : sem_env v := write (implode (lit "safemod")) safemod_v candle_kernelProg_env_16

/- HOL4: safediv_v =
  Closure
    (merge_env candle_kernelProg_env_17
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v1»
    (Fun «v2»
       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Lit (IntLit 0))
          (App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Var (Short «v2»)]))) -/
def safediv_v : v :=
  Closure
    (merge_env candle_kernelProg_env_17
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
        (Lit (IntLit (int_of_num 0)))
        (App (Arith (ast.Div RoundDown) IntT)
          [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))])))

/- HOL4: candle_kernelProg_env_18 = write «safediv» safediv_v candle_kernelProg_env_17 -/
def candle_kernelProg_env_18 : sem_env v := write (implode (lit "safediv")) safediv_v candle_kernelProg_env_17

/- HOL4: num2bit_v =
  Recclosure
    (merge_env candle_kernelProg_env_18
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    [(«num2bit»,«v1»,
      If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
        (Con (SOME (Short «Const»))
           [Lit (StrLit «_0»); Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []]])
        (Con (SOME (Short «Comb»))
           [If
              (App (Test Equal IntT)
                 [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 2)]; Lit (IntLit 0)])
              (Con (SOME (Short «Const»))
                 [Lit (StrLit «BIT0»);
                  Con (SOME (Short «Tyapp»))
                    [Lit (StrLit «fun»);
                     Con (SOME (Short «::»))
                       [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                        Con (SOME (Short «::»))
                          [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                           Con (SOME (Short «[]»)) []]]]])
              (Con (SOME (Short «Const»))
                 [Lit (StrLit «BIT1»);
                  Con (SOME (Short «Tyapp»))
                    [Lit (StrLit «fun»);
                     Con (SOME (Short «::»))
                       [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                        Con (SOME (Short «::»))
                          [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                           Con (SOME (Short «[]»)) []]]]]);
            App Opapp [Var (Short «num2bit»); App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 2)]]]))]
    «num2bit» -/
def num2bit_v : v :=
  Recclosure
    (merge_env candle_kernelProg_env_18
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    [(implode (lit "num2bit"), implode (lit "v1"),
        If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
          (Con (some («namespace».Short (implode (lit "Const"))))
            [Lit (StrLit (implode (lit "_0"))),
              Con (some («namespace».Short (implode (lit "Tyapp"))))
                [Lit (StrLit (implode (lit "num"))), Con (some («namespace».Short (implode (lit "[]")))) []]])
          (Con (some («namespace».Short (implode (lit "Comb"))))
            [If
                (App (Test ast.Equal IntT)
                  [App (Arith (ast.Mod RoundDown) IntT)
                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))],
                    Lit (IntLit (int_of_num 0))])
                (Con (some («namespace».Short (implode (lit "Const"))))
                  [Lit (StrLit (implode (lit "BIT0"))),
                    Con (some («namespace».Short (implode (lit "Tyapp"))))
                      [Lit (StrLit (implode (lit "fun"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Tyapp"))))
                              [Lit (StrLit (implode (lit "num"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                  [Lit (StrLit (implode (lit "num"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                (Con (some («namespace».Short (implode (lit "Const"))))
                  [Lit (StrLit (implode (lit "BIT1"))),
                    Con (some («namespace».Short (implode (lit "Tyapp"))))
                      [Lit (StrLit (implode (lit "fun"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Tyapp"))))
                              [Lit (StrLit (implode (lit "num"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                  [Lit (StrLit (implode (lit "num"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
              App Opapp
                [Ident («namespace».Short (implode (lit "num2bit"))),
                  App (Arith (ast.Div RoundDown) IntT)
                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))]]]))]
    (implode (lit "num2bit"))

/- HOL4: candle_kernelProg_env_19 = write «num2bit» num2bit_v candle_kernelProg_env_18 -/
def candle_kernelProg_env_19 : sem_env v := write (implode (lit "num2bit")) num2bit_v candle_kernelProg_env_18

/- HOL4: candle_kernelProg_env_20 =
  write_cons «Pair_1» (2,TypeStamp «Pair_1» 48 1)
    (write_cons «Num_1» (1,TypeStamp «Num_1» 48 0) candle_kernelProg_env_19) -/
def candle_kernelProg_env_20 : sem_env v :=
  write_cons (implode (lit "Pair_1")) (2, TypeStamp (implode (lit "Pair_1")) 48 1)
    (write_cons (implode (lit "Num_1")) (1, TypeStamp (implode (lit "Num_1")) 48 0) candle_kernelProg_env_19)

/- HOL4: cv2term_v =
  Recclosure
    (merge_env candle_kernelProg_env_20
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    [(«cv2term»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Short «Num_1»)) [Pvar «v1»],
          Con (SOME (Short «Comb»))
            [Con (SOME (Short «Const»))
               [Lit (StrLit «Cexp_num»);
                Con (SOME (Short «Tyapp»))
                  [Lit (StrLit «fun»);
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                      Con (SOME (Short «::»))
                        [Con (SOME (Short «Tyapp»)) [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                         Con (SOME (Short «[]»)) []]]]];
             Con (SOME (Short «Comb»))
               [Con (SOME (Short «Const»))
                  [Lit (StrLit «NUMERAL»);
                   Con (SOME (Short «Tyapp»))
                     [Lit (StrLit «fun»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                            Con (SOME (Short «[]»)) []]]]]; App Opapp [Var (Short «num2bit»); Var (Short «v1»)]]]);
         (Pcon (SOME (Short «Pair_1»)) [Pvar «v3»; Pvar «v2»],
          Con (SOME (Short «Comb»))
            [Con (SOME (Short «Comb»))
               [Con (SOME (Short «Const»))
                  [Lit (StrLit «Cexp_pair»);
                   Con (SOME (Short «Tyapp»))
                     [Lit (StrLit «fun»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Short «Tyapp»)) [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «Tyapp»))
                              [Lit (StrLit «fun»);
                               Con (SOME (Short «::»))
                                 [Con (SOME (Short «Tyapp»)) [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Short «Tyapp»)) [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []];
                                     Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]];
                App Opapp [Var (Short «cv2term»); Var (Short «v3»)]];
             App Opapp [Var (Short «cv2term»); Var (Short «v2»)]])])] «cv2term» -/
def cv2term_v : v :=
  Recclosure
    (merge_env candle_kernelProg_env_20
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    [(implode (lit "cv2term"), implode (lit "v4"),
        Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Short (implode (lit "Num_1")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Comb"))))
                [Con (some («namespace».Short (implode (lit "Const"))))
                    [Lit (StrLit (implode (lit "Cexp_num"))),
                      Con (some («namespace».Short (implode (lit "Tyapp"))))
                        [Lit (StrLit (implode (lit "fun"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                [Lit (StrLit (implode (lit "num"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                    [Lit (StrLit (implode (lit "cval"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                  Con (some («namespace».Short (implode (lit "Comb"))))
                    [Con (some («namespace».Short (implode (lit "Const"))))
                        [Lit (StrLit (implode (lit "NUMERAL"))),
                          Con (some («namespace».Short (implode (lit "Tyapp"))))
                            [Lit (StrLit (implode (lit "fun"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                    [Lit (StrLit (implode (lit "num"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                        [Lit (StrLit (implode (lit "num"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "num2bit"))),
                          Ident («namespace».Short (implode (lit "v1")))]]]),
            (Pcon (some («namespace».Short (implode (lit "Pair_1"))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "Comb"))))
                [Con (some («namespace».Short (implode (lit "Comb"))))
                    [Con (some («namespace».Short (implode (lit "Const"))))
                        [Lit (StrLit (implode (lit "Cexp_pair"))),
                          Con (some («namespace».Short (implode (lit "Tyapp"))))
                            [Lit (StrLit (implode (lit "fun"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                    [Lit (StrLit (implode (lit "cval"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                        [Lit (StrLit (implode (lit "fun"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                [Lit (StrLit (implode (lit "cval"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                    [Lit (StrLit (implode (lit "cval"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "cv2term"))),
                          Ident («namespace».Short (implode (lit "v3")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "cv2term"))),
                      Ident («namespace».Short (implode (lit "v2")))]])])]
    (implode (lit "cv2term"))

/- HOL4: candle_kernelProg_env_21 = write «cv2term» cv2term_v candle_kernelProg_env_20 -/
def candle_kernelProg_env_21 : sem_env v := write (implode (lit "cv2term")) cv2term_v candle_kernelProg_env_20

/- HOL4: LIST_TYPE THM_TYPE compute_thms compute_thms_v -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def compute_thms_v : v := (HOL.Aux.specPick fun x => LIST_TYPE THM_TYPE compute_thms x).val

/- HOL4: candle_kernelProg_env_22 = write «compute_thms» compute_thms_v candle_kernelProg_env_21 -/
def candle_kernelProg_env_22 : sem_env v :=
  write (implode (lit "compute_thms")) compute_thms_v candle_kernelProg_env_21

/- HOL4: dest_binary_v =
  Closure
    (merge_env candle_kernelProg_env_22
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v26»
    (Fun «v25»
       (Mat (Var (Short «v25»))
          [(Pcon (SOME (Short «Comb»))
              [Pcon (SOME (Short «Comb»)) [Pcon (SOME (Short «Const»)) [Pvar «v20»; Pvar «v18»]; Pvar «v16»];
               Pvar «v15»],
            If (App Equality [Var (Short «v26»); Con (SOME (Short «Const»)) [Var (Short «v20»); Var (Short «v18»)]])
              (Con NONE [Var (Short «v16»); Var (Short «v15»)])
              (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «dest_binary»)])));
           (Pvar «v24»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «dest_binary»)]))])) -/
def dest_binary_v : v :=
  Closure
    (merge_env candle_kernelProg_env_22
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v26"))
    (Fun (implode (lit "v25"))
      (Mat (Ident («namespace».Short (implode (lit "v25"))))
        [(Pcon (some («namespace».Short (implode (lit "Comb"))))
              [Pcon (some («namespace».Short (implode (lit "Comb"))))
                  [Pcon (some («namespace».Short (implode (lit "Const"))))
                      [Pvar (implode (lit "v20")), Pvar (implode (lit "v18"))],
                    Pvar (implode (lit "v16"))],
                Pvar (implode (lit "v15"))],
            If
              (App Equality
                [Ident («namespace».Short (implode (lit "v26"))),
                  Con (some («namespace».Short (implode (lit "Const"))))
                    [Ident («namespace».Short (implode (lit "v20"))), Ident («namespace».Short (implode (lit "v18")))]])
              (Con none
                [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15")))])
              (Raise
                (Con (some («namespace».Short (implode (lit "Failure"))))
                  [Lit (StrLit (implode (lit "dest_binary")))]))),
          (Pvar (implode (lit "v24")),
            Raise
              (Con (some («namespace».Short (implode (lit "Failure"))))
                [Lit (StrLit (implode (lit "dest_binary")))]))]))

/- HOL4: candle_kernelProg_env_23 = write «dest_binary» dest_binary_v candle_kernelProg_env_22 -/
def candle_kernelProg_env_23 : sem_env v :=
  write (implode (lit "dest_binary")) dest_binary_v candle_kernelProg_env_22

/- HOL4: compute_init_v =
  Closure
    (merge_env candle_kernelProg_env_23
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v1»
    (Let NONE (Assert (Var (Short «v1»)) (ListA (ConsA (Short «Sequent»))))
       (App Equality [Var (Short «v1»); Var (Short «compute_thms»)])) -/
def compute_init_v : v :=
  Closure
    (merge_env candle_kernelProg_env_23
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v1"))
    (Let none
      (Assert (Ident («namespace».Short (implode (lit "v1"))))
        (ListA (ConsA («namespace».Short (implode (lit "Sequent"))))))
      (App Equality
        [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "compute_thms")))]))

/- HOL4: candle_kernelProg_env_24 = write «compute_init» compute_init_v candle_kernelProg_env_23 -/
def candle_kernelProg_env_24 : sem_env v :=
  write (implode (lit "compute_init")) compute_init_v candle_kernelProg_env_23

/- HOL4: check_var_v =
  Closure
    (merge_env candle_kernelProg_env_24
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v9»
    (Mat (Var (Short «v9»))
       [(Pcon (SOME (Short «Var»)) (MAP Pvar [«v2»; «v1»]),
         If
           (App Equality
              [Var (Short «v1»); Con (SOME (Short «Tyapp»)) [Lit (StrLit «cval»); Con (SOME (Short «[]»)) []]])
           (Var (Short «v2»))
           (Raise
              (Con (SOME (Short «Failure»))
                 [App Opapp
                    [App Opapp
                       [Var (Long «String» (Short «strcat»)); Lit (StrLit «Kernel.compute: ill-typed variable: »)];
                     Var (Short «v2»)]])));
        (Pcon (SOME (Short «Const»)) (MAP Pvar [«v4»; «v3»]),
         Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «Kernel.compute: non-variable argument on lhs of equation»)]));
        (Pcon (SOME (Short «Comb»)) (MAP Pvar [«v6»; «v5»]),
         Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «Kernel.compute: non-variable argument on lhs of equation»)]));
        (Pcon (SOME (Short «Abs»)) (MAP Pvar [«v8»; «v7»]),
         Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «Kernel.compute: non-variable argument on lhs of equation»)]))]) -/
def check_var_v : v :=
  Closure
    (merge_env candle_kernelProg_env_24
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v9"))
    (Mat (Ident («namespace».Short (implode (lit "v9"))))
      [(Pcon (some («namespace».Short (implode (lit "Var")))) (MAP Pvar [implode (lit "v2"), implode (lit "v1")]),
          If
            (App Equality
              [Ident («namespace».Short (implode (lit "v1"))),
                Con (some («namespace».Short (implode (lit "Tyapp"))))
                  [Lit (StrLit (implode (lit "cval"))), Con (some («namespace».Short (implode (lit "[]")))) []]])
            (Ident («namespace».Short (implode (lit "v2"))))
            (Raise
              (Con (some («namespace».Short (implode (lit "Failure"))))
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                          Lit (StrLit (implode (lit "Kernel.compute: ill-typed variable: ")))],
                      Ident («namespace».Short (implode (lit "v2")))]]))),
        (Pcon (some («namespace».Short (implode (lit "Const")))) (MAP Pvar [implode (lit "v4"), implode (lit "v3")]),
          Raise
            (Con (some («namespace».Short (implode (lit "Failure"))))
              [Lit (StrLit (implode (lit "Kernel.compute: non-variable argument on lhs of equation")))])),
        (Pcon (some («namespace».Short (implode (lit "Comb")))) (MAP Pvar [implode (lit "v6"), implode (lit "v5")]),
          Raise
            (Con (some («namespace».Short (implode (lit "Failure"))))
              [Lit (StrLit (implode (lit "Kernel.compute: non-variable argument on lhs of equation")))])),
        (Pcon (some («namespace».Short (implode (lit "Abs")))) (MAP Pvar [implode (lit "v8"), implode (lit "v7")]),
          Raise
            (Con (some («namespace».Short (implode (lit "Failure"))))
              [Lit (StrLit (implode (lit "Kernel.compute: non-variable argument on lhs of equation")))]))])

/- HOL4: candle_kernelProg_env_25 = write «check_var» check_var_v candle_kernelProg_env_24 -/
def candle_kernelProg_env_25 : sem_env v :=
  write (implode (lit "check_var")) check_var_v candle_kernelProg_env_24

/- HOL4: check_cexp_closed_v =
  Recclosure
    (merge_env candle_kernelProg_env_25
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    [(«check_cexp_closed»,«v22»,
      Fun «v23»
        (Mat (Var (Short «v23»))
           [(Pcon (SOME (Short «Pair»)) [Pvar «v3»; Pvar «v2»],
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «all»));
                   Fun «v1»
                     (App Opapp [App Opapp [Var (Short «check_cexp_closed»); Var (Short «v22»)]; Var (Short «v1»)])];
                Con (SOME (Short «::»))
                  [Var (Short «v3»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]);
            (Pcon (SOME (Short «Num»)) [Pvar «v4»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Var_1»)) [Pvar «v5»],
             App Opapp [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v5»)]; Var (Short «v22»)]);
            (Pcon (SOME (Short «App»)) [Pvar «v8»; Pvar «v7»],
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «all»));
                   Fun «v6»
                     (App Opapp [App Opapp [Var (Short «check_cexp_closed»); Var (Short «v22»)]; Var (Short «v6»)])];
                Var (Short «v7»)]);
            (Pcon (SOME (Short «If»)) [Pvar «v12»; Pvar «v11»; Pvar «v10»],
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «all»));
                   Fun «v9»
                     (App Opapp [App Opapp [Var (Short «check_cexp_closed»); Var (Short «v22»)]; Var (Short «v9»)])];
                Con (SOME (Short «::»))
                  [Var (Short «v12»);
                   Con (SOME (Short «::»))
                     [Var (Short «v11»); Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]]]);
            (Pcon (SOME (Short «Let»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
             Log Andalso (App Opapp [App Opapp [Var (Short «check_cexp_closed»); Var (Short «v22»)]; Var (Short «v14»)])
               (App Opapp
                  [App Opapp
                     [Var (Short «check_cexp_closed»); Con (SOME (Short «::»)) [Var (Short «v15»); Var (Short «v22»)]];
                   Var (Short «v13»)]));
            (Pcon (SOME (Short «Uop»)) [Pvar «v17»; Pvar «v16»],
             App Opapp [App Opapp [Var (Short «check_cexp_closed»); Var (Short «v22»)]; Var (Short «v16»)]);
            (Pcon (SOME (Short «Binop»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»],
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «all»));
                   Fun «v18»
                     (App Opapp [App Opapp [Var (Short «check_cexp_closed»); Var (Short «v22»)]; Var (Short «v18»)])];
                Con (SOME (Short «::»))
                  [Var (Short «v20»); Con (SOME (Short «::»)) [Var (Short «v19»); Con (SOME (Short «[]»)) []]]])]))]
    «check_cexp_closed» -/
def check_cexp_closed_v : v :=
  Recclosure
    (merge_env candle_kernelProg_env_25
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    [(implode (lit "check_cexp_closed"), implode (lit "v22"),
        Fun (implode (lit "v23"))
          (Mat (Ident («namespace».Short (implode (lit "v23"))))
            [(Pcon (some («namespace».Short (implode (lit "Pair"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                        Fun (implode (lit "v1"))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "check_cexp_closed"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              Ident («namespace».Short (implode (lit "v1")))])],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v3"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]),
              (Pcon (some («namespace».Short (implode (lit "Num")))) [Pvar (implode (lit "v4"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v5"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
                        Ident («namespace».Short (implode (lit "v5")))],
                    Ident («namespace».Short (implode (lit "v22")))]),
              (Pcon (some («namespace».Short (implode (lit "App"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                        Fun (implode (lit "v6"))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "check_cexp_closed"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              Ident («namespace».Short (implode (lit "v6")))])],
                    Ident («namespace».Short (implode (lit "v7")))]),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                        Fun (implode (lit "v9"))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "check_cexp_closed"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              Ident («namespace».Short (implode (lit "v9")))])],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v12"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v11"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v10"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
              (Pcon (some («namespace».Short (implode (lit "Let"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                Log Andalso
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "check_cexp_closed"))),
                          Ident («namespace».Short (implode (lit "v22")))],
                      Ident («namespace».Short (implode (lit "v14")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "check_cexp_closed"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v15"))),
                              Ident («namespace».Short (implode (lit "v22")))]],
                      Ident («namespace».Short (implode (lit "v13")))])),
              (Pcon (some («namespace».Short (implode (lit "Uop"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "check_cexp_closed"))),
                        Ident («namespace».Short (implode (lit "v22")))],
                    Ident («namespace».Short (implode (lit "v16")))]),
              (Pcon (some («namespace».Short (implode (lit "Binop"))))
                  [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                        Fun (implode (lit "v18"))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "check_cexp_closed"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              Ident («namespace».Short (implode (lit "v18")))])],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v20"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v19"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []]]])]))]
    (implode (lit "check_cexp_closed"))

/- HOL4: candle_kernelProg_env_26 = write «check_cexp_closed» check_cexp_closed_v candle_kernelProg_env_25 -/
def candle_kernelProg_env_26 : sem_env v :=
  write (implode (lit "check_cexp_closed")) check_cexp_closed_v candle_kernelProg_env_25

/- HOL4: var_list_v =
  Recclosure
    (merge_env candle_kernelProg_env_26
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    [(«var_list»,«v20»,
      Mat (Var (Short «v20»))
        [(Pcon (SOME (Short «Pair»)) [Pvar «v2»; Pvar «v1»],
          App ListAppend
            [App Opapp [Var (Short «var_list»); Var (Short «v2»)]; App Opapp [Var (Short «var_list»); Var (Short «v1»)]]);
         (Pcon (SOME (Short «Num»)) [Pvar «v3»],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «Var_1»)) [Pvar «v4»],Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «App»)) [Pvar «v7»; Pvar «v6»],
          App Opapp
            [Var (Long «List» (Short «concat»));
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»)); Fun «v5» (App Opapp [Var (Short «var_list»); Var (Short «v5»)])];
                Var (Short «v6»)]]);
         (Pcon (SOME (Short «If»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
          App ListAppend
            [App ListAppend
               [App Opapp [Var (Short «var_list»); Var (Short «v10»)];
                App Opapp [Var (Short «var_list»); Var (Short «v9»)]];
             App Opapp [Var (Short «var_list»); Var (Short «v8»)]]);
         (Pcon (SOME (Short «Let»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
          App ListAppend
            [App Opapp [Var (Short «var_list»); Var (Short «v13»)];
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «filter»));
                   Fun «v11» (App (Arith Not BoolT) [App (Test Equal StrT) [Var (Short «v11»); Var (Short «v14»)]])];
                App Opapp [Var (Short «var_list»); Var (Short «v12»)]]]);
         (Pcon (SOME (Short «Uop»)) [Pvar «v16»; Pvar «v15»],App Opapp [Var (Short «var_list»); Var (Short «v15»)]);
         (Pcon (SOME (Short «Binop»)) [Pvar «v19»; Pvar «v18»; Pvar «v17»],
          App ListAppend
            [App Opapp [Var (Short «var_list»); Var (Short «v18»)];
             App Opapp [Var (Short «var_list»); Var (Short «v17»)]])])] «var_list» -/
def var_list_v : v :=
  Recclosure
    (merge_env candle_kernelProg_env_26
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    [(implode (lit "var_list"), implode (lit "v20"),
        Mat (Ident («namespace».Short (implode (lit "v20"))))
          [(Pcon (some («namespace».Short (implode (lit "Pair"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "var_list"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "var_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Short (implode (lit "Num")))) [Pvar (implode (lit "v3"))],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v4"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v4"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "App"))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "concat")))),
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v5"))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "var_list"))),
                                Ident («namespace».Short (implode (lit "v5")))])],
                      Ident («namespace».Short (implode (lit "v6")))]]),
            (Pcon (some («namespace».Short (implode (lit "If"))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              App ListAppend
                [App ListAppend
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "var_list"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "var_list"))),
                          Ident («namespace».Short (implode (lit "v9")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "var_list"))),
                      Ident («namespace».Short (implode (lit "v8")))]]),
            (Pcon (some («namespace».Short (implode (lit "Let"))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "var_list"))),
                      Ident («namespace».Short (implode (lit "v13")))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "filter")))),
                          Fun (implode (lit "v11"))
                            (App (Arith ast.Not BoolT)
                              [App (Test ast.Equal StrT)
                                  [Ident («namespace».Short (implode (lit "v11"))),
                                    Ident («namespace».Short (implode (lit "v14")))]])],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "var_list"))),
                          Ident («namespace».Short (implode (lit "v12")))]]]),
            (Pcon (some («namespace».Short (implode (lit "Uop"))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "var_list"))),
                  Ident («namespace».Short (implode (lit "v15")))]),
            (Pcon (some («namespace».Short (implode (lit "Binop"))))
                [Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "var_list"))),
                      Ident («namespace».Short (implode (lit "v18")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "var_list"))),
                      Ident («namespace».Short (implode (lit "v17")))]])])]
    (implode (lit "var_list"))

/- HOL4: candle_kernelProg_env_27 = write «var_list» var_list_v candle_kernelProg_env_26 -/
def candle_kernelProg_env_27 : sem_env v :=
  write (implode (lit "var_list")) var_list_v candle_kernelProg_env_26

/- HOL4: const_list_v =
  Recclosure
    (merge_env candle_kernelProg_env_27
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    [(«const_list»,«v19»,
      Mat (Var (Short «v19»))
        [(Pcon (SOME (Short «Pair»)) [Pvar «v2»; Pvar «v1»],
          App ListAppend
            [App Opapp [Var (Short «const_list»); Var (Short «v2»)];
             App Opapp [Var (Short «const_list»); Var (Short «v1»)]]);
         (Pcon (SOME (Short «Num»)) [Pvar «v3»],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «Var_1»)) [Pvar «v4»],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «App»)) [Pvar «v7»; Pvar «v6»],
          Con (SOME (Short «::»))
            [Con NONE [Var (Short «v7»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]];
             App Opapp
               [Var (Long «List» (Short «concat»));
                App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v5» (App Opapp [Var (Short «const_list»); Var (Short «v5»)])]; Var (Short «v6»)]]]);
         (Pcon (SOME (Short «If»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
          App ListAppend
            [App ListAppend
               [App Opapp [Var (Short «const_list»); Var (Short «v10»)];
                App Opapp [Var (Short «const_list»); Var (Short «v9»)]];
             App Opapp [Var (Short «const_list»); Var (Short «v8»)]]);
         (Pcon (SOME (Short «Let»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
          App ListAppend
            [App Opapp [Var (Short «const_list»); Var (Short «v12»)];
             App Opapp [Var (Short «const_list»); Var (Short «v11»)]]);
         (Pcon (SOME (Short «Uop»)) [Pvar «v15»; Pvar «v14»],App Opapp [Var (Short «const_list»); Var (Short «v14»)]);
         (Pcon (SOME (Short «Binop»)) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
          App ListAppend
            [App Opapp [Var (Short «const_list»); Var (Short «v17»)];
             App Opapp [Var (Short «const_list»); Var (Short «v16»)]])])] «const_list» -/
def const_list_v : v :=
  Recclosure
    (merge_env candle_kernelProg_env_27
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    [(implode (lit "const_list"), implode (lit "v19"),
        Mat (Ident («namespace».Short (implode (lit "v19"))))
          [(Pcon (some («namespace».Short (implode (lit "Pair"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "const_list"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "const_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Short (implode (lit "Num")))) [Pvar (implode (lit "v3"))],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v4"))],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "App"))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con none
                    [Ident («namespace».Short (implode (lit "v7"))),
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                          Ident («namespace».Short (implode (lit "v6")))]],
                  App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "concat")))),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Fun (implode (lit "v5"))
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "const_list"))),
                                    Ident («namespace».Short (implode (lit "v5")))])],
                          Ident («namespace».Short (implode (lit "v6")))]]]),
            (Pcon (some («namespace».Short (implode (lit "If"))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              App ListAppend
                [App ListAppend
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "const_list"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "const_list"))),
                          Ident («namespace».Short (implode (lit "v9")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "const_list"))),
                      Ident («namespace».Short (implode (lit "v8")))]]),
            (Pcon (some («namespace».Short (implode (lit "Let"))))
                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "const_list"))),
                      Ident («namespace».Short (implode (lit "v12")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "const_list"))),
                      Ident («namespace».Short (implode (lit "v11")))]]),
            (Pcon (some («namespace».Short (implode (lit "Uop"))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "const_list"))),
                  Ident («namespace».Short (implode (lit "v14")))]),
            (Pcon (some («namespace».Short (implode (lit "Binop"))))
                [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "const_list"))),
                      Ident («namespace».Short (implode (lit "v17")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "const_list"))),
                      Ident («namespace».Short (implode (lit "v16")))]])])]
    (implode (lit "const_list"))

/- HOL4: candle_kernelProg_env_28 = write «const_list» const_list_v candle_kernelProg_env_27 -/
def candle_kernelProg_env_28 : sem_env v :=
  write (implode (lit "const_list")) const_list_v candle_kernelProg_env_27

/- HOL4: map_2_v =
  Recclosure
    (merge_env candle_kernelProg_env_28
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    [(«map_2»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) (MAP Pvar [«v4»; «v3»]),
             Let (SOME «v2») (App Opapp [Var (Short «v5»); Var (Short «v4»)])
               (Let (SOME «v1») (App Opapp [App Opapp [Var (Short «map_2»); Var (Short «v5»)]; Var (Short «v3»)])
                  (Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)])))]))] «map_2» -/
def map_2_v : v :=
  Recclosure
    (merge_env candle_kernelProg_env_28
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    [(implode (lit "map_2"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) (MAP Pvar []),
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::")))) (MAP Pvar [implode (lit "v4"), implode (lit "v3")]),
                Let (some (implode (lit "v2")))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4")))])
                  (Let (some (implode (lit "v1")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "map_2"))),
                            Ident («namespace».Short (implode (lit "v5")))],
                        Ident («namespace».Short (implode (lit "v3")))])
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Ident («namespace».Short (implode (lit "v1")))])))]))]
    (implode (lit "map_2"))

/- HOL4: candle_kernelProg_env_29 = write «map_2» map_2_v candle_kernelProg_env_28 -/
def candle_kernelProg_env_29 : sem_env v := write (implode (lit "map_2")) map_2_v candle_kernelProg_env_28

/- HOL4: check_consts_v =
  Closure
    (merge_env candle_kernelProg_env_29
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v4»
    (Fun «v5»
       (Fun «v6»
          (If
             (App Opapp
                [App Opapp
                   [Var (Long «List» (Short «all»));
                    Fun «v3»
                      (Mat (Var (Short «v3»))
                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                           App Opapp
                             [App Opapp
                                [Var (Long «List» (Short «member»)); Con NONE [Var (Short «v2»); Var (Short «v1»)]];
                              Var (Short «v4»)])])]; App Opapp [Var (Short «const_list»); Var (Short «v6»)]])
             (Con NONE [])
             (Raise
                (Con (SOME (Short «Failure»))
                   [App Opapp
                      [App Opapp
                         [Var (Long «String» (Short «strcat»));
                          App Opapp
                            [App Opapp
                               [Var (Long «String» (Short «strcat»));
                                App Opapp
                                  [App Opapp
                                     [Var (Long «String» (Short «strcat»)); Lit (StrLit «Kernel.compute: rhs of »)];
                                   Var (Short «v5»)]]; Lit (StrLit « has a constant »)]];
                       Lit (StrLit «with no equation associated to it.»)]]))))) -/
def check_consts_v : v :=
  Closure
    (merge_env candle_kernelProg_env_29
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (If
          (App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                  Fun (implode (lit "v3"))
                    (Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "member")))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]],
                              Ident («namespace».Short (implode (lit "v4")))])])],
              App Opapp
                [Ident («namespace».Short (implode (lit "const_list"))),
                  Ident («namespace».Short (implode (lit "v6")))]])
          (Con none [])
          (Raise
            (Con (some («namespace».Short (implode (lit "Failure"))))
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "String"))
                                    («namespace».Short (implode (lit "strcat")))),
                                App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "String"))
                                            («namespace».Short (implode (lit "strcat")))),
                                        Lit (StrLit (implode (lit "Kernel.compute: rhs of ")))],
                                    Ident («namespace».Short (implode (lit "v5")))]],
                            Lit (StrLit (implode (lit " has a constant ")))]],
                    Lit (StrLit (implode (lit "with no equation associated to it.")))]])))))

/- HOL4: candle_kernelProg_env_30 = write «check_consts» check_consts_v candle_kernelProg_env_29 -/
def candle_kernelProg_env_30 : sem_env v :=
  write (implode (lit "check_consts")) check_consts_v candle_kernelProg_env_29

/- HOL4: check_eqn_v =
  Closure
    (merge_env candle_kernelProg_env_30
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v19»
    (Mat (Var (Short «v19»))
       [(Pcon (SOME (Short «Sequent»)) (MAP Pvar [«v18»; «v17»]),
         Let (SOME «v16»)
           (If (App Equality [Var (Short «v18»); Con (SOME (Short «[]»)) []]) (Con NONE [])
              (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «Kernel.compute: non-empty hypotheses in equation»)])))
           (Let (SOME «v15») (App Opapp [Var (Short «dest_eq»); Var (Short «v17»)])
              (Mat (Var (Short «v15»))
                 [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                   Let (SOME «v12»)
                     (Mat
                        (App Opapp
                           [App Opapp [Var (Short «list_dest_comb»); Con (SOME (Short «[]»)) []]; Var (Short «v14»)])
                        [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «»)]));
                         (Pcon (SOME (Short «::»)) (MAP Pvar [«v2»; «v1»]),
                          If (App Opapp [Var (Long «List» (Short «all_distinct»)); Var (Short «v1»)])
                            (Con NONE [Var (Short «v2»); Var (Short «v1»)])
                            (Raise
                               (Con (SOME (Short «Failure»)) [Lit (StrLit «Kernel.compute: variables not distinct»)])))])
                     (Mat (Var (Short «v12»))
                        [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                          Let (SOME «v9»)
                            (Handle (App Opapp [Var (Short «dest_const»); Var (Short «v11»)])
                               [(Pvar «v»,
                                 Raise
                                   (Con (SOME (Short «Failure»))
                                      [Lit (StrLit «Kernel.compute: not a constant being applied on lhs»)]))])
                            (Mat (Var (Short «v9»))
                               [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                 Let (SOME «v6»)
                                   (App Opapp
                                      [App Opapp [Var (Short «map_2»); Var (Short «check_var»)]; Var (Short «v10»)])
                                   (Mat (App Opapp [Var (Short «dest_cexp»); Var (Short «v13»)])
                                      [(Pcon (SOME (Short «None»)) (MAP Pvar []),
                                        Raise
                                          (Con (SOME (Short «Failure»))
                                             [Lit (StrLit «Kernel.compute: rhs is not a cexp»)]));
                                       (Pcon (SOME (Short «Some»)) (MAP Pvar [«v5»]),
                                        Let (SOME «v4»)
                                          (If
                                             (App Opapp
                                                [App Opapp
                                                   [Var (Long «List» (Short «all»));
                                                    Fun «v3»
                                                      (App Opapp
                                                         [App Opapp
                                                            [Var (Long «List» (Short «member»)); Var (Short «v3»)];
                                                          Var (Short «v6»)])];
                                                 App Opapp [Var (Short «var_list»); Var (Short «v5»)]]) (Con NONE [])
                                             (Raise
                                                (Con (SOME (Short «Failure»))
                                                   [Lit (StrLit «Kernel.compute: rhs contains free variable»)])))
                                          (Con NONE [Var (Short «v8»); Con NONE [Var (Short «v6»); Var (Short «v5»)]]))]))]))]))])))]) -/
def check_eqn_v : v :=
  Closure
    (merge_env candle_kernelProg_env_30
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v19"))
    (Mat (Ident («namespace».Short (implode (lit "v19"))))
      [(Pcon (some («namespace».Short (implode (lit "Sequent")))) (MAP Pvar [implode (lit "v18"), implode (lit "v17")]),
          Let (some (implode (lit "v16")))
            (If
              (App Equality
                [Ident («namespace».Short (implode (lit "v18"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []])
              (Con none [])
              (Raise
                (Con (some («namespace».Short (implode (lit "Failure"))))
                  [Lit (StrLit (implode (lit "Kernel.compute: non-empty hypotheses in equation")))])))
            (Let (some (implode (lit "v15")))
              (App Opapp
                [Ident («namespace».Short (implode (lit "dest_eq"))), Ident («namespace».Short (implode (lit "v17")))])
              (Mat (Ident («namespace».Short (implode (lit "v15"))))
                [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                    Let (some (implode (lit "v12")))
                      (Mat
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "list_dest_comb"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Ident («namespace».Short (implode (lit "v14")))])
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) (MAP Pvar []),
                            Raise
                              (Con (some («namespace».Short (implode (lit "Failure")))) [Lit (StrLit (implode []))])),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              (MAP Pvar [implode (lit "v2"), implode (lit "v1")]),
                            If
                              (App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "all_distinct")))),
                                  Ident («namespace».Short (implode (lit "v1")))])
                              (Con none
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))])
                              (Raise
                                (Con (some («namespace».Short (implode (lit "Failure"))))
                                  [Lit (StrLit (implode (lit "Kernel.compute: variables not distinct")))])))])
                      (Mat (Ident («namespace».Short (implode (lit "v12"))))
                        [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                            Let (some (implode (lit "v9")))
                              (Handle
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "dest_const"))),
                                    Ident («namespace».Short (implode (lit "v11")))])
                                [(Pvar (implode (lit "v")),
                                    Raise
                                      (Con (some («namespace».Short (implode (lit "Failure"))))
                                        [Lit
                                            (StrLit
                                              (implode
                                                (lit "Kernel.compute: not a constant being applied on lhs")))]))])
                              (Mat (Ident («namespace».Short (implode (lit "v9"))))
                                [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                    Let (some (implode (lit "v6")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "map_2"))),
                                              Ident («namespace».Short (implode (lit "check_var")))],
                                          Ident («namespace».Short (implode (lit "v10")))])
                                      (Mat
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "dest_cexp"))),
                                            Ident («namespace».Short (implode (lit "v13")))])
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) (MAP Pvar []),
                                            Raise
                                              (Con (some («namespace».Short (implode (lit "Failure"))))
                                                [Lit (StrLit (implode (lit "Kernel.compute: rhs is not a cexp")))])),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              (MAP Pvar [implode (lit "v5")]),
                                            Let (some (implode (lit "v4")))
                                              (If
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "all")))),
                                                        Fun (implode (lit "v3"))
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "member")))),
                                                                  Ident («namespace».Short (implode (lit "v3")))],
                                                              Ident («namespace».Short (implode (lit "v6")))])],
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "var_list"))),
                                                        Ident («namespace».Short (implode (lit "v5")))]])
                                                (Con none [])
                                                (Raise
                                                  (Con (some («namespace».Short (implode (lit "Failure"))))
                                                    [Lit
                                                        (StrLit
                                                          (implode
                                                            (lit "Kernel.compute: rhs contains free variable")))])))
                                              (Con none
                                                [Ident («namespace».Short (implode (lit "v8"))),
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v6"))),
                                                      Ident («namespace».Short (implode (lit "v5")))]]))]))]))]))])))])

/- HOL4: candle_kernelProg_env_31 = write «check_eqn» check_eqn_v candle_kernelProg_env_30 -/
def candle_kernelProg_env_31 : sem_env v :=
  write (implode (lit "check_eqn")) check_eqn_v candle_kernelProg_env_30

/- HOL4: NUM compute_default_clock compute_default_clock_v -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def compute_default_clock_v : v := (HOL.Aux.specPick fun x => NUM compute_default_clock x).val

/- HOL4: candle_kernelProg_env_32 = write «compute_default_clock» compute_default_clock_v candle_kernelProg_env_31 -/
def candle_kernelProg_env_32 : sem_env v :=
  write (implode (lit "compute_default_clock")) compute_default_clock_v candle_kernelProg_env_31

/- HOL4: findi_1_v =
  Recclosure
    (merge_env candle_kernelProg_env_32
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    [(«findi_1»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App Equality [Var (Short «v4»); Var (Short «v2»)]) (Lit (IntLit 0))
               (App (Arith Add IntT)
                  [Lit (IntLit 1); App Opapp [App Opapp [Var (Short «findi_1»); Var (Short «v4»)]; Var (Short «v1»)]]))]))]
    «findi_1» -/
def findi_1_v : v :=
  Recclosure
    (merge_env candle_kernelProg_env_32
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    [(implode (lit "findi_1"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                If
                  (App Equality
                    [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v2")))])
                  (Lit (IntLit (int_of_num 0)))
                  (App (Arith ast.Add IntT)
                    [Lit (IntLit (int_of_num 1)),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "findi_1"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]]))]))]
    (implode (lit "findi_1"))

/- HOL4: candle_kernelProg_env_33 = write «findi_1» findi_1_v candle_kernelProg_env_32 -/
def candle_kernelProg_env_33 : sem_env v := write (implode (lit "findi_1")) findi_1_v candle_kernelProg_env_32

/- HOL4: monop_fst_v =
  Closure
    (merge_env candle_kernelProg_env_33
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v4_x_»
    (Mat (Var (Short «v4_x_»))
       [(Pcon (SOME (Short «Num_1»)) [Pvar «v1»],Con (SOME (Short «Num_1»)) [Lit (IntLit 0)]);
        (Pcon (SOME (Short «Pair_1»)) [Pvar «v3»; Pvar «v2»],Var (Short «v3»))]) -/
def monop_fst_v : v :=
  Closure
    (merge_env candle_kernelProg_env_33
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v4_x_"))
    (Mat (Ident («namespace».Short (implode (lit "v4_x_"))))
      [(Pcon (some («namespace».Short (implode (lit "Num_1")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Num_1")))) [Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Pair_1"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: candle_kernelProg_env_34 = write «monop_fst» monop_fst_v candle_kernelProg_env_33 -/
def candle_kernelProg_env_34 : sem_env v :=
  write (implode (lit "monop_fst")) monop_fst_v candle_kernelProg_env_33

/- HOL4: monop_snd_v =
  Closure
    (merge_env candle_kernelProg_env_34
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v4_x_»
    (Mat (Var (Short «v4_x_»))
       [(Pcon (SOME (Short «Num_1»)) [Pvar «v1»],Con (SOME (Short «Num_1»)) [Lit (IntLit 0)]);
        (Pcon (SOME (Short «Pair_1»)) [Pvar «v3»; Pvar «v2»],Var (Short «v2»))]) -/
def monop_snd_v : v :=
  Closure
    (merge_env candle_kernelProg_env_34
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v4_x_"))
    (Mat (Ident («namespace».Short (implode (lit "v4_x_"))))
      [(Pcon (some («namespace».Short (implode (lit "Num_1")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Num_1")))) [Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Pair_1"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: candle_kernelProg_env_35 = write «monop_snd» monop_snd_v candle_kernelProg_env_34 -/
def candle_kernelProg_env_35 : sem_env v :=
  write (implode (lit "monop_snd")) monop_snd_v candle_kernelProg_env_34

/- HOL4: monop_ispair_v =
  Closure
    (merge_env candle_kernelProg_env_35
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v4_x_»
    (Mat (Var (Short «v4_x_»))
       [(Pcon (SOME (Short «Num_1»)) [Pvar «v1»],Con (SOME (Short «Num_1»)) [Lit (IntLit 0)]);
        (Pcon (SOME (Short «Pair_1»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «Num_1»)) [Lit (IntLit 1)])]) -/
def monop_ispair_v : v :=
  Closure
    (merge_env candle_kernelProg_env_35
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v4_x_"))
    (Mat (Ident («namespace».Short (implode (lit "v4_x_"))))
      [(Pcon (some («namespace».Short (implode (lit "Num_1")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Num_1")))) [Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Pair_1"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "Num_1")))) [Lit (IntLit (int_of_num 1))])])

/- HOL4: candle_kernelProg_env_36 = write «monop_ispair» monop_ispair_v candle_kernelProg_env_35 -/
def candle_kernelProg_env_36 : sem_env v :=
  write (implode (lit "monop_ispair")) monop_ispair_v candle_kernelProg_env_35

/- HOL4: monop_v =
  Closure
    (merge_env candle_kernelProg_env_36
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Fst»)) [],Var (Short «monop_fst»)); (Pcon (SOME (Short «Snd»)) [],Var (Short «monop_snd»));
        (Pcon (SOME (Short «Ispair»)) [],Var (Short «monop_ispair»))]) -/
def monop_v : v :=
  Closure
    (merge_env candle_kernelProg_env_36
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Fst")))) [],
          Ident («namespace».Short (implode (lit "monop_fst")))),
        (Pcon (some («namespace».Short (implode (lit "Snd")))) [],
          Ident («namespace».Short (implode (lit "monop_snd")))),
        (Pcon (some («namespace».Short (implode (lit "Ispair")))) [],
          Ident («namespace».Short (implode (lit "monop_ispair"))))])

/- HOL4: candle_kernelProg_env_37 = write «monop» monop_v candle_kernelProg_env_36 -/
def candle_kernelProg_env_37 : sem_env v := write (implode (lit "monop")) monop_v candle_kernelProg_env_36

/- HOL4: to_num_v =
  Closure
    (merge_env candle_kernelProg_env_37
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Num_1»)) [Pvar «v1»],Var (Short «v1»));
        (Pcon (SOME (Short «Pair_1»)) [Pvar «v3»; Pvar «v2»],Lit (IntLit 0))]) -/
def to_num_v : v :=
  Closure
    (merge_env candle_kernelProg_env_37
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Num_1")))) [Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1")))),
        (Pcon (some («namespace».Short (implode (lit "Pair_1"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          Lit (IntLit (int_of_num 0)))])

/- HOL4: candle_kernelProg_env_38 = write «to_num» to_num_v candle_kernelProg_env_37 -/
def candle_kernelProg_env_38 : sem_env v := write (implode (lit "to_num")) to_num_v candle_kernelProg_env_37

/- HOL4: (∀x_1_x1_1_ v.
     COMPUTE_EXEC_CV_TYPE (Num x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Num_1» 48 0)) [v2_1] ∧ NUM x_1_x1_1_ v2_1) ∧
  ∀x_3_x2_1_ x_2_x2_2_ v.
    COMPUTE_EXEC_CV_TYPE (Pair x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Pair_1» 48 1)) [v1_1; v1_2] ∧ COMPUTE_EXEC_CV_TYPE x_3_x2_1_ v1_1 ∧
      COMPUTE_EXEC_CV_TYPE x_2_x2_2_ v1_2 -/
def COMPUTE_EXEC_CV_TYPE : compute_exec.cv → semanticPrimitives.v → Prop
  | compute_exec.Num x_1_x1_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Num_1")) 48 0)) [v2_1] ∧ NUM x_1_x1_1_ v2_1
  | Pair x_3_x2_1_ x_2_x2_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Pair_1")) 48 1)) [v1_1, v1_2] ∧
        COMPUTE_EXEC_CV_TYPE x_3_x2_1_ v1_1 ∧ COMPUTE_EXEC_CV_TYPE x_2_x2_2_ v1_2

/- HOL4: COMPUTE_EXEC_CV_TYPE cv_T cv_t_v -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def cv_t_v : v := (HOL.Aux.specPick fun x => COMPUTE_EXEC_CV_TYPE cv_T x).val

/- HOL4: candle_kernelProg_env_39 = write «cv_t» cv_t_v candle_kernelProg_env_38 -/
def candle_kernelProg_env_39 : sem_env v := write (implode (lit "cv_t")) cv_t_v candle_kernelProg_env_38

/- HOL4: COMPUTE_EXEC_CV_TYPE cv_F cv_f_v -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def cv_f_v : v := (HOL.Aux.specPick fun x => COMPUTE_EXEC_CV_TYPE cv_F x).val

/- HOL4: candle_kernelProg_env_40 = write «cv_f» cv_f_v candle_kernelProg_env_39 -/
def candle_kernelProg_env_40 : sem_env v := write (implode (lit "cv_f")) cv_f_v candle_kernelProg_env_39

/- HOL4: binop_add_v =
  Closure
    (merge_env candle_kernelProg_env_40
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v2_x_»
    (Fun «v1»
       (Con (SOME (Short «Num_1»))
          [App (Arith Add IntT)
             [App Opapp [Var (Short «to_num»); Var (Short «v2_x_»)]; App Opapp [Var (Short «to_num»); Var (Short «v1»)]]])) -/
def binop_add_v : v :=
  Closure
    (merge_env candle_kernelProg_env_40
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v2_x_"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Short (implode (lit "Num_1"))))
        [App (Arith ast.Add IntT)
            [App Opapp
                [Ident («namespace».Short (implode (lit "to_num"))), Ident («namespace».Short (implode (lit "v2_x_")))],
              App Opapp
                [Ident («namespace».Short (implode (lit "to_num"))), Ident («namespace».Short (implode (lit "v1")))]]]))

/- HOL4: candle_kernelProg_env_41 = write «binop_add» binop_add_v candle_kernelProg_env_40 -/
def candle_kernelProg_env_41 : sem_env v :=
  write (implode (lit "binop_add")) binop_add_v candle_kernelProg_env_40

/- HOL4: binop_sub_v =
  Closure
    (merge_env candle_kernelProg_env_41
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v2_x_»
    (Fun «v1»
       (Con (SOME (Short «Num_1»))
          [Let (SOME «k»)
             (App (Arith Sub IntT)
                [App Opapp [Var (Short «to_num»); Var (Short «v2_x_»)];
                 App Opapp [Var (Short «to_num»); Var (Short «v1»)]])
             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»)))])) -/
def binop_sub_v : v :=
  Closure
    (merge_env candle_kernelProg_env_41
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v2_x_"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Short (implode (lit "Num_1"))))
        [Let (some (implode (lit "k")))
            (App (Arith ast.Sub IntT)
              [App Opapp
                  [Ident («namespace».Short (implode (lit "to_num"))),
                    Ident («namespace».Short (implode (lit "v2_x_")))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "to_num"))), Ident («namespace».Short (implode (lit "v1")))]])
            (If
              (App (Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]))

/- HOL4: candle_kernelProg_env_42 = write «binop_sub» binop_sub_v candle_kernelProg_env_41 -/
def candle_kernelProg_env_42 : sem_env v :=
  write (implode (lit "binop_sub")) binop_sub_v candle_kernelProg_env_41

/- HOL4: binop_mul_v =
  Closure
    (merge_env candle_kernelProg_env_42
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v2_x_»
    (Fun «v1»
       (Con (SOME (Short «Num_1»))
          [App (Arith Mul IntT)
             [App Opapp [Var (Short «to_num»); Var (Short «v2_x_»)]; App Opapp [Var (Short «to_num»); Var (Short «v1»)]]])) -/
def binop_mul_v : v :=
  Closure
    (merge_env candle_kernelProg_env_42
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v2_x_"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Short (implode (lit "Num_1"))))
        [App (Arith ast.Mul IntT)
            [App Opapp
                [Ident («namespace».Short (implode (lit "to_num"))), Ident («namespace».Short (implode (lit "v2_x_")))],
              App Opapp
                [Ident («namespace».Short (implode (lit "to_num"))), Ident («namespace».Short (implode (lit "v1")))]]]))

/- HOL4: candle_kernelProg_env_43 = write «binop_mul» binop_mul_v candle_kernelProg_env_42 -/
def candle_kernelProg_env_43 : sem_env v :=
  write (implode (lit "binop_mul")) binop_mul_v candle_kernelProg_env_42

/- HOL4: binop_div_v =
  Closure
    (merge_env candle_kernelProg_env_43
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v3_x_»
    (Fun «v2»
       (Con (SOME (Short «Num_1»))
          [Let (SOME «v1») (App Opapp [Var (Short «to_num»); Var (Short «v2»)])
             (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Lit (IntLit 0))
                (App (Arith (Div RoundDown) IntT)
                   [App Opapp [Var (Short «to_num»); Var (Short «v3_x_»)]; Var (Short «v1»)]))])) -/
def binop_div_v : v :=
  Closure
    (merge_env candle_kernelProg_env_43
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v3_x_"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Num_1"))))
        [Let (some (implode (lit "v1")))
            (App Opapp
              [Ident («namespace».Short (implode (lit "to_num"))), Ident («namespace».Short (implode (lit "v2")))])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
              (Lit (IntLit (int_of_num 0)))
              (App (Arith (ast.Div RoundDown) IntT)
                [App Opapp
                    [Ident («namespace».Short (implode (lit "to_num"))),
                      Ident («namespace».Short (implode (lit "v3_x_")))],
                  Ident («namespace».Short (implode (lit "v1")))]))]))

/- HOL4: candle_kernelProg_env_44 = write «binop_div» binop_div_v candle_kernelProg_env_43 -/
def candle_kernelProg_env_44 : sem_env v :=
  write (implode (lit "binop_div")) binop_div_v candle_kernelProg_env_43

/- HOL4: binop_mod_v =
  Closure
    (merge_env candle_kernelProg_env_44
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v3_x_»
    (Fun «v2»
       (Con (SOME (Short «Num_1»))
          [Let (SOME «v1») (App Opapp [Var (Short «to_num»); Var (Short «v2»)])
             (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
                (App Opapp [Var (Short «to_num»); Var (Short «v3_x_»)])
                (App (Arith (Mod RoundDown) IntT)
                   [App Opapp [Var (Short «to_num»); Var (Short «v3_x_»)]; Var (Short «v1»)]))])) -/
def binop_mod_v : v :=
  Closure
    (merge_env candle_kernelProg_env_44
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v3_x_"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Num_1"))))
        [Let (some (implode (lit "v1")))
            (App Opapp
              [Ident («namespace».Short (implode (lit "to_num"))), Ident («namespace».Short (implode (lit "v2")))])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
              (App Opapp
                [Ident («namespace».Short (implode (lit "to_num"))), Ident («namespace».Short (implode (lit "v3_x_")))])
              (App (Arith (ast.Mod RoundDown) IntT)
                [App Opapp
                    [Ident («namespace».Short (implode (lit "to_num"))),
                      Ident («namespace».Short (implode (lit "v3_x_")))],
                  Ident («namespace».Short (implode (lit "v1")))]))]))

/- HOL4: candle_kernelProg_env_45 = write «binop_mod» binop_mod_v candle_kernelProg_env_44 -/
def candle_kernelProg_env_45 : sem_env v :=
  write (implode (lit "binop_mod")) binop_mod_v candle_kernelProg_env_44

/- HOL4: binop_eq_v =
  Closure
    (merge_env candle_kernelProg_env_45
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v2_x_»
    (Fun «v1» (If (App Equality [Var (Short «v2_x_»); Var (Short «v1»)]) (Var (Short «cv_t»)) (Var (Short «cv_f»)))) -/
def binop_eq_v : v :=
  Closure
    (merge_env candle_kernelProg_env_45
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v2_x_"))
    (Fun (implode (lit "v1"))
      (If
        (App Equality
          [Ident («namespace».Short (implode (lit "v2_x_"))), Ident («namespace».Short (implode (lit "v1")))])
        (Ident («namespace».Short (implode (lit "cv_t")))) (Ident («namespace».Short (implode (lit "cv_f"))))))

/- HOL4: candle_kernelProg_env_46 = write «binop_eq» binop_eq_v candle_kernelProg_env_45 -/
def candle_kernelProg_env_46 : sem_env v :=
  write (implode (lit "binop_eq")) binop_eq_v candle_kernelProg_env_45

/- HOL4: binop_less_v =
  Closure
    (merge_env candle_kernelProg_env_46
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v8_x_»
    (Fun «v7»
       (Mat (Var (Short «v8_x_»))
          [(Pcon (SOME (Short «Num_1»)) [Pvar «v4»],
            Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «Num_1»)) [Pvar «v1»],
                If (App (Test (Compare Lt) IntT) [Var (Short «v4»); Var (Short «v1»)]) (Var (Short «cv_t»))
                  (Var (Short «cv_f»))); (Pcon (SOME (Short «Pair_1»)) [Pvar «v3»; Pvar «v2»],Var (Short «cv_f»))]);
           (Pcon (SOME (Short «Pair_1»)) [Pvar «v6»; Pvar «v5»],Var (Short «cv_f»))])) -/
def binop_less_v : v :=
  Closure
    (merge_env candle_kernelProg_env_46
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v8_x_"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v8_x_"))))
        [(Pcon (some («namespace».Short (implode (lit "Num_1")))) [Pvar (implode (lit "v4"))],
            Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon (some («namespace».Short (implode (lit "Num_1")))) [Pvar (implode (lit "v1"))],
                  If
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v1")))])
                    (Ident («namespace».Short (implode (lit "cv_t"))))
                    (Ident («namespace».Short (implode (lit "cv_f"))))),
                (Pcon (some («namespace».Short (implode (lit "Pair_1"))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Ident («namespace».Short (implode (lit "cv_f"))))]),
          (Pcon (some («namespace».Short (implode (lit "Pair_1"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
            Ident («namespace».Short (implode (lit "cv_f"))))]))

/- HOL4: candle_kernelProg_env_47 = write «binop_less» binop_less_v candle_kernelProg_env_46 -/
def candle_kernelProg_env_47 : sem_env v :=
  write (implode (lit "binop_less")) binop_less_v candle_kernelProg_env_46

/- HOL4: binop_v =
  Closure
    (merge_env candle_kernelProg_env_47
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Add»)) [],Var (Short «binop_add»)); (Pcon (SOME (Short «Sub»)) [],Var (Short «binop_sub»));
        (Pcon (SOME (Short «Mul»)) [],Var (Short «binop_mul»));
        (Pcon (SOME (Short «Div_1»)) [],Var (Short «binop_div»));
        (Pcon (SOME (Short «Mod»)) [],Var (Short «binop_mod»));
        (Pcon (SOME (Short «Less_1»)) [],Var (Short «binop_less»));
        (Pcon (SOME (Short «Eq»)) [],Var (Short «binop_eq»))]) -/
def binop_v : v :=
  Closure
    (merge_env candle_kernelProg_env_47
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
          Ident («namespace».Short (implode (lit "binop_add")))),
        (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
          Ident («namespace».Short (implode (lit "binop_sub")))),
        (Pcon (some («namespace».Short (implode (lit "Mul")))) [],
          Ident («namespace».Short (implode (lit "binop_mul")))),
        (Pcon (some («namespace».Short (implode (lit "Div_1")))) [],
          Ident («namespace».Short (implode (lit "binop_div")))),
        (Pcon (some («namespace».Short (implode (lit "Mod")))) [],
          Ident («namespace».Short (implode (lit "binop_mod")))),
        (Pcon (some («namespace».Short (implode (lit "Less_1")))) [],
          Ident («namespace».Short (implode (lit "binop_less")))),
        (Pcon (some («namespace».Short (implode (lit "Eq")))) [],
          Ident («namespace».Short (implode (lit "binop_eq"))))])

/- HOL4: candle_kernelProg_env_48 = write «binop» binop_v candle_kernelProg_env_47 -/
def candle_kernelProg_env_48 : sem_env v := write (implode (lit "binop")) binop_v candle_kernelProg_env_47

/- HOL4: candle_kernelProg_env_49 =
  write_cons «Let_1» (2,TypeStamp «Let_1» 49 6)
    (write_cons «If_1» (3,TypeStamp «If_1» 49 5)
       (write_cons «App_1» (2,TypeStamp «App_1» 49 4)
          (write_cons «Binop_1» (3,TypeStamp «Binop_1» 49 3)
             (write_cons «Monop» (2,TypeStamp «Monop» 49 2)
                (write_cons «Var_2» (1,TypeStamp «Var_2» 49 1)
                   (write_cons «Const_1» (1,TypeStamp «Const_1» 49 0) candle_kernelProg_env_48)))))) -/
def candle_kernelProg_env_49 : sem_env v :=
  write_cons (implode (lit "Let_1")) (2, TypeStamp (implode (lit "Let_1")) 49 6)
    (write_cons (implode (lit "If_1")) (3, TypeStamp (implode (lit "If_1")) 49 5)
      (write_cons (implode (lit "App_1")) (2, TypeStamp (implode (lit "App_1")) 49 4)
        (write_cons (implode (lit "Binop_1")) (3, TypeStamp (implode (lit "Binop_1")) 49 3)
          (write_cons (implode (lit "Monop")) (2, TypeStamp (implode (lit "Monop")) 49 2)
            (write_cons (implode (lit "Var_2")) (1, TypeStamp (implode (lit "Var_2")) 49 1)
              (write_cons (implode (lit "Const_1")) (1, TypeStamp (implode (lit "Const_1")) 49 0)
                candle_kernelProg_env_48))))))

/- HOL4: to_ce_v =
  Recclosure
    (merge_env candle_kernelProg_env_49
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    [(«to_ce»,«v21»,
      Fun «v22»
        (Fun «v23»
           (Mat (Var (Short «v23»))
              [(Pcon (SOME (Short «Pair»)) [Pvar «v4»; Pvar «v3»],
                Con (SOME (Short «Binop_1»))
                  [Fun «v2» (Fun «v1» (Con (SOME (Short «Pair_1»)) [Var (Short «v2»); Var (Short «v1»)]));
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «to_ce»); Var (Short «v21»)]; Var (Short «v22»)];
                      Var (Short «v4»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «to_ce»); Var (Short «v21»)]; Var (Short «v22»)];
                      Var (Short «v3»)]]);
               (Pcon (SOME (Short «Num»)) [Pvar «v5»],Con (SOME (Short «Const_1»)) [Var (Short «v5»)]);
               (Pcon (SOME (Short «Var_1»)) [Pvar «v6»],
                Con (SOME (Short «Var_2»))
                  [App Opapp [App Opapp [Var (Short «findi_1»); Var (Short «v6»)]; Var (Short «v22»)]]);
               (Pcon (SOME (Short «App»)) [Pvar «v9»; Pvar «v8»],
                Con (SOME (Short «App_1»))
                  [App Opapp
                     [App Opapp [Var (Short «findi_1»); Var (Short «v9»)];
                      App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v21»)]];
                   App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «map»));
                         Fun «v7»
                           (App Opapp
                              [App Opapp [App Opapp [Var (Short «to_ce»); Var (Short «v21»)]; Var (Short «v22»)];
                               Var (Short «v7»)])]; Var (Short «v8»)]]);
               (Pcon (SOME (Short «If»)) [Pvar «v12»; Pvar «v11»; Pvar «v10»],
                Con (SOME (Short «If_1»))
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «to_ce»); Var (Short «v21»)]; Var (Short «v22»)];
                      Var (Short «v12»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «to_ce»); Var (Short «v21»)]; Var (Short «v22»)];
                      Var (Short «v11»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «to_ce»); Var (Short «v21»)]; Var (Short «v22»)];
                      Var (Short «v10»)]]);
               (Pcon (SOME (Short «Let»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
                Con (SOME (Short «Let_1»))
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «to_ce»); Var (Short «v21»)]; Var (Short «v22»)];
                      Var (Short «v14»)];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «to_ce»); Var (Short «v21»)];
                         Con (SOME (Short «::»)) [Var (Short «v15»); Var (Short «v22»)]]; Var (Short «v13»)]]);
               (Pcon (SOME (Short «Uop»)) [Pvar «v17»; Pvar «v16»],
                Con (SOME (Short «Monop»))
                  [App Opapp [Var (Short «monop»); Var (Short «v17»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «to_ce»); Var (Short «v21»)]; Var (Short «v22»)];
                      Var (Short «v16»)]]);
               (Pcon (SOME (Short «Binop»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»],
                Con (SOME (Short «Binop_1»))
                  [App Opapp [Var (Short «binop»); Var (Short «v20»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «to_ce»); Var (Short «v21»)]; Var (Short «v22»)];
                      Var (Short «v19»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «to_ce»); Var (Short «v21»)]; Var (Short «v22»)];
                      Var (Short «v18»)]])])))] «to_ce» -/
def to_ce_v : v :=
  Recclosure
    (merge_env candle_kernelProg_env_49
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    [(implode (lit "to_ce"), implode (lit "v21"),
        Fun (implode (lit "v22"))
          (Fun (implode (lit "v23"))
            (Mat (Ident («namespace».Short (implode (lit "v23"))))
              [(Pcon (some («namespace».Short (implode (lit "Pair"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Con (some («namespace».Short (implode (lit "Binop_1"))))
                    [Fun (implode (lit "v2"))
                        (Fun (implode (lit "v1"))
                          (Con (some («namespace».Short (implode (lit "Pair_1"))))
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))])),
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "to_ce"))),
                                  Ident («namespace».Short (implode (lit "v21")))],
                              Ident («namespace».Short (implode (lit "v22")))],
                          Ident («namespace».Short (implode (lit "v4")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "to_ce"))),
                                  Ident («namespace».Short (implode (lit "v21")))],
                              Ident («namespace».Short (implode (lit "v22")))],
                          Ident («namespace».Short (implode (lit "v3")))]]),
                (Pcon (some («namespace».Short (implode (lit "Num")))) [Pvar (implode (lit "v5"))],
                  Con (some («namespace».Short (implode (lit "Const_1"))))
                    [Ident («namespace».Short (implode (lit "v5")))]),
                (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v6"))],
                  Con (some («namespace».Short (implode (lit "Var_2"))))
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "findi_1"))),
                              Ident («namespace».Short (implode (lit "v6")))],
                          Ident («namespace».Short (implode (lit "v22")))]]),
                (Pcon (some («namespace».Short (implode (lit "App"))))
                    [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                  Con (some («namespace».Short (implode (lit "App_1"))))
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "findi_1"))),
                              Ident («namespace».Short (implode (lit "v9")))],
                          App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  Ident («namespace».Short (implode (lit "fst")))],
                              Ident («namespace».Short (implode (lit "v21")))]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Fun (implode (lit "v7"))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "to_ce"))),
                                            Ident («namespace».Short (implode (lit "v21")))],
                                        Ident («namespace».Short (implode (lit "v22")))],
                                    Ident («namespace».Short (implode (lit "v7")))])],
                          Ident («namespace».Short (implode (lit "v8")))]]),
                (Pcon (some («namespace».Short (implode (lit "If"))))
                    [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  Con (some («namespace».Short (implode (lit "If_1"))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "to_ce"))),
                                  Ident («namespace».Short (implode (lit "v21")))],
                              Ident («namespace».Short (implode (lit "v22")))],
                          Ident («namespace».Short (implode (lit "v12")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "to_ce"))),
                                  Ident («namespace».Short (implode (lit "v21")))],
                              Ident («namespace».Short (implode (lit "v22")))],
                          Ident («namespace».Short (implode (lit "v11")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "to_ce"))),
                                  Ident («namespace».Short (implode (lit "v21")))],
                              Ident («namespace».Short (implode (lit "v22")))],
                          Ident («namespace».Short (implode (lit "v10")))]]),
                (Pcon (some («namespace».Short (implode (lit "Let"))))
                    [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                  Con (some («namespace».Short (implode (lit "Let_1"))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "to_ce"))),
                                  Ident («namespace».Short (implode (lit "v21")))],
                              Ident («namespace».Short (implode (lit "v22")))],
                          Ident («namespace».Short (implode (lit "v14")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "to_ce"))),
                                  Ident («namespace».Short (implode (lit "v21")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v15"))),
                                  Ident («namespace».Short (implode (lit "v22")))]],
                          Ident («namespace».Short (implode (lit "v13")))]]),
                (Pcon (some («namespace».Short (implode (lit "Uop"))))
                    [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                  Con (some («namespace».Short (implode (lit "Monop"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "monop"))),
                          Ident («namespace».Short (implode (lit "v17")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "to_ce"))),
                                  Ident («namespace».Short (implode (lit "v21")))],
                              Ident («namespace».Short (implode (lit "v22")))],
                          Ident («namespace».Short (implode (lit "v16")))]]),
                (Pcon (some («namespace».Short (implode (lit "Binop"))))
                    [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                  Con (some («namespace».Short (implode (lit "Binop_1"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "binop"))),
                          Ident («namespace».Short (implode (lit "v20")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "to_ce"))),
                                  Ident («namespace».Short (implode (lit "v21")))],
                              Ident («namespace».Short (implode (lit "v22")))],
                          Ident («namespace».Short (implode (lit "v19")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "to_ce"))),
                                  Ident («namespace».Short (implode (lit "v21")))],
                              Ident («namespace».Short (implode (lit "v22")))],
                          Ident («namespace».Short (implode (lit "v18")))]])])))]
    (implode (lit "to_ce"))

/- HOL4: candle_kernelProg_env_50 = write «to_ce» to_ce_v candle_kernelProg_env_49 -/
def candle_kernelProg_env_50 : sem_env v := write (implode (lit "to_ce")) to_ce_v candle_kernelProg_env_49

/- HOL4: compile_to_ce_v =
  Closure
    (merge_env candle_kernelProg_env_50
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v3»))
              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «to_ce»); Var (Short «v5»)];
                      App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v2»)]]; Var (Short «v1»)])])])) -/
def compile_to_ce_v : v :=
  Closure
    (merge_env candle_kernelProg_env_50
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "to_ce"))),
                              Ident («namespace».Short (implode (lit "v5")))],
                          App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                              Ident («namespace».Short (implode (lit "v2")))]],
                      Ident («namespace».Short (implode (lit "v1")))])])]))

/- HOL4: candle_kernelProg_env_51 = write «compile_to_ce» compile_to_ce_v candle_kernelProg_env_50 -/
def candle_kernelProg_env_51 : sem_env v :=
  write (implode (lit "compile_to_ce")) compile_to_ce_v candle_kernelProg_env_50

/- HOL4: build_funs_v =
  Closure
    (merge_env candle_kernelProg_env_51
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v1»
    (App VfromList
       [App Opapp
          [App Opapp [Var (Long «List» (Short «map»)); App Opapp [Var (Short «compile_to_ce»); Var (Short «v1»)]];
           Var (Short «v1»)]]) -/
def build_funs_v : v :=
  Closure
    (merge_env candle_kernelProg_env_51
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v1"))
    (App VfromList
      [App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "compile_to_ce"))),
                    Ident («namespace».Short (implode (lit "v1")))]],
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: candle_kernelProg_env_52 = write «build_funs» build_funs_v candle_kernelProg_env_51 -/
def candle_kernelProg_env_52 : sem_env v :=
  write (implode (lit "build_funs")) build_funs_v candle_kernelProg_env_51

/- HOL4: env_lookup_v =
  Recclosure
    (merge_env candle_kernelProg_env_52
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    [(«env_lookup»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Num_1»)) [Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Var (Short «v2»))
               (App Opapp
                  [App Opapp [Var (Short «env_lookup»); App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                   Var (Short «v1»)]))]))] «env_lookup» -/
def env_lookup_v : v :=
  Recclosure
    (merge_env candle_kernelProg_env_52
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    [(implode (lit "env_lookup"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Num_1")))) [Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                  (Ident («namespace».Short (implode (lit "v2"))))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "env_lookup"))),
                          App (Arith ast.Sub IntT)
                            [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]],
                      Ident («namespace».Short (implode (lit "v1")))]))]))]
    (implode (lit "env_lookup"))

/- HOL4: candle_kernelProg_env_53 = write «env_lookup» env_lookup_v candle_kernelProg_env_52 -/
def candle_kernelProg_env_53 : sem_env v :=
  write (implode (lit "env_lookup")) env_lookup_v candle_kernelProg_env_52

/- HOL4: get_code_v =
  Closure
    (merge_env candle_kernelProg_env_53
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    «v1»
    (Fun «v2»
       (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); App Vlength [Var (Short «v2»)]])
          (App Vsub [Var (Short «v2»); Var (Short «v1»)])
          (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «timeout»)])))) -/
def get_code_v : v :=
  Closure
    (merge_env candle_kernelProg_env_53
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (If
        (App (Test (Compare Lt) IntT)
          [Ident («namespace».Short (implode (lit "v1"))),
            App Vlength [Ident («namespace».Short (implode (lit "v2")))]])
        (App Vsub [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])
        (Raise (Con (some («namespace».Short (implode (lit "Failure")))) [Lit (StrLit (implode (lit "timeout")))]))))

/- HOL4: candle_kernelProg_env_54 = write «get_code» get_code_v candle_kernelProg_env_53 -/
def candle_kernelProg_env_54 : sem_env v :=
  write (implode (lit "get_code")) get_code_v candle_kernelProg_env_53

/- HOL4: exec_list_v =
  Recclosure
    (merge_env candle_kernelProg_env_54
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    [(«exec»,«v25»,
      Fun «v26»
        (Fun «v27»
           (Fun «v28»
              (Mat (Var (Short «v28»))
                 [(Pcon (SOME (Short «Const_1»)) (MAP Pvar [«v1»]),Con (SOME (Short «Num_1»)) [Var (Short «v1»)]);
                  (Pcon (SOME (Short «Var_2»)) (MAP Pvar [«v2»]),
                   App Opapp [App Opapp [Var (Short «env_lookup»); Var (Short «v2»)]; Var (Short «v26»)]);
                  (Pcon (SOME (Short «Monop»)) (MAP Pvar [«v5»; «v4»]),
                   Let (SOME «v3»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v25»)]; Var (Short «v26»)];
                            Var (Short «v27»)]; Var (Short «v4»)]) (App Opapp [Var (Short «v5»); Var (Short «v3»)]));
                  (Pcon (SOME (Short «Binop_1»)) (MAP Pvar [«v10»; «v9»; «v8»]),
                   Let (SOME «v7»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v25»)]; Var (Short «v26»)];
                            Var (Short «v27»)]; Var (Short «v9»)])
                     (Let (SOME «v6»)
                        (App Opapp
                           [App Opapp
                              [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v25»)]; Var (Short «v26»)];
                               Var (Short «v27»)]; Var (Short «v8»)])
                        (App Opapp [App Opapp [Var (Short «v10»); Var (Short «v7»)]; Var (Short «v6»)])));
                  (Pcon (SOME (Short «App_1»)) (MAP Pvar [«v14»; «v13»]),
                   If (App (Test Equal IntT) [Var (Short «v27»); Lit (IntLit 0)])
                     (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «timeout»)]))
                     (Let (SOME «v12»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [App Opapp [Var (Short «exec_list»); Var (Short «v25»)]; Var (Short «v26»)];
                                  Var (Short «v27»)]; Var (Short «v13»)]; Con (SOME (Short «[]»)) []])
                        (Let (SOME «v11»)
                           (App Opapp [App Opapp [Var (Short «get_code»); Var (Short «v14»)]; Var (Short «v25»)])
                           (App Opapp
                              [App Opapp
                                 [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v25»)]; Var (Short «v12»)];
                                  App (Arith Sub IntT) [Var (Short «v27»); Lit (IntLit 1)]]; Var (Short «v11»)]))));
                  (Pcon (SOME (Short «If_1»)) (MAP Pvar [«v21»; «v20»; «v19»]),
                   Let (SOME «v18»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v25»)]; Var (Short «v26»)];
                            Var (Short «v27»)]; Var (Short «v21»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v25»)]; Var (Short «v26»)];
                            Var (Short «v27»)];
                         Mat (Var (Short «v18»))
                           [(Pcon (SOME (Short «Num_1»)) (MAP Pvar [«v15»]),
                             If (App (Test Equal IntT) [Var (Short «v15»); Lit (IntLit 0)]) (Var (Short «v19»))
                               (Var (Short «v20»)));
                            (Pcon (SOME (Short «Pair_1»)) (MAP Pvar [«v17»; «v16»]),Var (Short «v19»))]]));
                  (Pcon (SOME (Short «Let_1»)) (MAP Pvar [«v24»; «v23»]),
                   If (App (Test Equal IntT) [Var (Short «v27»); Lit (IntLit 0)])
                     (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «timeout»)]))
                     (Let (SOME «v22»)
                        (App Opapp
                           [App Opapp
                              [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v25»)]; Var (Short «v26»)];
                               Var (Short «v27»)]; Var (Short «v24»)])
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «exec»); Var (Short «v25»)];
                                  Con (SOME (Short «::»)) [Var (Short «v22»); Var (Short «v26»)]];
                               App (Arith Sub IntT) [Var (Short «v27»); Lit (IntLit 1)]]; Var (Short «v23»)])))]))));
     («exec_list»,«v4»,
      Fun «v5»
        (Fun «v6»
           (Fun «v7»
              (Fun «v8»
                 (Mat (Var (Short «v7»))
                    [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Var (Short «v8»));
                     (Pcon (SOME (Short «::»)) (MAP Pvar [«v3»; «v2»]),
                      Let (SOME «v1»)
                        (App Opapp
                           [App Opapp
                              [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v4»)]; Var (Short «v5»)];
                               Var (Short «v6»)]; Var (Short «v3»)])
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [App Opapp [Var (Short «exec_list»); Var (Short «v4»)]; Var (Short «v5»)];
                                  Var (Short «v6»)]; Var (Short «v2»)];
                            Con (SOME (Short «::»)) [Var (Short «v1»); Var (Short «v8»)]]))])))))] «exec_list» -/
def exec_list_v : v :=
  Recclosure
    (merge_env candle_kernelProg_env_54
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    [(implode (lit "exec"), implode (lit "v25"),
        Fun (implode (lit "v26"))
          (Fun (implode (lit "v27"))
            (Fun (implode (lit "v28"))
              (Mat (Ident («namespace».Short (implode (lit "v28"))))
                [(Pcon (some («namespace».Short (implode (lit "Const_1")))) (MAP Pvar [implode (lit "v1")]),
                    Con (some («namespace».Short (implode (lit "Num_1"))))
                      [Ident («namespace».Short (implode (lit "v1")))]),
                  (Pcon (some («namespace».Short (implode (lit "Var_2")))) (MAP Pvar [implode (lit "v2")]),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "env_lookup"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v26")))]),
                  (Pcon (some («namespace».Short (implode (lit "Monop"))))
                      (MAP Pvar [implode (lit "v5"), implode (lit "v4")]),
                    Let (some (implode (lit "v3")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "exec"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v27")))],
                          Ident («namespace».Short (implode (lit "v4")))])
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v5"))),
                          Ident («namespace».Short (implode (lit "v3")))])),
                  (Pcon (some («namespace».Short (implode (lit "Binop_1"))))
                      (MAP Pvar [implode (lit "v10"), implode (lit "v9"), implode (lit "v8")]),
                    Let (some (implode (lit "v7")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "exec"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v27")))],
                          Ident («namespace».Short (implode (lit "v9")))])
                      (Let (some (implode (lit "v6")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "exec"))),
                                        Ident («namespace».Short (implode (lit "v25")))],
                                    Ident («namespace».Short (implode (lit "v26")))],
                                Ident («namespace».Short (implode (lit "v27")))],
                            Ident («namespace».Short (implode (lit "v8")))])
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "v10"))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            Ident («namespace».Short (implode (lit "v6")))]))),
                  (Pcon (some («namespace».Short (implode (lit "App_1"))))
                      (MAP Pvar [implode (lit "v14"), implode (lit "v13")]),
                    If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v27"))), Lit (IntLit (int_of_num 0))])
                      (Raise
                        (Con (some («namespace».Short (implode (lit "Failure"))))
                          [Lit (StrLit (implode (lit "timeout")))]))
                      (Let (some (implode (lit "v12")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "exec_list"))),
                                            Ident («namespace».Short (implode (lit "v25")))],
                                        Ident («namespace».Short (implode (lit "v26")))],
                                    Ident («namespace».Short (implode (lit "v27")))],
                                Ident («namespace».Short (implode (lit "v13")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []])
                        (Let (some (implode (lit "v11")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "get_code"))),
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v25")))])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "exec"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      Ident («namespace».Short (implode (lit "v12")))],
                                  App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v27"))), Lit (IntLit (int_of_num 1))]],
                              Ident («namespace».Short (implode (lit "v11")))])))),
                  (Pcon (some («namespace».Short (implode (lit "If_1"))))
                      (MAP Pvar [implode (lit "v21"), implode (lit "v20"), implode (lit "v19")]),
                    Let (some (implode (lit "v18")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "exec"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v27")))],
                          Ident («namespace».Short (implode (lit "v21")))])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "exec"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v27")))],
                          Mat (Ident («namespace».Short (implode (lit "v18"))))
                            [(Pcon (some («namespace».Short (implode (lit "Num_1")))) (MAP Pvar [implode (lit "v15")]),
                                If
                                  (App (Test ast.Equal IntT)
                                    [Ident («namespace».Short (implode (lit "v15"))), Lit (IntLit (int_of_num 0))])
                                  (Ident («namespace».Short (implode (lit "v19"))))
                                  (Ident («namespace».Short (implode (lit "v20"))))),
                              (Pcon (some («namespace».Short (implode (lit "Pair_1"))))
                                  (MAP Pvar [implode (lit "v17"), implode (lit "v16")]),
                                Ident («namespace».Short (implode (lit "v19"))))]])),
                  (Pcon (some («namespace».Short (implode (lit "Let_1"))))
                      (MAP Pvar [implode (lit "v24"), implode (lit "v23")]),
                    If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v27"))), Lit (IntLit (int_of_num 0))])
                      (Raise
                        (Con (some («namespace».Short (implode (lit "Failure"))))
                          [Lit (StrLit (implode (lit "timeout")))]))
                      (Let (some (implode (lit "v22")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "exec"))),
                                        Ident («namespace».Short (implode (lit "v25")))],
                                    Ident («namespace».Short (implode (lit "v26")))],
                                Ident («namespace».Short (implode (lit "v27")))],
                            Ident («namespace».Short (implode (lit "v24")))])
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "exec"))),
                                        Ident («namespace».Short (implode (lit "v25")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v22"))),
                                        Ident («namespace».Short (implode (lit "v26")))]],
                                App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v27"))), Lit (IntLit (int_of_num 1))]],
                            Ident («namespace».Short (implode (lit "v23")))])))])))),
      (implode (lit "exec_list"), implode (lit "v4"),
        Fun (implode (lit "v5"))
          (Fun (implode (lit "v6"))
            (Fun (implode (lit "v7"))
              (Fun (implode (lit "v8"))
                (Mat (Ident («namespace».Short (implode (lit "v7"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) (MAP Pvar []),
                      Ident («namespace».Short (implode (lit "v8")))),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        (MAP Pvar [implode (lit "v3"), implode (lit "v2")]),
                      Let (some (implode (lit "v1")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "exec"))),
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v5")))],
                                Ident («namespace».Short (implode (lit "v6")))],
                            Ident («namespace».Short (implode (lit "v3")))])
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "exec_list"))),
                                            Ident («namespace».Short (implode (lit "v4")))],
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v2")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v1"))),
                                Ident («namespace».Short (implode (lit "v8")))]]))])))))]
    (implode (lit "exec_list"))

/- HOL4: exec_v =
  Recclosure
    (merge_env candle_kernelProg_env_54
       (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
             (merge_env ml_hol_kernel_funsProg_env_118
                (merge_env ml_hol_kernel_funsProg_env_115
                   (merge_env ml_hol_kernel_funsProg_env_114
                      (merge_env ml_hol_kernel_funsProg_env_103
                         (merge_env ml_hol_kernel_funsProg_env_100
                            (merge_env ml_hol_kernel_funsProg_env_99
                               (merge_env ml_hol_kernel_funsProg_env_98
                                  (merge_env ml_hol_kernel_funsProg_env_93
                                     (merge_env ml_hol_kernel_funsProg_env_91
                                        (merge_env ml_hol_kernel_funsProg_env_90
                                           (merge_env ml_hol_kernel_funsProg_env_87
                                              (merge_env ml_hol_kernel_funsProg_env_83
                                                 (merge_env ml_hol_kernel_funsProg_env_76
                                                    (merge_env ml_hol_kernel_funsProg_env_64
                                                       (merge_env ml_hol_kernel_funsProg_env_52
                                                          (merge_env ml_hol_kernel_funsProg_env_49
                                                             (merge_env ml_hol_kernel_funsProg_env_48
                                                                (merge_env ml_hol_kernel_funsProg_env_41
                                                                   (merge_env ml_hol_kernel_funsProg_env_34
                                                                      (merge_env ml_hol_kernel_funsProg_env_29
                                                                         (merge_env ml_hol_kernel_funsProg_env_26
                                                                            (merge_env ml_hol_kernel_funsProg_env_25
                                                                               (merge_env ml_hol_kernel_funsProg_env_23
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_20
                                                                                     (merge_env empty_env
                                                                                        (merge_env
                                                                                           ml_hol_kernel_funsProg_env_4
                                                                                           init_env)))))))))))))))))))))))))))))
    [(«exec»,«v25»,
      Fun «v26»
        (Fun «v27»
           (Fun «v28»
              (Mat (Var (Short «v28»))
                 [(Pcon (SOME (Short «Const_1»)) (MAP Pvar [«v1»]),Con (SOME (Short «Num_1»)) [Var (Short «v1»)]);
                  (Pcon (SOME (Short «Var_2»)) (MAP Pvar [«v2»]),
                   App Opapp [App Opapp [Var (Short «env_lookup»); Var (Short «v2»)]; Var (Short «v26»)]);
                  (Pcon (SOME (Short «Monop»)) (MAP Pvar [«v5»; «v4»]),
                   Let (SOME «v3»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v25»)]; Var (Short «v26»)];
                            Var (Short «v27»)]; Var (Short «v4»)]) (App Opapp [Var (Short «v5»); Var (Short «v3»)]));
                  (Pcon (SOME (Short «Binop_1»)) (MAP Pvar [«v10»; «v9»; «v8»]),
                   Let (SOME «v7»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v25»)]; Var (Short «v26»)];
                            Var (Short «v27»)]; Var (Short «v9»)])
                     (Let (SOME «v6»)
                        (App Opapp
                           [App Opapp
                              [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v25»)]; Var (Short «v26»)];
                               Var (Short «v27»)]; Var (Short «v8»)])
                        (App Opapp [App Opapp [Var (Short «v10»); Var (Short «v7»)]; Var (Short «v6»)])));
                  (Pcon (SOME (Short «App_1»)) (MAP Pvar [«v14»; «v13»]),
                   If (App (Test Equal IntT) [Var (Short «v27»); Lit (IntLit 0)])
                     (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «timeout»)]))
                     (Let (SOME «v12»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [App Opapp [Var (Short «exec_list»); Var (Short «v25»)]; Var (Short «v26»)];
                                  Var (Short «v27»)]; Var (Short «v13»)]; Con (SOME (Short «[]»)) []])
                        (Let (SOME «v11»)
                           (App Opapp [App Opapp [Var (Short «get_code»); Var (Short «v14»)]; Var (Short «v25»)])
                           (App Opapp
                              [App Opapp
                                 [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v25»)]; Var (Short «v12»)];
                                  App (Arith Sub IntT) [Var (Short «v27»); Lit (IntLit 1)]]; Var (Short «v11»)]))));
                  (Pcon (SOME (Short «If_1»)) (MAP Pvar [«v21»; «v20»; «v19»]),
                   Let (SOME «v18»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v25»)]; Var (Short «v26»)];
                            Var (Short «v27»)]; Var (Short «v21»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v25»)]; Var (Short «v26»)];
                            Var (Short «v27»)];
                         Mat (Var (Short «v18»))
                           [(Pcon (SOME (Short «Num_1»)) (MAP Pvar [«v15»]),
                             If (App (Test Equal IntT) [Var (Short «v15»); Lit (IntLit 0)]) (Var (Short «v19»))
                               (Var (Short «v20»)));
                            (Pcon (SOME (Short «Pair_1»)) (MAP Pvar [«v17»; «v16»]),Var (Short «v19»))]]));
                  (Pcon (SOME (Short «Let_1»)) (MAP Pvar [«v24»; «v23»]),
                   If (App (Test Equal IntT) [Var (Short «v27»); Lit (IntLit 0)])
                     (Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «timeout»)]))
                     (Let (SOME «v22»)
                        (App Opapp
                           [App Opapp
                              [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v25»)]; Var (Short «v26»)];
                               Var (Short «v27»)]; Var (Short «v24»)])
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «exec»); Var (Short «v25»)];
                                  Con (SOME (Short «::»)) [Var (Short «v22»); Var (Short «v26»)]];
                               App (Arith Sub IntT) [Var (Short «v27»); Lit (IntLit 1)]]; Var (Short «v23»)])))]))));
     («exec_list»,«v4»,
      Fun «v5»
        (Fun «v6»
           (Fun «v7»
              (Fun «v8»
                 (Mat (Var (Short «v7»))
                    [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Var (Short «v8»));
                     (Pcon (SOME (Short «::»)) (MAP Pvar [«v3»; «v2»]),
                      Let (SOME «v1»)
                        (App Opapp
                           [App Opapp
                              [App Opapp [App Opapp [Var (Short «exec»); Var (Short «v4»)]; Var (Short «v5»)];
                               Var (Short «v6»)]; Var (Short «v3»)])
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [App Opapp [Var (Short «exec_list»); Var (Short «v4»)]; Var (Short «v5»)];
                                  Var (Short «v6»)]; Var (Short «v2»)];
                            Con (SOME (Short «::»)) [Var (Short «v1»); Var (Short «v8»)]]))])))))] «exec» -/
def exec_v : v :=
  Recclosure
    (merge_env candle_kernelProg_env_54
      (merge_env candle_kernelProg_env_4
        (merge_env candle_kernelProg_env_3
          (merge_env ml_hol_kernel_funsProg_env_118
            (merge_env ml_hol_kernel_funsProg_env_115
              (merge_env ml_hol_kernel_funsProg_env_114
                (merge_env ml_hol_kernel_funsProg_env_103
                  (merge_env ml_hol_kernel_funsProg_env_100
                    (merge_env ml_hol_kernel_funsProg_env_99
                      (merge_env ml_hol_kernel_funsProg_env_98
                        (merge_env ml_hol_kernel_funsProg_env_93
                          (merge_env ml_hol_kernel_funsProg_env_91
                            (merge_env ml_hol_kernel_funsProg_env_90
                              (merge_env ml_hol_kernel_funsProg_env_87
                                (merge_env ml_hol_kernel_funsProg_env_83
                                  (merge_env ml_hol_kernel_funsProg_env_76
                                    (merge_env ml_hol_kernel_funsProg_env_64
                                      (merge_env ml_hol_kernel_funsProg_env_52
                                        (merge_env ml_hol_kernel_funsProg_env_49
                                          (merge_env ml_hol_kernel_funsProg_env_48
                                            (merge_env ml_hol_kernel_funsProg_env_41
                                              (merge_env ml_hol_kernel_funsProg_env_34
                                                (merge_env ml_hol_kernel_funsProg_env_29
                                                  (merge_env ml_hol_kernel_funsProg_env_26
                                                    (merge_env ml_hol_kernel_funsProg_env_25
                                                      (merge_env ml_hol_kernel_funsProg_env_23
                                                        (merge_env ml_hol_kernel_funsProg_env_20
                                                          (merge_env empty_env
                                                            (merge_env ml_hol_kernel_funsProg_env_4
                                                              init_env)))))))))))))))))))))))))))))
    [(implode (lit "exec"), implode (lit "v25"),
        Fun (implode (lit "v26"))
          (Fun (implode (lit "v27"))
            (Fun (implode (lit "v28"))
              (Mat (Ident («namespace».Short (implode (lit "v28"))))
                [(Pcon (some («namespace».Short (implode (lit "Const_1")))) (MAP Pvar [implode (lit "v1")]),
                    Con (some («namespace».Short (implode (lit "Num_1"))))
                      [Ident («namespace».Short (implode (lit "v1")))]),
                  (Pcon (some («namespace».Short (implode (lit "Var_2")))) (MAP Pvar [implode (lit "v2")]),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "env_lookup"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v26")))]),
                  (Pcon (some («namespace».Short (implode (lit "Monop"))))
                      (MAP Pvar [implode (lit "v5"), implode (lit "v4")]),
                    Let (some (implode (lit "v3")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "exec"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v27")))],
                          Ident («namespace».Short (implode (lit "v4")))])
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v5"))),
                          Ident («namespace».Short (implode (lit "v3")))])),
                  (Pcon (some («namespace».Short (implode (lit "Binop_1"))))
                      (MAP Pvar [implode (lit "v10"), implode (lit "v9"), implode (lit "v8")]),
                    Let (some (implode (lit "v7")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "exec"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v27")))],
                          Ident («namespace».Short (implode (lit "v9")))])
                      (Let (some (implode (lit "v6")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "exec"))),
                                        Ident («namespace».Short (implode (lit "v25")))],
                                    Ident («namespace».Short (implode (lit "v26")))],
                                Ident («namespace».Short (implode (lit "v27")))],
                            Ident («namespace».Short (implode (lit "v8")))])
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "v10"))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            Ident («namespace».Short (implode (lit "v6")))]))),
                  (Pcon (some («namespace».Short (implode (lit "App_1"))))
                      (MAP Pvar [implode (lit "v14"), implode (lit "v13")]),
                    If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v27"))), Lit (IntLit (int_of_num 0))])
                      (Raise
                        (Con (some («namespace».Short (implode (lit "Failure"))))
                          [Lit (StrLit (implode (lit "timeout")))]))
                      (Let (some (implode (lit "v12")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "exec_list"))),
                                            Ident («namespace».Short (implode (lit "v25")))],
                                        Ident («namespace».Short (implode (lit "v26")))],
                                    Ident («namespace».Short (implode (lit "v27")))],
                                Ident («namespace».Short (implode (lit "v13")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []])
                        (Let (some (implode (lit "v11")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "get_code"))),
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v25")))])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "exec"))),
                                          Ident («namespace».Short (implode (lit "v25")))],
                                      Ident («namespace».Short (implode (lit "v12")))],
                                  App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v27"))), Lit (IntLit (int_of_num 1))]],
                              Ident («namespace».Short (implode (lit "v11")))])))),
                  (Pcon (some («namespace».Short (implode (lit "If_1"))))
                      (MAP Pvar [implode (lit "v21"), implode (lit "v20"), implode (lit "v19")]),
                    Let (some (implode (lit "v18")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "exec"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v27")))],
                          Ident («namespace».Short (implode (lit "v21")))])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "exec"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Ident («namespace».Short (implode (lit "v27")))],
                          Mat (Ident («namespace».Short (implode (lit "v18"))))
                            [(Pcon (some («namespace».Short (implode (lit "Num_1")))) (MAP Pvar [implode (lit "v15")]),
                                If
                                  (App (Test ast.Equal IntT)
                                    [Ident («namespace».Short (implode (lit "v15"))), Lit (IntLit (int_of_num 0))])
                                  (Ident («namespace».Short (implode (lit "v19"))))
                                  (Ident («namespace».Short (implode (lit "v20"))))),
                              (Pcon (some («namespace».Short (implode (lit "Pair_1"))))
                                  (MAP Pvar [implode (lit "v17"), implode (lit "v16")]),
                                Ident («namespace».Short (implode (lit "v19"))))]])),
                  (Pcon (some («namespace».Short (implode (lit "Let_1"))))
                      (MAP Pvar [implode (lit "v24"), implode (lit "v23")]),
                    If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v27"))), Lit (IntLit (int_of_num 0))])
                      (Raise
                        (Con (some («namespace».Short (implode (lit "Failure"))))
                          [Lit (StrLit (implode (lit "timeout")))]))
                      (Let (some (implode (lit "v22")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "exec"))),
                                        Ident («namespace».Short (implode (lit "v25")))],
                                    Ident («namespace».Short (implode (lit "v26")))],
                                Ident («namespace».Short (implode (lit "v27")))],
                            Ident («namespace».Short (implode (lit "v24")))])
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "exec"))),
                                        Ident («namespace».Short (implode (lit "v25")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v22"))),
                                        Ident («namespace».Short (implode (lit "v26")))]],
                                App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v27"))), Lit (IntLit (int_of_num 1))]],
                            Ident («namespace».Short (implode (lit "v23")))])))])))),
      (implode (lit "exec_list"), implode (lit "v4"),
        Fun (implode (lit "v5"))
          (Fun (implode (lit "v6"))
            (Fun (implode (lit "v7"))
              (Fun (implode (lit "v8"))
                (Mat (Ident («namespace».Short (implode (lit "v7"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) (MAP Pvar []),
                      Ident («namespace».Short (implode (lit "v8")))),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        (MAP Pvar [implode (lit "v3"), implode (lit "v2")]),
                      Let (some (implode (lit "v1")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "exec"))),
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v5")))],
                                Ident («namespace».Short (implode (lit "v6")))],
                            Ident («namespace».Short (implode (lit "v3")))])
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "exec_list"))),
                                            Ident («namespace».Short (implode (lit "v4")))],
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v2")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v1"))),
                                Ident («namespace».Short (implode (lit "v8")))]]))])))))]
    (implode (lit "exec"))

/- HOL4: candle_kernelProg_env_55 = write «exec» exec_v (write «exec_list» exec_list_v candle_kernelProg_env_54) -/
def candle_kernelProg_env_55 : sem_env v :=
  write (implode (lit "exec")) exec_v (write (implode (lit "exec_list")) exec_list_v candle_kernelProg_env_54)

/- HOL4: compute_add_v =
  Closure
    (merge_env empty_env
       (merge_env candle_kernelProg_env_55
          (merge_env candle_kernelProg_env_4
             (merge_env candle_kernelProg_env_3
                (merge_env ml_hol_kernel_funsProg_env_118
                   (merge_env ml_hol_kernel_funsProg_env_115
                      (merge_env ml_hol_kernel_funsProg_env_114
                         (merge_env ml_hol_kernel_funsProg_env_103
                            (merge_env ml_hol_kernel_funsProg_env_100
                               (merge_env ml_hol_kernel_funsProg_env_99
                                  (merge_env ml_hol_kernel_funsProg_env_98
                                     (merge_env ml_hol_kernel_funsProg_env_93
                                        (merge_env ml_hol_kernel_funsProg_env_91
                                           (merge_env ml_hol_kernel_funsProg_env_90
                                              (merge_env ml_hol_kernel_funsProg_env_87
                                                 (merge_env ml_hol_kernel_funsProg_env_83
                                                    (merge_env ml_hol_kernel_funsProg_env_76
                                                       (merge_env ml_hol_kernel_funsProg_env_64
                                                          (merge_env ml_hol_kernel_funsProg_env_52
                                                             (merge_env ml_hol_kernel_funsProg_env_49
                                                                (merge_env ml_hol_kernel_funsProg_env_48
                                                                   (merge_env ml_hol_kernel_funsProg_env_41
                                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                                         (merge_env ml_hol_kernel_funsProg_env_29
                                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                                               (merge_env ml_hol_kernel_funsProg_env_25
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_23
                                                                                     (merge_env
                                                                                        ml_hol_kernel_funsProg_env_20
                                                                                        (merge_env empty_env
                                                                                           (merge_env
                                                                                              ml_hol_kernel_funsProg_env_4
                                                                                              init_env))))))))))))))))))))))))))))))
    «v8»
    (Fun «v9»
       (Let NONE (Assert (Var (Short «v8»)) (ListA (ConsA (Short «Sequent»))))
          (Let NONE (Assert (Var (Short «v9»)) (ConsA (Short «Const»)))
             (If (App (Arith Not BoolT) [App Opapp [Var (Short «compute_init»); Var (Short «v8»)]])
                (Raise
                   (Con (SOME (Short «Failure»))
                      [Lit (StrLit «compute_add: wrong theorems provided for initialization»)]))
                (Handle
                   (Let (SOME «v7»)
                      (App Opapp
                         [App Opapp
                            [Var (Short «dest_binary»);
                             Con (SOME (Short «Const»))
                               [Lit (StrLit «+»);
                                Con (SOME (Short «Tyapp»))
                                  [Lit (StrLit «fun»);
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Tyapp»)) [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Short «Tyapp»))
                                           [Lit (StrLit «fun»);
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Short «Tyapp»))
                                                 [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Short «Tyapp»))
                                                    [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                                                  Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]]];
                          Var (Short «v9»)])
                      (Mat (Var (Short «v7»))
                         [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                           Let (SOME «v4») (App Opapp [Var (Short «dest_numeral»); Var (Short «v6»)])
                             (Let (SOME «v3») (App Opapp [Var (Short «dest_numeral»); Var (Short «v5»)])
                                (Let (SOME «v2»)
                                   (App Opapp
                                      [Var (Short «num2bit»); App (Arith Add IntT) [Var (Short «v4»); Var (Short «v3»)]])
                                   (Let (SOME «v1»)
                                      (App Opapp
                                         [Var (Short «mk_eq»);
                                          Con NONE
                                            [Var (Short «v9»);
                                             Con (SOME (Short «Comb»))
                                               [Con (SOME (Short «Const»))
                                                  [Lit (StrLit «NUMERAL»);
                                                   Con (SOME (Short «Tyapp»))
                                                     [Lit (StrLit «fun»);
                                                      Con (SOME (Short «::»))
                                                        [Con (SOME (Short «Tyapp»))
                                                           [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                                                         Con (SOME (Short «::»))
                                                           [Con (SOME (Short «Tyapp»))
                                                              [Lit (StrLit «num»); Con (SOME (Short «[]»)) []];
                                                            Con (SOME (Short «[]»)) []]]]]; Var (Short «v2»)]]])
                                      (Con (SOME (Short «Sequent»)) [Con (SOME (Short «[]»)) []; Var (Short «v1»)])))))]))
                   [(Pvar «v»,Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «compute_add»)]))]))))) -/
def compute_add_v : v :=
  Closure
    (merge_env empty_env
      (merge_env candle_kernelProg_env_55
        (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
            (merge_env ml_hol_kernel_funsProg_env_118
              (merge_env ml_hol_kernel_funsProg_env_115
                (merge_env ml_hol_kernel_funsProg_env_114
                  (merge_env ml_hol_kernel_funsProg_env_103
                    (merge_env ml_hol_kernel_funsProg_env_100
                      (merge_env ml_hol_kernel_funsProg_env_99
                        (merge_env ml_hol_kernel_funsProg_env_98
                          (merge_env ml_hol_kernel_funsProg_env_93
                            (merge_env ml_hol_kernel_funsProg_env_91
                              (merge_env ml_hol_kernel_funsProg_env_90
                                (merge_env ml_hol_kernel_funsProg_env_87
                                  (merge_env ml_hol_kernel_funsProg_env_83
                                    (merge_env ml_hol_kernel_funsProg_env_76
                                      (merge_env ml_hol_kernel_funsProg_env_64
                                        (merge_env ml_hol_kernel_funsProg_env_52
                                          (merge_env ml_hol_kernel_funsProg_env_49
                                            (merge_env ml_hol_kernel_funsProg_env_48
                                              (merge_env ml_hol_kernel_funsProg_env_41
                                                (merge_env ml_hol_kernel_funsProg_env_34
                                                  (merge_env ml_hol_kernel_funsProg_env_29
                                                    (merge_env ml_hol_kernel_funsProg_env_26
                                                      (merge_env ml_hol_kernel_funsProg_env_25
                                                        (merge_env ml_hol_kernel_funsProg_env_23
                                                          (merge_env ml_hol_kernel_funsProg_env_20
                                                            (merge_env empty_env
                                                              (merge_env ml_hol_kernel_funsProg_env_4
                                                                init_env))))))))))))))))))))))))))))))
    (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Let none
        (Assert (Ident («namespace».Short (implode (lit "v8"))))
          (ListA (ConsA («namespace».Short (implode (lit "Sequent"))))))
        (Let none
          (Assert (Ident («namespace».Short (implode (lit "v9")))) (ConsA («namespace».Short (implode (lit "Const")))))
          (If
            (App (Arith ast.Not BoolT)
              [App Opapp
                  [Ident («namespace».Short (implode (lit "compute_init"))),
                    Ident («namespace».Short (implode (lit "v8")))]])
            (Raise
              (Con (some («namespace».Short (implode (lit "Failure"))))
                [Lit (StrLit (implode (lit "compute_add: wrong theorems provided for initialization")))]))
            (Handle
              (Let (some (implode (lit "v7")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "dest_binary"))),
                        Con (some («namespace».Short (implode (lit "Const"))))
                          [Lit (StrLit (implode (lit "+"))),
                            Con (some («namespace».Short (implode (lit "Tyapp"))))
                              [Lit (StrLit (implode (lit "fun"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                      [Lit (StrLit (implode (lit "num"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                          [Lit (StrLit (implode (lit "fun"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                  [Lit (StrLit (implode (lit "num"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                      [Lit (StrLit (implode (lit "num"))),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                    Ident («namespace».Short (implode (lit "v9")))])
                (Mat (Ident («namespace».Short (implode (lit "v7"))))
                  [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                      Let (some (implode (lit "v4")))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "dest_numeral"))),
                            Ident («namespace».Short (implode (lit "v6")))])
                        (Let (some (implode (lit "v3")))
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "dest_numeral"))),
                              Ident («namespace».Short (implode (lit "v5")))])
                          (Let (some (implode (lit "v2")))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "num2bit"))),
                                App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v4"))),
                                    Ident («namespace».Short (implode (lit "v3")))]])
                            (Let (some (implode (lit "v1")))
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "mk_eq"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v9"))),
                                      Con (some («namespace».Short (implode (lit "Comb"))))
                                        [Con (some («namespace».Short (implode (lit "Const"))))
                                            [Lit (StrLit (implode (lit "NUMERAL"))),
                                              Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                [Lit (StrLit (implode (lit "fun"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                        [Lit (StrLit (implode (lit "num"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con (some («namespace».Short (implode (lit "Tyapp"))))
                                                            [Lit (StrLit (implode (lit "num"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                          Ident («namespace».Short (implode (lit "v2")))]]])
                              (Con (some («namespace».Short (implode (lit "Sequent"))))
                                [Con (some («namespace».Short (implode (lit "[]")))) [],
                                  Ident («namespace».Short (implode (lit "v1")))])))))]))
              [(Pvar (implode (lit "v")),
                  Raise
                    (Con (some («namespace».Short (implode (lit "Failure"))))
                      [Lit (StrLit (implode (lit "compute_add")))]))])))))

/- HOL4: candle_kernelProg_env_56 = write «compute_add» compute_add_v empty_env -/
def candle_kernelProg_env_56 : sem_env v := write (implode (lit "compute_add")) compute_add_v empty_env

/- HOL4: compute_v =
  Closure
    (merge_env candle_kernelProg_env_56
       (merge_env candle_kernelProg_env_55
          (merge_env candle_kernelProg_env_4
             (merge_env candle_kernelProg_env_3
                (merge_env ml_hol_kernel_funsProg_env_118
                   (merge_env ml_hol_kernel_funsProg_env_115
                      (merge_env ml_hol_kernel_funsProg_env_114
                         (merge_env ml_hol_kernel_funsProg_env_103
                            (merge_env ml_hol_kernel_funsProg_env_100
                               (merge_env ml_hol_kernel_funsProg_env_99
                                  (merge_env ml_hol_kernel_funsProg_env_98
                                     (merge_env ml_hol_kernel_funsProg_env_93
                                        (merge_env ml_hol_kernel_funsProg_env_91
                                           (merge_env ml_hol_kernel_funsProg_env_90
                                              (merge_env ml_hol_kernel_funsProg_env_87
                                                 (merge_env ml_hol_kernel_funsProg_env_83
                                                    (merge_env ml_hol_kernel_funsProg_env_76
                                                       (merge_env ml_hol_kernel_funsProg_env_64
                                                          (merge_env ml_hol_kernel_funsProg_env_52
                                                             (merge_env ml_hol_kernel_funsProg_env_49
                                                                (merge_env ml_hol_kernel_funsProg_env_48
                                                                   (merge_env ml_hol_kernel_funsProg_env_41
                                                                      (merge_env ml_hol_kernel_funsProg_env_34
                                                                         (merge_env ml_hol_kernel_funsProg_env_29
                                                                            (merge_env ml_hol_kernel_funsProg_env_26
                                                                               (merge_env ml_hol_kernel_funsProg_env_25
                                                                                  (merge_env
                                                                                     ml_hol_kernel_funsProg_env_23
                                                                                     (merge_env
                                                                                        ml_hol_kernel_funsProg_env_20
                                                                                        (merge_env empty_env
                                                                                           (merge_env
                                                                                              ml_hol_kernel_funsProg_env_4
                                                                                              init_env))))))))))))))))))))))))))))))
    «v24»
    (Fun «v23»
       (Mat (Var (Short «v24»))
          [(Pcon NONE [Pvar «v22»; Pvar «v21»],
            Let NONE (Assert (Var (Short «v22»)) (ListA (ConsA (Short «Sequent»))))
              (Let NONE (Assert (Var (Short «v21»)) (ListA (ConsA (Short «Sequent»))))
                 (Let NONE (Assert (Var (Short «v23»)) (ConsA (Short «Const»)))
                    (Handle
                       (If (App (Arith Not BoolT) [App Opapp [Var (Short «compute_init»); Var (Short «v22»)]])
                          (Raise
                             (Con (SOME (Short «Failure»))
                                [Lit (StrLit «Kernel.compute: wrong theorems provided for initialization»)]))
                          (Mat (App Opapp [Var (Short «dest_cexp»); Var (Short «v23»)])
                             [(Pcon (SOME (Short «None»)) [],
                               Raise
                                 (Con (SOME (Short «Failure»))
                                    [Lit (StrLit «Kernel.compute: term is not a compute_exp»)]));
                              (Pcon (SOME (Short «Some»)) [Pvar «v19»],
                               Let (SOME «v18»)
                                 (If
                                    (App Opapp
                                       [App Opapp [Var (Short «check_cexp_closed»); Con (SOME (Short «[]»)) []];
                                        Var (Short «v19»)]) (Con NONE [])
                                    (Raise
                                       (Con (SOME (Short «Failure»))
                                          [Lit (StrLit «Kernel.compute: free variables in starting expression»)])))
                                 (Let (SOME «v17»)
                                    (App Opapp
                                       [App Opapp [Var (Short «map_2»); Var (Short «check_eqn»)]; Var (Short «v21»)])
                                    (Let (SOME «v16»)
                                       (If
                                          (App Opapp
                                             [Var (Long «List» (Short «all_distinct»));
                                              App Opapp
                                                [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                                                 Var (Short «v17»)]]) (Con NONE [])
                                          (Raise
                                             (Con (SOME (Short «Failure»))
                                                [Lit (StrLit «Kernel.compute: non-distinct function names in equations»)])))
                                       (Let (SOME «v10»)
                                          (App Opapp
                                             [App Opapp
                                                [Var (Long «List» (Short «map»));
                                                 Fun «v15»
                                                   (Mat (Var (Short «v15»))
                                                      [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                                        Mat (Var (Short «v13»))
                                                          [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                                                            Con NONE
                                                              [Var (Short «v14»);
                                                               App Opapp
                                                                 [Var (Long «List» (Short «length»)); Var (Short «v12»)]])])])];
                                              Var (Short «v17»)])
                                          (Let (SOME «v9»)
                                             (App Opapp
                                                [App Opapp
                                                   [App Opapp [Var (Short «check_consts»); Var (Short «v10»)];
                                                    Lit (StrLit «starting cexpr»)]; Var (Short «v19»)])
                                             (Let (SOME «v8»)
                                                (App Opapp
                                                   [App Opapp
                                                      [Var (Short «map_2»);
                                                       Fun «v5»
                                                         (Mat (Var (Short «v5»))
                                                            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                                              Mat (Var (Short «v3»))
                                                                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                                                  App Opapp
                                                                    [App Opapp
                                                                       [App Opapp
                                                                          [Var (Short «check_consts»);
                                                                           Var (Short «v10»)]; Var (Short «v4»)];
                                                                     Var (Short «v1»)])])])]; Var (Short «v17»)])
                                                (Let (SOME «v7»)
                                                   (App Opapp
                                                      [App Opapp
                                                         [App Opapp
                                                            [App Opapp
                                                               [Var (Short «exec»);
                                                                App Opapp [Var (Short «build_funs»); Var (Short «v17»)]];
                                                             Con (SOME (Short «[]»)) []];
                                                          Var (Short «compute_default_clock»)];
                                                       App Opapp
                                                         [App Opapp
                                                            [App Opapp [Var (Short «to_ce»); Var (Short «v17»)];
                                                             Con (SOME (Short «[]»)) []]; Var (Short «v19»)]])
                                                   (Let (SOME «v6»)
                                                      (App Opapp
                                                         [Var (Short «mk_eq»);
                                                          Con NONE
                                                            [Var (Short «v23»);
                                                             App Opapp [Var (Short «cv2term»); Var (Short «v7»)]]])
                                                      (Con (SOME (Short «Sequent»))
                                                         [Con (SOME (Short «[]»)) []; Var (Short «v6»)])))))))))]))
                       [(Pcon (SOME (Short «Clash»)) [Pvar «v20»],
                         Raise (Con (SOME (Short «Failure»)) [Lit (StrLit «impossible»)]))]))))])) -/
def compute_v : v :=
  Closure
    (merge_env candle_kernelProg_env_56
      (merge_env candle_kernelProg_env_55
        (merge_env candle_kernelProg_env_4
          (merge_env candle_kernelProg_env_3
            (merge_env ml_hol_kernel_funsProg_env_118
              (merge_env ml_hol_kernel_funsProg_env_115
                (merge_env ml_hol_kernel_funsProg_env_114
                  (merge_env ml_hol_kernel_funsProg_env_103
                    (merge_env ml_hol_kernel_funsProg_env_100
                      (merge_env ml_hol_kernel_funsProg_env_99
                        (merge_env ml_hol_kernel_funsProg_env_98
                          (merge_env ml_hol_kernel_funsProg_env_93
                            (merge_env ml_hol_kernel_funsProg_env_91
                              (merge_env ml_hol_kernel_funsProg_env_90
                                (merge_env ml_hol_kernel_funsProg_env_87
                                  (merge_env ml_hol_kernel_funsProg_env_83
                                    (merge_env ml_hol_kernel_funsProg_env_76
                                      (merge_env ml_hol_kernel_funsProg_env_64
                                        (merge_env ml_hol_kernel_funsProg_env_52
                                          (merge_env ml_hol_kernel_funsProg_env_49
                                            (merge_env ml_hol_kernel_funsProg_env_48
                                              (merge_env ml_hol_kernel_funsProg_env_41
                                                (merge_env ml_hol_kernel_funsProg_env_34
                                                  (merge_env ml_hol_kernel_funsProg_env_29
                                                    (merge_env ml_hol_kernel_funsProg_env_26
                                                      (merge_env ml_hol_kernel_funsProg_env_25
                                                        (merge_env ml_hol_kernel_funsProg_env_23
                                                          (merge_env ml_hol_kernel_funsProg_env_20
                                                            (merge_env empty_env
                                                              (merge_env ml_hol_kernel_funsProg_env_4
                                                                init_env))))))))))))))))))))))))))))))
    (implode (lit "v24"))
    (Fun (implode (lit "v23"))
      (Mat (Ident («namespace».Short (implode (lit "v24"))))
        [(Pcon none [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
            Let none
              (Assert (Ident («namespace».Short (implode (lit "v22"))))
                (ListA (ConsA («namespace».Short (implode (lit "Sequent"))))))
              (Let none
                (Assert (Ident («namespace».Short (implode (lit "v21"))))
                  (ListA (ConsA («namespace».Short (implode (lit "Sequent"))))))
                (Let none
                  (Assert (Ident («namespace».Short (implode (lit "v23"))))
                    (ConsA («namespace».Short (implode (lit "Const")))))
                  (Handle
                    (If
                      (App (Arith ast.Not BoolT)
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "compute_init"))),
                              Ident («namespace».Short (implode (lit "v22")))]])
                      (Raise
                        (Con (some («namespace».Short (implode (lit "Failure"))))
                          [Lit (StrLit (implode (lit "Kernel.compute: wrong theorems provided for initialization")))]))
                      (Mat
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "dest_cexp"))),
                            Ident («namespace».Short (implode (lit "v23")))])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Raise
                              (Con (some («namespace».Short (implode (lit "Failure"))))
                                [Lit (StrLit (implode (lit "Kernel.compute: term is not a compute_exp")))])),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v19"))],
                            Let (some (implode (lit "v18")))
                              (If
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "check_cexp_closed"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Ident («namespace».Short (implode (lit "v19")))])
                                (Con none [])
                                (Raise
                                  (Con (some («namespace».Short (implode (lit "Failure"))))
                                    [Lit
                                        (StrLit
                                          (implode (lit "Kernel.compute: free variables in starting expression")))])))
                              (Let (some (implode (lit "v17")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "map_2"))),
                                        Ident («namespace».Short (implode (lit "check_eqn")))],
                                    Ident («namespace».Short (implode (lit "v21")))])
                                (Let (some (implode (lit "v16")))
                                  (If
                                    (App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "all_distinct")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "map")))),
                                                Ident («namespace».Short (implode (lit "fst")))],
                                            Ident («namespace».Short (implode (lit "v17")))]])
                                    (Con none [])
                                    (Raise
                                      (Con (some («namespace».Short (implode (lit "Failure"))))
                                        [Lit
                                            (StrLit
                                              (implode
                                                (lit "Kernel.compute: non-distinct function names in equations")))])))
                                  (Let (some (implode (lit "v10")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Fun (implode (lit "v15"))
                                              (Mat (Ident («namespace».Short (implode (lit "v15"))))
                                                [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v13"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v14"))),
                                                              App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "length")))),
                                                                  Ident
                                                                    («namespace».Short (implode (lit "v12")))]])])])],
                                        Ident («namespace».Short (implode (lit "v17")))])
                                    (Let (some (implode (lit "v9")))
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "check_consts"))),
                                                  Ident («namespace».Short (implode (lit "v10")))],
                                              Lit (StrLit (implode (lit "starting cexpr")))],
                                          Ident («namespace».Short (implode (lit "v19")))])
                                      (Let (some (implode (lit "v8")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "map_2"))),
                                                Fun (implode (lit "v5"))
                                                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                              App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "check_consts"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v10")))],
                                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                                  Ident («namespace».Short (implode (lit "v1")))])])])],
                                            Ident («namespace».Short (implode (lit "v17")))])
                                        (Let (some (implode (lit "v7")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "exec"))),
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "build_funs"))),
                                                              Ident («namespace».Short (implode (lit "v17")))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  Ident («namespace».Short (implode (lit "compute_default_clock")))],
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "to_ce"))),
                                                          Ident («namespace».Short (implode (lit "v17")))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                                  Ident («namespace».Short (implode (lit "v19")))]])
                                          (Let (some (implode (lit "v6")))
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "mk_eq"))),
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v23"))),
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "cv2term"))),
                                                        Ident («namespace».Short (implode (lit "v7")))]]])
                                            (Con (some («namespace».Short (implode (lit "Sequent"))))
                                              [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                Ident («namespace».Short (implode (lit "v6")))])))))))))]))
                    [(Pcon (some («namespace».Short (implode (lit "Clash")))) [Pvar (implode (lit "v20"))],
                        Raise
                          (Con (some («namespace».Short (implode (lit "Failure"))))
                            [Lit (StrLit (implode (lit "impossible")))]))]))))]))

/- HOL4: candle_kernelProg_env_57 = write «compute» compute_v candle_kernelProg_env_56 -/
def candle_kernelProg_env_57 : sem_env v := write (implode (lit "compute")) compute_v candle_kernelProg_env_56

/- HOL4: candle_kernelProg_env_58 = merge_env candle_kernelProg_env_57 candle_kernelProg_env_4 -/
def candle_kernelProg_env_58 : sem_env v := merge_env candle_kernelProg_env_57 candle_kernelProg_env_4

/- HOL4: candle_kernelProg_env_59 = merge_env candle_kernelProg_env_58 ml_hol_kernel_funsProg_env_118 -/
def candle_kernelProg_env_59 : sem_env v := merge_env candle_kernelProg_env_58 ml_hol_kernel_funsProg_env_118

/- HOL4: candle_kernelProg_env_60 = merge_env candle_kernelProg_env_59 ml_hol_kernel_funsProg_env_114 -/
def candle_kernelProg_env_60 : sem_env v := merge_env candle_kernelProg_env_59 ml_hol_kernel_funsProg_env_114

/- HOL4: candle_kernelProg_env_61 = merge_env candle_kernelProg_env_60 ml_hol_kernel_funsProg_env_100 -/
def candle_kernelProg_env_61 : sem_env v := merge_env candle_kernelProg_env_60 ml_hol_kernel_funsProg_env_100

/- HOL4: candle_kernelProg_env_62 = merge_env candle_kernelProg_env_61 ml_hol_kernel_funsProg_env_98 -/
def candle_kernelProg_env_62 : sem_env v := merge_env candle_kernelProg_env_61 ml_hol_kernel_funsProg_env_98

/- HOL4: candle_kernelProg_env_63 = merge_env candle_kernelProg_env_62 ml_hol_kernel_funsProg_env_91 -/
def candle_kernelProg_env_63 : sem_env v := merge_env candle_kernelProg_env_62 ml_hol_kernel_funsProg_env_91

/- HOL4: candle_kernelProg_env_64 = merge_env candle_kernelProg_env_63 ml_hol_kernel_funsProg_env_87 -/
def candle_kernelProg_env_64 : sem_env v := merge_env candle_kernelProg_env_63 ml_hol_kernel_funsProg_env_87

/- HOL4: candle_kernelProg_env_65 = merge_env candle_kernelProg_env_64 ml_hol_kernel_funsProg_env_76 -/
def candle_kernelProg_env_65 : sem_env v := merge_env candle_kernelProg_env_64 ml_hol_kernel_funsProg_env_76

/- HOL4: candle_kernelProg_env_66 = merge_env candle_kernelProg_env_65 ml_hol_kernel_funsProg_env_52 -/
def candle_kernelProg_env_66 : sem_env v := merge_env candle_kernelProg_env_65 ml_hol_kernel_funsProg_env_52

/- HOL4: candle_kernelProg_env_67 = merge_env candle_kernelProg_env_66 ml_hol_kernel_funsProg_env_48 -/
def candle_kernelProg_env_67 : sem_env v := merge_env candle_kernelProg_env_66 ml_hol_kernel_funsProg_env_48

/- HOL4: candle_kernelProg_env_68 = merge_env candle_kernelProg_env_67 ml_hol_kernel_funsProg_env_34 -/
def candle_kernelProg_env_68 : sem_env v := merge_env candle_kernelProg_env_67 ml_hol_kernel_funsProg_env_34

/- HOL4: candle_kernelProg_env_69 = merge_env candle_kernelProg_env_68 ml_hol_kernel_funsProg_env_26 -/
def candle_kernelProg_env_69 : sem_env v := merge_env candle_kernelProg_env_68 ml_hol_kernel_funsProg_env_26

/- HOL4: candle_kernelProg_env_70 = merge_env candle_kernelProg_env_69 ml_hol_kernel_funsProg_env_23 -/
def candle_kernelProg_env_70 : sem_env v := merge_env candle_kernelProg_env_69 ml_hol_kernel_funsProg_env_23

/- HOL4: candle_kernelProg_env_71 = merge_env candle_kernelProg_env_70 empty_env -/
def candle_kernelProg_env_71 : sem_env v := merge_env candle_kernelProg_env_70 empty_env

/- HOL4: candle_kernelProg_env_72 = write_mod «Kernel» candle_kernelProg_env_71 ml_hol_kernel_funsProg_env_4 -/
def candle_kernelProg_env_72 : sem_env v :=
  write_mod (implode (lit "Kernel")) candle_kernelProg_env_71 ml_hol_kernel_funsProg_env_4

/- HOL4: candle_init_env = candle_kernelProg_env_72 -/
def candle_init_env : sem_env v := candle_kernelProg_env_72


/- HOL4: ∀po. cv_f_refs po = [] -/
def cv_f_refs (po : Nat → Nat → Prop) : List (store_v v) := []

/- HOL4: ∀po. cv_t_refs po = [] -/
def cv_t_refs (po : Nat → Nat → Prop) : List (store_v v) := []

end candle_kernelProg

namespace candle_kernelProg
open HOL
open compute (check_cexp_closed)
open compute_eval (dest_cexp list_dest_comb)
open compute_syntax (App Binop If Let Pair Uop binop compute_exp uop)
open holSyntax (Abs Const Tyapp Var term type)
open mlstring (implode mlstring)


/- HOL4: check_cexp_closed_ind ⇔
  ∀P. (∀v22 v23.
         (∀x19_v3_ x18_v2_ x17_v8_ x16_v7_ x15_v12_ x14_v11_ x13_v10_ x12_v15_ x11_v14_ x10_v13_ x9_v17_ x8_v16_ x7_v21_
              x6_v20_ x5_v19_.
            (v23 = Pair x19_v3_ x18_v2_ ⇒ ∀x1_v1_. MEM x1_v1_ [x19_v3_; x18_v2_] ⇒ P v22 x1_v1_) ∧
            (v23 = App x17_v8_ x16_v7_ ⇒ ∀x2_v6_. MEM x2_v6_ x16_v7_ ⇒ P v22 x2_v6_) ∧
            (v23 = If x15_v12_ x14_v11_ x13_v10_ ⇒ ∀x3_v9_. MEM x3_v9_ [x15_v12_; x14_v11_; x13_v10_] ⇒ P v22 x3_v9_) ∧
            (v23 = Let x12_v15_ x11_v14_ x10_v13_ ⇒
             P v22 x11_v14_ ∧ (check_cexp_closed v22 x11_v14_ ⇒ P (x12_v15_::v22) x10_v13_)) ∧
            (v23 = Uop x9_v17_ x8_v16_ ⇒ P v22 x8_v16_) ∧
            (v23 = Binop x7_v21_ x6_v20_ x5_v19_ ⇒ ∀x4_v18_. MEM x4_v18_ [x6_v20_; x5_v19_] ⇒ P v22 x4_v18_)) ⇒
         P v22 v23) ⇒
      ∀v22 v23. P v22 v23 -/
def check_cexp_closed_ind : Prop :=
  ∀ (P : List mlstring → compute_exp → Prop),
    (∀ (v22 : List mlstring) (v23 : compute_exp),
        (∀ (x19_v3_ x18_v2_ : compute_exp) (x17_v8_ : mlstring) (x16_v7_ : List compute_exp)
            (x15_v12_ x14_v11_ x13_v10_ : compute_exp) (x12_v15_ : mlstring) (x11_v14_ x10_v13_ : compute_exp)
            (x9_v17_ : uop) (x8_v16_ : compute_exp) (x7_v21_ : binop) (x6_v20_ x5_v19_ : compute_exp),
            (v23 = Pair x19_v3_ x18_v2_ →
                ∀ (x1_v1_ : compute_exp), IN x1_v1_ (LIST_TO_SET [x19_v3_, x18_v2_]) → P v22 x1_v1_) ∧
              (v23 = App x17_v8_ x16_v7_ → ∀ (x2_v6_ : compute_exp), MEM x2_v6_ x16_v7_ → P v22 x2_v6_) ∧
                (v23 = If x15_v12_ x14_v11_ x13_v10_ →
                    ∀ (x3_v9_ : compute_exp), IN x3_v9_ (LIST_TO_SET [x15_v12_, x14_v11_, x13_v10_]) → P v22 x3_v9_) ∧
                  (v23 = Let x12_v15_ x11_v14_ x10_v13_ →
                      P v22 x11_v14_ ∧ (check_cexp_closed v22 x11_v14_ → P (x12_v15_ :: v22) x10_v13_)) ∧
                    (v23 = Uop x9_v17_ x8_v16_ → P v22 x8_v16_) ∧
                      (v23 = Binop x7_v21_ x6_v20_ x5_v19_ →
                        ∀ (x4_v18_ : compute_exp), IN x4_v18_ (LIST_TO_SET [x6_v20_, x5_v19_]) → P v22 x4_v18_)) →
          P v22 v23) →
      ∀ (v22 : List mlstring) (v23 : compute_exp), P v22 v23

end candle_kernelProg

namespace candle_kernelProg
open HOL
open compute_eval (dest_cexp list_dest_comb)
open compute_syntax (compute_exp)
open holSyntax (Abs Const Tyapp Var term type)
open mlstring (implode mlstring)

/- HOL4: ∀a0.
    dest_cexp_side a0 ⇔
    ∀x16_v58_ x15_v57_.
      list_dest_comb [] a0 = x16_v58_::x15_v57_ ⇒
      ∀x14_v52_ x13_v51_.
        x16_v58_ = Const x14_v52_ x13_v51_ ⇒
        (Const x14_v52_ x13_v51_ = _LET_TM ⇒
         ∀x9_v28_ x8_v27_.
           x15_v57_ = x9_v28_::x8_v27_ ⇒
           ∀x7_v26_ x6_v25_.
             x9_v28_ = Abs x7_v26_ x6_v25_ ⇒
             ∀x5_v18_ x4_v17_.
               x7_v26_ = Var x5_v18_ x4_v17_ ⇒
               ∀x3_v16_ x2_v15_.
                 x8_v27_ = x3_v16_::x2_v15_ ⇒
                 x2_v15_ = [] ⇒
                 x4_v17_ = Cexp ⇒
                 ∀x1_v12_.
                   (T ∧ dest_cexp_side x3_v16_) ∧ (dest_cexp x3_v16_ = SOME x1_v12_ ⇒ T ∧ dest_cexp_side x6_v25_)) ∧
        (Const x14_v52_ x13_v51_ ≠ _LET_TM ⇒
         (∀x11_v48_ x10_v47_.
            MAP dest_cexp x15_v57_ = x11_v48_::x10_v47_ ⇒
            x10_v47_ = [] ⇒
            Const x14_v52_ x13_v51_ = _CEXP_NUM_TM ⇒
            x15_v57_ ≠ []) ∧ ∀x12_v50_. MEM x12_v50_ x15_v57_ ⇒ T ∧ dest_cexp_side x12_v50_) -/
def dest_cexp_side : term → Prop
  | a0 =>
    ∀ (x16_v58_ : term) (x15_v57_ : List term),
      list_dest_comb [] a0 = x16_v58_ :: x15_v57_ →
        ∀ (x14_v52_ : mlstring) (x13_v51_ : type),
          x16_v58_ = Const x14_v52_ x13_v51_ →
            (Const x14_v52_ x13_v51_ =
                  Const (implode (lit "LET"))
                    (Tyapp (implode (lit "fun"))
                      [Tyapp (implode (lit "fun")) [Tyapp (implode (lit "cval")) [], Tyapp (implode (lit "cval")) []],
                        Tyapp (implode (lit "fun")) [Tyapp (implode (lit "cval")) [], Tyapp (implode (lit "cval")) []]]) →
                ∀ (x9_v28_ : term) (x8_v27_ : List term),
                  x15_v57_ = x9_v28_ :: x8_v27_ →
                    ∀ (x7_v26_ x6_v25_ : term),
                      x9_v28_ = Abs x7_v26_ x6_v25_ →
                        ∀ (x5_v18_ : mlstring) (x4_v17_ : type),
                          x7_v26_ = Var x5_v18_ x4_v17_ →
                            ∀ (x3_v16_ : term) (x2_v15_ : List term),
                              x8_v27_ = x3_v16_ :: x2_v15_ →
                                x2_v15_ = [] →
                                  x4_v17_ = Tyapp (implode (lit "cval")) [] →
                                    ∀ (x1_v12_ : compute_exp),
                                      (True ∧ dest_cexp_side x3_v16_) ∧
                                        (dest_cexp x3_v16_ = some x1_v12_ → True ∧ dest_cexp_side x6_v25_)) ∧
              (¬Const x14_v52_ x13_v51_ =
                    Const (implode (lit "LET"))
                      (Tyapp (implode (lit "fun"))
                        [Tyapp (implode (lit "fun")) [Tyapp (implode (lit "cval")) [], Tyapp (implode (lit "cval")) []],
                          Tyapp (implode (lit "fun"))
                            [Tyapp (implode (lit "cval")) [], Tyapp (implode (lit "cval")) []]]) →
                (∀ (x11_v48_ : Option compute_exp) (x10_v47_ : List (Option compute_exp)),
                    MAP dest_cexp x15_v57_ = x11_v48_ :: x10_v47_ →
                      x10_v47_ = [] →
                        Const x14_v52_ x13_v51_ =
                            Const (implode (lit "Cexp_num"))
                              (Tyapp (implode (lit "fun"))
                                [Tyapp (implode (lit "num")) [], Tyapp (implode (lit "cval")) []]) →
                          ¬x15_v57_ = []) ∧
                  ∀ (x12_v50_ : term), MEM x12_v50_ x15_v57_ → True ∧ dest_cexp_side x12_v50_)
  termination_by x => compute_eval.term_size_alt x
  decreasing_by
    all_goals have hs := compute_eval.list_dest_comb_term_size [] _ _ ‹list_dest_comb [] _ = _›
    · subst_vars; simp +zetaDelta only [compute_eval.list_term_size_alt, compute_eval.term_size_alt] at hs ⊢; omega
    · subst_vars; simp +zetaDelta only [compute_eval.list_term_size_alt, compute_eval.term_size_alt] at hs ⊢; omega
    · have hm := compute_eval.list_term_size_MEM _ _ ‹MEM _ _›
      subst_vars; simp +zetaDelta only [compute_eval.list_term_size_alt, compute_eval.term_size_alt] at hs ⊢; omega

end candle_kernelProg

namespace candle_kernelProg
open HOL
open ast (dec)
open ffi (ffi_state)
open holKernel (thm)
open holSyntax (term type update)
open ml_hol_kernel_funsProg (TERM_TYPE THM_TYPE TYPE_TYPE UPDATE_TYPE)
open ml_prog (Decls init_env init_state)
open ml_translator (EqualityType)
open semanticPrimitives (sem_env state v)

/- HOL4: ∀x. dest_cexp_side x -/
theorem dest_cexp_side_thm (x : term) : dest_cexp_side x := by
  induction x using (_root_.measure compute_eval.term_size_alt).wf.induction with
  | h x ih =>
    rw [dest_cexp_side]
    intro head args hd n t he
    have hs := compute_eval.list_dest_comb_term_size [] _ _ hd
    constructor
    · intro _ a rest ha var body hb name ty hv b tail hr ht _ _
      subst_vars
      simp only [compute_eval.list_term_size_alt, compute_eval.term_size_alt] at hs
      refine ⟨⟨trivial, ih b ?_⟩, fun _ => ⟨trivial, ih body ?_⟩⟩
      all_goals change compute_eval.term_size_alt _ < compute_eval.term_size_alt x; omega
    · intro _
      constructor
      · intro _ _ hm _ _ hnil
        subst args
        simp [MAP] at hm
      · intro a ha
        have hm := compute_eval.list_term_size_MEM _ _ ha
        subst head
        simp only [compute_eval.list_term_size_alt, compute_eval.term_size_alt] at hs
        refine ⟨trivial, ih a ?_⟩
        change compute_eval.term_size_alt _ < compute_eval.term_size_alt x
        omega

/- HOL4: check_cexp_closed_ind -/
theorem check_cexp_closed_ind_thm : check_cexp_closed_ind := by
  intro P step env e
  induction e using (_root_.measure (fun e : compute_syntax.compute_exp => sizeOf e)).wf.induction generalizing env with
  | h e ih =>
    apply step
    intro a b f args c d g name l r u t op x y
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl z hz
      simp [IN, LIST_TO_SET] at hz
      rcases hz with rfl | rfl <;> apply ih <;> (change sizeOf (_ : compute_syntax.compute_exp) < sizeOf (_ : compute_syntax.compute_exp); simp) <;> omega
    · rintro rfl z hz
      have := List.sizeOf_lt_of_mem (show z ∈ args from hz)
      apply ih
      (change sizeOf (_ : compute_syntax.compute_exp) < sizeOf (_ : compute_syntax.compute_exp); simp)
      omega
    · rintro rfl z hz
      simp [IN, LIST_TO_SET] at hz
      rcases hz with rfl | rfl | rfl <;> apply ih <;> (change sizeOf (_ : compute_syntax.compute_exp) < sizeOf (_ : compute_syntax.compute_exp); simp) <;> omega
    · rintro rfl
      refine ⟨ih l ?_ _, fun _ => ih r ?_ _⟩ <;> (change sizeOf (_ : compute_syntax.compute_exp) < sizeOf (_ : compute_syntax.compute_exp); simp) <;> omega
    · rintro rfl
      apply ih
      (change sizeOf (_ : compute_syntax.compute_exp) < sizeOf (_ : compute_syntax.compute_exp); simp)
      omega
    · rintro rfl z hz
      simp [IN, LIST_TO_SET] at hz
      rcases hz with rfl | rfl <;> apply ih <;> (change sizeOf (_ : compute_syntax.compute_exp) < sizeOf (_ : compute_syntax.compute_exp); simp) <;> omega

/- HOL4: EqualityType TYPE_TYPE -/
theorem EqualityType_TYPE_TYPE : EqualityType TYPE_TYPE := by
  exact Aux.M16PartY.encoding (fun _ _ => Iff.rfl) Aux.M16PartY.tyGood

/- HOL4: EqualityType TERM_TYPE -/
theorem EqualityType_TERM_TYPE : EqualityType TERM_TYPE := by
  exact Aux.M16PartY.encoding Aux.M16PartY.termRel Aux.M16PartY.termGood

/- HOL4: EqualityType THM_TYPE -/
theorem EqualityType_THM_TYPE : EqualityType THM_TYPE := by
  exact Aux.M16PartY.encoding Aux.M16PartY.thmRel Aux.M16PartY.thmGood

/- HOL4: EqualityType UPDATE_TYPE -/
theorem EqualityType_UPDATE_TYPE : EqualityType UPDATE_TYPE := by
  exact Aux.M16PartY.encoding Aux.M16PartY.updateRel Aux.M16PartY.updateGood

end candle_kernelProg
